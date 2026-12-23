/-
The tree values of the two bands of a braiding.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidBandSide
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainSwap

/-!
# The braiding on tree values of bands

On a decomposition by the three circles and the three arcs of a braiding, all subdivided, let two
bands have the spines left by either outer arc, each read as a pair of pants from the arc to the
leg on its left.  On fixed coloured graphs their tree values differ by the braiding of the colours
of the right and the left circle.

## Main results

* `IsBraidSteps.exists_bandTreeValues`: **the two tree values**.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours base_eq_of_leftDualColours_ne_none)

section Cells

variable {D V E F : Type t} [Finite D] {N : ℕ} {M : CombinatorialMapB D V E F}
  {p : Fin 6 → Fin (N + 1) → D}

/-- Each cell has the first or the last dart of a path among its sides. -/
theorem IsBraidSteps.exists_end_face (h : IsBraidSteps M p) (f : F) :
    ∃ x ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))], M.face x = f := by
  obtain ⟨x, rfl⟩ := M.face_surjective f
  obtain ⟨⟨i, a, s⟩, rfl⟩ := h.bijective.2 x
  cases s with
  | true =>
    refine ⟨p i 0, by fin_cases i <;> simp, ?_⟩
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      refine ih.trans ((face_next M (p i a.castSucc)).symm.trans (congrArg M.face ?_))
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      exact (h.inner i a).2.symm
  | false =>
    refine ⟨M.flip (p i (Fin.last N)), by fin_cases i <;> simp, ?_⟩
    induction a using Fin.reverseInduction with
    | last => rfl
    | cast a ih =>
      refine ih.trans ((face_next M (M.flip (p i a.succ))).symm.trans (congrArg M.face ?_))
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq, M.flip_flip]
      exact (h.inner i a).1.symm

/-- The other end of a first dart is another vertex, when that of its path is. -/
theorem IsBraidSteps.vert_ne_flip (h : IsBraidSteps M p) {i : Fin 6}
    (hi : M.vert (p i 0) ≠ M.vert (M.flip (p i (Fin.last N)))) :
    M.vert (p i 0) ≠ M.vert (M.flip (p i 0)) := by
  rcases Fin.eq_castSucc_or_eq_last (0 : Fin (N + 1)) with ⟨b, hb⟩ | hb
  · intro e
    have hv : p i b.succ ∈ pathVertices p i :=
      List.mem_map.2 ⟨b, List.mem_reverse.2 (List.mem_finRange _), rfl⟩
    obtain ⟨hrr, -⟩ := h.rot_pathVertices hv
    obtain ⟨h₁, h₂⟩ := (h.mem_ends_iff (p i 0)).1 (by fin_cases i <;> simp) i _ hv
    have e' : M.vert (p i b.succ) = M.vert (p i 0) := by
      rw [e, hb, ← (h.inner i b).2, M.vert_rot_eq]
    have := mem_of_sameCycle (π := M.rot)
      (S := ({p i b.succ, M.rot (p i b.succ)} : Set D))
      (by rintro z (rfl | rfl) <;> simp [hrr]) ((M.vert_eq_iff _ _).1 e') (by simp)
    exact this.elim h₁ h₂
  · conv_rhs => rw [hb]
    exact hi

/-- The steps of the other paths lie on the spine that leaves out one. -/
theorem IsBraidSteps.edge_mem_spine (h : IsBraidSteps M p) {i : Fin 6} {Γ : Set E}
    (hΓ : ∀ x, M.edge x ∈ Γ ↔ (∀ v ∈ pathVertices p i, x ≠ v ∧ x ≠ M.rot v) ∧
      x ≠ p i 0 ∧ x ≠ M.flip (p i (Fin.last N))) {j : Fin 6} (hj : j ≠ i) (a : Fin (N + 1)) :
    M.edge (p j a) ∈ Γ := by
  have key : ∀ b s, p j a ≠ cond s (p i b) (M.flip (p i b)) := fun b s e =>
    hj (congrArg Prod.fst (h.bijective.1 (a₁ := (j, a, true)) (a₂ := (i, b, s)) e))
  refine (hΓ _).2 ⟨fun v hv => ?_, key 0 true, key _ false⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hv
  rw [(h.inner i b).2]
  exact ⟨key b.succ true, key _ false⟩

variable {Dn Vn En Fn : Type t} [Finite Dn] {K : CombinatorialMapB Dn Vn En Fn} {κ : Dn → D}
  {Γ : Set E} {is : List (Fin 6)}

/-- The steps at the inner points of paths of the spine have no edges in common with those of
other paths. -/
theorem IsBraidSteps.ne_of_path_ne (h : IsBraidSteps M p)
    (hrot : ∀ y, M.edge (M.rot (κ y)) ∈ Γ → κ (K.rot y) = M.rot (κ y)) {i j : Fin 6} (hij : i ≠ j)
    (hflip : ∀ y a, κ y = p i a ∨ κ y = M.flip (p i a) → κ (K.flip y) = M.flip (κ y))
    (hi : ∀ a, M.edge (p i a) ∈ Γ) (hj : ∀ a, M.edge (p j a) ∈ Γ) {v u : Dn}
    (hv : κ v ∈ pathVertices p i) (hu : κ u ∈ pathVertices p j) :
    ∀ x ∈ [v, K.flip v, K.flip (K.rot v)], x ≠ u ∧ x ≠ K.rot u := by
  obtain ⟨a, -, ha⟩ := List.mem_map.1 hv
  obtain ⟨b, -, hb⟩ := List.mem_map.1 hu
  have hr : ∀ (l : Fin 6) (c : Fin N) (y : Dn), (∀ d, M.edge (p l d) ∈ Γ) → κ y = p l c.succ →
      κ (K.rot y) = M.flip (p l c.castSucc) := fun l c y hl hy => by
    rw [hrot y (by rw [hy, (h.inner l c).2, M.edge_flip_eq]; exact hl _), hy, (h.inner l c).2]
  have key : ∀ s c t d, cond s (p i c) (M.flip (p i c)) ≠ cond t (p j d) (M.flip (p j d)) :=
    fun s c t d e =>
      hij (congrArg Prod.fst (h.bijective.1 (a₁ := (i, c, s)) (a₂ := (j, d, t)) e))
  intro x hx
  obtain ⟨s, c, hc⟩ : ∃ s c, κ x = cond s (p i c) (M.flip (p i c)) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [⟨true, _, ha.symm⟩,
      ⟨false, _, (hflip v _ (Or.inl ha.symm)).trans (congrArg M.flip ha.symm)⟩,
      ⟨true, a.castSucc, by
        rw [hflip _ _ (Or.inr (hr i a v hi ha.symm)), hr i a v hi ha.symm, M.flip_flip]; rfl⟩]
  exact ⟨fun e => key s c true b.succ (by rw [← hc, e]; exact hb.symm),
    fun e => key s c false b.castSucc (by rw [← hc, e]; exact hr j b u hj hb.symm)⟩

end Cells

section PathChain

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]
  {D V E F Dn Vn En Fn : Type t} [Finite D] [Finite Dn] {N : ℕ} {M : CombinatorialMapB D V E F}
  {K : CombinatorialMapB Dn Vn En Fn} {p : Fin 6 → Fin (N + 1) → D} {κ : Dn → D} {Γ : Set E}
  {q : Orientation M} {o : Orientation K} {base : Fn → Dn}

/-- **A chain at the inner points of one path of a spine.** -/
theorem IsBraidSteps.exists_pathChain (h : IsBraidSteps M p) (hinj : Function.Injective κ)
    {i : Fin 6} (hflip : ∀ y a, κ y = p i a ∨ κ y = M.flip (p i a) →
      κ (K.flip y) = M.flip (κ y))
    (hrot : ∀ y, M.edge (M.rot (κ y)) ∈ Γ → κ (K.rot y) = M.rot (κ y))
    (hq : ∀ i (a : Fin N), q.1 (p i a.succ) = q.1 (p i a.castSucc))
    (ho : ∀ y, o.1 y = q.1 (κ y)) (hb : ∀ f, K.face (base f) = f)
    (hbS : ∀ f, κ (base f) ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))])
    (Z : Fn → Option (Center C)) (hi : ∀ a, M.edge (p i a) ∈ Γ) {L : List Dn}
    (hL : L.map κ = pathVertices p i) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : F' → D') (Z' : F' → Option (Center C)) (ι : D' → Dn)
      (T : extendedSpace k C K o base Z →ₗ[k] extendedSpace k C M' o' base' Z'),
      VertexChain k K o base Z M' o' base' Z' ι L T := by
  have hmem : ∀ v ∈ L, κ v ∈ pathVertices p i := fun v hv => hL ▸ List.mem_map_of_mem hv
  have hr : ∀ v ∈ L, κ (K.rot v) = M.rot (κ v) ∧ κ (K.rot (K.rot v)) = M.rot (M.rot (κ v)) :=
    fun v hv => by
      obtain ⟨a, -, ha⟩ := List.mem_map.1 (hmem v hv)
      have e₁ := hrot v (by rw [← ha, (h.inner i a).2, M.edge_flip_eq]; exact hi _)
      refine ⟨e₁, ?_⟩
      rw [hrot _ (by rw [e₁, ← ha, (h.inner i a).2, (h.inner i a).1]; exact hi _), e₁]
  refine ShortProofs.TuraevViroExtended.exists_vertexChain k K o base hb Z L (fun v hv => ?_) ?_
    (fun f v hv => ?_) fun a v b e => ?_
  · obtain ⟨h₁, h₂⟩ := h.rot_pathVertices (hmem v hv)
    refine ⟨hinj ((hr v hv).2.trans h₁), fun e => h₂ ((hr v hv).1.symm.trans (congrArg κ e)), ?_⟩
    rw [ho, ho, (hr v hv).1, h.orientation_pathVertices hq (hmem v hv)]
  · have hnd := h.nodup_vertices (is := [i]) (List.nodup_singleton i)
    rw [List.flatMap_singleton, ← hL, List.map_map] at hnd
    refine (List.nodup_map_iff_inj_on (List.Nodup.of_map _ hnd)).2 fun v hv w hw e => ?_
    obtain ⟨n, hn⟩ := ((K.vert_eq_iff _ _).1 e).exists_nat_pow_eq
    have hrr : K.rot (K.rot v) = v :=
      hinj ((hr v hv).2.trans (h.rot_pathVertices (hmem v hv)).1)
    have := mem_of_sameCycle (π := K.rot) (S := ({v, K.rot v} : Set Dn))
      (by rintro z (rfl | rfl) <;> simp [hrr]) (y := w) ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩
      (by simp)
    refine List.inj_on_of_nodup_map hnd hv hw ?_
    show M.vert (κ v) = M.vert (κ w)
    rcases this with e' | e'
    · rw [e']
    · rw [e', (hr v hv).1, M.vert_rot_eq]
  · obtain ⟨h₁, h₂⟩ := (h.mem_ends_iff _).1 (hbS f) i _ (hmem v hv)
    exact ⟨fun e => h₁ (congrArg κ e), fun e => h₂ ((congrArg κ e).trans (hr v hv).1)⟩
  · have he : ([i] : List (Fin 6)).flatMap (pathVertices p) = a.map κ ++ κ v :: b.map κ := by
      rw [List.flatMap_singleton, ← hL, e, List.map_append, List.map_cons]
    have hfl : κ (K.flip v) = M.flip (κ v) := by
      obtain ⟨c, -, hc⟩ := List.mem_map.1 (hmem v (e ▸ by simp))
      exact hflip v _ (Or.inl hc.symm)
    rcases h.pathVertices_reached he with hS | ⟨w, hw, e'⟩
    · refine Or.inl fun w hw => ?_
      obtain ⟨h₁, h₂⟩ := (h.mem_ends_iff _).1 hS i _ (hmem w hw)
      exact ⟨fun e' => h₁ (hfl.symm.trans (congrArg κ e')),
        fun e' => h₂ ((hfl.symm.trans (congrArg κ e')).trans (hr w hw).1)⟩
    · obtain ⟨w, hw', rfl⟩ := List.mem_map.1 hw
      exact Or.inr ⟨w, hw', hinj (hfl.trans (e'.trans
        (hr w (e ▸ List.mem_append_left _ hw')).1.symm))⟩

end PathChain

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {N : ℕ} {M : CombinatorialMapB D V E F}
  {p : Fin 6 → Fin (N + 1) → D} {o q : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {R₀ κ₀ R₂ κ₂ : Type t} [Finite R₀] [Fintype κ₀] [Finite R₂] [Fintype κ₂]
  {S₀ : BandShape C R₀ κ₀} {S₂ : BandShape C R₂ κ₂} {Γ₀ Γ₂ : Set E} {j₀ : R₀ → D} {j₂ : R₂ → D}
  {disc₀ : κ₀ → F} {disc₂ : κ₂ → F} {pair₀ : R₀ → R₀} {pair₂ : R₂ → R₂} {root₀ : R₀} {root₂ : R₂}
  {l₀ : List R₀} {l₂ : List R₂} {sgn₀ : R₀ → Bool} {sgn₂ : R₂ → Bool}

open Classical in
/-- **The tree values of the bands along the two outer arcs differ by the braiding.** -/
theorem IsBraidSteps.exists_bandTreeValues
    (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
    (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
    (w : k) (h : IsBraidSteps M p)
    (hq : ∀ i (a : Fin N), q.1 (p i a.succ) = q.1 (p i a.castSucc))
    (hsgn₀ : ∀ b, q.1 (M.flip (j₀ b)) = sgn₀ b) (hsgn₂ : ∀ b, q.1 (M.flip (j₂ b)) = sgn₂ b)
    (hY : ∀ i a, Y (M.face (p i a)) = none)
    (hY' : ∀ i a, Y (M.face (M.flip (p i a))) = none ↔ 3 ≤ i)
    (hbD : ∀ f, Y f ≠ none → base.1 f ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)),
      p 1 0, M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0,
      M.flip (p 5 (Fin.last N)), M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))])
    (h₀ : IsBandIn S₀ M o base Y Γ₀ j₀ disc₀) (hs₀ : h₀.cutRim.IsCutSphere k C o base)
    (hΓ₀ : ∀ x, M.edge x ∈ Γ₀ ↔ (∀ v ∈ pathVertices p 3, x ≠ v ∧ x ≠ M.rot v) ∧
      x ≠ p 3 0 ∧ x ≠ M.flip (p 3 (Fin.last N)))
    (hpair₀ : ∀ b, pair₀ b ≠ b → M.flip (j₀ b) = j₀ (pair₀ b))
    (hpair₀' : ∀ b, pair₀ b = b → Y (M.face (M.flip (j₀ b))) ≠ none)
    (hone₀ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₀.next), q = q')
    (hroot₀ : j₀ root₀ = p 5 0)
    (hl₀ : l₀.map j₀ = ([5, 4, 2, 1, 0] : List (Fin 6)).flatMap (pathVertices p))
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔ (∀ v ∈ pathVertices p 5, x ≠ v ∧ x ≠ M.rot v) ∧
      x ≠ p 5 0 ∧ x ≠ M.flip (p 5 (Fin.last N)))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    (hone₂ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₂.next), q = q')
    (hroot₂ : j₂ root₂ = p 4 0)
    (hl₂ : l₂.map j₂ = ([4, 3, 1, 2, 0] : List (Fin 6)).flatMap (pathVertices p))
    {x : extendedSpace k C M o base.1 (leftDualColours Y)}
    (hx : x ∈ fixedNets k M o base.1 (leftDualColours Y)) :
    let B := treeColour (leftDualColours Y (M.face (M.flip (p 2 (Fin.last N))))) ⊗ 𝟙_ (Center C)
    let S := treeColour (leftDualColours Y (M.face (M.flip (p 1 (Fin.last N))))) ⊗ 𝟙_ (Center C)
    let A := treeColour (leftDualColours Y (M.face (M.flip (p 0 (Fin.last N))))) ⊗ 𝟙_ (Center C)
    ∃ (f₀ : 𝟙_ C ⟶ (B ⊗ (S ⊗ A)).1) (f₂ : 𝟙_ C ⟶ (S ⊗ (B ⊗ A)).1),
      IsBandTreeValue k r w S₀ pair₀ root₀ sgn₀ l₀ (spike (leaf nil) (spike (leaf nil) (leaf nil)))
          (fun g θ => h₀.bandNet hs₀ g θ r w x) (B ⊗ (S ⊗ A)) f₀ ∧
        IsBandTreeValue k r w S₂ pair₂ root₂ sgn₂ l₂
            (spike (leaf nil) (spike (leaf nil) (leaf nil)))
          (fun g θ => h₂.bandNet hs₂ g θ r w x) (S ⊗ (B ⊗ A)) f₂ ∧
        f₂ = f₀ ≫ ((α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom).f := by
  intro B S A
  -- first sides at the ends
  choose en hen hen' using h.exists_end_face
  obtain ⟨hf5, hv5⟩ := h.face_ne_and_vert_ne k hq hen' hen (leftDualColours Y)
    (Or.inr (rfl : (5 : Fin 6) = 5))
  have hv4 := h.vert_ne_middle k hq hen' hen (leftDualColours Y)
  let bs : {b : F → D // ∀ f, M.face (b f) = f} :=
    ⟨fun f => if f = M.face (p 5 0) then p 5 0 else
      if f = M.face (M.flip (p 5 (Fin.last N))) then M.flip (p 5 (Fin.last N)) else
        if Y f = none then en f else base.1 f, fun f => by
      beta_reduce
      split_ifs with h₁ h₂ h₃
      exacts [h₁.symm, h₂.symm, hen' f, base.2 f]⟩
  have hbsY : ∀ f, Y f ≠ none → base.1 f = bs.1 f := fun f hf => by
    have e₁ : f ≠ M.face (p 5 0) := fun e => hf (e ▸ hY 5 0)
    have e₂ : f ≠ M.face (M.flip (p 5 (Fin.last N))) := fun e =>
      hf (e ▸ (hY' 5 _).2 (by decide))
    simp [bs, e₁, e₂, hf]
  have hbS : ∀ f, bs.1 f ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)),
      p 1 0, M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0,
      M.flip (p 5 (Fin.last N)), M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))] :=
    fun f => by
    dsimp only [bs]
    split_ifs with h₁ h₂ h₃
    exacts [by simp, by simp, hen f, hbD f h₃]
  have hbf : ∀ f, M.face (base.1 f) = M.face (bs.1 f) := fun f => (base.2 f).trans (bs.2 f).symm
  have hbY := base_eq_of_leftDualColours_ne_none (base := base) (base' := bs) Y hbsY
  have hx' := extendedRebase_mem_fixedNets k hbf hbY hx
  have g₀' := h₀.rebase hbsY
  have t₀' : g₀'.cutRim.IsCutSphere k C o bs := h₀.cutRim.isCutSphere_rebase hs₀
  have g₂' := h₂.rebase hbsY
  have t₂' : g₂'.cutRim.IsCutSphere k C o bs := h₂.cutRim.isCutSphere_rebase hs₂
  -- the two sides
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, o₂, c₂, Z₂, ι₂, T₂, bB₂, hB₂, hBY₂, d₂, N₂, VN₂, EN₂, FN₂, _, K₂,
    μ₂, q₂, a₂, W₂, hc₂, hn₂, hZ₂, P₂, hd₂, hd₂', -, -, hsame,
    ⟨hmemΓ₂, hflip₂, hrot₂, hor₂⟩, hb₂⟩ :=
    g₂'.exists_braidSide hdim r w h hq (sgn := sgn₂) hsgn₂ hY hY' hbS t₂' (i := 5) (Or.inr rfl)
      (e := M.flip (p 5 (Fin.last N))) (e' := p 5 0) (Or.inr ⟨rfl, rfl⟩)
      (fun z => (hΓ₂ z).trans (and_congr_right fun _ => and_comm)) hpair₂ hpair₂' hone₂
      (b₀ := root₂)
      (by rw [hroot₂]; exact h.vert_ne_flip hv4)
  obtain rfl : c₂ = bB₂ := hsame ⟨by simp [bs, hf5.symm], by simp [bs]⟩
  obtain ⟨D₀, V₀, E₀, F₀, _, M₀, o₀, c₀, Z₀, ι₀, T₀, bB₀, hB₀, hBY₀, d₀, N₀, VN₀, EN₀, FN₀, _, K₀,
    μ₀, q₀, a₀, W₀, hc₀, hn₀, hZ₀, P₀, hd₀, hd₀', -, hoff, -, ⟨-, -, hrot₀, -⟩, hb₀⟩ :=
    g₀'.exists_braidSide hdim r w h hq (sgn := sgn₀) hsgn₀ hY hY' hbS t₀' (i := 3) (Or.inl rfl)
      (e := p 3 0) (e' := M.flip (p 3 (Fin.last N))) (Or.inl ⟨rfl, rfl⟩) hΓ₀ hpair₀ hpair₀' hone₀
      (b₀ := root₀) (by rw [hroot₀]; exact h.vert_ne_flip hv5)
  -- the evaluations
  obtain ⟨R₂', X₂, Y₂', J₂, _, Q₂, s₂, g₂, U₂, ν₂, m₂, A₂, f₂', hT₂, R₀', X₀, Y₀', J₀, _, Q₀, s₀,
      g₀, gg, U₀, ν₀, m₀, A₀, hg₀, hgY, f₀', hT₀, hA₂, hm₂, hz₂, hA₀, hm₀, hz₀, hmain⟩ :=
    h.exists_evaluations k (is := [4, 2, 1, 0]) (by decide) hq bs.2 hbS P₂ hd₂ hd₂' hc₂ hn₂ hZ₂
      P₀ hd₀ hd₀' hB₀ hBY₀ hoff
      hc₀ hn₀ hZ₀
  obtain ⟨q₀', q₂', heval⟩ := hmain
  have hinj₂ : Function.Injective fun z => ι₂ (μ₂ z) := (VertexChain.injective k P₂).comp
    hc₂.1.injective
  have hinj₀ : Function.Injective fun z => ι₀ (μ₀ z) := (VertexChain.injective k P₀).comp
    hc₀.1.injective
  -- the side whose first side is the middle arc
  obtain ⟨Γ₂', j₂', disc₂', hj₂', hsg₂, oB₂, k₂, hk₂⟩ := hb₂ a₂ (fun _ _ => rfl) (ν₂ (g₂ f₂'))
    (hz₂.trans hroot₂.symm) (hA₂.base_eq k a₂.2 f₂') (fun _ => rfl) (fun _ _ => rfl)
  have hS₂ : ∀ f, ι₂ (μ₂ (a₂.1 f)) ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
      M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
      M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))] := fun f => by
    rcases hc₂.2.2.2.2.2 f with e₁ | e₁
    · rw [e₁, show ι₂ ((M₂.rot⁻¹ * M₂.flip) d₂) = p 4 0 from M.rot.injective (by
        rw [← P₂.rot_apply k, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
          hd₂', h.rot_outer.2.2.1])]
      simp
    · rw [← e₁, ← P₂.base_eq k bs.2]
      exact hbS _
  have hsp : ∀ i : Fin 6, i ≠ 5 → ∀ a, M.edge (p i a) ∈ Γ₂ := fun i hi => h.edge_mem_spine hΓ₂ hi
  have hpre : ∀ i : Fin 6, i ≠ 5 → ∃ L : List N₂, L.map (fun z => ι₂ (μ₂ z)) = pathVertices p i :=
    fun i hi => by
      have key : ∀ l : List D, (∀ y ∈ l, M.edge y ∈ Γ₂) →
          ∃ L : List N₂, L.map (fun z => ι₂ (μ₂ z)) = l := fun l hl => by
        induction l with
        | nil => exact ⟨[], rfl⟩
        | cons y l ih =>
          obtain ⟨z, hz⟩ := hmemΓ₂ y (hl y List.mem_cons_self)
          obtain ⟨L, hL⟩ := ih fun y' hy' => hl y' (List.mem_cons_of_mem _ hy')
          exact ⟨z :: L, by rw [List.map_cons, hL]; exact congrArg (· :: l) hz⟩
      exact key _ fun y hy => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
        exact hsp i hi _
  obtain ⟨L₃, hL₃⟩ := hpre 3 (by decide)
  obtain ⟨L₄, hL₄⟩ := hpre 4 (by decide)
  obtain ⟨L₀, hL₀⟩ := hpre 0 (by decide)
  obtain ⟨L₁, hL₁⟩ := hpre 1 (by decide)
  obtain ⟨L₂, hL₂⟩ := hpre 2 (by decide)
  obtain rfl : m₂ = L₃ ++ (L₄ ++ (L₂ ++ (L₁ ++ L₀))) := List.map_injective_iff.2 hinj₂ (by
    refine (show m₂.map (fun z => ι₂ (μ₂ z)) = _ from hm₂).trans ?_
    simp [hL₀, hL₁, hL₂, hL₃, hL₄])
  obtain ⟨T₂', hT₂', hT₂eq⟩ : ∃ T', VertexChain k K₂ q₂ a₂.1 (leftDualColours W₂) Q₂ s₂ g₂ U₂ ν₂
      (L₄ ++ (L₃ ++ (L₁ ++ (L₂ ++ L₀)))) T' ∧ ∀ z, T' z = A₂ z := by
    rcases Nat.eq_zero_or_pos N with hN | hN
    · have he : ∀ {L : List N₂} {i}, L.map (fun z => ι₂ (μ₂ z)) = pathVertices p i → L = [] :=
        fun {L i} hL => by
          rw [← List.length_eq_zero_iff, ← List.length_map (f := fun z => ι₂ (μ₂ z)), hL]
          simp [pathVertices, hN]
      obtain rfl := he hL₀
      obtain rfl := he hL₁
      obtain rfl := he hL₂
      obtain rfl := he hL₃
      obtain rfl := he hL₄
      exact ⟨A₂, hA₂, fun _ => rfl⟩
    have hne : ∀ {L : List N₂} {i}, L.map (fun z => ι₂ (μ₂ z)) = pathVertices p i → L ≠ [] :=
      fun {L i} hL e => by
        subst e
        have := congrArg List.length hL
        simp [pathVertices] at this
        omega
    have hsep : ∀ {La Lb : List N₂} {i l : Fin 6}, i ≠ 5 → l ≠ 5 → i ≠ l →
        La.map (fun z => ι₂ (μ₂ z)) = pathVertices p l →
        Lb.map (fun z => ι₂ (μ₂ z)) = pathVertices p i →
        ∀ v ∈ Lb, ∀ u ∈ La, ∀ y ∈ [v, K₂.flip v, K₂.flip (K₂.rot v)], y ≠ u ∧ y ≠ K₂.rot u :=
      fun {La Lb i l} hi hl hil ha hb v hv u hu =>
        h.ne_of_path_ne hrot₂ hil (fun y _ _ => hflip₂ y) (hsp i hi) (hsp l hl)
          (hb ▸ List.mem_map_of_mem (f := fun z => ι₂ (μ₂ z)) hv)
          (ha ▸ List.mem_map_of_mem (f := fun z => ι₂ (μ₂ z)) hu)
    obtain ⟨Db, Vb, Eb, Fb, _, Mb, ob, bb, Zb, κb, Tb, Pb⟩ := h.exists_pathChain k hinj₂
      (fun y _ _ => hflip₂ y)
      hrot₂ hq hor₂ a₂.2 hS₂ (leftDualColours W₂) (hsp 4 (by decide)) hL₄
    obtain ⟨T', hT', hT'eq⟩ := VertexChain.exists_swap (a := L₃) (b := L₄) (c := L₂ ++ (L₁ ++ L₀))
      (by simpa [List.append_assoc] using hA₂)
      (by simp [hne hL₂]) Pb (hsep (by decide) (by decide) (by decide) hL₃ hL₄)
    obtain ⟨Dp, Vp, Ep, Fp, _, Mp, op, bp, Zp, κp, νp, bl, Tp, Tq, Hp, Hq, hbl, hιp, hTp⟩ :=
      hT'.exists_split (L₄ ++ L₃) (L₂ ++ (L₁ ++ L₀)) (by simp [List.append_assoc])
    have hflipp : ∀ i : Fin 6, (i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5) → ∀ y a,
        (ι₂ (μ₂ (κp y)) = p i a ∨ ι₂ (μ₂ (κp y)) = M.flip (p i a)) →
          ι₂ (μ₂ (κp (Mp.flip y))) = M.flip (ι₂ (μ₂ (κp y))) := fun i hi y a hy => by
      rw [Hp.flip_apply_of_mem k ((Hp.mem_range_iff k _).2 fun u hu => ?_), hflip₂]
      obtain ⟨s', hs'⟩ : ∃ s', M.flip (ι₂ (μ₂ (κp y))) = cond s' (p i a) (M.flip (p i a)) := by
        rcases hy with e | e
        exacts [⟨false, by rw [e]; rfl⟩, ⟨true, by rw [e, M.flip_flip]; rfl⟩]
      have hu' : ι₂ (μ₂ u) ∈ pathVertices p 4 ∨ ι₂ (μ₂ u) ∈ pathVertices p 3 := by
        rw [← hL₄, ← hL₃]
        rcases List.mem_append.1 hu with h' | h'
        exacts [Or.inl (List.mem_map_of_mem (f := fun z => ι₂ (μ₂ z)) h'),
          Or.inr (List.mem_map_of_mem (f := fun z => ι₂ (μ₂ z)) h')]
      obtain ⟨l, hl, hli, c, hc⟩ : ∃ l : Fin 6, l ≠ 5 ∧ l ≠ i ∧ ∃ c : Fin N,
          ι₂ (μ₂ u) = p l c.succ := by
        rcases hu' with h' | h' <;> obtain ⟨c, -, hc⟩ := List.mem_map.1 h'
        exacts [⟨4, by decide, hi.2.1.symm, c, hc.symm⟩, ⟨3, by decide, hi.1.symm, c, hc.symm⟩]
      have hfy : ι₂ (μ₂ (K₂.flip (κp y))) = cond s' (p i a) (M.flip (p i a)) := by rw [hflip₂, hs']
      have hru : ι₂ (μ₂ (K₂.rot u)) = M.flip (p l c.castSucc) := by
        rw [hrot₂ u (by rw [hc, (h.inner l c).2, M.edge_flip_eq]; exact hsp l hl _), hc,
          (h.inner l c).2]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [e, hc] at hfy
        exact hli (congrArg Prod.fst (h.bijective.1 (a₁ := (l, c.succ, true))
          (a₂ := (i, a, s')) hfy))
      · rw [e, hru] at hfy
        exact hli (congrArg Prod.fst
          (h.bijective.1 (a₁ := (l, c.castSucc, false)) (a₂ := (i, a, s')) hfy))
    obtain ⟨B₂, B₁, hB, hB₂, hB₁⟩ := List.map_eq_append_iff.1 hbl
    obtain ⟨B₁, B₀, rfl, hB₁', hB₀'⟩ := List.map_eq_append_iff.1 hB₁
    subst hB
    have hrotp : ∀ y, M.edge (M.rot (ι₂ (μ₂ (κp y)))) ∈ Γ₂ →
        ι₂ (μ₂ (κp (Mp.rot y))) = M.rot (ι₂ (μ₂ (κp y))) := fun y hy =>
      (congrArg (fun z => ι₂ (μ₂ z)) (Hp.rot_apply k y)).trans (hrot₂ _ hy)
    have hB₁map : B₁.map (fun z => ι₂ (μ₂ (κp z))) = pathVertices p 1 := by
      rw [← hL₁, ← hB₁', List.map_map]; rfl
    have hB₂map : B₂.map (fun z => ι₂ (μ₂ (κp z))) = pathVertices p 2 := by
      rw [← hL₂, ← hB₂, List.map_map]; rfl
    obtain ⟨Dc, Vc, Ec, Fc, _, Mc, oc, bc, Zc, κc, Tc, Pc⟩ := h.exists_pathChain k
      (K := Mp) (κ := fun z => ι₂ (μ₂ (κp z))) (Γ := Γ₂)
      (hinj₂.comp (VertexChain.injective k Hp)) (i := 1) (hflipp 1 (by decide)) hrotp hq
      (fun y => by rw [Hp.orientation_eq k, hor₂])
      (Hp.face_base' k a₂.2) (fun f => by rw [← Hp.base_eq k a₂.2]; exact hS₂ _) Zp
      (hsp 1 (by decide)) hB₁map
    have hsep₁₂ : ∀ v ∈ B₁, ∀ u ∈ B₂, ∀ y ∈ [v, Mp.flip v, Mp.flip (Mp.rot v)],
        y ≠ u ∧ y ≠ Mp.rot u := fun v hv u hu =>
      h.ne_of_path_ne (K := Mp) (κ := fun z => ι₂ (μ₂ (κp z))) (Γ := Γ₂) hrotp
        (by decide : (1 : Fin 6) ≠ 2) (hflipp 1 (by decide)) (hsp 1 (by decide))
        (hsp 2 (by decide)) (hB₁map ▸ List.mem_map_of_mem (f := fun z => ι₂ (μ₂ (κp z))) hv)
        (hB₂map ▸ List.mem_map_of_mem (f := fun z => ι₂ (μ₂ (κp z))) hu)
    obtain ⟨U, hU, hUeq⟩ := VertexChain.exists_swap (a := B₂) (b := B₁) (c := B₀)
      (by simpa [List.append_assoc] using Hq)
      (fun e => hne hL₀ (by rw [← hB₀', e, List.map_nil])) Pc hsep₁₂
    refine ⟨U ∘ₗ Tp, ?_, fun z => ?_⟩
    · rw [show ν₂ = κp ∘ νp from funext hιp]
      have H := Hp.trans hU
      simp only [List.map_append, hB₂, hB₁', hB₀', List.append_assoc] at H
      exact H
    · rw [LinearMap.comp_apply, hUeq, ← hTp, hT'eq]
  have hlist₂ : l₂.map j₂' = L₄ ++ (L₃ ++ (L₁ ++ (L₂ ++ L₀))) :=
    List.map_injective_iff.2 hinj₂ (by
      rw [List.map_map]
      refine (List.map_congr_left fun b _ => hj₂' b).trans (hl₂.trans ?_)
      simp [hL₀, hL₁, hL₂, hL₃, hL₄])
  obtain ⟨hy₂, hval₂⟩ := hk₂ _ hx'
  -- the side whose first side is an outer arc
  have hface₀ : leftDualColours W₀ (K₀.face (ν₀ (gg f₀'))) = none := by
    rw [← (hA₀.face_eq_iff k (g₀ f₀') _).1 (hg₀ f₀'), hA₀.colour_eq k a₀.2 f₀']
    exact hT₀.ordinary
  let bd : {b : FN₀ → N₀ // ∀ f, K₀.face (b f) = f} :=
    ⟨Function.update a₀.1 (K₀.face (ν₀ (gg f₀'))) (ν₀ (gg f₀')), fun f => by
      by_cases e : f = K₀.face (ν₀ (gg f₀'))
      · rw [e, Function.update_self]
      · rw [Function.update_of_ne e, a₀.2]⟩
  have hbdY : ∀ f, W₀ f ≠ none → a₀.1 f = bd.1 f := fun f hf =>
    (Function.update_of_ne (fun e => hf (by
      rw [e]
      exact Option.map_eq_none_iff.1 hface₀)) _ _).symm
  have hbdf : ∀ f, K₀.face (a₀.1 f) = K₀.face (bd.1 f) := fun f => (a₀.2 f).trans (bd.2 f).symm
  have hbdY' := base_eq_of_leftDualColours_ne_none (base := a₀) (base' := bd) W₀ hbdY
  obtain ⟨Γ₀', j₀', disc₀', hj₀', hsg₀, oB₀, k₀, hk₀⟩ := hb₀ bd hbdY (ν₀ (gg f₀'))
    (hz₀.trans hroot₀.symm) (by simp only [bd, Function.update_self]) hbdf hbdY'
  have hkeep : ∀ f, bd.1 f ∈ Set.range ν₀ := fun f => by
    by_cases e : f = K₀.face (ν₀ (gg f₀'))
    · exact ⟨gg f₀', by rw [e]; simp only [bd, Function.update_self]⟩
    refine (hA₀.mem_range_iff k _).2 fun v hv => ?_
    rw [show bd.1 f = a₀.1 f by simp only [bd]; exact Function.update_of_ne e _ _]
    have hS : ι₀ (μ₀ (a₀.1 f)) ∈ [p 0 0, p 3 0, p 4 0, p 5 0, M.flip (p 0 (Fin.last N)), p 1 0,
        M.flip (p 4 (Fin.last N)), M.flip (p 1 (Fin.last N)), p 2 0, M.flip (p 5 (Fin.last N)),
        M.flip (p 3 (Fin.last N)), M.flip (p 2 (Fin.last N))] := by
      rcases hc₀.2.2.2.2.2 f with e₁ | e₁
      · rw [e₁, show ι₀ ((M₀.rot⁻¹ * M₀.flip) d₀) = M.flip (p 5 (Fin.last N)) from
          M.rot.injective (by
            rw [← P₀.rot_apply k, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
              hd₀', h.rot_right.2.1])]
        simp
      · rw [← e₁]
        by_cases e₂ : M₀.face (μ₀ (a₀.1 f)) = M₀.face d₀
        · rw [e₂, hc₀.2.2.1, hd₀]
          simp
        by_cases e₃ : M₀.face (μ₀ (a₀.1 f)) = M₀.face (M₀.flip d₀)
        · rw [e₃, hc₀.2.2.2.1, hd₀']
          simp
        rw [← hoff _ e₂ e₃, ← P₀.base_eq k bs.2]
        exact hbS _
    obtain ⟨i, hi, hv'⟩ := List.mem_flatMap.1 (show ι₀ (μ₀ v) ∈
      ([5, 4, 2, 1, 0] : List (Fin 6)).flatMap (pathVertices p) by
        rw [List.flatMap_cons, ← hm₀]; exact List.mem_map_of_mem hv)
    have hne3 : i ≠ 3 := fun e => by rw [e] at hi; exact absurd hi (by decide)
    obtain ⟨c, -, hc⟩ := List.mem_map.1 hv'
    obtain ⟨h₁, h₂⟩ := (h.mem_ends_iff _).1 hS i _ hv'
    refine ⟨fun e => h₁ (by rw [e]), fun e => h₂ ?_⟩
    rw [e, hrot₀ v (by
      rw [← hc, (h.inner i c).2, M.edge_flip_eq]; exact h.edge_mem_spine hΓ₀ hne3 _)]
  obtain ⟨cd, Td, hcd, hcdY, hAd, hcomm⟩ := hA₀.exists_rebase bd.2 hbdf hbdY' hkeep
  obtain rfl : cd = gg := by
    funext f
    by_cases hf : U₀ f = none
    · have hff : K₀.face (ν₀ (g₀ f)) = K₀.face (ν₀ (g₀ f₀')) :=
        k₀.eq_of_none _ _ (Option.map_eq_none_iff.1 ((hA₀.colour_eq k a₀.2 f).trans hf))
          (Option.map_eq_none_iff.1 ((hA₀.colour_eq k a₀.2 f₀').trans hT₀.ordinary))
      obtain rfl : f = f₀' := by
        rw [← hA₀.face_base' k a₀.2 f, ← hA₀.face_base' k a₀.2 f₀']
        exact (hA₀.face_eq_iff k _ _).2 hff
      refine VertexChain.injective k hAd ((hAd.base_eq k bd.2 f).symm.trans ?_)
      rw [(hAd.face_eq_iff k (cd f) (gg f)).1 ((hcd f).symm.trans (hg₀ f))]
      simp only [bd, Function.update_self]
    · exact (hcdY f hf).symm.trans (hgY f hf)
  have hlist₀ : l₀.map j₀' = m₀ := List.map_injective_iff.2 hinj₀ (by
    rw [List.map_map]
    refine Eq.trans ?_ (hl₀.trans hm₀.symm)
    exact List.map_congr_left fun b _ => hj₀' b)
  obtain ⟨hy₀, hval₀⟩ := hk₀ _ hx'
  -- the values
  refine ⟨evalTree k s₀ hT₀ (Td (w ^ N • extendedRebase k q₀ hbdf hbdY'
      (extendedEraseEdgeNet k hc₀ hn₀ (extendedPrecomp
        (fun f => eqToHom (congrArg discSource (hZ₀ f)))
        (extendedRebase k o₀ hB₀ hBY₀ (T₀ (extendedReorient k M o q bs.1 (leftDualColours Y)
          (extendedRebase k o hbf hbY x)))))))) ≫
      eqToHom (congrArg (·.1) q₀'), _, ?_, ?_, rfl⟩
  · refine ⟨N₀, VN₀, EN₀, FN₀, ‹_›, K₀, oB₀, bd, W₀, Γ₀', j₀', disc₀', k₀, q₀, hsg₀, ⟨_, hy₀⟩,
      fun g θ => (hval₀ g θ).trans ?_, R₀', X₀, Y₀', J₀, ‹_›, Q₀, s₀, _, U₀, ν₀, Td, f₀', hT₀, q₀',
      hlist₀.symm ▸ hAd, ?_⟩
    · exact h₀.bandNet_rebase r hbsY g₀' hs₀ t₀' g θ w x
    · exact congrArg (fun z => evalTree k s₀ hT₀ (Td z) ≫ eqToHom (congrArg (·.1) q₀'))
        ((extendedReorient k K₀ q₀ oB₀ bd.1 (leftDualColours W₀)).symm_apply_apply _).symm
  · refine ⟨N₂, VN₂, EN₂, FN₂, ‹_›, K₂, oB₂, a₂, W₂, Γ₂', j₂', disc₂', k₂, q₂, hsg₂, ⟨_, hy₂⟩,
      fun g θ => (hval₂ g θ).trans ?_, R₂', X₂, Y₂', J₂, ‹_›, Q₂, s₂, g₂, U₂, ν₂, T₂', f₂', hT₂,
      q₂'.symm, hlist₂.symm ▸ hT₂', ?_⟩
    · exact h₂.bandNet_rebase r hbsY g₂' hs₂ t₂' g θ w x
    refine Eq.trans ?_ (congrArg (fun z => evalTree k s₂ hT₂ (T₂' z) ≫
      eqToHom (congrArg (·.1) q₂'.symm))
        ((extendedReorient k K₂ q₂ oB₂ a₂.1 (leftDualColours W₂)).symm_apply_apply _).symm)
    rw [hT₂eq]
    have hself : ∀ {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
        (a : Orientation M') (b : F' → D') (W : F' → Option (Center C))
        (hb : ∀ f, M'.face (b f) = M'.face (b f)) (hY : ∀ f, W f ≠ none → b f = b f)
        (y : extendedSpace k C M' a b W), extendedRebase k a hb hY y = y :=
      fun a b W hb hY y => (extendedRebase k a hb hY).injective
        (extendedRebase_trans hb hY hb hY y)
    simp only [map_smul, Linear.smul_comp]
    refine congrArg (w ^ N • ·) ?_
    refine Eq.trans ?_ (congrArg (fun z => evalTree k s₂ hT₂ (A₂ z) ≫
      eqToHom (congrArg (·.1) q₂'.symm)) (hself q₂ a₂.1 _ _ _ _).symm)
    refine Eq.trans ?_ (congrArg (fun z => evalTree k s₂ hT₂ (A₂ (extendedEraseEdgeNet k hc₂ hn₂
      (extendedPrecomp (fun f => eqToHom (congrArg discSource (hZ₂ f))) z))) ≫
      eqToHom (congrArg (·.1) q₂'.symm)) (hself o₂ _ _ _ _ _).symm)
    rw [← hcomm, heval]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    simp only [Center.comp_f, Center.eqToHom_f, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
    rfl

end ShortProofs.TuraevViroExtended
