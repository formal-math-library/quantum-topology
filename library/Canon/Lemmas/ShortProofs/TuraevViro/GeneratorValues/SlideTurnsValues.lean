/-
The tree values of two bands on a sphere whose spines differ by a slide.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandValueSmul
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRegions
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SlideTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets

/-!
# Slides on a sphere

Let the union of two spines on a sphere be subdivided edges with a triangle among them, and let
each band leave out one side of the triangle.  Forward moves leave the union alone, where the
ordinary cells are the triangle and the cell across its first side, so on the image of the cylinder
operator the tree values of the functionals of the two bands differ by the associator.

## Main results

* `IsSlideTurns.exists_reducedBands`: the paths and the bands after forward moves.
* `IsSlideTurns.exists_bandTreeValues`: **the two tree values**.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

attribute [local instance] Reduction.finite

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ₁ Γ₂ : Set E}
  {o p : Orientation M} {tw : D → D} {lL lQ lr : List D} {L L' P Q Q' : D} {Ps Δ : List D}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {Rm₁ κ₁ Rm₂ κ₂ : Type t} [Finite Rm₁] [Fintype κ₁] [Finite Rm₂] [Fintype κ₂]
  {S₁ : BandShape C Rm₁ κ₁} {S₂ : BandShape C Rm₂ κ₂} {j₁ : Rm₁ → D} {j₂ : Rm₂ → D}
  {disc₁ : κ₁ → F} {disc₂ : κ₂ → F} {pair₁ : Rm₁ → Rm₁} {pair₂ : Rm₂ → Rm₂} {b₁ : Rm₁} {b₂ : Rm₂}

open Classical in
/-- **The bands and the paths after forward moves.**  The union of the two spines is full and
joined in a sphere, some side of the first band lies at the cell between the paths, and the discs
begin off the points inside the edges. -/
theorem IsSlideTurns.exists_reducedBands
    (h : IsSlideTurns M Γ p tw lL lQ lr L L' Ps Q Q' Δ)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hf : IsFullSpine M {f | Y f = none} Γ) (hA : ∀ d, M.edge d ∉ Γ → Y (M.face d) = none)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hbase : ∀ f, Y f ≠ none → ∀ v ∈ lL ++ lQ ++ lr, M.vert (base.1 f) ≠ M.vert v)
    (hΓ₁ : ∀ x, M.edge x ∈ Γ₁ ↔
      M.edge x ∈ Γ ∧ (∀ v ∈ lL, x ≠ v ∧ x ≠ tw v) ∧ x ≠ L' ∧ x ≠ L)
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔
      M.edge x ∈ Γ ∧ (∀ v ∈ lQ, x ≠ v ∧ x ≠ tw v) ∧ x ≠ Q ∧ x ≠ Q')
    (h₁ : IsBandIn S₁ M o base Y Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    (hroot₁ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₁.next), q = q')
    (hv₁ : M.vert (j₁ b₁) ≠ M.vert (M.flip (j₁ b₁)))
    (hpair₁ : ∀ b, pair₁ b ≠ b → M.flip (j₁ b) = j₁ (pair₁ b))
    (hpair₁' : ∀ b, pair₁ b = b → Y (M.face (M.flip (j₁ b))) ≠ none)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hroot₂ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₂.next), q = q')
    (hv₂ : M.vert (j₂ b₂) ≠ M.vert (M.flip (j₂ b₂)))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    (hside : ∃ b, j₁ b ∈ Ps ++ [Q])
    {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    ∃ (X : Reduction M {f | Y f = none} Γ) (o' p' : Orientation X.map)
      (base' : {b : X.Cell → X.Dart // ∀ f, X.map.face (b f) = f}) (ψ : X.Cell → F)
      (kL kQ kr es : List X.Dart) (e₁ e₁' e₃ e₃' : X.Dart) (Δ₁ Δ₂ : Set X.Edge)
      (k₁ : Rm₁ → X.Dart) (k₂ : Rm₂ → X.Dart) (dk₁ : κ₁ → X.Cell) (dk₂ : κ₂ → X.Cell)
      (g₁ : IsBandIn S₁ X.map o' base' (fun f => Y (ψ f)) Δ₁ k₁ dk₁)
      (hg₁ : g₁.cutRim.IsCutSphere k C o' base')
      (g₂ : IsBandIn S₂ X.map o' base' (fun f => Y (ψ f)) Δ₂ k₂ dk₂)
      (hg₂ : g₂.cutRim.IsCutSphere k C o' base') (n : ℕ)
      (y : extendedSpace k C X.map o' base'.1 (leftDualColours fun f => Y (ψ f))),
      y ∈ fixedNets k X.map o' base'.1 (leftDualColours fun f => Y (ψ f)) ∧
      (∀ z, p'.1 z = p.1 (X.dartBelow z)) ∧
      (kL.map X.dartBelow = lL ∧ kQ.map X.dartBelow = lQ ∧ kr.map X.dartBelow = lr) ∧
      (X.dartBelow e₁ = L ∧ X.dartBelow e₁' = L' ∧ es.map X.dartBelow = Ps ∧
        X.dartBelow e₃ = Q ∧ X.dartBelow e₃' = Q') ∧
      ((∀ b, X.dartBelow (k₁ b) = j₁ b) ∧ ∀ b, X.dartBelow (k₂ b) = j₂ b) ∧
      IsSlidePaths X.map p' base'.1 kL kQ kr e₁ e₁' es e₃ e₃' ∧
      IsPathBand S₁ pair₁ b₁ X.map (fun f => Y (ψ f)) Δ₁ k₁ kL e₁' e₁ ∧
      IsPathBand S₂ pair₂ b₂ X.map (fun f => Y (ψ f)) Δ₂ k₂ kQ e₃ e₃' ∧
      (∀ g θ, h₁.bandFunctional hs₁ g θ r.1 w x = w ^ n * g₁.bandNet hg₁ g θ r w y) ∧
      ∀ g θ, h₂.bandFunctional hs₂ g θ r.1 w x = w ^ n * g₂.bandNet hg₂ g θ r w y := by
  obtain ⟨ν, hrim⟩ := exists_isCutRim (A := {f | Y f = none}) hA
  have hne : Γ.Nonempty := ⟨_, h.ends_mem L (by simp)⟩
  obtain ⟨X, -, hX, -, -⟩ := hrim.exists_reduced_of_graph hf hconn hχ hne hjoin
  obtain ⟨p', kL, kQ, kr, es, e₁, e₁', e₃, e₃', hp', ⟨hkL, hkQ, hkr⟩,
    ⟨he₁, he₁', hes, he₃, he₃'⟩, hrot, hwalk, hface, hslide⟩ := h.exists_isSlidePaths X hX
  obtain ⟨o', base', ψ, n, hR, -, hA', -, hb⟩ :=
    X.reduces.exists_readsBands (k := k) (C := C) hdim o base
  obtain ⟨T, -, hTb⟩ := hR
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  have hnone : ∀ y, Y (ψ (X.map.face y)) = none ↔ Y (M.face (X.dartBelow y)) = none := fun y => by
    rw [show Y (M.face (X.dartBelow y)) = none ↔ M.face (X.dartBelow y) ∈ {f | Y f = none}
      from Iff.rfl, ← X.reduces.mem_cells, X.reduces.face_apply, hA']
    rfl
  obtain ⟨Δ₁, k₁, dk₁, g₁, hg₁, hm₁, hk₁, -, hval₁⟩ :=
    hTb Y (fun _ => Iff.rfl) S₁ Γ₁ j₁ disc₁ h₁ (fun d hd => by
      obtain ⟨y, rfl⟩ := M.edge_surjective d
      exact ((hΓ₁ y).1 hd).1) hs₁
  obtain ⟨Δ₂, k₂, dk₂, g₂, hg₂, hm₂, hk₂, -, hval₂⟩ :=
    hTb Y (fun _ => Iff.rfl) S₂ Γ₂ j₂ disc₂ h₂ (fun d hd => by
      obtain ⟨y, rfl⟩ := M.edge_surjective d
      exact ((hΓ₂ y).1 hd).1) hs₂
  -- the spines after the moves
  have hmem : ∀ {Θ : Set E} {Θ' : Set X.Edge} {l : List X.Dart} {e e' : X.Dart},
      (∀ v ∈ l, X.dartBelow (X.map.rot v) = tw (X.dartBelow v)) →
      (∀ y, X.map.edge y ∈ Θ' ↔ M.edge (X.dartBelow y) ∈ Θ) →
      (∀ y, M.edge y ∈ Θ ↔ M.edge y ∈ Γ ∧ (∀ v ∈ l.map X.dartBelow, y ≠ v ∧ y ≠ tw v) ∧
        y ≠ X.dartBelow e ∧ y ≠ X.dartBelow e') →
      ∀ y, X.map.edge y ∈ Θ' ↔
        (∀ v ∈ l, y ≠ v ∧ y ≠ X.map.rot v) ∧ y ≠ e ∧ y ≠ e' := by
    intro Θ Θ' l e e' hl hm hΘ y
    rw [hm, hΘ, and_iff_right ((hX _).1 ⟨y, rfl⟩)]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hinj.ne_iff]
    refine and_congr_left' (forall₂_congr fun v hv => ?_)
    rw [← hl v hv, hinj.ne_iff]
  have hmem₁ := hmem (fun v hv => hrot v (by simp [hv])) hm₁ (l := kL) (e := e₁') (e' := e₁)
    (by simpa only [hkL, he₁, he₁'] using hΓ₁)
  have hmem₂ := hmem (fun v hv => hrot v (by simp [hv])) hm₂ (l := kQ) (e := e₃) (e' := e₃')
    (by simpa only [hkQ, he₃, he₃'] using hΓ₂)
  -- the ordinary cells are those of the first side
  have hoff : ∀ z, X.map.edge z ∉ Δ₁ →
      X.map.face z = X.map.face e₁' ∨ X.map.face z = X.map.face e₁ := fun z hz => by
    by_cases h' : z = e₁' ∨ z = e₁
    · rcases h' with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    obtain ⟨n₁, n₂⟩ := not_or.1 h'
    by_contra hcon
    refine hz ((hmem₁ z).2 ⟨fun v hv => ⟨fun e => hcon ?_, fun e => hcon ?_⟩, n₁, n₂⟩)
    · exact hface v hv z (by simp [e])
    · exact hface v hv z (by simp [e])
  have hnext : ∀ b,
      (X.map.face (k₁ b) = X.map.face e₁' ∨ X.map.face (k₁ b) = X.map.face e₁) →
      X.map.face (k₁ (S₁.next b)) = X.map.face e₁' ∨
        X.map.face (k₁ (S₁.next b)) = X.map.face e₁ := fun b hb' => by
    obtain ⟨m, hm, hm'⟩ := g₁.cutRim.next b
    rw [show k₁ (S₁.next b) = X.map.flip (X.map.rot (X.map.rot^[m] (k₁ b))) by
      rw [← Function.iterate_succ_apply' (f := ⇑X.map.rot), ← hm, X.map.flip_flip], face_flip_rot]
    cases m with
    | zero => exact hb'
    | succ m => exact hoff _ (hm' m (Nat.lt_succ_self m))
  obtain ⟨b₀, hk⟩ : ∃ b₀, k₁ b₀ ∈ es ++ [e₃] := by
    obtain ⟨b₀, hb₀⟩ := hside
    refine ⟨b₀, (List.mem_map_of_injective hinj).1 ?_⟩
    simpa [hk₁, hes, he₃] using hb₀
  have hcyc : ∀ b, X.map.face (k₁ b) = X.map.face e₁' ∨ X.map.face (k₁ b) = X.map.face e₁ :=
    fun b => by
      obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq
        (Quotient.exact (hroot₁ (Quotient.mk _ b₀) (Quotient.mk _ b)))
      subst hm
      induction m with
      | zero =>
        rw [pow_zero, Equiv.Perm.one_apply]
        refine Or.inl ((mem_walk_iff X.map _ _).1 ?_)
        rcases List.mem_append.1 hk with he | he
        · exact hwalk.1 _ he
        · rw [List.mem_singleton.1 he]
          exact hwalk.2
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hnext _ ih
  have hcell : ∀ y, Y (ψ (X.map.face y)) = none →
      X.map.face y = X.map.face e₁' ∨ X.map.face y = X.map.face e₁ := fun y hy => by
    by_cases hyΔ : X.map.edge y ∈ Δ₁
    · obtain ⟨b, rfl⟩ := g₁.cutRim.mem_range.2 ⟨hy, hyΔ⟩
      exact hcyc b
    · exact hoff y hyΔ
  have hlistVert : ∀ f, Y (ψ f) ≠ none → ∀ v ∈ kL ++ kQ ++ kr,
      X.map.vert (base'.1 f) ≠ X.map.vert v := fun f hf' v hv e => by
    refine hbase _ hf' (X.dartBelow v) ?_ ?_
    · rw [← hkL, ← hkQ, ← hkr, ← List.map_append, ← List.map_append]
      exact List.mem_map_of_mem hv
    · rw [← hb f hf']
      exact (X.reduces.vert_eq_iff _ _).1 e
  -- first sides at the ends
  let bs : {b : X.Cell → X.Dart // ∀ f, X.map.face (b f) = f} :=
    ⟨fun f => if Y (ψ f) = none then (if f = X.map.face e₁' then e₁' else e₁) else base'.1 f,
      fun f => by
        dsimp only
        split_ifs with e e'
        · exact e'.symm
        · have := hcell (base'.1 f) (by rw [base'.2]; exact e)
          rw [base'.2] at this
          exact (this.resolve_left e').symm
        · exact base'.2 f⟩
  have hbs : ∀ f, Y (ψ f) ≠ none → base'.1 f = bs.1 f := fun f hf' => by simp [bs, hf']
  have hbsY : ∀ f, leftDualColours (fun f => Y (ψ f)) f ≠ none → base'.1 f = bs.1 f :=
    fun f hf' => hbs f fun e => hf' (Option.map_eq_none_iff.2 e)
  have hM : IsSlidePaths X.map p' bs.1 kL kQ kr e₁ e₁' es e₃ e₃' := by
    refine hslide bs.1 fun f v hv => ?_
    have he : ∀ {y : X.Dart} {d : D}, X.dartBelow y = d → d ∈ [L, L', Q, Q'] →
        y ≠ v ∧ y ≠ X.map.rot v := fun {y d} hy hd => by
      have := h.ends_ne d hd (X.dartBelow v) (by
        rw [← hkL, ← hkQ, ← hkr, ← List.map_append, ← List.map_append]
        exact List.mem_map_of_mem hv)
      rw [← hrot v hv, ← hy, hinj.ne_iff, hinj.ne_iff] at this
      exact this
    simp only [bs]
    split_ifs with e e'
    · exact he he₁' (by simp)
    · exact he he₁ (by simp)
    · exact ⟨fun e' => hlistVert f e v hv (congrArg _ e'),
        fun e' => hlistVert f e v hv ((congrArg _ e').trans (X.map.vert_rot_eq v))⟩
  have hcell₂ : ∀ y, Y (ψ (X.map.face y)) = none →
      X.map.face y = X.map.face e₃ ∨ X.map.face y = X.map.face e₃' := fun y hy => by
    have h₃ := (mem_walk_iff X.map _ _).1 hwalk.2
    have h₃' : X.map.face e₃' = X.map.face e₁ :=
      (hcell e₃' (g₂.cutRim.face_mem _ fun e => ((hmem₂ _).1 e).2.2 rfl)).resolve_left
        fun e => hM.face_ne.2 (h₃.trans e.symm)
    rw [h₃, h₃']
    exact hcell y hy
  -- the two bands
  have hband : ∀ {R κ : Type t} [Finite R] {S : BandShape C R κ} {pair : R → R} {b₀ : R}
      {j : R → D} {Δ' : Set X.Edge} {j' : R → X.Dart} {l : List X.Dart} {e e' : X.Dart},
      (∀ y, X.map.edge y ∈ Δ' ↔ (∀ v ∈ l, y ≠ v ∧ y ≠ X.map.rot v) ∧ y ≠ e ∧ y ≠ e') →
      (∀ y, Y (ψ (X.map.face y)) = none →
        X.map.face y = X.map.face e ∨ X.map.face y = X.map.face e') →
      (∀ b, X.dartBelow (j' b) = j b) → (∀ b, pair b ≠ b → M.flip (j b) = j (pair b)) →
      (∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) →
      (∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S.next), q = q') →
      M.vert (j b₀) ≠ M.vert (M.flip (j b₀)) →
      IsPathBand S pair b₀ X.map (fun f => Y (ψ f)) Δ' j' l e e' := by
    intro R κ _ S pair b₀ j Δ' j' l e e' hΔ hc hj hp hp' hroot hv
    refine ⟨hΔ, fun y _ => ?_, hc, fun b hb => hinj ?_, fun b hb => ?_, hroot, ?_⟩
    · exact (hf.face_or _ ((hX _).1 ⟨y, rfl⟩)).imp (hnone y).2 fun e =>
        (hnone _).2 (by rw [X.flip_apply]; exact e)
    · rw [X.flip_apply, hj, hj, hp b hb]
    · rw [Ne, hnone, X.flip_apply, hj]
      exact hp' b hb
    · rw [Ne, X.reduces.vert_eq_iff, X.flip_apply, hj]
      exact hv
  have hz : stateNetEquiv k M o base Y r x ∈ fixedNets k M o base.1 (leftDualColours Y) :=
    stateNetEquiv_mem_fixedNets k M o base Y r hdim hx
  set y₀ := T (leftDualColours Y) (leftDualColours_eq_none_iff fun _ => Iff.rfl) ⟨_, hz⟩
  refine ⟨X, o', p', bs, ψ, kL, kQ, kr, es, e₁, e₁', e₃, e₃', Δ₁, Δ₂, k₁, k₂, dk₁, dk₂,
    g₁.rebase hbs, g₁.cutRim.isCutSphere_rebase hg₁, g₂.rebase hbs,
    g₂.cutRim.isCutSphere_rebase hg₂, n,
    extendedRebase k o' (fun f => (base'.2 f).trans (bs.2 f).symm) hbsY y₀.1,
    extendedRebase_mem_fixedNets k _ _ y₀.2, hp', ⟨hkL, hkQ, hkr⟩,
    ⟨he₁, he₁', hes, he₃, he₃'⟩, ⟨hk₁, hk₂⟩, hM,
    hband hmem₁ hcell hk₁ hpair₁ hpair₁' hroot₁ hv₁,
    hband hmem₂ hcell₂ hk₂ hpair₂ hpair₂' hroot₂ hv₂, fun g θ => ?_, fun g θ => ?_⟩
  · rw [g₁.bandNet_rebase r hbs (g₁.rebase hbs) hg₁ _ g θ w]
    simpa only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hval₁ g θ r w ⟨_, hz⟩
  · rw [g₂.bandNet_rebase r hbs (g₂.rebase hbs) hg₂ _ g θ w]
    simpa only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply] using hval₂ g θ r w ⟨_, hz⟩

open Classical in
/-- **The tree values of bands whose spines differ by a slide differ by the associator.**  The
spines of the bands are the union `Γ` without the first and without the third side of the triangle,
the union is full and joined in a sphere, and the discs begin off the points inside the edges. -/
theorem IsSlideTurns.exists_bandTreeValues (h : IsSlideTurns M Γ p tw lL lQ lr L L' [P] Q Q' Δ)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hf : IsFullSpine M {f | Y f = none} Γ) (hA : ∀ d, M.edge d ∉ Γ → Y (M.face d) = none)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hbase : ∀ f, Y f ≠ none → ∀ v ∈ lL ++ lQ ++ lr, M.vert (base.1 f) ≠ M.vert v)
    (hΓ₁ : ∀ x, M.edge x ∈ Γ₁ ↔
      M.edge x ∈ Γ ∧ (∀ v ∈ lL, x ≠ v ∧ x ≠ tw v) ∧ x ≠ L' ∧ x ≠ L)
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔
      M.edge x ∈ Γ ∧ (∀ v ∈ lQ, x ≠ v ∧ x ≠ tw v) ∧ x ≠ Q ∧ x ≠ Q')
    (h₁ : IsBandIn S₁ M o base Y Γ₁ j₁ disc₁) (hs₁ : h₁.cutRim.IsCutSphere k C o base)
    (hroot₁ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₁.next), q = q')
    (hv₁ : M.vert (j₁ b₁) ≠ M.vert (M.flip (j₁ b₁)))
    (hpair₁ : ∀ b, pair₁ b ≠ b → M.flip (j₁ b) = j₁ (pair₁ b))
    (hpair₁' : ∀ b, pair₁ b = b → Y (M.face (M.flip (j₁ b))) ≠ none)
    {sgn₁ : Rm₁ → Bool} (hsgn₁ : ∀ b, p.1 (M.flip (j₁ b)) = sgn₁ b)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hroot₂ : ∀ q q' : Quotient (Equiv.Perm.SameCycle.setoid S₂.next), q = q')
    (hv₂ : M.vert (j₂ b₂) ≠ M.vert (M.flip (j₂ b₂)))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    {sgn₂ : Rm₂ → Bool} (hsgn₂ : ∀ b, p.1 (M.flip (j₂ b)) = sgn₂ b)
    {a r₀ c q : TreeShape} (hq : q.len 0 ≠ 0)
    {l₁ : List Rm₁} {σ₁ τ₁ : Rm₁ → Rm₁} {d₁ : Rm₁ → κ₁}
    (hT₁ : IsTreePathShape { S₁ with sign := sgn₁ } pair₁ l₁ b₁
      (q.append (spike (spike a r₀) c)) σ₁ τ₁ d₁)
    (hl₁ : l₁.map j₁ = lQ ++ lr) (hP : j₁ (q.last σ₁ b₁) = P)
    {l₂ : List Rm₂} {σ₂ τ₂ : Rm₂ → Rm₂} {d₂ : Rm₂ → κ₂}
    (hT₂ : IsTreePathShape { S₂ with sign := sgn₂ } pair₂ l₂ b₂
      (q.append (spike a (spike r₀ c))) σ₂ τ₂ d₂)
    (hl₂ : l₂.map j₂ = lL ++ lr) (hL : j₂ (q.last σ₂ b₂) = L)
    {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    let z₁ := fun b => treeColour (leftDualColours (fun i => some (S₁.colour i)) (d₁ b))
    let z₂ := fun b => treeColour (leftDualColours (fun i => some (S₂.colour i)) (d₂ b))
    let ρ := q.last σ₁ b₁
    let posR := σ₁ (a.last σ₁ (σ₁ (σ₁ ρ)))
    ∃ (f₁ : 𝟙_ C ⟶ ((q.append (spike (spike a r₀) c)).block σ₁ z₁ b₁).1)
      (f₂ : 𝟙_ C ⟶ ((q.append (spike a (spike r₀ c))).block σ₂ z₂ b₂).1)
      (e : q.block σ₁ z₁ b₁ ⊗ (a.block σ₁ z₁ (σ₁ (σ₁ ρ)) ⊗ (r₀.block σ₁ z₁ posR ⊗
          c.block σ₁ z₁ (σ₁ (r₀.last σ₁ posR)))) =
        q.block σ₂ z₂ b₂ ⊗ (spike a (spike r₀ c)).block σ₂ z₂ (q.last σ₂ b₂)),
      IsBandTreeValue k r w S₁ pair₁ b₁ sgn₁ l₁ (q.append (spike (spike a r₀) c))
          (fun g θ => h₁.bandFunctional hs₁ g θ r.1 w x) _ f₁ ∧
        IsBandTreeValue k r w S₂ pair₂ b₂ sgn₂ l₂ (q.append (spike a (spike r₀ c)))
          (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) _ f₂ ∧
        w ^ lL.length • f₂ = w ^ lQ.length • (f₁ ≫
          ((appendIso σ₁ z₁ q (spike (spike a r₀) c) b₁).hom ≫
            q.block σ₁ z₁ b₁ ◁ (α_ _ _ _).hom ≫ eqToHom e ≫
              (appendIso σ₂ z₂ q (spike a (spike r₀ c)) b₂).inv).f) := by
  intro z₁ z₂ ρ posR
  obtain ⟨X, o', p', base', ψ, kL, kQ, kr, es, e₁, e₁', e₃, e₃', Δ₁, Δ₂, k₁, k₂, dk₁, dk₂, g₁,
    hg₁, g₂, hg₂, n, y, hy, hp', ⟨hkL, hkQ, hkr⟩, ⟨he₁, -, hes, -, -⟩, ⟨hk₁, hk₂⟩, hM, hB₁, hB₂,
    hval₁, hval₂⟩ := h.exists_reducedBands (pair₁ := pair₁) (pair₂ := pair₂) (b₁ := b₁) (b₂ := b₂)
      hdim r w hf hA hconn hχ hjoin hbase hΓ₁ hΓ₂ h₁ hs₁ hroot₁ hv₁ hpair₁ hpair₁' h₂ hs₂ hroot₂
      hv₂ hpair₂ hpair₂' ⟨q.last σ₁ b₁, by simp [hP]⟩ hx
  obtain ⟨e₂, rfl, he₂⟩ := List.map_eq_singleton_iff.1 hes
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  obtain ⟨f₁, f₂, e, hf₁, hf₂, hff⟩ := exists_slide_bandTreeValues hdim r w g₁ hg₁ g₂ hg₂ hM hB₁ hB₂
    (sgn₁ := sgn₁) (fun b => by rw [hp', X.flip_apply, hk₁, hsgn₁])
    (sgn₂ := sgn₂) (fun b => by rw [hp', X.flip_apply, hk₂, hsgn₂]) hq hT₁
    (List.map_injective_iff.2 hinj (by
      rw [List.map_map, List.map_append, hkQ, hkr, ← hl₁]
      exact List.map_congr_left fun b _ => hk₁ b))
    (hinj (by rw [hk₁, hP, he₂])) hT₂
    (List.map_injective_iff.2 hinj (by
      rw [List.map_map, List.map_append, hkL, hkr, ← hl₂]
      exact List.map_congr_left fun b _ => hk₂ b))
    (hinj (by rw [hk₂, hL, he₁])) hy
  refine ⟨w ^ n • f₁, w ^ n • f₂, e, ?_, ?_, ?_⟩
  · simpa only [← hval₁] using hf₁.smul (w ^ n)
  · simpa only [← hval₂] using hf₂.smul (w ^ n)
  · rw [← hkL, ← hkQ, List.length_map, List.length_map, smul_comm (w ^ kL.length),
      hff, Linear.smul_comp, smul_comm (w ^ kQ.length)]

end ShortProofs.TuraevViroExtended
