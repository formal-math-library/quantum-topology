/-
The tree values of the two pants in a decomposition that reduces to the paths of a braiding.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandValueSmul
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidBandValues
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidReduction
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutRegions
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ReduceBand
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StateNets

/-!
# The braiding on the tree values of two pairs of pants

Let three circles and the three arcs of a braiding be six subdivided paths covering a spine of a
sphere, with the orders of the braiding among the spine darts.  The spines without one of the
outer arcs are the rims of two pairs of pants.  Forward moves leave the paths alone, so on the
image of the cylinder operator the tree values of the functionals of the two bands differ by the
braiding of the colours of the inner circles.

## Main results

* `IsBraidTurns.exists_bandTreeValues`: **the two tree values**.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (leftDualColours)

section Lists

variable {R D : Type t} {N : ℕ} {p : Fin 6 → Fin (N + 1) → D}

/-- The lists of the steps behind the first ones, read from the far ends, are the steps at the
inner points. -/
theorem map_rimSides_of_paths {C : Type u} [Category.{v} C] [MonoidalCategory C] {κ : Type t}
    {S : BandShape C R κ} {j : R → D} {arcs : List (List R)} {cs : List κ} {is : List (Fin 6)}
    (h : (rimPaths S arcs cs).map (List.map j) = is.map fun i => List.ofFn (p i)) :
    (rimSides S arcs cs).map j = is.flatMap (pathVertices p) := by
  unfold rimSides
  rw [List.map_flatten, List.map_map, List.flatMap_def]
  refine congrArg List.flatten ?_
  calc (rimPaths S arcs cs).map (List.map j ∘ fun A => A.tail.reverse)
      = ((rimPaths S arcs cs).map (List.map j)).map fun A => A.tail.reverse := by
        rw [List.map_map]
        exact List.map_congr_left fun A _ => by simp [List.map_tail]
    _ = is.map (pathVertices p) := by
        rw [h, List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, pathVertices, List.ofFn_succ, List.tail_cons]
        rw [List.map_reverse, List.ofFn_eq_map]

end Lists

section Steps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {N : ℕ} {p : Fin 6 → Fin (N + 1) → D}

/-- An orientation with all steps forward. -/
theorem exists_orientation_paths (hp : Function.Bijective fun x : Fin 6 × Fin (N + 1) × Bool =>
      cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1))) :
    ∃ q : Orientation M, ∀ i a, q.1 (p i a) = true := by
  let e := Equiv.ofBijective _ hp
  refine ⟨⟨fun x => (e.symm x).2.2, fun x => ?_⟩, fun i a => ?_⟩
  · obtain ⟨⟨i, a, s⟩, rfl⟩ := e.surjective x
    have : M.flip (e (i, a, s)) = e (i, a, !s) := by
      cases s <;> simp [e, M.flip_flip]
    beta_reduce
    rw [this, e.symm_apply_apply, e.symm_apply_apply]
  · show (e.symm (e (i, a, true))).2.2 = true
    rw [e.symm_apply_apply]

variable {Γ : Set E}

/-- The spine without one path in the words of the inner and the end steps of that path. -/
theorem IsBraidSteps.mem_spine_iff (h : IsBraidSteps M p) {i : Fin 6} (x : D) :
    (∀ a, x ≠ p i a ∧ x ≠ M.flip (p i a)) ↔
      (∀ v ∈ pathVertices p i, x ≠ v ∧ x ≠ M.rot v) ∧
        x ≠ p i 0 ∧ x ≠ M.flip (p i (Fin.last N)) := by
  constructor
  · intro hx
    refine ⟨fun v hv => ?_, (hx 0).1, (hx _).2⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    exact ⟨(hx _).1, (h.inner i a).2 ▸ (hx _).2⟩
  · rintro ⟨hin, h0, hl⟩ a
    have hmem : ∀ b : Fin N, p i b.succ ∈ pathVertices p i := fun b =>
      List.mem_map.2 ⟨b, List.mem_reverse.2 (List.mem_finRange _), rfl⟩
    refine ⟨?_, ?_⟩
    · induction a using Fin.cases with
      | zero => exact h0
      | succ a => exact (hin _ (hmem a)).1
    · induction a using Fin.lastCases with
      | last => exact hl
      | cast a => exact (h.inner i a).2 ▸ (hin _ (hmem a)).2

/-- The signs along the paths of a pair of pants, for an orientation with all steps forward. -/
theorem IsPantsRim.rimSign_eq {R κ : Type t} {S : BandShape C R κ} {pair : R → R} {b₀ : R}
    {A₁ A₂ CL CR CU : List R} {cL cR cU : κ}
    (hR : IsPantsRim S pair b₀ A₁ A₂ CL CR CU cL cR cU) {j : R → D}
    (hp : Function.Injective fun x : Fin 6 × Fin (N + 1) × Bool =>
      cond x.2.2 (p x.1 x.2.1) (M.flip (p x.1 x.2.1)))
    {is : List (Fin 6)} (hpaths :
      [A₁, A₂, CL, CR, CU].map (List.map j) = is.map fun i => List.ofFn (p i))
    (hpair : ∀ b, pair b ≠ b → M.flip (j b) = j (pair b))
    (hne : ∀ b ∈ A₁ ++ A₂, pair b ≠ b) {q : Orientation M} (hq : ∀ i a, q.1 (p i a) = true)
    (b : R) : q.1 (M.flip (j b)) = rimSign pair [A₁, A₂] b := by
  have hfwd : ∀ b ∈ A₁ ++ A₂ ++ CL ++ CR ++ CU, ∃ i a, j b = p i a := fun b hb => by
    obtain ⟨L, hL, hbL⟩ : ∃ L ∈ [A₁, A₂, CL, CR, CU], b ∈ L := by simpa [or_assoc] using hb
    have := List.mem_map_of_mem (f := List.map j) hL
    rw [hpaths] at this
    obtain ⟨i, -, hi⟩ := List.mem_map.1 this
    have hb' : j b ∈ List.ofFn (p i) := hi ▸ List.mem_map_of_mem hbL
    exact ⟨i, (List.mem_ofFn.1 hb').imp fun a e => e.symm⟩
  have hflat : [A₁, A₂].flatten = A₁ ++ A₂ := by simp
  have hcov := hR.cover b
  rw [rimSign, hflat]
  rcases List.mem_append.1 hcov with hb | hb
  · obtain ⟨i, a, e⟩ := hfwd b hb
    have : b ∉ (A₁ ++ A₂).map pair := fun h => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
      obtain ⟨i', a', e'⟩ := hfwd c (by simp only [List.mem_append] at hc ⊢; tauto)
      rw [← hpair c (hne c hc), e'] at e
      exact Bool.false_ne_true (congrArg (·.2.2)
        (hp (a₁ := (i', a', false)) (a₂ := (i, a, true)) e))
    rw [e, q.2, hq]
    simpa using this
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨i, a, e⟩ := hfwd c (by simp only [List.mem_append] at hc ⊢; tauto)
    rw [← hpair c (hne c hc), M.flip_flip, e, hq]
    simpa using hb

end Steps

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

attribute [local instance] Reduction.finite

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {Γ Γ₀ Γ₂ : Set E} {N : ℕ}
  {p : Fin 6 → Fin (N + 1) → D} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  {R₀ R₂ κ₀ κ₂ : Type t} [Finite R₀] [Finite R₂] [Fintype κ₀] [Fintype κ₂]
  {S₀ : BandShape C R₀ κ₀} {S₂ : BandShape C R₂ κ₂} {j₀ : R₀ → D} {j₂ : R₂ → D}
  {disc₀ : κ₀ → F} {disc₂ : κ₂ → F}
  {pair₀ : R₀ → R₀} {pair₂ : R₂ → R₂} {root₀ : R₀} {root₂ : R₂}
  {A₁ A₂ CL CR CU : List R₀} {A₁' A₂' CL' CR' CU' : List R₂}
  {d₀ d₁ d₂ : κ₀} {c₀ c₁ c₂ : κ₂}

/-- **The tree values of the two pairs of pants differ by the braiding.**  The spine of the six
paths is full and joined in a sphere, the discs begin at the marked points, and the bands along
the spines without the paths `3` and `5` are pairs of pants along the others. -/
theorem IsBraidTurns.exists_bandTreeValues (h : IsBraidTurns M Γ p)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) (w : k)
    (hf : IsFullSpine M {f | Y f = none} Γ) (hA : ∀ d, M.edge d ∉ Γ → Y (M.face d) = none)
    (hconn : ∀ d d', M.component d = M.component d')
    (hχ : ∀ d, M.componentEulerChar (M.component d) = 2)
    (hjoin : ∀ v w, OnSpine M Γ v → OnSpine M Γ w → Relation.ReflTransGen
      (fun a b => ∃ d, M.edge d ∈ Γ ∧ M.vert d = a ∧ M.vert (M.flip d) = b) v w)
    (hbase : ∀ f, Y f ≠ none → ∃ i : Fin 6, i.1 < 3 ∧ M.vert (base.1 f) = M.vert (p i 0))
    (hY : ∀ i a, Y (M.face (p i a)) = none)
    (hY' : ∀ i a, Y (M.face (M.flip (p i a))) = none ↔ 3 ≤ i)
    (hΓ₀ : ∀ x, M.edge x ∈ Γ₀ ↔ ∃ i, i ≠ 3 ∧ ∃ a, x = p i a ∨ x = M.flip (p i a))
    (hΓ₂ : ∀ x, M.edge x ∈ Γ₂ ↔ ∃ i, i ≠ 5 ∧ ∃ a, x = p i a ∨ x = M.flip (p i a))
    (h₀ : IsBandIn S₀ M o base Y Γ₀ j₀ disc₀) (hs₀ : h₀.cutRim.IsCutSphere k C o base)
    (hR₀ : IsPantsRim S₀ pair₀ root₀ A₁ A₂ CL CR CU d₂ d₁ d₀)
    (hpaths₀ : [A₁, A₂, CL, CR, CU].map (List.map j₀) =
      ([5, 4, 2, 1, 0] : List (Fin 6)).map fun i => List.ofFn (p i))
    (hpair₀ : ∀ b, pair₀ b ≠ b → M.flip (j₀ b) = j₀ (pair₀ b))
    (hpair₀' : ∀ b, pair₀ b = b → Y (M.face (M.flip (j₀ b))) ≠ none)
    (h₂ : IsBandIn S₂ M o base Y Γ₂ j₂ disc₂) (hs₂ : h₂.cutRim.IsCutSphere k C o base)
    (hR₂ : IsPantsRim S₂ pair₂ root₂ A₁' A₂' CL' CR' CU' c₁ c₂ c₀)
    (hpaths₂ : [A₁', A₂', CL', CR', CU'].map (List.map j₂) =
      ([4, 3, 1, 2, 0] : List (Fin 6)).map fun i => List.ofFn (p i))
    (hpair₂ : ∀ b, pair₂ b ≠ b → M.flip (j₂ b) = j₂ (pair₂ b))
    (hpair₂' : ∀ b, pair₂ b = b → Y (M.face (M.flip (j₂ b))) ≠ none)
    {x : extendedStateSpace k C M o base Y}
    (hx : x ∈ LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)) :
    let z : κ₂ → Center C := fun i => treeColour (leftDualColours (fun i => some (S₂.colour i)) i)
    let B := z c₂ ⊗ 𝟙_ (Center C)
    let S := z c₁ ⊗ 𝟙_ (Center C)
    let A := z c₀ ⊗ 𝟙_ (Center C)
    ∃ (f₀ : 𝟙_ C ⟶ (B ⊗ (S ⊗ A)).1) (f₂ : 𝟙_ C ⟶ (S ⊗ (B ⊗ A)).1),
      IsBandTreeValue k r w S₀ pair₀ root₀ (rimSign pair₀ [A₁, A₂])
          (rimSides S₀ [A₁, A₂] [d₂, d₁, d₀]) (spike (leaf nil) (spike (leaf nil) (leaf nil)))
          (fun g θ => h₀.bandFunctional hs₀ g θ r.1 w x) (B ⊗ (S ⊗ A)) f₀ ∧
        IsBandTreeValue k r w S₂ pair₂ root₂ (rimSign pair₂ [A₁', A₂'])
            (rimSides S₂ [A₁', A₂'] [c₁, c₂, c₀])
            (spike (leaf nil) (spike (leaf nil) (leaf nil)))
          (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) (S ⊗ (B ⊗ A)) f₂ ∧
        f₂ = f₀ ≫ ((α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom).f := by
  classical
  intro z B S A
  obtain ⟨ν, hrim⟩ := exists_isCutRim (A := {f | Y f = none}) hA
  have hne : Γ.Nonempty := ⟨_, (h.edge_mem (p 0 0)).2 ⟨0, 0, Or.inl rfl⟩⟩
  obtain ⟨X, -, hX, hX₃, -⟩ := hrim.exists_reduced_of_graph hf hconn hχ hne hjoin
  obtain ⟨p', hp', hP⟩ := h.exists_isBraidSteps X hX
  obtain ⟨o', base', ψ, n, hR, hψ, hA', -, hb⟩ :=
    X.reduces.exists_readsBands (k := k) (C := C) hdim o base
  have hinj : Function.Injective X.dartBelow := X.reduces.injective
  have hflip : ∀ i a, X.dartBelow (X.map.flip (p' i a)) = M.flip (p i a) := fun i a => by
    rw [X.flip_apply, hp']
  -- colours of the cells above
  have hnone : ∀ y, Y (ψ (X.map.face y)) = none ↔ Y (M.face (X.dartBelow y)) = none := fun y => by
    rw [show Y (M.face (X.dartBelow y)) = none ↔ M.face (X.dartBelow y) ∈ {f | Y f = none}
      from Iff.rfl, ← X.reduces.mem_cells, X.reduces.face_apply, hA']
    rfl
  -- the marked points are the ends
  have hend : ∀ y, (∃ i : Fin 6, i.1 < 3 ∧ M.vert (X.dartBelow y) = M.vert (p i 0)) →
      y ∈ [p' 0 0, p' 3 0, p' 4 0, p' 5 0, X.map.flip (p' 0 (Fin.last N)), p' 1 0,
        X.map.flip (p' 4 (Fin.last N)), X.map.flip (p' 1 (Fin.last N)), p' 2 0,
        X.map.flip (p' 5 (Fin.last N)), X.map.flip (p' 3 (Fin.last N)),
        X.map.flip (p' 2 (Fin.last N))] := by
    rintro y ⟨i, hi, hy⟩
    rw [← hp' i 0, ← X.reduces.vert_eq_iff] at hy
    obtain ⟨m, hm⟩ := ((X.map.vert_eq_iff _ _).1 hy.symm).exists_nat_pow_eq
    have key : ∀ m : ℕ, (X.map.rot ^ m) (p' i 0) ∈
        [p' 0 0, p' 3 0, p' 4 0, p' 5 0, X.map.flip (p' 0 (Fin.last N)), p' 1 0,
          X.map.flip (p' 4 (Fin.last N)), X.map.flip (p' 1 (Fin.last N)), p' 2 0,
          X.map.flip (p' 5 (Fin.last N)), X.map.flip (p' 3 (Fin.last N)),
          X.map.flip (p' 2 (Fin.last N))] := fun m => by
      induction m with
      | zero =>
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert hi; fin_cases i <;> simp) with
          rfl | rfl | rfl <;> simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := hP.rot_outer
        obtain ⟨l₁, l₂, l₃⟩ := hP.rot_left
        obtain ⟨r₁, r₂, r₃, r₄⟩ := hP.rot_right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
        rcases ih with e | e | e | e | e | e | e | e | e | e | e | e <;>
          simp [e, o₁, o₂, o₃, o₄, o₅, l₁, l₂, l₃, r₁, r₂, r₃, r₄]
    exact hm ▸ key m
  obtain ⟨q, hq⟩ := exists_orientation_paths hP.bijective
  obtain ⟨T, -, hTb⟩ := hR
  have hsub : ∀ {Δ : Set E} {c : Fin 6}, (∀ x, M.edge x ∈ Δ ↔
      ∃ i, i ≠ c ∧ ∃ a, x = p i a ∨ x = M.flip (p i a)) → Δ ⊆ Γ := fun {Δ c} hΔ d hd => by
    obtain ⟨y, rfl⟩ := M.edge_surjective d
    obtain ⟨i, -, a, ha⟩ := (hΔ y).1 hd
    exact (h.edge_mem y).2 ⟨i, a, ha⟩
  obtain ⟨Γ₀', j₀', d₀', h₀', hs₀', hm₀, hj₀, hd₀, hv₀⟩ :=
    hTb Y (fun _ => Iff.rfl) S₀ Γ₀ j₀ disc₀ h₀ (hsub hΓ₀) hs₀
  obtain ⟨Γ₂', j₂', d₂', h₂', hs₂', hm₂, hj₂, hd₂, hv₂⟩ :=
    hTb Y (fun _ => Iff.rfl) S₂ Γ₂ j₂ disc₂ h₂ (hsub hΓ₂) hs₂
  have hmem : ∀ {Δ : Set E} {Δ' : Set X.Edge} {c : Fin 6},
      (∀ y, X.map.edge y ∈ Δ' ↔ M.edge (X.dartBelow y) ∈ Δ) →
      (∀ y, M.edge y ∈ Δ ↔ ∃ i, i ≠ c ∧ ∃ a, y = p i a ∨ y = M.flip (p i a)) →
      ∀ y, X.map.edge y ∈ Δ' ↔ (∀ v ∈ pathVertices p' c, y ≠ v ∧ y ≠ X.map.rot v) ∧
        y ≠ p' c 0 ∧ y ≠ X.map.flip (p' c (Fin.last N)) := by
    intro Δ Δ' c hm hΔ y
    rw [hm, hΔ, ← hP.mem_spine_iff]
    constructor
    · rintro ⟨i, hi, a, ha⟩ b
      obtain ⟨s, e⟩ : ∃ s, y = cond s (p' i a) (X.map.flip (p' i a)) := by
        rcases ha with ha | ha
        exacts [⟨true, hinj (ha.trans (hp' i a).symm)⟩,
          ⟨false, hinj (ha.trans (hflip i a).symm)⟩]
      exact ⟨fun e' => hi (congrArg (·.1)
          (hP.bijective.1 (a₁ := (i, a, s)) (a₂ := (c, b, true)) (e.symm.trans e'))),
        fun e' => hi (congrArg (·.1)
          (hP.bijective.1 (a₁ := (i, a, s)) (a₂ := (c, b, false)) (e.symm.trans e')))⟩
    · intro hne'
      obtain ⟨⟨i, a, s⟩, rfl⟩ := hP.bijective.2 y
      refine ⟨i, fun e => ?_, a, ?_⟩
      · subst e
        cases s
        exacts [(hne' a).2 rfl, (hne' a).1 rfl]
      · cases s
        exacts [Or.inr (hflip i a), Or.inl (hp' i a)]
  have hup : ∀ {R : Type t} {j : R → D} {j' : R → X.Dart} {Ls : List (List R)} {is : List (Fin 6)},
      (∀ b, X.dartBelow (j' b) = j b) → Ls.map (List.map j) = is.map (fun i => List.ofFn (p i)) →
      Ls.map (List.map j') = is.map fun i => List.ofFn (p' i) := by
    intro R j j' Ls is hj e
    refine List.map_injective_iff.2 (List.map_injective_iff.2 hinj) ?_
    rw [List.map_map, List.map_map]
    refine Eq.trans ?_ (e.trans (List.map_congr_left fun i _ => ?_))
    · refine List.map_congr_left fun L _ => ?_
      simp only [Function.comp_apply, List.map_map]
      exact List.map_congr_left fun b _ => hj b
    · rw [Function.comp_apply, List.map_ofFn]
      exact congrArg List.ofFn (funext fun a => (hp' i a).symm)
  have hpairX : ∀ {R : Type t} {pair : R → R} {j : R → D} {j' : R → X.Dart},
      (∀ b, X.dartBelow (j' b) = j b) → (∀ b, pair b ≠ b → M.flip (j b) = j (pair b)) →
      (∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) →
      (∀ b, pair b ≠ b → X.map.flip (j' b) = j' (pair b)) ∧
        ∀ b, pair b = b → Y (ψ (X.map.face (X.map.flip (j' b)))) ≠ none := by
    intro R pair j j' hj hp₁ hp₂
    exact ⟨fun b hb => hinj (by rw [X.flip_apply, hj, hj, hp₁ b hb]),
      fun b hb => by rw [Ne, hnone, X.flip_apply, hj]; exact hp₂ b hb⟩
  have hne' : ∀ {R : Type t} {pair : R → R} {j : R → D} {L M' : List R} {i i' : Fin 6},
      (∀ b, pair b = b → Y (M.face (M.flip (j b))) ≠ none) →
      L.map j = List.ofFn (p i) → M'.map j = List.ofFn (p i') → 3 ≤ i → 3 ≤ i' →
      ∀ b ∈ L ++ M', pair b ≠ b := by
    intro R pair j L M' i i' hp₂ eL eM hi hi' b hb hb'
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨a, ha⟩ := List.mem_ofFn.1 (eL ▸ List.mem_map_of_mem (f := j) hb)
      exact hp₂ b hb' (by rw [← ha]; exact (hY' i a).2 hi)
    · obtain ⟨a, ha⟩ := List.mem_ofFn.1 (eM ▸ List.mem_map_of_mem (f := j) hb)
      exact hp₂ b hb' (by rw [← ha]; exact (hY' i' a).2 hi')
  have hpath₀ := hup hj₀ hpaths₀
  have hpath₂ := hup hj₂ hpaths₂
  obtain ⟨hpX₀, hpX₀'⟩ := hpairX hj₀ hpair₀ hpair₀'
  obtain ⟨hpX₂, hpX₂'⟩ := hpairX hj₂ hpair₂ hpair₂'
  obtain ⟨eA₁, eA₂, -, -, -⟩ :
      A₁.map j₀' = List.ofFn (p' 5) ∧ A₂.map j₀' = List.ofFn (p' 4) ∧
        CL.map j₀' = List.ofFn (p' 2) ∧ CR.map j₀' = List.ofFn (p' 1) ∧
        CU.map j₀' = List.ofFn (p' 0) := by simpa using hpath₀
  obtain ⟨eA₁', eA₂', eCL, eCR, eCU⟩ :
      A₁'.map j₂' = List.ofFn (p' 4) ∧ A₂'.map j₂' = List.ofFn (p' 3) ∧
        CL'.map j₂' = List.ofFn (p' 1) ∧ CR'.map j₂' = List.ofFn (p' 2) ∧
        CU'.map j₂' = List.ofFn (p' 0) := by simpa using hpath₂
  obtain ⟨eM₁, eM₂, -⟩ : A₁.map j₀ = List.ofFn (p 5) ∧ A₂.map j₀ = List.ofFn (p 4) ∧ _ := by
    simpa using hpaths₀
  obtain ⟨eM₁', eM₂', -⟩ : A₁'.map j₂ = List.ofFn (p 4) ∧ A₂'.map j₂ = List.ofFn (p 3) ∧ _ := by
    simpa using hpaths₂
  have hsgn₀ := hR₀.rimSign_eq hP.bijective.1 hpath₀ hpX₀
    (hne' hpair₀' eM₁ eM₂ (by decide) (by decide)) hq
  have hsgn₂ := hR₂.rimSign_eq hP.bijective.1 hpath₂ hpX₂
    (hne' hpair₂' eM₁' eM₂' (by decide) (by decide)) hq
  have hroot₀ : j₀' root₀ = p' 5 0 := by
    have := congrArg List.head? eA₁
    simpa [List.head?_map, hR₀.head, List.ofFn_succ] using this
  have hroot₂ : j₂' root₂ = p' 4 0 := by
    have := congrArg List.head? eA₁'
    simpa [List.head?_map, hR₂.head, List.ofFn_succ] using this
  have hl₀ : (rimSides S₀ [A₁, A₂] [d₂, d₁, d₀]).map j₀' =
      ([5, 4, 2, 1, 0] : List (Fin 6)).flatMap (pathVertices p') :=
    map_rimSides_of_paths (by simpa [rimPaths, hR₀.side] using hpath₀)
  have hl₂ : (rimSides S₂ [A₁', A₂'] [c₁, c₂, c₀]).map j₂' =
      ([4, 3, 1, 2, 0] : List (Fin 6)).flatMap (pathVertices p') :=
    map_rimSides_of_paths (by simpa [rimPaths, hR₂.side] using hpath₂)
  have hz : stateNetEquiv k M o base Y r x ∈ fixedNets k M o base.1 (leftDualColours Y) :=
    stateNetEquiv_mem_fixedNets k M o base Y r hdim hx
  obtain ⟨g₀, g₂, hg₀, hg₂, hgg⟩ := hP.exists_bandTreeValues hdim r w (o := o') (q := q)
    (Y := fun f => Y (ψ f)) (base := base')
    (sgn₀ := rimSign pair₀ [A₁, A₂]) (sgn₂ := rimSign pair₂ [A₁', A₂'])
    (fun i a => (hq i _).trans (hq i _).symm) hsgn₀ hsgn₂
    (fun i a => (hnone _).2 (by rw [hp']; exact hY i a))
    (fun i a => (hnone _).trans (by rw [hflip]; exact hY' i a))
    (fun f hf' => hend _ (by rw [hb f hf']; exact hbase _ hf'))
    h₀' hs₀' (hmem hm₀ hΓ₀) hpX₀ hpX₀' hR₀.subdivided.root_cycle hroot₀ hl₀
    h₂' hs₂' (hmem hm₂ hΓ₂) hpX₂ hpX₂' hR₂.subdivided.root_cycle hroot₂ hl₂
    (x := (T (leftDualColours Y) (leftDualColours_eq_none_iff fun _ => Iff.rfl) ⟨_, hz⟩).1)
    (T _ _ ⟨_, hz⟩).2
  -- the discs across the last steps of the circles
  have hface : ∀ {c : κ₂} {L : List R₂} {i : Fin 6}, S₂.side c = L.reverse →
      L.map j₂' = List.ofFn (p' i) →
      leftDualColours (fun f => Y (ψ f)) (X.map.face (X.map.flip (p' i (Fin.last N)))) =
        leftDualColours (fun i => some (S₂.colour i)) c := by
    intro c L i hc e
    have hl : p' i (Fin.last N) ∈ L.map j₂' := e ▸ List.mem_ofFn.2 ⟨_, rfl⟩
    obtain ⟨b, hb', hb''⟩ := List.mem_map.1 hl
    have hm : X.map.flip (j₂' b) ∈ walk X.map (base'.1 (d₂' c)) := by
      rw [← h₂'.side_eq c, hc]
      exact List.mem_map.2 ⟨b, List.mem_reverse.2 hb', rfl⟩
    rw [hb''] at hm
    rw [((mem_walk_iff X.map _ _).1 hm).trans (base'.2 _)]
    exact congrArg (Option.map _) (h₂'.colour_eq c)
  obtain ⟨sL, sR, sU⟩ := hR₂.side
  have main : ∀ {u v t : Option (Center C)},
      u = leftDualColours (fun i => some (S₂.colour i)) c₂ →
      v = leftDualColours (fun i => some (S₂.colour i)) c₁ →
      t = leftDualColours (fun i => some (S₂.colour i)) c₀ →
      let B' := treeColour u ⊗ 𝟙_ (Center C)
      let S' := treeColour v ⊗ 𝟙_ (Center C)
      let A' := treeColour t ⊗ 𝟙_ (Center C)
      ∀ (f₀ : 𝟙_ C ⟶ (B' ⊗ (S' ⊗ A')).1) (f₂ : 𝟙_ C ⟶ (S' ⊗ (B' ⊗ A')).1),
      IsBandTreeValue k r w S₀ pair₀ root₀ (rimSign pair₀ [A₁, A₂])
          (rimSides S₀ [A₁, A₂] [d₂, d₁, d₀]) (spike (leaf nil) (spike (leaf nil) (leaf nil)))
          (fun g θ => h₀.bandFunctional hs₀ g θ r.1 w x) (B' ⊗ (S' ⊗ A')) f₀ →
      IsBandTreeValue k r w S₂ pair₂ root₂ (rimSign pair₂ [A₁', A₂'])
          (rimSides S₂ [A₁', A₂'] [c₁, c₂, c₀]) (spike (leaf nil) (spike (leaf nil) (leaf nil)))
          (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) (S' ⊗ (B' ⊗ A')) f₂ →
      f₂ = f₀ ≫ ((α_ B' S' A').inv ≫ (β_ B' S').hom ▷ A' ≫ (α_ S' B' A').hom).f →
      ∃ (f₀ : 𝟙_ C ⟶ (B ⊗ (S ⊗ A)).1) (f₂ : 𝟙_ C ⟶ (S ⊗ (B ⊗ A)).1),
        IsBandTreeValue k r w S₀ pair₀ root₀ (rimSign pair₀ [A₁, A₂])
            (rimSides S₀ [A₁, A₂] [d₂, d₁, d₀]) (spike (leaf nil) (spike (leaf nil) (leaf nil)))
            (fun g θ => h₀.bandFunctional hs₀ g θ r.1 w x) (B ⊗ (S ⊗ A)) f₀ ∧
          IsBandTreeValue k r w S₂ pair₂ root₂ (rimSign pair₂ [A₁', A₂'])
              (rimSides S₂ [A₁', A₂'] [c₁, c₂, c₀])
              (spike (leaf nil) (spike (leaf nil) (leaf nil)))
              (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) (S ⊗ (B ⊗ A)) f₂ ∧
          f₂ = f₀ ≫ ((α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom).f := by
    rintro _ _ _ rfl rfl rfl B' S' A' f₀ f₂ e₀ e₂ e
    exact ⟨f₀, f₂, e₀, e₂, e⟩
  refine main (hface sR eCR) (hface sL eCL) (hface sU eCU) (w ^ n • g₀) (w ^ n • g₂) ?_ ?_
    (by rw [hgg, Linear.smul_comp])
  · have e : (fun g θ => h₀.bandFunctional hs₀ g θ r.1 w x) = fun g θ => w ^ n *
        h₀'.bandNet hs₀' g θ r w (T (leftDualColours Y)
          (leftDualColours_eq_none_iff fun _ => Iff.rfl) ⟨_, hz⟩).1 := by
      funext g θ
      have e₀ := hv₀ g θ r w ⟨_, hz⟩
      simpa only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] using e₀
    rw [e]
    exact hg₀.smul _
  · have e : (fun g θ => h₂.bandFunctional hs₂ g θ r.1 w x) = fun g θ => w ^ n *
        h₂'.bandNet hs₂' g θ r w (T (leftDualColours Y)
          (leftDualColours_eq_none_iff fun _ => Iff.rfl) ⟨_, hz⟩).1 := by
      funext g θ
      have e₂ := hv₂ g θ r w ⟨_, hz⟩
      simpa only [IsBandIn.bandNet, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply] using e₂
    rw [e]
    exact hg₂.smul _

end ShortProofs.TuraevViroExtended

end
