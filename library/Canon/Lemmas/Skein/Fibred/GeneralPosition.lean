/-
General position of the cores of a link over a surface: from one disc to the whole shadow.
-/
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps
import Canon.Lemmas.Skein.Fibred.PositionStep

/-!
# General position of core systems

Let `p : M → F` be a fibred map from an oriented three-manifold (`Skein.Fibred.IsFibred`).  A core
system is brought into general position one disc at a time
(`Skein.Fibred.IsFibreChart.exists_isCoreFamily_isRegularOver_union_of_eventually`); this file covers the shadows of the
cores by finitely many discs of fibre charts and concatenates the steps.

## Main results

* `Skein.Fibred.IsRegularOver.mono`, `Skein.Fibred.isRegularOver_empty`,
  `Skein.Fibred.IsRegularOver.univ_of_forall_mem`: regularity of the shadows over a set is
  monotone in the set, holds over the empty set, and over a set containing all the shadows it is
  regularity over the whole base.
* `Skein.Fibred.exists_isCoreFamily_isRegularOver_of_eventually`: general position keeping a
  property that survives small pushes.
* `Skein.Fibred.exists_isCoreFamily_isRegularOver_of_isOpen`: every core system is joined by a
  smooth family of core systems to one whose shadows are regular, and the shadows stay inside
  any given open set which contains them at the start.
* `Skein.Fibred.exists_isCoreFamily_isRegularOver`: every core system is joined by a smooth
  family of core systems to one whose shadows are regular.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- Shadows which are regular over a set are regular over every smaller set. -/
theorem IsRegularOver.mono {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} {Q Q' : Set F} (h : IsRegularOver o p c Q) (hQ : Q' ⊆ Q) :
    IsRegularOver o p c Q' :=
  ⟨fun e ψ hψ i s hs => h.1 e ψ hψ i s (hQ hs),
    fun e ψ hψ i j s s' hs => h.2.1 e ψ hψ i j s s' (hQ hs),
    fun i j k s s' s'' hs => h.2.2 i j k s s' s'' (hQ hs)⟩

/-- Shadows are regular over the empty set. -/
theorem isRegularOver_empty (o : Manifold.Orientation I M) (p : M → F) {n : ℕ}
    (c : Fin n → ℝ → M) : IsRegularOver o p c ∅ :=
  ⟨fun _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩

/-- Shadows which are regular over a set that contains them are regular over the whole base. -/
theorem IsRegularOver.univ_of_forall_mem {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}
    {c : Fin n → ℝ → M} {Q : Set F} (h : IsRegularOver o p c Q) (hQ : ∀ i s, p (c i s) ∈ Q) :
    IsRegularOver o p c univ :=
  ⟨fun e ψ hψ i s _ hs => h.1 e ψ hψ i s (hQ i s) hs,
    fun e ψ hψ i j s s' _ hs => h.2.1 e ψ hψ i j s s' (hQ i s) hs,
    fun i j k s s' s'' _ => h.2.2 i j k s s' s'' (hQ i s)⟩

/-- **General position keeping a property.**  Every core system with a property `Q` whose shadows
lie in an open set `W₀` of the base is joined by a smooth family of core systems with the property
to one whose shadows are regular and still lie in `W₀`, if `Q` is kept by all small pushes. -/
theorem exists_isCoreFamily_isRegularOver_of_eventually [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {W₀ : Set F} (hW₀ : IsOpen W₀)
    (hcW₀ : ∀ i s, p (c i s) ∈ W₀) {Q : (Fin n → ℝ → M) → Prop} (hQc : Q c)
    (hQ : ∀ e ψ, IsFibreChart o p e ψ → ∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (d : Fin n → ℝ → M),
      IsCoreSystem I d → Q d →
        ∀ᶠ a in nhds (0 : Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2)),
          ∀ u ∈ Icc (0 : ℝ) 1, Q (pushCore p e ψ 43 23 x₀ d (u • a))) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧ IsRegularOver o p (C 1) Set.univ ∧
      (∀ i s, p (C 1 i s) ∈ W₀) ∧ ∀ u ∈ Icc (0 : ℝ) 1, Q (C u) := by
  classical
  -- the shadows form a compact set
  set S : Set F := ⋃ i, (fun s => p (c i s)) '' Icc (0 : ℝ) 1 with hS
  have hScomp : IsCompact S :=
    isCompact_iUnion fun i => isCompact_Icc.image (hp.continuous_comp_core hc i)
  have hmemS : ∀ i s, p (c i s) ∈ S := by
    intro i s
    refine mem_iUnion.2 ⟨i, Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have h := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
    rw [Int.fract_add_floor] at h
    simp only
    rw [h]
  -- a fibre chart about every point of the shadows
  have hchart : ∀ y : S, ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M), IsFibreChart o p e ψ ∧ (y : F) ∈ e.source := by
    rintro ⟨y, hy⟩
    obtain ⟨i, s, -, rfl⟩ := mem_iUnion.1 hy
    exact hp _ (hc.2.2.2.2 i s)
  choose e ψ hψ hsrc using hchart
  -- the open and the closed discs of radius `r` about the points of the shadows
  set U : ℝ → S → Set F := fun r y => (e y).symm '' Metric.ball (e y y) r with hU
  set D : ℝ → S → Set F := fun r y => (e y).symm '' Metric.closedBall (e y y) r with hD
  have hUopen : ∀ r y, IsOpen (U r y) := fun r y =>
    (e y).symm.isOpen_image_of_subset_source Metric.isOpen_ball
      (by rw [OpenPartialHomeomorph.symm_source, (hψ y).target_eq]; exact subset_univ _)
  have hUD : ∀ r y, U r y ⊆ D r y := fun r y => image_mono Metric.ball_subset_closedBall
  have hDU : ∀ {r r' : ℝ} (_ : r < r') (y : S), D r y ⊆ U r' y := fun {r r'} hrr y =>
    image_mono (Metric.closedBall_subset_ball hrr)
  have hDD : ∀ {r r' : ℝ} (_ : r ≤ r') (y : S), D r y ⊆ D r' y := fun {r r'} hrr y =>
    image_mono (Metric.closedBall_subset_closedBall hrr)
  have hDclosed : ∀ r y, IsClosed (D r y) := fun r y =>
    ((hψ y).isCompact_symm_image (isCompact_closedBall _ _)).isClosed
  have hyU : ∀ y : S, (y : F) ∈ U (1 / 2) y := fun y =>
    ⟨e y y, Metric.mem_ball_self (by norm_num), (e y).left_inv (hsrc y)⟩
  obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover (U (1 / 2)) (hUopen _) fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, hyU ⟨y, hy⟩⟩
  set W : Set F := W₀ ∩ ⋃ y ∈ t, U (1 / 2) y with hW
  have hWopen : IsOpen W := hW₀.inter (isOpen_biUnion fun y _ => hUopen _ y)
  have hcW : ∀ i s, p (c i s) ∈ W := fun i s => ⟨hcW₀ i s, ht (hmemS i s)⟩
  -- one disc after the other, with radii shrinking from `1` to `r`
  have key : ∀ t' : Finset S, ∀ r : ℝ, r < 1 → ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧
      C 0 = c ∧ IsRegularOver o p (C 1) (⋃ y ∈ t', D r y) ∧ (∀ i s, p (C 1 i s) ∈ W) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, Q (C u) := by
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      intro r _
      refine ⟨fun _ => c, hc.isCoreFamily_const, rfl, ?_, hcW, fun _ _ => hQc⟩
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact isRegularOver_empty o p c
    | insert y t' _ ih =>
      intro r hr
      have hr' : (r + 1) / 2 < 1 := by linarith
      have hrr : r < (r + 1) / 2 := by linarith
      obtain ⟨C, hC, hC0, hreg, hCW, hCQ⟩ := ih ((r + 1) / 2) hr'
      have hK' : IsClosed (⋃ y ∈ t', D r y) := isClosed_biUnion_finset fun y _ => hDclosed r y
      have hKK : (⋃ y ∈ t', D r y) ⊆ interior (⋃ y ∈ t', D ((r + 1) / 2) y) := by
        refine (iUnion₂_mono fun y _ => hDU hrr y).trans ?_
        exact interior_maximal (iUnion₂_mono fun y _ => hUD _ y)
          (isOpen_biUnion fun y _ => hUopen _ y)
      have hC1 := hC.2 1 (right_mem_Icc.2 zero_le_one)
      obtain ⟨C', hC', hC'0, hreg', hC'W, hC'Q⟩ :=
        (hψ y).exists_isCoreFamily_isRegularOver_union_of_eventually (S := 43) (D := 23)
          (by norm_num) le_rfl hp hC1 hK' hKK hreg hWopen hCW (e y y)
          (hQ _ _ (hψ y) (e y y) _ hC1 (hCQ 1 (right_mem_Icc.2 zero_le_one)))
      obtain ⟨C'', hC'', h0, h1, h2⟩ := hC.trans_forall hC' hC'0.symm
      refine ⟨C'', hC'', h0.trans hC0, ?_, ?_, fun u _ => h2 Q hCQ hC'Q u⟩
      · rw [h1, Finset.set_biUnion_insert]
        refine hreg'.mono ?_
        rw [union_comm]
        exact union_subset_union_right _ (hDD hr.le y)
      · rw [h1]
        exact hC'W
  obtain ⟨C, hC, hC0, hreg, hCW, hCQ⟩ := key t (1 / 2) (by norm_num)
  refine ⟨C, hC, hC0, IsRegularOver.univ_of_forall_mem hreg fun i s => ?_,
    fun i s => (hCW i s).1, hCQ⟩
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hCW i s).2
  exact mem_iUnion₂.2 ⟨y, hy, hUD _ y hy'⟩

/-- **General position inside an open set.**  Every core system whose shadows lie in an open set
`W₀` of the base is joined by a smooth family of core systems to one whose shadows are regular
and still lie in `W₀`. -/
theorem exists_isCoreFamily_isRegularOver_of_isOpen [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {W₀ : Set F} (hW₀ : IsOpen W₀)
    (hcW₀ : ∀ i s, p (c i s) ∈ W₀) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧ IsRegularOver o p (C 1) Set.univ ∧
      ∀ i s, p (C 1 i s) ∈ W₀ :=
  let ⟨C, h₁, h₂, h₃, h₄, _⟩ :=
    exists_isCoreFamily_isRegularOver_of_eventually hp hc hW₀ hcW₀ (Q := fun _ => True) trivial
      fun _ _ _ _ _ _ _ => .of_forall fun _ _ _ => trivial
  ⟨C, h₁, h₂, h₃, h₄⟩

/-- **General position.**  Every core system is joined by a smooth family of core systems to one
whose shadows are regular. -/
theorem exists_isCoreFamily_isRegularOver [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧ IsRegularOver o p (C 1) Set.univ := by
  obtain ⟨C, hC, hC0, hreg, -⟩ :=
    exists_isCoreFamily_isRegularOver_of_isOpen hp hc isOpen_univ fun _ _ => mem_univ _
  exact ⟨C, hC, hC0, hreg⟩

end Skein.Fibred
