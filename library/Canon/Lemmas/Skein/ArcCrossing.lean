/-
Tangles whose arcs avoid a separating curve, and an arc of the half-plane which crosses one.
-/
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Skein.RelatorFunctional
import Canon.Lemmas.Skein.VerticalTangle
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# Arcs of a tangle across a separating curve

A stated boundary tangle is *spanning* if it has at least one end and at most one end over each
connected component of its end locus.  This property depends on the ends alone, so it is
invariant under isotopy and shared by the tangles of a skein triple, and by a tangle and its
union with a trivial loop.  Its indicator therefore gives a functional on the skein module of
tangles with values in any module on which `A + A⁻¹` acts as the identity.

If a continuous function on the surface separates the components of the end locus and some
curve along each rectangle of a tangle avoids its zeros, every rectangle has both ends over one
component, and the tangle is not spanning.

In the half-plane with the two marked points `(0, 0)` and `(0, 1)`, the arc `t ↦ (t (1 - t), t)`
joining them crosses the parabolic arc `x = 1/4 - (y - 1)²` exactly once, at `t = 3/4`.  Its
class in the skein module over the Laurent polynomials is not a combination of classes of
tangles whose rectangles avoid the parabolic arc.

## Main statements

* `Skein.StatedTangle.exists_spanningFunctional`: the functional of the spanning tangles.
* `Skein.StatedTangle.not_hasSimpleEnds_of_side`: a rectangle avoiding the zeros of a separating
  function has both ends over one component.
* `Skein.ArcCrossing.mk_uTurn_notMem_span`, `Skein.ArcCrossing.mk_uTurn_notMem_span_laurent`:
  the class of the arc across the parabola is not in the span of the tangles avoiding it.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set

noncomputable section

namespace Skein

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The ends of a band system have a point exactly when it has a rectangle. -/
theorem exists_mem_bandEnds_iff {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M)
    (σ : Fin m → Bool → L) : (∃ l p, p ∈ bandEnds a σ l) ↔ Nonempty (Fin m) := by
  constructor
  · rintro ⟨l, p, j, -⟩
    exact ⟨j⟩
  · rintro ⟨j⟩
    exact ⟨σ j false, a j (0, 0), j, 0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- Isotopic tangles have end points together. -/
theorem StatedTangle.IsotopicB.endPoints_nonempty_iff {T T' : StatedTangle I X L}
    (h : T.IsotopicB T') : T.endPoints.Nonempty ↔ T'.endPoints.Nonempty := by
  obtain ⟨n, m, c, a, σ, -, -, hT, hT'⟩ := h
  have e : T.1.2 = bandEnds (a 0) σ := congrArg Prod.snd hT
  have e' : T'.1.2 = bandEnds (a 1) σ := congrArg Prod.snd hT'
  have key : ∀ (U : StatedTangle I X L) (b : Fin m → ℝ × ℝ → S × ℝ), U.1.2 = bandEnds b σ →
      (U.endPoints.Nonempty ↔ Nonempty (Fin m)) := by
    intro U b hU
    rw [← exists_mem_bandEnds_iff b σ, ← hU]
    constructor
    · rintro ⟨p, l, hp⟩
      exact ⟨l, p, hp⟩
    · rintro ⟨l, p, hp⟩
      exact ⟨p, l, hp⟩
  rw [key T _ e, key T' _ e']

/-- A stated boundary tangle is *spanning* if it has an end and at most one end over each
connected component of its end locus. -/
def StatedTangle.IsSpanning (T : StatedTangle I X L) : Prop :=
  T.HasSimpleEnds ∧ T.endPoints.Nonempty

/-- Isotopic tangles are spanning together. -/
theorem StatedTangle.IsotopicB.isSpanning_iff [T2Space S] {T T' : StatedTangle I X L}
    (h : T.IsotopicB T') : T.IsSpanning ↔ T'.IsSpanning :=
  and_congr h.hasSimpleEnds_iff h.endPoints_nonempty_iff

/-- Tangles with the same ends are spanning together. -/
theorem StatedTangle.isSpanning_congr {T T' : StatedTangle I X L} (h : T.1.2 = T'.1.2) :
    T.IsSpanning ↔ T'.IsSpanning := by
  unfold StatedTangle.IsSpanning
  rw [StatedTangle.hasSimpleEnds_congr h]
  unfold StatedTangle.endPoints
  rw [h]

open Classical in
/-- The indicator function of the spanning tangles on isotopy classes, with value a given
element `m₀` of a module. -/
def StatedTangle.spanningWeight [T2Space S] {M : Type*} [Zero M] (m₀ : M) :
    StatedTangle.Class I X L → M :=
  Quot.lift (fun T => if T.IsSpanning then m₀ else 0) fun _ _ h => by
    simp only [h.isSpanning_iff]

open Classical in
/-- Tangles with the same ends have the same weight. -/
theorem StatedTangle.spanningWeight_congr [T2Space S] {M : Type*} [Zero M] (m₀ : M)
    {T T' : StatedTangle I X L} (h : T.1.2 = T'.1.2) :
    StatedTangle.spanningWeight m₀ (Quot.mk _ T) =
      StatedTangle.spanningWeight m₀ (Quot.mk _ T') :=
  if_congr (StatedTangle.isSpanning_congr h) rfl rfl

/-- The weighted sum, with weights in a module, of a relator `x - a • y - b • z`. -/
theorem linearCombination_triple_module {Q R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (w : Q → M) (x y z : Q) (a b : R) :
    Finsupp.linearCombination R w
        (Finsupp.single x 1 - a • Finsupp.single y 1 - b • Finsupp.single z 1) =
      w x - a • w y - b • w z := by
  simp

/-- The weighted sum, with weights in a module, of a relator `y + d • x`. -/
theorem linearCombination_pair_module {Q R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (w : Q → M) (x y : Q) (d : R) :
    Finsupp.linearCombination R w (Finsupp.single y 1 + d • Finsupp.single x 1) =
      w y + d • w x := by
  simp

/-- The weighted sum, with weights in a module, of a generator. -/
theorem linearCombination_single_one_module {Q R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (w : Q → M) (x : Q) :
    Finsupp.linearCombination R w (Finsupp.single x 1) = w x := by
  simp

open Classical in
/-- **The functional of the spanning tangles.**  Let `M` be a module over the ground ring and
`m₀` an element of `M` fixed by `A + A⁻¹`.  There is a linear map from the skein module of
tangles to `M` whose value on the class of a tangle is `m₀` if the tangle is spanning and `0`
otherwise: the three tangles of a skein triple have the same ends, and so do a tangle and its
union with a trivial loop. -/
theorem StatedTangle.exists_spanningFunctional [FiniteDimensional ℝ E] [IsManifold I ∞ S]
    [T2Space S] (o : Manifold.Orientation I S) (X : Set S) (L : Type*) {R : Type*} [CommRing R]
    (A : Rˣ) {M : Type*} [AddCommGroup M] [Module R M] (m₀ : M)
    (hm : ((A : R) + ((A⁻¹ : Rˣ) : R)) • m₀ = m₀) :
    ∃ ψ : TangleSkein o X L R A →ₗ[R] M, ∀ T : StatedTangle I X L,
      ψ (TangleSkein.mk o X L R A T) = if T.IsSpanning then m₀ else 0 := by
  have hu : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  have hw : ∀ T : StatedTangle I X L,
      ((A : R) + ((A⁻¹ : Rˣ) : R)) • StatedTangle.spanningWeight m₀ (Quot.mk _ T) =
        StatedTangle.spanningWeight m₀ (Quot.mk _ T) := by
    intro T
    change ((A : R) + ((A⁻¹ : Rˣ) : R)) • (if T.IsSpanning then m₀ else 0) =
      if T.IsSpanning then m₀ else 0
    split_ifs
    · exact hm
    · exact smul_zero _
  have hker : TangleSkein.relSubmodule o X L R A ≤
      LinearMap.ker (Finsupp.linearCombination R (StatedTangle.spanningWeight (X := X) m₀)) := by
    refine Submodule.span_le.2 ?_
    rintro ρ (⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩)
    · have ⟨_, _, _, _, _, _, _, _, h0, hi⟩ := h
      refine (linearCombination_triple_module _ (Quot.mk _ Tp) (Quot.mk _ T0) (Quot.mk _ Ti)
        _ _).trans ?_
      rw [← StatedTangle.spanningWeight_congr m₀ h0, ← StatedTangle.spanningWeight_congr m₀ hi,
        sub_sub, ← add_smul, hw, sub_self]
    · have ⟨_, _, _, _, hs⟩ := h
      refine (linearCombination_pair_module _ (Quot.mk _ T) (Quot.mk _ T') _).trans ?_
      rw [StatedTangle.spanningWeight_congr m₀ hs]
      set w := StatedTangle.spanningWeight m₀ (Quot.mk _ T) with hwdef
      have h2 : (((A : R) + ((A⁻¹ : Rˣ) : R)) * ((A : R) + ((A⁻¹ : Rˣ) : R))) • w = w := by
        rw [mul_smul, hw T, hw T]
      have h3 : ((A : R) + ((A⁻¹ : Rˣ) : R)) * ((A : R) + ((A⁻¹ : Rˣ) : R)) =
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) + 2 := by
        linear_combination 2 * hu
      rw [h3, add_smul, two_smul] at h2
      have h4 : ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • w = -w := by
        have := congrArg (fun z => z - (w + w)) h2
        simp only [add_sub_cancel_right] at this
        rw [this]
        abel
      rw [h4, add_neg_cancel]
  refine ⟨(TangleSkein.relSubmodule o X L R A).liftQ _ hker, fun T => ?_⟩
  exact (Submodule.liftQ_apply _ _ _).trans
    ((linearCombination_single_one_module _ (Quot.mk _ T)).trans rfl)

/-- The ends of a tangle without labels are the ends of the rectangles of any parametrisation
of its bands. -/
theorem StatedTangle.snd_eq_bandEnds {T : StatedTangle I X Unit} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    (hT : T.1.1 = bandSystemSet c a) : T.1.2 = bandEnds a fun _ _ => () := by
  have e : T = ⟨(bandSystemSet c a, bandEnds a fun _ _ => ()),
      ⟨n, m, c, a, fun _ _ => (), h, rfl, rfl⟩⟩ := StatedTangle.ext_of_fst_eq hT
  exact congrArg (fun U : StatedTangle I X Unit => U.1.2) e

/-- **A rectangle which avoids a separating curve returns to the component it left.**  Let `f`
be a continuous function on the surface such that two points of the end locus at which `f` has
the same sign lie in one component of the end locus.  If, for some rectangle of a tangle, a
curve `t ↦ a j (t, s)` running along it avoids the zeros of `f`, both ends of the rectangle lie
over one component, and the tangle does not have simple ends. -/
theorem StatedTangle.not_hasSimpleEnds_of_side [T2Space S] {T : StatedTangle I X L} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {σ : Fin m → Bool → L}
    (h : IsTangleParam I X c a) (hT : T.1.2 = bandEnds a σ) {f : S → ℝ} (hf : Continuous f)
    (hX : ∀ x ∈ X, ∀ y ∈ X, 0 < f x * f y →
      connectedComponentIn X x = connectedComponentIn X y)
    (j : Fin m) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    (hcore : ∀ t ∈ Icc (0 : ℝ) 1, f (a j (t, s)).1 ≠ 0) : ¬T.HasSimpleEnds := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun t : ℝ => f (a j (t, s)).1) (Icc 0 1) := by
    refine hf.comp_continuousOn (continuous_fst.comp_continuousOn ?_)
    exact (h.1.2.1 j).continuousOn.comp (f := fun t : ℝ => (t, s)) (by fun_prop)
      fun t ht => ⟨ht, hs⟩
  have hsign : 0 < f (a j (0, s)).1 * f (a j (1, s)).1 := by
    rcases lt_or_gt_of_ne (hcore 0 h0) with hneg | hpos
    · have hcont' : ContinuousOn (fun t : ℝ => -f (a j (t, s)).1) (Icc 0 1) := hcont.neg
      have := pos_of_continuousOn_of_ne_zero hcont'
        (fun t ht => neg_ne_zero.2 (hcore t ht)) h0 h1 (neg_pos.2 hneg)
      nlinarith
    · have := pos_of_continuousOn_of_ne_zero hcont hcore h0 h1 hpos
      positivity
  have e0 := h.2.1 j 0 (Or.inl rfl) s hs
  have e1 := h.2.1 j 1 (Or.inr rfl) s hs
  rw [e0.2, e1.2] at hsign
  exact StatedTangle.not_hasSimpleEnds_of_returning h hT j
    (hX _ (e0.2 ▸ e0.1) _ (e1.2 ▸ e1.1) hsign)

end Weight

/-! ### An arc of the half-plane across a parabolic arc -/

namespace ArcCrossing

open HalfPlaneBand

/-- The half-plane is a Hausdorff space. -/
local instance : T2Space (EuclideanHalfSpace 2) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})

/-- The two marked points `(0, 0)` and `(0, 1)` on the boundary line of the half-plane. -/
def marks : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 0 ∧ (x.val 1 = 0 ∨ x.val 1 = 1)}

/-- The parabolic arc `x = 1/4 - (y - 1)²` of the half-plane: it runs from the boundary point
`(0, 1/2)` to the boundary point `(0, 3/2)` and separates the marked point `(0, 1)` from the
marked point `(0, 0)`. -/
def parabola : Set (EuclideanHalfSpace 2) :=
  {x | x.val 0 = 1 / 4 - (x.val 1 - 1) ^ 2}

/-- A function on the half-plane which vanishes exactly on the parabolic arc, is positive on
the side of `(0, 1)` and negative on the side of `(0, 0)`. -/
def side (x : EuclideanHalfSpace 2) : ℝ :=
  1 / 4 - (x.val 1 - 1) ^ 2 - x.val 0

/-- The function `side` is continuous. -/
theorem continuous_side : Continuous side := by
  have h : ∀ i : Fin 2, Continuous fun x : EuclideanHalfSpace 2 => x.val i := fun i =>
    (EuclideanSpace.proj i).continuous.comp continuous_subtype_val
  unfold side
  exact ((continuous_const.sub (((h 1).sub continuous_const).pow 2)).sub (h 0))

/-- The function `side` vanishes at `x` if and only if `x` lies in `parabola`. -/
theorem side_eq_zero_iff {x : EuclideanHalfSpace 2} : side x = 0 ↔ x ∈ parabola := by
  unfold side parabola
  rw [mem_ofPred_eq, sub_eq_zero, eq_comm]

/-- The coordinates of the points of the arc `t ↦ (t (1 - t), t)`. -/
theorem arch_id_val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (arch id t).val 0 = t * (1 - t) ∧ (arch id t).val 1 = t :=
  ⟨(arch_val_zero id t).trans (max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))),
    arch_val_one id t⟩

/-- Along the arc `t ↦ (t (1 - t), t)` the function `side` is `t - 3/4`. -/
theorem side_arch {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : side (arch id t) = t - 3 / 4 := by
  unfold side
  rw [(arch_id_val ht).1, (arch_id_val ht).2]
  ring

/-- **The arc meets the parabolic arc exactly at the parameter `3/4`.** -/
theorem arch_mem_parabola_iff {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arch id t ∈ parabola ↔ t = 3 / 4 := by
  rw [← side_eq_zero_iff, side_arch ht, sub_eq_zero]

/-- The point `arch id 0` lies in `marks`. -/
theorem arch_zero_mem_marks : arch id 0 ∈ marks := by
  have h := arch_id_val (t := 0) ⟨le_rfl, zero_le_one⟩
  exact ⟨by rw [h.1]; ring, Or.inl h.2⟩

/-- The point `arch id 1` lies in `marks`. -/
theorem arch_one_mem_marks : arch id 1 ∈ marks := by
  have h := arch_id_val (t := 1) ⟨zero_le_one, le_rfl⟩
  exact ⟨by rw [h.1]; ring, Or.inr h.2⟩

/-- The marked points lie on the boundary of the half-plane. -/
theorem marks_subset_boundary : marks ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := fun x hx =>
  (Manifold.mem_boundary_euclideanHalfSpace_iff x).2 hx.1

/-- Two marked points at which `side` has the same sign are equal. -/
theorem eq_of_side_mul_pos {x y : EuclideanHalfSpace 2} (hx : x ∈ marks) (hy : y ∈ marks)
    (h : 0 < side x * side y) : x = y := by
  have key : ∀ z : EuclideanHalfSpace 2, z ∈ marks →
      (z.val 1 = 0 ∧ side z = -3 / 4) ∨ (z.val 1 = 1 ∧ side z = 1 / 4) := by
    rintro z ⟨h0, h1 | h1⟩
    · exact Or.inl ⟨h1, by unfold side; rw [h0, h1]; norm_num⟩
    · exact Or.inr ⟨h1, by unfold side; rw [h0, h1]; norm_num⟩
  have h1 : x.val 1 = y.val 1 := by
    rcases key x hx with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases key y hy with ⟨a', b'⟩ | ⟨a', b'⟩
    · rw [a, a']
    · rw [b, b'] at h
      norm_num at h
    · rw [b, b'] at h
      norm_num at h
    · rw [a, a']
  refine Subtype.ext ?_
  ext i
  fin_cases i
  · exact hx.1.trans hy.1.symm
  · exact h1

/-- The two marked points lie in different connected components of the set of marked points. -/
theorem connectedComponentIn_ne :
    connectedComponentIn marks (arch id 0) ≠ connectedComponentIn marks (arch id 1) := by
  intro h
  have hmem : arch id 1 ∈ connectedComponentIn marks (arch id 0) :=
    h ▸ mem_connectedComponentIn arch_one_mem_marks
  have hcont : Continuous fun x : EuclideanHalfSpace 2 => x.val 1 :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hpre := (isPreconnected_connectedComponentIn (F := marks) (x := arch id 0)).image _
    hcont.continuousOn
  have h0 : (0 : ℝ) ∈ (fun x : EuclideanHalfSpace 2 => x.val 1) ''
      connectedComponentIn marks (arch id 0) :=
    ⟨arch id 0, mem_connectedComponentIn arch_zero_mem_marks, arch_val_one id 0⟩
  have h1 : (1 : ℝ) ∈ (fun x : EuclideanHalfSpace 2 => x.val 1) ''
      connectedComponentIn marks (arch id 0) := ⟨arch id 1, hmem, arch_val_one id 1⟩
  obtain ⟨x, hx, hx'⟩ := hpre.Icc_subset h0 h1
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hxm := connectedComponentIn_subset marks (arch id 0) hx
  have hx'' : x.val 1 = 1 / 2 := hx'
  rcases hxm.2 with e | e <;> rw [e] at hx'' <;> norm_num at hx''

/-- The vertical band of half-width `1/2` over the arc `t ↦ (t (1 - t), t)`, at the heights
`2 t`, is a tangle of the half-plane with ends over the two marked points. -/
theorem isTangleParam_uTurn :
    IsTangleParam (𝓡∂ 2) marks (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (arch id) (fun t => 2 * t) (1 / 2)) := by
  have e : (fun t : ℝ => 0 + (2 - 0) * t) = fun t => 2 * t := by
    funext t
    ring
  have h := Skein.isTangleParam_uTurn (h₀ := 0) (h₁ := 2) (by norm_num)
  rw [e] at h
  refine h.mono marks_subset_boundary fun _ t ht => ?_
  rcases ht with rfl | rfl
  · exact arch_zero_mem_marks
  · exact arch_one_mem_marks

/-- The arc joining the two marked points of the half-plane, as a tangle without states: the
vertical band of half-width `1/2` over the arc `t ↦ (t (1 - t), t)`, `0 ≤ t ≤ 1`, at the heights
`2 t`.  Its centre line is the curve `t ↦ ((t (1 - t), t), 2 t)`. -/
def uTurn : StatedTangle (𝓡∂ 2) marks Unit :=
  arcTangle isTangleParam_uTurn () ()

/-- The points of the bands of the arc. -/
theorem uTurn_bands :
    uTurn.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1, p.1 = arch id t ∧ |p.2 - 2 * t| ≤ 1 / 2} :=
  (arcTangle_bands _ _ _).trans (image_verticalBand_bandRect _ _ (by norm_num))

/-- The points of the bands of the arc, in coordinates: the points over the curve
`t ↦ (t (1 - t), t)`, `0 ≤ t ≤ 1`, whose height differs from `2 t` by at most `1/2`. -/
theorem uTurn_bands_coord :
    uTurn.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1,
      p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t ∧ |p.2 - 2 * t| ≤ 1 / 2} := by
  rw [uTurn_bands]
  ext p
  constructor
  · rintro ⟨t, ht, e, hp⟩
    exact ⟨t, ht, ((eq_arch_iff id ht p.1).1 e).1, ((eq_arch_iff id ht p.1).1 e).2, hp⟩
  · rintro ⟨t, ht, e0, e1, hp⟩
    exact ⟨t, ht, (eq_arch_iff id ht p.1).2 ⟨e0, e1⟩, hp⟩

/-- A tangle without states which has the bands of the arc joining the two marked points is
that arc. -/
theorem eq_uTurn_of_bands {T : StatedTangle (𝓡∂ 2) marks Unit}
    (h : T.1.1 = {p | ∃ t ∈ Icc (0 : ℝ) 1,
      p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t ∧ |p.2 - 2 * t| ≤ 1 / 2}) : T = uTurn :=
  StatedTangle.ext_of_fst_eq (h.trans uTurn_bands_coord.symm)

/-- The centre line of the band of the arc joining the two marked points, in coordinates: the
curve `t ↦ ((t (1 - t), t), 2 t)`, `0 ≤ t ≤ 1`. -/
theorem uTurn_centre_coord (p : EuclideanHalfSpace 2 × ℝ) :
    (∃ t ∈ Icc (0 : ℝ) 1, verticalBand (arch id) (fun t => 2 * t) (1 / 2) (t, 0) = p) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, p.1.val 0 = t * (1 - t) ∧ p.1.val 1 = t ∧ p.2 = 2 * t := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ht, ?_, ?_, ?_⟩
    · simpa using (arch_id_val ht).1
    · simpa using (arch_id_val ht).2
    · simp
  · rintro ⟨t, ht, e0, e1, e2⟩
    refine ⟨t, ht, Prod.ext ?_ ?_⟩
    · simpa using ((eq_arch_iff id ht p.1).2 ⟨e0, e1⟩).symm
    · simpa using e2.symm

/-- The parabolic arc is the curve `u ↦ (u (1 - u), u + 1/2)`, `0 ≤ u ≤ 1`: an arc from the
boundary point `(0, 1/2)` to the boundary point `(0, 3/2)` through the open half-plane. -/
theorem parabola_eq :
    parabola = {x | ∃ u ∈ Icc (0 : ℝ) 1, x.val 0 = u * (1 - u) ∧ x.val 1 = u + 1 / 2} := by
  ext x
  constructor
  · intro hx
    have hx' : x.val 0 = 1 / 4 - (x.val 1 - 1) ^ 2 := hx
    have hnn : 0 ≤ x.val 0 := x.2
    refine ⟨x.val 1 - 1 / 2, ⟨by nlinarith, by nlinarith⟩, ?_, by ring⟩
    rw [hx']
    ring
  · rintro ⟨u, -, h0, h1⟩
    change x.val 0 = 1 / 4 - (x.val 1 - 1) ^ 2
    rw [h0, h1]
    ring

/-- The arc joining the two marked points is spanning: it has one end over each of them. -/
theorem isSpanning_uTurn : uTurn.IsSpanning := by
  refine ⟨(StatedTangle.hasSimpleEnds_iff (T := uTurn)
    (σ := fun _ b => bif b then () else ()) isTangleParam_uTurn rfl).2 ?_, ?_⟩
  · rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have hj : j = j' := Subsingleton.elim _ _
    subst hj
    cases b <;> cases b'
    · rfl
    · exact absurd h connectedComponentIn_ne
    · exact absurd h.symm connectedComponentIn_ne
    · rfl
  · exact ⟨verticalBand (arch id) (fun t => 2 * t) (1 / 2) (0, 0), (),
      (mem_arcTangle_ends _ _ _ _ _).2 ⟨0, ⟨by norm_num, by norm_num⟩, Or.inl ⟨rfl, rfl⟩⟩⟩

open Classical in
/-- **A functional which sees the arc and no tangle avoiding the parabolic arc.**  Let `M` be a
module over the ground ring and `m₀` an element of `M` fixed by `A + A⁻¹`.  There is a linear
map from the skein module of the half-plane with the two marked points to `M` with value `m₀` on
the class of the arc joining the marked points and `0` on the class of every tangle each of
whose rectangles has a curve `t ↦ a j (t, s)` running along it which avoids the parabolic arc:
such a rectangle has both ends over one marked point. -/
theorem exists_functional {R : Type*} [CommRing R] (A : Rˣ) {M : Type*} [AddCommGroup M]
    [Module R M] (m₀ : M) (hm : ((A : R) + ((A⁻¹ : Rˣ) : R)) • m₀ = m₀) :
    ∃ ψ : TangleSkein halfPlaneOrientation marks Unit R A →ₗ[R] M,
      ψ (TangleSkein.mk halfPlaneOrientation marks Unit R A uTurn) = m₀ ∧
      ∀ (T : StatedTangle (𝓡∂ 2) marks Unit) (n m : ℕ)
        (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
        IsTangleParam (𝓡∂ 2) marks c a → T.1.1 = bandSystemSet c a →
        (∀ j, ∃ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, s)).1 ∉ parabola) →
        ψ (TangleSkein.mk halfPlaneOrientation marks Unit R A T) = 0 := by
  obtain ⟨ψ, hψ⟩ := StatedTangle.exists_spanningFunctional halfPlaneOrientation marks Unit A
    m₀ hm
  refine ⟨ψ, by rw [hψ, if_pos isSpanning_uTurn], fun T n m c a h hT hcore => ?_⟩
  rw [hψ, if_neg]
  rintro ⟨hsimple, p, l, hp⟩
  have hends := StatedTangle.snd_eq_bandEnds h hT
  rw [hends] at hp
  obtain ⟨j, -⟩ := hp
  obtain ⟨s, hs, hj⟩ := hcore j
  exact StatedTangle.not_hasSimpleEnds_of_side h hends continuous_side
    (fun x hx y hy hxy => by rw [eq_of_side_mul_pos hx hy hxy]) j hs
    (fun t ht => fun h0 => hj t ht (side_eq_zero_iff.1 h0)) hsimple

/-- **The arc is not a combination of tangles avoiding the parabolic arc.**  If some module
over the ground ring has a non-zero element fixed by `A + A⁻¹`, the class of the arc joining the
two marked points of the half-plane is not in the span of the classes of the tangles each of
whose rectangles has a curve running along it which avoids the parabolic arc. -/
theorem mk_uTurn_notMem_span {R : Type*} [CommRing R] (A : Rˣ) {M : Type*} [AddCommGroup M]
    [Module R M] {m₀ : M} (hm : ((A : R) + ((A⁻¹ : Rˣ) : R)) • m₀ = m₀) (h0 : m₀ ≠ 0) :
    TangleSkein.mk halfPlaneOrientation marks Unit R A uTurn ∉
      Submodule.span R {x | ∃ (T : StatedTangle (𝓡∂ 2) marks Unit) (n m : ℕ)
        (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
        IsTangleParam (𝓡∂ 2) marks c a ∧ T.1.1 = bandSystemSet c a ∧
        (∀ j, ∃ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, s)).1 ∉ parabola) ∧
        x = TangleSkein.mk halfPlaneOrientation marks Unit R A T} := by
  obtain ⟨ψ, hψ, hψ0⟩ := exists_functional A m₀ hm
  intro hmem
  have hle : Submodule.span R {x | ∃ (T : StatedTangle (𝓡∂ 2) marks Unit) (n m : ℕ)
      (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
      IsTangleParam (𝓡∂ 2) marks c a ∧ T.1.1 = bandSystemSet c a ∧
      (∀ j, ∃ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, s)).1 ∉ parabola) ∧
      x = TangleSkein.mk halfPlaneOrientation marks Unit R A T} ≤ LinearMap.ker ψ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨T, n, m, c, a, h, hT, hcore, rfl⟩
    exact hψ0 T n m c a h hT hcore
  exact h0 (hψ.symm.trans (hle hmem))

/-- The primitive sixth root of unity `1/2 + (√3/2) i`, as a unit of the complex numbers. -/
def zeta : ℂˣ :=
  ⟨⟨1 / 2, Real.sqrt 3 / 2⟩, ⟨1 / 2, -(Real.sqrt 3 / 2)⟩,
    by
      have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.one_re]
        nlinarith
      · simp only [Complex.mul_im, Complex.one_im]
        ring,
    by
      have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.one_re]
        nlinarith
      · simp only [Complex.mul_im, Complex.one_im]
        ring⟩

/-- The sixth root of unity `zeta` satisfies `zeta + zeta⁻¹ = 1`. -/
theorem zeta_add_inv : (zeta : ℂ) + ((zeta⁻¹ : ℂˣ) : ℂ) = 1 := by
  apply Complex.ext
  · change (1 / 2 : ℝ) + 1 / 2 = 1
    norm_num
  · change Real.sqrt 3 / 2 + -(Real.sqrt 3 / 2) = 0
    ring

/-- The variable `t` of the Laurent polynomials `ℂ[t, t⁻¹]`, as a unit. -/
def tUnit : ℂ[T;T⁻¹]ˣ :=
  (LaurentPolynomial.isUnit_T 1).unit

/-- The unit `tUnit` of the Laurent polynomials `ℂ[t, t⁻¹]` is the variable `t`. -/
theorem tUnit_val : (tUnit : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1 :=
  IsUnit.unit_spec _

/-- A unit of the Laurent polynomials with the value `t` is `tUnit`. -/
theorem eq_tUnit {A : ℂ[T;T⁻¹]ˣ} (h : (A : ℂ[T;T⁻¹]) = LaurentPolynomial.T 1) : A = tUnit :=
  Units.ext (h.trans tUnit_val.symm)

/-- The inverse of the unit `t` is `t⁻¹`. -/
theorem tUnit_inv_val : ((tUnit⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = LaurentPolynomial.T (-1) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [tUnit, IsUnit.unit_spec, ← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

/-- **Over the Laurent polynomials.**  In the skein module of the half-plane with the two marked
points over `ℂ[t, t⁻¹]` at `t`, the class of the arc joining the two marked points is not in the
span of the classes of the tangles each of whose rectangles has a curve running along it which
avoids the parabolic arc.  The functional is the one of the spanning tangles, with values in
the complex numbers, on which `t` acts as a primitive sixth root of unity. -/
theorem mk_uTurn_notMem_span_laurent :
    TangleSkein.mk halfPlaneOrientation marks Unit ℂ[T;T⁻¹] tUnit uTurn ∉
      Submodule.span ℂ[T;T⁻¹] {x | ∃ (T : StatedTangle (𝓡∂ 2) marks Unit) (n m : ℕ)
        (c : Fin n → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
        (a : Fin m → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ),
        IsTangleParam (𝓡∂ 2) marks c a ∧ T.1.1 = bandSystemSet c a ∧
        (∀ j, ∃ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (a j (t, s)).1 ∉ parabola) ∧
        x = TangleSkein.mk halfPlaneOrientation marks Unit ℂ[T;T⁻¹] tUnit T} := by
  let _ : Module ℂ[T;T⁻¹] ℂ :=
    Module.compHom ℂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) zeta)
  refine mk_uTurn_notMem_span (M := ℂ) (m₀ := 1) _ ?_ one_ne_zero
  change LaurentPolynomial.eval₂ (RingHom.id ℂ) zeta
    ((tUnit : ℂ[T;T⁻¹]) + ((tUnit⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹])) * 1 = 1
  rw [tUnit_inv_val, tUnit, IsUnit.unit_spec, map_add, LaurentPolynomial.eval₂_T,
    LaurentPolynomial.eval₂_T, zpow_one, zpow_neg_one, mul_one]
  exact zeta_add_inv

/-- If the infimum in `ℕ∞` of a set of natural numbers is a natural number, this number belongs
to the set. -/
theorem of_iInf_natCast_eq {p : ℕ → Prop} {k : ℕ}
    (h : (⨅ j : ℕ, ⨅ _ : p j, (j : ℕ∞)) = (k : ℕ∞)) : p k := by
  classical
  by_cases hex : ∃ j, p j
  · have e : (⨅ j : ℕ, ⨅ _ : p j, (j : ℕ∞)) = (Nat.find hex : ℕ∞) :=
      le_antisymm (iInf₂_le _ (Nat.find_spec hex))
        (le_iInf₂ fun j hj => by exact_mod_cast Nat.find_min' hex hj)
    rw [e] at h
    have e' : Nat.find hex = k := by exact_mod_cast h
    exact e' ▸ Nat.find_spec hex
  · have e : (⨅ j : ℕ, ⨅ _ : p j, (j : ℕ∞)) = ⊤ :=
      eq_top_iff.2 (le_iInf₂ fun j hj => absurd ⟨j, hj⟩ hex)
    rw [e] at h
    exact absurd h.symm (ENat.natCast_ne_top k)

end ArcCrossing

end Skein
