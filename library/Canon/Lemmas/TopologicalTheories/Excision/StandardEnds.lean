/-
The two ends of a standard cobordism: its times, its compact middle and the half cylinders.
-/
import Canon.TopologicalTheories.Excision.StandardCobordism
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The ends of a standard cobordism

The time of a point of the first piece is its coordinate on the line and the time of a point of
the neck is the real part of the square of the plane coordinate.  The early end is the part at
negative times and the late end the part at positive times, each a cylinder, and the part at the
times from `-1` to `1` is compact.  These are the conditions that cobordism data ask of a standard
cobordism.

## Main results

* `FarTopology.Excision.left_image_eq`, `FarTopology.Excision.right_image_eq`: the two ends by
  their times.
* `FarTopology.Excision.disjoint_standardEnds`, `FarTopology.Excision.isCompact_standardMiddle`.
* `FarTopology.Excision.isLocalDiffeomorphAt_left`, `isLocalDiffeomorphAt_right`: both ends are
  smooth cylinders.
-/

noncomputable section

namespace FarTopology.Excision

open scoped Manifold ContDiff Topology ComplexOrder
open Set Filter Topology

variable {X X' : TwistedLink} {D : TorusExcision X X'}

/-- A point of the plane off the axes is one of the two square roots of its square on each side. -/
theorem exists_root_side {w : ℂ} (hw : w.im ≠ 0) (k : Fin 2) :
    ∃ z : ℂ, z ^ 2 = w ∧ (if 0 < z.im then (0 : Fin 2) else 1) = k := by
  have hsq : w.sqrt ^ 2 = w := Complex.cpow_nat_inv_pow w two_ne_zero
  have hz : w.sqrt.im ≠ 0 := fun h => hw (by rw [← hsq, sq, Complex.mul_im, h]; ring)
  rcases lt_or_gt_of_ne hz with h | h
  · fin_cases k
    · exact ⟨-w.sqrt, by rw [neg_sq, hsq], by simp [h]⟩
    · exact ⟨w.sqrt, hsq, by simp [h.not_gt]⟩
  · fin_cases k
    · exact ⟨w.sqrt, hsq, by simp [h]⟩
    · exact ⟨-w.sqrt, by rw [neg_sq, hsq], by simp [h.le]⟩

/-- The square root of a number with positive real part has positive real part. -/
theorem re_sqrt_pos {a : ℂ} (ha : 0 < a.re) : 0 < a.sqrt.re := by
  have h : 0 < √((‖a‖ + a.re) / 2) :=
    Real.sqrt_pos.2 (by linarith [norm_nonneg a])
  rw [Complex.sqrt, Complex.cpow_inv_two_re]
  exact h

/-- The imaginary part of the square root of a number with positive real part has the sign of
the imaginary part of the number. -/
theorem im_sqrt_pos_iff {a : ℂ} (ha : 0 < a.re) : 0 < a.sqrt.im ↔ 0 < a.im := by
  have hre := re_sqrt_pos ha
  have h : a.im = 2 * a.sqrt.re * a.sqrt.im := by
    conv_lhs => rw [← Complex.cpow_nat_inv_pow a two_ne_zero]
    show ((a.sqrt) ^ 2).im = _
    rw [sq, Complex.mul_im]
    ring
  rw [h]
  constructor <;> intro h' <;> nlinarith

/-- The parametrisation of the two tori of a pair of collars is injective. -/
theorem IsCollarPair.injective_core {X : TwistedLink} {F : Finset (Circle × Circle)}
    {c : Fin 2 → TorusLine → X.Y} (h : IsCollarPair X F c) :
    Function.Injective fun p : Fin 2 × (Circle × Circle) => c p.1 (p.2, 0) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ (e : c i (a, 0) = c j (b, 0))
  by_cases hij : i = j
  · subst hij
    exact Prod.ext rfl (congrArg Prod.fst ((h.1 i).1.injective e))
  · exfalso
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact disjoint_left.1 h.2 ⟨_, rfl⟩ ⟨_, e.symm⟩
    · exact disjoint_left.1 h.2 ⟨_, rfl⟩ ⟨_, e⟩
    · exact hij rfl

variable (S : D.StandardCobordism)

/-- The tori of the early end lie over the imaginary rays. -/
theorem left_of_core (t : ℝ) (k : Fin 2) (θ : Circle × Circle) :
    S.left (t, D.collar k (θ, 0)) =
      S.neck (θ, (if k = 0 then Complex.I else -Complex.I) * (Real.sqrt |t| : ℂ)) :=
  D.isCollarPair.injective_core.extend_apply _ _ (k, θ)

/-- Off the tori the early end is the first piece. -/
theorem left_of_off (t : ℝ) {y : X.Y} (hy : y ∉ D.tori) : S.left (t, y) = S.body (t, y) :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)

/-- The new tori of the late end lie over the real rays. -/
theorem right_of_core (t : ℝ) (k : Fin 2) (θ : Circle × Circle) :
    S.right (t, D.collar' k (θ, 0)) =
      S.neck (θ, (if k = 0 then -1 else 1) * (Real.sqrt |t| : ℂ)) :=
  D.isCollarPair'.injective_core.extend_apply _ _ (k, θ)

/-- Off the new tori the late end is the first piece through the inverse identification. -/
theorem right_of_off (t : ℝ) {y : X'.Y} (hy : y ∉ D.symm.tori) :
    S.right (t, y) = S.body (t, D.uncut y) :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)

/-! ### Times -/

/-- The points of a standard cobordism with time in `A`. -/
def timeSet (A : Set ℝ) : Set S.W :=
  S.body '' (A ×ˢ D.toriᶜ) ∪ S.neck '' {q | (q.2 ^ 2).re ∈ A}

/-- A point has one time. -/
theorem disjoint_timeSet {A B : Set ℝ} (h : Disjoint A B) :
    Disjoint (timeSet S A) (timeSet S B) := by
  have key : ∀ (a : ℝ) (y : X.Y) (θ : Circle × Circle) (z : ℂ), y ∉ D.tori →
      S.body (a, y) = S.neck (θ, z) → a = (z ^ 2).re := fun a y θ z hy e => by
    have hz : (z ^ 2).im ≠ 0 := fun h0 =>
      S.neck_notMem θ z h0 ⟨(a, y), ⟨trivial, hy⟩, e⟩
    rw [S.neck_eq θ z hz] at e
    have h2 : ((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)) ∈
        (univ : Set ℝ) ×ˢ D.toriᶜ := ⟨trivial, D.isCollarPair.notMem_coreTori _ θ hz⟩
    exact congrArg Prod.fst (S.injOn_body (x₁ := (a, y)) ⟨trivial, hy⟩ h2 e)
  rw [disjoint_left]
  rintro _ (⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, hz, rfl⟩)
    (⟨⟨b, y'⟩, ⟨hb, hy'⟩, e⟩ | ⟨⟨θ', z'⟩, hz', e⟩)
  · obtain rfl : b = a := congrArg Prod.fst
      (S.injOn_body (x₁ := (b, y')) ⟨trivial, hy'⟩ ⟨trivial, hy⟩ e)
    exact disjoint_left.1 h ha hb
  · exact disjoint_left.1 h ha (key a y θ' z' hy e.symm ▸ hz')
  · exact disjoint_left.1 h (key b y' θ z hy' e ▸ hz) hb
  · obtain ⟨-, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ S.injective_neck e
    exact disjoint_left.1 h hz hz'

/-- Every point has a time. -/
theorem timeSet_univ : timeSet S univ = univ := by
  refine eq_univ_of_forall fun m => ?_
  rcases (S.cover ▸ mem_univ m : m ∈ S.body '' (univ ×ˢ D.toriᶜ) ∪ range S.neck) with h | ⟨q, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨q, trivial, rfl⟩

/-- The points with time outside `A` are the others. -/
theorem compl_timeSet (A : Set ℝ) : (timeSet S A)ᶜ = timeSet S Aᶜ := by
  refine Subset.antisymm (fun m hm => ?_)
    (fun m hm h => disjoint_left.1 (disjoint_timeSet S disjoint_compl_right) h hm)
  rcases (timeSet_univ S).symm ▸ mem_univ m with ⟨⟨a, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨q, -, rfl⟩
  · by_cases ha : a ∈ A
    · exact absurd (Or.inl ⟨(a, y), ⟨ha, hy⟩, rfl⟩) hm
    · exact Or.inl ⟨(a, y), ⟨ha, hy⟩, rfl⟩
  · by_cases ha : (q.2 ^ 2).re ∈ A
    · exact absurd (Or.inr ⟨q, ha, rfl⟩) hm
    · exact Or.inr ⟨q, ha, rfl⟩

/-- The two tori of an excision form a closed set. -/
theorem isClosed_tori (D : TorusExcision X X') : IsClosed D.tori :=
  isClosed_iUnion_of_finite fun i => (isCompact_range
    ((D.isCollarPair.1 i).1.continuous.comp (by fun_prop))).isClosed

/-- An open set of times gives an open set of points. -/
theorem isOpen_timeSet {A : Set ℝ} (hA : IsOpen A) : IsOpen (timeSet S A) := by
  refine IsOpen.union ?_ (S.isLocalDiffeomorph_neck.isOpenMap _
    (hA.preimage (Complex.continuous_re.comp (continuous_snd.pow 2))))
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  rw [← S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.map_nhds_eq
    (show p ∈ univ ×ˢ D.toriᶜ from ⟨trivial, hp.2⟩)]
  exact image_mem_map ((hA.prod (isClosed_tori D).isOpen_compl).mem_nhds hp)

/-- A closed set of times gives a closed set of points. -/
theorem isClosed_timeSet {A : Set ℝ} (hA : IsClosed A) : IsClosed (timeSet S A) := by
  rw [← isOpen_compl_iff, compl_timeSet]
  exact isOpen_timeSet S hA.isOpen_compl

/-- The early end consists of the points with negative time. -/
theorem left_image_eq {A : Set ℝ} (hA : A ⊆ Iio 0) :
    S.left '' (A ×ˢ univ) = timeSet S A := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    by_cases hy : y ∈ D.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      refine Or.inr ⟨_, ?_, (left_of_core S t k θ).symm⟩
      show ((_ * (Real.sqrt |t| : ℂ)) ^ 2).re ∈ A
      have h : ((Real.sqrt |t| : ℂ)) ^ 2 = ((-t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg t), abs_of_neg (hA ht)]
      have hI : (if k = 0 then Complex.I else -Complex.I) ^ 2 = -1 := by
        split_ifs <;> simp
      rw [mul_pow, h, hI]
      simpa using ht
    · exact Or.inl ⟨(t, y), ⟨ht, hy⟩, (left_of_off S t hy).symm⟩
  · rintro _ (⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, hz, rfl⟩)
    · exact ⟨(t, y), ⟨ht, trivial⟩, left_of_off S t hy⟩
    · replace hz : (z ^ 2).re ∈ A := hz
      by_cases him : (z ^ 2).im = 0
      · refine ⟨((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, 0)), ⟨hz, trivial⟩, ?_⟩
        rw [left_of_core]
        refine congrArg S.neck (Prod.ext rfl ?_)
        have hneg : (z ^ 2).re < 0 := hA hz
        have hre : z.re = 0 := by
          rw [sq, Complex.mul_im] at him
          rw [sq, Complex.mul_re] at hneg
          rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
          · exact h
          · exfalso; rw [h] at hneg; nlinarith
        have habs : Real.sqrt |(z ^ 2).re| = |z.im| := by
          rw [← Real.sqrt_sq_eq_abs z.im]
          congr 1
          rw [abs_of_neg hneg, sq z, Complex.mul_re, hre]
          ring
        show (if (if 0 < z.im then (0 : Fin 2) else 1) = 0 then Complex.I else -Complex.I) *
          (Real.sqrt |(z ^ 2).re| : ℂ) = z
        rw [habs]
        rcases lt_trichotomy z.im 0 with h | h | h
        · apply Complex.ext <;> simp [hre, h.not_gt, abs_of_neg h]
        · apply Complex.ext <;> simp [hre, h]
        · apply Complex.ext <;> simp [hre, h, abs_of_pos h]
      · refine ⟨((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)),
          ⟨hz, trivial⟩, ?_⟩
        rw [left_of_off S _ (D.isCollarPair.notMem_coreTori _ θ him), S.neck_eq θ z him]

/-- The late end consists of the points with positive time. -/
theorem right_image_eq {A : Set ℝ} (hA : A ⊆ Ioi 0) :
    S.right '' (A ×ˢ univ) = timeSet S A := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, y⟩, ⟨ht, -⟩, rfl⟩
    by_cases hy : y ∈ D.symm.tori
    · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
      refine Or.inr ⟨_, ?_, (right_of_core S t k θ).symm⟩
      show ((_ * (Real.sqrt |t| : ℂ)) ^ 2).re ∈ A
      have h : ((Real.sqrt |t| : ℂ)) ^ 2 = ((t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg t), abs_of_pos (hA ht)]
      have h1 : (if k = 0 then (-1 : ℂ) else 1) ^ 2 = 1 := by
        split_ifs <;> simp
      rw [mul_pow, h, h1]
      simpa using ht
    · exact Or.inl ⟨(t, D.uncut y), ⟨ht, D.mapsTo_uncut hy⟩, (right_of_off S t hy).symm⟩
  · rintro _ (⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, hz, rfl⟩)
    · refine ⟨(t, D.cut y), ⟨ht, trivial⟩, ?_⟩
      rw [right_of_off S t (D.mapsTo_cut hy), D.uncut_cut y hy]
    · replace hz : (z ^ 2).re ∈ A := hz
      by_cases him : (z ^ 2).im = 0
      · refine ⟨((z ^ 2).re, D.collar' (if z.re < 0 then 0 else 1) (θ, 0)), ⟨hz, trivial⟩, ?_⟩
        rw [right_of_core]
        refine congrArg S.neck (Prod.ext rfl ?_)
        have hpos : 0 < (z ^ 2).re := hA hz
        have hi : z.im = 0 := by
          rw [sq, Complex.mul_im] at him
          rw [sq, Complex.mul_re] at hpos
          rcases mul_eq_zero.1 (show z.re * z.im = 0 by linarith) with h | h
          · exfalso; rw [h] at hpos; nlinarith
          · exact h
        have habs : Real.sqrt |(z ^ 2).re| = |z.re| := by
          rw [← Real.sqrt_sq_eq_abs z.re]
          congr 1
          rw [abs_of_pos hpos, sq z, Complex.mul_re, hi]
          ring
        show (if (if z.re < 0 then (0 : Fin 2) else 1) = 0 then (-1 : ℂ) else 1) *
          (Real.sqrt |(z ^ 2).re| : ℂ) = z
        rw [habs]
        rcases lt_trichotomy z.re 0 with h | h | h
        · apply Complex.ext <;> simp [hi, h, abs_of_neg h]
        · apply Complex.ext <;> simp [hi, h]
        · apply Complex.ext <;> simp [hi, h.not_gt, abs_of_pos h]
      · set y := D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im) with hy
        have hy' : y ∉ D.tori := D.isCollarPair.notMem_coreTori _ θ him
        refine ⟨((z ^ 2).re, D.cut y), ⟨hz, trivial⟩, ?_⟩
        rw [right_of_off S _ (D.mapsTo_cut hy'), D.uncut_cut y hy', S.neck_eq θ z him]

/-- The early and the late end do not meet. -/
theorem disjoint_standardEnds :
    Disjoint (S.left '' (Iio (-1) ×ˢ univ)) (S.right '' (Ioi 1 ×ˢ univ)) := by
  rw [left_image_eq S (Iio_subset_Iio (by norm_num)),
    right_image_eq S (Ioi_subset_Ioi (by norm_num))]
  refine disjoint_timeSet S (disjoint_left.2 fun x h1 h2 => ?_)
  simp only [mem_Iio, mem_Ioi] at h1 h2
  linarith

/-- The far parts of the early end are closed. -/
theorem isClosed_left_image {c : ℝ} (hc : c < -1) : IsClosed (S.left '' (Iic c ×ˢ univ)) := by
  rw [left_image_eq S (Iic_subset_Iio.2 (by linarith))]
  exact isClosed_timeSet S isClosed_Iic

/-- The far parts of the late end are closed. -/
theorem isClosed_right_image {c : ℝ} (hc : 1 < c) : IsClosed (S.right '' (Ici c ×ˢ univ)) := by
  rw [right_image_eq S (Ici_subset_Ioi.2 (by linarith))]
  exact isClosed_timeSet S isClosed_Ici

/-- The part between the two ends is compact. -/
theorem isCompact_standardMiddle :
    IsCompact (S.left '' (Iio (-1) ×ˢ univ) ∪ S.right '' (Ioi 1 ×ˢ univ))ᶜ := by
  rw [left_image_eq S (Iio_subset_Iio (by norm_num)),
    right_image_eq S (Ioi_subset_Ioi (by norm_num)), compl_union, compl_timeSet, compl_timeSet]
  have hcl : IsClosed (timeSet S (Iio (-1 : ℝ))ᶜ ∩ timeSet S (Ioi (1 : ℝ))ᶜ) :=
    (isClosed_timeSet S isOpen_Iio.isClosed_compl).inter
      (isClosed_timeSet S isOpen_Ioi.isClosed_compl)
  let Q : Set X.Y := (⋃ k, D.collar k '' (univ ×ˢ Ioo (-1) 1))ᶜ
  have hQ : IsClosed Q := IsOpen.isClosed_compl (isOpen_iUnion fun k =>
    (D.isCollarPair.1 k).1.isOpenMap _ (isOpen_univ.prod isOpen_Ioo))
  have hQt : Q ⊆ D.toriᶜ := fun y hy hT => by
    obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hT
    exact hy (mem_iUnion.2 ⟨k, (θ, 0), ⟨trivial, by norm_num⟩, rfl⟩)
  let Z : Set ℂ := {z | |(z ^ 2).re| ≤ 1 ∧ |(z ^ 2).im| ≤ 1}
  have hZ : IsCompact Z := by
    have hc : IsClosed Z := (isClosed_le (f := fun z : ℂ => |(z ^ 2).re|) (by fun_prop)
      continuous_const).inter
        (isClosed_le (f := fun z : ℂ => |(z ^ 2).im|) (by fun_prop) continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hc
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_)
    have h : ‖z‖ ^ 2 ≤ 2 := by
      rw [← norm_pow]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hz.1, hz.2])
    simp only [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg z]
  refine IsCompact.of_isClosed_subset (((isCompact_Icc.prod hQ.isCompact).image_of_continuousOn
    (S.isLocalDiffeomorphOn_body.contMDiffOn.continuousOn.mono
      (prod_mono (subset_univ (Icc (-1 : ℝ) 1)) hQt))).union
    ((isCompact_univ.prod hZ).image S.isLocalDiffeomorph_neck.contMDiff.continuous)) hcl ?_
  intro m hm
  have hmid : m ∈ timeSet S (Icc (-1) 1) := by
    rcases (timeSet_univ S).symm ▸ mem_univ m with ⟨⟨a, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨q, -, rfl⟩
    · refine Or.inl ⟨(a, y), ⟨⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩, hy⟩, rfl⟩
      · exact disjoint_left.1 (disjoint_timeSet S disjoint_compl_left) hm.1
          (Or.inl ⟨(a, y), ⟨h, hy⟩, rfl⟩)
      · exact disjoint_left.1 (disjoint_timeSet S disjoint_compl_left) hm.2
          (Or.inl ⟨(a, y), ⟨h, hy⟩, rfl⟩)
    · refine Or.inr ⟨q, ⟨le_of_not_gt fun h => ?_, le_of_not_gt fun h => ?_⟩, rfl⟩
      · exact disjoint_left.1 (disjoint_timeSet S disjoint_compl_left) hm.1 (Or.inr ⟨q, h, rfl⟩)
      · exact disjoint_left.1 (disjoint_timeSet S disjoint_compl_left) hm.2 (Or.inr ⟨q, h, rfl⟩)
  rcases hmid with ⟨⟨a, y⟩, ⟨ha, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, hz, rfl⟩
  · by_cases hyQ : y ∈ Q
    · exact Or.inl ⟨(a, y), ⟨ha, hyQ⟩, rfl⟩
    · obtain ⟨k, ⟨θ, s⟩, ⟨-, hs⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hyQ)
      have hs0 : s ≠ 0 := fun h => hy (mem_iUnion.2 ⟨k, θ, by rw [h]⟩)
      obtain ⟨z, hz, hk⟩ := exists_root_side (w := ⟨a, s⟩) hs0 k
      refine Or.inr ⟨(θ, z), ⟨trivial, ?_, ?_⟩, ?_⟩
      · rw [hz]; exact abs_le.2 ha
      · rw [hz]; exact (abs_lt.2 hs).le
      · rw [S.neck_eq θ z (by rw [hz]; exact hs0), hz, hk]
  · replace hz : -1 ≤ (z ^ 2).re ∧ (z ^ 2).re ≤ 1 := hz
    by_cases him : |(z ^ 2).im| ≤ 1
    · exact Or.inr ⟨(θ, z), ⟨trivial, abs_le.2 hz, him⟩, rfl⟩
    · have h0 : (z ^ 2).im ≠ 0 := fun h => him (by rw [h]; simp)
      refine Or.inl ⟨((z ^ 2).re, D.collar (if 0 < z.im then 0 else 1) (θ, (z ^ 2).im)),
        ⟨⟨hz.1, hz.2⟩, fun hh => ?_⟩, (S.neck_eq θ z h0).symm⟩
      obtain ⟨j, ⟨p, r⟩, ⟨-, hr⟩, e⟩ := mem_iUnion.1 hh
      refine him ?_
      by_cases hj : j = if 0 < z.im then 0 else 1
      · subst hj
        obtain rfl : r = (z ^ 2).im :=
          congrArg Prod.snd ((D.isCollarPair.1 _).1.injective e)
        exact (abs_lt.2 hr).le
      · exfalso
        fin_cases j <;> split_ifs at hj e
        all_goals first
          | exact hj rfl
          | exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨_, e.symm⟩
          | exact disjoint_left.1 D.isCollarPair.2 ⟨_, rfl⟩ ⟨_, e⟩

/-! ### The half cylinders -/

/-- The collar of a torus at a negative time is the neck read through a square root. -/
theorem left_collar_eq_neck {t : ℝ} (ht : t < 0) (k : Fin 2) (θ : Circle × Circle) (s : ℝ) :
    S.left (t, D.collar k (θ, s)) =
      S.neck (θ, (if k = 0 then Complex.I else -Complex.I) * Complex.sqrt (-⟨t, s⟩)) := by
  have ha : 0 < (-(⟨t, s⟩ : ℂ)).re := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    rw [left_of_core]
    refine congrArg S.neck (Prod.ext rfl ?_)
    show _ * (Real.sqrt |t| : ℂ) = _ * _
    have hle : (0 : ℂ) ≤ ((-t : ℝ) : ℂ) := by
      rw [Complex.zero_le_real]
      linarith
    rw [show (-(⟨t, 0⟩ : ℂ)) = ((-t : ℝ) : ℂ) by apply Complex.ext <;> simp,
      Complex.sqrt_of_nonneg hle, Complex.ofReal_re, abs_of_neg ht]
  · set z : ℂ := (if k = 0 then Complex.I else -Complex.I) * Complex.sqrt (-⟨t, s⟩) with hz
    have hI : (if k = 0 then Complex.I else -Complex.I) ^ 2 = -1 := by split_ifs <;> simp
    have hsq : z ^ 2 = ⟨t, s⟩ := by
      rw [hz, mul_pow, hI, Complex.sqrt, show ((2 : ℂ)⁻¹) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
        Complex.cpow_nat_inv_pow _ two_ne_zero]
      simp
    have hk : (if 0 < z.im then (0 : Fin 2) else 1) = k := by
      have hre := re_sqrt_pos ha
      rw [hz]
      fin_cases k
      · simp [hre]
      · simp [hre.le]
    rw [left_of_off S t (D.isCollarPair.notMem_coreTori k θ hs),
      S.neck_eq θ z (by rw [hsq]; exact hs), hsq, hk]

/-- The collar of a new torus at a positive time is the neck read through a square root. -/
theorem right_collar_eq_neck {t : ℝ} (ht : 0 < t) (k : Fin 2) (θ : Circle × Circle) (s : ℝ) :
    S.right (t, D.collar' k (θ, s)) =
      S.neck (θ, (if k = 0 then -1 else 1) * Complex.sqrt ⟨t, s⟩) := by
  have ha : 0 < (⟨t, s⟩ : ℂ).re := ht
  by_cases hs : s = 0
  · subst hs
    rw [right_of_core]
    refine congrArg S.neck (Prod.ext rfl ?_)
    show _ * (Real.sqrt |t| : ℂ) = _ * _
    have hle : (0 : ℂ) ≤ ((t : ℝ) : ℂ) := by
      rw [Complex.zero_le_real]
      linarith
    rw [show (⟨t, 0⟩ : ℂ) = ((t : ℝ) : ℂ) from rfl,
      Complex.sqrt_of_nonneg hle, Complex.ofReal_re, abs_of_pos ht]
  · set z : ℂ := (if k = 0 then -1 else 1) * Complex.sqrt ⟨t, s⟩ with hz
    have h1 : (if k = 0 then (-1 : ℂ) else 1) ^ 2 = 1 := by split_ifs <;> simp
    have hsq : z ^ 2 = ⟨t, s⟩ := by
      rw [hz, mul_pow, h1, Complex.sqrt, show ((2 : ℂ)⁻¹) = ((2 : ℕ) : ℂ)⁻¹ by norm_num,
        Complex.cpow_nat_inv_pow _ two_ne_zero, one_mul]
    rw [right_of_off S t (D.isCollarPair'.notMem_coreTori k θ hs),
      S.neck_eq θ z (by rw [hsq]; exact hs), hsq]
    refine congrArg (fun y => S.body (t, y)) ?_
    have him : 0 < (Complex.sqrt ⟨t, s⟩).im ↔ 0 < s := im_sqrt_pos_iff ha
    rcases lt_or_gt_of_ne hs with hneg | hpos
    · rw [show D.uncut (D.collar' k (θ, s)) = D.collar k (θ, s) from D.symm.cut_neg k θ s hneg]
      have h0 : (Complex.sqrt ⟨t, s⟩).im < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun h => hneg.not_gt (him.1 h)) fun h => hs ?_
        have h2 := congrArg Complex.im hsq
        rw [hz, mul_pow, h1, one_mul, sq, Complex.mul_im, h] at h2
        simpa using h2.symm
      congr 1
      rw [hz]
      fin_cases k
      · simp [h0]
      · simp [h0.not_gt]
    · rw [show D.uncut (D.collar' k (θ, s)) = D.collar k.rev (θ, s) from
        D.symm.cut_pos k θ s hpos]
      have h0 := him.2 hpos
      congr 1
      rw [hz]
      fin_cases k
      · simp [h0.not_gt]
      · simp [h0]

/-- A branch of the square root, times a constant, read on time and height beside a torus. -/
theorem isLocalDiffeomorphAt_rootNeck {ε σ : ℂ} (hε : ε ≠ 0) (hσ : σ ≠ 0)
    (p : ℝ × TorusLine) (hp : (σ * ⟨p.1, p.2.2⟩) ∈ Complex.slitPlane) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))) (𝓡 4) ∞
      (fun q : ℝ × TorusLine => S.neck (q.2.1, ε * Complex.sqrt (σ * ⟨q.1, q.2.2⟩))) p := by
  let F : ℂ → ℂ := fun w => ε * Complex.sqrt (σ * w)
  have he : ∀ q : ℝ × TorusLine, planeSlices.symm q = (q.2.1, (⟨q.1, q.2.2⟩ : ℂ)) := fun q => by
    show (q.2.1, Complex.equivRealProdCLM.symm (q.1, q.2.2)) = _
    exact Prod.ext rfl (Complex.ext (by simp) (by simp))
  have hF : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F ⟨p.1, p.2.2⟩ := by
    refine Manifold.isLocalDiffeomorphAt_of_analyticAt
      (analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cpow analyticAt_const hp)) ?_
    have hd := ((Complex.hasDerivAt_sqrt hp).comp (⟨p.1, p.2.2⟩ : ℂ)
      ((hasDerivAt_id _).const_mul σ)).const_mul ε
    rw [show F = fun y => ε * (Complex.sqrt ∘ HMul.hMul σ) y from rfl, hd.deriv]
    refine mul_ne_zero hε (mul_ne_zero (div_ne_zero ?_ two_ne_zero) (by simpa using hσ))
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hp)]
    exact Complex.exp_ne_zero _
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (IsLocalDiffeomorphAt.comp _ _ (planeSlices.symm.isLocalDiffeomorph p)
      (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap (f := id) (g := F)
          (x := p.2.1) ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph _) hF)
        (S.isLocalDiffeomorph_neck _))) (Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, he q]
  rfl

/-- At negative times the early end is a smooth cylinder. -/
theorem isLocalDiffeomorphAt_left {t : ℝ} (ht : t < 0) (y : X.Y) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ S.left (t, y) := by
  by_cases hy : y ∈ D.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Prod.map id (D.collar k) : ℝ × TorusLine → ℝ × X.Y)) (w := (t, (θ, 0)))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph t)
        (D.isCollarPair.isLocalDiffeomorph k (θ, 0)))
      (isLocalDiffeomorphAt_rootNeck S (ε := if k = 0 then Complex.I else -Complex.I) (σ := -1)
        (by split_ifs <;> simp) (by simp) (t, (θ, 0))
        (Or.inl (by simpa using ht))) ?_
    filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds ht)] with q hq
    show S.left (q.1, D.collar k q.2) = _
    rw [neg_one_mul]
    exact left_collar_eq_neck S hq k q.2.1 q.2.2
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (S.isLocalDiffeomorphOn_body ⟨(t, y), ⟨trivial, hy⟩⟩) ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      ((isClosed_tori D).isOpen_compl.mem_nhds hy)] with q hq
    exact (left_of_off S q.1 hq).symm

/-- At positive times the late end is a smooth cylinder. -/
theorem isLocalDiffeomorphAt_right {t : ℝ} (ht : 0 < t) (y : X'.Y) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ S.right (t, y) := by
  by_cases hy : y ∈ D.symm.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j := (Prod.map id (D.collar' k) : ℝ × TorusLine → ℝ × X'.Y)) (w := (t, (θ, 0)))
      (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph t)
        (D.isCollarPair'.isLocalDiffeomorph k (θ, 0)))
      (isLocalDiffeomorphAt_rootNeck S (ε := if k = 0 then -1 else 1) (σ := 1)
        (by split_ifs <;> simp) (by simp) (t, (θ, 0))
        (Or.inl (by simpa using ht))) ?_
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds ht)] with q hq
    show S.right (q.1, D.collar' k q.2) = _
    rw [one_mul]
    exact right_collar_eq_neck S hq k q.2.1 q.2.2
  · have hopen : IsOpen D.symm.toriᶜ := (isClosed_tori D.symm).isOpen_compl
    have hu : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.uncut y :=
      (D.preserves_uncut y hy).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
        (by filter_upwards [hopen.mem_nhds hy] with z hz using
          D.contMDiffOn_uncut.contMDiffAt (hopen.mem_nhds hz))
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph t) hu)
        (S.isLocalDiffeomorphOn_body ⟨(t, D.uncut y), ⟨trivial, D.mapsTo_uncut hy⟩⟩)) ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hopen.mem_nhds hy)] with q hq
    exact (right_of_off S q.1 hq).symm

/-- At positive times the late end is embedded. -/
theorem injOn_standardRight : InjOn S.right (Ioi (0 : ℝ) ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩ ⟨t', y'⟩ ⟨ht', -⟩ e
  obtain rfl : t = t' := by
    by_contra hne
    have h : ∀ (a : ℝ) (w : X'.Y), a ∈ Ioi (0 : ℝ) → S.right (a, w) ∈ timeSet S {a} := fun a w ha =>
      (right_image_eq S (singleton_subset_iff.2 ha)).subset ⟨(a, w), ⟨rfl, trivial⟩, rfl⟩
    exact disjoint_left.1 (disjoint_timeSet S (disjoint_singleton.2 hne)) (h t y ht)
      (e ▸ h t' y' ht')
  have hmix : ∀ (k : Fin 2) (θ : Circle × Circle) (w : X'.Y), w ∉ D.symm.tori →
      S.right (t, D.collar' k (θ, 0)) ≠ S.right (t, w) := fun k θ w hw h => by
    rw [right_of_core, right_of_off S t hw] at h
    refine S.neck_notMem θ _ ?_ ⟨(t, D.uncut w), ⟨trivial, D.mapsTo_uncut hw⟩, h.symm⟩
    fin_cases k <;> simp [sq, Complex.mul_im]
  by_cases hy : y ∈ D.symm.tori <;> by_cases hy' : y' ∈ D.symm.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨k', θ', rfl⟩ := mem_iUnion.1 hy'
    change S.right (t, D.collar' k (θ, 0)) = S.right (t, D.collar' k' (θ', 0)) at e
    rw [right_of_core, right_of_core] at e
    obtain ⟨hθ, hz⟩ := Prod.ext_iff.1 (S.injective_neck e)
    have hne : (Real.sqrt |t| : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (abs_pos.2 (ne_of_gt ht))).ne'
    have hk := mul_right_cancel₀ hne hz
    obtain rfl : k = k' := by
      fin_cases k <;> fin_cases k' <;> norm_num at hk <;> rfl
    exact Prod.ext rfl (congrArg (fun q => D.collar' k (q, 0)) hθ)
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    exact absurd e (hmix k θ y' hy')
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy'
    exact absurd e.symm (hmix k θ y hy)
  · rw [right_of_off S t hy, right_of_off S t hy'] at e
    have h := congrArg Prod.snd (S.injOn_body (x₁ := (t, D.uncut y))
      ⟨trivial, D.mapsTo_uncut hy⟩ (x₂ := (t, D.uncut y')) ⟨trivial, D.mapsTo_uncut hy'⟩ e)
    exact Prod.ext rfl (((D.cut_uncut y hy).symm.trans (congrArg D.cut h)).trans
      (D.cut_uncut y' hy'))

end FarTopology.Excision

end
