import Canon.Lemmas.Checks.Facts.StratumCoordinates
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Chord
import Canon.Lemmas.FurtherNotions.StratumCoordinates.Inverse
import Canon.Manifold.ConfigurationExtension
import Canon.Manifold.ConfigurationExtension.Witnesses.Metric
import Canon.Manifold.ConfigurationExtension.Witnesses.Naturality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Determinant

/-!
# Tests for forms that extend to the compactified configurations

Every point of the compactification, a configuration with compatible screens for all sets of
coinciding points, lies in exactly one open stratum and is determined by the screens of its family.
The strata of codimension one are those of the source, and near a point of the stratum of a nested
family the points of which some scales vanish lie in the stratum of the sets with these scales.

The coordinates near a stratum make its points with positive scales an open set of configurations,
with a smooth inverse: at zero scales they give back the configuration, at positive ones every
screen, and small positive scales give distinct points.  So on `ℝ³`, for any number of points, the
propagator and the form that is the volume form divided by the square of the distance of two of the
points extend, though they are unbounded on `M^m`; divided once more by the distance they do not.
Nor do functions with any finite number of derivatives, or functions that are smooth near the strata
of one set and not at a corner.  A function of one point extends exactly when it is smooth.

On every three-manifold one system of charts around each configuration is enough, any Riemannian
metric with its exponential map gives the same forms, and smooth embeddings pull them back.  So the
propagator of `ℝ³` still extends when a half turn is added to the charts; on the three-sphere the
distance of two points extends.
-/

noncomputable section

namespace Manifold.ConfigurationExtensionSanity

open Set Filter Gauge.AxelrodSinger FurtherNotions FurtherNotions.StratumCoordinates
open scoped Manifold ContDiff Topology

/-- Euclidean three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))}

/-- Any two sets of the family are nested or disjoint. -/
def Nested (𝒮 : Finset (Finset (Fin m))) : Prop :=
  ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

/-! ### Blocks, children and screens -/

theorem mem_nestedBlock {i j : Fin m} :
    j ∈ nestedBlock 𝒮 i ↔ j = i ∨ ∃ S ∈ 𝒮, i ∈ S ∧ j ∈ S := by
  simp [nestedBlock, and_assoc]

/-- Property. A screen does not see translations and positive dilations. -/
theorem normalisedScreen_affine {S : Finset (Fin m)} {v w : Fin m → R3} {a : R3} {κ : ℝ}
    (hκ : 0 < κ) (h : ∀ j ∈ S, w j = a + κ • v j) :
    normalisedScreen 𝒮 S w = normalisedScreen 𝒮 S v := by
  funext i
  simp only [normalisedScreen, screenProjection_smul h, norm_smul, Real.norm_eq_abs,
    abs_of_pos hκ, mul_pow, ← Finset.mul_sum, smul_smul]
  rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ.le, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hκ.ne', one_mul]

theorem normalisedScreen_of_notMem {S : Finset (Fin m)} {v : Fin m → R3} {i : Fin m}
    (hi : i ∉ S) : normalisedScreen 𝒮 S v i = 0 := by
  simp [normalisedScreen, screenProjection, hi]

theorem normalisedScreen_eq_of_mem (hn : Nested 𝒮) {S T : Finset (Fin m)} (hT : T ∈ 𝒮)
    (hTS : T ⊂ S) {i j : Fin m} (hi : i ∈ T) (hj : j ∈ T) (v : Fin m → R3) :
    normalisedScreen 𝒮 S v i = normalisedScreen 𝒮 S v j := by
  have hc : nestedChild 𝒮 S i = nestedChild 𝒮 S j :=
    nestedBlock_congr (fun A hA B hB => hn A (Finset.mem_filter.1 hA).1 B
      (Finset.mem_filter.1 hB).1) (Finset.mem_filter.2 ⟨hT, hTS⟩) hi hj
  simp only [normalisedScreen, screenProjection, hTS.subset hi, hTS.subset hj, if_true, hc]

/-- Property. The screens of a point of a stratum are normalised. -/
theorem normalisedScreen_self {M : Type*} {x : Fin m → M} {u : ↥𝒮 → Fin m → R3}
    (hp : IsStratumPoint 𝒮 x u) (S : ↥𝒮) : normalisedScreen 𝒮 S.1 (u S) = u S :=
  normalisedScreen_screen hp S

/-! ### The coordinates near a point of a stratum -/

theorem scaleProduct_pos {t : ↥𝒮 → ℝ} (ht : ∀ S, 0 < t S) (S : ↥𝒮) : 0 < scaleProduct t S :=
  Finset.prod_pos fun T _ => by split_ifs <;> simp [ht]

/-- Property. At zero scales the coordinates give back the configuration. -/
theorem stratumDisplacement_zero {M : Type*} {x : Fin m → M} {u v : ↥𝒮 → Fin m → R3}
    (hp : IsStratumPoint 𝒮 x u) {z : Fin m → R3} (hz : ∀ i j, x i = x j → z i = z j)
    (i : Fin m) : stratumDisplacement (z, v, (0 : ↥𝒮 → ℝ)) i = z i := by
  simp only [stratumDisplacement, scaleProduct_zero, zero_smul, Finset.sum_const_zero, add_zero]
  exact blockMean_nestedBlock (fun S hS i hi j hj =>
    hz i j ((hp.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩))) i

theorem contDiff_scale (S : ↥𝒮) : ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => q.2.2 S :=
  (contDiff_apply ℝ ℝ S).comp (contDiff_snd.comp contDiff_snd)

theorem contDiff_ite_scale (p : Prop) [Decidable p] (S : ↥𝒮) :
    ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => if p then q.2.2 S else 1 := by
  by_cases h : p
  · simp only [h, if_true]; exact contDiff_scale S
  · simp only [h, if_false]; exact contDiff_const

theorem differentiableAt_stratumDisplacement {q : StratumParameters 𝒮} (hq : q ∈ screenDomain 𝒮)
    (i : Fin m) : DifferentiableAt ℝ (fun q : StratumParameters 𝒮 => stratumDisplacement q i) q :=
  ((contDiffOn_stratumDisplacement i).contDiffAt (isOpen_screenDomain.mem_nhds hq)).differentiableAt
    (by simp)

/-- The position of the point `i` of the block `S` relative to the block, in the unit of the
block. -/
def offset (q : StratumParameters 𝒮) (S : ↥𝒮) (i : Fin m) : R3 :=
  normalisedScreen 𝒮 S.1 (q.2.1 S) i + ∑ R : ↥𝒮, if R.1 ⊂ S.1 then
    (∏ T : ↥𝒮, if R.1 ⊆ T.1 ∧ T.1 ⊂ S.1 then q.2.2 T else 1) •
      normalisedScreen 𝒮 R.1 (q.2.1 R) i else 0

/-- The position of the block `S`, read at its point `i`. -/
def blockPosition (q : StratumParameters 𝒮) (S : ↥𝒮) (i : Fin m) : R3 :=
  blockMean (nestedBlock 𝒮 i) q.1 + ∑ R : ↥𝒮, if S.1 ⊂ R.1 then
    scaleProduct q.2.2 R • normalisedScreen 𝒮 R.1 (q.2.1 R) i else 0

theorem contDiffOn_offset (S : ↥𝒮) (i : Fin m) :
    ContDiffOn ℝ ∞ (fun q : StratumParameters 𝒮 => offset q S i) (screenDomain 𝒮) := by
  refine (contDiffOn_normalisedScreen S i).add (ContDiffOn.sum fun R _ => ?_)
  by_cases h : R.1 ⊂ S.1
  · simp only [h, if_true]
    exact (contDiff_prod fun T _ => contDiff_ite_scale _ T).contDiffOn.smul
      (contDiffOn_normalisedScreen R i)
  · simp only [h, if_false]
    exact contDiffOn_const

/-- Property. The points of a block are the block moved by the scaled offsets. -/
theorem stratumDisplacement_eq_offset (hn : Nested 𝒮) (h2 : ∀ S ∈ 𝒮, 2 ≤ S.card)
    (q : StratumParameters 𝒮) {S : ↥𝒮} {i₀ i : Fin m} (hi₀ : i₀ ∈ S.1) (hi : i ∈ S.1) :
    stratumDisplacement q i =
      blockPosition q S i₀ + scaleProduct q.2.2 S • offset q S i := by
  simp only [stratumDisplacement, blockPosition, offset, smul_add, Finset.smul_sum]
  rw [nestedBlock_congr hn S.2 hi hi₀,
    show scaleProduct q.2.2 S • normalisedScreen 𝒮 S.1 (q.2.1 S) i =
      ∑ R : ↥𝒮, if R = S then scaleProduct q.2.2 R • normalisedScreen 𝒮 R.1 (q.2.1 R) i else 0
      by simp]
  rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun R _ => ?_
  by_cases hRS : R = S
  · subst hRS
    simp
  have hne : R.1 ≠ S.1 := fun h => hRS (Subtype.ext h)
  rw [if_neg hRS, zero_add]
  rcases hn R.1 R.2 S.1 S.2 with h | h | h
  · have hss : R.1 ⊂ S.1 := h.ssubset_of_ne hne
    rw [if_neg fun h' => hne (hss.subset.antisymm h'.subset), if_pos hss, zero_add, smul_smul]
    congr 1
    rw [scaleProduct, scaleProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun T _ => ?_
    by_cases hST : S.1 ⊆ T.1
    · rw [if_pos (h.trans hST), if_pos hST, if_neg fun h' => h'.2.not_subset hST, mul_one]
    · rw [if_neg hST, one_mul]
      by_cases hRT : R.1 ⊆ T.1
      · obtain ⟨l, hl⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (h2 R.1 R.2))
        rcases hn T.1 T.2 S.1 S.2 with h' | h' | h'
        · rw [if_pos hRT, if_pos ⟨hRT, h'.ssubset_of_ne fun e => hST (e ▸ le_rfl)⟩]
        · exact absurd h' hST
        · exact absurd (h hl) (Finset.disjoint_left.1 h' (hRT hl))
      · rw [if_neg hRT, if_neg fun h' => hRT h'.1]
  · have hss : S.1 ⊂ R.1 := h.ssubset_of_ne (Ne.symm hne)
    rw [if_pos hss, if_neg fun h' => hne (h'.subset.antisymm hss.subset), smul_zero, add_zero,
      normalisedScreen_eq_of_mem hn S.2 hss hi hi₀]
  · rw [normalisedScreen_of_notMem fun hiR => Finset.disjoint_left.1 h hiR hi,
      if_neg fun h' => Finset.disjoint_left.1 h (h'.subset hi₀) hi₀,
      if_neg fun h' => Finset.disjoint_left.1 h.symm hi
        (absurd (h'.subset) fun hR => by
          obtain ⟨l, hl⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (h2 R.1 R.2))
          exact Finset.disjoint_left.1 h hl (hR hl))]
    simp

section Near

variable {z : Fin m → R3} {u : ↥𝒮 → Fin m → R3} (hp : IsStratumPoint 𝒮 z u)
include hp

theorem offset_zero (S : ↥𝒮) (i : Fin m) :
    offset (z, u, (0 : ↥𝒮 → ℝ)) S i = u S i := by
  simp only [offset, normalisedScreen_self hp]
  rw [Finset.sum_eq_zero fun R _ => ?_, add_zero]
  split_ifs with h
  · rw [Finset.prod_eq_zero (Finset.mem_univ R) (by rw [if_pos ⟨le_rfl, h⟩]; rfl), zero_smul]
  · rfl

/-- Property. The difference of two points is a product of scales times a vector that is smooth
and does not vanish near the point of the stratum. -/
theorem exists_separation {i j : Fin m} (hij : i ≠ j) :
    ∃ (κ : StratumParameters 𝒮 → ℝ) (d : StratumParameters 𝒮 → R3), ContDiff ℝ ∞ κ ∧
      ContDiffOn ℝ ∞ d (screenDomain 𝒮) ∧ d (z, u, 0) ≠ 0 ∧
      (∀ q, (∀ S, 0 < q.2.2 S) → 0 < κ q) ∧
      ∀ q, stratumDisplacement q i - stratumDisplacement q j = κ q • d q := by
  let 𝒯 := Finset.univ.filter fun S : ↥𝒮 => i ∈ S.1 ∧ j ∈ S.1
  rcases 𝒯.eq_empty_or_nonempty with h0 | hne
  · refine ⟨fun _ => 1, fun q => stratumDisplacement q i - stratumDisplacement q j,
      contDiff_const, (contDiffOn_stratumDisplacement i).sub (contDiffOn_stratumDisplacement j),
      ?_, fun _ _ => one_pos, fun q => (one_smul _ _).symm⟩
    dsimp only
    rw [stratumDisplacement_zero hp (fun _ _ h => h), stratumDisplacement_zero hp (fun _ _ h => h),
      sub_ne_zero, Ne, hp.eq_iff]
    rintro (h | ⟨S, hS, hi, hj⟩)
    · exact hij h
    · have : (⟨S, hS⟩ : ↥𝒮) ∈ 𝒯 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, hj⟩
      simp [h0] at this
  · obtain ⟨S, hS, hmin⟩ := 𝒯.exists_min_image (fun S => S.1.card) hne
    obtain ⟨-, hi, hj⟩ := Finset.mem_filter.1 hS
    refine ⟨fun q => scaleProduct q.2.2 S, fun q => offset q S i - offset q S j,
      contDiff_prod fun T _ => contDiff_ite_scale _ T,
      (contDiffOn_offset S i).sub (contDiffOn_offset S j), ?_,
      fun q hq => scaleProduct_pos hq S, fun q => ?_⟩
    · dsimp only
      rw [offset_zero hp, offset_zero hp, sub_ne_zero]
      intro he
      rcases hp.separates S i hi j hj he with h | ⟨T, hT, hTS, hiT, hjT⟩
      · exact hij h
      · exact absurd (hmin ⟨T, hT⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hiT, hjT⟩))
          (not_le.2 (Finset.card_lt_card hTS))
    · rw [stratumDisplacement_eq_offset hp.nested hp.two_le_card q hi hi,
        stratumDisplacement_eq_offset hp.nested hp.two_le_card q hi hj, smul_sub]
      abel

/-- Property. Near the point of the stratum positive scales give distinct points. -/
theorem eventually_injective : ∀ᶠ q in 𝓝 ((z, u, 0) : StratumParameters 𝒮),
    (∀ S, 0 < q.2.2 S) → Function.Injective (stratumDisplacement q) := by
  have h : ∀ i j : Fin m, ∀ᶠ q in 𝓝 ((z, u, 0) : StratumParameters 𝒮),
      i ≠ j → (∀ S, 0 < q.2.2 S) → stratumDisplacement q i ≠ stratumDisplacement q j := by
    intro i j
    by_cases hij : i = j
    · exact Eventually.of_forall fun q h => absurd hij h
    obtain ⟨κ, d, -, hd, hd0, hκ, he⟩ := exists_separation hp hij
    filter_upwards [(hd.continuousOn.continuousAt
      (isOpen_screenDomain.mem_nhds (mem_screenDomain hp z 0))).eventually_ne hd0]
      with q hq _ hpos
    rw [← sub_ne_zero, he]
    exact smul_ne_zero (hκ q hpos).ne' hq
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (h i)] with q hq hpos i j hij
  exact not_not.1 fun hne => hq i j hne hpos hij

/-- Property. At positive scales the configuration has the screens of the stratum point. -/
theorem normalisedScreen_stratumDisplacement {t : ↥𝒮 → ℝ} (ht : ∀ S, 0 < t S) (S : ↥𝒮) :
    normalisedScreen 𝒮 S.1 (stratumDisplacement (z, u, t)) = u S := by
  have hS := scaleProduct_pos ht S
  funext i
  simp only [normalisedScreen, screenProjection_stratumDisplacement hp, norm_smul, mul_pow,
    ← Finset.mul_sum, hp.norm_eq_one S, mul_one, Real.norm_eq_abs, sq_abs]
  rw [Real.sqrt_sq hS.le, smul_smul, inv_mul_cancel₀ hS.ne', one_smul]

end Near

/-- Property. The points of an open stratum with a positive scale for each set of the family are, by
a smooth map with a smooth inverse, an open set of configurations. -/
theorem exists_contDiffOn_inverse (𝒮 : Finset (Finset (Fin m))) :
    ∃ (V : Set (Fin m → R3)) (Θ : (Fin m → R3) → StratumParameters 𝒮), IsOpen V ∧
      ContDiffOn ℝ ∞ Θ V ∧
      (∀ y ∈ V, IsStratumPoint 𝒮 (Θ y).1 (Θ y).2.1 ∧ (∀ S, 0 < (Θ y).2.2 S) ∧
        stratumDisplacement (Θ y) = y) ∧
      ∀ q : StratumParameters 𝒮, IsStratumPoint 𝒮 q.1 q.2.1 → (∀ S, 0 < q.2.2 S) →
        stratumDisplacement q ∈ V ∧ Θ (stratumDisplacement q) = q :=
  StratumCoordinates.exists_contDiffOn_inverse 𝒮

/-- Property. Near a point of a stratum every configuration has coordinates: if its points tend to
those of the stratum point and its screens at the sets of the family to the given ones, then its
coordinates tend to those of the stratum point. -/
theorem exists_coordinates {z : Fin m → R3} {u : ↥𝒮 → Fin m → R3} (hp : IsStratumPoint 𝒮 z u)
    {l : Filter (Fin m → R3)} (hl : l ≤ 𝓝 z)
    (hs : ∀ S : ↥𝒮, Tendsto (normalisedScreen ∅ S.1) l (𝓝 (u S))) :
    ∃ q : (Fin m → R3) → StratumParameters 𝒮, Tendsto q l (𝓝 (z, u, 0)) ∧
      ∀ᶠ y in l, (∀ S, 0 < (q y).2.2 S) ∧ stratumDisplacement (q y) = y :=
  Checks.StratumCoordinates.exists_coordinates hp hl hs

/-! ### How the strata fit together -/

/-- Example. Every nested family of sets of at least two points has a stratum, in every space with
enough points. -/
theorem exists_isStratumPoint {M : Type*} {y : Fin m → M} (hy : Function.Injective y)
    (h2 : ∀ S ∈ 𝒮, 2 ≤ S.card) (hn : Nested 𝒮) :
    ∃ (x : Fin m → M) (u : ↥𝒮 → Fin m → R3), IsStratumPoint 𝒮 x u :=
  Checks.StratumCoordinates.exists_isStratumPoint hy h2 hn

/-- Property. The points of a set of two or more indices coincide exactly when the set lies in a
member of the family. -/
theorem forall_eq_iff {M : Type*} {x : Fin m → M} {u : ↥𝒮 → Fin m → R3}
    (hp : IsStratumPoint 𝒮 x u) {A : Finset (Fin m)} (hA : 2 ≤ A.card) :
    (∀ i ∈ A, ∀ j ∈ A, x i = x j) ↔ ∃ S ∈ 𝒮, A ⊆ S := by
  constructor
  · intro h
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
    have hS := ((hp.eq_iff i j).1 (h i hi j hj)).resolve_left hij
    obtain ⟨S, hS, hmax⟩ := (𝒮.filter fun S => i ∈ S).exists_max_image Finset.card
      (hS.imp fun S hS => Finset.mem_filter.2 ⟨hS.1, hS.2.1⟩)
    obtain ⟨hS𝒮, hiS⟩ := Finset.mem_filter.1 hS
    refine ⟨S, hS𝒮, fun l hl => ?_⟩
    rcases (hp.eq_iff i l).1 (h i hi l hl) with rfl | ⟨T, hT, hiT, hlT⟩
    · exact hiS
    · rcases hp.nested S hS𝒮 T hT with h' | h' | h'
      · exact (Finset.eq_of_subset_of_card_le h' (hmax T (Finset.mem_filter.2 ⟨hT, hiT⟩))).ge hlT
      · exact h' hlT
      · exact absurd hiT (Finset.disjoint_left.1 h' hiS)
  · rintro ⟨S, hS, hAS⟩ i hi j hj
    exact (hp.eq_iff i j).2 (Or.inr ⟨S, hS, hAS hi, hAS hj⟩)

/-- Property. On a set of two or more indices inside a member of the family the screen of the
smallest such member is not constant, so that its restriction is a screen again. -/
theorem exists_restriction_ne {M : Type*} {x : Fin m → M} {u : ↥𝒮 → Fin m → R3}
    (hp : IsStratumPoint 𝒮 x u) {A : Finset (Fin m)} (hA : 2 ≤ A.card) {S : ↥𝒮} (hAS : A ⊆ S.1)
    (hmin : ∀ T ∈ 𝒮, A ⊆ T → S.1 ⊆ T) : ∃ i ∈ A, ∃ j ∈ A, u S i ≠ u S j := by
  by_contra! h
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hA
  obtain ⟨T, hT, hmax⟩ := (𝒮.filter fun T => i ∈ T ∧ T ⊂ S.1).exists_max_image Finset.card
    ((hp.separates S i (hAS hi) j (hAS hj) (h i hi j hj)).resolve_left hij |>.imp fun T hT =>
      Finset.mem_filter.2 ⟨hT.1, hT.2.2.1, hT.2.1⟩)
  obtain ⟨hT𝒮, hiT, hTS⟩ := Finset.mem_filter.1 hT
  refine hTS.not_subset (hmin T hT𝒮 fun l hl => ?_)
  rcases hp.separates S i (hAS hi) l (hAS hl) (h i hi l hl) with rfl | ⟨R, hR, hRS, hiR, hlR⟩
  · exact hiT
  · rcases hp.nested T hT𝒮 R hR with h' | h' | h'
    · exact (Finset.eq_of_subset_of_card_le h'
        (hmax R (Finset.mem_filter.2 ⟨hR, hiR, hRS⟩))).ge hlR
    · exact h' hlR
    · exact absurd hiR (Finset.disjoint_left.1 h' hiT)

/-- Value. The strata of codimension one: only the points of one set coincide, and its screen has
distinct components with sum zero. -/
theorem isStratumPoint_singleton_iff {M : Type*} {S : Finset (Fin m)} {x : Fin m → M}
    {v : Fin m → R3} :
    IsStratumPoint {S} x (fun _ => v) ↔ 2 ≤ S.card ∧
      (∀ i j, x i = x j ↔ i = j ∨ i ∈ S ∧ j ∈ S) ∧ Set.InjOn v S ∧ ∑ i ∈ S, v i = 0 ∧
        ∑ i ∈ S, ‖v i‖ ^ 2 = 1 ∧ ∀ i ∉ S, v i = 0 := by
  have hS : ∀ T : ↥({S} : Finset (Finset (Fin m))), T.1 = S := fun T => Finset.mem_singleton.1 T.2
  let S' : ↥({S} : Finset (Finset (Fin m))) := ⟨S, Finset.mem_singleton_self S⟩
  constructor
  · intro h
    refine ⟨h.two_le_card S S'.2, fun i j => by simpa using h.eq_iff i j, fun i hi j hj he => ?_,
      h.sum_eq_zero S', h.norm_eq_one S', h.eq_zero S'⟩
    refine (h.separates S' i hi j hj he).resolve_right ?_
    rintro ⟨T, hT, hTS, -⟩
    exact hTS.ne (Finset.mem_singleton.1 hT)
  · rintro ⟨h2, he, hi, hs, hn, h0⟩
    refine ⟨by simpa using h2, by simp, fun i j => by simpa using he i j, fun T i hiT => ?_,
      fun T => ?_, fun T => ?_, fun T R hR hRT => ?_, fun T i hiT j hjT h => Or.inl ?_⟩
    · exact h0 i (hS T ▸ hiT)
    · rw [hS T, hs]
    · rw [hS T, hn]
    · exact absurd (Finset.mem_singleton.1 hR) (hS T ▸ hRT.ne)
    · exact hi (hS T ▸ hiT) (hS T ▸ hjT) h

/-! ### The compactification is the disjoint union of the strata -/

section Partition

variable {M : Type*}

/-- The set `S` has at least two points, and they all coincide in the configuration `x`. -/
def Coincide (x : Fin m → M) (S : Finset (Fin m)) : Prop :=
  2 ≤ S.card ∧ ∀ i ∈ S, ∀ j ∈ S, x i = x j

/-- The screen `w` collapses the set `T`. -/
def Collapses (w : Fin m → R3) (T : Finset (Fin m)) : Prop :=
  ∀ i ∈ T, ∀ j ∈ T, w i = w j

/-- The point set of the compactification: a configuration `x` with one screen `v S` for every set
`S` of at least two points that coincide in it.  A screen that does not collapse a smaller set
restricts to the screen of that set, up to translation and positive dilation. -/
structure IsScreenSystem (x : Fin m → M) (v : Finset (Fin m) → Fin m → R3) : Prop where
  /-- Only coinciding points have a screen. -/
  eq_zero_of_not : ∀ S, ¬ Coincide x S → v S = 0
  /-- A screen is zero outside its set. -/
  eq_zero : ∀ S, ∀ i ∉ S, v S i = 0
  /-- A screen has sum zero. -/
  sum_eq_zero : ∀ S, ∑ i ∈ S, v S i = 0
  /-- A screen has norm one. -/
  norm_eq_one : ∀ S, Coincide x S → ∑ i ∈ S, ‖v S i‖ ^ 2 = 1
  /-- Screens are compatible. -/
  compatible : ∀ S, Coincide x S → ∀ T ⊆ S, 2 ≤ T.card → ¬ Collapses (v S) T →
    ∃ (a : R3) (κ : ℝ), 0 < κ ∧ ∀ i ∈ T, v S i = a + κ • v T i

theorem not_collapses_self {S : Finset (Fin m)} {w : Fin m → R3} (h0 : ∑ i ∈ S, w i = 0)
    (h1 : ∑ i ∈ S, ‖w i‖ ^ 2 = 1) : ¬ Collapses w S := by
  intro h
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp at h1
  have hS : ∀ i ∈ S, w i = w j := fun i hi => h i hi j hj
  rw [Finset.sum_congr rfl hS, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at h0
  have hw : w j = 0 := h0.resolve_left (by exact_mod_cast (Finset.card_pos.2 ⟨j, hj⟩).ne')
  rw [Finset.sum_eq_zero fun i hi => by rw [hS i hi, hw]; simp] at h1
  exact zero_ne_one h1

theorem Collapses.mono {w : Fin m → R3} {S T : Finset (Fin m)} (h : Collapses w S) (hT : T ⊆ S) :
    Collapses w T :=
  fun i hi j hj => h i (hT hi) j (hT hj)

theorem Collapses.union {w : Fin m → R3} {S T : Finset (Fin m)} (hS : Collapses w S)
    (hT : Collapses w T) {l : Fin m} (hlS : l ∈ S) (hlT : l ∈ T) : Collapses w (S ∪ T) := by
  have h : ∀ i ∈ S ∪ T, w i = w l := fun i hi =>
    (Finset.mem_union.1 hi).elim (fun h => hS i h l hlS) fun h => hT i h l hlT
  exact fun i hi j hj => (h i hi).trans (h j hj).symm

theorem Coincide.union {x : Fin m → M} {S T : Finset (Fin m)} (hS : Coincide x S)
    (hT : Coincide x T) {l : Fin m} (hlS : l ∈ S) (hlT : l ∈ T) : Coincide x (S ∪ T) := by
  have h : ∀ i ∈ S ∪ T, x i = x l := fun i hi =>
    (Finset.mem_union.1 hi).elim (fun h => hS.2 i h l hlS) fun h => hT.2 i h l hlT
  exact ⟨hS.1.trans (Finset.card_le_card Finset.subset_union_left),
    fun i hi j hj => (h i hi).trans (h j hj).symm⟩

namespace IsScreenSystem

variable {x : Fin m → M} {v : Finset (Fin m) → Fin m → R3} (hv : IsScreenSystem x v)
include hv

theorem not_collapses {S : Finset (Fin m)} (hS : Coincide x S) : ¬ Collapses (v S) S :=
  not_collapses_self (hv.sum_eq_zero S) (hv.norm_eq_one S hS)

/-- If the screen of `S` does not collapse `T ⊆ S`, both screens collapse the same subsets of
`T`. -/
theorem collapses_iff {S T A : Finset (Fin m)} (hS : Coincide x S) (hTS : T ⊆ S)
    (hT : 2 ≤ T.card) (h : ¬ Collapses (v S) T) (hA : A ⊆ T) :
    Collapses (v S) A ↔ Collapses (v T) A := by
  obtain ⟨a, κ, hκ, ha⟩ := hv.compatible S hS T hTS hT h
  refine forall₄_congr fun i hi j hj => ?_
  rw [ha i (hA hi), ha j (hA hj), add_right_inj]
  exact (smul_right_injective _ hκ.ne').eq_iff

end IsScreenSystem

open Classical in
/-- The sets of coinciding points that every larger screen collapses. -/
def collapsedSets (x : Fin m → M) (v : Finset (Fin m) → Fin m → R3) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S => Coincide x S ∧ ∀ T, S ⊂ T → Coincide x T → Collapses (v T) S

theorem mem_collapsedSets {x : Fin m → M} {v : Finset (Fin m) → Fin m → R3}
    {S : Finset (Fin m)} : S ∈ collapsedSets x v ↔
      Coincide x S ∧ ∀ T, S ⊂ T → Coincide x T → Collapses (v T) S := by
  classical
  simp [collapsedSets]

theorem isStratumPoint_collapsedSets {x : Fin m → M} {v : Finset (Fin m) → Fin m → R3}
    (hv : IsScreenSystem x v) : IsStratumPoint (collapsedSets x v) x fun S => v S := by
  classical
  refine ⟨fun S hS => (mem_collapsedSets.1 hS).1.1, fun S hS T hT => ?_, fun i j => ?_,
    fun S => hv.eq_zero S, fun S => hv.sum_eq_zero S,
    fun S => hv.norm_eq_one S (mem_collapsedSets.1 S.2).1,
    fun S T hT hTS => (mem_collapsedSets.1 hT).2 S hTS (mem_collapsedSets.1 S.2).1,
    fun S i hi j hj hij => ?_⟩
  · obtain ⟨hS, hS'⟩ := mem_collapsedSets.1 hS
    obtain ⟨hT, hT'⟩ := mem_collapsedSets.1 hT
    by_contra! h
    obtain ⟨l, hlS, hlT⟩ := Finset.not_disjoint_iff.1 h.2.2
    have hU := hS.union hT hlS hlT
    refine hv.not_collapses hU ((hS' _ ?_ hU).union (hT' _ ?_ hU) hlS hlT)
    · exact Finset.subset_union_left.ssubset_of_ne fun e => h.2.1 (e ▸ Finset.subset_union_right)
    · exact Finset.subset_union_right.ssubset_of_ne fun e => h.1 (e ▸ Finset.subset_union_left)
  · refine ⟨fun h => or_iff_not_imp_left.2 fun hij => ?_, ?_⟩
    · let S : Finset (Fin m) := Finset.univ.filter fun l => x l = x i
      have hi : i ∈ S := by simp [S]
      have hj : j ∈ S := by simp [S, h]
      have hS : Coincide x S := ⟨Finset.one_lt_card.2 ⟨i, hi, j, hj, hij⟩, fun a ha b hb => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        rw [ha, hb]⟩
      refine ⟨S, mem_collapsedSets.2 ⟨hS, fun T hST hT => ?_⟩, hi, hj⟩
      refine absurd (fun l hl => ?_) hST.2
      simp [S, hT.2 l hl i (hST.1 hi)]
    · rintro (rfl | ⟨S, hS, hi, hj⟩)
      · rfl
      · exact (mem_collapsedSets.1 hS).1.2 i hi j hj
  · refine or_iff_not_imp_left.2 fun hne => ?_
    obtain ⟨hS, hS'⟩ := mem_collapsedSets.1 S.2
    let T : Finset (Fin m) := S.1.filter fun l => v S l = v S i
    have hTS : T ⊆ S.1 := Finset.filter_subset _ _
    have hiT : i ∈ T := by simp [T, hi]
    have hjT : j ∈ T := by simp [T, hj, hij]
    have hT2 : 2 ≤ T.card := Finset.one_lt_card.2 ⟨i, hiT, j, hjT, hne⟩
    have hT : Coincide x T := ⟨hT2, fun a ha b hb => hS.2 a (hTS ha) b (hTS hb)⟩
    have hc : Collapses (v S) T := fun a ha b hb => by
      rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2]
    have hne' : T ≠ S.1 := fun e => hv.not_collapses hS (e ▸ hc)
    refine ⟨T, mem_collapsedSets.2 ⟨hT, fun U hTU hU => ?_⟩, hTS.ssubset_of_ne hne', hiT, hjT⟩
    by_contra hUT
    have hW : Coincide x (U ∪ S.1) := hU.union hS (hTU.1 hiT) hi
    by_cases hWU : Collapses (v (U ∪ S.1)) U
    · by_cases hUS : U ⊆ S.1
      · -- the screen of `S` separates `U`
        have h1 : ¬ Collapses (v S) U := fun h => hTU.2 fun l hl =>
          Finset.mem_filter.2 ⟨hUS hl, h l hl i (hTU.1 hiT)⟩
        exact hUT ((hv.collapses_iff hS hUS hU.1 h1 hTU.1).1 hc)
      · have hSW : S.1 ⊂ U ∪ S.1 := Finset.subset_union_right.ssubset_of_ne fun e =>
          hUS (e ▸ Finset.subset_union_left)
        exact hv.not_collapses hW (hWU.union (hS' _ hSW hW) (hTU.1 hiT) hi)
    · by_cases hUS : U ⊆ S.1
      · have h1 : ¬ Collapses (v S) U := fun h => hTU.2 fun l hl =>
          Finset.mem_filter.2 ⟨hUS hl, h l hl i (hTU.1 hiT)⟩
        exact hUT ((hv.collapses_iff hS hUS hU.1 h1 hTU.1).1 hc)
      · have hSW : S.1 ⊂ U ∪ S.1 := Finset.subset_union_right.ssubset_of_ne fun e =>
          hUS (e ▸ Finset.subset_union_left)
        exact hUT ((hv.collapses_iff hW Finset.subset_union_left hU.1 hWU hTU.1).1
          ((hS' _ hSW hW).mono hTS))

theorem coincide_of_mem {x : Fin m → M} {u : ↥𝒮 → Fin m → R3} (hp : IsStratumPoint 𝒮 x u)
    {S : Finset (Fin m)} (hS : S ∈ 𝒮) : Coincide x S :=
  ⟨hp.two_le_card S hS, fun i hi j hj => (hp.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)⟩

/-- Coinciding points lie in a set of the family whose screen does not collapse them. -/
theorem exists_not_collapses {x : Fin m → M} {u : ↥𝒮 → Fin m → R3} (hp : IsStratumPoint 𝒮 x u)
    {S : Finset (Fin m)} (hS : Coincide x S) : ∃ R : ↥𝒮, S ⊆ R.1 ∧ ¬ Collapses (u R) S := by
  obtain ⟨R₀, hR₀, hSR₀⟩ := (forall_eq_iff hp hS.1).1 hS.2
  obtain ⟨R, hR, hmin⟩ := (𝒮.filter (S ⊆ ·)).exists_min_image Finset.card
    ⟨R₀, Finset.mem_filter.2 ⟨hR₀, hSR₀⟩⟩
  obtain ⟨hR, hSR⟩ := Finset.mem_filter.1 hR
  obtain ⟨i, hi, j, hj, hij⟩ := exists_restriction_ne hp hS.1 (S := ⟨R, hR⟩) hSR
    fun T hT hST => by
      obtain ⟨l, hl⟩ := Finset.card_pos.1 (two_pos.trans_le hS.1)
      rcases hp.nested R hR T hT with h | h | h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (hmin T (Finset.mem_filter.2 ⟨hT, hST⟩))).ge
      · exact absurd (hST hl) (Finset.disjoint_left.1 h (hSR hl))
  exact ⟨⟨R, hR⟩, hSR, fun h => hij (h i hi j hj)⟩

/-- Property. The compactification is the disjoint union of the open strata: every point of it
lies in the stratum of exactly one nested family. -/
theorem existsUnique_isStratumPoint {x : Fin m → M} {v : Finset (Fin m) → Fin m → R3}
    (hv : IsScreenSystem x v) :
    ∃! 𝒮 : Finset (Finset (Fin m)), IsStratumPoint 𝒮 x fun S => v S := by
  refine ⟨collapsedSets x v, isStratumPoint_collapsedSets hv, fun 𝒯 hp => ?_⟩
  ext S
  refine ⟨fun hS => mem_collapsedSets.2 ⟨coincide_of_mem hp hS, fun T hST hT => ?_⟩, fun hS => ?_⟩
  · obtain ⟨R, hTR, hR⟩ := exists_not_collapses hp hT
    exact (hv.collapses_iff (coincide_of_mem hp R.2) hTR hT.1 hR hST.1).1
      (hp.constant R S hS (hST.trans_subset hTR))
  · obtain ⟨hS, hS'⟩ := mem_collapsedSets.1 hS
    obtain ⟨R, hSR, hR⟩ := exists_not_collapses hp hS
    rcases hSR.eq_or_ssubset with h | h
    · exact h ▸ R.2
    · exact absurd (hS' R h (coincide_of_mem hp R.2)) hR

/-- Screens of sum zero and norm one that agree up to translation and positive dilation are
equal. -/
theorem screen_unique {S : Finset (Fin m)} {w w' : Fin m → R3} (h0 : ∑ i ∈ S, w i = 0)
    (h1 : ∑ i ∈ S, ‖w i‖ ^ 2 = 1) (h0' : ∑ i ∈ S, w' i = 0) (h1' : ∑ i ∈ S, ‖w' i‖ ^ 2 = 1)
    {a : R3} {κ : ℝ} (hκ : 0 < κ) (h : ∀ i ∈ S, w i = a + κ • w' i) : ∀ i ∈ S, w i = w' i := by
  have hS : (S.card : ℝ) ≠ 0 := by
    rintro h
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h
    simp [h] at h1
  have ha : a = 0 := by
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, ← Finset.smul_sum, h0',
      smul_zero, add_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at h0
    exact h0.resolve_left hS
  have hk : κ = 1 := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [h i hi, ha, zero_add, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hκ],
      ← Finset.mul_sum, h1', mul_one] at h1
    exact (pow_eq_one_iff_of_nonneg hκ.le two_ne_zero).1 h1
  exact fun i hi => by rw [h i hi, ha, hk, zero_add, one_smul]

theorem normalisedScreen_spec {S : Finset (Fin m)} {w : Fin m → R3} (h : ¬ Collapses w S) :
    ∑ i ∈ S, normalisedScreen ∅ S w i = 0 ∧ ∑ i ∈ S, ‖normalisedScreen ∅ S w i‖ ^ 2 = 1 ∧
      ∃ (a : R3) (κ : ℝ), 0 < κ ∧ ∀ i ∈ S, w i = a + κ • normalisedScreen ∅ S w i := by
  have hc : ∀ i, nestedChild ∅ S i = {i} := fun i => by simp [nestedChild, nestedBlock]
  have hP : ∀ i ∈ S, screenProjection ∅ S w i = w i - blockMean S w := fun i hi => by
    simp [screenProjection, hi, hc, blockMean]
  have hcard : (S.card : ℝ) ≠ 0 := by
    rintro h'
    rw [Nat.cast_eq_zero, Finset.card_eq_zero] at h'
    exact h (h' ▸ by simp [Collapses])
  have hpos : 0 < ∑ j ∈ S, ‖screenProjection ∅ S w j‖ ^ 2 := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) fun h' => h fun i hi j hj => ?_
    have h0 : ∀ i ∈ S, w i = blockMean S w := fun i hi => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h'.symm i hi
      rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, hP i hi, sub_eq_zero] at this
      exact this
    rw [h0 i hi, h0 j hj]
  have hs := Real.sqrt_pos.2 hpos
  refine ⟨?_, ?_, blockMean S w, _, hs, fun i hi => ?_⟩
  · simp only [normalisedScreen, ← Finset.smul_sum]
    rw [Finset.sum_congr rfl hP, Finset.sum_sub_distrib, Finset.sum_const, blockMean,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self, smul_zero]
  · simp only [normalisedScreen, norm_smul, mul_pow, ← Finset.mul_sum, norm_inv,
      Real.norm_eq_abs, abs_of_pos hs, inv_pow, Real.sq_sqrt hpos.le]
    exact inv_mul_cancel₀ hpos.ne'
  · rw [normalisedScreen, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hP i hi]
    abel

theorem IsScreenSystem.eq_of_isStratumPoint {x : Fin m → M} {u : ↥𝒮 → Fin m → R3}
    (hp : IsStratumPoint 𝒮 x u) {v v' : Finset (Fin m) → Fin m → R3} (hv : IsScreenSystem x v)
    (hv' : IsScreenSystem x v') (h : ∀ S : ↥𝒮, v S = u S) (h' : ∀ S : ↥𝒮, v' S = u S) : v = v' := by
  funext S
  by_cases hS : Coincide x S
  · obtain ⟨R, hSR, hR⟩ := exists_not_collapses hp hS
    obtain ⟨a, κ, hκ, ha⟩ := hv.compatible R (coincide_of_mem hp R.2) S hSR hS.1 (by rwa [h])
    obtain ⟨b, μ, hμ, hb⟩ := hv'.compatible R (coincide_of_mem hp R.2) S hSR hS.1 (by rwa [h'])
    funext i
    by_cases hi : i ∈ S
    · refine screen_unique (hv.sum_eq_zero S) (hv.norm_eq_one S hS) (hv'.sum_eq_zero S)
        (hv'.norm_eq_one S hS) (a := κ⁻¹ • (b - a)) (κ := κ⁻¹ * μ) (by positivity)
        (fun j hj => ?_) i hi
      have h1 := (ha j hj).symm.trans (((congrFun (h R) j).trans (congrFun (h' R) j).symm).trans
        (hb j hj))
      rw [← inv_smul_smul₀ hκ.ne' (v S j), eq_sub_of_add_eq' h1, mul_smul, ← smul_add]
      congr 1
      abel
    · rw [hv.eq_zero S i hi, hv'.eq_zero S i hi]
  · rw [hv.eq_zero_of_not S hS, hv'.eq_zero_of_not S hS]

/-- Property. The screens of the family are independent and determine all others: every point of a
stratum comes from exactly one point of the compactification. -/
theorem existsUnique_isScreenSystem {x : Fin m → M} {u : ↥𝒮 → Fin m → R3}
    (hp : IsStratumPoint 𝒮 x u) :
    ∃! v : Finset (Fin m) → Fin m → R3, IsScreenSystem x v ∧ ∀ S : ↥𝒮, v S = u S := by
  classical
  choose R hSR hR using fun S : {S // Coincide x S} => exists_not_collapses hp S.2
  have hRu : ∀ (S : {S // Coincide x S}) (T : ↥𝒮), S.1 ⊆ T.1 → ¬ Collapses (u T) S.1 →
      T = R S := fun S T hST hT => by
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (two_pos.trans_le S.2.1)
    rcases hp.nested T T.2 (R S) (R S).2 with h | h | h
    · rcases h.eq_or_ssubset with h' | h'
      · exact Subtype.ext h'
      · exact absurd (Collapses.mono (hp.constant (R S) T T.2 h') hST) (hR S)
    · rcases h.eq_or_ssubset with h' | h'
      · exact (Subtype.ext h').symm
      · exact absurd (Collapses.mono (hp.constant T (R S) (R S).2 h') (hSR S)) hT
    · exact absurd (hSR S hl) (Finset.disjoint_left.1 h (hST hl))
  let v : Finset (Fin m) → Fin m → R3 := fun S =>
    if h : Coincide x S then normalisedScreen ∅ S (u (R ⟨S, h⟩)) else 0
  have hv : ∀ S (h : Coincide x S), v S = normalisedScreen ∅ S (u (R ⟨S, h⟩)) := fun S h =>
    dif_pos h
  have hout : ∀ S, ∀ i ∉ S, v S i = 0 := fun S i hi => by
    by_cases h : Coincide x S
    · simp [hv S h, normalisedScreen, screenProjection, hi]
    · simp [v, h]
  have hvu : ∀ S : ↥𝒮, v S = u S := fun S => by
    have hS := coincide_of_mem hp S.2
    have hc := not_collapses_self (hp.sum_eq_zero S) (hp.norm_eq_one S)
    have hRS : R ⟨S, hS⟩ = S := (hRu ⟨S, hS⟩ S subset_rfl hc).symm
    obtain ⟨h0, h1, a, κ, hκ, h⟩ := normalisedScreen_spec hc
    funext i
    by_cases hi : i ∈ S.1
    · rw [hv S hS, hRS]
      exact (screen_unique (hp.sum_eq_zero S) (hp.norm_eq_one S) h0 h1 hκ h i hi).symm
    · rw [hout S i hi, hp.eq_zero S i hi]
  have hsys : IsScreenSystem x v := by
    refine ⟨fun S h => dif_neg h, hout, fun S => ?_, fun S h => ?_, fun S h T hTS hT hc => ?_⟩
    · by_cases h : Coincide x S
      · rw [hv S h]
        exact (normalisedScreen_spec (hR ⟨S, h⟩)).1
      · simp [v, h]
    · rw [hv S h]
      exact (normalisedScreen_spec (hR ⟨S, h⟩)).2.1
    · have hT' : Coincide x T := ⟨hT, fun i hi j hj => h.2 i (hTS hi) j (hTS hj)⟩
      obtain ⟨-, -, a, κ, hκ, ha⟩ := normalisedScreen_spec (hR ⟨S, h⟩)
      rw [← hv S h] at ha
      have hc' : ¬ Collapses (u (R ⟨S, h⟩)) T := fun hc' => hc fun i hi j hj => by
        have := hc' i hi j hj
        rw [ha i (hTS hi), ha j (hTS hj), add_right_inj] at this
        exact smul_right_injective _ hκ.ne' this
      have hRT : R ⟨S, h⟩ = R ⟨T, hT'⟩ := hRu ⟨T, hT'⟩ _ (hTS.trans (hSR ⟨S, h⟩)) hc'
      obtain ⟨-, -, b, μ, hμ, hb⟩ := normalisedScreen_spec (hR ⟨T, hT'⟩)
      rw [← hv T hT', ← hRT] at hb
      refine ⟨κ⁻¹ • (b - a), κ⁻¹ * μ, by positivity, fun i hi => ?_⟩
      have h1 := (ha i (hTS hi)).symm.trans (hb i hi)
      rw [← inv_smul_smul₀ hκ.ne' (v S i), eq_sub_of_add_eq' h1, mul_smul, ← smul_add]
      congr 1
      abel
  exact ⟨v, ⟨hsys, hvu⟩, fun v' h => h.1.eq_of_isStratumPoint hp hsys h.2 hvu⟩

end Partition

/-- The sets of the family whose scale is zero. -/
def zeroSets (t : ↥𝒮 → ℝ) : Finset (Finset (Fin m)) :=
  𝒮.filter fun S => ∃ h : S ∈ 𝒮, t ⟨S, h⟩ = 0

/-- The screens of the sets whose scale is zero: the normalised offsets. -/
def nearbyScreen (q : StratumParameters 𝒮) (S : ↥(zeroSets q.2.2)) (i : Fin m) : R3 :=
  (Real.sqrt (∑ j ∈ S.1, ‖offset q ⟨S.1, (Finset.mem_filter.1 S.2).1⟩ j‖ ^ 2))⁻¹ •
    offset q ⟨S.1, (Finset.mem_filter.1 S.2).1⟩ i

section Nearby

variable {z : Fin m → R3} {u : ↥𝒮 → Fin m → R3} (hp : IsStratumPoint 𝒮 z u)
include hp

omit hp in
theorem offset_of_notMem (t : ↥𝒮 → ℝ) (S : ↥𝒮) {i : Fin m} (hi : i ∉ S.1) :
    offset (z, u, t) S i = 0 := by
  rw [offset, normalisedScreen_of_notMem hi, zero_add]
  refine Finset.sum_eq_zero fun R _ => ?_
  split_ifs with h
  · rw [normalisedScreen_of_notMem fun hR => hi (h.subset hR), smul_zero]
  · rfl

theorem sum_offset (t : ↥𝒮 → ℝ) (S : ↥𝒮) : ∑ i ∈ S.1, offset (z, u, t) S i = 0 := by
  simp only [offset, normalisedScreen_self hp, Finset.sum_add_distrib, hp.sum_eq_zero S, zero_add]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun R _ => ?_
  split_ifs with h
  · rw [← Finset.smul_sum, ← Finset.sum_subset h.subset fun i _ hi => hp.eq_zero R i hi,
      hp.sum_eq_zero R, smul_zero]
  · exact Finset.sum_const_zero

/-- Two points of a smaller set are moved apart by the scales between the two sets. -/
theorem offset_sub_offset (t : ↥𝒮 → ℝ) {R S : ↥𝒮} (hRS : R.1 ⊂ S.1) {i j : Fin m}
    (hi : i ∈ R.1) (hj : j ∈ R.1) :
    offset (z, u, t) S i - offset (z, u, t) S j =
      (∏ T : ↥𝒮, if R.1 ⊆ T.1 ∧ T.1 ⊂ S.1 then t T else 1) •
        (offset (z, u, t) R i - offset (z, u, t) R j) := by
  simp only [offset, normalisedScreen_self hp]
  rw [hp.constant S R.1 R.2 hRS i hi j hj, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    add_sub_add_comm, ← Finset.sum_sub_distrib, smul_add, Finset.smul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ R), if_pos hRS, if_pos hRS, ← smul_sub]
  congr 1
  rw [← Finset.add_sum_erase (a := R) Finset.univ (fun Q : ↥𝒮 => _ • (_ - _)) (Finset.mem_univ R),
    if_neg (ssubset_irrefl _), if_neg (ssubset_irrefl _), sub_zero, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hne : Q.1 ≠ R.1 := fun h => (Finset.mem_erase.1 hQ).1 (Subtype.ext h)
  rcases hp.nested Q.1 Q.2 R.1 R.2 with h | h | h
  · have hQR : Q.1 ⊂ R.1 := h.ssubset_of_ne hne
    rw [if_pos (hQR.trans hRS), if_pos (hQR.trans hRS), if_pos hQR, if_pos hQR, ← smul_sub,
      ← smul_sub, smul_smul, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun T _ => ?_
    obtain ⟨l, hl⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (hp.two_le_card Q.1 Q.2))
    by_cases hQT : Q.1 ⊆ T.1
    · rcases hp.nested T.1 T.2 R.1 R.2 with h' | h' | h'
      · by_cases hTR : T.1 = R.1
        · rw [if_pos ⟨hQT, hTR ▸ hRS⟩, if_pos ⟨hTR.ge, hTR ▸ hRS⟩, if_neg, mul_one]
          exact fun h'' => h''.2.ne hTR
        · have hTR' : T.1 ⊂ R.1 := h'.ssubset_of_ne hTR
          rw [if_pos ⟨hQT, hTR'.trans hRS⟩, if_neg fun h'' => hTR'.not_subset h''.1,
            if_pos ⟨hQT, hTR'⟩, one_mul]
      · by_cases hTS : T.1 ⊂ S.1
        · rw [if_pos ⟨hQT, hTS⟩, if_pos ⟨h', hTS⟩, if_neg fun h'' => h''.2.not_subset h', mul_one]
        · rw [if_neg fun h'' => hTS h''.2, if_neg fun h'' => hTS h''.2,
            if_neg fun h'' => h''.2.not_subset h', mul_one]
      · exact absurd (h hl) (Finset.disjoint_left.1 h' (hQT hl))
    · rw [if_neg fun h'' => hQT h''.1, if_neg fun h'' => hQT (h.trans h''.1),
        if_neg fun h'' => hQT h''.1, mul_one]
  · have hRQ : R.1 ⊂ Q.1 := h.ssubset_of_ne hne.symm
    have hQR : ¬ Q.1 ⊂ R.1 := fun h' => hRQ.not_subset h'.subset
    rw [hp.constant Q R.1 R.2 hRQ i hi j hj, sub_self, if_neg hQR, sub_zero, smul_zero]
  · have hQ' : ∀ l ∈ R.1, u Q l = 0 := fun l hl =>
      hp.eq_zero Q l fun h' => Finset.disjoint_left.1 h h' hl
    simp [hQ' i hi, hQ' j hj]

/-- Two points of a set lie in a smallest set of the family. -/
theorem exists_smallest {i j : Fin m} {S : Finset (Fin m)} (hS : S ∈ 𝒮) (hi : i ∈ S) (hj : j ∈ S) :
    ∃ R : ↥𝒮, i ∈ R.1 ∧ j ∈ R.1 ∧ ∀ T ∈ 𝒮, i ∈ T → j ∈ T → R.1 ⊆ T := by
  obtain ⟨R, hR, hmin⟩ := (𝒮.filter fun S => i ∈ S ∧ j ∈ S).exists_min_image Finset.card
    ⟨S, Finset.mem_filter.2 ⟨hS, hi, hj⟩⟩
  obtain ⟨hR𝒮, hiR, hjR⟩ := Finset.mem_filter.1 hR
  refine ⟨⟨R, hR𝒮⟩, hiR, hjR, fun T hT hiT hjT => ?_⟩
  rcases hp.nested R hR𝒮 T hT with h | h | h
  · exact h
  · exact (Finset.eq_of_subset_of_card_le h (hmin T (Finset.mem_filter.2 ⟨hT, hiT, hjT⟩))).ge
  · exact absurd hiT (Finset.disjoint_left.1 h hiR)

/-- Property. Near a point of the stratum of a family the points of which exactly the scales of a
part of the family vanish are in the open stratum of that part. -/
theorem eventually_isStratumPoint : ∀ᶠ t in 𝓝 (0 : ↥𝒮 → ℝ),
    IsStratumPoint (zeroSets t) (stratumDisplacement (z, u, t)) (nearbyScreen (z, u, t)) := by
  have hc : Continuous fun t : ↥𝒮 → ℝ => ((z, u, t) : StratumParameters 𝒮) := by fun_prop
  have hoff : ∀ S i, Continuous fun t : ↥𝒮 → ℝ => offset (z, u, t) S i := fun S i =>
    (contDiffOn_offset S i).continuousOn.comp_continuous hc fun t => mem_screenDomain hp z t
  have hdis : ∀ i, Continuous fun t : ↥𝒮 → ℝ => stratumDisplacement (z, u, t) i := fun i =>
    (contDiffOn_stratumDisplacement i).continuousOn.comp_continuous hc fun t =>
      mem_screenDomain hp z t
  have h1 : ∀ᶠ t in 𝓝 (0 : ↥𝒮 → ℝ), ∀ (S : ↥𝒮) (i j : Fin m), u S i ≠ u S j →
      offset (z, u, t) S i ≠ offset (z, u, t) S j :=
    eventually_all.2 fun S => eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases h : u S i = u S j
      · exact Eventually.of_forall fun t h' => absurd h h'
      · have hlim : Tendsto (fun t : ↥𝒮 → ℝ => offset (z, u, t) S i - offset (z, u, t) S j) (𝓝 0)
            (𝓝 (u S i - u S j)) :=
          ((hoff S i).sub (hoff S j)).tendsto' 0 _
            (congrArg₂ (· - ·) (offset_zero hp S i) (offset_zero hp S j))
        filter_upwards [hlim.eventually_ne (sub_ne_zero.2 h)] with t ht _ using sub_ne_zero.1 ht
  have h2 : ∀ᶠ t in 𝓝 (0 : ↥𝒮 → ℝ), ∀ i j : Fin m, z i ≠ z j →
      stratumDisplacement (z, u, t) i ≠ stratumDisplacement (z, u, t) j :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases h : z i = z j
      · exact Eventually.of_forall fun t h' => absurd h h'
      · have hlim : Tendsto (fun t : ↥𝒮 → ℝ => stratumDisplacement (z, u, t) i -
            stratumDisplacement (z, u, t) j) (𝓝 0) (𝓝 (z i - z j)) :=
          ((hdis i).sub (hdis j)).tendsto' 0 _ (congrArg₂ (· - ·)
            (stratumDisplacement_zero hp (fun _ _ h => h) i)
            (stratumDisplacement_zero hp (fun _ _ h => h) j))
        filter_upwards [hlim.eventually_ne (sub_ne_zero.2 h)] with t ht _ using sub_ne_zero.1 ht
  have h3 : ∀ᶠ t in 𝓝 (0 : ↥𝒮 → ℝ), ∀ S : ↥𝒮, 0 < ∑ j ∈ S.1, ‖offset (z, u, t) S j‖ ^ 2 :=
    eventually_all.2 fun S => by
      have hlim : Tendsto (fun t : ↥𝒮 → ℝ => ∑ j ∈ S.1, ‖offset (z, u, t) S j‖ ^ 2) (𝓝 0) (𝓝 1) :=
        (continuous_finsetSum _ fun j _ => (hoff S j).norm.pow 2).tendsto' 0 _
          ((Finset.sum_congr rfl fun j _ => congrArg (‖·‖ ^ 2) (offset_zero hp S j)).trans
            (hp.norm_eq_one S))
      exact hlim.eventually (eventually_gt_nhds one_pos)
  filter_upwards [h1, h2, h3] with t h1 h2 h3
  have hmem : ∀ {S : Finset (Fin m)}, S ∈ zeroSets t ↔ ∃ h : S ∈ 𝒮, t ⟨S, h⟩ = 0 := by
    simp [zeroSets]
  have hpos : ∀ S : ↥𝒮, (Real.sqrt (∑ j ∈ S.1, ‖offset (z, u, t) S j‖ ^ 2))⁻¹ ≠ 0 := fun S =>
    inv_ne_zero (Real.sqrt_pos.2 (h3 S)).ne'
  refine ⟨fun S hS => hp.two_le_card S (hmem.1 hS).1, fun S hS T hT =>
    hp.nested S (hmem.1 hS).1 T (hmem.1 hT).1, fun i j => ⟨fun h => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hij : i = j
    · exact Or.inl hij
    have hz : z i = z j := not_not.1 fun hz => h2 i j hz h
    obtain ⟨S, hS, hiS, hjS⟩ := ((hp.eq_iff i j).1 hz).resolve_left hij
    obtain ⟨R, hiR, hjR, hmin⟩ := exists_smallest hp hS hiS hjS
    have hne : offset (z, u, t) R i ≠ offset (z, u, t) R j := h1 R i j fun he => by
      obtain ⟨T, hT, hTR, hiT, hjT⟩ := (hp.separates R i hiR j hjR he).resolve_left hij
      exact hTR.not_subset (hmin T hT hiT hjT)
    rw [stratumDisplacement_eq_offset hp.nested hp.two_le_card _ hiR hiR,
      stratumDisplacement_eq_offset hp.nested hp.two_le_card _ hiR hjR, add_right_inj] at h
    have h0 : scaleProduct t R = 0 := not_not.1 fun h0 => hne (smul_right_injective _ h0 h)
    obtain ⟨T, -, hT⟩ := Finset.prod_eq_zero_iff.1 h0
    by_cases hRT : R.1 ⊆ T.1
    · rw [if_pos hRT] at hT
      exact Or.inr ⟨T.1, hmem.2 ⟨T.2, hT⟩, hRT hiR, hRT hjR⟩
    · rw [if_neg hRT] at hT
      exact absurd hT one_ne_zero
  · rintro (rfl | ⟨S, hS, hiS, hjS⟩)
    · rfl
    obtain ⟨hS𝒮, h0⟩ := hmem.1 hS
    have h0' : scaleProduct t ⟨S, hS𝒮⟩ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ ⟨S, hS𝒮⟩) (by rw [if_pos le_rfl, h0])
    rw [stratumDisplacement_eq_offset (S := ⟨S, hS𝒮⟩) hp.nested hp.two_le_card _ hiS hiS,
      stratumDisplacement_eq_offset (S := ⟨S, hS𝒮⟩) hp.nested hp.two_le_card _ hiS hjS]
    simp only [h0', zero_smul]
  all_goals
    rintro ⟨S, hS⟩
    obtain ⟨hS𝒮, h0⟩ := hmem.1 hS
    have hn := hpos ⟨S, hS𝒮⟩
  · intro i hiS
    exact (congrArg _ (offset_of_notMem (S := ⟨S, hS𝒮⟩) t hiS)).trans (smul_zero _)
  · exact (Finset.smul_sum).symm.trans
      ((congrArg _ (sum_offset hp t ⟨S, hS𝒮⟩)).trans (smul_zero _))
  · have h3 := h3 ⟨S, hS𝒮⟩
    show ∑ i ∈ S, ‖(Real.sqrt (∑ j ∈ S, ‖offset (z, u, t) ⟨S, hS𝒮⟩ j‖ ^ 2))⁻¹ •
      offset (z, u, t) ⟨S, hS𝒮⟩ i‖ ^ 2 = 1
    simp only [norm_smul, mul_pow, ← Finset.mul_sum, Real.norm_eq_abs, sq_abs, inv_pow]
    rw [Real.sq_sqrt h3.le, inv_mul_cancel₀ h3.ne']
  · intro T hT hTS i hiT j hjT
    obtain ⟨hT𝒮, hT0⟩ := hmem.1 hT
    have he : offset (z, u, t) ⟨S, hS𝒮⟩ i = offset (z, u, t) ⟨S, hS𝒮⟩ j := by
      rw [← sub_eq_zero, offset_sub_offset hp t (R := ⟨T, hT𝒮⟩) (S := ⟨S, hS𝒮⟩) hTS hiT hjT,
        Finset.prod_eq_zero (Finset.mem_univ ⟨T, hT𝒮⟩) (by rw [if_pos ⟨le_rfl, hTS⟩, hT0]),
        zero_smul]
    exact congrArg (_ • ·) he
  · intro i hiS j hjS he
    by_cases hij : i = j
    · exact Or.inl hij
    have he' : offset (z, u, t) ⟨S, hS𝒮⟩ i = offset (z, u, t) ⟨S, hS𝒮⟩ j :=
      smul_right_injective _ hn he
    obtain ⟨R, hiR, hjR, hmin⟩ := exists_smallest hp hS𝒮 hiS hjS
    have hne : offset (z, u, t) R i ≠ offset (z, u, t) R j := h1 R i j fun he => by
      obtain ⟨T, hT, hTR, hiT, hjT⟩ := (hp.separates R i hiR j hjR he).resolve_left hij
      exact hTR.not_subset (hmin T hT hiT hjT)
    have hRS : R.1 ⊂ S := (hmin S hS𝒮 hiS hjS).ssubset_of_ne fun h => hne (by
      rw [show R = ⟨S, hS𝒮⟩ from Subtype.ext h]; exact he')
    have h0 := sub_eq_zero.2 he'
    rw [offset_sub_offset hp t (S := ⟨S, hS𝒮⟩) hRS hiR hjR] at h0
    obtain ⟨T, -, hT⟩ := Finset.prod_eq_zero_iff.1
      ((smul_eq_zero.1 h0).resolve_right (sub_ne_zero.2 hne))
    by_cases hRT : R.1 ⊆ T.1 ∧ T.1 ⊂ S
    · rw [if_pos hRT] at hT
      exact Or.inr ⟨T.1, hmem.2 ⟨T.2, hT⟩, hRT.2, hRT.1 hiR, hRT.1 hjR⟩
    · rw [if_neg hRT] at hT
      exact absurd hT one_ne_zero

end Nearby

/-- Property. On every three-manifold the coordinates are differentiable near the point of the
stratum, so that no derivative in the pull-back there is a default value. -/
theorem eventually_mdifferentiableAt {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
    [IsManifold (𝓡 3) ∞ M] {x : Fin m → M} {u : ↥𝒮 → Fin m → R3} (hp : IsStratumPoint 𝒮 x u)
    {c : Fin m → M} (hc : ∀ i, x i ∈ (chartAt R3 (c i)).source)
    (hc' : ∀ i j, x i = x j → c i = c j) (i : Fin m) :
    ∀ᶠ q in 𝓝 ((fun l => extChartAt (𝓡 3) (c l) (x l), u, 0) : StratumParameters 𝒮),
      MDifferentiableAt 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3)
        (fun q' => stratumCoordinates c q' i) q := by
  have hb := mem_screenDomain hp (fun l => extChartAt (𝓡 3) (c l) (x l)) (0 : ↥𝒮 → ℝ)
  have hd := ((contDiffOn_stratumDisplacement (𝒮 := 𝒮) i).continuousOn.continuousAt
    (isOpen_screenDomain.mem_nhds hb)).preimage_mem_nhds
    (t := (extChartAt (𝓡 3) (c i)).target) (by
      rw [stratumDisplacement_zero hp (z := fun l => extChartAt (𝓡 3) (c l) (x l))
        (fun a b h => by simp only [hc' a b h, h])]
      exact (isOpen_extChartAt_target _).mem_nhds
        ((extChartAt (𝓡 3) (c i)).map_source (by simpa [extChartAt_source] using hc i)))
  filter_upwards [hd, isOpen_screenDomain.mem_nhds hb] with q hq hqd
  exact (((contMDiffOn_extChartAt_symm (n := ∞) (c i)).contMDiffAt
    ((isOpen_extChartAt_target _).mem_nhds hq)).mdifferentiableAt (by simp)).comp q
    (differentiableAt_stratumDisplacement hqd i).mdifferentiableAt

theorem stratumCoordinates_eq (c : Fin m → R3) :
    stratumCoordinates (𝒮 := 𝒮) c = stratumDisplacement := by
  funext q i
  simp [stratumCoordinates, chartAt_self_eq]

/-! ### Forms that extend -/

variable {ι : Type*} [Finite ι]

/-- Property. Only the number of elements of the index type matters. -/
theorem extendsToCompactification_reindex {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {κ : Type*} [Finite κ] (e : ι ≃ κ)
    {F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ} :
    ExtendsToCompactification F ↔ ExtendsToCompactification fun x w => F x fun j => w (e j) := by
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨fun x hx => ?_, fun 𝒮 x u hp c hc hc' => ?_⟩
    · obtain ⟨η, hη⟩ := hF x hx
      exact ⟨η.domDomCongr e, fun w => hη _⟩
    · obtain ⟨N, hN, hNh⟩ := h 𝒮 x u hp c hc hc'
      exact ⟨N, hN, fun a => hNh fun j => a (e j)⟩
  · rintro ⟨hF, h⟩
    refine ⟨fun x hx => ?_, fun 𝒮 x u hp c hc hc' => ?_⟩
    · obtain ⟨η, hη⟩ := hF x hx
      refine ⟨η.domDomCongr e.symm, fun w => ?_⟩
      have := hη fun k => w (e.symm k)
      simp only [Equiv.symm_apply_apply] at this
      exact this
    · obtain ⟨N, hN, hNh⟩ := h 𝒮 x u hp c hc hc'
      refine ⟨N, hN, fun a => ?_⟩
      have := hNh fun k => a (e.symm k)
      simp only [Equiv.symm_apply_apply] at this
      exact this

theorem mfderiv_stratumCoordinates {q : StratumParameters 𝒮} (hq : q ∈ screenDomain 𝒮)
    (c : Fin m → R3) (i : Fin m) (v : StratumParameters 𝒮) :
    (mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3) (fun q' => stratumCoordinates c q' i) q v : R3) =
      fderiv ℝ stratumDisplacement q v i := by
  rw [stratumCoordinates_eq]
  show (mfderiv 𝓘(ℝ, StratumParameters 𝒮) (𝓡 3)
    (fun q' : StratumParameters 𝒮 => stratumDisplacement q' i) q :
    StratumParameters 𝒮 →L[ℝ] R3) v = _
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun
    (fderiv_apply (differentiableAt_pi.2 (differentiableAt_stratumDisplacement hq)) i) v

/-- A form on configurations in `ℝ³` extends when near every stratum point its coefficients in the
parameters are smooth functions. -/
theorem extendsToCompactification_of_contDiffOn {F : (Fin m → R3) → (ι → Fin m → R3) → ℝ}
    (hF : ∀ x, Function.Injective x → ∃ η : (Fin m → R3) [⋀^ι]→ₗ[ℝ] ℝ, ∀ w, F x w = η w)
    (h : ∀ (𝒮 : Finset (Finset (Fin m))) (z : Fin m → R3) (u : ↥𝒮 → Fin m → R3),
      IsStratumPoint 𝒮 z u → ∃ V : Set (StratumParameters 𝒮), IsOpen V ∧ (z, u, 0) ∈ V ∧
        ∀ a : ι → StratumParameters 𝒮, ∃ f : StratumParameters 𝒮 → ℝ, ContDiffOn ℝ ∞ f V ∧
          ∀ q ∈ V ∩ screenDomain 𝒮, (∀ S, 0 < q.2.2 S) →
            Function.Injective (stratumDisplacement q) →
            f q = F (stratumDisplacement q) fun j => fderiv ℝ stratumDisplacement q (a j)) :
    ExtendsToCompactification F := by
  refine ⟨hF, fun 𝒮 z u hp c _ _ => ?_⟩
  obtain ⟨V, hV, hzV, hf⟩ := h 𝒮 z u hp
  have hz : (fun i => extChartAt (𝓡 3) (c i) (z i)) = z := by
    funext i
    simp [chartAt_self_eq]
  rw [hz]
  refine ⟨V ∩ screenDomain 𝒮 ∩
      {q | (∀ S, 0 < q.2.2 S) → Function.Injective (stratumDisplacement q)},
    inter_mem ((hV.inter isOpen_screenDomain).mem_nhds ⟨hzV, mem_screenDomain hp z 0⟩)
      (eventually_injective hp), fun a => ?_⟩
  obtain ⟨f, hfs, hfF⟩ := hf a
  refine ⟨f, hfs.mono fun q hq => hq.1.1, fun q hq hpos => (hfF q hq.1 hpos (hq.2 hpos)).trans ?_⟩
  rw [← stratumCoordinates_eq c]
  exact congrArg (F _) (funext fun j => funext fun i =>
    (stratumCoordinates_eq c ▸ (mfderiv_stratumCoordinates hq.1.2 c i (a j)).symm))

/-- The pull-back by `G` of the volume form of `ℝ^(3m)`, on configurations in `ℝ³`. -/
def jacobianForm (G : (Fin m → R3) → (Fin m × Fin 3 → ℝ)) (x : Fin m → R3)
    (w : Fin m × Fin 3 → Fin m → R3) : ℝ :=
  (Pi.basisFun ℝ (Fin m × Fin 3)).det fun j => fderiv ℝ G x (w j)

theorem jacobianForm_isForm (G : (Fin m → R3) → (Fin m × Fin 3 → ℝ)) (r : (Fin m → R3) → ℝ)
    (x : Fin m → R3) : ∃ η : (Fin m → R3) [⋀^(Fin m × Fin 3)]→ₗ[ℝ] ℝ,
      ∀ w, r x * jacobianForm G x w = η w :=
  ⟨r x • (Pi.basisFun ℝ (Fin m × Fin 3)).det.compLinearMap (fderiv ℝ G x).toLinearMap,
    fun _ => rfl⟩

theorem isOpen_positive : IsOpen {q : StratumParameters 𝒮 | ∀ S, 0 < q.2.2 S} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun S => isOpen_lt continuous_const (contDiff_scale S).continuous

/-- Property. The values at configurations in which points coincide play no part. -/
theorem extendsToCompactification_congr {F F' : (Fin m → R3) → (ι → Fin m → R3) → ℝ}
    (h : ∀ x, Function.Injective x → F x = F' x) (hF : ExtendsToCompactification F) :
    ExtendsToCompactification F' := by
  refine ⟨fun x hx => (hF.1 x hx).imp fun η hη w => by rw [← h x hx, hη],
    fun 𝒮 z u hp c hc hc' => ?_⟩
  obtain ⟨N, hN, hNh⟩ := hF.2 𝒮 z u hp c hc hc'
  have hz : (fun i => extChartAt (𝓡 3) (c i) (z i)) = z := by
    funext i
    simp [chartAt_self_eq]
  rw [hz] at hN ⊢
  refine ⟨N ∩ {q | (∀ S, 0 < q.2.2 S) → Function.Injective (stratumDisplacement q)},
    inter_mem hN (eventually_injective hp), fun a => ?_⟩
  obtain ⟨f, hf, hfF⟩ := hNh a
  refine ⟨f, hf.mono inter_subset_left, fun q hq hpos => (hfF q hq.1 hpos).trans ?_⟩
  exact congrFun (h _ (by rw [stratumCoordinates_eq]; exact hq.2 hpos)) _

/-- A volume form pulled back by a map that is smooth in the coordinates near every stratum point
extends. -/
theorem extendsToCompactification_jacobianForm (G : (Fin m → R3) → (Fin m × Fin 3 → ℝ))
    (hG : ∀ x, Function.Injective x → DifferentiableAt ℝ G x)
    (h : ∀ (𝒮 : Finset (Finset (Fin m))) (z : Fin m → R3) (u : ↥𝒮 → Fin m → R3),
      IsStratumPoint 𝒮 z u → ∃ (V : Set (StratumParameters 𝒮))
        (g : StratumParameters 𝒮 → Fin m × Fin 3 → ℝ),
        IsOpen V ∧ (z, u, 0) ∈ V ∧ ContDiffOn ℝ ∞ g V ∧
          ∀ q ∈ V, (∀ S, 0 < q.2.2 S) → G (stratumDisplacement q) = g q) :
    ExtendsToCompactification (jacobianForm G) := by
  refine extendsToCompactification_of_contDiffOn (fun x _ => ?_) fun 𝒮 z u hp => ?_
  · obtain ⟨η, hη⟩ := jacobianForm_isForm G 1 x
    exact ⟨η, fun w => (one_mul _).symm.trans (hη w)⟩
  obtain ⟨V, g, hV, hzV, hg, hgG⟩ := h 𝒮 z u hp
  refine ⟨V, hV, hzV, fun a => ⟨fun q => (Pi.basisFun ℝ (Fin m × Fin 3)).det fun j =>
    fderiv ℝ g q (a j), ?_, fun q hq hpos hinj => ?_⟩⟩
  · have hd : ∀ j, ContDiffOn ℝ ∞ (fun q => fderiv ℝ g q (a j)) V := fun j =>
      (hg.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
    simp only [Module.Basis.det_apply, Matrix.det_apply', Module.Basis.toMatrix_apply,
      Pi.basisFun_repr]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ =>
      (contDiff_apply ℝ ℝ _).comp_contDiffOn (hd j))
  · have he : (fun q => G (stratumDisplacement q)) =ᶠ[𝓝 q] g := by
      filter_upwards [(hV.inter isOpen_positive).mem_nhds ⟨hq.1, hpos⟩] with q' hq'
        using hgG q' hq'.1 hq'.2
    simp only [jacobianForm]
    rw [← he.fderiv_eq,
      show (fun q => G (stratumDisplacement q)) = G ∘ stratumDisplacement from rfl,
      fderiv_comp q (hG _ hinj) (differentiableAt_pi.2 (differentiableAt_stratumDisplacement hq.2))]
    rfl

/-- Example. The zero form extends, on every manifold. -/
theorem extendsToCompactification_zero {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] :
    ExtendsToCompactification (M := M) (m := m) (ι := Fin m × Fin 3) fun _ _ => 0 :=
  ⟨fun _ _ => ⟨0, fun _ => rfl⟩, fun _ _ _ _ _ _ _ =>
    ⟨univ, univ_mem, fun _ => ⟨0, contDiffOn_const, fun _ _ _ => rfl⟩⟩⟩

/-- Example. The volume form of `(ℝ³)^m` extends. -/
theorem extendsToCompactification_volume :
    ExtendsToCompactification (jacobianForm fun (x : Fin m → R3) p => x p.1 p.2) := by
  refine extendsToCompactification_jacobianForm _ (fun x _ => ?_) fun 𝒮 z u hp =>
    ⟨screenDomain 𝒮, fun q p => stratumDisplacement q p.1 p.2, isOpen_screenDomain,
      mem_screenDomain hp z 0, contDiffOn_pi.2 fun p => (EuclideanSpace.proj (𝕜 := ℝ)
        p.2 : R3 →L[ℝ] ℝ).contDiff.comp_contDiffOn (contDiffOn_stratumDisplacement p.1),
      fun q _ _ => rfl⟩
  fun_prop

/-- For two first points `0` and `1` among `k + 2`: their distance, two coordinates of the unit
vector between them, their mean and the further points. -/
def edgeMap {k : ℕ} (r : ℝ) (d : R3) (x : Fin (k + 2) → R3) (p : Fin (k + 2) × Fin 3) : ℝ :=
  if p.1 = 0 then ![r, d 1, d 2] p.2
  else if p.1 = 1 then (x 0 p.2 + x 1 p.2) / 2 else x p.1 p.2

/-- The map to the coordinates of the blow-up of the diagonal of the first two points. -/
def blowupMap {k : ℕ} (x : Fin (k + 2) → R3) : Fin (k + 2) × Fin 3 → ℝ :=
  edgeMap ‖x 0 - x 1‖ (‖x 0 - x 1‖⁻¹ • (x 0 - x 1)) x

theorem contDiffOn_edgeMap {k : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {s : Set P} {r : P → ℝ} {d : P → R3} {x : P → Fin (k + 2) → R3} (hr : ContDiffOn ℝ ∞ r s)
    (hd : ContDiffOn ℝ ∞ d s) (hx : ∀ i, ContDiffOn ℝ ∞ (fun q => x q i) s) :
    ContDiffOn ℝ ∞ (fun q => edgeMap (r q) (d q) (x q)) s := by
  have hp : ∀ (l : Fin 3) {f : P → R3}, ContDiffOn ℝ ∞ f s →
      ContDiffOn ℝ ∞ (fun q => f q l) s := fun l _ hf =>
    (EuclideanSpace.proj (𝕜 := ℝ) l : R3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
  refine contDiffOn_pi.2 fun p => ?_
  obtain ⟨v, l⟩ := p
  by_cases hv0 : v = 0
  · subst hv0
    fin_cases l
    · simpa [edgeMap] using hr
    · simpa [edgeMap] using hp 1 hd
    · simpa [edgeMap] using hp 2 hd
  by_cases hv1 : v = 1
  · subst hv1
    simp only [edgeMap, hv0, if_false, if_true]
    exact ((hp l (hx 0)).add (hp l (hx 1))).div_const 2
  simp only [edgeMap, hv0, hv1, if_false]
  exact hp l (hx v)

theorem contDiffOn_direction {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {d : P → R3}
    {s : Set P} (hd : ContDiffOn ℝ ∞ d s) (h : ∀ q ∈ s, d q ≠ 0) :
    ContDiffOn ℝ ∞ (fun q => ‖d q‖⁻¹ • d q) s :=
  ((hd.norm ℝ h).inv fun q hq => norm_ne_zero_iff.2 (h q hq)).smul hd

theorem differentiableAt_blowupMap {k : ℕ} {x : Fin (k + 2) → R3} (h : x 0 - x 1 ≠ 0) :
    DifferentiableAt ℝ (blowupMap (k := k)) x := by
  have hd : ContDiff ℝ ∞ fun y : Fin (k + 2) → R3 => y 0 - y 1 :=
    (contDiff_apply ℝ R3 0).sub (contDiff_apply ℝ R3 1)
  have ho : IsOpen {y : Fin (k + 2) → R3 | y 0 - y 1 ≠ 0} :=
    isOpen_ne_fun hd.continuous continuous_const
  exact ((contDiffOn_edgeMap (hd.contDiffOn.norm ℝ fun _ hy => hy)
    (contDiffOn_direction hd.contDiffOn fun _ hy => hy)
    fun i => (contDiff_apply ℝ R3 i).contDiffOn).contDiffAt (ho.mem_nhds h)).differentiableAt
      (by simp)

/-- Example. For any number of points the form pulled back from the blow-up of the diagonal of
two of them, the volume form divided by the square of their distance, extends. -/
theorem extendsToCompactification_blowupMap {k : ℕ} :
    ExtendsToCompactification (jacobianForm (blowupMap (k := k))) := by
  refine extendsToCompactification_jacobianForm _ (fun x hx =>
    differentiableAt_blowupMap (sub_ne_zero.2 (hx.ne (by simp)))) fun 𝒮 z u hp => ?_
  obtain ⟨κ, d, hκ, hd, hd0, hpos, he⟩ :=
    exists_separation hp (i := 0) (j := 1) (by simp)
  refine ⟨screenDomain 𝒮 ∩ d ⁻¹' {0}ᶜ,
    fun q => edgeMap (κ q * ‖d q‖) (‖d q‖⁻¹ • d q) (stratumDisplacement q),
    hd.continuousOn.isOpen_inter_preimage isOpen_screenDomain isOpen_compl_singleton,
    ⟨mem_screenDomain hp z 0, hd0⟩, ?_, fun q hq hq' => ?_⟩
  · have hd' := hd.mono (inter_subset_left (t := d ⁻¹' {0}ᶜ))
    exact contDiffOn_edgeMap (hκ.contDiffOn.mul (hd'.norm ℝ fun q hq => hq.2))
      (contDiffOn_direction hd' fun q hq => hq.2)
      fun i => (contDiffOn_stratumDisplacement i).mono inter_subset_left
  · have hκq := hpos q hq'
    rw [blowupMap, he, norm_smul, Real.norm_eq_abs, abs_of_pos hκq, smul_smul, mul_inv,
      mul_right_comm, inv_mul_cancel₀ hκq.ne', one_mul]

/-- The propagator of `ℝ³` between the first two points, without the factor `1 / 4π`: the area that
the direction from the one to the other sweeps out on the unit sphere. -/
def propagator {k : ℕ} (x : Fin (k + 2) → R3) (w : Fin 2 → Fin (k + 2) → R3) : ℝ :=
  (‖x 0 - x 1‖ ^ 3)⁻¹ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
    (Matrix.vecCons (x 0 - x 1) fun j => w j 0 - w j 1)

theorem det_vecCons (v : R3) (w : Fin 2 → R3) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det (Matrix.vecCons v w) =
      v 0 * (w 0 1 * w 1 2 - w 0 2 * w 1 1) - v 1 * (w 0 0 * w 1 2 - w 0 2 * w 1 0) +
        v 2 * (w 0 0 * w 1 1 - w 0 1 * w 1 0) := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply]
  ring

theorem propagator_isForm {k : ℕ} (r : (Fin (k + 2) → R3) → ℝ) (x : Fin (k + 2) → R3) :
    ∃ η : (Fin (k + 2) → R3) [⋀^Fin 2]→ₗ[ℝ] ℝ, ∀ w, r x * propagator x w = η w :=
  ⟨(r x * (‖x 0 - x 1‖ ^ 3)⁻¹) •
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.curryLeft (x 0 - x 1)).compLinearMap
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => R3) 0 - LinearMap.proj 1),
    fun w => by
      rw [AlternatingMap.smul_apply, AlternatingMap.compLinearMap_apply,
        AlternatingMap.curryLeft_apply_apply, smul_eq_mul, propagator, mul_assoc]
      rfl⟩

/-- Example. The propagator of `ℝ³` extends. -/
theorem extendsToCompactification_propagator {k : ℕ} :
    ExtendsToCompactification (propagator (k := k)) := by
  refine extendsToCompactification_of_contDiffOn (fun x _ => ?_) fun 𝒮 z u hp => ?_
  · obtain ⟨η, hη⟩ := propagator_isForm 1 x
    exact ⟨η, fun w => (one_mul _).symm.trans (hη w)⟩
  obtain ⟨κ, d, hκ, hd, hd0, hpos, he⟩ := exists_separation hp (i := 0) (j := 1) (by simp)
  let V : Set (StratumParameters 𝒮) := screenDomain 𝒮 ∩ d ⁻¹' {0}ᶜ
  have hV : IsOpen V :=
    hd.continuousOn.isOpen_inter_preimage isOpen_screenDomain isOpen_compl_singleton
  have hdV : ContDiffOn ℝ ∞ d V := hd.mono inter_subset_left
  refine ⟨V, hV, ⟨mem_screenDomain hp z 0, hd0⟩, fun a =>
    ⟨fun q => (‖d q‖ ^ 3)⁻¹ * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (Matrix.vecCons (d q) fun j => fderiv ℝ d q (a j)), ?_, fun q hq hq' _ => ?_⟩⟩
  · have hp : ∀ (l : Fin 3) {f : StratumParameters 𝒮 → R3}, ContDiffOn ℝ ∞ f V →
        ContDiffOn ℝ ∞ (fun q => f q l) V := fun l _ hf =>
      (EuclideanSpace.proj (𝕜 := ℝ) l : R3 →L[ℝ] ℝ).contDiff.comp_contDiffOn hf
    have hd' : ∀ j l, ContDiffOn ℝ ∞ (fun q => fderiv ℝ d q (a j) l) V := fun j l =>
      hp l ((hdV.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const)
    simp only [det_vecCons]
    refine (((hdV.norm ℝ fun q hq => hq.2).pow 3).inv fun q hq =>
      pow_ne_zero 3 (norm_ne_zero_iff.2 hq.2)).mul ?_
    exact (((hp 0 hdV).mul (((hd' 0 1).mul (hd' 1 2)).sub ((hd' 0 2).mul (hd' 1 1)))).sub
      ((hp 1 hdV).mul (((hd' 0 0).mul (hd' 1 2)).sub ((hd' 0 2).mul (hd' 1 0))))).add
      ((hp 2 hdV).mul (((hd' 0 0).mul (hd' 1 1)).sub ((hd' 0 1).mul (hd' 1 0))))
  · have hκq := hpos q hq'
    have hds : DifferentiableAt ℝ (stratumDisplacement (𝒮 := 𝒮)) q :=
      differentiableAt_pi.2 (differentiableAt_stratumDisplacement hq.2)
    have hdd : DifferentiableAt ℝ d q :=
      (hdV.contDiffAt (hV.mem_nhds hq.1)).differentiableAt (by simp)
    have hκd : DifferentiableAt ℝ κ q := hκ.contDiffAt.differentiableAt (by simp)
    have hsub : ∀ v, fderiv ℝ stratumDisplacement q v 0 - fderiv ℝ stratumDisplacement q v 1 =
        κ q • fderiv ℝ d q v + fderiv ℝ κ q v • d q := fun v => by
      have h1 := (hasFDerivAt_pi'.1 hds.hasFDerivAt 0).sub (hasFDerivAt_pi'.1 hds.hasFDerivAt 1)
      have h2 := hκd.hasFDerivAt.fun_smul hdd.hasFDerivAt
      exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall he))) v
    simp only [propagator, he, hsub, det_vecCons, norm_smul, Real.norm_eq_abs, abs_of_pos hκq]
    have hn : ‖d q‖ ≠ 0 := norm_ne_zero_iff.2 hq.1.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- Example. The distance of two points, a form of degree zero, extends. -/
theorem extendsToCompactification_dist {k : ℕ} :
    ExtendsToCompactification (ι := Fin 0) fun (x : Fin (k + 2) → R3) _ => ‖x 0 - x 1‖ := by
  refine extendsToCompactification_of_contDiffOn
    (fun x _ => ⟨AlternatingMap.constOfIsEmpty ℝ _ (Fin 0) ‖x 0 - x 1‖, fun _ => rfl⟩)
    fun 𝒮 z u hp => ?_
  obtain ⟨κ, d, hκ, hd, hd0, hpos, he⟩ := exists_separation hp (i := 0) (j := 1) (by simp)
  refine ⟨screenDomain 𝒮 ∩ d ⁻¹' {0}ᶜ,
    hd.continuousOn.isOpen_inter_preimage isOpen_screenDomain isOpen_compl_singleton,
    ⟨mem_screenDomain hp z 0, hd0⟩, fun _ => ⟨fun q => κ q * ‖d q‖, hκ.contDiffOn.mul
      ((hd.mono inter_subset_left).norm ℝ fun q hq => hq.2), fun q _ hq' _ => ?_⟩⟩
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos q hq')]

/-! ### Two points on the diagonal -/

/-- The family whose only set holds both points. -/
abbrev pairFamily : Finset (Finset (Fin 2)) := {Finset.univ}

/-- The only block of two points. -/
def block : ↥pairFamily := ⟨Finset.univ, by simp⟩

theorem block_unique (S : ↥pairFamily) : S = block :=
  Subtype.ext (Finset.mem_singleton.1 S.2)

/-- The block is the only set of the family. -/
@[implicit_reducible]
def uniqueBlock : Unique ↥pairFamily := ⟨⟨block⟩, block_unique⟩

attribute [local instance] uniqueBlock

/-- Half the square root of two. -/
def halfWidth : ℝ := (Real.sqrt 2)⁻¹

theorem halfWidth_sq : halfWidth ^ 2 = 1 / 2 := by
  rw [halfWidth, inv_pow, Real.sq_sqrt (by norm_num), one_div]

theorem halfWidth_pos : 0 < halfWidth := by
  rw [halfWidth]; positivity

/-- The screen of two points along the direction `e`. -/
def pairScreen (e : R3) : Fin 2 → R3 := ![halfWidth • e, -(halfWidth • e)]

/-- The screen along the first axis. -/
def axisScreen : ↥pairFamily → Fin 2 → R3 := fun _ => pairScreen (EuclideanSpace.single 0 1)

/-- Example. Two points at the origin with the screen along an axis are a point of the stratum of
their common set. -/
theorem isStratumPoint_pair :
    IsStratumPoint pairFamily (fun _ => (0 : R3)) axisScreen := by
  refine ⟨fun S hS => by simp_all, fun S hS T hT => Or.inl (by simp_all),
    fun i j => iff_of_true rfl (Or.inr ⟨Finset.univ, by simp⟩), fun S i hi => ?_, fun S => ?_,
    fun S => ?_, fun S T hT hTS => ?_, fun S i _ j _ h => Or.inl ?_⟩
  · rw [block_unique S] at hi
    exact absurd (Finset.mem_univ i) hi
  · rw [block_unique S]
    simp [block, axisScreen, pairScreen, Fin.sum_univ_two]
  · rw [block_unique S]
    simp [block, axisScreen, pairScreen, Fin.sum_univ_two, norm_smul, halfWidth_sq]
    norm_num
  · rw [block_unique S, Finset.mem_singleton.1 hT] at hTS
    exact absurd hTS (ssubset_irrefl _)
  · have h0 := congrArg (fun v : R3 => v 0) h
    have := halfWidth_pos
    fin_cases i <;> fin_cases j <;> simp [axisScreen, pairScreen] at h0 ⊢ <;> linarith

/-- Non-example. A screen of norm two is not one. -/
theorem not_isStratumPoint_double :
    ¬ IsStratumPoint pairFamily (fun _ => (0 : R3)) (fun S => 2 • axisScreen S) := by
  intro h
  have h1 := h.norm_eq_one block
  have h2 := isStratumPoint_pair.norm_eq_one block
  simp only [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, mul_pow, ← Finset.mul_sum,
    h2, Nat.cast_ofNat, Real.norm_eq_abs] at h1
  norm_num at h1

/-- Non-example. Two coinciding points with no set of the family are not a stratum point. -/
theorem not_isStratumPoint_coincident (u : ↥(∅ : Finset (Finset (Fin 2))) → Fin 2 → R3) :
    ¬ IsStratumPoint ∅ (fun _ : Fin 2 => (0 : R3)) u := by
  intro h
  rcases (h.eq_iff 0 1).1 rfl with h' | ⟨S, hS, -⟩
  · exact absurd h' (by decide)
  · exact absurd hS (Finset.notMem_empty S)

/-- Non-example. For three points with one set a screen must separate every two points. -/
theorem not_isStratumPoint_triple :
    ¬ IsStratumPoint ({Finset.univ} : Finset (Finset (Fin 3))) (fun _ => (0 : R3))
      fun _ => (Real.sqrt 6)⁻¹ • ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 0 (-2)] := by
  intro h
  rcases h.separates ⟨Finset.univ, by simp⟩ 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
    (by simp) with h' | ⟨T, hT, hTS, -⟩
  · exact absurd h' (by decide)
  · rw [Finset.mem_singleton.1 hT] at hTS
    exact ssubset_irrefl _ hTS

/-- Example. Three collinear points, the middle one at their centre, are a point of the stratum of
the set of all three. -/
theorem isStratumPoint_triple :
    IsStratumPoint ({Finset.univ} : Finset (Finset (Fin 3))) (fun _ => (0 : R3))
      fun _ => ![halfWidth • EuclideanSpace.single 0 1, -(halfWidth • EuclideanSpace.single 0 1),
        0] := by
  have huniv : ∀ S : ↥({Finset.univ} : Finset (Finset (Fin 3))), S.1 = Finset.univ := fun S =>
    Finset.mem_singleton.1 S.2
  refine ⟨fun S hS => by simp_all, fun S hS T hT => Or.inl (by simp_all),
    fun i j => iff_of_true rfl (Or.inr ⟨Finset.univ, by simp⟩), fun S i hi => ?_, fun S => ?_,
    fun S => ?_, fun S T hT hTS => ?_, fun S i _ j _ h => Or.inl ?_⟩
  · rw [huniv S] at hi
    exact absurd (Finset.mem_univ i) hi
  · simp [huniv, Fin.sum_univ_three]
  · simp [huniv, Fin.sum_univ_three, norm_smul, halfWidth_sq]
    norm_num
  · rw [huniv S, Finset.mem_singleton.1 hT] at hTS
    exact absurd hTS (ssubset_irrefl _)
  · have h0 := congrArg (fun v : R3 => v 0) h
    have := halfWidth_pos
    fin_cases i <;> fin_cases j <;> simp at h0 ⊢ <;> linarith

/-- The set of the first two of three points inside the set of all three. -/
abbrev chainFamily : Finset (Finset (Fin 3)) := {{0, 1}, Finset.univ}

/-- On the pair opposite vectors along `e`; on the triple the pair opposite to the third point,
along `e'`. -/
def chainScreen (e e' : R3) (S : ↥chainFamily) : Fin 3 → R3 :=
  if S.1 = Finset.univ then (Real.sqrt 6)⁻¹ • ![e', e', -(2 : ℝ) • e']
  else ![halfWidth • e, -(halfWidth • e), 0]

theorem forall_chainFamily {p : ↥chainFamily → Prop} (h : p ⟨{0, 1}, by simp⟩)
    (h' : p ⟨Finset.univ, by simp⟩) (S : ↥chainFamily) : p S := by
  obtain ⟨S, hS⟩ := S
  obtain rfl | rfl : S = {0, 1} ∨ S = Finset.univ := by simpa using hS
  · exact h
  · exact h'

/-- Example. Three points at the origin, two of which come together faster than with the third:
the two screens may have any directions. -/
theorem isStratumPoint_chain {e e' : R3} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1) :
    IsStratumPoint chainFamily (fun _ => (0 : R3)) (chainScreen e e') := by
  have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have he0' : e' ≠ 0 := fun h => by simp [h] at he'
  have hw := halfWidth_pos
  have h6 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  refine ⟨by decide, by decide, fun i j => iff_of_true rfl (Or.inr ⟨Finset.univ, by simp⟩),
    forall_chainFamily ?_ ?_, forall_chainFamily ?_ ?_, forall_chainFamily ?_ ?_,
    forall_chainFamily ?_ ?_, forall_chainFamily ?_ ?_⟩
  · intro i hi
    fin_cases i <;> simp [chainScreen, hne] at hi ⊢
  · simp
  · simp [chainScreen, hne]
  · simp only [chainScreen, if_true, Fin.sum_univ_three, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    module
  · simp [chainScreen, hne, norm_smul, he, halfWidth_sq]
    norm_num
  · simp [chainScreen, Fin.sum_univ_three, norm_smul, mul_pow, he']
    norm_num
  · intro T hT hTS
    rcases (by simpa using hT : T = {0, 1} ∨ T = Finset.univ) with rfl | rfl
    · exact absurd hTS (ssubset_irrefl _)
    · exact absurd hTS (by decide)
  · intro T hT hTS i hi j hj
    rcases (by simpa using hT : T = {0, 1} ∨ T = Finset.univ) with rfl | rfl
    · fin_cases i <;> fin_cases j <;> simp [chainScreen] at hi hj ⊢
    · exact absurd hTS (ssubset_irrefl _)
  · intro i hi j hj h
    refine Or.inl ?_
    have h2 : halfWidth • e ≠ -(halfWidth • e) := fun h => by
      have := eq_neg_iff_add_eq_zero.1 h
      rw [← add_smul] at this
      exact he0 ((smul_eq_zero.1 this).resolve_left (by positivity))
    fin_cases i <;> fin_cases j <;> simp [chainScreen, hne] at hi hj h ⊢
    · exact absurd h h2
    · exact absurd h.symm h2
  · intro i hi j hj h
    have h3 : (Real.sqrt 6)⁻¹ • e' ≠ (Real.sqrt 6)⁻¹ • -(2 : ℝ) • e' := fun h => by
      have := smul_right_injective R3 (show (Real.sqrt 6)⁻¹ ≠ 0 by positivity) h
      have : (3 : ℝ) • e' = 0 := by rw [← sub_eq_zero] at this; rw [← this]; module
      simp [he0'] at this
    fin_cases i <;> fin_cases j <;> simp [chainScreen] at h h3 ⊢ <;>
      first | exact absurd h h3 | exact absurd h.symm h3 | decide

/-- Non-example. The screen of the triple must not move the two points of the inner pair apart. -/
theorem not_isStratumPoint_chain {u : ↥chainFamily → Fin 3 → R3}
    (h : u ⟨Finset.univ, by simp⟩ = ![halfWidth • EuclideanSpace.single 0 1,
      -(halfWidth • EuclideanSpace.single 0 1), 0]) :
    ¬ IsStratumPoint chainFamily (fun _ => (0 : R3)) u := by
  intro hp
  have h1 := hp.constant ⟨Finset.univ, by simp⟩ {0, 1} (by simp) (by decide) 0 (by simp) 1 (by simp)
  have h0 := congrArg (fun v : R3 => v 0) h1
  have := halfWidth_pos
  simp [h] at h0
  linarith

/-- Two pairs of four points inside the set of all four. -/
abbrev twoPairs : Finset (Finset (Fin 4)) := {{0, 1}, {2, 3}, Finset.univ}

/-- Opposite vectors along the first axis on each pair, and opposite pairs on the whole. -/
def twoPairsScreen (S : Finset (Fin 4)) : Fin 4 → R3 :=
  if S = {0, 1} then ![halfWidth • EuclideanSpace.single 0 1,
    -(halfWidth • EuclideanSpace.single 0 1), 0, 0]
  else if S = {2, 3} then ![0, 0, halfWidth • EuclideanSpace.single 0 1,
    -(halfWidth • EuclideanSpace.single 0 1)]
  else ![(2 : ℝ)⁻¹ • EuclideanSpace.single 0 1, (2 : ℝ)⁻¹ • EuclideanSpace.single 0 1,
    -((2 : ℝ)⁻¹ • EuclideanSpace.single 0 1), -((2 : ℝ)⁻¹ • EuclideanSpace.single 0 1)]

theorem forall_twoPairs {p : ↥twoPairs → Prop} (h : p ⟨{0, 1}, by simp⟩) (h' : p ⟨{2, 3}, by simp⟩)
    (h'' : p ⟨Finset.univ, by simp⟩) (S : ↥twoPairs) : p S := by
  obtain ⟨S, hS⟩ := S
  obtain rfl | rfl | rfl : S = {0, 1} ∨ S = {2, 3} ∨ S = Finset.univ := by simpa using hS
  · exact h
  · exact h'
  · exact h''

/-- Example. Four points at the origin in two pairs. -/
theorem isStratumPoint_twoPairs :
    IsStratumPoint twoPairs (fun _ => (0 : R3)) fun S => twoPairsScreen S.1 := by
  have h1 : ({2, 3} : Finset (Fin 4)) ≠ {0, 1} := by decide
  have h2 : (Finset.univ : Finset (Fin 4)) ≠ {0, 1} := by decide
  have h3 : (Finset.univ : Finset (Fin 4)) ≠ {2, 3} := by decide
  have hw := halfWidth_pos
  refine ⟨by decide, by decide, fun i j => iff_of_true rfl (Or.inr ⟨Finset.univ, by simp⟩),
    ?_, ?_, ?_, ?_, ?_⟩
  · refine forall_twoPairs ?_ ?_ ?_ <;> intro i hi <;> fin_cases i <;>
      simp [twoPairsScreen, h1] at hi ⊢
  · refine forall_twoPairs ?_ ?_ ?_ <;> simp [twoPairsScreen, h1, h2, h3, Fin.sum_univ_four]
  · refine forall_twoPairs ?_ ?_ ?_ <;>
      simp [twoPairsScreen, h1, h2, h3, Fin.sum_univ_four, norm_smul, halfWidth_sq] <;> norm_num
  · refine forall_twoPairs ?_ ?_ ?_ <;> intro T hT hTS i hi j hj <;>
      rcases (by simpa using hT : T = {0, 1} ∨ T = {2, 3} ∨ T = Finset.univ) with
        rfl | rfl | rfl <;>
      first
      | exact absurd hTS (by decide)
      | fin_cases i <;> fin_cases j <;> simp [twoPairsScreen, h2, h3] at hi hj ⊢
  · refine forall_twoPairs ?_ ?_ ?_ <;> intro i hi j hj h <;>
      have h0 := congrArg (fun v : R3 => v 0) h <;> fin_cases i <;> fin_cases j <;>
      simp [twoPairsScreen, h1, h2, h3] at hi hj h0 ⊢ <;> first | linarith | decide

/-- Non-example. Without the second pair in the family its two points, which the screen of the
whole does not separate, are no stratum point. -/
theorem not_isStratumPoint_onePair :
    ¬ IsStratumPoint ({{0, 1}, Finset.univ} : Finset (Finset (Fin 4))) (fun _ => (0 : R3))
      fun S => twoPairsScreen S.1 := by
  intro hp
  have h2 : (Finset.univ : Finset (Fin 4)) ≠ {0, 1} := by decide
  have h3 : (Finset.univ : Finset (Fin 4)) ≠ {2, 3} := by decide
  rcases hp.separates ⟨Finset.univ, by simp⟩ 2 (by simp) 3 (by simp)
    (by simp [twoPairsScreen, h2, h3]) with h | ⟨T, hT, hTS, h2, -⟩
  · exact absurd h (by decide)
  · rcases (by simpa using hT : T = {0, 1} ∨ T = Finset.univ) with rfl | rfl
    · exact absurd h2 (by decide)
    · exact absurd hTS (by decide)

/-- The three sets of two of three points, a family that is not nested. -/
abbrev triangle : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}

/-- Opposite vectors along the first axis on the two points of a set. -/
def triangleScreen (S : ↥triangle) (i : Fin 3) : R3 :=
  if i ∈ S.1 then
    (if ∀ j ∈ S.1, i ≤ j then halfWidth else -halfWidth) • EuclideanSpace.single 0 1
  else 0

/-- Non-example. Screens on all three pairs of three coinciding points, a family that is not
nested, are no stratum point. -/
theorem not_isStratumPoint_triangle :
    ¬ IsStratumPoint triangle (fun _ => (0 : R3)) triangleScreen := fun h => by
  rcases h.nested {0, 1} (by simp) {1, 2} (by simp) with h' | h' | h'
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)

theorem nested_pair : nestedBlock pairFamily 0 = Finset.univ ∧
    nestedBlock pairFamily 1 = Finset.univ ∧
    ∀ i, nestedChild pairFamily Finset.univ i = {i} := by decide

/-- The parameters over the two points at the origin with scale `t`. -/
def sample (t : ℝ) : StratumParameters pairFamily := (0, axisScreen, fun _ => t)

/-- The six directions at the sample: the translations of both points, then the scale and the
turns of the screen. -/
def sampleTangent (j : Fin 2 × Fin 3) : StratumParameters pairFamily :=
  if j.1 = 1 then (fun _ => EuclideanSpace.single j.2 1, 0, 0)
  else if j.2 = 0 then (0, 0, fun _ => 1)
  else (0, fun _ => pairScreen (EuclideanSpace.single j.2 1), 0)

/-- How fast the two points move apart in the direction `j`, and in which. -/
def frameVector (j : Fin 2 × Fin 3) (i : Fin 2) : R3 :=
  if j.1 = 1 then EuclideanSpace.single j.2 1 else pairScreen (EuclideanSpace.single j.2 1) i

/-- The factor of the direction `j` at scale `t`. -/
def frameFactor (t : ℝ) (j : Fin 2 × Fin 3) : ℝ := if j.1 = 0 ∧ j.2 ≠ 0 then t else 1

theorem screenProjection_pair {v : Fin 2 → R3} (h : v 0 + v 1 = 0) (i : Fin 2) :
    screenProjection pairFamily Finset.univ v i = v i := by
  simp [screenProjection, nested_pair.2.2, blockMean, Fin.sum_univ_two, h]

theorem norm_axis_add (k : Fin 3) (hk : k ≠ 0) (a b : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + b • EuclideanSpace.single k 1‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  fin_cases k <;> simp_all [Fin.sum_univ_three]

theorem hasDerivAt_inv_sqrt_one_add_sq :
    HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹) 0 0 := by
  have h := (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)).fun_inv (by norm_num)
  simpa using h

theorem stratumDisplacement_pair (q : StratumParameters pairFamily) (i : Fin 2) :
    stratumDisplacement q i = (2 : ℝ)⁻¹ • (q.1 0 + q.1 1) +
      q.2.2 block • normalisedScreen pairFamily Finset.univ (q.2.1 block) i := by
  have hb : nestedBlock pairFamily i = Finset.univ := by
    fin_cases i
    · exact nested_pair.1
    · exact nested_pair.2.1
  simp [stratumDisplacement, hb, blockMean, Fin.sum_univ_two, scaleProduct,
    show (default : ↥pairFamily) = block from rfl, block]

theorem normalisedScreen_axis :
    normalisedScreen pairFamily Finset.univ (pairScreen (EuclideanSpace.single 0 1)) =
      pairScreen (EuclideanSpace.single 0 1) :=
  normalisedScreen_self isStratumPoint_pair block

theorem stratumDisplacement_sample (t : ℝ) (i : Fin 2) :
    stratumDisplacement (sample t) i = t • pairScreen (EuclideanSpace.single 0 1) i := by
  rw [stratumDisplacement_pair]
  simp [sample, axisScreen, normalisedScreen_axis]

theorem sample_sub (t : ℝ) :
    stratumDisplacement (sample t) 0 - stratumDisplacement (sample t) 1 =
      (2 * halfWidth * t) • EuclideanSpace.single 0 1 := by
  rw [stratumDisplacement_sample, stratumDisplacement_sample]
  simp only [pairScreen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
  congr 1
  ring

/-- Value. The derivatives of the coordinates at scale `t` in the six directions. -/
theorem mfderiv_sample (t : ℝ) (j : Fin 2 × Fin 3) (i : Fin 2) :
    (mfderiv 𝓘(ℝ, StratumParameters pairFamily) (𝓡 3)
        (fun q' => stratumCoordinates (fun _ => (0 : R3)) q' i) (sample t) (sampleTangent j) :
      R3) = frameFactor t j • frameVector j i := by
  rw [stratumCoordinates_eq]
  show (mfderiv 𝓘(ℝ, StratumParameters pairFamily) (𝓡 3)
    (fun q' : StratumParameters pairFamily => stratumDisplacement q' i) (sample t) :
    StratumParameters pairFamily →L[ℝ] R3) (sampleTangent j) = _
  rw [mfderiv_eq_fderiv]
  have hl : HasDerivAt (fun s : ℝ => sample t + s • sampleTangent j) (sampleTangent j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (sampleTangent j)).const_add (sample t)
  refine ((differentiableAt_stratumDisplacement (mem_screenDomain isStratumPoint_pair _ _)
    i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp [sample])).unique ?_
  simp only [Function.comp_def, stratumDisplacement_pair]
  obtain ⟨v, k⟩ := j
  fin_cases v
  · by_cases hk : k = 0
    · subst hk
      have h := ((hasDerivAt_id (0 : ℝ)).const_add t).smul_const (axisScreen block i)
      simpa [sampleTangent, sample, frameFactor, frameVector, axisScreen,
        normalisedScreen_axis] using h
    · have hn : ∀ s : ℝ, normalisedScreen pairFamily Finset.univ
          (axisScreen block + s • pairScreen (EuclideanSpace.single k 1)) i =
          (Real.sqrt (1 + s ^ 2))⁻¹ •
            (axisScreen block i + s • pairScreen (EuclideanSpace.single k 1) i) := by
        intro s
        have hz : (axisScreen block + s • pairScreen (EuclideanSpace.single k 1)) 0 +
            (axisScreen block + s • pairScreen (EuclideanSpace.single k 1)) 1 = 0 := by
          simp [axisScreen, pairScreen]
          abel
        simp only [normalisedScreen, screenProjection_pair hz]
        simp only [Fin.sum_univ_two, Pi.add_apply,
          Pi.smul_apply, axisScreen, pairScreen, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, smul_neg, ← neg_add, norm_neg, smul_smul,
          norm_axis_add k hk]
        congr 2
        rw [mul_pow, halfWidth_sq]
        ring_nf
      have h : HasDerivAt (fun s : ℝ => t • ((Real.sqrt (1 + s ^ 2))⁻¹ •
          (axisScreen block i + s • pairScreen (EuclideanSpace.single k 1) i)))
          (t • ((Real.sqrt (1 + (0 : ℝ) ^ 2))⁻¹ •
              ((1 : ℝ) • pairScreen (EuclideanSpace.single k 1) i) +
            (0 : ℝ) • (axisScreen block i + (0 : ℝ) • pairScreen (EuclideanSpace.single k 1) i)))
          0 :=
        (hasDerivAt_inv_sqrt_one_add_sq.smul
          (((hasDerivAt_id (0 : ℝ)).smul_const (pairScreen (EuclideanSpace.single k 1) i)).const_add
            (axisScreen block i))).const_smul t
      simpa [sampleTangent, sample, frameFactor, frameVector, hk, hn] using h
  · have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).add_const (t • axisScreen block i)
    simpa [sampleTangent, sample, frameFactor, frameVector, normalisedScreen_axis, smul_add,
      ← add_smul, smul_smul, ← two_mul] using h

theorem blowupMap_deriv {t : ℝ} (ht : 0 < t) (j : Fin 2 × Fin 3) :
    fderiv ℝ (blowupMap (k := 0)) (stratumDisplacement (sample t))
        (fun i => frameFactor t j • frameVector j i) =
      (if j = (0, 0) then 2 * halfWidth else 1 : ℝ) • Pi.single j 1 := by
  have hw := halfWidth_pos
  have hne : stratumDisplacement (sample t) 0 - stratumDisplacement (sample t) 1 ≠ 0 := by
    rw [sample_sub]
    simp [hw.ne', ht.ne']
  let w : Fin 2 → R3 := fun i => frameFactor t j • frameVector j i
  have hl : HasDerivAt (fun s : ℝ => stratumDisplacement (sample t) + s • w) w 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (stratumDisplacement (sample t))
  refine ((differentiableAt_blowupMap hne).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp)).unique ?_
  have hev : ∀ᶠ s : ℝ in 𝓝 0, 0 < t + s :=
    ((continuous_const.add continuous_id).tendsto' (0 : ℝ) t (by simp)).eventually
      (eventually_gt_nhds ht)
  obtain ⟨v, k⟩ := j
  fin_cases v
  · by_cases hk : k = 0
    · subst hk
      have h : HasDerivAt (fun s : ℝ => edgeMap (k := 0) (2 * halfWidth * (t + s))
          (EuclideanSpace.single 0 1) 0) ((2 * halfWidth) • Pi.single ((0 : Fin 2), (0 : Fin 3)) 1)
          0 := by
        refine hasDerivAt_pi.2 fun p => ?_
        have h := ((hasDerivAt_id (0 : ℝ)).const_add t).const_mul (2 * halfWidth)
        obtain ⟨a, b⟩ := p
        fin_cases a <;> fin_cases b <;> simp [edgeMap] <;>
          first | exact hasDerivAt_const _ _ | simpa using h
      refine HasDerivAt.congr_of_eventuallyEq (by simpa using h) ?_
      filter_upwards [hev] with s hs
      have hd : (stratumDisplacement (sample t) + s • w) 0 -
          (stratumDisplacement (sample t) + s • w) 1 =
          (2 * halfWidth * (t + s)) • EuclideanSpace.single 0 1 := by
        ext l
        simp [w, stratumDisplacement_sample, frameFactor, frameVector, pairScreen]
        split_ifs <;> ring
      have hp : 0 < 2 * halfWidth * (t + s) := by positivity
      funext p
      obtain ⟨a, b⟩ := p
      simp only [Function.comp_apply, blowupMap, hd, norm_smul, PiLp.norm_single, norm_one,
        Real.norm_eq_abs, abs_of_pos hp, mul_one, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
      fin_cases a <;> fin_cases b <;>
        simp [edgeMap, w, stratumDisplacement_sample, frameFactor, frameVector, pairScreen]; ring
    · let e : ℝ → R3 := fun s =>
        EuclideanSpace.single 0 1 + s • EuclideanSpace.single k 1
      have h : HasDerivAt (fun s : ℝ => edgeMap (k := 0)
          (2 * halfWidth * t * Real.sqrt (1 + s ^ 2)) ((Real.sqrt (1 + s ^ 2))⁻¹ • e s) 0)
          (Pi.single ((0 : Fin 2), k) 1) 0 := by
        refine hasDerivAt_pi.2 fun p => ?_
        have hr := (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)).const_mul
          (2 * halfWidth * t)
        have hd : HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹ * s)
            (0 * 0 + (Real.sqrt (1 + (0 : ℝ) ^ 2))⁻¹ * 1) 0 :=
          hasDerivAt_inv_sqrt_one_add_sq.mul (hasDerivAt_id (0 : ℝ))
        obtain ⟨a, b⟩ := p
        fin_cases a <;> fin_cases b <;> fin_cases k <;> simp [edgeMap, e] at hk ⊢ <;>
          first | exact hasDerivAt_const _ _ | simpa using hr | simpa using hd
      refine HasDerivAt.congr_of_eventuallyEq (by simpa [hk] using h) ?_
      refine Eventually.of_forall fun s => ?_
      have hd : (stratumDisplacement (sample t) + s • w) 0 -
          (stratumDisplacement (sample t) + s • w) 1 = (2 * halfWidth * t) • e s := by
        ext l
        simp [w, e, stratumDisplacement_sample, frameFactor, frameVector, pairScreen, hk]
        split_ifs <;> ring
      have hn : ‖e s‖ = Real.sqrt (1 + s ^ 2) := by
        have := norm_axis_add k hk 1 s
        simp only [one_smul, one_pow] at this
        rw [← this, Real.sqrt_sq (norm_nonneg _)]
      have hp : 0 < 2 * halfWidth * t := by positivity
      funext p
      obtain ⟨a, b⟩ := p
      simp only [Function.comp_apply, blowupMap, hd, norm_smul, hn, Real.norm_eq_abs,
        abs_of_pos hp, smul_smul, show (2 * halfWidth * t * Real.sqrt (1 + s ^ 2))⁻¹ *
          (2 * halfWidth * t) = (Real.sqrt (1 + s ^ 2))⁻¹ by field_simp]
      fin_cases a <;> fin_cases b <;>
        simp [edgeMap, w, stratumDisplacement_sample, frameFactor, frameVector, pairScreen, hk]
  · have h : HasDerivAt (fun s : ℝ => edgeMap (k := 0) (2 * halfWidth * t)
        (EuclideanSpace.single 0 1) fun _ => s • EuclideanSpace.single k 1)
        (Pi.single ((1 : Fin 2), k) 1) 0 := by
      refine hasDerivAt_pi.2 fun p => ?_
      obtain ⟨a, b⟩ := p
      fin_cases a <;> fin_cases b <;> fin_cases k <;> simp [edgeMap] <;>
        first | exact hasDerivAt_const _ _ | exact hasDerivAt_id' _
    refine HasDerivAt.congr_of_eventuallyEq (by simpa using h) ?_
    refine Eventually.of_forall fun s => ?_
    have hd : (stratumDisplacement (sample t) + s • w) 0 -
        (stratumDisplacement (sample t) + s • w) 1 =
        (2 * halfWidth * t) • EuclideanSpace.single 0 1 := by
      rw [← sample_sub t]
      simp [w, frameVector]
    have hp : 0 < 2 * halfWidth * t := by positivity
    funext p
    obtain ⟨a, b⟩ := p
    simp only [Function.comp_apply, blowupMap, hd, norm_smul, PiLp.norm_single, norm_one,
      Real.norm_eq_abs, abs_of_pos hp, mul_one, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
    fin_cases a <;> fin_cases b <;>
      simp [edgeMap, w, stratumDisplacement_sample, frameFactor, frameVector, pairScreen]; ring

/-- Value. On six vectors, two of which shrink with the distance of the two points, the form of
the blow-up is constant: it is unbounded near the diagonal. -/
theorem jacobianForm_blowupMap_sample {t : ℝ} (ht : 0 < t) :
    jacobianForm (blowupMap (k := 0)) (stratumDisplacement (sample t))
      (fun j i => frameFactor t j • frameVector j i) = 2 * halfWidth := by
  simp only [jacobianForm, blowupMap_deriv ht, ← Pi.basisFun_apply]
  rw [AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
  simp

theorem continuous_sample : Continuous sample := by
  unfold sample
  fun_prop

theorem sample_zero : sample 0 =
    ((fun i => extChartAt (𝓡 3) ((fun _ => (0 : R3)) i) ((fun _ => (0 : R3)) i), axisScreen, 0) :
      StratumParameters pairFamily) := by
  simp [sample, chartAt_self_eq]
  exact ⟨rfl, rfl⟩

/-- A form whose values in the directions chosen by `J` tend to infinity in absolute value with
vanishing scale does not extend. -/
theorem not_extendsToCompactification_of_tendsto (J : ι → Fin 2 × Fin 3)
    {F : (Fin 2 → R3) → (ι → Fin 2 → R3) → ℝ}
    (h : Tendsto (fun t => |F (stratumDisplacement (sample t))
      fun j i => frameFactor t (J j) • frameVector (J j) i|) (𝓝[>] 0) atTop) :
    ¬ ExtendsToCompactification F := by
  rintro ⟨-, hF⟩
  obtain ⟨N, hN, hNh⟩ := hF _ _ _ isStratumPoint_pair (fun _ => 0)
    (fun i => by simp [chartAt_self_eq]) fun _ _ _ => rfl
  obtain ⟨g, hg, hgq⟩ := hNh fun j => sampleTangent (J j)
  rw [← sample_zero] at hN
  have hs := (continuous_sample.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlim := (hg.continuousOn.continuousAt hN).tendsto.comp hs
  refine not_tendsto_atTop_of_tendsto_nhds (hlim.abs.congr' ?_) h
  filter_upwards [hs.eventually hN, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [Function.comp_apply, hgq _ ht fun _ => ht0]
  refine congrArg _ ?_
  exact congrArg₂ F (congrFun (stratumCoordinates_eq _) _)
    (funext fun j => funext fun i => mfderiv_sample t (J j) i)

/-- Value. In two orthogonal directions of the sphere the propagator is one. -/
theorem propagator_sample {t : ℝ} (ht : 0 < t) :
    propagator (k := 0) (stratumDisplacement (sample t)) (fun j i =>
      frameFactor t (![(0, 1), (0, 2)] j) • frameVector (![(0, 1), (0, 2)] j) i) = 1 := by
  have hw := halfWidth_pos
  have hp : (0 : ℝ) < 2 * halfWidth * t := by positivity
  rw [propagator, sample_sub, det_vecCons, norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs,
    abs_of_pos hp]
  simp [frameFactor, frameVector, pairScreen]
  field_simp
  ring

/-- Non-example. The propagator divided by the distance does not extend. -/
theorem not_extendsToCompactification_propagator_div :
    ¬ ExtendsToCompactification fun (x : Fin 2 → R3) w =>
      ‖x 0 - x 1‖⁻¹ * propagator (k := 0) x w := by
  have hw := halfWidth_pos
  refine not_extendsToCompactification_of_tendsto ![(0, 1), (0, 2)]
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop
      (show (0 : ℝ) < (2 * halfWidth)⁻¹ by positivity)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [propagator_sample ht, mul_one, sample_sub, norm_smul, PiLp.norm_single, norm_one,
    Real.norm_eq_abs, abs_of_pos (show 0 < 2 * halfWidth * t by positivity), mul_one,
    abs_of_pos (by positivity), mul_inv (2 * halfWidth)]

/-- Non-example. The inverse distance of two points, a form of degree zero, does not extend. -/
theorem not_extendsToCompactification_inv_dist :
    ¬ ExtendsToCompactification (ι := Fin 0) fun (x : Fin 2 → R3) _ => ‖x 0 - x 1‖⁻¹ := by
  have hw := halfWidth_pos
  refine not_extendsToCompactification_of_tendsto Fin.elim0
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop
      (show (0 : ℝ) < (2 * halfWidth)⁻¹ by positivity)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [sample_sub, norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs,
    abs_of_pos (show 0 < 2 * halfWidth * t by positivity), mul_one, abs_of_pos (by positivity),
    mul_inv (2 * halfWidth)]

/-- Non-example. The volume form divided by the cube of the distance does not extend. -/
theorem not_extendsToCompactification_cube :
    ¬ ExtendsToCompactification fun (x : Fin 2 → R3) w =>
      ‖x 0 - x 1‖⁻¹ * jacobianForm blowupMap x w := by
  refine not_extendsToCompactification_of_tendsto (fun j => j) (tendsto_inv_nhdsGT_zero.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hw := halfWidth_pos
  rw [sample_sub, jacobianForm_blowupMap_sample ht, norm_smul, PiLp.norm_single, norm_one,
    Real.norm_eq_abs, abs_of_pos (show 0 < 2 * halfWidth * t by positivity), mul_one,
    abs_of_pos (by positivity)]
  field_simp

/-- The midpoint and, up to a factor, the difference of two points. -/
def pairCoordinates : (Fin 2 → R3) →L[ℝ] (Fin 2 × Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    if p.1 = 1 then (2 : ℝ)⁻¹ • (EuclideanSpace.proj p.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => R3) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => R3) 1)
    else (2 * halfWidth)⁻¹ • (EuclideanSpace.proj p.2).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => R3) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => R3) 1)

theorem pairCoordinates_frameVector (j : Fin 2 × Fin 3) :
    pairCoordinates (frameVector j) = Pi.single j 1 := by
  have := halfWidth_pos
  funext p
  obtain ⟨v, k⟩ := j
  obtain ⟨a, b⟩ := p
  fin_cases v <;> fin_cases a <;>
    simp [pairCoordinates, frameVector, pairScreen, Pi.single_apply, Prod.ext_iff] <;>
      split_ifs <;> (try simp_all) <;> (try field_simp) <;> (try ring)

/-- Non-example. The constant volume form divided by the cube of the distance of the two points
does not extend. -/
theorem not_extendsToCompactification_volume_cube :
    ¬ ExtendsToCompactification fun (x : Fin 2 → R3) w =>
      (‖x 0 - x 1‖ ^ 3)⁻¹ * jacobianForm (⇑pairCoordinates) x w := by
  have hw := halfWidth_pos
  refine not_extendsToCompactification_of_tendsto (fun j => j)
    ((tendsto_inv_nhdsGT_zero.const_mul_atTop
      (show (0 : ℝ) < ((2 * halfWidth) ^ 3)⁻¹ by positivity)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hdet : jacobianForm (⇑pairCoordinates) (stratumDisplacement (sample t))
      (fun j i => frameFactor t j • frameVector j i) = t ^ 2 := by
    simp only [jacobianForm, ContinuousLinearMap.fderiv]
    rw [show (fun j => pairCoordinates fun i => frameFactor t j • frameVector j i) =
        fun j => frameFactor t j • Pi.basisFun ℝ (Fin 2 × Fin 3) j from funext fun j => by
      rw [Pi.basisFun_apply, ← pairCoordinates_frameVector j, ← map_smul]
      rfl]
    rw [AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
    simp [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_three, frameFactor]
    ring
  rw [hdet, sample_sub, norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs,
    abs_of_pos (show 0 < 2 * halfWidth * t by positivity), mul_one, abs_of_pos (by positivity)]
  field_simp

/-- Property. The coordinates see the screen parameters up to translation and dilation only. -/
theorem stratumDisplacement_rescale (z : Fin m → R3) (v w : ↥𝒮 → Fin m → R3) (t : ↥𝒮 → ℝ)
    {κ : ↥𝒮 → ℝ} {a : ↥𝒮 → R3} (hκ : ∀ S, 0 < κ S)
    (h : ∀ S, ∀ j ∈ S.1, w S j = a S + κ S • v S j) :
    stratumDisplacement (z, w, t) = stratumDisplacement (z, v, t) := by
  funext i
  simp only [stratumDisplacement, fun S => normalisedScreen_affine (𝒮 := 𝒮) (hκ S) (h S)]

/-- Non-example. A function that is not multilinear in the vectors is not a form. -/
theorem not_extendsToCompactification_constant :
    ¬ ExtendsToCompactification (ι := Fin 1 × Fin 3) fun (_ : Fin 1 → R3) _ => (1 : ℝ) := by
  rintro ⟨h, -⟩
  obtain ⟨η, hη⟩ := h (fun _ => 0) fun i j _ => Subsingleton.elim i j
  have := hη 0
  rw [η.map_zero] at this
  exact one_ne_zero this

/-- Value. For a pair inside a triple the difference of the pair is scaled by both scales. -/
theorem stratumDisplacement_chain (q : StratumParameters ({{0, 1}, Finset.univ} :
    Finset (Finset (Fin 3)))) :
    stratumDisplacement q 0 - stratumDisplacement q 1 =
      (q.2.2 ⟨{0, 1}, by simp⟩ * q.2.2 ⟨Finset.univ, by simp⟩) •
        (normalisedScreen {{0, 1}, Finset.univ} {0, 1} (q.2.1 ⟨{0, 1}, by simp⟩) 0 -
          normalisedScreen {{0, 1}, Finset.univ} {0, 1} (q.2.1 ⟨{0, 1}, by simp⟩) 1) := by
  have hn : Nested ({{0, 1}, Finset.univ} : Finset (Finset (Fin 3))) := by
    intro S hS T hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT
    rcases hS with rfl | rfl <;> rcases hT with rfl | rfl <;> simp
  have h2 : ∀ S ∈ ({{0, 1}, Finset.univ} : Finset (Finset (Fin 3))), 2 ≤ S.card := by decide
  rw [stratumDisplacement_eq_offset hn h2 q (S := ⟨{0, 1}, by simp⟩) (i₀ := 0) (by simp)
      (by simp), stratumDisplacement_eq_offset hn h2 q (S := ⟨{0, 1}, by simp⟩) (i₀ := 0)
      (i := 1) (by simp) (by simp), add_sub_add_left_eq_sub, ← smul_sub]
  have hu : (Finset.univ : Finset ↥({{0, 1}, Finset.univ} : Finset (Finset (Fin 3)))) =
      {⟨{0, 1}, by simp⟩, ⟨Finset.univ, by simp⟩} := by decide
  congr 1
  · simp only [scaleProduct, hu]
    rw [Finset.prod_pair (by decide)]
    simp
  · simp [offset, hu, show ¬ ((Finset.univ : Finset (Fin 3)) ⊂ {0, 1}) by decide,
      Finset.sum_pair (show (⟨{0, 1}, by simp⟩ : ↥({{0, 1}, Finset.univ} :
      Finset (Finset (Fin 3)))) ≠ ⟨Finset.univ, by simp⟩ by decide)]

/-! ### Coordinates in several charts -/

/-- Property. On every three-manifold the coordinates near a point of a stratum give distinct
points at positive scales. -/
theorem eventually_injective_stratumCoordinates {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {x : Fin m → M} {u : ↥𝒮 → Fin m → R3}
    (hp : IsStratumPoint 𝒮 x u) {c : Fin m → M} (hc : ∀ i, x i ∈ (chartAt R3 (c i)).source)
    (hc' : ∀ i j, x i = x j → c i = c j) :
    ∀ᶠ q in 𝓝 ((fun l => extChartAt (𝓡 3) (c l) (x l), u, 0) : StratumParameters 𝒮),
      (∀ S, 0 < q.2.2 S) → Function.Injective (stratumCoordinates c q) :=
  Gauge.AxelrodSinger.eventually_injective_stratumCoordinates hp hc hc'

/-- Property. On every three-manifold the values at configurations in which points coincide play no
part. -/
theorem extendsToCompactification_congr_of_manifold {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
    {F F' : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}
    (h : ∀ x, Function.Injective x → F x = F' x) (hF : ExtendsToCompactification F) :
    ExtendsToCompactification F' := by
  refine ⟨fun x hx => (hF.1 x hx).imp fun η hη w => by rw [← h x hx, hη],
    fun 𝒮 x u hp c hc hc' => ?_⟩
  obtain ⟨N, hN, hNh⟩ := hF.2 𝒮 x u hp c hc hc'
  refine ⟨N ∩ {q | (∀ S, 0 < q.2.2 S) → Function.Injective (stratumCoordinates c q)},
    inter_mem hN (eventually_injective_stratumCoordinates hp hc hc'), fun a => ?_⟩
  obtain ⟨f, hf, hfF⟩ := hNh a
  exact ⟨f, hf.mono inter_subset_left, fun q hq hpos =>
    (hfF q hq.1 hpos).trans (congrFun (h _ (hq.2 hpos)) _)⟩

/-! ### Smoothness of all orders -/

/-- Property. A function of one point, which no other point can approach, extends exactly when it is
smooth. -/
theorem extendsToCompactification_one_iff {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {f : M → ℝ} :
    ExtendsToCompactification (m := 1) (ι := Fin 0) (fun x _ => f (x 0)) ↔
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f := by
  have hd : ∀ q : StratumParameters (∅ : Finset (Finset (Fin 1))),
      stratumDisplacement q 0 = q.1 0 := fun q => by
    simp [stratumDisplacement, nestedBlock, blockMean]
  constructor
  · rintro ⟨-, h⟩ p
    obtain ⟨N, hN, hNh⟩ := h ∅ (fun _ => p) (fun S => (Finset.notMem_empty _ S.2).elim)
      (by constructor <;> simp [Subsingleton.elim _ (0 : Fin 1)]) (fun _ => p)
      (fun _ => mem_chart_source R3 p) fun _ _ _ => rfl
    obtain ⟨g, hg, hgf⟩ := hNh Fin.elim0
    let k : R3 → StratumParameters (∅ : Finset (Finset (Fin 1))) := fun y =>
      (fun _ => y, fun S => (Finset.notMem_empty _ S.2).elim, 0)
    have hk : ContDiff ℝ ∞ k := by fun_prop
    have he := contMDiffAt_extChartAt (I := 𝓡 3) (n := ∞) (x := p)
    have hgk : ContDiffAt ℝ ∞ (g ∘ k) (extChartAt (𝓡 3) p p) :=
      (hg.contDiffAt hN).comp (f := k) _ hk.contDiffAt
    refine (hgk.contMDiffAt.comp p he).congr_of_eventuallyEq ?_
    filter_upwards [(hk.continuous.continuousAt.comp he.continuousAt).preimage_mem_nhds hN,
      extChartAt_source_mem_nhds (I := 𝓡 3) p] with x hx hx'
    refine Eq.trans ?_ (hgf _ hx fun S => (Finset.notMem_empty _ S.2).elim).symm
    exact congrArg f (((extChartAt (𝓡 3) p).left_inv hx').symm.trans
      (congrArg (extChartAt (𝓡 3) p).symm (hd (k (extChartAt (𝓡 3) p x))).symm))
  · intro hf
    refine ⟨fun x _ => ⟨AlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (f (x 0)), fun _ => rfl⟩,
      fun 𝒮 x u hp c hc _ => ?_⟩
    obtain rfl : 𝒮 = ∅ := Finset.eq_empty_of_forall_notMem fun S hS =>
      absurd ((hp.two_le_card S hS).trans (Finset.card_le_univ S)) (by simp)
    have hk : ContDiff ℝ ∞ fun q : StratumParameters (∅ : Finset (Finset (Fin 1))) => q.1 0 := by
      fun_prop
    refine ⟨{q | q.1 0 ∈ (extChartAt (𝓡 3) (c 0)).target},
      hk.continuous.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_target (c 0)).mem_nhds
        ((extChartAt (𝓡 3) (c 0)).map_source ((extChartAt_source (𝓡 3) (c 0)).symm ▸ hc 0))),
      fun a => ⟨fun q => f (stratumCoordinates c q 0), ?_, fun _ _ _ => rfl⟩⟩
    refine contMDiffOn_iff_contDiffOn.1 ((hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm
      (c 0)).comp hk.contMDiff.contMDiffOn fun q hq => hq)).congr fun q _ => ?_)
    exact congrArg (fun y => f ((extChartAt (𝓡 3) (c 0)).symm y)) (hd q)

/-- A half-integral power is not smooth at zero. -/
theorem not_contDiffAt_of_rpow (n : ℕ) : ∀ {g : ℝ → ℝ} {a : ℝ}, a ≠ 0 →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), g t = a * t ^ ((n : ℝ) - 1 / 2)) → ¬ ContDiffAt ℝ ∞ g 0 := by
  induction n with
  | zero =>
    intro g a ha h hg
    refine not_tendsto_atTop_of_tendsto_nhds
      (hg.continuousAt.abs.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
    refine ((tendsto_rpow_neg_nhdsGT_zero (show (-1 / 2 : ℝ) < 0 by norm_num)).const_mul_atTop
      (abs_pos.2 ha)).congr' ?_
    filter_upwards [h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    norm_num
  | succ n ih =>
    intro g a ha h hg
    refine ih (g := deriv g) (mul_ne_zero ha (show (n : ℝ) + 1 / 2 ≠ 0 by positivity)) ?_ ?_
    · filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin]
        with t ht (ht0 : 0 < t)
      rw [isOpen_Ioi.nhdsWithin_eq ht0] at ht
      rw [Filter.EventuallyEq.deriv_eq ht,
        ((Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).const_mul a).deriv]
      push_cast
      ring_nf
    · exact (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

/-- Non-example. The half-integral powers of the distance of two points, which have any given
number of derivatives in the coordinates, do not extend. -/
theorem not_extendsToCompactification_rpow_dist (k : ℕ) :
    ¬ ExtendsToCompactification (ι := Fin 0) fun (x : Fin 2 → R3) _ =>
      ‖x 0 - x 1‖ ^ ((k : ℝ) + 1 / 2) := by
  rintro ⟨-, hF⟩
  obtain ⟨N, hN, hNh⟩ := hF _ _ _ isStratumPoint_pair (fun _ => 0)
    (fun i => by simp [chartAt_self_eq]) fun _ _ _ => rfl
  obtain ⟨g, hg, hgq⟩ := hNh Fin.elim0
  rw [← sample_zero] at hN
  have hw := halfWidth_pos
  have hs : ContDiff ℝ ∞ sample := by
    unfold sample
    fun_prop
  refine not_contDiffAt_of_rpow (k + 1) (g := g ∘ sample)
    (Real.rpow_pos_of_pos (show 0 < 2 * halfWidth by positivity) ((k : ℝ) + 1 / 2)).ne' ?_
    ((hg.contDiffAt hN).comp 0 hs.contDiffAt)
  filter_upwards [((continuous_sample.tendsto 0).mono_left nhdsWithin_le_nhds).eventually hN,
    self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [Function.comp_apply, hgq _ ht fun _ => ht0]
  dsimp only
  rw [stratumCoordinates_eq, sample_sub, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_pos (by positivity), Real.mul_rpow (by positivity) ht0.le]
  congr 2
  push_cast
  ring

/-- Non-example. A symmetric bilinear function of the tangent vectors, here a metric, is not a
form. -/
theorem not_extendsToCompactification_inner :
    ¬ ExtendsToCompactification (ι := Fin 2) fun (_ : Fin 1 → R3)
      (w : Fin 2 → Fin 1 → R3) => inner ℝ (w 0 0) (w 1 0) := by
  rintro ⟨h, -⟩
  obtain ⟨η, hη⟩ := h (fun _ => 0) fun i j _ => Subsingleton.elim i j
  have := (hη fun _ _ => EuclideanSpace.single 0 1).trans
    (η.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide))
  simp at this

/-! ### A corner of the compactification -/

/-- Three points on a line with scale `t`, two of which have the further scale `s`. -/
def cornerSample (s t : ℝ) : StratumParameters chainFamily :=
  (0, chainScreen (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
    fun S => if S.1 = Finset.univ then t else s)

theorem isStratumPoint_corner : IsStratumPoint chainFamily (fun _ => (0 : R3))
    (chainScreen (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)) :=
  isStratumPoint_chain (by simp) (by simp)

theorem stratumDisplacement_cornerSample (s t : ℝ) (i j : Fin 3) :
    stratumDisplacement (cornerSample s t) i - stratumDisplacement (cornerSample s t) j =
      (t * ((Real.sqrt 6)⁻¹ * (![1, 1, -2] i - ![1, 1, -2] j) +
        s * (halfWidth * (![1, -1, 0] i - ![1, -1, 0] j)))) • EuclideanSpace.single 0 1 := by
  have hp := isStratumPoint_corner
  have hu : (Finset.univ : Finset ↥chainFamily) =
      {⟨{0, 1}, by simp⟩, ⟨Finset.univ, by simp⟩} := by decide
  have hne : ({0, 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
  have hoff : ∀ l, offset (cornerSample s t) ⟨Finset.univ, by simp⟩ l =
      ((Real.sqrt 6)⁻¹ * ![1, 1, -2] l + s * (halfWidth * ![1, -1, 0] l)) •
        EuclideanSpace.single 0 1 := by
    intro l
    have h1 : ∀ S : ↥chainFamily, normalisedScreen chainFamily S.1 ((cornerSample s t).2.1 S) =
        chainScreen (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) S :=
      normalisedScreen_self hp
    rw [offset, h1 ⟨Finset.univ, by simp⟩]
    simp only [h1]
    rw [hu, Finset.sum_pair (by decide), Finset.prod_pair (by decide), if_pos (by decide),
      if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    simp only [cornerSample, chainScreen, hne, if_false, if_true]
    ext k
    fin_cases l <;> fin_cases k <;> simp
  rw [stratumDisplacement_eq_offset hp.nested hp.two_le_card _ (S := ⟨Finset.univ, by simp⟩)
      (i₀ := 0) (by simp) (Finset.mem_univ i), stratumDisplacement_eq_offset hp.nested
      hp.two_le_card _ (S := ⟨Finset.univ, by simp⟩) (i₀ := 0) (by simp) (Finset.mem_univ j),
    add_sub_add_left_eq_sub, ← smul_sub, hoff, hoff, ← sub_smul, smul_smul]
  congr 1
  have : scaleProduct (cornerSample s t).2.2 ⟨Finset.univ, by simp⟩ = t := by
    rw [scaleProduct, hu, Finset.prod_pair (by decide), if_neg (by decide), if_pos (by decide)]
    simp [cornerSample]
  rw [this]
  ring

/-- Non-example. A function that is smooth near every stratum of one set but not at the corner where
three points come together, two of them faster, does not extend. -/
theorem not_extendsToCompactification_corner :
    ¬ ExtendsToCompactification (ι := Fin 0) fun (x : Fin 3 → R3) _ =>
      ‖x 0 - x 1‖ ^ 2 / (‖x 0 - x 1‖ ^ 2 + ‖x 1 - x 2‖ ^ 4) := by
  rintro ⟨-, hF⟩
  obtain ⟨N, hN, hNh⟩ := hF _ _ _ isStratumPoint_corner (fun _ => 0)
    (fun i => by simp [chartAt_self_eq]) fun _ _ _ => rfl
  obtain ⟨g, hg, hgq⟩ := hNh Fin.elim0
  have h0 : cornerSample 0 0 = ((fun i => extChartAt (𝓡 3) ((fun _ => (0 : R3)) i)
      ((fun _ => (0 : R3)) i), chainScreen (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1),
        0) : StratumParameters chainFamily) := by
    simp [cornerSample, chartAt_self_eq]
    exact ⟨rfl, rfl⟩
  rw [← h0] at hN
  have key : ∀ r : ℝ, 0 < r → g (cornerSample 0 0) = 2 * r ^ 2 / (2 * r ^ 2 + 9 / 4) := by
    intro r hr
    have hc : Continuous fun t : ℝ => cornerSample (r * t) t := by
      unfold cornerSample
      refine continuous_const.prodMk (continuous_const.prodMk (continuous_pi fun S => ?_))
      split_ifs <;> fun_prop
    have hs : Tendsto (fun t : ℝ => cornerSample (r * t) t) (𝓝[>] 0) (𝓝 (cornerSample 0 0)) := by
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h6 : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
    have hlim : Tendsto (fun t : ℝ => 2 * r ^ 2 / (2 * r ^ 2 +
        ((Real.sqrt 6)⁻¹ * 3 - r * t * halfWidth) ^ 4)) (𝓝[>] 0)
        (𝓝 (2 * r ^ 2 / (2 * r ^ 2 + 9 / 4))) := by
      have : ContinuousAt (fun t : ℝ => 2 * r ^ 2 / (2 * r ^ 2 +
          ((Real.sqrt 6)⁻¹ * 3 - r * t * halfWidth) ^ 4)) 0 := by
        refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
        positivity
      have h := this.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rwa [mul_zero, zero_mul, sub_zero, show ((Real.sqrt 6)⁻¹ * 3) ^ 4 = 9 / 4 by
        rw [mul_pow, show (Real.sqrt 6)⁻¹ ^ 4 = ((Real.sqrt 6)⁻¹ ^ 2) ^ 2 by ring, h6]
        norm_num] at h
    refine tendsto_nhds_unique ((hg.continuousOn.continuousAt hN).tendsto.comp hs)
      (hlim.congr' ?_)
    filter_upwards [hs.eventually hN, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [Function.comp_apply, hgq _ ht fun S => ?_]
    · dsimp only
      rw [stratumCoordinates_eq, stratumDisplacement_cornerSample, stratumDisplacement_cornerSample]
      simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, sq_abs,
        Even.pow_abs (show Even 4 by decide)]
      rw [show (t * ((Real.sqrt 6)⁻¹ * (![1, 1, -2] 0 - ![1, 1, -2] 1) + r * t *
          (halfWidth * (![1, -1, 0] 0 - ![1, -1, 0] 1)))) ^ 2 = t ^ 4 * (2 * r ^ 2) by
        simp
        linear_combination 4 * t ^ 4 * r ^ 2 * halfWidth_sq,
        show (t * ((Real.sqrt 6)⁻¹ * (![1, 1, -2] 1 - ![1, 1, -2] 2) + r * t *
          (halfWidth * (![1, -1, 0] 1 - ![1, -1, 0] 2)))) ^ 4 =
            t ^ 4 * ((Real.sqrt 6)⁻¹ * 3 - r * t * halfWidth) ^ 4 by
        simp
        ring, ← mul_add, mul_div_mul_left _ _ (pow_pos ht0 4).ne']
    · simp only [cornerSample]
      split_ifs <;> positivity
  have h := (key 1 one_pos).symm.trans (key 2 two_pos)
  norm_num at h

/-! ### Other charts, metrics and manifolds -/

section Independence

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {F : (x : Fin m → M) → (ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) → ℝ}

/-- Property. One system of charts around each configuration is enough. -/
theorem extendsToCompactification_iff_exists_charts
    (hF : ∀ x : Fin m → M, Function.Injective x →
      ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^ι]→ₗ[ℝ] ℝ, ∀ w, F x w = η w) :
    ExtendsToCompactification F ↔ StratumCoordinates.ExtendsInSomeCharts F :=
  StratumCoordinates.extendsToCompactification_iff_exists_charts hF

/-- Property. The extension may be read in the coordinates of any Riemannian metric: the centres of
the blocks are moved by its exponential map, the screens have norm one for it. -/
theorem extendsToCompactification_iff_extendsInMetric
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
    {e : TangentBundle (𝓡 3) M → M} (he : StratumCoordinates.IsLocalAddition e)
    (hF : ∀ x : Fin m → M, Function.Injective x →
      ∃ η : ((i : Fin m) → TangentSpace (𝓡 3) (x i)) [⋀^ι]→ₗ[ℝ] ℝ, ∀ w, F x w = η w) :
    ExtendsToCompactification F ↔ StratumCoordinates.ExtendsInMetric g e F :=
  StratumCoordinates.extendsToCompactification_iff_extendsInMetric g he hF

/-- Property. Diffeomorphisms and inclusions of open sets pull back the forms that extend. -/
theorem extendsToCompactification_comp {M' : Type*} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace R3 M'] [IsManifold (𝓡 3) ∞ M'] {Φ : M' → M} (hΦ : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ)
    (hinj : Function.Injective Φ) (hd : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) Φ p))
    (H : ExtendsToCompactification F) :
    ExtendsToCompactification
      fun (x : Fin m → M') (w : ι → (i : Fin m) → TangentSpace (𝓡 3) (x i)) =>
        F (fun i => Φ (x i)) fun j i => mfderiv (𝓡 3) (𝓡 3) Φ (x i) (w j i) :=
  StratumCoordinates.extendsToCompactification_comp hΦ hinj hd H

end Independence

/-- Example. On the three-sphere the distance of two points in the surrounding space, which is not
smooth where they coincide, extends. -/
theorem extendsToCompactification_sphere (i j : Fin m) : ExtendsToCompactification (ι := Fin 0)
    fun (x : Fin m → Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1) _ =>
      dist (x i) (x j) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (3 + 1))) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  simpa only [Subtype.dist_eq, dist_eq_norm] using
    StratumCoordinates.extendsToCompactification_norm_chord (m := m) (ι := Fin 0)
      contMDiff_coe_sphere Subtype.val_injective
        (fun p => injective_mvfderiv_subtypeVal_sphere (n := 3) p) j i

/-- The half turn about the first axis. -/
def halfTurn : R3 ≃ₗᵢ[ℝ] R3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

/-- Euclidean three-space with a half turn as second chart. -/
def Turned : Type := R3

local instance : TopologicalSpace Turned := inferInstanceAs (TopologicalSpace R3)

local instance : T2Space Turned := inferInstanceAs (T2Space R3)

/-- The identity as a chart. -/
def usual : OpenPartialHomeomorph Turned R3 := OpenPartialHomeomorph.refl R3

/-- The half turn as a chart. -/
def turned : OpenPartialHomeomorph Turned R3 := halfTurn.toHomeomorph.toOpenPartialHomeomorph

open Classical in
/-- At the origin the half turn is preferred, elsewhere the identity. -/
local instance : ChartedSpace R3 Turned where
  atlas := {usual, turned}
  chartAt x := if usual x = 0 then turned else usual
  mem_chart_source x := by split_ifs <;> trivial
  chart_mem_atlas x := by split_ifs <;> simp

local instance : IsManifold (𝓡 3) ∞ Turned := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  · exact contDiffOn_id
  · exact halfTurn.contDiff.contDiffOn
  · exact halfTurn.symm.contDiff.contDiffOn
  · exact contDiffOn_id.congr fun w _ => halfTurn.apply_symm_apply w

/-- The identity is smooth with injective derivative for both charts. -/
theorem contMDiff_usual : ContMDiff (𝓡 3) (𝓡 3) ∞ usual ∧
    ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) usual x) := by
  have h : usual ∈ atlas R3 Turned := Or.inl rfl
  refine ⟨contMDiffOn_univ.1 (contMDiffOn_of_mem_maximalAtlas (StructureGroupoid.subset_maximalAtlas
    _ h)), fun x => ?_⟩
  exact (mdifferentiable_of_mem_atlas (I := 𝓡 3) h).mfderiv_injective (mem_univ x)

/-- Example. The distance of two points extends also with the half turn as second chart. -/
theorem extendsToCompactification_turned_dist : ExtendsToCompactification (ι := Fin 0)
    fun (x : Fin 2 → Turned) _ => ‖usual (x 0) - usual (x 1)‖ :=
  extendsToCompactification_comp contMDiff_usual.1 (fun _ _ => id)
    contMDiff_usual.2 (extendsToCompactification_dist (k := 0))

/-- Example. The propagator extends also with the half turn as second chart. -/
theorem extendsToCompactification_turned_propagator :
    ExtendsToCompactification fun (x : Fin 2 → Turned)
      (w : Fin 2 → (i : Fin 2) → TangentSpace (𝓡 3) (x i)) =>
        propagator (k := 0) (fun i => usual (x i)) fun j i =>
          mfderiv (𝓡 3) (𝓡 3) usual (x i) (w j i) :=
  extendsToCompactification_comp contMDiff_usual.1 (fun _ _ => id)
    contMDiff_usual.2 (extendsToCompactification_propagator (k := 0))
end Manifold.ConfigurationExtensionSanity

end
