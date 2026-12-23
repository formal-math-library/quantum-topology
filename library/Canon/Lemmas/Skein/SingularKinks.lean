/-
Kinks beside a decorated singular link: singular links with many double points.
-/
import Canon.Lemmas.Skein.DecoratedSingularLink
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.Projections
import Canon.Lemmas.Skein.Bracket.Functional

/-!
# Singular links with many double points

A decorated singular link with one double point, carried by an embedding into a part of a
manifold that a second decorated singular link does not meet, forms with the second link a
decorated singular link with one double point more.  Its resolutions are the unions of the
images of the resolutions of the first link with the resolutions of the second.

Placing a kink beside a framed link multiplies its class in the Kauffman bracket skein module
by `A³ (A² + A⁻²)`, and the kink with the other strand on top multiplies it by
`A⁻³ (A² + A⁻²)`.  So a singular kink placed beside a decorated singular link of `ℝ³` multiplies
the value of the linear extension of the Kauffman bracket by `(A³ - A⁻³) (A² + A⁻²)`, which is
`1071 / 32` at `A = 2`.  Hence for every `n` there is a decorated singular link with `n` double
points on which the linear extension of the Kauffman bracket at `A = 2` takes the value
`(1071 / 32) ^ n`; in particular this link does not stand for zero.

## Main definitions and results

* `Skein.DecoratedSingularLink.consImage`: a singular link with one double point placed beside
  a decorated singular link.
* `Skein.SkeinModule.mk_image_kink_union`, `Skein.SkeinModule.mk_image_kinkMirror_union`: a kink
  beside a framed link, in the skein module.
* `Skein.bracketClass`: the Kauffman bracket at `A = 2` on the isotopy classes.
* `Skein.exists_cons_singularKink`: a singular kink placed beside a decorated singular link.
* `Skein.exists_linearCombination_bracketClass_eq_pow`, `Skein.exists_resolutionSum_ne_zero`:
  singular links with `n` double points seen by the Kauffman bracket.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

open KauffmanSphere (E3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Sets -/

/-- If `A` does not meet `Q` and `C` does not meet `P`, removing `P ∪ Q` from `A ∪ C` removes
`P` from `A` and `Q` from `C`. -/
theorem union_sdiff_union_union_union {α : Type*} {A C P Q : Set α} (hAQ : Disjoint A Q)
    (hCP : Disjoint C P) (X Y : Set α) :
    (A ∪ C) \ (P ∪ Q) ∪ (X ∪ Y) = (A \ P ∪ X) ∪ (C \ Q ∪ Y) := by
  ext x
  have h1 : x ∈ A → x ∉ Q := fun h => disjoint_left.1 hAQ h
  have h2 : x ∈ C → x ∉ P := fun h => disjoint_left.1 hCP h
  simp only [mem_union, mem_sdiff]
  tauto

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- Putting crossings into the balls of a set gives a subset of the set together with the
balls. -/
theorem resolutionSet_subset {n : ℕ} (S : Set M) (φ : Fin n → E3 → M) (ε : Fin n → Bool) :
    resolutionSet S φ ε ⊆ S ∪ ⋃ i, φ i '' standardBall := by
  rintro x (⟨hx, -⟩ | hx)
  · exact Or.inl hx
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact Or.inr (mem_iUnion.2 ⟨i, image_mono inter_subset_right hi⟩)

omit [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] in
/-- Let `j` be an injective map whose range meets neither the set `S` nor the balls `φ`.
Putting crossings into the ball `j ∘ φ₁ 0` and into the balls `φ` of the set `j '' S₁ ∪ S`
gives the image of `S₁` with the first crossing in its ball, together with `S` with the
other crossings in its balls. -/
theorem resolutionSet_cons_image_union {n : ℕ} {j : M → M'} (hinj : Injective j) (S₁ : Set M)
    (φ₁ : Fin 1 → E3 → M) (S : Set M') (φ : Fin n → E3 → M')
    (hdisj : Disjoint (range j) (S ∪ ⋃ i, φ i '' standardBall)) (ε : Fin (n + 1) → Bool) :
    resolutionSet (j '' S₁ ∪ S) (Fin.cons (j ∘ φ₁ 0) φ : Fin (n + 1) → E3 → M') ε =
      j '' resolutionSet S₁ φ₁ (fun _ => ε 0) ∪ resolutionSet S φ (Fin.tail ε) := by
  have h1 : (⋃ i : Fin (n + 1), (Fin.cons (j ∘ φ₁ 0) φ : Fin (n + 1) → E3 → M') i ''
      standardBall) = (j ∘ φ₁ 0) '' standardBall ∪ ⋃ i : Fin n, φ i '' standardBall := by
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
  have h2 : (⋃ i : Fin (n + 1), (Fin.cons (j ∘ φ₁ 0) φ : Fin (n + 1) → E3 → M') i ''
      ((if ε i then crossingTangle else oppositeCrossingTangle) ∩ standardBall)) =
      (j ∘ φ₁ 0) '' ((if ε 0 then crossingTangle else oppositeCrossingTangle) ∩ standardBall) ∪
        ⋃ i : Fin n, φ i '' ((if Fin.tail ε i then crossingTangle else oppositeCrossingTangle) ∩
          standardBall) := by
    ext x
    simp only [mem_iUnion, mem_union, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    exact Iff.rfl
  have h3 : j '' resolutionSet S₁ φ₁ (fun _ => ε 0) = j '' S₁ \ (j ∘ φ₁ 0) '' standardBall ∪
      (j ∘ φ₁ 0) '' ((if ε 0 then crossingTangle else oppositeCrossingTangle) ∩
        standardBall) := by
    have e1 : (⋃ i : Fin 1, φ₁ i '' standardBall) = φ₁ 0 '' standardBall := by
      ext x
      simp only [mem_iUnion, Fin.exists_fin_one]
    have e2 : (⋃ i : Fin 1, φ₁ i '' ((if ε 0 then crossingTangle else oppositeCrossingTangle) ∩
        standardBall)) =
        φ₁ 0 '' ((if ε 0 then crossingTangle else oppositeCrossingTangle) ∩ standardBall) := by
      ext x
      simp only [mem_iUnion, Fin.exists_fin_one]
    rw [resolutionSet, e1, e2, image_union, image_sdiff hinj, ← image_comp, ← image_comp]
  have hsub : (j ∘ φ₁ 0) '' standardBall ⊆ range j := by
    rw [image_comp]
    exact image_subset_range _ _
  rw [h3]
  unfold resolutionSet
  rw [h1, h2]
  exact union_sdiff_union_union_union
    (hdisj.mono (image_subset_range _ _) subset_union_right)
    ((hdisj.mono hsub subset_union_left).symm) _ _

/-- A piece of a band seen through a coordinate ball stays such a piece when further bands
are put in front of the family. -/
theorem IsCrossStrip.append_right {N : Type*} {n n' : ℕ} {b' : Fin n' → ℝ × ℝ → N}
    {φ : E3 → N} {σ : ℝ × ℝ → E3} (hσ : IsCrossStrip b' φ σ) (b : Fin n → ℝ × ℝ → N) :
    IsCrossStrip (Fin.append b b') φ σ := by
  obtain ⟨i, t₀, c, e, hc, he, hst⟩ := hσ
  refine ⟨Fin.natAdd n i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  rw [Fin.append_right, hst t ht s hs]

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'}

namespace DecoratedSingularLink

variable {n : ℕ}

/-! ### A double point placed beside a decorated singular link -/

/-- The decorated singular link with `n + 1` double points formed by the image under `j` of
the decorated singular link `K₁` with one double point and by the decorated singular link `K`
with `n` double points.  Here `j` is a smooth injective orientation-preserving map whose range
meets neither `K` nor the balls of its double points, and the ball of the double point of
`K₁` is an oriented coordinate ball.  The new double point is the first one, and it carries the
dot of `K₁`. -/
def consImage (K₁ : DecoratedSingularLink I M 1) (hK₁ : IsOrientedBall o (K₁.ball 0))
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (K : DecoratedSingularLink I' M' n)
    (hdisj : Disjoint (range j) (K.carrier ∪ ⋃ i, K.ball i '' standardBall)) :
    DecoratedSingularLink I' M' (n + 1) where
  carrier := j '' K₁.carrier ∪ K.carrier
  ball := Fin.cons (j ∘ K₁.ball 0) K.ball
  dot := Fin.cons (K₁.dot 0) K.dot
  isCoordinateBall i := by
    induction i using Fin.cases with
    | zero => exact (hK₁.comp hj hinj ho).isCoordinateBall
    | succ i => exact K.isCoordinateBall i
  pairwise_disjoint := by
    have h0 : ∀ i : Fin n,
        Disjoint ((j ∘ K₁.ball 0) '' standardBall) (K.ball i '' standardBall) := fun i =>
      hdisj.mono (by rw [image_comp]; exact image_subset_range _ _)
        (subset_union_of_subset_right (subset_iUnion (fun i => K.ball i '' standardBall) i) _)
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => exact absurd rfl hab
      | succ b => exact h0 b
    | succ a =>
      induction b using Fin.cases with
      | zero => exact (h0 a).symm
      | succ b => exact K.pairwise_disjoint fun h => hab (congrArg Fin.succ h)
  inter_ball i := by
    induction i using Fin.cases with
    | zero =>
      show (j '' K₁.carrier ∪ K.carrier) ∩ (j ∘ K₁.ball 0) '' standardBall =
        (j ∘ K₁.ball 0) '' (doublePointTangle ∩ standardBall)
      rw [image_comp, image_comp,
        image_union_inter_image hinj (hdisj.mono_right subset_union_left), K₁.inter_ball 0]
    | succ i =>
      show (j '' K₁.carrier ∪ K.carrier) ∩ K.ball i '' standardBall =
        K.ball i '' (doublePointTangle ∩ standardBall)
      have hd : Disjoint (j '' K₁.carrier) (K.ball i '' standardBall) :=
        hdisj.mono (image_subset_range _ _)
          (subset_union_of_subset_right (subset_iUnion (fun i => K.ball i '' standardBall) i) _)
      rw [union_inter_distrib_right, hd.inter_eq, empty_union, K.inter_ball i]
  exists_bands ε := by
    obtain ⟨m₁, b₁, hb₁, hS₁, hstrip₁⟩ := K₁.exists_bands fun _ => ε 0
    obtain ⟨m, c, hc, hS, hstrip⟩ := K.exists_bands (Fin.tail ε)
    have hd : Disjoint (range j) (bandSet c) := by
      rw [← hS]
      exact hdisj.mono_right (resolutionSet_subset _ _ _)
    obtain ⟨hfam, hset⟩ := hb₁.comp_append hj hinj ho hc hd
    refine ⟨m₁ + m, Fin.append (fun i p => j (b₁ i p)) c, hfam, ?_, fun i => ?_⟩
    · rw [hset, ← hS₁, ← hS]
      exact resolutionSet_cons_image_union hinj K₁.carrier K₁.ball K.carrier K.ball hdisj ε
    · induction i using Fin.cases with
      | zero => exact ⟨(hstrip₁ 0).1.comp_append j c, (hstrip₁ 0).2.comp_append j c⟩
      | succ i => exact ⟨(hstrip i).1.append_right _, (hstrip i).2.append_right _⟩

section ConsImage

variable (K₁ : DecoratedSingularLink I M 1) (hK₁ : IsOrientedBall o (K₁.ball 0))
  {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
  (K : DecoratedSingularLink I' M' n)
  (hdisj : Disjoint (range j) (K.carrier ∪ ⋃ i, K.ball i '' standardBall))

/-- The dot of the new double point is the dot of the link placed beside. -/
theorem consImage_dot_zero : (K₁.consImage hK₁ hj hinj ho K hdisj).dot 0 = K₁.dot 0 :=
  rfl

/-- The other double points keep their dots. -/
theorem consImage_dot_succ (i : Fin n) :
    (K₁.consImage hK₁ hj hinj ho K hdisj).dot i.succ = K.dot i :=
  rfl

/-- The resolutions of the link with the new double point are the unions of the image of a
resolution of the link placed beside with a resolution of the given link. -/
theorem coe_resolution_consImage [T2Space M'] [T2Space M] (ε : Fin (n + 1) → Bool) :
    ((K₁.consImage hK₁ hj hinj ho K hdisj).resolution ε : Set M') =
      j '' (K₁.resolution fun _ => ε 0 : Set M) ∪ (K.resolution (Fin.tail ε) : Set M') :=
  resolutionSet_cons_image_union hinj K₁.carrier K₁.ball K.carrier K.ball hdisj ε

end ConsImage

/-! ### Linear extensions on the element of a decorated link -/

/-- The value of the linear extension of a function on the element that a decorated singular
link stands for: the signed sum of the values on the resolutions. -/
theorem linearCombination_resolutionSum [T2Space M] (f : LinkClass I M → ℂ)
    (K : DecoratedSingularLink I M n) :
    Finsupp.linearCombination ℂ f K.resolutionSum =
      ∑ ε : Fin n → Bool, (∏ i, if ε i = K.dot i then (1 : ℂ) else -1) *
        f (K.resolution ε).isotopyClass := by
  rw [resolutionSum, map_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [map_smul, Finsupp.linearCombination_single, one_smul, smul_eq_mul]

/-- If resolving the first double point of `K'` in the way `b` multiplies the values of `f` on
the resolutions of `K` by `c`, then it multiplies the value of the linear extension of `f` on
the element of `K` by `c`. -/
theorem linearCombination_resolutionSum_resolveAt_zero [T2Space M] (f : LinkClass I M → ℂ)
    (K' : DecoratedSingularLink I M (n + 1)) (K : DecoratedSingularLink I M n) (b : Bool) (c : ℂ)
    (hdot : ∀ i, K'.dot i.succ = K.dot i)
    (h : ∀ ε : Fin n → Bool, f (K'.resolution (Fin.cons b ε)).isotopyClass =
      c * f (K.resolution ε).isotopyClass) :
    Finsupp.linearCombination ℂ f (K'.resolveAt 0 b).resolutionSum =
      c * Finsupp.linearCombination ℂ f K.resolutionSum := by
  have hd : (K'.resolveAt 0 b).dot = K.dot := funext fun i => by
    show K'.dot ((0 : Fin (n + 1)).succAbove i) = K.dot i
    rw [Fin.succAbove_zero, hdot]
  rw [linearCombination_resolutionSum, linearCombination_resolutionSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [resolution_resolveAt, Fin.insertNth_zero', h ε, hd]
  ring

end DecoratedSingularLink

/-! ### A kink beside a framed link, in the skein module -/

namespace SkeinModule

section Kink

open Kink

variable (R : Type*) [CommRing R] (A : Rˣ) {j : E3 → M'} (hj : ContMDiff 𝓘(ℝ, E3) I' ∞ j)
  (hinj : Injective j) (ho : (Manifold.Orientation.euclidean 3).Preserves o' j)
  {L₀ : FramedLink I' M'} (hdisj : Disjoint (range j) (L₀ : Set M'))

include hj hinj ho hdisj

/-- The `0`-smoothing of a kink beside a framed link: two trivial framed knots beside the
link. -/
theorem mk_image_kinkZero_union [T2Space M'] {L : FramedLink I' M'}
    (hL : (L : Set M') = j '' (kinkZero : Set E3) ∪ (L₀ : Set M')) :
    mk o' R A L = ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
      ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o' R A L₀ := by
  obtain ⟨m, c, hc, hL₀⟩ := L₀.exists_bands
  have hL₀ : (L₀ : Set M') = bandSet c := hL₀
  have hd : Disjoint (range j) (bandSet c) := hL₀ ▸ hdisj
  obtain ⟨n₁, b₁, hb₁, h₁⟩ := twoAnnuli.exists_coe_eq_image_union hj hinj ho hc hd
  obtain ⟨n₂, b₂, hb₂, h₂⟩ := bigAnnulus.exists_coe_eq_image_union hj hinj ho hc hd
  have hiso : L.IsotopicB ⟨_, n₁, b₁, hb₁, h₁⟩ :=
    FramedLink.IsotopicB.of_image_union hj hinj ho hc hd isotopic_kinkZero _ _ (hL₀ ▸ hL) rfl
  have ht₁ : IsTrivialUnion o' (⟨_, n₂, b₂, hb₂, h₂⟩ : FramedLink I' M') ⟨_, n₁, b₁, hb₁, h₁⟩ :=
    isTrivialUnion_twoAnnuli.of_image_union hj hinj ho hd rfl rfl
  have ht₂ : IsTrivialUnion o' L₀ (⟨_, n₂, b₂, hb₂, h₂⟩ : FramedLink I' M') :=
    isTrivialUnion_bigAnnulus.of_image_union hj hinj ho hd
      (by rw [FramedLink.coe_empty, image_empty, empty_union, hL₀]) rfl
  rw [mk_eq_of_isotopic _ R A hiso, mk_trivialUnion _ R A ht₁, mk_trivialUnion _ R A ht₂,
    smul_neg, neg_neg]

/-- The `∞`-smoothing of a kink beside a framed link: a trivial framed knot beside the
link. -/
theorem mk_image_kinkInfty_union [T2Space M'] {L : FramedLink I' M'}
    (hL : (L : Set M') = j '' (kinkInfty : Set E3) ∪ (L₀ : Set M')) :
    mk o' R A L =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • mk o' R A L₀) := by
  obtain ⟨m, c, hc, hL₀⟩ := L₀.exists_bands
  have hL₀ : (L₀ : Set M') = bandSet c := hL₀
  have hd : Disjoint (range j) (bandSet c) := hL₀ ▸ hdisj
  obtain ⟨n₁, b₁, hb₁, h₁⟩ := roundRing.exists_coe_eq_image_union hj hinj ho hc hd
  have hiso : L.IsotopicB ⟨_, n₁, b₁, hb₁, h₁⟩ :=
    FramedLink.IsotopicB.of_image_union hj hinj ho hc hd isotopic_kinkInfty _ _ (hL₀ ▸ hL) rfl
  have ht : IsTrivialUnion o' L₀ (⟨_, n₁, b₁, hb₁, h₁⟩ : FramedLink I' M') :=
    isTrivialUnion_roundRing.of_image_union hj hinj ho hd
      (by rw [FramedLink.coe_empty, image_empty, empty_union, hL₀]) rfl
  rw [mk_eq_of_isotopic _ R A hiso, mk_trivialUnion _ R A ht]

/-- **A kink beside a framed link.**  In the skein module of an oriented 3-manifold, the class
of a framed link together with a kink in a ball that the link does not meet is
`A³ (A² + A⁻²)` times the class of the link. -/
theorem mk_image_kink_union [T2Space M'] {L : FramedLink I' M'}
    (hL : (L : Set M') = j '' (kink : Set E3) ∪ (L₀ : Set M')) :
    mk o' R A L = ((A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
      mk o' R A L₀ := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  obtain ⟨m, c, hc, hL₀⟩ := L₀.exists_bands
  have hL₀ : (L₀ : Set M') = bandSet c := hL₀
  have hd : Disjoint (range j) (bandSet c) := hL₀ ▸ hdisj
  obtain ⟨n₁, b₁, hb₁, h₁⟩ := kinkZero.exists_coe_eq_image_union hj hinj ho hc hd
  obtain ⟨n₂, b₂, hb₂, h₂⟩ := kinkInfty.exists_coe_eq_image_union hj hinj ho hc hd
  have ht : IsSkeinTriple o' L (⟨_, n₁, b₁, hb₁, h₁⟩ : FramedLink I' M') ⟨_, n₂, b₂, hb₂, h₂⟩ :=
    isSkeinTriple_kink.of_image_union hj hinj ho hc hd (hL₀ ▸ hL) rfl rfl
  rw [mk_skeinTriple _ R A ht,
    mk_image_kinkZero_union R A hj hinj ho hdisj (L := ⟨_, n₁, b₁, hb₁, h₁⟩) (by rw [hL₀]; rfl),
    mk_image_kinkInfty_union R A hj hinj ho hdisj (L := ⟨_, n₂, b₂, hb₂, h₂⟩) (by rw [hL₀]; rfl),
    smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  linear_combination
    (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * ((A⁻¹ : Rˣ) : R)) * h

/-- **A kink with the other strand on top beside a framed link.**  In the skein module of an
oriented 3-manifold, the class of a framed link together with a kink with the other strand on
top in a ball that the link does not meet is `A⁻³ (A² + A⁻²)` times the class of the link. -/
theorem mk_image_kinkMirror_union [T2Space M'] {L : FramedLink I' M'}
    (hL : (L : Set M') = j '' (kinkMirror : Set E3) ∪ (L₀ : Set M')) :
    mk o' R A L =
      (((A⁻¹ : Rˣ) : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) •
        mk o' R A L₀ := by
  have h : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := A.mul_inv
  obtain ⟨m, c, hc, hL₀⟩ := L₀.exists_bands
  have hL₀ : (L₀ : Set M') = bandSet c := hL₀
  have hd : Disjoint (range j) (bandSet c) := hL₀ ▸ hdisj
  obtain ⟨n₁, b₁, hb₁, h₁⟩ := kinkZero.exists_coe_eq_image_union hj hinj ho hc hd
  obtain ⟨n₂, b₂, hb₂, h₂⟩ := kinkInfty.exists_coe_eq_image_union hj hinj ho hc hd
  have ht : IsSkeinTriple o' L (⟨_, n₂, b₂, hb₂, h₂⟩ : FramedLink I' M') ⟨_, n₁, b₁, hb₁, h₁⟩ :=
    isSkeinTriple_kinkMirror.of_image_union hj hinj ho hc hd (hL₀ ▸ hL) rfl rfl
  rw [mk_skeinTriple _ R A ht,
    mk_image_kinkZero_union R A hj hinj ho hdisj (L := ⟨_, n₁, b₁, hb₁, h₁⟩) (by rw [hL₀]; rfl),
    mk_image_kinkInfty_union R A hj hinj ho hdisj (L := ⟨_, n₂, b₂, hb₂, h₂⟩) (by rw [hL₀]; rfl),
    smul_neg, ← sub_eq_neg_add, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  linear_combination
    (((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * (A : R)) * h

end Kink

end SkeinModule

/-! ### Singular kinks beside a decorated singular link of `ℝ³` -/

section Bracket

open Kink DecoratedSingularLink

variable {R : Type*} [CommRing R] (A : Rˣ) {j : E3 → E3} (hj : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ j)
  (hinj : Injective j)
  (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) j)
  {L₀ L : FramedLink 𝓘(ℝ, E3) E3} (hdisj : Disjoint (range j) (L₀ : Set E3))

include hj hinj ho hdisj

/-- The Kauffman bracket of a framed link of `ℝ³` with a kink beside it is `A³ (A² + A⁻²)`
times the Kauffman bracket of the link. -/
theorem FramedLink.bracket_image_kink_union
    (hL : (L : Set E3) = j '' (kink : Set E3) ∪ (L₀ : Set E3)) :
    (L.bracket A : R) =
      (A : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * L₀.bracket A := by
  have h := congrArg (SkeinModule.bracket A)
    (SkeinModule.mk_image_kink_union R A hj hinj ho hdisj hL)
  rwa [SkeinModule.bracket_mk, map_smul, SkeinModule.bracket_mk, smul_eq_mul] at h

/-- The Kauffman bracket of a framed link of `ℝ³` with a kink with the other strand on top
beside it is `A⁻³ (A² + A⁻²)` times the Kauffman bracket of the link. -/
theorem FramedLink.bracket_image_kinkMirror_union
    (hL : (L : Set E3) = j '' (kinkMirror : Set E3) ∪ (L₀ : Set E3)) :
    (L.bracket A : R) =
      ((A⁻¹ : Rˣ) : R) ^ 3 * ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) *
        L₀.bracket A := by
  have h := congrArg (SkeinModule.bracket A)
    (SkeinModule.mk_image_kinkMirror_union R A hj hinj ho hdisj hL)
  rwa [SkeinModule.bracket_mk, map_smul, SkeinModule.bracket_mk, smul_eq_mul] at h

omit hj hinj ho hdisj

/-- The Kauffman bracket at `A = 2` as a function on the isotopy classes of framed links of
`ℝ³`. -/
def bracketClass : LinkClass 𝓘(ℝ, E3) E3 → ℂ :=
  Quotient.lift (fun L : FramedLink 𝓘(ℝ, E3) E3 => (L.bracket (Units.mk0 (2 : ℂ) two_ne_zero) : ℂ))
    fun _ _ h => FramedLink.IsotopicB.bracket_eq _ h

/-- The Kauffman bracket of the class of a framed link. -/
theorem bracketClass_isotopyClass (L : FramedLink 𝓘(ℝ, E3) E3) :
    bracketClass L.isotopyClass = L.bracket (Units.mk0 (2 : ℂ) two_ne_zero) :=
  rfl

/-- **A singular kink beside a decorated singular link.**  Beside every decorated singular link
`K` of `ℝ³` with `n` double points a singular kink can be placed: there are a decorated singular
link `K'` with `n + 1` double points and a smooth injective orientation-preserving map `j` of
`ℝ³` into itself whose range meets no resolution of `K`, such that the first double point of
`K'` has a dot which counts the standard crossing positively, the other double points have
the dots of `K`, and the resolutions of `K'` are the resolutions of `K` together with the image
of the kink or of the kink with the other strand on top. -/
theorem exists_cons_singularKink {n : ℕ} (K : DecoratedSingularLink 𝓘(ℝ, E3) E3 n) :
    ∃ (K' : DecoratedSingularLink 𝓘(ℝ, E3) E3 (n + 1)) (j : E3 → E3),
      K'.dot 0 = true ∧ (∀ i, K'.dot i.succ = K.dot i) ∧
      ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ j ∧ Injective j ∧
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) j ∧
      (∀ ε, Disjoint (range j) (K.resolution ε : Set E3)) ∧
      (∀ ε : Fin n → Bool, (K'.resolution (Fin.cons true ε) : Set E3) =
        j '' (kink : Set E3) ∪ (K.resolution ε : Set E3)) ∧
      ∀ ε : Fin n → Bool, (K'.resolution (Fin.cons false ε) : Set E3) =
        j '' (kinkMirror : Set E3) ∪ (K.resolution ε : Set E3) := by
  have hC : IsCompact (⋃ i, K.ball i '' standardBall) :=
    isCompact_iUnion fun i =>
      (isCompact_centredCube (r := 3) (by norm_num)).image (K.isCoordinateBall i).1.continuous
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hC.ne_univ
  obtain ⟨j, h1, h2, h3, h4, h5⟩ := exists_contMDiff_injective_preserves_disjoint
    (Manifold.Orientation.euclidean 3) finrank_euclideanSpace_fin (K.resolution fun _ => true)
    (BoundarylessManifold.isInteriorPoint (x := x)) (hC.isClosed.isOpen_compl.mem_nhds hx)
  have hdisj : Disjoint (range j) (K.carrier ∪ ⋃ i, K.ball i '' standardBall) := by
    rw [disjoint_left]
    rintro y hy (hyK | hyC)
    · exact disjoint_left.1 h5 hy (Or.inl ⟨hyK, h4 hy⟩)
    · exact h4 hy hyC
  have hres : ∀ ε, Disjoint (range j) (K.resolution ε : Set E3) := fun ε =>
    hdisj.mono_right (resolutionSet_subset _ _ _)
  have hball : IsOrientedBall (Manifold.Orientation.euclidean 3) (singularKink.ball 0) :=
    isOrientedBall_cover
  refine ⟨singularKink.consImage hball h1 h2 h3 K hdisj, j, rfl, fun _ => rfl,
    h1, h2, h3, hres, fun ε => ?_, fun ε => ?_⟩
  · have h := coe_resolution_consImage singularKink hball h1 h2 h3 K hdisj (Fin.cons true ε)
    rwa [Fin.cons_zero, Fin.tail_cons, resolution_singularKink_true] at h
  · have h := coe_resolution_consImage singularKink hball h1 h2 h3 K hdisj (Fin.cons false ε)
    rwa [Fin.cons_zero, Fin.tail_cons, resolution_singularKink_false] at h

/-- A singular kink placed beside a decorated singular link of `ℝ³` multiplies the value of
the linear extension of the Kauffman bracket at `A = 2` by `34 - 17/32 = 1071/32`. -/
theorem exists_linearCombination_bracketClass_succ {n : ℕ}
    (K : DecoratedSingularLink 𝓘(ℝ, E3) E3 n) :
    ∃ K' : DecoratedSingularLink 𝓘(ℝ, E3) E3 (n + 1),
      Finsupp.linearCombination ℂ bracketClass K'.resolutionSum =
        1071 / 32 * Finsupp.linearCombination ℂ bracketClass K.resolutionSum := by
  obtain ⟨K', j, hd0, hds, hj, hinj, ho, hdisj, hp, hm⟩ := exists_cons_singularKink K
  refine ⟨K', ?_⟩
  have ht := linearCombination_resolutionSum_resolveAt_zero bracketClass K' K true 34 hds
    fun ε => by
      rw [bracketClass_isotopyClass, bracketClass_isotopyClass,
        FramedLink.bracket_image_kink_union _ hj hinj ho (hdisj ε) (hp ε)]
      norm_num
  have hf := linearCombination_resolutionSum_resolveAt_zero bracketClass K' K false (17 / 32) hds
    fun ε => by
      rw [bracketClass_isotopyClass, bracketClass_isotopyClass,
        FramedLink.bracket_image_kinkMirror_union _ hj hinj ho (hdisj ε) (hm ε)]
      norm_num
  rw [K'.resolutionSum_eq_resolveAt 0, hd0, if_pos rfl, one_smul, map_sub, ht, hf]
  ring

/-- **Singular links with `n` double points seen by the Kauffman bracket.**  For every `n`
there is a decorated singular link of `ℝ³` with `n` double points on whose element the linear
extension of the Kauffman bracket at `A = 2` takes the value `(1071 / 32) ^ n`: the link of `n`
singular kinks side by side. -/
theorem exists_linearCombination_bracketClass_eq_pow (n : ℕ) :
    ∃ K : DecoratedSingularLink 𝓘(ℝ, E3) E3 n,
      Finsupp.linearCombination ℂ bracketClass K.resolutionSum = (1071 / 32 : ℂ) ^ n := by
  induction n with
  | zero =>
    refine ⟨ofFramedLink ∅, ?_⟩
    rw [resolutionSum_ofFramedLink, Finsupp.linearCombination_single, one_smul,
      bracketClass_isotopyClass, FramedLink.bracket_empty, pow_zero]
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨K', hK'⟩ := exists_linearCombination_bracketClass_succ K
    exact ⟨K', by rw [hK', hK, pow_succ']⟩

/-- For every `n` there is a decorated singular link of `ℝ³` with `n` double points which does
not stand for zero. -/
theorem exists_resolutionSum_ne_zero (n : ℕ) :
    ∃ K : DecoratedSingularLink 𝓘(ℝ, E3) E3 n, K.resolutionSum ≠ 0 := by
  obtain ⟨K, hK⟩ := exists_linearCombination_bracketClass_eq_pow n
  refine ⟨K, fun h => ?_⟩
  rw [h, map_zero] at hK
  exact pow_ne_zero n (by norm_num) hK.symm

end Bracket

end Skein
