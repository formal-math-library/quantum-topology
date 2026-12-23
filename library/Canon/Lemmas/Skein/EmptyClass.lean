/-
The class of the empty link in a Kauffman bracket skein module.
-/
import Canon.Lemmas.Skein.EmptyLink
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Pictures

/-!
# The class of the empty link

Whether a framed link is empty does not change along an isotopy, the three links of a skein
triple are non-empty, and so is a link with a trivial component.  So when `A ^ 4 = -1`, the
value `-(A² + A⁻²)` of the trivial knot being then zero, the function which is `1` on the empty
link and `0` on every other framed link satisfies the skein relations, and induces a linear
functional on the skein module: the coefficient of the empty link.

## Main results

* `Skein.FramedLink.IsotopicB.coe_eq_empty_iff`: of two isotopic framed links, one has empty
  underlying set exactly when the other has.
* `Skein.IsSkeinTriple.nonempty`, `Skein.IsTrivialUnion.nonempty`.
* `Skein.SkeinModule.emptyIndicator o R A hA`: the functional, for `A ^ 4 = -1`.
* `Skein.SkeinModule.mk_empty_ne_zero`, `Skein.SkeinModule.mk_empty_notMem_span`: for
  `A ^ 4 = -1` and `R` nontrivial the class of the empty link is not zero, and is not a linear
  combination of classes of non-empty links.
* `Skein.IsOrientedBall.finrank_eq`: oriented coordinate balls exist only in dimension three.
* `Skein.SkeinModule.nonemptyIndicator o R A hE`, for a manifold of dimension other than three,
  where there are no skein relations: the functional which is `0` on the empty link and `1` on
  every other framed link; `Skein.SkeinModule.mk_notMem_span_mk_empty` follows.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace FramedLink

/-- Of two isotopic framed links, the underlying set of one is empty exactly when that of the
other is. -/
theorem IsotopicB.coe_eq_empty_iff [T2Space M] [IsManifold I ∞ M] {L L' : FramedLink I M}
    (h : L.IsotopicB L') :
    (L : Set M) = ∅ ↔ (L' : Set M) = ∅ := by
  rw [← FramedLink.eq_empty_iff, ← FramedLink.eq_empty_iff]
  exact h.eq_empty_iff

end FramedLink

variable [IsManifold I ∞ M]

/-- The three framed links of a skein triple are non-empty. -/
theorem IsSkeinTriple.nonempty {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    (Lp : Set M).Nonempty ∧ (L0 : Set M).Nonempty ∧ (Li : Set M).Nonempty := by
  obtain ⟨φ, -, -, hp, h0, hi, -, -⟩ := h
  have one : |(1 : ℝ)| = 1 := abs_one
  have mone : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hs : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · have : φ (overStrip (0, 0)) ∈ φ '' (crossingTangle ∩ standardBall) := by
      refine mem_image_of_mem φ ?_
      rw [crossingTangle_inter_standardBall]
      exact Or.inl ⟨(0, 0), ⟨⟨by norm_num, by norm_num⟩, hs⟩, rfl⟩
    rw [← hp] at this
    exact ⟨_, this.1⟩
  · have : φ (overStrip (3 * (-1), 0)) ∈ φ '' (zeroSmoothing ∩ standardBall) := by
      refine mem_image_of_mem φ ?_
      rw [zeroSmoothing_inter_standardBall]
      exact Or.inl (overStrip_mem_smoothingArc mone one hs)
    rw [← h0] at this
    exact ⟨_, this.1⟩
  · have : φ (overStrip (3 * 1, 0)) ∈ φ '' (inftySmoothing ∩ standardBall) := by
      refine mem_image_of_mem φ ?_
      rw [inftySmoothing_inter_standardBall]
      exact Or.inl (overStrip_mem_smoothingArc one one hs)
    rw [← hi] at this
    exact ⟨_, this.1⟩

/-- A framed link with a trivial component is non-empty. -/
theorem IsTrivialUnion.nonempty {o : Manifold.Orientation I M} {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') : (L' : Set M).Nonempty := by
  obtain ⟨φ, -, -, hL'⟩ := h
  rw [hL']
  refine ⟨φ (polarParam (1, 0)), Or.inr (mem_image_of_mem φ ?_)⟩
  rw [standardAnnulus_eq_image]
  exact ⟨(1, 0), ⟨⟨le_refl 1, one_le_two⟩, ⟨neg_nonpos.2 Real.pi_pos.le, Real.pi_pos.le⟩⟩, rfl⟩

namespace SkeinModule

variable (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ)

/-- If `A ^ 4 = -1` then `A² + A⁻² = 0`: the trivial knot has value zero. -/
theorem sq_add_inv_sq_eq_zero {R : Type*} [CommRing R] {A : Rˣ} (hA : (A : R) ^ 4 = -1) :
    (A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R) = 0 := by
  have h1 : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by simp
  linear_combination (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) * hA +
    (-((A : R) * (A : R)) * (1 + (A : R) * ((A⁻¹ : Rˣ) : R))) * h1

/-- The coefficient of the empty link, for `A ^ 4 = -1`: the linear functional on the skein
module which is `1` on the class of the empty link and `0` on the class of every non-empty
framed link. -/
def emptyIndicator [T2Space M] (hA : (A : R) ^ 4 = -1) : SkeinModule o R A →ₗ[R] R :=
  lift o R A (fun L => if (L : Set M) = ∅ then (1 : R) else 0)
    (fun L L' h => by
      simp only [h.coe_eq_empty_iff])
    (fun Lp L0 Li h => by
      obtain ⟨hp, h0, hi⟩ := h.nonempty
      simp [hp.ne_empty, h0.ne_empty, hi.ne_empty])
    (fun L L' h => by
      simp [h.nonempty.ne_empty, sq_add_inv_sq_eq_zero hA])

/-- The value of the coefficient of the empty link on the class of a framed link. -/
theorem emptyIndicator_mk [T2Space M] (hA : (A : R) ^ 4 = -1) (L : FramedLink I M) :
    emptyIndicator o R A hA (mk o R A L) = if (L : Set M) = ∅ then 1 else 0 :=
  lift_mk o R A _ _ _ _ L

/-- The coefficient of the empty link is `1` on the class of the empty link. -/
theorem emptyIndicator_mk_empty [T2Space M] (hA : (A : R) ^ 4 = -1) :
    emptyIndicator o R A hA (mk o R A ∅) = 1 := by
  rw [emptyIndicator_mk, if_pos FramedLink.coe_empty]

/-- The coefficient of the empty link is `0` on the class of a non-empty framed link. -/
theorem emptyIndicator_mk_of_nonempty [T2Space M] (hA : (A : R) ^ 4 = -1) {L : FramedLink I M}
    (hL : (L : Set M).Nonempty) : emptyIndicator o R A hA (mk o R A L) = 0 := by
  rw [emptyIndicator_mk, if_neg hL.ne_empty]

/-- For `A ^ 4 = -1` over a nontrivial ring the class of the empty link is not zero. -/
theorem mk_empty_ne_zero [T2Space M] [Nontrivial R] (hA : (A : R) ^ 4 = -1) : mk o R A ∅ ≠ 0 := by
  intro h
  have := emptyIndicator_mk_empty o R A hA
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- For `A ^ 4 = -1` over a nontrivial ring the class of the empty link is not a linear
combination of classes of non-empty framed links. -/
theorem mk_empty_notMem_span [T2Space M] [Nontrivial R] (hA : (A : R) ^ 4 = -1) :
    mk o R A ∅ ∉ Submodule.span R (mk o R A '' {L : FramedLink I M | (L : Set M).Nonempty}) := by
  intro h
  have hle : Submodule.span R (mk o R A '' {L : FramedLink I M | (L : Set M).Nonempty}) ≤
      LinearMap.ker (emptyIndicator o R A hA) := by
    rw [Submodule.span_le]
    rintro _ ⟨L, hL, rfl⟩
    exact emptyIndicator_mk_of_nonempty o R A hA hL
  have := hle h
  rw [LinearMap.mem_ker, emptyIndicator_mk_empty] at this
  exact one_ne_zero this

/-! ### Manifolds of dimension other than three -/

/-- An oriented coordinate ball exists only in a manifold of dimension three. -/
theorem _root_.Skein.IsOrientedBall.finrank_eq {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (h : IsOrientedBall o φ) : Module.finrank ℝ E = 3 := by
  obtain ⟨B, -⟩ := h.2.1 0
  have h4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Module.finrank ℝ E := B.finrank_eq
  rw [← h4, finrank_euclideanSpace_fin]

/-- In a manifold whose dimension is not three there are no skein triples and no trivial framed
knots, so every function of framed links that is constant on isotopy classes induces a linear
functional on the skein module.  This is the functional which is `0` on the class of the empty
link and `1` on the class of every non-empty framed link. -/
def nonemptyIndicator [T2Space M] (hE : Module.finrank ℝ E ≠ 3) : SkeinModule o R A →ₗ[R] R :=
  lift o R A (fun L => if (L : Set M) = ∅ then (0 : R) else 1)
    (fun L L' h => by
      simp only [h.coe_eq_empty_iff])
    (fun Lp L0 Li h => by
      obtain ⟨φ, hφ, -⟩ := h
      exact absurd hφ.finrank_eq hE)
    (fun L L' h => by
      obtain ⟨φ, hφ, -⟩ := h
      exact absurd hφ.finrank_eq hE)

/-- The value of `Skein.SkeinModule.nonemptyIndicator` on the class of a framed link. -/
theorem nonemptyIndicator_mk [T2Space M] (hE : Module.finrank ℝ E ≠ 3) (L : FramedLink I M) :
    nonemptyIndicator o R A hE (mk o R A L) = if (L : Set M) = ∅ then 0 else 1 :=
  lift_mk o R A _ _ _ _ L

/-- In a manifold whose dimension is not three, over a nontrivial ring, the class of a non-empty
framed link is not a multiple of the class of the empty link. -/
theorem mk_notMem_span_mk_empty [T2Space M] [Nontrivial R] (hE : Module.finrank ℝ E ≠ 3)
    {L : FramedLink I M} (hL : (L : Set M).Nonempty) :
    mk o R A L ∉ Submodule.span R {mk o R A ∅} := by
  intro h
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
  have h1 := congrArg (nonemptyIndicator o R A hE) hr
  rw [map_smul, nonemptyIndicator_mk, nonemptyIndicator_mk, if_pos FramedLink.coe_empty,
    if_neg hL.ne_empty, smul_zero] at h1
  exact zero_ne_one h1

end SkeinModule

end Skein
