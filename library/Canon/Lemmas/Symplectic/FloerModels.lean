/-
Flat and zero-dimensional models of Kähler submanifolds and of their strips, for the tests of
Floer cohomology.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.HeegaardFloer.PointOrientation
import Canon.Lemmas.HeegaardFloer.StandardPath
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Models for Floer cohomology in Kähler submanifolds

* `EmbeddedKahler.Models.flatEmb d`: `ℂ^d` as a closed complex submanifold of Hermitian `ℂ^d`.
* The point `{0}` of `ℂ` as a Kähler submanifold of dimension zero: its strips, their operators,
  the squared phase and the degree of its one intersection point.
-/

open Set Manifold HeegaardFloer
open scoped ContDiff InnerProductSpace

noncomputable section

namespace EmbeddedKahler.Models

/-- `ℂ^d` in Hermitian `ℂ^d`. -/
def flatEmb (d : ℕ) : (Fin d → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm.toContinuousLinearMap.restrictScalars ℝ

theorem flatEmb_apply {d : ℕ} (v : Fin d → ℂ) (j : Fin d) : flatEmb d v j = v j := rfl

theorem mfderiv_flatEmb (d : ℕ) (p : Fin d → ℂ) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℂ (Fin d)) (flatEmb d) p = flatEmb d :=
  mfderiv_eq_fderiv.trans (flatEmb d).fderiv

theorem isSmoothEmbedding_flatEmb (d : ℕ) :
    IsSmoothEmbedding 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, EuclideanSpace ℂ (Fin d)) ∞ (flatEmb d) :=
  ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) (flatEmb d).contMDiff fun p => by
      rw [mfderiv_flatEmb]
      exact (EuclideanSpace.equiv (Fin d) ℂ).symm.injective,
    (EuclideanSpace.equiv (Fin d) ℂ).symm.toHomeomorph.isEmbedding⟩

theorem range_flatEmb (d : ℕ) : range (flatEmb d) = univ :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm.surjective.range_eq

theorem flatEmb_smul {d : ℕ} (c : ℂ) (v : Fin d → ℂ) : flatEmb d (c • v) = c • flatEmb d v :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm.map_smul c v

/-- The plane without the origin. -/
def punctured : TopologicalSpace.Opens (Fin 1 → ℂ) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- Its inclusion in Hermitian `ℂ`. -/
def puncturedEmb : punctured → EuclideanSpace ℂ (Fin 1) := fun p => flatEmb 1 p

/-- The inclusion of an open subset of `ℂ^1` has the identity as its differential. -/
theorem hasMFDerivAt_val (p : punctured) :
    HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (Subtype.val : punctured → Fin 1 → ℂ) p
      (ContinuousLinearMap.id ℝ (Fin 1 → ℂ)) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin p] with z hz
    exact (extChartAt 𝓘(ℝ, Fin 1 → ℂ) p).right_inv hz
  · exact (extChartAt 𝓘(ℝ, Fin 1 → ℂ) p).right_inv ((extChartAt 𝓘(ℝ, Fin 1 → ℂ) p).map_source
      (mem_extChartAt_source p))

theorem mfderiv_puncturedEmb (p : punctured) :
    mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 1)) puncturedEmb p = flatEmb 1 :=
  (((flatEmb 1).hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_val p)).mfderiv).trans
    (ContinuousLinearMap.comp_id _)

theorem isSmoothEmbedding_puncturedEmb :
    IsSmoothEmbedding 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, EuclideanSpace ℂ (Fin 1)) ∞ puncturedEmb :=
  ⟨Manifold.isImmersion_of_injective_mfderiv (by simp)
      ((flatEmb 1).contMDiff.comp contMDiff_subtype_val) fun p => by
      rw [mfderiv_puncturedEmb]
      exact (EuclideanSpace.equiv (Fin 1) ℂ).symm.injective,
    (EuclideanSpace.equiv (Fin 1) ℂ).symm.toHomeomorph.isEmbedding.comp
      Topology.IsEmbedding.subtypeVal⟩

theorem not_isClosed_range_puncturedEmb : ¬ IsClosed (range puncturedEmb) := by
  intro h
  have e : flatEmb 1 ⁻¹' range puncturedEmb = ({0}ᶜ : Set (Fin 1 → ℂ)) := by
    ext v
    refine ⟨?_, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    rintro ⟨⟨w, hw⟩, hwv⟩
    exact (EuclideanSpace.equiv (Fin 1) ℂ).symm.injective hwv ▸ hw
  have h0 := h.preimage (flatEmb 1).continuous
  rw [e] at h0
  have := closure_compl_singleton (x := (0 : Fin 1 → ℂ))
  rw [h0.closure_eq] at this
  exact absurd (this ▸ mem_univ (0 : Fin 1 → ℂ)) (fun h => h rfl)

/-! ### The point -/

/-- The space with one point, as a manifold of complex dimension zero. -/
abbrev Point : Type := Fin 0 → ℂ

/-- The point as the origin of `ℂ`. -/
def pointEmb : Point → ℂ := fun _ => 0

theorem range_pointEmb : range pointEmb = {0} := range_const

theorem isSmoothEmbedding_pointEmb :
    IsSmoothEmbedding 𝓘(ℝ, Point) 𝓘(ℝ, ℂ) ∞ pointEmb :=
  ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) contMDiff_const fun _ =>
      fun a b _ => Subsingleton.elim (α := Point) a b,
    Topology.IsEmbedding.of_subsingleton _⟩

/-- A subset of a point has the tangent space `⊥` in `ℂ`. -/
theorem tangent_singleton_zero : tangent ({0} : Set ℂ) 0 = ⊥ := by
  refine le_bot_iff.1 (Submodule.span_le.2 fun v hv => ?_)
  have h : tangentConeAt ℝ ({0} : Set ℂ) 0 ⊆ {0} := tangentConeAt_subset_zero fun hP => by
    obtain ⟨z, hz, hne⟩ := accPt_iff_nhds.1 hP univ Filter.univ_mem
    exact hne hz.2
  simpa using h hv

/-- The one strip over the point, with the zero frame. -/
def pointRep : StripRep 0 Point := (fun _ => 0, 0, 0, 0)

theorem operator_pointRep (J : EndomorphismPath 𝓘(ℝ, Point) Point) :
    pointRep.operator J = PointOrientation.nullOperator := Subsingleton.elim _ _

theorem isLinearization_pointRep (J : EndomorphismPath 𝓘(ℝ, Point) Point) :
    pointRep.IsLinearization J :=
  fun _ _ _ _ => Subsingleton.elim (α := Point) _ _

/-- Any class of disks over the point is that of its strip. -/
theorem isOver_pointRep {Tα Tβ : Set Point} {x y : Point} (hα : x ∈ Tα) (hβ : x ∈ Tβ)
    (φ : WhitneyClass Tα Tβ x y) : pointRep.IsOver φ := by
  induction φ using Quot.ind with
  | mk u =>
  have hv : ∀ (T : Set Point) (q : Point), x ∈ T → tangentVectors (d := 0) T q = univ :=
    fun T q hq => eq_univ_of_forall fun v => ⟨fun _ => q, contMDiff_const,
      by simpa [Subsingleton.elim q x] using hq, rfl, Subsingleton.elim _ _⟩
  have hi : ∀ A : Point →L[ℝ] Point, A '' realVectors 0 = univ := fun A =>
    eq_univ_of_forall fun v => ⟨0, fun k => k.elim0, Subsingleton.elim _ _⟩
  have he : ∀ (z : Point) σ, pointRep.HasEnd z σ := fun z σ =>
    ⟨0, 0, fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, contDiffOn_const,
      ⟨0, fun _ _ _ => by simp only [extChartAt_source, chartAt_self_eq]; exact mem_univ _⟩,
      PointOrientation.convergesAtEnd_subsingleton _ _ σ,
      PointOrientation.convergesAtEnd_subsingleton _ _ σ,
      PointOrientation.convergesAtEnd_subsingleton _ _ σ⟩
  refine ⟨⟨u.1, u.2, rfl, fun _ _ => Subsingleton.elim _ _⟩,
    fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_, ?_,
    fun t => ⟨by rw [hi, hv _ _ hα], by rw [hi, hv _ _ hβ]⟩, he _ _, he _ _⟩
  · exact contMDiffOn_const.congr fun a _ =>
      show _ = (⟨0, 0⟩ : TangentBundle 𝓘(ℝ, Point) Point) from
        Bundle.TotalSpace.ext (Subsingleton.elim _ _)
          (heq_of_eq (Subsingleton.elim (α := Point) _ _))
  · exact contDiffOn_const.congr fun a _ =>
      show _ = (0 : _ →L[ℝ] _) from Subsingleton.elim _ _

/-- The squared phase of the zero plane for the form with the value one is one. -/
theorem hasSquaredPhase_point_iff (z : Circle) :
    HasSquaredPhase (AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) (1 : ℂ)) (tangent ({0} : Set ℂ) 0) z ↔ z = 1 := by
  rw [tangent_singleton_zero]
  constructor
  · rintro ⟨b, -, h⟩
    exact Circle.ext (by simpa using h)
  · rintro rfl
    exact ⟨Module.Basis.empty _, one_ne_zero, by simp⟩

/-- On the point a degree is the difference of the gradings, the second less the first. -/
theorem hasMaslovDegree_point_iff (a b : ℝ) (k : ℤ) :
    HasMaslovDegree ({0} : Set ℂ) 0 ⊥ a ⊥ b k ↔ (k : ℝ) = b - a := by
  constructor
  · rintro ⟨d, e, α, he, hs, -, -, -, hk⟩
    obtain rfl : d = 0 := by
      by_contra hd
      have hj : e ⟨0, Nat.pos_of_ne_zero hd⟩ ∈
          (Submodule.span ℂ (range e)).restrictScalars ℝ :=
        Submodule.subset_span (mem_range_self _)
      rw [hs, tangent_singleton_zero, Submodule.mem_bot] at hj
      exact he.ne_zero _ hj
    simpa using hk
  · intro hk
    refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, ?_, fun j => j.elim0,
      ?_, ?_, by simpa using hk⟩
    · simp [tangent_singleton_zero]
    · simp
    · simp

end EmbeddedKahler.Models

end
