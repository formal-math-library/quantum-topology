import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Recharting
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The interior as a manifold without boundary

The interior of a manifold with any model with corners is a manifold with charts in the model
vector space, and its inclusion is a local diffeomorphism and an open embedding.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

universe u₁ u₂ u₃

variable {E : Type u₁} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type u₂} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type u₃}
  [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

variable (I F) in
omit [FiniteDimensional ℝ E] in
/-- The interior of a manifold is the image of a manifold with charts in any space isomorphic to
the model vector space under an open embedding that is a local diffeomorphism. -/
theorem exists_interiorManifold_of_equiv [T2Space F] (L : E ≃L[ℝ] E') :
    ∃ (X : Type u₃) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ChartedSpace E' X)
      (_ : IsManifold 𝓘(ℝ, E') ∞ X) (ι : X → F),
      IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ ι ∧ IsOpenEmbedding ι ∧ range ι = I.interior F := by
  let U : TopologicalSpace.Opens F := ⟨I.interior F, I.isOpen_interior (n := ∞) (by simp)⟩
  have h : ∀ x : U, I.IsInteriorPoint x := fun x =>
    I.isInteriorPoint_iff_isInteriorPoint_val.2 x.2
  let φ : U ≃ₜ U := Homeomorph.refl _
  let : ChartedSpace E' U := rechartedSpace φ h L
  have : IsManifold 𝓘(ℝ, E') ∞ U := isManifold_rechartedSpace φ h L
  obtain ⟨hf, hg⟩ := contMDiff_rechartedSpace φ h L
  let D : Diffeomorph 𝓘(ℝ, E') I U U ∞ := ⟨φ.toEquiv, hf, hg⟩
  have hι : IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ fun x : U => (x : F) := fun x =>
    (D.isLocalDiffeomorph x).comp (K := I) (P := F) (U.isLocalDiffeomorph_val (φ x))
  exact ⟨U, inferInstance, inferInstance, inferInstance, inferInstance,
    fun x => (x : F), hι, U.2.isOpenEmbedding_subtypeVal, Subtype.range_coe⟩

variable (I F) in
omit [FiniteDimensional ℝ E] in
/-- The interior of a manifold is the image of a manifold with charts in the model vector space
under an open embedding that is a local diffeomorphism. -/
theorem exists_interiorManifold [T2Space F] :
    ∃ (X : Type u₃) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ChartedSpace E X)
      (_ : IsManifold 𝓘(ℝ, E) ∞ X) (ι : X → F),
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι ∧ IsOpenEmbedding ι ∧ range ι = I.interior F :=
  exists_interiorManifold_of_equiv I F (ContinuousLinearEquiv.refl ℝ E)

/-- The interior of an oriented manifold is the image, under an orientation preserving open
embedding that is a local diffeomorphism, of an oriented manifold with charts in any space
isomorphic to the model vector space. -/
theorem exists_interiorModel_of_equiv [T2Space F] [FiniteDimensional ℝ E'] (L : E ≃L[ℝ] E')
    (o : ManifoldOrientation I F) :
    ∃ (X : Type u₃) (_ : TopologicalSpace X) (_ : T2Space X) (_ : ChartedSpace E' X)
      (_ : IsManifold 𝓘(ℝ, E') ∞ X) (o₀ : ManifoldOrientation 𝓘(ℝ, E') X) (ι : X → F),
      IsLocalDiffeomorph 𝓘(ℝ, E') I ∞ ι ∧ IsOpenEmbedding ι ∧ range ι = I.interior F ∧
        IsOrientationPreserving o₀ o ι := by
  obtain ⟨X, _, _, _, _, ι, hι, he, hr⟩ := exists_interiorManifold_of_equiv I F L
  let o₀ : ManifoldOrientation 𝓘(ℝ, E') X := o.comap ι
    (hι.contMDiff.of_le (by simp)) fun x =>
      ((hι x).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, o₀, ι, hι, he, hr,
    o.isOrientationPreserving_comap _ _ _⟩

/-- The interior of an oriented manifold is the image, under an orientation preserving open
embedding that is a local diffeomorphism, of an oriented manifold with charts in the model vector
space. -/
theorem exists_interiorModel [T2Space F] [SecondCountableTopology F]
    (o : ManifoldOrientation I F) :
    ∃ (X : Type u₃) (_ : TopologicalSpace X) (_ : T2Space X) (_ : SecondCountableTopology X)
      (_ : ChartedSpace E X) (_ : IsManifold 𝓘(ℝ, E) ∞ X)
      (o₀ : ManifoldOrientation 𝓘(ℝ, E) X) (ι : X → F),
      IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι ∧ IsOpenEmbedding ι ∧ range ι = I.interior F ∧
        IsOrientationPreserving o₀ o ι := by
  obtain ⟨X, _, _, _, _, ι, hι, he, hr⟩ := exists_interiorManifold I F
  let o₀ : ManifoldOrientation 𝓘(ℝ, E) X := o.comap ι
    (hι.contMDiff.of_le (by simp)) fun x =>
      ((hι x).mfderivToContinuousLinearEquiv (by simp)).bijective
  exact ⟨X, inferInstance, inferInstance, he.toIsEmbedding.secondCountableTopology, inferInstance,
    inferInstance, o₀, ι, hι, he, hr, o.isOrientationPreserving_comap _ _ _⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A smooth function on an open set of the source of an injective local diffeomorphism is the
pull-back of one on the image. -/
theorem _root_.IsLocalDiffeomorph.exists_contMDiffOn_image {X : Type*} [TopologicalSpace X]
    [ChartedSpace E X] {ι : X → F} (hι : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι)
    (hinj : Function.Injective ι) {O : Set X} (hO : IsOpen O) {G : X → ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ G O) :
    ∃ G' : F → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ G' (ι '' O) ∧ G' ∘ ι = G := by
  refine ⟨Function.extend ι G 0, ?_, funext fun x => hinj.extend_apply _ _ x⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ((hι x).contMDiffAt_comp_iff_o.1 ?_).contMDiffWithinAt
  rw [show Function.extend ι G 0 ∘ ι = G from funext fun x => hinj.extend_apply _ _ x]
  exact (hG x hx).contMDiffAt (hO.mem_nhds hx)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- The differential of a pulled back function takes the values of that of the function, through
the isomorphism of tangent spaces. -/
theorem _root_.IsLocalDiffeomorph.mfderiv_comp_eq {X : Type*} [TopologicalSpace X]
    [ChartedSpace E X] {ι : X → F} (hι : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι) {G : F → ℝ} {x : X}
    (hG : MDifferentiableAt I 𝓘(ℝ, ℝ) G (ι x)) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (G ∘ ι) x v =
      mfderiv I 𝓘(ℝ, ℝ) G (ι x) (hι.mfderivToContinuousLinearEquiv (by simp) x v) := by
  rw [mfderiv_comp x hG (hι.mdifferentiable (by simp) x)]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- A map into a manifold is smooth when a local diffeomorphism and open embedding makes it
smooth. -/
theorem contMDiff_of_comp_isOpenEmbedding {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
    {ι : X → F} (hι : IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ ι) (he : IsOpenEmbedding ι)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]
    {f : P → X} (hf : ContMDiff J I ∞ (ι ∘ f)) : ContMDiff J 𝓘(ℝ, E) ∞ f := fun p =>
  (hι _).contMDiffAt_of_comp_o
    (he.isEmbedding.isInducing.continuous_iff.2 hf.continuous).continuousAt (hf p)

end Canon
