/-
The bridge from the Kauffman bracket skein algebra of a thickened surface to the skein algebra
of tangles.
-/
import Canon.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleAlgebra
import Canon.Lemmas.Skein.TangleDisjointSum
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.Bridge.Obj
import Canon.Lemmas.Skein.Bridge.Rel

/-!
# The bridge map

The Kauffman bracket skein module of the thickened surface `S × ℝ` is the quotient of the free
module on the isotopy classes of framed links by the skein relation, drawn with flat bands in a
coordinate ball, and the relation of the trivial framed knot.  The skein module of tangles is
the quotient of the free module on the isotopy classes of stated boundary tangles by the skein
relation drawn with upright ribbons and the relation of the trivial loop.  A framed link is a
stated boundary tangle without ends (`Skein.RibbonCurl.ofLink`), and a flat skein triple of
framed links satisfies the skein relation of ribbons
(`Skein.IsSkeinTriple.tangleSkein_mk_ofLink`).  Hence the class of a framed link in the skein
module of tangles depends only on its class in the Kauffman bracket skein module, and the map
so defined is an algebra map for the two stacking products.

## Main statements

* `Skein.exists_algHom_skeinModule_tangleSkein`: the bridge map, for any end locus and labels.
* `Skein.exists_algHom_skeinModule_coarseStatedSkein`: for a surface without boundary the
  bridge map to the skein algebra of stated tangles is surjective, and it sends the class of a
  framed link to the class of the stated tangle with the same points.
* `Skein.FramedLink.exists_statedSurfaceTangle`: a framed link is a stated tangle.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

open RibbonCurl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

variable (X : Set S) (L : Type*)

/-- The union of a framed link with a trivial framed knot gives the union of its tangle with a
trivial loop: the two pictures are the same. -/
theorem IsTrivialUnion.isTrivialLoopUnion_ofLink {o : Manifold.Orientation I S}
    {K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (h : IsTrivialUnion (thickenedOrientation o) K K') :
    StatedTangle.IsTrivialLoopUnion o (ofLink X L K) (ofLink X L K') := by
  obtain ⟨φ, hφ, hd, hu⟩ := h
  exact ⟨φ, hφ, hd, hu, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The tangle of a stack of framed links is the stack of their tangles. -/
theorem RibbonCurl.ofLink_stack (K₁ K₂ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ofLink X L (K₁.stack K₂) = (ofLink X L K₁).stack (ofLink X L K₂) := by
  refine Subtype.ext (Prod.ext rfl (funext fun l => ?_))
  show (∅ : Set (S × ℝ)) = Prod.map id Height.up '' ∅ ∪ Prod.map id Height.down '' ∅
  rw [image_empty, image_empty, union_empty]

omit [FiniteDimensional ℝ E] in
/-- The tangle of the empty framed link is the empty tangle. -/
theorem RibbonCurl.ofLink_empty [T2Space S] :
    ofLink X L (∅ : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) = StatedTangle.empty I X L :=
  Subtype.ext rfl

/-- **The bridge map.**  For a surface, every end locus and every type of labels there is an
algebra map from the Kauffman bracket skein algebra of the thickened surface to the skein
algebra of tangles which sends the class of a framed link to the class of its tangle. -/
theorem exists_algHom_skeinModule_tangleSkein [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ B : SkeinModule (thickenedOrientation o) R A →ₐ[R] TangleSkein o X L R A,
      ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
        B (SkeinModule.mk (thickenedOrientation o) R A K) =
          TangleSkein.mk o X L R A (ofLink X L K) := by
  let f : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) → TangleSkein o X L R A := fun K =>
    TangleSkein.mk o X L R A (ofLink X L K)
  have hiso : ∀ K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), K.IsotopicB K' → f K = f K' :=
    fun K K' h => congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q (1 : R)))
      (class_ofLink_eq X L h)
  have hskein : ∀ Lp L0 Li : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      IsSkeinTriple (thickenedOrientation o) Lp L0 Li →
      f Lp = (A : R) • f L0 + ((A⁻¹ : Rˣ) : R) • f Li :=
    fun Lp L0 Li h => h.tangleSkein_mk_ofLink hE X L R A
  have htriv : ∀ K K' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      IsTrivialUnion (thickenedOrientation o) K K' →
      f K' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • f K) :=
    fun K K' h => TangleSkein.mk_of_isTrivialLoopUnion o X L R A (h.isTrivialLoopUnion_ofLink X L)
  let B₀ : SkeinModule (thickenedOrientation o) R A →ₗ[R] TangleSkein o X L R A :=
    SkeinModule.lift (thickenedOrientation o) R A f hiso hskein htriv
  have hB₀ : ∀ K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (S × ℝ),
      B₀ (SkeinModule.mk (thickenedOrientation o) R A K) =
        TangleSkein.mk o X L R A (ofLink X L K) :=
    fun K => SkeinModule.lift_mk (thickenedOrientation o) R A f hiso hskein htriv K
  have hone : B₀ 1 = 1 := by
    rw [SkeinAlgebra.one_def, hB₀, ofLink_empty, TangleSkein.one_def]
  have hmul : ∀ x y, B₀ (x * y) = B₀ x * B₀ y := by
    intro x y
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun x => B₀ (x * y) = B₀ x * B₀ y) x (fun L₁ => ?_)
      (fun x x' hx hx' => by rw [add_mul, map_add, hx, hx', map_add, add_mul])
      (fun r x hx => by rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc])
    refine SkeinModule.induction_on (thickenedOrientation o) R A
      (p := fun y => B₀ (SkeinModule.mk (thickenedOrientation o) R A L₁ * y) =
        B₀ (SkeinModule.mk (thickenedOrientation o) R A L₁) * B₀ y) y (fun L₂ => ?_)
      (fun y y' hy hy' => by rw [mul_add, map_add, hy, hy', map_add, mul_add])
      (fun r y hy => by rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm])
    rw [SkeinAlgebra.mk_mul_mk, hB₀, hB₀, hB₀, ofLink_stack, TangleSkein.mk_mul_mk]
  exact ⟨AlgHom.ofLinearMap B₀ hone hmul, hB₀⟩

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- Without boundary a framed link of the thickened
surface is a stated tangle. -/
theorem FramedLink.exists_statedSurfaceTangle
    (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ∃ K : StatedSurfaceTangle (𝓡∂ 2) S, K.1.1 = (L : Set (S × ℝ)) :=
  ⟨ofLink _ _ L, rfl⟩

/-- **The bridge map.**  Without boundary there is a surjective algebra map from
the Kauffman bracket skein algebra of the thickened surface to the skein algebra of stated
tangles which sends the class of a framed link to the class of the stated tangle with the same
points. -/
theorem exists_algHom_skeinModule_coarseStatedSkein [T2Space S]
    [BoundarylessManifold (𝓡∂ 2) S] (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ B : SkeinModule (thickenedOrientation o) R A →ₐ[R] CoarseStatedSkein o R A,
      Function.Surjective B ∧
      ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (K : StatedSurfaceTangle (𝓡∂ 2) S),
        K.1.1 = (L : Set (S × ℝ)) →
          B (SkeinModule.mk (thickenedOrientation o) R A L) = CoarseStatedSkein.mk o R A K := by
  obtain ⟨B, hB⟩ := exists_algHom_skeinModule_tangleSkein ((𝓡∂ 2).boundary S) ℤˣ
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) o R A
  have hK : ∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (K : StatedSurfaceTangle (𝓡∂ 2) S), K.1.1 = (L : Set (S × ℝ)) →
      B (SkeinModule.mk (thickenedOrientation o) R A L) = CoarseStatedSkein.mk o R A K := by
    intro L K hKL
    obtain ⟨K₀, rfl⟩ := StatedTangle.exists_ofLink_eq ℤˣ K
    rw [hB, FramedLink.ext (hKL : (K₀ : Set (S × ℝ)) = L).symm]
  refine ⟨B, ?_, hK⟩
  have hsurj : LinearMap.range B.toLinearMap = ⊤ := by
    rw [eq_top_iff, ← TangleSkein.span_range_mk o ((𝓡∂ 2).boundary S) ℤˣ R A, Submodule.span_le]
    rintro _ ⟨K, rfl⟩
    obtain ⟨K₀, rfl⟩ := StatedTangle.exists_ofLink_eq ℤˣ K
    exact ⟨SkeinModule.mk (thickenedOrientation o) R A K₀, hB K₀⟩
  exact LinearMap.range_eq_top.1 hsurj

end Surface

end Skein
