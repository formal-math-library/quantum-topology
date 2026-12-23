import Canon.LanglandsStatement.Satake.Fusion

/-!
# Exactly one commutativity constraint is given by fusion

The commutativity constraint of fusion over the square of a curve is the exchange `v ⊗ w ↦ w ⊗ v` on
the tensor product of the cohomologies.  So it does not depend on the curve, and it is the plain
symmetry of the convolution.

## Main results

* `LanglandsStatement.deRhamCohomology_map_fusionConstraint`: the constraint on cohomology.
* `LanglandsStatement.isTorusFusion_iff_map_comp`: what is given by fusion, on cohomology.
* `LanglandsStatement.isTorusFusion_plainConvolutionSymmetric`: the plain symmetry.
* `StatementNotions.SatakeTorus.eq_of_isTorusFusion`: two constraints given by fusion are equal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite TopologicalSpace
open LanglandsStatement LanglandsSatake LanglandsSatake.Torus
open scoped Classical

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M]

section Curve

attribute [local instance] zariskiTopologyPoints

variable {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom]
  [IsSeparated X.hom] [ConnectedSpace X.left] {A B : TorusSatakeCat k M}

/-- Over two equal points of the curve the constraint is the isomorphism of the fusion products. -/
theorem LanglandsStatement.deRhamCohomology_map_fusionValue {V : Opens (PairPoint M X)}
    (s : (fusionProduct X A B).obj.obj (op ((Opens.map (exchangePoints M X)).obj V)))
    (y : (Opens.map (exchangePoints M X)).obj V) (hy : y.1.coordinate false = y.1.coordinate true) :
    (TorusSatakeCat.deRhamCohomology.map (fusionConstraint X A B).hom).hom
        (pairToConvolution A B (fusionValue s y)) =
      pairToConvolution B A
        (fusionValue ((fusionProductExchange X A B).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩) := by
  unfold fusionConstraint
  dsimp only
  generalize_proofs _ _ _ h
  exact h.choose_spec V s y hy

variable (X A B) in
/-- **The constraint of fusion is the exchange on cohomology.** -/
theorem LanglandsStatement.deRhamCohomology_map_fusionConstraint :
    (TorusSatakeCat.deRhamCohomology.map (fusionConstraint X A B).hom).hom ∘ₗ
      pairToConvolution A B = pairToConvolution B A ∘ₗ exchangeFactors A B := by
  obtain ⟨c, hc⟩ := exists_map_comp_pairToConvolution A B
  have h : fusionConstraint X A B = c := eq_of_map_eq_exchangeFactors X fun v y hy =>
    (deRhamCohomology_map_fusionValue (V := ⊤) ⟨_, filter_mem_fusionSections v _⟩ ⟨y, trivial⟩
      hy).trans ((congrArg (pairToConvolution B A) (fusionValue_exchange _ _)).trans
        (LinearMap.congr_fun hc _).symm)
  rw [h, hc]

end Curve

omit [IsAlgClosed k] [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- An isomorphism of convolutions is determined by its effect on `H^*(A) ⊗ H^*(B)`. -/
theorem LanglandsStatement.eq_of_map_comp_pairToConvolution {A B : TorusSatakeCat k M}
    {c c' : convolve A B ≅ convolve B A}
    (h : (TorusSatakeCat.deRhamCohomology.map c.hom).hom ∘ₗ pairToConvolution A B =
      (TorusSatakeCat.deRhamCohomology.map c'.hom).hom ∘ₗ pairToConvolution A B) : c = c' := by
  refine Iso.ext (deRhamCohomology_map_injective (ModuleCat.hom_ext (LinearMap.ext fun v => ?_)))
  obtain ⟨w, rfl⟩ := pairToConvolution_surjective A B v
  exact LinearMap.congr_fun h w

/-- An isomorphism which is the exchange on cohomology is the constraint of fusion. -/
theorem LanglandsStatement.eq_fusionConstraint (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom] [ConnectedSpace X.left]
    {A B : TorusSatakeCat k M} {c : convolve A B ≅ convolve B A}
    (hc : (TorusSatakeCat.deRhamCohomology.map c.hom).hom ∘ₗ pairToConvolution A B =
      pairToConvolution B A ∘ₗ exchangeFactors A B) : c = fusionConstraint X A B :=
  eq_of_map_comp_pairToConvolution (hc.trans (deRhamCohomology_map_fusionConstraint X A B).symm)

/-- **The isomorphisms given by fusion are those which exchange the factors on cohomology.** -/
theorem LanglandsStatement.isTorusFusion_iff_map_comp
    {c : ∀ A B : TorusSatakeCat k M, convolve A B ≅ convolve B A} :
    IsTorusFusion c ↔ ∀ A B : TorusSatakeCat k M,
      (TorusSatakeCat.deRhamCohomology.map (c A B).hom).hom ∘ₗ pairToConvolution A B =
        pairToConvolution B A ∘ₗ exchangeFactors A B :=
  ⟨fun h A B => (h A B).2, fun h A B => ⟨fun _ _ _ _ _ _ hf => ⟨_, hf.exchange, fun _ _ =>
    ⟨fun _ => rfl, fun _ => (LinearMap.congr_fun (h A B) _).symm⟩⟩, h A B⟩⟩

/-- **The plain symmetry of the convolution is given by fusion.** -/
theorem LanglandsStatement.isTorusFusion_plainConvolutionSymmetric (k : Type u) [Field k]
    [IsAlgClosed k] (M : Type u) [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M] :
    letI := convolutionMonoidal k M
    letI := plainConvolutionSymmetric k M
    IsTorusFusion (fun A B : TorusSatakeCat k M => β_ A B) :=
  isTorusFusion_iff_map_comp.2 fun A B => (pairToConvolution_comp_exchangeFactors A B).symm

/-- **Two constraints given by fusion are equal.** -/
theorem StatementNotions.SatakeTorus.eq_of_isTorusFusion
    {c c' : ∀ A B : TorusSatakeCat k M, convolve A B ≅ convolve B A} (hc : IsTorusFusion c)
    (hc' : IsTorusFusion c') (A B : TorusSatakeCat k M) : c A B = c' A B :=
  eq_of_map_comp_pairToConvolution ((hc A B).2.trans (hc' A B).2.symm)

end
