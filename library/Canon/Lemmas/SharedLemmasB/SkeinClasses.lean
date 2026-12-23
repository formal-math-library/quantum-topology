import Canon.Lemmas.Skein.AmbientIsotopyStages
import Canon.Topology.Knot.ColoredJones.KauffmanBracket

/-!
# The classes of framed links given by tubes

The class of a framed link in `Kauffman.laurentSkeinModule` depends only on its annuli up to ambient
isotopy, and the generators of the submodule of relations are relations between these classes.

## Main statements

* `SharedLemmasB.skeinClass_eq_of_isotopic`, `SharedLemmasB.skeinClass_eq_of_ribbon_eq`: framed links
  with the same class.
* `SharedLemmasB.skeinClass_of_union_unknot`, `SharedLemmasB.skeinClass_of_isFibredTriple`: the two
  skein relations.
-/

open Set Topology LaurentPolynomial unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]

omit [IsManifold J ∞ M] in
/-- An ambient isotopy of smooth subsets is an isotopy of framed links given by tubes around
them. -/
theorem isotopic_of_ambientIsotopic {T T' : FramedLink M}
    (h : Skein.AmbientIsotopic J T.ribbon T'.ribbon) : T.Isotopic T' := by
  obtain ⟨ψ, hψ, hψ0, -, hψ1⟩ := h.exists_diffeomorph_family
  have hc : Continuous fun p : I × M => ψ (p.1 : ℝ) p.2 :=
    hψ.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  refine ⟨⟨ψ 1, (ψ 1).continuous⟩, ⟨⟨⟨⟨fun p => ψ (p.1 : ℝ) p.2, hc⟩, fun x => ?_, fun x => rfl⟩,
    fun t => ⟨(ψ t).toHomeomorph, rfl⟩⟩⟩, hψ1⟩
  show ψ 0 x = x
  rw [hψ0]
  rfl

section Relations

variable [FiniteDimensional ℝ E] [SecondCountableTopology M] [Fact (Module.finrank ℝ E = 3)]

/-- Isotopic framed links have the same class in the skein module. -/
theorem skeinClass_eq_of_isotopic (o : ManifoldOrientation J M) {T T' : FramedLink M}
    (h : T.Isotopic T') : Kauffman.skeinClass M o T = Kauffman.skeinClass M o T' := by
  have e : (Quot.mk _ T : FramedLinkClass M) = Quot.mk _ T' := Quot.sound h
  simp only [Kauffman.skeinClass, e]

/-- Framed links with the same annuli have the same class in the skein module. -/
theorem skeinClass_eq_of_ribbon_eq (o : ManifoldOrientation J M) {T T' : FramedLink M}
    (h : T.ribbon = T'.ribbon) : Kauffman.skeinClass M o T = Kauffman.skeinClass M o T' := by
  refine skeinClass_eq_of_isotopic o (isotopic_of_ambientIsotopic (J := J) ?_)
  rw [h]
  exact Skein.AmbientIsotopic.refl _

/-- The relation of a trivial annulus in the skein module of framed links given by tubes. -/
theorem skeinClass_of_union_unknot (o : ManifoldOrientation J M) {T T' : FramedLink M}
    {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o) (hd : Disjoint (range β) T.ribbon)
    (h : T'.ribbon = T.ribbon ∪ β '' Kauffman.unknotRibbon) :
    Kauffman.skeinClass M o T' =
      -((LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) : ℤ[T;T⁻¹]) •
        Kauffman.skeinClass M o T) := by
  have hmem : (Finsupp.single (Quot.mk _ T') 1 + Finsupp.single (Quot.mk _ T)
      (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) : FramedLinkClass M →₀ ℤ[T;T⁻¹]) ∈
      Submodule.span ℤ[T;T⁻¹] (Kauffman.skeinRelations M o) :=
    Submodule.subset_span (Or.inr ⟨β, hβ, T, T', hd, h, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [Submodule.Quotient.mk_add, ← mul_one (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)),
    ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The relation of a crossing in the skein module of framed links given by tubes. -/
theorem skeinClass_of_isFibredTriple (o : ManifoldOrientation J M) {T T₀ T₁ : FramedLink M}
    {β : C(SkeinCube, M)} (hβ : β ∈ SkeinCube.orientedCharts o)
    (h₀ : T₀.ribbon \ range β = T.ribbon \ range β) (h₁ : T₁.ribbon \ range β = T.ribbon \ range β)
    (hT : β ⁻¹' T.ribbon = Kauffman.crossingRibbon)
    (hT₀ : β ⁻¹' T₀.ribbon = Kauffman.aSmoothingRibbon)
    (hT₁ : β ⁻¹' T₁.ribbon = Kauffman.bSmoothingRibbon) (hf : Kauffman.IsFibredTriple β T T₀ T₁) :
    Kauffman.skeinClass M o T = (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • Kauffman.skeinClass M o T₀ +
      (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) • Kauffman.skeinClass M o T₁ := by
  have hmem : (Finsupp.single (Quot.mk _ T) 1 - Finsupp.single (Quot.mk _ T₀)
      (LaurentPolynomial.T 1) - Finsupp.single (Quot.mk _ T₁) (LaurentPolynomial.T (-1)) :
        FramedLinkClass M →₀ ℤ[T;T⁻¹]) ∈
      Submodule.span ℤ[T;T⁻¹] (Kauffman.skeinRelations M o) :=
    Submodule.subset_span (Or.inl ⟨β, hβ, T, T₀, T₁, h₀, h₁, hT, hT₀, hT₁, hf, rfl⟩)
  have h0 := (Submodule.Quotient.mk_eq_zero _).2 hmem
  have e : ∀ (c : FramedLinkClass M) (r : ℤ[T;T⁻¹]), Finsupp.single c r = r • Finsupp.single c 1 :=
    fun c r => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e _ (LaurentPolynomial.T 1), e _ (LaurentPolynomial.T (-1)), Submodule.Quotient.mk_sub,
    Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, sub_sub,
    sub_eq_zero] at h0
  exact h0

end Relations

end SharedLemmasB
