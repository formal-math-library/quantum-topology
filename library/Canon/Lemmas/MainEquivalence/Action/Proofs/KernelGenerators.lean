import Canon.Lemmas.MainEquivalence.Action.KernelReduction
import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactCoefficients
import Canon.Lemmas.MainEquivalence.Action.Proofs.CompactGenerators

/-!
# What a Langlands functor kills, from generators

The left adjoints of the Langlands functors of compact half-twisted crystals take the structure
sheaf of the stack of local systems to these crystals.  So a localizing subcategory contains the
kernel of a Langlands functor `c` if it contains the parts in this kernel of the values of the left
adjoints at sheaves that generate.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.prop_of_generators`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Pretriangulated SSet Simplicial InfinityCat
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}

/-- **Reduction to generators**: a localizing subcategory contains what a Langlands functor `c`
kills if it contains the parts in the kernel of `c` of the values at generators of all left adjoints
of Langlands functors. -/
theorem prop_of_generators (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    (hS : IsSatakeMap P Pd η S) (hcoeff : IsCompactlyCorepresented coeff)
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    (Z : ObjectProperty (StableHomotopy (isStableCategory_halfTwisted L))) [Z.IsLocalizing.{u}]
    {Q : ObjectProperty (StableHomotopy (isStableCategory_qcoh (localSystems X BG)))}
    (hQ : ∀ M, Q.localizingClosure.{u} M)
    (h : ∀ (coeff₁ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k))
      (c₁ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG))
      (e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
        StableHomotopy (isStableCategory_halfTwisted L)) (_ : e ⊣ StableHomotopy.map _ _ c₁),
      IsCompactlyCorepresented coeff₁ → SSet.PreservesSmallColimits.{u} c₁ →
      HasLanglandsLaws η S coeff₁ c₁ → ∀ M, Q M → ∀ (B N : _) (f : B ⟶ e.obj M)
        (g : e.obj M ⟶ N) (d : N ⟶ B⟦(1 : ℤ)⟧), Triangle.mk f g d ∈ distTriang _ →
        (∀ Y, IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj Y) →
          ∀ a : B ⟶ Y, a = 0) →
        IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj N) → Z N)
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _) c).obj T)) : Z T := by
  have : Algebra.Smooth k Hd := hGd.1
  let hD := isStableCategory_halfTwisted L
  let hA := isStableCategory_qcoh (localSystems X BG)
  have hAc := (LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη).2.1
  have hDc := CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL
  have hD₁ : SSet.IsCocomplete.{u} (halfTwisted L : SSet.{u + 1}) := hDc.2.1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hD) hD₁
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hA) hAc.2.1
  have := CoarseFunctor.isRightAdjoint_map_of_hasLanglandsLaws hG hGd hη hS hcoeff hc' hc
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u} (hC := hD) (hD := hA) hc
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hD) (hD := hA) hD₁ hc
  obtain ⟨-, ι, G, hGc, hG₀⟩ := StableHomotopy.hasCompactGenerators (hC := hA) hAc
  obtain ⟨_, κ, K, hKc, hK₀⟩ := StableHomotopy.hasCompactGenerators (hC := hD) hDc
  choose coeff₁ c₁ e h₁ h₂ h₃ h₄ h₅ using fun i =>
    exists_hasLanglandsLaws_of_isCompact hG hGd hη hL hS (hKc i)
  have adj (i) := (h₄ i).some
  choose _ _ using fun i =>
    StableHomotopy.exists_isTriangulated_map.{u} (hC := hD) (hD := hA) (h₂ i)
  let _ (i) := (adj i).leftAdjointCommShift ℤ
  have _ (i) := (adj i).commShift_of_rightAdjoint ℤ
  have _ (i) := (adj i).isTriangulated_leftAdjoint
  have _ (i) (J : Type u) : PreservesColimitsOfShape (Discrete J) (e i) :=
    ((adj i).leftAdjoint_preservesColimits).1
  refine prop_of_kernel (Adjunction.ofIsRightAdjoint (StableHomotopy.map hD hA c)) Z hQ e
    (hoObj (structureSheaf (localSystems X BG))) (fun Y R hR hle => ?_) hGc hG₀
    (fun i => h _ _ _ (adj i) (h₁ i) (h₂ i) (h₃ i)) hT
  exact CompactLocalizing.prop_of_compact_generators R K (fun i n =>
    CompactLocalizing.finitelySupported_of_factorsFiniteSums ((factorsFiniteSums.{u} _).le_shift n _
      (hKc i))) (fun i => hle _ ⟨i, h₅ i⟩) hK₀ Y

end SatakeTheory.MainEquivalence

end
