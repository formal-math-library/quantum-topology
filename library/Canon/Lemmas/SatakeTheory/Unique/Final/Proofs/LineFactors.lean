import Canon.Lemmas.SatakeTheory.Existence.OneLabelMap
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.LineClasses
import Canon.Lemmas.SatakeTheory.Unique.Proofs.CentralLocalSystem
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TwistClass
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Line bundles on the curve as factors of values

Let the values of a map of families on irreducible representations be those of a functor of one
label times line bundles on the curve, which multiply.  These line bundles come from a local system
of the centre, and the twist by any local system of the centre changes them in this way.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main definitions and results

* `SatakeTheory.HasLineFactors`: values that differ by line bundles on the curve.
* `SatakeTheory.hasLineFactors_of_crystals`: it is enough that they differ by connective crystals.
* `SatakeTheory.exists_crystalClass_twist`: line bundles that multiply are the factors of a twist.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

open LocalHecke

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) {BG : Prestack k}
  (R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG)))
  (G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X))
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- The values of a map on irreducible representations are those of a functor of one label times
line bundles on the curve, which multiply. -/
def HasLineFactors : Prop :=
  ∃ l : FDComod.{u, u} k A → (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ,
    (∀ U V W : FDComod.{u, u} k A, Simple U → Simple V → Simple W → ∀ f : U ⟶ V ⊗ W, f ≠ 0 →
      l U = l V * l W) ∧
    ∀ V : FDComod.{u, u} k A, Simple V → ∀ v, R.toFunctor.obj V = HomotopyCategory.mk v → ∀ hy,
      crystalClass hL (y := HomotopyCategory.mk (S.app _ v)) hy (alone _) =
        pullbackClass (kindCurve hL true) (l V).val.1 * G.valueClass hL V

variable {R G S} [ConnectedSpace (PrimeSpectrum A)]

include hH hA

/-- **Values that differ by connective crystals on the curve** differ by line bundles that
multiply. -/
theorem hasLineFactors_of_crystals (hA' : HopfAlgebra.IsReductive k A) (hG : G.IsFullyFaithful)
    {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
      indexFunctor (representationFamily.proj X BG)} {hk hP hQ}
    (hFG : ∀ V : FDComod.{u, u} k A, Simple V →
      ∃ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X),
        (R.map hT hk hP hQ).valueClass hL V =
          pullbackClass (kindCurve hL true) c * G.valueClass hL V)
    (hGF : ∀ V : FDComod.{u, u} k A, Simple V →
      ∃ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X), G.valueClass hL V =
        pullbackClass (kindCurve hL true) c * (R.map hT hk hP hQ).valueClass hL V)
    (hu : ∀ V W : FDComod.{u, u} k A, Simple V → Simple W →
      ∀ c ∈ Tori.connectiveClasses (LanglandsStatement.schemeDeRham X), G.valueClass hL W =
        pullbackClass (kindCurve hL true) c * G.valueClass hL V → c = 1) :
    HasLineFactors hL R G S := by
  have := hA'.isSemisimple_comod
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  obtain ⟨l, hl, hmul⟩ := OneLabelFunctor.exists_lineClasses hL hH hA hG (fun f _ => by
    obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k f
    exact ⟨⟨g, (cancel_mono f).1 (by rw [Category.assoc, hg, Category.id_comp])⟩⟩)
    (fun V hV => by
      obtain ⟨n, U, b, hU, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject V
      obtain _ | n := n
      · exact absurd (((IsZero.iff_id_eq_zero _).2
          (hb.isLimit.hom_ext fun j => j.as.elim0)).of_iso e) hV
      · exact ⟨U 0, b.ι 0 ≫ e.inv, hU 0, inferInstance⟩) _ hFG hGF hu
  have key (V : FDComod.{u, u} k A) :
      ∃ g : (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ,
        Simple V → g.val.1 = l V := by
    by_cases hV : Simple V
    · obtain ⟨h, ⟨d, hd, hd'⟩, -⟩ := hl V hV
      exact ⟨⟨⟨l V, h⟩, ⟨d, hd⟩, Subtype.ext hd', Subtype.ext ((mul_comm _ _).trans hd')⟩,
        fun _ => rfl⟩
    · exact ⟨1, fun h => absurd h hV⟩
  choose g hg using key
  refine ⟨g, fun U V W hU hV hW f hf => Units.ext (Subtype.ext ?_), fun V hV v hv hy => ?_⟩
  · exact (hg U hU).trans ((hmul U V W hU hV hW f hf).trans (congrArg₂ (· * ·) (hg V hV)
      (hg W hW)).symm)
  · have e {x y : TwistedHo k H X} (e : x = y) (hx hy) : crystalClass hL (y := x) hx (alone
        (FactorisationColour.whole 0 true)) = crystalClass hL (y := y) hy (alone _) := by
      subst e
      rfl
    exact (e (congrArg (mapHomotopyCategory ((truncation 2).map S)).obj hv) _ _).symm.trans
      ((hl V hV).2.2.trans (congrArg (pullbackClass (kindCurve hL true) · * _) (hg V hV).symm))

variable [Algebra.FiniteType k A] {Hz : Type u} [CommRing Hz] [HopfAlgebra k Hz] {i : A →ₐc[k] Hz}
  {hi : IsCentreInclusion i} {BZ : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {ηZ : classifyingPoints k Hz ⟶ BZ.obj}
  {m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}

/-- **Line bundles on the curve that multiply** are the factors of a twist by the centre. -/
theorem exists_crystalClass_twist (hA' : HopfAlgebra.IsReductive k A)
    (hη : IsClassifyingStack k A η) (hηZ : IsClassifyingStack k Hz ηZ)
    (hm : IsCentralAction η ηZ hi m)
    (l : FDComod.{u, u} k A → (Tori.connectiveClasses (LanglandsStatement.schemeDeRham X))ˣ)
    (hl : ∀ U V W : FDComod.{u, u} k A, Simple U → Simple V → Simple W →
      ∀ f : U ⟶ V ⊗ W, f ≠ 0 → l U = l V * l W) :
    ∃ τ : LanglandsStatement.schemeDeRham X ⟶ BZ,
      ∀ {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})},
        PreservesValuesAndColimits (representationFamily.proj X BG) (automorphicFamily.proj k H X)
          S → IsIdentityOnTuples S → ∀ V : FDComod.{u, u} k A, Simple V → ∀ v,
            IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v → ∀ hy hz,
              crystalClass hL (y := HomotopyCategory.mk
                ((representationFamily.twist X m τ ≫ S).app _ v)) hz (alone _) =
                  pullbackClass (kindCurve hL true) (l V).val.1 *
                    crystalClass hL (y := HomotopyCategory.mk (S.app _ v)) hy (alone _) := by
  obtain ⟨τ, hτ⟩ := exists_centralLocalSystem (X := X) hA' hη hηZ hm (fun V => (l V).val.1)
    (fun V _ => by
      obtain ⟨L, hL, hL'⟩ := (l V).val.2
      obtain ⟨M, hM, hM'⟩ := (l V).inv.2
      have h : (l V).val.1 * (l V).inv.1 = 1 := congrArg Subtype.val (l V).val_inv
      exact ⟨IsUnit.of_mul_eq_one _ h, L,
        isLineBundle_iff_sheafClass.2 ⟨hL, M, hM, hL' ▸ hM' ▸ h⟩, hL'⟩)
    fun U V W hU hV hW f hf => congrArg (fun c => c.val.1) (hl U V W hU hV hW f hf)
  obtain ⟨r, hr, -, -⟩ := exists_isRepresentationClass hη
  exact ⟨τ, fun hS hS' V hV v hv hy hz =>
    crystalClass_twist hL hH hA hη hS hS' (hr _) hv (hτ V hV _ (hr _)) hy hz⟩

end SatakeTheory

end
