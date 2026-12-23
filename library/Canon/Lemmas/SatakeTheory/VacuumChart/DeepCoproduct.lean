import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Bun
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Generators
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.Lemmas.SatakeTheory.VacuumChart.ConnectedBundles
import Canon.Lemmas.SatakeTheory.VacuumChart.DeepBundle
import Canon.Lemmas.SatakeTheory.VacuumChart.DeepConnected
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The coproduct of a deep family with itself

The coproduct of a deep family with itself, as a chart of the gerbe of square roots of a line, is
smooth. The diagonal and its product with minus one meet all components of the inverse image of the
zero section.

## Main result

* `SatakeTheory.CoarseFunctor.DeepFamily.exists_coproduct`
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry
open HopfAlgebra (PointDerivation adjointCoact BorelTorus IsReductive)
open LanglandsStatement DerivedGeometry.ClassicalPrestack ClassicalLanglands
open ClassicalLanglands.Picard (TwoChartCover)

universe u

namespace SatakeTheory.CoarseFunctor

/-- A radical ideal generates a radical ideal of a smooth algebra. -/
private theorem isRadical_map_of_smooth {A B : Type u} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : f.Smooth) {I : Ideal A} (hI : I.IsRadical) : (I.map f).IsRadical := by
  algebraize [f]
  rw [Ideal.isRadical_iff_quotient_reduced] at hI ⊢
  have := isReduced_of_smooth (A ⧸ I) ((A ⧸ I) ⊗[A] B)
  exact isReduced_of_injective _ (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).injective

open MvPolynomial in
/-- The variables generate a prime ideal. -/
private theorem isPrime_idealOfVars (σ R : Type*) [CommRing R] [IsDomain R] :
    (idealOfVars σ R).IsPrime := by
  have h : RingHom.ker (constantCoeff : MvPolynomial σ R →+* R) = idealOfVars σ R :=
    Ideal.ext fun p ↦ by
      have h₁ := mem_pow_idealOfVars_iff' 1 p
      rw [pow_one] at h₁
      simp [h₁, constantCoeff_eq, Finsupp.degree_eq_zero_iff]
  exact h ▸ RingHom.ker_isPrime _

section Gerbe

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}

/-- A coproduct of a smooth chart of the gerbe with itself is smooth. -/
private theorem smooth_of_coproduct {a c : (squareRootGerbe L).obj}
    (ha : (squareRootGerbe L).HasInfinitesimalLifting a)
    [Algebra.Smooth k ((squareRootGerbe L).p.obj a)] {m n : a ⟶ c}
    (hc : ∀ {y : (squareRootGerbe L).obj} (f g : a ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth ∧
      Algebra.Smooth k ((squareRootGerbe L).p.obj c) := by
  obtain ⟨c', m', n', hc', hn', hs⟩ := exists_smooth_coproduct_squareRootGerbe_bunStack L ha a
  obtain ⟨u, ⟨hm, hn⟩, -⟩ := hc m' n'
  obtain ⟨v, ⟨hm₁, hn₁⟩, -⟩ := hc' m n
  let e : c' ≅ c :=
    ⟨v, u, (hc' m' n').unique ⟨by rw [reassoc_of% hm₁, hm], by rw [reassoc_of% hn₁, hn]⟩
      ⟨Category.comp_id _, Category.comp_id _⟩, (hc m n).unique
        ⟨by rw [reassoc_of% hm, hm₁], by rw [reassoc_of% hn, hn₁]⟩
          ⟨Category.comp_id _, Category.comp_id _⟩⟩
  let ε := CommAlgCat.algEquivOfIso ((squareRootGerbe L).p.mapIso e)
  refine ⟨?_, .of_equiv ε⟩
  rw [← hn₁, Functor.map_comp]
  exact hn'.comp (.of_bijective ε.bijective)

/-- The coproduct of a smooth chart of the gerbe with itself, if the chart of the stack of bundles
below is connected along a closed subset. -/
private theorem exists_coproduct_of_isConnectedAlong
    {w : (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).obj} {l : L.module w}
    {hl : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj w) {l} = ⊤}
    (ha : (squareRootGerbe L).HasInfinitesimalLifting (SquareRootPoint.ofGenerator w l hl))
    (hs : Algebra.Smooth k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj w))
    {I : Ideal ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj w)} (hI : I.IsRadical)
    (h : IsConnectedAlong w I) :
    ∃ (c : SquareRootPoint L) (m n : SquareRootPoint.ofGenerator w l hl ⟶ c),
      (∀ {y : SquareRootPoint L} (f g : SquareRootPoint.ofGenerator w l hl ⟶ y), ∃! t : c ⟶ y,
        m ≫ t = f ∧ n ≫ t = g) ∧ Algebra.Smooth k ((squareRootGerbe L).p.obj c) ∧
      ((squareRootGerbe L).p.map m).hom.toRingHom.Smooth ∧
      ((squareRootGerbe L).p.map n).hom.toRingHom.Smooth ∧
      (I.map ((squareRootGerbe L).p.map m).hom).IsRadical ∧
      ∀ q ∈ (I.map ((squareRootGerbe L).p.map m).hom).minimalPrimes,
        ∃ e : c ⟶ SquareRootPoint.ofGenerator w l hl, m ≫ e = 𝟙 _ ∧
          (n ≫ e = 𝟙 _ ∨ n ≫ e = (gerbeNeg L).hom.app (SquareRootPoint.ofGenerator w l hl)) ∧
            q.map ((squareRootGerbe L).p.map e).hom ≠ ⊤ := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  obtain ⟨c₀, m₀, n₀, h₀, hft⟩ := BunPoint.exists_coproduct w w
  have : Algebra.FiniteType k w.algebra :=
    (inferInstance : Algebra.FiniteType k ((bunStack X _).p.obj w))
  have : Algebra.FiniteType k ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj c₀) :=
    BunPoint.finiteType_of_productMap hft
  obtain ⟨e₀, ⟨hm, hn⟩, -⟩ := h₀ (𝟙 _) (𝟙 _)
  obtain ⟨c, m, n, hc, hq⟩ := SquareRootPoint.exists_coproduct_sup_ker_ne_top hl
    (fun f g ↦ h₀ f g) hm hn (I := I) fun q hq ↦ h.ker_sup_ne_top (m := n₀) (n := m₀)
      (fun f g ↦ let ⟨t, ht, hu⟩ := h₀ g f; ⟨t, ht.symm, fun s hs ↦ hu s hs.symm⟩) hn hm hq
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (SquareRootPoint.ofGenerator w l hl)) := hs
  obtain ⟨h₁, h₂⟩ := smooth_of_coproduct ha (m := m) (n := n) hc
  obtain ⟨h₃, -⟩ := smooth_of_coproduct ha (m := n) (n := m) fun f g ↦
    let ⟨t, ht, hu⟩ := hc g f; ⟨t, ht.symm, fun s hs ↦ hu s hs.symm⟩
  refine ⟨c, m, n, hc, h₂, h₃, h₁, isRadical_map_of_smooth h₃ hI, fun q hq' ↦ ?_⟩
  obtain ⟨e, he, he', hqe⟩ := hq q hq'
  have h₄ : (squareRootGerbe L).p.map m ≫ (squareRootGerbe L).p.map e = 𝟙 _ :=
    ((squareRootGerbe L).p.map_comp m e).symm.trans
      ((congrArg (squareRootGerbe L).p.map he).trans ((squareRootGerbe L).p.map_id _))
  refine ⟨e, he, he', fun h ↦ hqe ?_⟩
  have h₅ := Ideal.comap_map_of_surjective ((squareRootGerbe L).p.map e).hom
    (fun x ↦ ⟨((squareRootGerbe L).p.map m).hom x, congrArg (fun f ↦ f.hom x) h₄⟩) q
  rw [h, Ideal.comap_top] at h₅
  exact h₅.symm

end Gerbe

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [IsAddTorsionFree Λ]
  (hG : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {C : TwoChartCover X.hom} {P : BorelTorus k H Λ} {n : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {d : Fin n → Fin n → H}
  {hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j} (D : DeepFamily C.toTwoChartCurve P hd)
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))} {l : L.module D.bundle}
  (hl : Submodule.span ((bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).p.obj D.bundle) {l} = ⊤)

include hG in
/-- **The coproduct of a deep family with itself**: the diagonal and its product with minus one meet
all components of the inverse image of the zero section. -/
theorem DeepFamily.exists_coproduct :
    let Y := squareRootGerbe L
    let a : Y.obj := SquareRootPoint.ofGenerator D.bundle l hl
    let I : Ideal (Y.p.obj a) := Ideal.span (Set.range (.X : _ → MvPolynomial (Fin D.rank) D.Base))
    ∃ (c : Y.obj) (m n : a ⟶ c), (∀ {y : Y.obj} (f g : a ⟶ y), ∃! t : c ⟶ y,
      m ≫ t = f ∧ n ≫ t = g) ∧ Algebra.Smooth k (Y.p.obj c) ∧
      (Y.p.map m).hom.toRingHom.Smooth ∧ (Y.p.map n).hom.toRingHom.Smooth ∧
      (I.map (Y.p.map m).hom).IsRadical ∧ ∀ q ∈ (I.map (Y.p.map m).hom).minimalPrimes,
        ∃ e : c ⟶ a, m ≫ e = 𝟙 a ∧ (n ≫ e = 𝟙 a ∨ n ≫ e = (gerbeNeg L).hom.app a) ∧
          q.map (Y.p.map e).hom ≠ ⊤ := by
  have : Algebra.Smooth D.Base (MvPolynomial (Fin D.rank) D.Base) := ⟨inferInstance, inferInstance⟩
  exact exists_coproduct_of_isConnectedAlong (D.hasInfinitesimalLifting_ofGenerator hl)
    (Algebra.Smooth.comp k D.Base (MvPolynomial (Fin D.rank) D.Base))
    (isPrime_idealOfVars (Fin D.rank) D.Base).isRadical
    (isConnectedAlong_of_restriction C D.restriction (D.isConnectedAlong hG))

end SatakeTheory.CoarseFunctor
