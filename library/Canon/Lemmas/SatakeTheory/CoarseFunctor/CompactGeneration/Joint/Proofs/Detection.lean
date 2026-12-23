import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detect.Proofs.Detection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Detection.Point
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.CrystalComplexes

/-!
# The good bundles detect the crystals on the gerbe

Let `L` be a line on the stack of bundles. A crystal on the gerbe of square roots of `L` vanishes if
there are no maps to it from the good bundles on the charts of framed bundles: the forms with values
in the algebra of functionals of a deep chart are exact, and over this algebra there is a map from
each chart at a smaller twist.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isZero_of_goodBundles`: detection on one pair of charts.
* `SatakeTheory.CoarseFunctor.Joint.isZeroVertex_of_goodBundles`: detection on the gerbe.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory ComplexShape Limits MonoidalCategory Simplicial SSet
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry LanglandsStatement
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open DerivedGeometry.ClassicalPrestack (pointSpec)
open DerivedGeometry.Prestack (QCoh)
open HopfAlgebra (AffineTorsor IsSelfPairing)
open LanglandsSpectral (FrameScheme)
open SatakeTheory.CoarseFunctor.Detect SatakeTheory.CoarseFunctor.Detection
open SatakeTheory.CoarseFunctor.Frame SatakeTheory.CoarseFunctor.Presentation

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] AffineTorsor.rowsModule

section Length

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {a : ℕ} {m : ℤ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}

/-- The length of the frames one twist below. -/
theorem length_sub_add [Nontrivial R] (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c (m - 1))) (hv : T.IsFrame c m v) :
    a - n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s}) +
      n * Module.finrank k (C.A₁ ⧸ Ideal.span {C.s}) = a := by
  refine Nat.sub_add_cancel ?_
  obtain ⟨q, hq⟩ := Ideal.exists_maximal R
  obtain ⟨s, hs, hfr⟩ := T.exists_localFrame hc hT
  obtain ⟨g, hg, hgq⟩ : ∃ g ∈ s, g ∉ q := by
    by_contra! hle
    exact hq.ne_top (top_unique (hs ▸ Ideal.span_le.2 hle))
  obtain ⟨a₁, ha₁⟩ := hfr g hg
  obtain ⟨T', ⟨h⟩⟩ := T.exists_hom (Ideal.Quotient.mkₐ k q)
  let := Ideal.Quotient.field q
  obtain ⟨v₁, hv₁⟩ := ha₁ _ _ _ h (isUnit_iff_ne_zero.2 fun h₀ =>
    hgq (Ideal.Quotient.eq_zero_iff_mem.1 h₀))
  have h₁ := h.surjective_cech hc hT
  have h₂ := h.isFrame hc (TwoChartTorsor.surjective_cech_mono hT (by omega)) hv
  have h₃ := hv₁.length_add (j := 1) hc h₁ (v' := h.mapPair ∘ v) (by
    rwa [Nat.cast_one, sub_add_cancel])
  rw [pow_one] at h₃
  omega

end Length

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {n : ℕ} {c : Fin n → Fin n → H}
  {L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))}
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Detection on one pair of charts**: a crystal on the gerbe without maps from the good bundles
on a deep chart `b` vanishes on the chart `w`. -/
theorem isZero_of_goodBundles (hc : FDComod.IsComatrix (k := k) c) {σ : Equiv.Perm (Fin n)}
    (hσ : IsSelfPairing c σ) {m : ℤ} {a : ℕ} {Q : FrameScheme C.toTwoChartCurve c m a}
    {w : SquareRootPoint L} [Nontrivial w.point.algebra] {W : Restriction C w.point}
    {v : Fin a → W.family.P₀.rows c × W.family.P₁.rows c}
    {y : Fin (Nat.card Q.ι) → w.point.algebra} {δ : w.root} (hw : IsGerbeChart Q W v y δ)
    [Algebra.Smooth k w.point.algebra] {m' : ℤ} (hm : m ≤ m') {a' : ℕ}
    (ha' : IsFrameLength C.toTwoChartCurve c m' a') {Q' : FrameScheme C.toTwoChartCurve c m' a'}
    {b : SquareRootPoint L} {B : Restriction C b.point}
    {v' : Fin a' → B.family.P₀.rows c × B.family.P₁.rows c}
    {y' : Fin (Nat.card Q'.ι) → b.point.algebra} {δ' : b.root} (hb : IsGerbeChart Q' B v' y' δ')
    [Algebra.Smooth k b.point.algebra] [Module.Finite b.point.algebra (Atiyah B.family)]
    [Module.Projective b.point.algebra (Atiyah B.family)] {d : ℕ} (hd : 2 * m < d) {a₁ : ℕ}
    (ha₁ : a = a₁ + n * Module.finrank k (C.toTwoChartCurve.A₁ ⧸ Ideal.span {C.toTwoChartCurve.s}))
    [∀ i l j, Module.Finite b.point.algebra (GoodBundle hb.isFrame (rootForm B hb.span_eq_top)
      (Ideal.span {C.toTwoChartCurve.t ^ d}) i l j)]
    [∀ i l j, Module.Projective b.point.algebra (GoodBundle hb.isFrame (rootForm B hb.span_eq_top)
      (Ideal.span {C.toTwoChartCurve.t ^ d}) i l j)]
    (K : ∀ z : SquareRootPoint L,
      DerivedCategory (ModuleCat.{u} (differentialOperators k z.point.algebra)))
    (hK : ∀ {z z' : SquareRootPoint L} (g : z ⟶ z') [Algebra.Smooth k z.point.algebra]
      [Algebra.Smooth k z'.point.algebra],
      Nonempty ((derivedPullback g.point.map.hom).obj (K z) ≅ K z'))
    (l₀ : ℤ → ℤ → ℕ)
    (h : ∀ (i e : ℤ) (l j : ℕ), l₀ i e ≤ l → (j : ℤ) = e + l * (a₁ + a) → ∀ (s : ℤ)
      (f : DerivedCategory.Q.obj ((Spencer.spencerComplex
        (Point.operatorAction k b.point.algebra (Atiyah B.family)) (GoodBundle hb.isFrame
          (rootForm B hb.span_eq_top) (Ideal.span {C.toTwoChartCurve.t ^ d}) i l j)).extend
            embeddingDownNat) ⟶ (K b)⟦s⟧),
      f = 0) :
    IsZero (K w) := by
  have hz := exists_detectionPoint hc hσ hw hm ha' hb hd ha₁
  obtain ⟨z, s, t, hz, hρ, hL, hflat, hleib, hkill, hex⟩ := hz
  let := s.point.map.hom.toRingHom.toAlgebra
  let := t.point.map.hom.toRingHom.toAlgebra
  have : IsScalarTower k b.point.algebra z.point.algebra :=
    IsScalarTower.of_algebraMap_eq fun r => (s.point.map.hom.commutes r).symm
  have : IsScalarTower k w.point.algebra z.point.algebra :=
    IsScalarTower.of_algebraMap_eq fun r => (t.point.map.hom.commutes r).symm
  obtain ⟨e₁⟩ := hK s
  obtain ⟨e₂⟩ := hK t
  have h₁ := isInverseImageAlong_derivedPullback s.point.map.hom
  have h₂ := isInverseImageAlong_derivedPullback t.point.map.hom
  have h₃ : ∀ K' : CochainComplex (ModuleCat.{u} (differentialOperators k b.point.algebra)) ℤ,
      Nonempty (DerivedCategory.Q.obj K' ≅ K b) → IsFormExact (Atiyah B.family)
        (((Point.operatorAction k b.point.algebra (Atiyah B.family)).map
          (sumDiff K').hom).lTensor z.point.algebra) := fun K' ⟨eK⟩ => by
    refine hex _ _ l₀ fun i e l j hl hj => ?_
    have h₄ := Spencer.isFormExact_iff (Point.operatorAction k b.point.algebra (Atiyah B.family))
      (GoodBundle hb.isFrame (rootForm B hb.span_eq_top) (Ideal.span {C.toTwoChartCurve.t ^ d})
        i l j) K'
    refine h₄.2 fun r a => ?_
    have h₅ : a ≫ (shiftFunctor _ r).map eK.hom = 0 ≫ (shiftFunctor _ r).map eK.hom :=
      (h i e l j hl hj r _).trans zero_comp.symm
    exact (cancel_mono _).1 h₅
  have h₄ := isZero_of_isFormExact (L := Atiyah B.family) hleib hkill
    (fun M _ _ x hx => eq_zero_of_one_tmul_eq_zero hρ hx) h₁ h₂ (e₁ ≪≫ e₂.symm) h₃
  exact h₄

/-- **The good bundles detect the crystals on the gerbe**: a crystal vanishes if for each twist
there are no maps to it from the good bundles on a chart at a larger twist. -/
theorem isZeroVertex_of_goodBundles (hc : FDComod.IsComatrix (k := k) c) {σ : Equiv.Perm (Fin n)}
    (hσ : IsSelfPairing c σ) {Λ : Type} {m : Λ → ℤ} (hm : ∀ m₀, ∃ l, m₀ ≤ m l) {a : Λ → ℕ}
    (ha : ∀ l, IsFrameLength C.toTwoChartCurve c (m l) (a l))
    {Q : ∀ l, FrameScheme C.toTwoChartCurve c (m l) (a l)} {p : Λ → SquareRootPoint L}
    {P : ∀ l, Restriction C (p l).point}
    {v : ∀ l, Fin (a l) → (P l).family.P₀.rows c × (P l).family.P₁.rows c}
    {y : ∀ l, Fin (Nat.card (Q l).ι) → (p l).point.algebra} {δ : ∀ l, (p l).root}
    (hp : ∀ l, IsGerbeChart (Q l) (P l) (v l) (y l) (δ l))
    [∀ l, Algebra.Smooth k (p l).point.algebra]
    [∀ l, Module.Finite (p l).point.algebra (Atiyah (P l).family)]
    [∀ l, Module.Projective (p l).point.algebra (Atiyah (P l).family)]
    {M : Λ → Λ} (hM : ∀ l, m l ≤ m (M l)) {d : Λ → ℕ} (hd : ∀ l, 2 * m l < d l)
    [∀ l i r j, Module.Finite (p (M l)).point.algebra (GoodBundle (hp (M l)).isFrame
      (rootForm (P (M l)) (hp (M l)).span_eq_top) (Ideal.span {C.toTwoChartCurve.t ^ d l}) i r j)]
    [∀ l i r j, Module.Projective (p (M l)).point.algebra (GoodBundle (hp (M l)).isFrame
      (rootForm (P (M l)) (hp (M l)).span_eq_top) (Ideal.span {C.toTwoChartCurve.t ^ d l}) i r j)]
    (r₀ : Λ → ℤ → ℤ → ℕ) {x : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ (l : Λ) (i e : ℤ) (r j : ℕ), r₀ l i e ≤ r → (j : ℤ) = e + r * ((a l - n *
        Module.finrank k (C.toTwoChartCurve.A₁ ⧸ Ideal.span {C.toTwoChartCurve.s}) : ℕ) + a l) →
      ∀ q : ℤ, Subsingleton ((crystal k (p (M l)).point.algebra).obj
        ((DerivedCategory.Q.obj ((Spencer.spencerComplex
          (Point.operatorAction k (p (M l)).point.algebra (Atiyah (P (M l)).family))
            (GoodBundle (hp (M l)).isFrame (rootForm (P (M l)) (hp (M l)).span_eq_top)
              (Ideal.span {C.toTwoChartCurve.t ^ d l}) i r j)).extend embeddingDownNat))⟦q⟧) ⟶
          hoObj ((pointRestriction (squareRootGerbe L) (p (M l))).app _ x))) :
    IsZeroVertex (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) x := by
  have hK : ∃ K : ∀ z : SquareRootPoint L,
      DerivedCategory (ModuleCat.{u} (differentialOperators k z.point.algebra)),
      (∀ z [Algebra.Smooth k z.point.algebra], Nonempty ((crystal k z.point.algebra).obj (K z) ≅
        hoObj ((pointRestriction (squareRootGerbe L) z).app _ x))) ∧
      ∀ {z z' : SquareRootPoint L} (g : z ⟶ z') [Algebra.Smooth k z.point.algebra]
        [Algebra.Smooth k z'.point.algebra],
        Nonempty ((derivedPullback g.point.map.hom).obj (K z) ≅ K z') :=
    exists_complexes (squareRootGerbe L) x
  obtain ⟨K, hK, hK'⟩ := hK
  have h₁ (l : Λ) : IsZero (K (p l)) := by
    cases subsingleton_or_nontrivial (p l).point.algebra
    · have : Subsingleton (differentialOperators k (p l).point.algebra) :=
        ⟨fun a b => Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)⟩
      exact isZero_of_subsingleton (K (p l))
    · have ha₁ := length_sub_add hc (hp l).surjective_cech (hp l).isFrame
      have hKb := hK (p (M l))
      obtain ⟨e'⟩ := hKb
      exact isZero_of_goodBundles hc hσ (hp l) (hM l) (ha (M l)) (hp (M l)) (hd l) ha₁.symm K
        (fun g _ _ => hK' g) (r₀ l)
        fun i e r j hr hj q f => eq_zero_of_subsingleton e' (h l i e r j hr hj) f
  refine isZeroVertex_of_pointRestriction (fun l : ULift.{u + 1} Λ => p l.down) (fun z _ q => ?_)
    fun ⟨l⟩ => ?_
  · obtain ⟨b, t, ht, hq, l, hl⟩ := isLocallyReached_of_isGerbeChart hc hm ha hp z q
    exact ⟨⟨l⟩, b, t, hl, ht, hq⟩
  · obtain ⟨e⟩ := hK (p l)
    have hS := Prestack.isStableCategory_qcoh
      (schemeDeRham (pointSpec (X := squareRootGerbe L) (p l)))
    have := hS.quasicategory
    obtain ⟨z, hz⟩ := hS.exists_zero
    have h₂ : IsZero (hoObj ((pointRestriction (squareRootGerbe L) (p l)).app _ x)) :=
      (isZero_crystal (h₁ l)).of_iso e.symm
    exact InfinityCat.isZeroVertex_of_iso (h₂.iso (InfinityCat.isZero_hoObj hz)).symm hz

end SatakeTheory.CoarseFunctor.Joint

end
