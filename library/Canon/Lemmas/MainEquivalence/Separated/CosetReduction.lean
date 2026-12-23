/-
A horizontal coset on one chart of a curve gives a horizontal reduction of a bundle.
-/
import Canon.Lemmas.ClassicalLanglands.Picard.Degree.Integral
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.AffinePoint
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.Cover
import Canon.Lemmas.MainEquivalence.Separated.ChartTangents
import Canon.Lemmas.MainEquivalence.Separated.CoordinateCharts
import Canon.Lemmas.MainEquivalence.Separated.CosetClosure
import Canon.Lemmas.MainEquivalence.Separated.PointClosure
import Canon.Lemmas.MainEquivalence.Separated.StableModules
import Canon.Lemmas.MainEquivalence.Separated.StableQuotient

/-!
# Reductions from horizontal cosets

Let `A` be a bundle with connection on a smooth projective curve over a field and `r` its torsor on
a chart.  Suppose that the set of zeros of a stable ideal of functions on `r` is, at the generic
point, a coset of a closed subgroup.  Then the closure of the coset in the bundle is a reduction to
the subgroup that is compatible with the connections.

## Main results

* `MainEquivalence.exists_isReductionChart`: the closure on other charts.
* `MainEquivalence.exists_reduction_of_cosetMap`: the closure of a horizontal coset.
* `MainEquivalence.exists_reduction_of_coset`: cosets given by stable ideals.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra WithConv
open LanglandsSpectral (TorsorMapAlong)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace MainEquivalence

section Chart

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Z : Over (Spec (CommRingCat.of k))} {j : Z ⟶ P.tot} {H' : Type u} [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} (hπ : Function.Surjective π)
  {S : Type u} [CommRing S] [Algebra k S] {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
  {r : AffineRestriction P b} {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L] [Algebra S L]
  [IsScalarTower k S L] {x : r.torsor.A →ₐ[S] L}

include hπ in
/-- **The closure of a horizontal coset is a reduction on a chart.** -/
theorem isReductionChart_cosetMap [IsDedekindDomain S] (hL : Function.Injective (algebraMap S L))
    {d : Derivation k S S} (hd : ∀ I : Ideal S, I ≠ ⊥ → (∀ a ∈ I, d a ∈ I) → I = ⊤)
    {δ : Derivation k r.torsor.A r.torsor.A} (hδ : r.torsor.IsConnectionOver d δ)
    (hJ : ∀ a, cosetMap π x a = 0 → cosetMap π x (δ a) = 0)
    (h : ∀ g : WithConv (H →ₐ[k] L), (∀ a, cosetMap π x a = 0 →
      r.torsor.isAlgebraCoaction.act (x.restrictScalars k) g a = 0) →
        ∃ v : H' →ₐ[k] L, g = toConv (v.comp (π : H →ₐ[k] H')))
    (hlift : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B),
      (∃ w, w ≫ j = algHomEquivSpec F ≫ r.point) ↔ ∀ a, cosetMap π x a = 0 → F a = 0) :
    IsReductionChart j π r (RingHom.ker (cosetMap π x)) := by
  have : Algebra.FiniteType k H' := Algebra.FiniteType.of_surjective (π : H →ₐ[k] H') hπ
  have : IsReduced H' := isReduced_of_charZero (k := k)
  have : IsReduced (L ⊗[k] H') := isReduced_tensorProduct_of_injective (algebraMap k L).injective
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap k S).injective
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := r.torsor.isTorsor.finitePresentation
  have := flat_quotient_cosetMap π x hL
  have : Nontrivial (L ⊗[k] H') := (Algebra.TensorProduct.lift (AlgHom.id k L)
    ((Algebra.ofId k L).comp (Bialgebra.counitAlgHom k H'))
    fun _ _ => Commute.all _ _).toRingHom.domain_nontrivial
  have : Nontrivial (r.torsor.A ⧸ RingHom.ker (cosetMap π x)) :=
    Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top _)
  exact
    { exists_lift_iff := hlift
      faithfullyFlat := faithfullyFlat_quotient_of_derivation hd hδ.apply_algebraMap hJ
        (exists_fg_forall_derivation_mem hδ)
      finitePresentation := Algebra.FinitePresentation.of_finiteType.1 inferInstance
      act_apply_eq_zero := fun F v hF a ha => act_apply_eq_zero hF v ha
      apply_eq_zero := fun F G hF hG hFG g hg a ha =>
        apply_eq_zero_of_act_eq hL h hF hG hFG hg ha }

end Chart

section Transfer

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {π : H →ₐc[k] H'} {L : Type u} [Field L] [IsAlgClosed L] [Algebra k L]

omit [IsAlgClosed k] [CharZero k] in
/-- The points of a coset in two charts. -/
theorem algHomEquivSpec_act_point {Y : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {S S' B : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] [CommRing B]
    [Algebra k B] {b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y}
    {b' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y} {r : AffineRestriction P b}
    {r' : AffineRestriction P b'} {x : r.torsor.A →ₐ[k] B} {x' : r'.torsor.A →ₐ[k] B}
    (h : algHomEquivSpec x ≫ r.point = algHomEquivSpec x' ≫ r'.point)
    (g : WithConv (H →ₐ[k] B)) :
    algHomEquivSpec (r.torsor.isAlgebraCoaction.act x g) ≫ r.point =
      algHomEquivSpec (r'.torsor.isAlgebraCoaction.act x' g) ≫ r'.point := by
  rw [← r.lift_act, ← r'.lift_act, h]

variable {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {R : Type u} [CommRing R]
  [Nontrivial R] [Algebra k R] {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))} {C : P.ConnectionAlongFst}
  {A : Type u} [CommRing A] [Algebra k A] {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X} [Mono ι]
  {r : AffineRestriction P (prodChart ι R)} {D : Derivation k A A}
  {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation R D) δ) (hd : C.HasDerivation r δ)
  {A' : Type u} [CommRing A'] [Algebra k A'] {ι' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X}
  [IsOpenImmersion ι'.left] {r' : AffineRestriction P (prodChart ι' R)} [Algebra (Polynomial k) A']
  [IsScalarTower k (Polynomial k) A'] [Algebra.FormallyEtale (Polynomial k) A']
  {D' : Derivation k A' A'} (hD' : D' (algebraMap (Polynomial k) A' Polynomial.X) = 1)
  {δ' : Derivation k r'.torsor.A r'.torsor.A}
  (hδ' : r'.torsor.IsConnectionOver (baseDerivation R D') δ') (hd' : C.HasDerivation r' δ')
  [Algebra (R ⊗[k] A) L] [IsScalarTower k (R ⊗[k] A) L] {x : r.torsor.A →ₐ[R ⊗[k] A] L}
  [Algebra (R ⊗[k] A') L] [IsScalarTower k (R ⊗[k] A') L] {x' : r'.torsor.A →ₐ[R ⊗[k] A'] L}
  {Z : Over (Spec (CommRingCat.of k))} {j : Z ⟶ P.tot}

include hδ hd hD' hδ' hd' in
/-- **A coset that is horizontal on one chart is horizontal on the others.** -/
theorem cosetMap_derivation_of_chart (hD : D ≠ 0)
    (hL : Function.Injective (algebraMap (R ⊗[k] A) L))
    (hx : algHomEquivSpec (x.restrictScalars k) ≫ r.point =
      algHomEquivSpec (x'.restrictScalars k) ≫ r'.point)
    (hlift : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B),
      (∃ w, w ≫ j = algHomEquivSpec F ≫ r.point) ↔ ∀ a, cosetMap π x a = 0 → F a = 0)
    (hlift' : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r'.torsor.A →ₐ[k] B),
      (∃ w, w ≫ j = algHomEquivSpec F ≫ r'.point) ↔ ∀ a, cosetMap π x' a = 0 → F a = 0)
    (hJ : ∀ a, cosetMap π x a = 0 → cosetMap π x (δ a) = 0) {a : r'.torsor.A}
    (ha : cosetMap π x' a = 0) : cosetMap π x' (δ' a) = 0 := by
  have : IsReduced H' := isReduced_of_charZero (k := k)
  have : IsReduced (L ⊗[k] H') := isReduced_tensorProduct_of_injective (algebraMap k L).injective
  obtain ⟨s, hs⟩ : ∃ s : A, D s ≠ 0 := by
    by_contra! h
    exact hD (Derivation.ext h)
  have hs' : baseDerivation R D ((1 : R) ⊗ₜ s) ≠ 0 := by
    rw [LanglandsStatement.ProjectiveLine.baseDerivation_tmul]
    refine fun h => hs ?_
    exact Algebra.TensorProduct.includeRight_injective (algebraMap k R).injective
      (h.trans (map_zero Algebra.TensorProduct.includeRight).symm)
  refine cosetMap_eq_zero_iff.2 fun v => ?_
  refine apply_derivation_eq_zero hδ hd hD' hδ' hd' (algHomEquivSpec_act_point hx _)
    (s := (1 : R) ⊗ₜ s) ?_ (J := RingHom.ker (cosetMap π x)) hJ
    (fun a ha => cosetMap_eq_zero_iff.1 ha v) (J' := RingHom.ker (cosetMap π x'))
    (fun {B} _ _ F F' hF h => (hlift' F').1 (hF ▸ (hlift F).2 h)) ha
  rw [r.torsor.isAlgebraCoaction.act_algebraMap r.torsor.isTorsor.isInvariantOver]
  exact fun h => hs' (hL (((x.commutes _).symm.trans h).trans (map_zero _).symm))

end Transfer

section OtherCharts

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} (hπ : Function.Surjective π) {L : Type u} [Field L] [IsAlgClosed L]
  [Algebra k L] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {K : Type u} [Field K] [Algebra k K]
  [AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of K)).asOver (Spec (.of k))).left]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))} {C : P.ConnectionAlongFst}
  {A : Type u} [CommRing A] [Algebra k A] {ι : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X}
  [IsOpenImmersion ι.left] {r : AffineRestriction P (prodChart ι K)} {D : Derivation k A A}
  {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation K D) δ) (hd : C.HasDerivation r δ)
  [Algebra (K ⊗[k] A) L] [IsScalarTower k (K ⊗[k] A) L] {x : r.torsor.A →ₐ[K ⊗[k] A] L}
  {Z : Over (Spec (CommRingCat.of k))} {j : Z ⟶ P.tot}

include hπ hδ hd in
/-- **The closure of a horizontal coset is a reduction on every chart with a coordinate**, and the
connection keeps it. -/
theorem exists_isReductionChart (hD : D ≠ 0) (hL : Function.Injective (algebraMap (K ⊗[k] A) L))
    (hJ : ∀ a, cosetMap π x a = 0 → cosetMap π x (δ a) = 0)
    (h : ∀ g : WithConv (H →ₐ[k] L), (∀ a, cosetMap π x a = 0 →
      r.torsor.isAlgebraCoaction.act (x.restrictScalars k) g a = 0) →
        ∃ v : H' →ₐ[k] L, g = toConv (v.comp (π : H →ₐ[k] H')))
    (hZ : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (i : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) [IsOpenImmersion i.left]
      (φ : T →ₐ[k] L ⊗[k] H'), algHomEquivSpec φ ≫ i =
        algHomEquivSpec ((cosetMap π x).restrictScalars k) ≫ r.point →
        ∀ {B : Type u} [CommRing B] [Algebra k B] (F : T →ₐ[k] B),
          (∃ w, w ≫ j = algHomEquivSpec F ≫ i) ↔ ∀ a, φ a = 0 → F a = 0)
    {A' : Type u} [CommRing A'] [Algebra k A'] [Algebra.FiniteType k A'] [IsDomain (K ⊗[k] A')]
    (ι' : (Spec (.of A')).asOver (Spec (.of k)) ⟶ X) [IsOpenImmersion ι'.left]
    {φ : Polynomial k →ₐ[k] A'} (hφ : φ.toRingHom.Etale) :
    ∃ (r' : AffineRestriction P (prodChart ι' K)) (J' : Ideal r'.torsor.A),
      IsReductionChart j π r' J' ∧ IsHorizontalChart C j r' J' := by
  let _ : Algebra (Polynomial k) A' := φ.toRingHom.toAlgebra
  have : IsScalarTower k (Polynomial k) A' := .of_algebraMap_eq' φ.comp_algebraMap.symm
  have : Algebra.Etale (Polynomial k) A' := hφ
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hDed := isDedekindDomain_of_formallyUnramified_polynomial K (k := k) (A := A')
  obtain ⟨D', hD', -⟩ := DerivedGeometry.DeRhamLine.existsUnique_derivation_coordinate (k := k)
    (B := A')
  have hvan : ∀ m : Ideal (K ⊗[k] A'), m.IsMaximal → ∃ t ∈ m, baseDerivation K D' t ∉ m :=
    fun m hm => exists_mem_baseDerivation_notMem K hD' hm
  obtain ⟨r'⟩ := P.exists_affineRestriction (prodChart ι' K)
  obtain ⟨δ', ⟨hδ₁, hδ₂, hd'⟩, -⟩ := ConnectionAlongFst.existsUnique_chartDerivation
    (C := C) (r := r') (d := baseDerivation K D') fun s => by simp
  have hδ' : r'.torsor.IsConnectionOver (baseDerivation K D') δ' := ⟨hδ₁, hδ₂⟩
  have := LanglandsSpectral.isOpenImmersion_prodChart ι (R := K)
  have := LanglandsSpectral.isOpenImmersion_prodChart ι' (R := K)
  obtain ⟨u', hu', hub⟩ := exists_injective_algHom (prodChart ι K) (prodChart ι' K)
    (IsScalarTower.toAlgHom k (K ⊗[k] A) L) hL
  have hxb : (x.restrictScalars k).comp (IsScalarTower.toAlgHom k (K ⊗[k] A) r.torsor.A) =
      IsScalarTower.toAlgHom k (K ⊗[k] A) L := AlgHom.ext x.commutes
  obtain ⟨x₁, hx₁, hx₁u⟩ := r'.exists_algHom (algHomEquivSpec (x.restrictScalars k) ≫ r.point) u'
    (by rw [ConnectionAlongFst.algHomEquivSpec_point_proj, hxb, hub])
  let _ : Algebra (K ⊗[k] A') L := u'.toRingHom.toAlgebra
  have : IsScalarTower k (K ⊗[k] A') L := .of_algebraMap_eq' u'.comp_algebraMap.symm
  let x' : r'.torsor.A →ₐ[K ⊗[k] A'] L :=
    { x₁.toRingHom with commutes' := fun s => DFunLike.congr_fun hx₁u s }
  have hx : algHomEquivSpec (x.restrictScalars k) ≫ r.point =
    algHomEquivSpec (x'.restrictScalars k) ≫ r'.point := hx₁.symm
  have hq : algHomEquivSpec ((cosetMap π x').restrictScalars k) ≫ r'.point =
      algHomEquivSpec ((cosetMap π x).restrictScalars k) ≫ r.point := by
    rw [restrictScalars_cosetMap, restrictScalars_cosetMap]
    refine algHomEquivSpec_act_point ?_ _
    rw [algHomEquivSpec_comp_assoc, ← hx, algHomEquivSpec_comp_assoc]
  have : IsOpenImmersion r.point.left :=
    MorphismProperty.of_isPullback ((isPullback_point r).map (Over.forget _)).flip ‹_›
  have : IsOpenImmersion r'.point.left :=
    MorphismProperty.of_isPullback ((isPullback_point r').map (Over.forget _)).flip ‹_›
  have hlift : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B),
      (∃ w, w ≫ j = algHomEquivSpec F ≫ r.point) ↔ ∀ a, cosetMap π x a = 0 → F a = 0 :=
    fun F => hZ r.point ((cosetMap π x).restrictScalars k) rfl F
  have hlift' : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r'.torsor.A →ₐ[k] B),
      (∃ w, w ≫ j = algHomEquivSpec F ≫ r'.point) ↔ ∀ a, cosetMap π x' a = 0 → F a = 0 :=
    fun F => hZ r'.point ((cosetMap π x').restrictScalars k) hq F
  have : Algebra.FiniteType k H' := Algebra.FiniteType.of_surjective (π : H →ₐ[k] H') hπ
  have : Mono ι := Over.mono_of_mono_left _
  have hJ' : ∀ a, cosetMap π x' a = 0 → cosetMap π x' (δ' a) = 0 := fun a ha =>
    cosetMap_derivation_of_chart hδ hd hD' hδ' hd' hD hL hx hlift hlift' hJ ha
  have h' : ∀ g : WithConv (H →ₐ[k] L), (∀ a, cosetMap π x' a = 0 →
      r'.torsor.isAlgebraCoaction.act (x'.restrictScalars k) g a = 0) →
        ∃ v : H' →ₐ[k] L, g = toConv (v.comp (π : H →ₐ[k] H')) := fun g hg =>
    h g ((hlift _).1 (algHomEquivSpec_act_point hx g ▸ (hlift' _).2 hg))
  exact ⟨r', RingHom.ker (cosetMap π x'), isReductionChart_cosetMap hπ hu'
    (fun I => LanglandsSpectral.eq_top_of_derivation_stable hvan) hδ' hJ' h' hlift',
    isHorizontalChart_of_derivation hD' hδ' hd' hJ' fun F hF => (hlift' F).2 hF⟩

end OtherCharts

section Reduction

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
  (hA : IsField A.toBunPoint.algebra) {A₀ : Type u} [CommRing A₀] [Algebra k A₀]
  {ι : (Spec (.of A₀)).asOver (Spec (.of k)) ⟶ X} [IsOpenImmersion ι.left]
  {r : AffineRestriction A.toBunPoint.torsor (prodChart ι A.toBunPoint.algebra)}
  {D : Derivation k A₀ A₀} (hD : D ≠ 0) {δ : Derivation k r.torsor.A r.torsor.A}
  (hδ : r.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D) δ)
  (hd : A.connection.HasDerivation r δ) {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  {π : H →ₐc[k] H'} (hπ : Function.Surjective π) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  [Algebra k Ω]

include hA hD hδ hd hπ

/-- **The closure of a horizontal coset is a horizontal reduction** of a bundle with connection over
a field. -/
theorem exists_reduction_of_cosetMap [Algebra (A.toBunPoint.algebra ⊗[k] A₀) Ω]
    [IsScalarTower k (A.toBunPoint.algebra ⊗[k] A₀) Ω]
    {x : r.torsor.A →ₐ[A.toBunPoint.algebra ⊗[k] A₀] Ω}
    (hx : Function.Injective (algebraMap (A.toBunPoint.algebra ⊗[k] A₀) Ω))
    (hJ : ∀ a, cosetMap π x a = 0 → cosetMap π x (δ a) = 0)
    (h : ∀ g : WithConv (H →ₐ[k] Ω), (∀ a, cosetMap π x a = 0 →
      r.torsor.isAlgebraCoaction.act (x.restrictScalars k) g a = 0) →
        ∃ v : H' →ₐ[k] Ω, g = toConv (v.comp (π : H →ₐ[k] H'))) :
    ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
      (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor),
      w.IsCompatible c' A.connection := by
  let _ := hA.toField
  obtain ⟨C, h₀, h₁, -⟩ := LanglandsStatement.exists_coordinateChartCover (X := X)
  obtain ⟨φ₀, hφ₀⟩ := h₀.2
  obtain ⟨φ₁, hφ₁⟩ := h₁.2
  have := C.toTwoChartCurve.finiteType₀
  have := C.toTwoChartCurve.finiteType₁
  have := C.toTwoChartCurve.isDomain₀ (K := A.toBunPoint.algebra)
  have := C.toTwoChartCurve.isDomain₁ (K := A.toBunPoint.algebra)
  have hint : AlgebraicGeometry.IsIntegral (X ⊗ (Spec (.of A.toBunPoint.algebra)).asOver
    (Spec (.of k))).left := (C.model A.toBunPoint.algebra).isIntegral
  have : QuasiSeparatedSpace A.toBunPoint.torsor.tot.left := by
    let T := (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
    have : IsSeparated (X ⊗ T).hom := by
      have : IsSeparated T.hom := inferInstanceAs (IsSeparated (Spec.map _))
      show IsSeparated (Limits.pullback.fst X.hom T.hom ≫ X.hom)
      infer_instance
    have : QuasiSeparatedSpace (X ⊗ T).left := quasiSeparatedSpace_of_quasiSeparated (X ⊗ T).hom
    have : IsAffineHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
      inferInstanceAs (IsAffineHom (Spec.map _))
    have := A.toBunPoint.torsor.isAffineHom_proj
    exact quasiSeparatedSpace_of_quasiSeparated A.toBunPoint.torsor.proj.left
  obtain ⟨Z, j, hj, hZ⟩ := exists_closure (algHomEquivSpec ((cosetMap π x).restrictScalars k) ≫
    r.point)
  have := C.isOpenPair_ι.left
  have := C.isOpenPair_ι.right
  obtain ⟨r₀, J₀, hr₀, hm₀⟩ := exists_isReductionChart hπ hδ hd hD hx hJ h hZ C.ι₀ hφ₀
  obtain ⟨r₁, J₁, hr₁, hm₁⟩ := exists_isReductionChart hπ hδ hd hD hx hJ h hZ C.ι₁ hφ₁
  have hpair := C.isOpenPair_chart A.toBunPoint.algebra
  exact exists_reduction_of_charts (fun y => (hpair.covers y).elim
    (fun hy => ⟨_, inferInstance, inferInstance, _, r₀, J₀, ⟨hpair.left, hy, hr₀⟩, hm₀⟩)
    fun hy => ⟨_, inferInstance, inferInstance, _, r₁, J₁, ⟨hpair.right, hy, hr₁⟩, hm₁⟩) hπ

/-- **A stable ideal whose zeros at the generic point form a coset gives a horizontal reduction** of
a bundle with connection over a field. -/
theorem exists_reduction_of_coset {I : Ideal r.torsor.A} (hI : ∀ a ∈ I, δ a ∈ I)
    {x : r.torsor.A →ₐ[k] Ω} (hx : Function.Injective
      (x.comp (IsScalarTower.toAlgHom k (A.toBunPoint.algebra ⊗[k] A₀) r.torsor.A)))
    (h : ∀ g : WithConv (H →ₐ[k] Ω), (∀ a ∈ I, r.torsor.isAlgebraCoaction.act x g a = 0) ↔
      ∃ v : H' →ₐ[k] Ω, g = toConv (v.comp (π : H →ₐ[k] H'))) :
    ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
      (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor),
      w.IsCompatible c' A.connection := by
  have : Algebra.FiniteType k H' := Algebra.FiniteType.of_surjective (π : H →ₐ[k] H') hπ
  have : IsReduced H' := isReduced_of_charZero (k := k)
  have : IsReduced (Ω ⊗[k] H') := isReduced_tensorProduct_of_injective (algebraMap k Ω).injective
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := r.torsor.isTorsor.finitePresentation
  let ψ := x.comp (IsScalarTower.toAlgHom k (A.toBunPoint.algebra ⊗[k] A₀) r.torsor.A)
  let _ : Algebra (A.toBunPoint.algebra ⊗[k] A₀) Ω := ψ.toRingHom.toAlgebra
  have : IsScalarTower k (A.toBunPoint.algebra ⊗[k] A₀) Ω :=
    .of_algebraMap_eq' ψ.comp_algebraMap.symm
  let y : r.torsor.A →ₐ[A.toBunPoint.algebra ⊗[k] A₀] Ω :=
    { x.toRingHom with commutes' := fun _ => rfl }
  have := ψ.toRingHom.domain_nontrivial
  have : CharZero (A.toBunPoint.algebra ⊗[k] A₀) :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  exact exists_reduction_of_cosetMap hA hD hδ hd hπ (x := y) hx
    (fun a ha => cosetMap_derivation (x := y) hx h hδ.apply_algebraMap hI ha) fun g hg =>
      (h g).1 fun a ha => hg a (cosetMap_eq_zero_iff.2 fun v => (h _).2 ⟨v, rfl⟩ a ha)

end Reduction

end MainEquivalence
