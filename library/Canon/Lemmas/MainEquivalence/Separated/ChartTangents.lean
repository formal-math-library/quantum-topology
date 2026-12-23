/-
Derivations of a connection on two charts.
-/
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.NeighbourhoodChart
import Canon.Lemmas.MainEquivalence.Separated.SubtorsorConnection
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartConnection
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Derivations of a connection on two charts

A connection along a curve is given on a chart with a vector field by a derivation.  If the
derivation on one chart keeps the ideal of a subscheme, then so does that on another chart, at the
points where the vector field of the first chart does not vanish: both carry a point along the same
tangent vector of the curve.  Over an integral curve all charts contain the generic point.

## Main results

* `MainEquivalence.apply_derivation_eq_zero`: stable ideals on two charts.
* `MainEquivalence.exists_injective_algHom`: generic points in charts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor HopfAlgebra TrivSqZeroExt
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstSnd firstFst)
open LanglandsSpectral (exists_displaced)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open SatakeTheory.CoarseFunctor.Krichever (algHom_ext_of_mono)
open scoped TensorProduct

namespace MainEquivalence

/-- **Every chart of an integral scheme contains the points over the generic point.** -/
theorem exists_injective_algHom {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    [IsIntegral Y.left] {S S' L : Type u} [CommRing S] [Algebra k S] [CommRing S'] [IsDomain S']
    [Algebra k S'] [Field L] [Algebra k L] (b : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y)
    (b' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ Y) [IsOpenImmersion b.left]
    [IsOpenImmersion b'.left] (u : S →ₐ[k] L) (hu : Function.Injective u) :
    ∃ u' : S' →ₐ[k] L, Function.Injective u' ∧ algHomEquivSpec u' ≫ b' = algHomEquivSpec u ≫ b := by
  have := hu.isDomain
  have key : ∀ {T : Type u} [CommRing T] [IsDomain T] [Algebra k T] (v : T →ₐ[k] L)
      (z : Spec (CommRingCat.of L)), (algHomEquivSpec v).left z =
        genericPoint (Spec (CommRingCat.of T)) ↔ Function.Injective v := fun {T} _ _ _ v z => by
    rw [genericPoint_eq_bot_of_affine]
    have hz : z.asIdeal = ⊥ := (eq_bot_or_eq_top _).resolve_right z.isPrime.ne_top
    have h : ((algHomEquivSpec v).left z).asIdeal = RingHom.ker v := by
      refine Ideal.ext fun a => ?_
      show v a ∈ z.asIdeal ↔ _
      rw [hz, Ideal.mem_bot, RingHom.mem_ker]
    exact PrimeSpectrum.ext_iff.trans ((Eq.congr_left h).trans
      (RingHom.injective_iff_ker_eq_bot _).symm)
  have hgen : ∀ {T : Type u} [CommRing T] [IsDomain T] [Algebra k T]
      (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) [IsOpenImmersion c.left],
      c.left (genericPoint (Spec (CommRingCat.of T))) = genericPoint Y.left := fun {T} _ _ _ c h =>
    let c' : Spec (CommRingCat.of T) ⟶ Y.left := c.left
    have : IsOpenImmersion c' := h
    genericPoint_eq_of_isOpenImmersion c'
  have hp : ∀ z : Spec (CommRingCat.of L), (algHomEquivSpec u ≫ b).left z = genericPoint Y.left :=
    fun z => (congrArg b.left ((key u z).2 hu)).trans (hgen b)
  obtain ⟨u', hu'⟩ := LanglandsSpectral.exists_algHom_comp_eq_of_range_subset b'
    (algHomEquivSpec u ≫ b) (by
      rintro _ ⟨z, rfl⟩
      exact ⟨_, (hgen b').trans (hp z).symm⟩)
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of L)) := inferInstance
  refine ⟨u', (key u' z).1 ?_, hu'⟩
  let c' : Spec (CommRingCat.of S') ⟶ Y.left := b'.left
  have : IsOpenImmersion c' := ‹IsOpenImmersion b'.left›
  refine c'.isOpenEmbedding.injective ?_
  refine Eq.trans ?_ ((hp z).trans (hgen b').symm)
  rw [← hu']
  rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {R : Type u} [CommRing R] [Algebra k R]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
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
  {L : Type u} [Field L] [Algebra k L]

include hδ hd hD' hδ' hd' in
/-- **Tangent vectors along a connection on two charts**: if the connection keeps an ideal on one
chart, then its derivation on another chart keeps the functions that vanish on the subscheme, at the
points where the vector field of the first chart does not vanish. -/
theorem apply_derivation_eq_zero {y : r.torsor.A →ₐ[k] L} {y' : r'.torsor.A →ₐ[k] L}
    (hy : algHomEquivSpec y ≫ r.point = algHomEquivSpec y' ≫ r'.point) {s : R ⊗[k] A}
    (hs : y (algebraMap _ _ (baseDerivation R D s)) ≠ 0) {J : Ideal r.torsor.A}
    (hJ : ∀ a ∈ J, δ a ∈ J) (hyJ : ∀ a ∈ J, y a = 0) {J' : Ideal r'.torsor.A}
    (hJJ' : ∀ {B : Type u} [CommRing B] [Algebra k B] (F : r.torsor.A →ₐ[k] B)
      (F' : r'.torsor.A →ₐ[k] B), algHomEquivSpec F ≫ r.point = algHomEquivSpec F' ≫ r'.point →
        (∀ a ∈ J, F a = 0) → ∀ a ∈ J', F' a = 0) {a : r'.torsor.A} (ha : a ∈ J') :
    y' (δ' a) = 0 := by
  obtain ⟨g, hg⟩ := δ.exists_algHom_dualNumber
  let F : r.torsor.A →ₐ[k] DualNumber L := (inlAlgHom k L L).comp y
  let G : r.torsor.A →ₐ[k] DualNumber L := (DualNumber.mapAlgHom y 1).comp g
  let F' : r'.torsor.A →ₐ[k] DualNumber L := (inlAlgHom k L L).comp y'
  have hG : ∀ a, G a = F a + inr 1 * F (δ a) := fun a => by
    ext <;> simp [F, G, hg, inlAlgHom, -DualNumber.inr_eq_smul_eps]
  obtain ⟨c, hp, hc, hpa⟩ := hd.exists_pointAlong (d := baseDerivation R D) (fun a => by simp)
    hδ.apply_algebraMap (inr_mul_inr _ _ _) hG
  have hF : algHomEquivSpec F ≫ r.point = algHomEquivSpec F' ≫ r'.point := by
    rw [algHomEquivSpec_comp_assoc, hy, algHomEquivSpec_comp_assoc]
  obtain ⟨v, hv⟩ := exists_algHom_firstFst (hp.symm.trans ((congrArg (· ≫ P.proj) hF).trans
    (ConnectionAlongFst.algHomEquivSpec_point_proj r' F')))
  obtain ⟨G', e, he, -, hG', hGv⟩ := exists_displaced hD' hδ' (F := F')
    (hp.symm.trans (congrArg (· ≫ P.proj) hF)) hv
  have hc' : c ≫ firstFst X ▷ _ = (algHomEquivSpec G' ≫ r'.point) ≫ P.proj := by
    rw [ConnectionAlongFst.algHomEquivSpec_point_proj, hGv, hv]
  have hGG : algHomEquivSpec G ≫ r.point = algHomEquivSpec G' ≫ r'.point :=
    hpa.symm.trans ((pointAlong_congr C.iso _ _ hp rfl hF).trans (hd' _ F' G' e he hG' c _ hc'))
  have h₁ := hJJ' G G' hGG (fun a ha => by
    rw [hG]
    simp [F, hyJ a ha, hyJ _ (hJ a ha)]) a ha
  have h₂ := hJJ' F F' hF (fun a ha => by simp [F, hyJ a ha]) a ha
  rw [hG', h₂, zero_add] at h₁
  by_contra hne
  have hu : IsUnit (F' (δ' a)) := (isUnit_iff_ne_zero.2 hne).map (inlAlgHom k L L)
  have he0 : e = 0 := by
    simpa [hu.mul_left_eq_zero] using h₁
  have hG'F' : G' = F' := AlgHom.ext fun b => by rw [hG', he0, zero_mul, add_zero]
  rw [hG'F', ← hF] at hGG
  have h₃ := DFunLike.congr_fun (algHom_ext_of_mono hGG) (algebraMap _ _ s)
  rw [hG, add_eq_left, hδ.apply_algebraMap] at h₃
  refine hs ?_
  simpa [F, inlAlgHom, -DualNumber.inr_eq_smul_eps] using congrArg snd h₃

end MainEquivalence
