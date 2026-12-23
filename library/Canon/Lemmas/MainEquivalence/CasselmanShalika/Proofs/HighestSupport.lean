import Canon.Lemmas.MainEquivalence.CasselmanShalika.ExtremalTranslations
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LocalVanishing
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeSupport

/-!
# The kernel at the highest translation

Let `V` be the object of the Satake category for the orbit of a lowest translation `t ^ (-κ)`. Its
kernel at the pair of `t ^ κ` and of a loop `u` in the unipotent radical of the Borel subgroup is
the value of `V` at `t ^ (-κ) u`. The orbit of the radical through `t ^ (-κ)` meets the support of
`V` in one point. So this value is zero if `u` has a pole.

## Main result

* `SatakeTheory.MainEquivalence.isZero_satakeKernel_of_isUnit_coeff`
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake HopfAlgebra SatakeTheory.OneLabel LanglandsSpectral
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

/-- The pair of a loop over the ground ring and a loop over an algebra. -/
theorem groundPair_ofLoop {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (g : LoopGroup k H (CommAlgCat.of k k)) {B : CommAlgCat.{u} k} (u : LoopGroup k H B) :
    ((LoopFamily.ofLoop u).point.comp (groundPair g 1)).obj ⟨B, 𝟙 B⟩ =
      (⟨B, ![constantLoop k H B g, u]⟩ : FramedChain k H 2) := by
  refine congrArg (FramedChain.mk B) (funext fun j => ?_)
  fin_cases j
  · exact DiscChange.loops_ofUnit_one _ _
  · refine (congrArg (DiscChange.loops H · u) DiscChange.ofUnit_id_one).trans ?_
    exact DiscChange.loops_id ..

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {κ m : X →+ ℤ} {V : ρ.SatakeCategory P} (hκ : P.IsDominant κ)
  (hV : ρ.IsIntersectionCohomologySystem P m V) (hm : P.grassmannianPoint (-κ) ∈ P.arcOrbit m)

include hE hLE hH hκ hV hm in
/-- **The kernel at the highest translation** vanishes at the loops of the unipotent radical with a
pole. -/
theorem isZero_satakeKernel_of_isUnit_coeff {B : CommAlgCat.{u} k} [Algebra.FiniteType k B]
    {u : LoopGroup k H B} (hu : ∀ a ∈ P.radical, u.val.ofConv a = 0) {a : H} {n : ℤ} (hn : n < 0)
    (ha : IsUnit ((u.val.ofConv a).coeff n)) :
    IsZero ((colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
      ⟨B, ![constantLoop k H B (P.loopPoint κ), u]⟩))).obj (satakeKernel L V)) := by
  have h₁ := zeroColours_pullback_groundPair hE hLE hV hH u (P.loopPoint κ) 1 isOpen_univ
    fun f _ hf => by
      obtain ⟨x, hx⟩ := BorelTorus.mem_range_of_neg_mul_mem_closure hH hκ
        (fun a ha => (congrArg (mapCoeffAlgHom f) (hu a ha)).trans (map_zero _)) hm hf
      have h₂ : (mapCoeffAlgHom f (u.val.ofConv a)).coeff n = 0 := by
        have h₃ : (((ArcGroup.toLoopGroup k H k) x).val.ofConv a).coeff n = 0 :=
          (PowerSeries.coeff_coe _ n).trans (if_pos hn)
        rw [hx] at h₃
        exact h₃
      exact (ha.map f).ne_zero h₂
  let z : (framedChains k H 2).obj :=
    (⟨B, ![constantLoop k H B (P.loopPoint κ), u]⟩ : FramedChain k H 2)
  obtain ⟨α⟩ := nonempty_hom_pointsTo (z := z)
    (F := (LoopFamily.ofLoop u).point.comp (groundPair (P.loopPoint κ) 1)) (groundPair_ofLoop _ u)
  obtain ⟨i⟩ := nonempty_colourPullback_iso α
  have h₂ : IsZero ((colourPullback (deRhamMap (LoopFamily.ofLoop u).point)).obj
      ((colourPullback (deRhamMap (groundPair (P.loopPoint κ) 1))).obj (satakeKernel L V))) := by
    have e : {z : (ofFunctor (coyoneda.obj (op B))).obj |
        Set.range (PrimeSpectrum.comap z.2.hom.toRingHom) ⊆ Set.univ} =
          Set.range (BasedFunctor.id (ofFunctor (coyoneda.obj (op B))).toBasedCategory).obj :=
      Set.ext fun z => iff_of_true (Set.subset_univ _) ⟨z, rfl⟩
    rw [e, ← isZero_colourPullback_iff, LanglandsTheory.deRhamMap_based_id,
      colourPullback_id_obj] at h₁
    exact h₁
  rw [← colourPullback_deRhamMap_comp_obj] at h₂
  exact h₂.of_iso (i.app _).symm

end SatakeTheory.MainEquivalence

end
