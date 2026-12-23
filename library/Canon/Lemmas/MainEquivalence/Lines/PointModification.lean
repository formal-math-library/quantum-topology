import Canon.Lemmas.MainEquivalence.Uniformisation.PointDisc
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiscOrder

/-!
# Modifications of a bundle at a rational point

Let `x` be a rational point of a smooth projective curve with a uniformiser `t`.  Two bundles over a
field that agree off `x` have sections on the disc `Spec K⟦t⟧`, which differ off `x` by a point of
the group.  If a character has the value `t ^ l` there, then the degrees of the lines of the two
bundles along the character differ by `l`.

## Main results

* `SatakeTheory.MainEquivalence.ideal_comap_discMapOver`: the equation of the point on the disc.
* `SatakeTheory.MainEquivalence.degree_eq_add_of_discMapOver`: the degrees.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules (idealFun)
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsTheory.BunPicard SatakeTheory.Tori
open SatakeTheory.PointFibre (algHomEquivSpec_constantCoeff_comp_discMapOver centre constantPoint
  exists_discEquiv)
open scoped PowerSeries

namespace SatakeTheory.MainEquivalence

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)

/-- The functions on the disc at a rational point that vanish at the point are the multiples of the
parameter. -/
theorem ideal_comap_discMapOver (R : Type u) [CommRing R] [Algebra k R] :
    ((lift (constantPoint x R) (𝟙 _)).left.ker.comap (discMapOver ht R).left).ideal
        ⟨⊤, isAffineOpen_top (Spec (.of R⟦X⟧))⟩ =
      (Ideal.span {PowerSeries.X}).map (Scheme.ΓSpecIso (.of R⟦X⟧)).inv.hom := by
  let p : PUnit.{u + 1} → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X) := fun _ => constantPoint x R
  obtain ⟨e, -, he, hker⟩ := exists_discEquiv ht (p := p) rfl
  have hp : graphsIdeal p = (lift (constantPoint x R) (𝟙 _)).left.ker := Fintype.prod_unique _
  let a : discRing p ⟶ .of R⟦X⟧ := CommRingCat.ofHom e.toAlgHom.toRingHom
  have h : (discMapOver ht R).left = Spec.map a ≫ discInclusion p :=
    (congrArg CommaMorphism.left he).symm
  have h₁ : ((graphsIdeal p).comap (discInclusion p)).ideal
      ⟨⊤, isAffineOpen_top (Spec (discRing p))⟩ =
        (discKer p 0).map (Scheme.ΓSpecIso (discRing p)).inv.hom := by
    rw [← (isDiscInclusion_discInclusion p).map_ideal_comap, Ideal.map_map, ← CommRingCat.hom_comp,
      Iso.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  refine (congrArg₂ (fun (I : (Limits.pullback X.hom _).IdealSheafData)
    (f : Spec (.of R⟦X⟧) ⟶ _) => (I.comap f).ideal ⟨⊤, isAffineOpen_top _⟩) hp.symm h).trans ?_
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.ideal_comap_top_of_isAffine, h₁,
    ← hker, Ideal.map_map]
  refine Eq.trans ?_ (Ideal.map_map _ _).symm
  exact congrArg (fun φ => Ideal.map (CommRingCat.Hom.hom φ) _)
    (Scheme.ΓSpecIso_inv_naturality a).symm

variable {ht} {K : Type u} [Field K] [Algebra k K] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) {U : Over (Spec (.of k))}
  {j : U ⟶ X ⊗ testScheme (.of k K)} [IsOpenImmersion j.left]
  (hj : Set.range j.left.base =
    (Set.range (lift (constantPoint x K) (𝟙 (testScheme (.of k K)))).left.base)ᶜ)
  {P Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme (.of k K))}
  {N : SchemeTorsor (hopfGroup k H) U} (m : MapOver j N P) (m' : MapOver j N Q) {d d' : ℤ}
  (dP : HasFibreDegree (characterTorsor χ P).characterLine d)
  (dQ : HasFibreDegree (characterTorsor χ Q).characterLine d')
  {f : testScheme (.of k K⟦X⟧) ⟶ X ⊗ testScheme (.of k K)} (hf : f = discMapOver ht K)
  {p : testScheme (.of k K⟦X⟧) ⟶ P.tot} (hp : p ≫ P.proj = f)
  {q : testScheme (.of k K⟦X⟧) ⟶ Q.tot} (hq : q ≫ Q.proj = f)
  {i : testScheme (.of k (LaurentSeries K)) ⟶ testScheme (.of k K⟦X⟧)}
  (hi : i = testHom (CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k K)))
  {n : testScheme (.of k (LaurentSeries K)) ⟶ N.tot} (hn : n ≫ m.hom = i ≫ p)
  {g : testScheme (.of k (LaurentSeries K)) ⟶ hopfGroup k H}
  (hg : (lift n g ≫ N.act) ≫ m'.hom = i ≫ q) {l : ℤ}
  (hl : characterAt χ g = HahnSeries.single l (1 : K))

include hj m m' dP dQ hf hp hq hi hn hg hl

/-- **The degree of a line changed at a rational point**: over a field the degrees along a character
differ by the order of the value of the character. -/
theorem degree_eq_add_of_discMapOver : d = d' + l := by
  have : IsAffineHom (hopfGroup k (AddMonoidAlgebra k ℤ)).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  let π := algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)
  have : IsReduced (testScheme (.of k K)).left := inferInstanceAs (IsReduced (Spec (.of K)))
  have : Subsingleton (testScheme (.of k K)).left :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  obtain ⟨V, hV, r, α, β, a, c, hr, hα, hβ, hd, h⟩ := exists_coordinate_eq_pow
    (S := testScheme (.of k K)) (constantPoint x K) hj (inducedMapOver π m) (inducedMapOver π m')
    dP dQ (p := p ≫ toCharacterTorsor χ P) (q := q ≫ toCharacterTorsor χ Q) (f := f)
    (by rw [Category.assoc, toInducedAlong_proj, hp])
    (by rw [Category.assoc, toInducedAlong_proj, hq]) i
    (n := n ≫ toCharacterTorsor χ N) (g := g ≫ π)
    (by rw [Category.assoc, toInducedAlong_inducedMapOver, ← Category.assoc, hn, Category.assoc])
    (by rw [lift_act_toCharacterTorsor, Category.assoc, toInducedAlong_inducedMapOver,
      ← Category.assoc, hg, Category.assoc])
    (IsLocalRing.closedPoint K) fun V hV => by
      have : IsLocalHom (centre (k := k) K).toRingHom :=
        ⟨fun _ h => PowerSeries.isUnit_iff_constantCoeff.2 h⟩
      refine ((IsLocalRing.closedPoint_mem_iff (R := K⟦X⟧) (f.left ⁻¹ᵁ V)).1 ?_).ge
      rw [hf, ← IsLocalRing.comap_closedPoint (centre (k := k) K).toRingHom]
      exact (congrArg (fun f => f.left (IsLocalRing.closedPoint K) ∈ V)
        (algHomEquivSpec_constantCoeff_comp_discMapOver ht K)).mpr hV
  obtain ⟨ϖ, hϖ⟩ := (testFunctions (.of k K⟦X⟧)).surjective
    (f.left.appLE V.1 ⊤ hV (idealFun _ r))
  obtain ⟨α, rfl⟩ := (testFunctions (.of k K⟦X⟧)).surjective α
  obtain ⟨β, rfl⟩ := (testFunctions (.of k K⟦X⟧)).surjective β
  rw [← hϖ, ← map_pow, ← map_mul, ← map_pow, ← map_mul, hi, testFunctions_map, testFunctions_map,
    coordinate_comp_character, hl, ← map_mul] at h
  -- the local equation of the point is a parameter of the disc
  have hI : ((lift (constantPoint x K) (𝟙 (testScheme (.of k K)))).left.ker.comap f.left).ideal
      ⟨⊤, isAffineOpen_top (Spec (.of K⟦X⟧))⟩ = _ := hf ▸ ideal_comap_discMapOver ht K
  rw [Scheme.IdealSheafData.ideal_comap_eq_map _ _ V _ hV, ker_ideal_eq_span _ hr, Ideal.map_span,
    Set.image_singleton] at hI
  replace hI : Ideal.span {ϖ} = Ideal.span {PowerSeries.X} := by
    have hb : Function.Bijective (testFunctions (.of k K⟦X⟧)).toRingHom :=
      (testFunctions _).bijective
    refine (Ideal.comap_map_of_bijective _ hb).symm.trans
      (Eq.trans (congrArg _ (Eq.trans ?_ hI)) (Ideal.comap_map_of_bijective _ hb))
    exact (Ideal.map_span _ _).trans
      (congrArg Ideal.span (Set.image_singleton.trans (congrArg _ hϖ)))
  have hϖ₀ : ϖ ≠ 0 := by
    rintro rfl
    exact PowerSeries.X_ne_zero (Ideal.span_singleton_eq_bot.1 (hI.symm.trans (by simp)))
  have hinj : Function.Injective (algebraMap K⟦X⟧ (LaurentSeries K)) :=
    HahnSeries.ofPowerSeries_injective
  have key := eq_add_of_mul_pow_eq (S := K⟦X⟧) (K := LaurentSeries K)
    (AlgHom.mk (PowerSeries.constantCoeff (R := K)) fun c => by simp)
    (PowerSeries.X_dvd_iff.1 (Ideal.mem_span_singleton.1 (hI ▸ Ideal.mem_span_singleton_self ϖ)))
    (IsRegular.of_ne_zero hϖ₀).right hinj hI (v := Units.mk0 (HahnSeries.single 1 1) (by simp))
    HahnSeries.ofPowerSeries_X.symm (isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ hinj).2 hϖ₀))
    (a := a) (c := c) (n := l) (isUnit_map_iff _ _ |>.1 hα).unit (isUnit_map_iff _ _ |>.1 hβ).unit
    1 (by
      rw [Units.val_one, map_one, one_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0,
        ← RatFunc.single_zpow]
      exact (testFunctions _).injective h)
  omega

end SatakeTheory.MainEquivalence

end
