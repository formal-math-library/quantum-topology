import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.Crystal.AffinePoints

/-!
# Gluing a map from its values on affine pieces

Affine pieces over a scheme through which every point with values in an algebra factors locally
determine a map to another scheme from values on them that agree at equal points.

## Main results

* `AlgebraicGeometry.exists_hom_of_localPoints`
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {k : Type u} [CommRing k] {W Z : Over (Spec (CommRingCat.of k))} {κ : Type*}
  {S : κ → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra k (S i)]
  {pt : ∀ i, (Spec (.of (S i))).asOver (Spec (.of k)) ⟶ W}
  {val : ∀ i, (Spec (.of (S i))).asOver (Spec (.of k)) ⟶ Z}

/-- **Values on affine pieces through which all points factor locally, equal at equal points, are
those of one map.** -/
theorem exists_hom_of_localPoints
    (hcover : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ W) (p : PrimeSpectrum T),
      ∃ r : T, r ∉ p.asIdeal ∧ ∃ (i : κ) (χ : S i →ₐ[k] Localization.Away r),
        algHomEquivSpec χ ≫ pt i =
          algHomEquivSpec (IsScalarTower.toAlgHom k T (Localization.Away r)) ≫ w)
    (heq : ∀ (T : Type u) [CommRing T] [Algebra k T] (i i' : κ) (χ : S i →ₐ[k] T)
      (χ' : S i' →ₐ[k] T), algHomEquivSpec χ ≫ pt i = algHomEquivSpec χ' ≫ pt i' →
        algHomEquivSpec χ ≫ val i = algHomEquivSpec χ' ≫ val i') :
    ∃ q : W ⟶ Z, ∀ i, pt i ≫ q = val i := by
  let IsValue := fun (T : Type u) [CommRing T] [Algebra k T]
    (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ W)
    (v : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) =>
      ∀ (T' : Type u) [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T') (i : κ) (χ : S i →ₐ[k] T'),
        algHomEquivSpec χ ≫ pt i = algHomEquivSpec φ ≫ w →
          algHomEquivSpec φ ≫ v = algHomEquivSpec χ ≫ val i
  have hex : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ W), ∃ v, IsValue T w v := by
    intro T _ _ w
    choose r hr i χ hχ using hcover T w
    have hspan : Ideal.span (Set.range r) = ⊤ := by
      rw [← PrimeSpectrum.zeroLocus_empty_iff_eq_top, PrimeSpectrum.zeroLocus_span,
        Set.eq_empty_iff_forall_notMem]
      exact fun p hp => hr p (hp ⟨p, rfl⟩)
    obtain ⟨v, hv, -⟩ := existsUnique_glue_away r hspan
      (fun p => algHomEquivSpec (χ p) ≫ val (i p)) fun p q T' _ _ φ φ' h => by
        rw [← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
        refine heq _ _ _ _ _ ?_
        rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, hχ, hχ,
          ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc, h]
    refine ⟨v, fun T' _ _ φ j ω hω => hom_ext_away fun q => ?_⟩
    let p := PrimeSpectrum.comap φ.toRingHom q
    let φ' : Localization.Away (r p) →ₐ[k] Localization.Away (φ (r p)) :=
      IsLocalization.liftAlgHom (M := Submonoid.powers (r p))
        (f := (IsScalarTower.toAlgHom k T' (Localization.Away (φ (r p)))).comp φ) (by
          rintro ⟨_, n, rfl⟩
          rw [map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit (φ (r p))).pow n)
    have hφ' : φ'.comp (IsScalarTower.toAlgHom k T (Localization.Away (r p))) =
        (IsScalarTower.toAlgHom k T' (Localization.Away (φ (r p)))).comp φ :=
      AlgHom.ext fun t => by simp [φ']
    refine ⟨φ (r p), hr p, ?_⟩
    rw [← algHomEquivSpec_comp_assoc, ← hφ', algHomEquivSpec_comp_assoc, hv p,
      ← algHomEquivSpec_comp_assoc, ← algHomEquivSpec_comp_assoc]
    refine heq _ _ _ _ _ ?_
    rw [algHomEquivSpec_comp_assoc, hχ, ← algHomEquivSpec_comp_assoc, hφ',
      algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, hω]
  have huniq : ∀ {T : Type u} [CommRing T] [Algebra k T]
      {w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ W} {v v'}, IsValue T w v → IsValue T w v' →
        v = v' := fun {T} _ _ {w v v'} hv hv' => hom_ext_away fun p => by
    obtain ⟨r, hr, i, χ, hχ⟩ := hcover T w p
    exact ⟨r, hr, (hv _ _ i χ hχ).trans (hv' _ _ i χ hχ).symm⟩
  choose F hF using hex
  obtain ⟨q, hq⟩ := exists_hom_affinePoints (W := W) (Z := Z) (fun T _ _ w => F T w)
    fun {T T'} _ _ _ _ φ w => huniq (fun T'' _ _ φ' i χ hχ => by
      rw [← algHomEquivSpec_comp_assoc] at hχ ⊢
      exact hF T w T'' _ i χ hχ) (hF T' _)
  refine ⟨q, fun i => hom_ext_affinePoints fun T _ _ w => ?_⟩
  obtain ⟨χ, rfl⟩ := algHomEquivSpec.surjective w
  have h := hF T (algHomEquivSpec χ ≫ pt i) T (AlgHom.id k T) i χ
    (by rw [algHomEquivSpec_id, Category.id_comp])
  rw [algHomEquivSpec_id, Category.id_comp] at h
  rw [← Category.assoc, hq]
  exact h

end SatakeTheory.RankOne.AlgebraicGeometry

end
