import Canon.Lemmas.MainEquivalence.Iwasawa.DiscIdeals
import Canon.Lemmas.MainEquivalence.Iwasawa.GeneralTranslates
import Canon.Lemmas.MainEquivalence.Parabolic.RegularFunctions

/-!
# The Iwasawa decomposition on discs over a domain

Let `P` be a parabolic subgroup of a connected reductive group `G` and `γ` a point of `G` in the
functions on the punctured disc of a tuple of points of a curve over a domain.  After a localisation
of the domain `γ` is the product of a point in the functions on the disc and a point of `P`.

## Main results

* `MainEquivalence.exists_translate_eq_mul_algebraMap`: over a field a general translate of a moved
  vector is the multiple of a vector on the disc with an invertible coordinate.
* `MainEquivalence.exists_arc_mul_attractor_of_isDomain`: the decomposition.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic
open FDComod (coeffMap)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I]

/-- **Over a field a general translate of a moved vector** of an irreducible representation is the
multiple of a vector on the disc with an invertible coordinate. -/
theorem exists_translate_eq_mul_algebraMap [IsDomain H] {V : FDComod k H} [Simple V]
    {ξ : V →ₗ[k] k} {v : V} (hξ : ξ v = 1) {K : Type u} [Field K] [Algebra k K]
    {y : I → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)} (γ : Points k H (puncturedRing y)) :
    ∃ (g : Points k H k) (c : puncturedRing y), IsUnit c ∧ ∀ η : V →ₗ[k] k, ∃ s : discRing y,
      pointHom (pointsMap k H (Algebra.ofId k _) g * γ) (coeffMap V η v) = c * algebraMap _ _ s ∧
        (η = ξ → IsUnit s) := by
  let b := Module.finBasis k V
  let w (i) := pointHom γ (coeffMap V (b.coord i) v)
  have hw : Ideal.span (Set.range w) = ⊤ := by
    have h1 : ∑ i, pointHom γ⁻¹ (coeffMap V ξ (b i)) * w i = 1 := by
      rw [← pointHom_mul_coeffMap_eq_sum, inv_mul_cancel, pointHom_one, FDComod.counit_coeffMap,
        hξ, map_one]
    rw [Ideal.eq_top_iff_one, ← h1]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc, u, hu, hcu⟩ := exists_eq_mul_algebraMap_of_span_eq_top hw
  have := finite_maximalSpectrum_discRing (y := y)
  obtain ⟨g, hg⟩ := exists_isUnit_sum_pointHom_coeffMap (v := v) (hξ.trans_ne one_ne_zero) hu
  refine ⟨g, c, hc, fun η => ⟨∑ i, pointHom g (coeffMap V η (b i)) • u i, ?_, ?_⟩⟩
  · rw [pointHom_mul_coeffMap_eq_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, map_mul, mul_left_comm, ← hcu, ← IsScalarTower.algebraMap_apply]
    rfl
  · rintro rfl
    exact hg

omit [IsAlgClosed k] in
/-- A domain embeds in its field of fractions through its localisations at an element. -/
theorem exists_algHom_comp_eq_of_isFractionRing {D A K : Type u} [CommRing D] [IsDomain D]
    [Algebra k D] {h : D} (h0 : h ≠ 0) [CommRing A] [Algebra k A] [Algebra D A]
    [IsScalarTower k D A] [IsLocalization.Away h A] [CommRing K] [Algebra k K] [Algebra D K]
    [IsScalarTower k D K] [IsFractionRing D K] : ∃ e : A →ₐ[k] K, Function.Injective e ∧
      e.comp (IsScalarTower.toAlgHom k D A) = IsScalarTower.toAlgHom k D K := by
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hu (t : Submonoid.powers h) : IsUnit (IsScalarTower.toAlgHom k D K t) :=
    IsLocalization.map_units K (⟨t, hle t.2⟩ : nonZeroDivisors D)
  refine ⟨IsLocalization.liftAlgHom (M := Submonoid.powers h) hu, ?_,
    AlgHom.ext fun d => IsLocalization.lift_eq hu d⟩
  refine (IsLocalization.lift_injective_iff hu).2 fun a b => ?_
  rw [(IsLocalization.injective A hle).eq_iff]
  exact (IsFractionRing.injective D K).eq_iff.symm

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {Y : Type u} [AddCommGroup Y]
  [Module.Free ℤ Y] [Module.Finite ℤ Y] {l : Y →+ ℤ} (hH : IsReductive k H) (B : BorelTorus k H Y)
  (hl : B.IsDominant l)

include hH hl

/-- Points whose highest coordinate is invertible and over a field has the largest pole decompose.
-/
theorem exists_arc_mul_attractor_of_isUnit {V : FDComod k H} {χ : Y} {v : V} {ξ : V →ₗ[k] k}
    (hχ : ∀ α ∈ B.positiveRoots, ∀ c, B.IsCoroot α c → (l α = 0 ↔ c χ = 0))
    (hv : FDComod.weightSpace B.torus V χ = k ∙ v) (hξv : ξ v = 1)
    (hξ : ∀ ν, ν ≠ χ → ∀ x ∈ FDComod.weightSpace B.torus V ν, ξ x = 0)
    (hlt : ∀ ν, ν ≠ χ → FDComod.weightSpace B.torus V ν ≠ ⊥ → l ν < l χ) [Simple V]
    (hV : B.IsHighestWeight V χ) {A K : Type u} [CommRing A] [Algebra k A] [CommRing K]
    [Algebra k K] {e : A →ₐ[k] K} (he : Function.Injective e)
    {w : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
    {y : I → ((Spec (.of K)).asOver (Spec (.of k)) ⟶ X)}
    (hy : ∀ j, y j = algHomEquivSpec e ≫ w j) {γ : Points k H (puncturedRing w)}
    {c : puncturedRing y} (hγ : ∀ η : V →ₗ[k] k, ∃ s : discRing y,
      puncturedHom hy (pointHom γ (coeffMap V η v)) = c * algebraMap _ _ s ∧ (η = ξ → IsUnit s))
    (hu : IsUnit (pointHom γ (coeffMap V ξ v))) :
    ∃ (a : Points k H (discRing w)) (q : Points k H (puncturedRing w)),
      (∀ s ∈ attractorIdeal (innerAction B.torus) l, pointHom q s = 0) ∧
        pointsMap k H (IsScalarTower.toAlgHom k (discRing w) (puncturedRing w)) a * q = γ := by
  obtain ⟨d, hd⟩ := hu.exists_left_inv
  obtain ⟨t, ht, htu⟩ := hγ ξ
  obtain ⟨t', ht'⟩ := (htu rfl).exists_left_inv
  have h1 := congrArg (puncturedHom hy) hd
  rw [map_mul, map_one, ht] at h1
  have h2 := congrArg (algebraMap _ (puncturedRing y)) ht'
  rw [map_mul, map_one] at h2
  have hr (η : V →ₗ[k] k) : d * pointHom γ (coeffMap V η v) ∈
      (algebraMap (discRing w) (puncturedRing w)).range := by
    obtain ⟨s, hs, -⟩ := hγ η
    refine mem_range_of_puncturedHom_mem_range he hy ⟨s * t', ?_⟩
    rw [map_mul, map_mul, hs]
    linear_combination (-(algebraMap _ _ s * algebraMap _ _ t')) * h1 +
      (algebraMap _ _ s * puncturedHom hy d * c) * h2
  obtain ⟨a, q, -, hq, h⟩ := exists_opposite_mul_attractor hH B hl hχ hv hξv hξ hlt hV
    (j := IsScalarTower.toAlgHom k (discRing w) (puncturedRing w))
    (isBandIdeal_discKer w).injective (fun η => (hr η).imp fun _ => Eq.symm)
    ⟨1, isUnit_one, hd.trans (map_one _).symm⟩
  exact ⟨a, q, hq, h⟩

/-- **The Iwasawa decomposition on discs over a domain.** -/
theorem exists_arc_mul_attractor_of_isDomain {D : Type u} [CommRing D] [IsDomain D] [Algebra k D]
    [Algebra.FiniteType k D] {x : I → ((Spec (.of D)).asOver (Spec (.of k)) ⟶ X)}
    (γ : Points k H (puncturedRing x)) : ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A)
      (_ : Algebra k A) (_ : Algebra.FiniteType k A) (f : D →ₐ[k] A), Function.Injective f ∧
      ∀ {w : I → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
        (hw : ∀ j, w j = algHomEquivSpec f ≫ x j),
        ∃ (a : Points k H (discRing w)) (q : Points k H (puncturedRing w)),
          (∀ s ∈ attractorIdeal (innerAction B.torus) l, pointHom q s = 0) ∧
            pointsMap k H (IsScalarTower.toAlgHom k (discRing w) (puncturedRing w)) a * q =
              pointsMap k H (puncturedHom hw) γ := by
  obtain ⟨χ, hχd, -, -, hχ⟩ := exists_isDominantWeight_of_isDominant hH B hl
  obtain ⟨ι, _, R, -, _, ⟨E⟩⟩ := hH.exists_rootDecomposition B.torus_surjective fun _ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero B.torus_surjective B.isMaximalTorus hH
  obtain ⟨V, hV, hVχ⟩ := BorelTorus.exists_simple_isHighestWeight E hχd
  obtain ⟨v, ξ, hv, hξv, hξ, hlt⟩ := exists_highestCoordinate hH B hl hχ hVχ
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  let g : D →ₐ[k] FractionRing D := IsScalarTower.toAlgHom k D _
  have hg : Function.Injective g := IsFractionRing.injective D _
  have hy : ∀ j, paramTuple x g j = algHomEquivSpec g ≫ x j := fun _ => rfl
  obtain ⟨g₀, c, hc, hs⟩ := exists_translate_eq_mul_algebraMap hξv
    (pointsMap k H (puncturedHom hy) γ)
  let γ' := pointsMap k H (Algebra.ofId k _) g₀ * γ
  -- translates by points over the field change with the parameters
  have hmap {A : Type u} [CommRing A] [Algebra k A] {w : I → ((Spec (.of A)).asOver _ ⟶ X)}
      {f : D →ₐ[k] A} (hw : ∀ j, w j = algHomEquivSpec f ≫ x j) :
      pointsMap k H (puncturedHom hw) γ' =
        pointsMap k H (Algebra.ofId k _) g₀ * pointsMap k H (puncturedHom hw) γ := by
    rw [map_mul, pointsMap_pointsMap,
      Subsingleton.elim ((puncturedHom hw).comp _) (Algebra.ofId k _)]
  have key (a : H) : puncturedHom hy (pointHom γ' a) =
      pointHom (pointsMap k H (Algebra.ofId k _) g₀ * pointsMap k H (puncturedHom hy) γ) a := by
    rw [← hmap]
    rfl
  -- the highest coordinate is invertible after a localisation
  obtain ⟨s, hs', hsu⟩ := hs ξ
  obtain ⟨h, h0, hh⟩ := exists_isUnit_puncturedHom hy hg (fun a => by
      obtain ⟨⟨d, h⟩, e⟩ := IsLocalization.surj (nonZeroDivisors D) a
      exact ⟨h, nonZeroDivisors.ne_zero h.2, d, e.symm.trans (mul_comm _ _)⟩)
    (z := pointHom γ' (coeffMap V ξ v)) (by rw [key, hs']; exact hc.mul ((hsu rfl).map _))
  obtain ⟨e, he, hef⟩ := exists_algHom_comp_eq_of_isFractionRing (k := k) h0
    (A := Localization.Away h) (K := FractionRing D)
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors h0
  refine ⟨Localization.Away h, inferInstance, IsLocalization.isDomain_localization hle,
    inferInstance, .trans (S := D) ‹_› inferInstance,
    IsScalarTower.toAlgHom k D _, IsLocalization.injective _ hle, fun {w} hw => ?_⟩
  have hy' (j) : paramTuple x g j = algHomEquivSpec e ≫ w j := by
    rw [hw, ← Category.assoc, ← algHomEquivSpec_comp, hef]
  obtain ⟨a, q, hq, haq⟩ := exists_arc_mul_attractor_of_isUnit hH B hl hχ hv hξv hξ hlt hVχ he hy'
    (γ := pointsMap k H (puncturedHom hw) γ') (c := c) (fun η => (hs η).imp fun s hs =>
      ⟨(DFunLike.congr_fun (puncturedHom_comp hw hy' hy hef) _).trans ((key _).trans hs.1), hs.2⟩)
    (hh hw (IsLocalization.Away.algebraMap_isUnit h))
  refine ⟨(pointsMap k H (Algebra.ofId k _) g₀)⁻¹ * a, q, hq, ?_⟩
  rw [map_mul, mul_assoc, haq, hmap, map_inv, pointsMap_pointsMap,
    Subsingleton.elim (AlgHom.comp _ _) (Algebra.ofId k _), inv_mul_cancel_left]

end MainEquivalence
