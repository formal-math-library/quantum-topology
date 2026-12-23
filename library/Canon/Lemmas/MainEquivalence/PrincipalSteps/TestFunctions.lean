import Canon.Lemmas.ClassicalLanglands.BunG.Frames.BaseChange
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionFamily
import Canon.Lemmas.MainEquivalence.PrincipalSteps.JetFunctions

/-!
# Principal open sets from test subspaces

Let finitely many subspaces of the tuples of functions near a point test the sections of the bundles
of a class of torsors. Then for each family of torsors, after a smooth cover of the parameters, the
members in the class lie in finitely many principal open sets over which the first cohomology of the
bundles is bounded. The number of these sets depends only on the numbers of subspaces.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_principal`
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCurve)

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

/-- A function for each subspace: it vanishes if the subspace does not have as many equations as
the bundle has sections. -/
theorem exists_testFunction (hc : FDComod.IsComatrix (k := k) c) {T : TwoChartTorsor H C R}
    (hT : Function.Surjective (T.cech c m)) {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c m v) {e : ℕ} (f : T.JetFrame e) (Λ : Submodule k (Fin n → C.Jets e)) :
    ∃ d : R,
      (∀ {R' : Type u} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R') (T' : TwoChartTorsor H C R'),
        Hom φ T T' → IsUnit (φ d) → ∀ j ≤ e,
          T'.CohomologyLE c (m - j) (Module.finrank k (Λ.map (C.multiples e fun _ ↦ j).mkQ))) ∧
      ∀ (φ : R →ₐ[k] k) (T' : TwoChartTorsor H C k) (h : Hom φ T T') (f' : T'.JetFrame e),
        f.Agrees h f' → Function.Injective (f'.values c m) →
          IsCompl (LinearMap.range (f'.values c m)) Λ → φ d ≠ 0 := by
  by_cases hΛ : Module.finrank k ((Fin n → C.Jets e) ⧸ Λ) = a
  · obtain ⟨d, h₁, h₂⟩ := exists_function hc hT hv f Λ hΛ
    exact ⟨d, h₁, fun φ T' h f' hf _ ↦ h₂ φ T' h f' hf⟩
  · refine ⟨0, fun φ T' _ h j _ p ↦ ?_, fun φ T' h f' _ hf h₁ ↦ (hΛ ?_).elim⟩
    · rw [map_zero, isUnit_zero_iff] at h
      exact (p.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))).elim
    · rw [← (h.isFrame hc hT hv).finrank_sections, ← LinearMap.finrank_range_of_inj hf]
      exact (Submodule.quotientEquivOfIsCompl _ _ h₁.symm).finrank_eq

/-- **Principal open sets from test subspaces.** -/
theorem exists_principal [IsAlgClosed k] [Algebra.Smooth k H] [IsLocalRing (C.Jets 1)] {I : Type*}
    [Fintype I] {n : I → ℕ} {c : ∀ i, Fin (n i) → Fin (n i) → H}
    (hc : ∀ i, FDComod.IsComatrix (k := k) (c i)) {S : Set (TwoChartTorsor H C k)} {m₀ : I → ℤ}
    {b N : I → ℕ} (h : ∀ i, ∃ M : ℤ, ∀ m ≥ M, ∃ E : ℕ, ∀ e ≥ E,
      ∃ 𝓛 : Fin (N i) → Submodule k (Fin (n i) → C.Jets e),
        (∀ j, Module.finrank k ((𝓛 j).map (C.multiples e fun _ ↦ (m - m₀ i).toNat).mkQ) ≤ b i) ∧
        ∀ T ∈ S, ∀ f : T.JetFrame e, Function.Injective (f.values (c i) m) ∧
          ∃ j, IsCompl (LinearMap.range (f.values (c i) m)) (𝓛 j))
    (T : TwoChartTorsor H C R) (p : PrimeSpectrum R) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra k R') (φ : R →ₐ[k] R'), φ.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap φ.toRingHom) ∧ ∃ f : (∀ i, Fin (N i)) → R',
        (∀ {R'' : Type u} [CommRing R''] [Algebra k R''] (θ : R' →ₐ[k] R'')
          (T' : TwoChartTorsor H C R''), Hom (θ.comp φ) T T' →
            (∃ j, IsUnit (θ (f j))) → ∀ i, T'.CohomologyLE (c i) (m₀ i) (b i)) ∧
        ∀ (θ : R' →ₐ[k] k) (T' : TwoChartTorsor H C k), Hom (θ.comp φ) T T' →
          T' ∈ S → ∃ j, IsUnit (θ (f j)) := by
  choose M hM using h
  choose m₁ hm₁ using fun i ↦ T.exists_surjective_cech (hc i)
  let m i := max (M i) (max (m₀ i) (m₁ i))
  have hT i : Function.Surjective (T.cech (c i) (m i)) :=
    hm₁ i _ ((le_max_right _ _).trans (le_max_right _ _))
  choose E hE using fun i ↦ hM i (m i) (le_max_left _ _)
  let e := Finset.univ.sup fun i ↦ max (E i) (m i - m₀ i).toNat
  have he i : max (E i) (m i - m₀ i).toNat ≤ e :=
    Finset.le_sup (f := fun i ↦ max (E i) (m i - m₀ i).toNat) (Finset.mem_univ i)
  choose 𝓛 h𝓛 hS using fun i ↦ hE i e ((le_max_left _ _).trans (he i))
  have hloc i : ∃ g ∉ p.asIdeal, ∃ a : ℕ, ∀ (R' : Type u) [CommRing R'] [Algebra k R']
      (f : R →ₐ[k] R') (T' : TwoChartTorsor H C R'), Hom f T T' → IsUnit (f g) →
        ∃ v : Fin a → _, T'.IsFrame (c i) (m i) v := by
    obtain ⟨s, hs, h⟩ := exists_localFrame (hc i) (hT i)
    obtain ⟨g, hg, hgp⟩ : ∃ g ∈ s, g ∉ p.asIdeal := by
      by_contra! h'
      exact p.2.ne_top (top_le_iff.1 (hs ▸ Ideal.span_le.2 h'))
    exact ⟨g, hgp, h g hg⟩
  choose g hg a ha using hloc
  let G := ∏ i, g i
  have hG : G ∉ p.asIdeal := fun h ↦ (p.2.prod_mem_iff.1 h).elim fun i hi ↦ hg i hi.2
  let φ₁ : R →ₐ[k] Localization.Away G := IsScalarTower.toAlgHom k R _
  obtain ⟨T₁, ⟨h₁⟩⟩ := T.exists_hom φ₁
  obtain ⟨R', _, _, φ₂, hφ₂, hs, hf⟩ := T₁.exists_jetFrame e
  obtain ⟨T₂, ⟨h₂⟩⟩ := T₁.exists_hom φ₂
  obtain ⟨f⟩ := hf T₂ h₂
  have hGu : IsUnit (φ₂.comp φ₁ G) :=
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away G) G).map φ₂
  choose v hv using fun i ↦ ha i R' (φ₂.comp φ₁) T₂ (h₂.comp h₁)
    (isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem g (Finset.mem_univ i))) hGu)
  choose d hd hd' using fun i j ↦ exists_testFunction (hc i)
    ((h₂.comp h₁).surjective_cech (hc i) (hT i)) (hv i) f (𝓛 i j)
  refine ⟨R', _, _, φ₂.comp φ₁, ?_, ?_, fun J ↦ ∏ i, d i (J i), fun θ T' h₃ ⟨J, hJ⟩ i ↦ ?_,
    fun θ T' h₃ hT' ↦ ?_⟩
  · exact (RingHom.Smooth.holdsForLocalizationAway _ G).comp hφ₂
  · have hp : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away G))) := by
      rw [PrimeSpectrum.localization_away_comap_range _ G]
      exact hG
    obtain ⟨q, hq⟩ := hp
    obtain ⟨q, rfl⟩ := hs q
    exact ⟨q, hq⟩
  · obtain ⟨h₄, -⟩ := (h₂.comp h₁).existsUnique_factor (fun _ ↦ rfl) h₃
    have h₅ := hd i (J i) θ T' h₄ (isUnit_of_dvd_unit (map_dvd θ (Finset.dvd_prod_of_mem
      (fun i ↦ d i (J i)) (Finset.mem_univ i))) hJ) _ ((le_max_right _ _).trans (he i))
    rw [Int.toNat_of_nonneg (sub_nonneg.2 ((le_max_left _ _).trans (le_max_right _ _))),
      sub_sub_cancel] at h₅
    exact fun q ↦ (h₅ q).trans (Nat.cast_le.2 (h𝓛 i (J i)))
  · obtain ⟨h₄, -⟩ := (h₂.comp h₁).existsUnique_factor (fun _ ↦ rfl) h₃
    obtain ⟨f', hf'⟩ := f.exists_agrees h₄
    choose J hJ using fun i ↦ (hS i T' hT' f').2
    refine ⟨J, isUnit_iff_ne_zero.2 ?_⟩
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd' i (J i) θ T' h₄ f' hf' (hS i T' hT' f').1 (hJ i)

end ClassicalLanglands.BunG.TwoChartTorsor

end
