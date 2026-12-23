import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Locus
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Locality
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount

/-!
# The open locus without first cohomology

For a representation of determinant one the number of sections of a twist without first
cohomology is the same for all torsors on a two-chart curve, by the theorem of Riemann and Roch.
So over an algebra of finite type the locus where the first cohomology of a twist vanishes is cut
out by finitely many functions, over each of which the next twist has a frame of one fixed length.

## Main results

* `SatakeTheory.CoarseFunctor.Presentation.exists_card_frame`: the number of sections.
* `SatakeTheory.CoarseFunctor.Presentation.exists_openLocus`: the functions cutting out the locus.
-/

noncomputable section

open TensorProduct Module AlgebraicSet CurveField
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor.Presentation

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}

variable (C) in
/-- **The number of sections** of a twist without first cohomology is the same for all torsors. -/
theorem exists_card_frame (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1)
    (m : ℤ) : ∃ b : ℕ, ∀ (T : TwoChartTorsor H C k) {a : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c},
      Function.Surjective (T.cech c m) → T.IsFrame c m v → a = b := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := C.isDomain (K := k)
  let F := FractionRing (k ⊗[k] C.A)
  let ψ : k ⊗[k] C.A →ₐ[k] F := IsScalarTower.toAlgHom k (k ⊗[k] C.A) F
  have hψ : TwoChartCurve.IsFunctionField ψ := C.isFunctionField_fractionRing
  have := hψ.isCurveField
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := k) hψ.transcendental
  let D : Place k F →₀ ℤ := m • poleDivisor (ψ (C.coord k))
  refine ⟨(n * (1 - genus k F) + n * degree D : ℤ).toNat, fun T a v hT hv ↦ ?_⟩
  have := T.finiteDimensional_fibre ψ hc
  have := (T.surjective_cech_iff hψ hc hP₀ hP₁ m).1 hT
  obtain ⟨hli, hspan⟩ := (T.isFrame_iff_linearIndependent hψ hc hP₀ hP₁ m hv.mem).1 hv
  have h := chi_twist_eq (T.isLatticeFamily_lattice hψ hc) D
  rw [T.finrank_fibre ψ hc, T.chi_lattice hψ hc hdet, chi, ← hspan, finrank_span_eq_card hli,
    Fintype.card_fin, finrank_zero_of_subsingleton (M := H1 (twist (T.lattice ψ c) D))] at h
  rw [← h]
  simp

/-- An algebra of finite type over an algebraically closed field has a point where a given element
that is not nilpotent is not zero. -/
theorem exists_algHom_ne_zero {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    {g : R} (hg : ¬ IsNilpotent g) : ∃ x : R →ₐ[k] k, x g ≠ 0 := by
  let L := Localization.Away g
  have : Nontrivial L := not_subsingleton_iff_nontrivial.1 fun h ↦
    hg ((IsLocalization.subsingleton_iff (M := .powers g) (S := L)).1 h)
  obtain ⟨q, hq⟩ := Ideal.exists_maximal L
  let _ := Ideal.Quotient.field q
  have := IsLocalization.Away.finitePresentation (S := L) g
  have : Algebra.FiniteType k L := .trans (S := R) inferInstance inferInstance
  have : Module.Finite k (L ⧸ q) := finite_of_finite_type_of_isJacobsonRing k _
  let e : k ≃ₐ[k] L ⧸ q := .ofBijective (Algebra.ofId k _)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  let x : R →ₐ[k] k := (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k q)).comp
    (IsScalarTower.toAlgHom k R L)
  exact ⟨x, ((IsLocalization.Away.algebraMap_isUnit (S := L) g).map
    (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k q))).ne_zero⟩

variable (C) in
/-- **The locus without first cohomology is open**: it is cut out by finitely many functions, and
where one of them is invertible there is a frame of fixed length. -/
theorem exists_openLocus (hc : FDComod.IsComatrix (k := k) c) (hdet : (Matrix.of c).det = 1)
    (m : ℤ) : ∃ a : ℕ, ∀ {R : Type u} [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
      (T : TwoChartTorsor H C R), ∃ s : Finset R,
        (∀ {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S} {T' : TwoChartTorsor H C S},
          Hom f T T' → (Function.Surjective (T'.cech c (m - 1)) ↔ Ideal.span (f '' s) = ⊤)) ∧
        ∀ g ∈ s, ∀ {S : Type u} [CommRing S] [Algebra k S] {f : R →ₐ[k] S}
          {T' : TwoChartTorsor H C S}, Hom f T T' → IsUnit (f g) →
            ∃ v : Fin a → T'.P₀.rows c × T'.P₁.rows c, T'.IsFrame c m v := by
  obtain ⟨a, ha⟩ := exists_card_frame C hc hdet m
  refine ⟨a, fun {R} _ _ _ T ↦ ?_⟩
  have := Algebra.FiniteType.isNoetherianRing k R
  let G : Set R := {g | ∀ (S : Type u) [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (T' : TwoChartTorsor H C S), Hom f T T' → IsUnit (f g) →
      Function.Surjective (T'.cech c (m - 1)) ∧ ∃ v : Fin a → _, T'.IsFrame c m v}
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset G).1
    (IsNoetherian.noetherian (Ideal.span G))
  refine ⟨s, fun {S} _ _ f T' h ↦ ⟨fun hT ↦ ?_, fun htop ↦ ?_⟩, fun g hg S _ _ f T' h hu ↦
    (hs hg S f T' h hu).2⟩
  · by_contra hne
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hne
    let _ := Ideal.Quotient.field q
    obtain ⟨T₀, ⟨h₀⟩⟩ := T'.exists_hom (Ideal.Quotient.mkₐ k q)
    have hT₀ := h₀.surjective_cech hc hT
    obtain ⟨t, ht, hfr⟩ := T₀.exists_localFrame hc (surjective_cech_mono hT₀ (by omega : m - 1 ≤ m))
    obtain ⟨r, hr, hr0⟩ : ∃ r ∈ t, r ≠ 0 := by
      by_contra! h0
      exact bot_ne_top ((Ideal.span_eq_bot.2 h0).symm.trans ht)
    obtain ⟨b, hb⟩ := hfr r hr
    obtain ⟨v, hv⟩ := hb _ (AlgHom.id k _) T₀ (.id T₀) (isUnit_iff_ne_zero.2 hr0)
    obtain ⟨g, hg, hgood⟩ := exists_framed_locus hc (h₀.comp h) hT₀ hv
    obtain ⟨x, hx⟩ := exists_algHom_ne_zero (k := k) (g := g) fun hn ↦
      hg (hn.map ((Ideal.Quotient.mkₐ k q).comp f)).eq_zero
    obtain ⟨T₁, ⟨h₁⟩⟩ := T.exists_hom x
    obtain ⟨hT₁, w, hw⟩ := hgood k x T₁ h₁ (isUnit_iff_ne_zero.2 hx)
    obtain rfl := ha T₁ (surjective_cech_mono hT₁ (by omega : m - 1 ≤ m)) hw
    have hmem : g ∈ Ideal.span (s : Set R) := hspan.le (Submodule.subset_span fun S _ _ ↦ hgood S)
    have := Ideal.mem_map_of_mem f hmem
    rw [Ideal.map_span] at this
    exact hg (Ideal.Quotient.eq_zero_iff_mem.2 (hle this))
  · refine LanglandsSpectral.surjective_cech_of_span hc htop ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨T₀, ⟨h₀⟩⟩ := T'.exists_hom (IsScalarTower.toAlgHom k S (Localization.Away (f g)))
    exact ⟨T₀, h₀, (hs hg _ _ T₀ (h₀.comp h) (IsLocalization.Away.algebraMap_isUnit (f g))).1⟩

end SatakeTheory.CoarseFunctor.Presentation
