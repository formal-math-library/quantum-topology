import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Locus
import Canon.Lemmas.MainEquivalence.Connected.CommonChart
import Canon.Lemmas.MainEquivalence.Connected.FreeNearPoints
import Canon.Lemmas.MainEquivalence.Connected.SmoothComponent
import Canon.Lemmas.MainEquivalence.Connected.VersalConnections

/-!
# Bundles of one class are members of one versal family

The bundles with a frame of the sections of a twist are a smooth quasi-affine scheme, and any family
over a domain lies in one component of it, near any two of its members. So two bundles with a common
neighbour lie in one component, and in an affine open part of that.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_isVersalFamily_of_members`
-/

noncomputable section

open TensorProduct RightComodule
open HopfAlgebra (IsSelfPairing)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

open TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n a : ℕ}
  {c : Fin n → Fin n → H} {C : TwoChartCurve k} {m : ℤ} {R : Type u} [CommRing R] [Algebra k R]
  {T : TwoChartTorsor H C R}

/-- The members of a framed family over a domain lie in one component of the parameters of a
universal framed family to which they belong. -/
theorem UniversalFrames.exists_isPrime_le_ker [IsDomain R] (F : UniversalFrames C c m a) (j : F.ι)
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hTs : Function.Surjective (T.cech c (m - 1)))
    (hw : T.IsFrame c m w) {z₀ z₁ : R →ₐ[k] k} {T₀ T₁ : TwoChartTorsor H C k} (h₀ : Hom z₀ T T₀)
    (h₁ : Hom z₁ T T₁) {x₀ x₁ : F.B j →ₐ[k] k} (e₀ : Hom x₀ (F.U j) T₀) (e₁ : Hom x₁ (F.U j) T₁)
    (he₀ : e₀.mapPair ∘ F.v j = h₀.mapPair ∘ w) (he₁ : e₁.mapPair ∘ F.v j = h₁.mapPair ∘ w) :
    ∃ q : Ideal (F.B j), q.IsPrime ∧ q ≤ RingHom.ker x₀ ∧ q ≤ RingHom.ker x₁ := by
  obtain ⟨g, -, hg⟩ := F.cover R T w hTs hw
  have hu₀ : IsUnit (z₀ (g j)) := (hg j k z₀ T₀ h₀).2 ⟨x₀, e₀, congr_fun he₀⟩
  have hu₁ : IsUnit (z₁ (g j)) := (hg j k z₁ T₁ h₁).2 ⟨x₁, e₁, congr_fun he₁⟩
  have : IsDomain (Localization.Away (g j)) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hu₀.ne_zero (by rw [h, map_zero]))
  obtain ⟨V, ⟨hV⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R (Localization.Away (g j)))
  obtain ⟨ψ, e, he⟩ := (hg j _ _ V hV).1 (IsLocalization.Away.algebraMap_isUnit (g j))
  have key {z : R →ₐ[k] k} {T' : TwoChartTorsor H C k} (h : Hom z T T') (hu : IsUnit (z (g j)))
      {x : F.B j →ₐ[k] k} (e' : Hom x (F.U j) T') (he' : e'.mapPair ∘ F.v j = h.mapPair ∘ w) :
      RingHom.ker ψ ≤ RingHom.ker x := fun b hb ↦ by
    obtain ⟨f, f', -, hf⟩ := hV.exists_hom_away (c := c) h hu
    obtain ⟨rfl, -⟩ := F.ext j k T' _ _ (f'.comp e) e' fun i ↦ by
      rw [Hom.mapPair_comp, he, hf]
      exact (congr_fun he' i).symm
    exact (congrArg f hb).trans (map_zero f)
  exact ⟨_, RingHom.ker_isPrime _, key h₀ hu₀ e₀ he₀, key h₁ hu₁ e₁ he₁⟩

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule in
/-- Near two members a family over a domain has a frame with a given value at one of them. -/
theorem TwoChartTorsor.exists_isFrame_near [IsDomain R] (hc : FDComod.IsComatrix (k := k) c)
    (hT : Function.Surjective (T.cech c (m - 1))) {z₀ z₁ : R →ₐ[k] k} {T₀ T₁ : TwoChartTorsor H C k}
    (h₀ : Hom z₀ T T₀) (h₁ : Hom z₁ T T₁) {u : Fin a → T₀.P₀.rows c × T₀.P₁.rows c}
    (hu : T₀.IsFrame c m u) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (T' : TwoChartTorsor H C S)
      (w : Fin a → T'.P₀.rows c × T'.P₁.rows c) (y₀ y₁ : S →ₐ[k] k) (e₀ : Hom y₀ T' T₀)
      (_ : Hom y₁ T' T₁), Function.Surjective (T'.cech c (m - 1)) ∧ T'.IsFrame c m w ∧
        e₀.mapPair ∘ w = u := by
  have hT' : Function.Surjective (T.cech c m) := surjective_cech_mono hT (by omega)
  obtain ⟨_, _⟩ := T.finite_projective_sections hc hT'
  obtain ⟨r, hr₀, hr₁, hr⟩ :=
    Module.exists_free_localization_pair (LinearMap.ker (T.cechBase c m)) z₀ z₁
  let S := Localization.Away r
  have : IsDomain S := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hr₀ (by rw [h, map_zero]))
  obtain ⟨V, ⟨hV⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R S)
  obtain ⟨y₀, e₀, -, -⟩ := hV.exists_hom_away (c := c) h₀ (IsUnit.mk0 _ hr₀)
  obtain ⟨y₁, e₁, -, -⟩ := hV.exists_hom_away (c := c) h₁ (IsUnit.mk0 _ hr₁)
  obtain ⟨e, -⟩ := hV.exists_sectionsEquiv hc hT'
  have hVs := hV.surjective_cech hc hT'
  have := (V.finite_projective_sections hc hVs).1
  have : Module.Free S (LinearMap.ker (V.cechBase c m)) :=
    .of_equiv ((LocalizedModule.equivTensorProduct (.powers r) _).trans e)
  have hb := V.isFrame_of_basis (Module.finBasis S (LinearMap.ker (V.cechBase c m)))
  obtain rfl := hu.card_eq (e₀.isFrame hc hVs hb)
  obtain ⟨U, hU, -⟩ := (e₀.isFrame hc hVs hb).existsUnique_changeFrame hu
  have hw := hb.changeFrame (Units.map (algebraMap k S).mapMatrix.toMonoidHom U)
  exact ⟨S, inferInstance, inferInstance, inferInstance, V, _, y₀, y₁, e₀, e₁,
    hV.surjective_cech hc hT, hw, (e₀.mapPair_twistFrame _ _).trans
      ((congrArg (T₀.twistFrame c · _) (Matrix.ext fun i j ↦ y₀.commutes (U.1 i j))).trans
        (funext hU))⟩

variable {σ : Equiv.Perm (Fin n)} {μ : H →ₗ[k] k} {R' : Type u} [CommRing R'] [Algebra k R']
  {T' : TwoChartTorsor H C R'}

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule in
/-- **Two bundles with a common neighbour are members of one versal family** over a smooth
domain. -/
theorem TwoChartTorsor.exists_isVersalFamily_of_members [Algebra.Smooth k H] [IsDomain R]
    [IsDomain R'] (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hμ : IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {T₀ T₁ T₂ : TwoChartTorsor H C k} {z₀ z₁ : R →ₐ[k] k} {z₁' z₂ : R' →ₐ[k] k} (h₀ : Hom z₀ T T₀)
    (h₁ : Hom z₁ T T₁) (h₁' : Hom z₁' T' T₁) (h₂ : Hom z₂ T' T₂) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra k S) (_ : Algebra.Smooth k S)
      (U : TwoChartTorsor H C S) (x₀ x₂ : S →ₐ[k] k), U.IsVersalFamily ∧
        Nonempty (Hom x₀ U T₀) ∧ Nonempty (Hom x₂ U T₂) := by
  obtain ⟨l, hl⟩ := T.exists_surjective_cech hc
  obtain ⟨l', hl'⟩ := T'.exists_surjective_cech hc
  let m := max l l' + 1
  have hT : Function.Surjective (T.cech c (m - 1)) := hl _ (by omega)
  have hT' : Function.Surjective (T'.cech c (m - 1)) := hl' _ (by omega)
  have hT₁ : Function.Surjective (T₁.cech c m) :=
    surjective_cech_mono (h₁.surjective_cech hc hT) (by omega)
  obtain ⟨a, u, hu⟩ : ∃ (a : ℕ) (u : Fin a → T₁.P₀.rows c × T₁.P₁.rows c), T₁.IsFrame c m u := by
    obtain ⟨_, _⟩ := T₁.finite_projective_sections hc hT₁
    have := Module.free_of_flat_of_isLocalRing (R := k) (P := LinearMap.ker (T₁.cechBase c m))
    exact ⟨_, _, T₁.isFrame_of_basis (Module.finBasis k (LinearMap.ker (T₁.cechBase c m)))⟩
  obtain ⟨S, _, _, _, V, w, y₁, y₀, e₁, e₀, hV, hw, hwu⟩ := exists_isFrame_near hc hT h₁ h₀ hu
  obtain ⟨S', _, _, _, V', w', y₁', y₂, e₁', e₂, hV', hw', hwu'⟩ :=
    exists_isFrame_near hc hT' h₁' h₂ hu
  obtain ⟨F, j, ⟨x₀, f₀, hf₀⟩, ⟨x₁, f₁, hf₁⟩, x₂, f₂, hf₂⟩ :
      ∃ (F : UniversalFrames C c m _) (j : F.ι),
      (∃ (x : F.B j →ₐ[k] k) (f : Hom x (F.U j) T₀), f.mapPair ∘ F.v j = e₀.mapPair ∘ w) ∧
      (∃ (x : F.B j →ₐ[k] k) (f : Hom x (F.U j) T₁), f.mapPair ∘ F.v j = e₁.mapPair ∘ w) ∧
      ∃ (x : F.B j →ₐ[k] k) (f : Hom x (F.U j) T₂), f.mapPair ∘ F.v j = e₂.mapPair ∘ w' := by
    let s : Set (Σ E : TwoChartTorsor H C k, Fin a → E.P₀.rows c × E.P₁.rows c) :=
      {⟨T₀, e₀.mapPair ∘ w⟩, ⟨T₁, e₁.mapPair ∘ w⟩, ⟨T₂, e₂.mapPair ∘ w'⟩}
    have hs : ∀ d ∈ s, Function.Surjective (d.1.cech c (m - 1)) ∧ d.1.IsFrame c m d.2 := by
      rintro _ (rfl | rfl | rfl)
      · exact ⟨e₀.surjective_cech hc hV, e₀.isFrame hc (surjective_cech_mono hV (by omega)) hw⟩
      · exact ⟨e₁.surjective_cech hc hV, e₁.isFrame hc (surjective_cech_mono hV (by omega)) hw⟩
      · exact ⟨e₂.surjective_cech hc hV', e₂.isFrame hc (surjective_cech_mono hV' (by omega)) hw'⟩
    have : Finite s := Set.toFinite s
    obtain ⟨F, j, hF⟩ := exists_universalFrames_of_points (T := fun d : s ↦ d.1.1) hσ hc hμ htop
      (fun d ↦ (hs d d.2).1) fun d ↦ (hs d d.2).2
    have h₀ := hF ⟨_, .inl rfl⟩
    have h₁ := hF ⟨_, .inr (.inl rfl)⟩
    have h₂ := hF ⟨_, .inr (.inr rfl)⟩
    dsimp only at h₀ h₁ h₂
    exact ⟨F, j, h₀, h₁, h₂⟩
  obtain ⟨q, _, hq₀, hq₁⟩ := F.exists_isPrime_le_ker j hV hw e₀ e₁ f₀ f₁ hf₀ hf₁
  obtain ⟨q', _, hq₁', hq₂⟩ := F.exists_isPrime_le_ker j hV' hw' e₁' e₂ f₁ f₂
    (hf₁.trans (hwu.trans hwu'.symm)) hf₂
  have : Algebra.Smooth k (F.B j) := ⟨F.formallySmooth j hc hμ, F.finitePresentation j⟩
  have hp (x : F.B j →ₐ[k] k) : (RingHom.ker x).IsPrime := RingHom.ker_isPrime _
  obtain ⟨b, hb₀, hb₂, hb⟩ := Algebra.Smooth.exists_isDomain_away k hq₀ hq₁ hq₁' hq₂
  obtain ⟨U, ⟨hU⟩⟩ := (F.U j).exists_hom (IsScalarTower.toAlgHom k (F.B j) (Localization.Away b))
  obtain ⟨y, g, -⟩ := hU.exists_hom_away (c := c) f₀ (IsUnit.mk0 _ hb₀)
  obtain ⟨y', g', -⟩ := hU.exists_hom_away (c := c) f₂ (IsUnit.mk0 _ hb₂)
  have hs := Algebra.Smooth.of_isLocalization_Away (A := Localization.Away b) b
  have hf := RingHom.formallySmooth_algebraMap.2 hs.1
  exact ⟨Localization.Away b, inferInstance, hb, inferInstance, .comp k (F.B j) _, U, y, y',
    (F.isVersalFamily j hc).of_formallySmooth hU hf, ⟨g⟩, ⟨g'⟩⟩

end ClassicalLanglands.BunG
