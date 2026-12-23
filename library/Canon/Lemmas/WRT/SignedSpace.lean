/-
The space of a Heegaard splitting in skein form at the parameters `A` and `-A`.
-/
import Canon.Lemmas.Skein.LinkingSign
import Canon.Lemmas.Skein.LinkingSign.Sign
import Canon.Lemmas.Skein.SignHom
import Canon.WRT.BHMVSpace

/-!
# The space of a Heegaard splitting at `A` and at `-A`

The framed links of the 3-sphere have a sign that changes when a crossing is smoothed and is
multiplicative for disjoint unions (`Skein.exists_sign_framedLink`).  Multiplying the class of every
framed link by the sign that it has in the sphere is an isomorphism of the skein module of each
handlebody at `A` with the one at `-A`.  As the sign is multiplicative, these isomorphisms respect
the Hopf pairing and the action of the skeins of the surface, up to the signs of links.

## Main results

* `WRT.HeegaardSplitting.exists_linearEquiv_neg`: the isomorphism of the spaces at `A` and `-A`.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] [T2Space M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- A sign of the framed links of `M'` that changes when a crossing is smoothed gives, through an
embedding `j : M → M'`, an isomorphism of the skein modules of `M` at `A` and `-A`. -/
theorem SkeinModule.exists_linearEquiv_neg {t : FramedLink I' M' → ℤˣ}
    (hiso : ∀ L L' : FramedLink I' M', L.IsotopicB L' → t L = t L')
    (hflip : ∀ Lp L0 Li : FramedLink I' M', IsSkeinTriple o' Lp L0 Li →
      t L0 = -t Lp ∧ t Li = -t Lp)
    (htriv : ∀ L L' : FramedLink I' M', IsTrivialUnion o' L L' → t L' = t L)
    {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : SkeinModule o R A ≃ₗ[R] SkeinModule o R (-A), ∀ L,
      e (SkeinModule.mk o R A L) = ((t (L.map j) : ℤ) : R) • SkeinModule.mk o R (-A) L :=
  have h₁ (L L' : FramedLink I M) (h : L.IsotopicB L') := hiso _ _ (h.map hj hinj ho)
  have h₂ (Lp L0 Li : FramedLink I M) (h : IsSkeinTriple o Lp L0 Li) :=
    hflip _ _ _ (h.map hj hinj ho)
  have h₃ (L L' : FramedLink I M) (h : IsTrivialUnion o L L') := htriv _ _ (h.map hj hinj ho)
  have hA := (neg_neg A).symm
  ⟨.ofLinearMap (signMap o R A _ h₁ h₂ h₃ (-A) rfl) (signMap o R (-A) _ h₁ h₂ h₃ A hA)
    (LinearMap.ext fun x => signMap_signMap o R (-A) _ h₁ h₂ h₃ A hA rfl x)
    (LinearMap.ext fun x => signMap_signMap o R A _ h₁ h₂ h₃ (-A) rfl hA x),
    fun L => signMap_mk o R A _ h₁ h₂ h₃ (-A) rfl L⟩

end Skein

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The space of a Heegaard splitting at `A` is isomorphic to the one at `-A`: the vector of every
framed link goes to its vector up to a sign of the link, and so does the operator of every framed
link of the thickened surface. -/
theorem HeegaardSplitting.exists_linearEquiv_neg (s : HeegaardSplitting oF g) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ (σ : BHMVSpace s R A ≃ₗ[R] BHMVSpace s R (-A)) (ε₀ : FramedLink (𝓡 3) s.lower → ℤˣ)
      (ε : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) → ℤˣ),
      (∀ L, σ (BHMVSpace.ofLink s R A L) =
        ((ε₀ L : ℤ) : R) • BHMVSpace.ofLink s R (-A) L) ∧
      ∀ L, σ.conj (skeinOperator s R A (SkeinModule.mk (thickenedOrientation oF) R A L)) =
        ((ε L : ℤ) : R) •
          skeinOperator s R (-A) (SkeinModule.mk (thickenedOrientation oF) R (-A) L) := by
  have := s.compactSpace
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere
      (by rw [← Module.finrank_eq_rank]; norm_num) _ zero_le_one)
  obtain ⟨t, hiso, hflip, htriv, hunion⟩ := exists_sign_framedLink s.orientation (by simp)
  obtain ⟨e, he⟩ := SkeinModule.exists_linearEquiv_neg hiso hflip htriv contMDiff_subtype_val
    Subtype.val_injective s.preserves_lower R A
  obtain ⟨e', he'⟩ := SkeinModule.exists_linearEquiv_neg hiso hflip htriv contMDiff_subtype_val
    Subtype.val_injective s.preserves_upper R A
  obtain ⟨e₀, he₀⟩ := SkeinModule.exists_linearEquiv_neg hiso hflip htriv contMDiff_id injective_id
    (Manifold.Orientation.Preserves.id s.orientation) R A
  have hdisj : Disjoint (range (Subtype.val : s.lower → _))
      (range (Subtype.val : s.upper → _)) := by
    rw [Subtype.range_coe, Subtype.range_coe]
    exact s.isSplittingCollar.disjoint
  -- the isomorphisms respect the pairing
  have hP : (BHMVSpace.hopfPairing s R A).compr₂ e₀.toLinearMap =
      (BHMVSpace.hopfPairing s R (-A)).compl₁₂ e.toLinearMap e'.toLinearMap := by
    refine SkeinModule.hom_ext _ R A fun L₁ => SkeinModule.hom_ext _ R A fun L₂ => ?_
    obtain ⟨L, hL⟩ := FramedLink.exists_coe_eq_image_union_image contMDiff_subtype_val
      Subtype.val_injective s.preserves_lower contMDiff_subtype_val Subtype.val_injective
      s.preserves_upper hdisj L₁ L₂
    have h (B : Rˣ) : BHMVSpace.hopfPairing s R B (SkeinModule.mk _ R B L₁)
        (SkeinModule.mk _ R B L₂) = SkeinModule.mk _ R B L :=
      (Classical.choose_spec (s.existsUnique_unionPairing R B)).1 L₁ L₂ L hL
    have c₁ := FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective s.preserves_lower L₁
    have c₂ := FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective s.preserves_upper L₂
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, h]
    simp only [LinearEquiv.coe_coe, he, he', he₀, map_smul, LinearMap.smul_apply, h,
      FramedLink.map_id]
    rw [hunion (L₁.map Subtype.val) (L₂.map Subtype.val) L
      (by rw [c₁, c₂]; exact hdisj.mono (image_subset_range _ _) (image_subset_range _ _))
      (by rw [c₁, c₂, hL]), smul_smul, mul_comm]
    push_cast
    rfl
  have hmem (x) : x ∈ BHMVSpace.kernel s R A ↔ e x ∈ BHMVSpace.kernel s R (-A) := by
    have h (y) : e₀ (BHMVSpace.hopfPairing s R A x y) =
      BHMVSpace.hopfPairing s R (-A) (e x) (e' y) := LinearMap.congr_fun₂ hP x y
    simp only [BHMVSpace.kernel, LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply]
    rw [e'.surjective.forall (p := fun y => BHMVSpace.hopfPairing s R (-A) (e x) y = 0)]
    simp only [← h, map_eq_zero_iff e₀ e₀.injective]
  have hker : (BHMVSpace.kernel s R A).map e.toLinearMap = BHMVSpace.kernel s R (-A) := by
    ext y
    rw [Submodule.mem_map_equiv, hmem, e.apply_symm_apply]
  let σ : BHMVSpace s R A ≃ₗ[R] BHMVSpace s R (-A) := Submodule.Quotient.equiv _ _ e hker
  have hσ (x) : σ (BHMVSpace.mk s R A x) = BHMVSpace.mk s R (-A) (e x) := rfl
  refine ⟨σ, fun L => t (L.map Subtype.val),
    fun L => t ((L.map s.collar : FramedLink (𝓡 3) s.lower).map Subtype.val),
    fun L => ?_, fun L => ?_⟩
  · rw [BHMVSpace.ofLink, hσ, he, map_smul]
    rfl
  -- the isomorphism respects the action of a link of the surface up to its sign
  have hact : e.toLinearMap ∘ₗ
        BHMVSpace.collarAction s R A (SkeinModule.mk (thickenedOrientation oF) R A L) =
      ((t ((L.map s.collar : FramedLink (𝓡 3) s.lower).map Subtype.val) : ℤ) : R) •
        BHMVSpace.collarAction s R (-A) (SkeinModule.mk (thickenedOrientation oF) R (-A) L) ∘ₗ
          e.toLinearMap := by
    refine SkeinModule.hom_ext _ R A fun L₀ => ?_
    obtain ⟨L', hL', hoff⟩ := s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower
      s.coe_collar L₀
    obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
      L hoff
    have h (B : Rˣ) : BHMVSpace.collarAction s R B (SkeinModule.mk (thickenedOrientation oF) R B L)
        (SkeinModule.mk _ R B L') = SkeinModule.mk _ R B K :=
      (Classical.choose_spec (s.existsUnique_collarAction R B)).1 L L' K hoff hK
    have c (L : FramedLink (𝓡 3) s.lower) :=
      FramedLink.coe_map contMDiff_subtype_val Subtype.val_injective s.preserves_lower L
    have cL := FramedLink.coe_map (s.isSplittingCollar.contMDiff_collar s.coe_collar)
      (s.isSplittingCollar.injective_collar s.coe_collar)
      (s.isSplittingCollar.preserves_collar s.preserves_lower s.coe_collar) L
    rw [SkeinModule.mk_eq_of_isotopic _ R A hL', LinearMap.comp_apply, h, LinearMap.smul_apply,
      LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, he, map_smul, h]
    rw [hunion ((L.map s.collar : FramedLink (𝓡 3) s.lower).map Subtype.val)
      (L'.map Subtype.val) (K.map Subtype.val)
      (by
        rw [c, c, cL]
        exact (disjoint_image_iff Subtype.val_injective).2
          (hoff.mono_left (image_subset_range _ _)))
      (by rw [c, c, c, cL, hK, image_union]), smul_smul]
    push_cast
    rfl
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := σ.surjective v
  obtain ⟨u, rfl⟩ : ∃ u, BHMVSpace.mk s R A u = v := (BHMVSpace.kernel s R A).mkQ_surjective v
  rw [LinearEquiv.conj_apply_apply, σ.symm_apply_apply]
  exact congrArg (BHMVSpace.mk s R (-A)) (LinearMap.congr_fun hact u)

end WRT

end
