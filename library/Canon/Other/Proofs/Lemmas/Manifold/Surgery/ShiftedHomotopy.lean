import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShiftedSetup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeMotion

/-!
# The two shifts of a setup off the cores

In a setup with one knot beside the link, the shift of all tubes is that of the tori followed by
the shift in the tube of the knot, which can be scaled down. So off the carried cores the two
readings of the exterior differ by a homeomorphism homotopic to the identity.

## Main results

* `Canon.Link.IsShiftedSetup.exists_homeomorph_shifts`
* `Canon.Link.IsShiftedSetup.homotopic_symm`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Link.IsShiftedSetup

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L U : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M} {δ : Fin L.numComponents → ℝ}
  {τU : Fin U.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {T : SmoothTriangulation 3 M}
  {Q : Fin L.numComponents ⊕ Fin U.numComponents → Finset (Fin T.numVertices)}
  {f : Fin L.numComponents ⊕ Fin U.numComponents → C(ℝ, ℂ)}
  {d : Fin L.numComponents ⊕ Fin U.numComponents → ℝ × ℝ → ℂ} {h g : M ≃ₜ M}

/-- Off carried cores lying in the tori, `h ∘ g⁻¹` is homotopic to the identity when the further
link is a knot. -/
theorem exists_homeomorph_shifts (S : IsShiftedSetup δ ψ σ τU T Q f d h g)
    (hU : U.numComponents = 1)
    (gl : L.IsSurgeryGluing o τ ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    {A : Set M} (hA : ∀ x ∈ A, ∃ i q, coresLinkTubes δ ψ σ τU (Sum.inl i) q = x) :
    (∀ x, x ∈ A → h (g.symm x) = x) ∧
      ∀ k : C(↥Aᶜ, ↥Aᶜ), (∀ x, (k x : M) = h (g.symm x)) → k.Homotopic (ContinuousMap.id _) := by
  let u : Fin U.numComponents := ⟨0, hU ▸ Nat.one_pos⟩
  set θ := coresLinkTubes δ ψ σ τU (Sum.inr u)
  obtain ⟨hp, -, -, -⟩ := S.profile (Sum.inr u)
  obtain ⟨G, hG0, hG, hGfix⟩ := exists_homotopy_fibreShift_single (σ := θ)
    (d := profileShift (d (Sum.inr u)))
    (isLocalDiffeomorphAt_coresLinkTubes gl S.isOpenTubeFamily S.notMem_sphereImage _)
    (coresLinkTubes_periodic gl S.isOpenTubeFamily _)
    (fun p q e => (S.eq_imp _ _ p q e).2)
    (hp.continuous.comp (continuous_snd.norm.prodMk continuous_fst))
    (fun t z => hp.periodic _ _) (fun q hq => hp.eq_zero _ _ (by linarith))
    (lipschitzWith_profileShift hp.lipschitz)
  have hdis : ∀ i p q, coresLinkTubes δ ψ σ τU (Sum.inl i) p ≠ θ q := fun i p q e =>
    Sum.inl_ne_inr (S.eq_imp _ _ _ _ e).1
  have hgθ : ∀ q, g (θ q) = θ q := fun q =>
    S.tori_apply_of_notMem _ fun i p _ e => hdis i p q e
  have hG1 : ∀ x, G (1, x) = h (g.symm x) := fun x => by
    by_cases hx : x ∈ range θ
    · obtain ⟨⟨t, z⟩, rfl⟩ := hx
      rw [show g.symm (θ (t, z)) = θ (t, z) from g.symm_apply_eq.2 (hgθ _).symm,
        S.apply_tube, hG]
      simp [fibreShift, profileShift, θ]
    rw [hGfix 1 x fun hm => hx (image_subset_range _ _ hm)]
    obtain ⟨y, rfl⟩ := g.surjective x
    rw [g.symm_apply_apply]
    by_cases hy : ∃ i q, coresLinkTubes δ ψ σ τU (Sum.inl i) q = y
    · obtain ⟨i, ⟨t, z⟩, rfl⟩ := hy
      rw [S.apply_tube]
      exact S.tori_apply_tube i t z
    · have hgy : g y = y := S.tori_apply_of_notMem y fun i q _ e => hy ⟨i, q, e⟩
      rw [hgy] at hx ⊢
      refine (S.apply_of_notMem y fun a q _ e => ?_).symm
      rcases a with i | j
      · exact hy ⟨i, q, e⟩
      · obtain rfl : j = u := Fin.ext (by have := j.isLt; simp only [u]; omega)
        exact hx ⟨q, e⟩
  have hAθ : ∀ x ∈ A, x ∉ range θ := fun x hx ⟨q, hq⟩ => by
    obtain ⟨i, p, hp⟩ := hA x hx
    exact hdis i p q (hp.trans hq.symm)
  refine ⟨fun x hx => (hG1 x).symm.trans (hGfix 1 x fun hm => hAθ x hx (image_subset_range _ _ hm)),
    fun k hk => ?_⟩
  have hmem : ∀ (s : unitInterval) (x : ↥Aᶜ), G (s, x) ∈ Aᶜ := fun s x hm => by
    by_cases hx : (x : M) ∈ range θ
    · obtain ⟨q, hq⟩ := hx
      rw [← hq, hG] at hm
      exact hAθ _ hm ⟨_, rfl⟩
    · rw [hGfix s _ fun h' => hx (image_subset_range _ _ h')] at hm
      exact x.2 hm
  refine ContinuousMap.Homotopic.symm ⟨
    { toFun := fun p => ⟨G (p.1, p.2), hmem p.1 p.2⟩
      continuous_toFun := (G.continuous.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (hG0 x)
      map_one_left := fun x => Subtype.ext ((hG1 x).trans (hk x).symm) }⟩

/-- A reading of the exterior by the shift of the tori, followed by a map isotopic to the identity
off the carried cores, is homotopic to that by the shift of all tubes. -/
theorem homotopic_symm (S : IsShiftedSetup δ ψ σ τU T Q f d h g) (hU : U.numComponents = 1)
    (gl : L.IsSurgeryGluing o τ ψ fun i q => σ i (q.1, squeeze (δ i) q.2))
    {A : Set M} (hA : ∀ x ∈ A, ∃ i q, coresLinkTubes δ ψ σ τU (Sum.inl i) q = x)
    {φ : M → M} (hφ : IsIsotopicToIdIn (𝓡 3) Aᶜ φ) {e E : ↥(L.sphereImage)ᶜ ≃ₜ ↥Aᶜ}
    (he : ∀ q, (e q : M) = φ (g (ψ q))) (hE : ∀ q, (E q : M) = h (ψ q)) :
    (e.symm : C(↥Aᶜ, ↥(L.sphereImage)ᶜ)).Homotopic (E.symm : C(↥Aᶜ, ↥(L.sphereImage)ᶜ)) := by
  obtain ⟨Φ, -, hΦi, hΦ0, rfl, K, -, hK, hfix⟩ := hφ
  obtain ⟨hgh, hhom⟩ := S.exists_homeomorph_shifts hU gl hA
  have hmA : ∀ x ∈ Aᶜ, h (g.symm x) ∈ Aᶜ := fun x hx hm => by
    rw [g.symm.injective (h.injective (hgh _ hm))] at hm
    exact hx hm
  let k : C(↥Aᶜ, ↥Aᶜ) := ⟨fun x => ⟨h (g.symm x), hmA x x.2⟩,
    ((h.continuous.comp g.symm.continuous).comp continuous_subtype_val).subtype_mk _⟩
  have hmem : ∀ (s : ℝ) (x : ↥Aᶜ), (Φ s).symm x ∈ Aᶜ := fun s x hm => by
    have e1 : Φ s ((Φ s).symm x) = (Φ s).symm x := hfix s _ fun hk => hK hk hm
    rw [(Φ s).apply_symm_apply] at e1
    exact x.2 (e1 ▸ hm)
  let p : C(↥Aᶜ, ↥Aᶜ) := ⟨fun x => ⟨(Φ 1).symm x, hmem 1 x⟩,
    ((Φ 1).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp : (ContinuousMap.id _).Homotopic p := ⟨
    { toFun := fun q => ⟨(Φ q.1).symm q.2, hmem q.1 q.2⟩
      continuous_toFun := (hΦi.continuous.comp ((continuous_subtype_val.comp
        continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext ((congrArg (Φ 0).symm (hΦ0 x).symm).trans
        ((Φ 0).symm_apply_apply x))
      map_one_left := fun x => rfl }⟩
  have hkey : (E.symm : C(↥Aᶜ, ↥(L.sphereImage)ᶜ)).comp (k.comp p) =
      (e.symm : C(↥Aᶜ, ↥(L.sphereImage)ᶜ)) := by
    refine ContinuousMap.ext fun x => E.injective ?_
    show E (E.symm (k (p x))) = E (e.symm x)
    rw [E.apply_symm_apply]
    refine Subtype.ext ?_
    rw [hE]
    show h (g.symm ((Φ 1).symm x)) = _
    refine congrArg h (g.symm_apply_eq.2 ?_)
    refine (congrArg (Φ 1).symm ?_).trans ((Φ 1).symm_apply_apply _)
    rw [← he, e.apply_symm_apply]
  have h' := (ContinuousMap.Homotopic.refl (E.symm : C(↥Aᶜ, ↥(L.sphereImage)ᶜ))).comp
    ((hhom k fun x => rfl).comp hp.symm)
  rw [hkey] at h'
  simpa using h'

end Canon.Link.IsShiftedSetup

end
