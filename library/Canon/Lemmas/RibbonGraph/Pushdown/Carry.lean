/-
Maps of space supported in embedded open sets.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.LegCoordinates

/-!
# Maps carried into an embedded open set

Let `Φ` be injective and orientation keeping on an open set `Ω` of space. A map `G` of `Ω` into
itself that fixes the points outside a compact subset of `Ω` gives a map of space: `Φ ∘ G ∘ Φ⁻¹`
on the image of `Ω` and the identity elsewhere.

## Main definitions

* `RibbonGraphB.Pushdown.carry`: the map of space.
* `RibbonGraphB.Pushdown.carryAll`: the map for several open sets with disjoint images.

## Main results

* `RibbonGraphB.Pushdown.contDiff_carry`: a smooth family of maps gives a smooth family.
* `RibbonGraphB.Pushdown.carry_injective`, `RibbonGraphB.Pushdown.det3_fderiv_carry_pos`.
* `RibbonGraphB.Pushdown.carryAll_eventually`: near every point `carryAll` is one carried map or
  the identity.
-/

open Set Filter
open scoped Topology ContDiff

noncomputable section

namespace RibbonGraphB.Pushdown

/-- The map `Φ ∘ G ∘ Φ⁻¹` on the image of `Ω` and the identity elsewhere. -/
def carry (Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : Set (ℝ × ℝ × ℝ)) (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if p ∈ Φ '' Ω then Φ (G (Function.invFunOn Φ Ω p)) else p

section Single

variable {Φ G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω L : Set (ℝ × ℝ × ℝ)}

/-- On the image the carried map is `Φ ∘ G`. -/
theorem carry_apply (hinj : InjOn Φ Ω) {v : ℝ × ℝ × ℝ} (hv : v ∈ Ω) :
    carry Φ Ω G (Φ v) = Φ (G v) := by
  rw [carry, if_pos ⟨v, hv, rfl⟩, hinj.leftInvOn_invFunOn hv]

/-- Off the image of a set outside which `G` is the identity the carried map is the identity. -/
theorem carry_eq_self (hfix : ∀ v ∈ Ω, v ∉ L → G v = v) {p : ℝ × ℝ × ℝ} (hp : p ∉ Φ '' L) :
    carry Φ Ω G p = p := by
  rw [carry]
  split_ifs with h
  · have hm := Function.invFunOn_mem (f := Φ) (s := Ω) (b := p) h
    have he := Function.invFunOn_eq (f := Φ) (s := Ω) (b := p) h
    rw [hfix _ hm fun hL => hp ⟨_, hL, he⟩, he]
  · rfl

/-- The carried map of an injective map is injective. -/
theorem carry_injective (hinj : InjOn Φ Ω) (hG : InjOn G Ω) (hmaps : MapsTo G Ω Ω) :
    Function.Injective (carry Φ Ω G) := by
  intro p p' h
  by_cases hp : p ∈ Φ '' Ω <;> by_cases hp' : p' ∈ Φ '' Ω
  · obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨v', hv', rfl⟩ := hp'
    rw [carry_apply hinj hv, carry_apply hinj hv'] at h
    rw [hG hv hv' (hinj (hmaps hv) (hmaps hv') h)]
  · obtain ⟨v, hv, rfl⟩ := hp
    rw [carry_apply hinj hv, show carry Φ Ω G p' = p' from if_neg hp'] at h
    exact absurd ⟨G v, hmaps hv, h⟩ hp'
  · obtain ⟨v', hv', rfl⟩ := hp'
    rw [carry_apply hinj hv', show carry Φ Ω G p = p from if_neg hp] at h
    exact absurd ⟨G v', hmaps hv', h.symm⟩ hp
  · rwa [show carry Φ Ω G p = p from if_neg hp, show carry Φ Ω G p' = p' from if_neg hp'] at h

variable {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΩ : IsOpen Ω) (hΦ : ContDiff ℝ ∞ Φ)
  (hinj : InjOn Φ Ω)
  (hdet : ∀ v ∈ Ω, 0 < det3 (fderiv ℝ Φ v (1, 0, 0)) (fderiv ℝ Φ v (0, 1, 0))
    (fderiv ℝ Φ v (0, 0, 1)))
  (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (hL : IsCompact L)
  (hfix : ∀ t, ∀ v ∈ Ω, v ∉ L → H t v = v)

include hΩ hΦ hinj hdet

omit hinj in
/-- Near a point of the image `Φ` has a smooth inverse with values in the open set, which is the
inverse on it. -/
theorem exists_inverse_near {v : ℝ × ℝ × ℝ} (hv : v ∈ Ω) :
    ∃ (O : Set (ℝ × ℝ × ℝ)) (inv : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), IsOpen O ∧ Φ v ∈ O ∧
      ContDiffOn ℝ ∞ inv O ∧ inv (Φ v) = v ∧ ∀ y ∈ O, inv y ∈ Ω ∧ Φ (inv y) = y := by
  obtain ⟨O, inv, hO, hp, hinv, hv', hright⟩ := exists_smooth_inverse hΦ (hdet v hv)
  exact ⟨O ∩ inv ⁻¹' Ω, inv, hinv.continuousOn.isOpen_inter_preimage hO hΩ,
    ⟨hp, by rw [mem_preimage, hv']; exact hv⟩, hinv.mono inter_subset_left, hv',
    fun y hy => ⟨hy.2, hright y hy.1⟩⟩

include hH hL hfix

/-- The carried family of maps is smooth. -/
theorem contDiff_carry (hLΩ : L ⊆ Ω) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => carry Φ Ω (H z.1) z.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨t, p⟩ => ?_
  by_cases hp : p ∈ Φ '' Ω
  · obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨O, inv, hO, hpO, hinv, -, hright⟩ := exists_inverse_near hΩ hΦ hdet hv
    have hloc : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => Φ (H z.1 (inv z.2))) (t, Φ v) :=
      hΦ.contDiffAt.comp (t, Φ v) (hH.contDiffAt.comp (t, Φ v)
        (contDiffAt_fst.prodMk
          ((hinv.contDiffAt (hO.mem_nhds hpO)).comp (t, Φ v) contDiffAt_snd)))
    refine hloc.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hpO)] with z hz
    conv_lhs => rw [← (hright z.2 hz).2]
    exact carry_apply hinj (hright z.2 hz).1
  · have hout : (Φ '' L)ᶜ ∈ 𝓝 p :=
      (hL.image hΦ.continuous).isClosed.isOpen_compl.mem_nhds fun h => hp (image_mono hLΩ h)
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hout] with z hz
    exact carry_eq_self (hfix z.1) hz

omit hdet hH hL hfix in
/-- The differential of a carried map at an image point. -/
theorem fderiv_carry (hG : Differentiable ℝ G) {v : ℝ × ℝ × ℝ} (hv : v ∈ Ω)
    (hc : DifferentiableAt ℝ (carry Φ Ω G) (Φ v)) (w : ℝ × ℝ × ℝ) :
    fderiv ℝ (carry Φ Ω G) (Φ v) (fderiv ℝ Φ v w) =
      fderiv ℝ Φ (G v) (fderiv ℝ G v w) := by
  have hd := hΦ.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have h : (carry Φ Ω G ∘ Φ) =ᶠ[𝓝 v] (Φ ∘ G) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hv) fun y hy => carry_apply hinj hy
  have := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp v hc (hd v), fderiv_comp v (hd _) (hG v)] at this
  exact congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ => A w) this

/-- The carried maps keep the orientation where the maps do. -/
theorem det3_fderiv_carry_pos (hLΩ : L ⊆ Ω) {t : ℝ} (hmaps : MapsTo (H t) Ω Ω)
    (hpos : ∀ v ∈ Ω, 0 < det3 (fderiv ℝ (H t) v (1, 0, 0)) (fderiv ℝ (H t) v (0, 1, 0))
      (fderiv ℝ (H t) v (0, 0, 1))) (p : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (carry Φ Ω (H t)) p (1, 0, 0))
      (fderiv ℝ (carry Φ Ω (H t)) p (0, 1, 0)) (fderiv ℝ (carry Φ Ω (H t)) p (0, 0, 1)) := by
  by_cases hp : p ∈ Φ '' Ω
  · obtain ⟨v, hv, rfl⟩ := hp
    have hHt : Differentiable ℝ (H t) :=
      (hH.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    have hc : DifferentiableAt ℝ (carry Φ Ω (H t)) (Φ v) :=
      (((contDiff_carry hΩ hΦ hinj hdet hH hL hfix hLΩ).comp
        (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
    have e := fderiv_carry hΩ hΦ hinj hHt hv hc
    have h1 := det3_map (fderiv ℝ (carry Φ Ω (H t)) (Φ v)) (fderiv ℝ Φ v (1, 0, 0))
      (fderiv ℝ Φ v (0, 1, 0)) (fderiv ℝ Φ v (0, 0, 1))
    rw [e, e, e, det3_map (fderiv ℝ Φ (H t v))] at h1
    exact (pos_iff_pos_of_mul_pos (h1 ▸ mul_pos (hdet _ (hmaps hv)) (hpos v hv))).2 (hdet v hv)
  · have hout : (Φ '' L)ᶜ ∈ 𝓝 p :=
      (hL.image hΦ.continuous).isClosed.isOpen_compl.mem_nhds fun h => hp (image_mono hLΩ h)
    have he : carry Φ Ω (H t) =ᶠ[𝓝 p] id :=
      Filter.eventually_of_mem hout fun y hy => carry_eq_self (hfix t) hy
    rw [he.fderiv_eq, fderiv_id]
    simp [det3]

end Single

section Several

variable {ι : Type*} {Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω L : ι → Set (ℝ × ℝ × ℝ)}
  {G : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- The maps `Φ i ∘ G i ∘ (Φ i)⁻¹` on the images of the sets `Ω i`, and the identity elsewhere. -/
def carryAll (Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Ω : ι → Set (ℝ × ℝ × ℝ))
    (G : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if h : ∃ i, p ∈ Φ i '' Ω i then carry (Φ h.choose) (Ω h.choose) (G h.choose) p else p

/-- On one image `carryAll` is the carried map. -/
theorem carryAll_eq_carry
    (hdisj : ∀ i j, i ≠ j → Disjoint (Φ i '' Ω i) (Φ j '' Ω j)) {i : ι} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Φ i '' Ω i) : carryAll Φ Ω G p = carry (Φ i) (Ω i) (G i) p := by
  have h : ∃ j, p ∈ Φ j '' Ω j := ⟨i, hp⟩
  obtain rfl : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj _ _ hne) h.choose_spec hp
  rw [carryAll, dif_pos h]

/-- Away from the images of sets outside which the maps are the identity, `carryAll` is the
identity. -/
theorem carryAll_eq_self (hfix : ∀ i, ∀ v ∈ Ω i, v ∉ L i → G i v = v) {p : ℝ × ℝ × ℝ}
    (hp : ∀ i, p ∉ Φ i '' L i) : carryAll Φ Ω G p = p := by
  rw [carryAll]
  split_ifs with h
  · exact carry_eq_self (hfix _) (hp _)
  · rfl

/-- **Near a point `carryAll` is one carried map or the identity**, for any family of maps that
fix the points outside the compact sets `L i`. -/
theorem carryAll_eventually {κ : Type*} {H : κ → ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} [Finite ι]
    (hΩ : ∀ i, IsOpen (Φ i '' Ω i)) (hdisj : ∀ i j, i ≠ j → Disjoint (Φ i '' Ω i) (Φ j '' Ω j))
    (hcpt : ∀ i, IsCompact (Φ i '' L i)) (hsub : ∀ i, L i ⊆ Ω i)
    (hfix : ∀ t i, ∀ v ∈ Ω i, v ∉ L i → H t i v = v) (p : ℝ × ℝ × ℝ) :
    (∃ i, p ∈ Φ i '' Ω i ∧ ∀ᶠ p' in 𝓝 p, ∀ t,
        carryAll Φ Ω (H t) p' = carry (Φ i) (Ω i) (H t i) p') ∨
      (∀ i, p ∉ Φ i '' L i) ∧ ∀ᶠ p' in 𝓝 p, ∀ t, carryAll Φ Ω (H t) p' = p' := by
  by_cases h : ∃ i, p ∈ Φ i '' Ω i
  · obtain ⟨i, hi⟩ := h
    exact Or.inl ⟨i, hi, Filter.eventually_of_mem ((hΩ i).mem_nhds hi) fun p' hp' t =>
      carryAll_eq_carry hdisj hp'⟩
  · have hout : ∀ i, p ∉ Φ i '' L i := fun i hp => h ⟨i, image_mono (hsub i) hp⟩
    refine Or.inr ⟨hout, ?_⟩
    filter_upwards [eventually_all.2 fun i => (hcpt i).isClosed.isOpen_compl.mem_nhds (hout i)]
      with p' hp' t
    exact carryAll_eq_self (hfix t) hp'

/-- `carryAll` of injective maps of the sets into themselves is injective. -/
theorem carryAll_injective (hinj : ∀ i, InjOn (Φ i) (Ω i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (Φ i '' Ω i) (Φ j '' Ω j))
    (hG : ∀ i, InjOn (G i) (Ω i)) (hmaps : ∀ i, MapsTo (G i) (Ω i) (Ω i)) :
    Function.Injective (carryAll Φ Ω G) := by
  have hout : ∀ p, (¬∃ i, p ∈ Φ i '' Ω i) → carryAll Φ Ω G p = p := fun p hp => dif_neg hp
  have hin : ∀ {i p}, p ∈ Φ i '' Ω i → carryAll Φ Ω G p ∈ Φ i '' Ω i := by
    intro i p hp
    rw [carryAll_eq_carry hdisj hp]
    obtain ⟨v, hv, rfl⟩ := hp
    rw [carry_apply (hinj i) hv]
    exact ⟨_, hmaps i hv, rfl⟩
  intro p p' h
  by_cases hp : ∃ i, p ∈ Φ i '' Ω i
  · obtain ⟨i, hi⟩ := hp
    have hi' : p' ∈ Φ i '' Ω i := by
      by_cases hp' : ∃ j, p' ∈ Φ j '' Ω j
      · obtain ⟨j, hj⟩ := hp'
        rcases eq_or_ne i j with rfl | hne
        · exact hj
        · exact absurd (h ▸ hin hj) (Set.disjoint_left.1 (hdisj _ _ hne) (hin hi))
      · exact (hout p' hp') ▸ (h ▸ hin hi)
    rw [carryAll_eq_carry hdisj hi, carryAll_eq_carry hdisj hi'] at h
    exact carry_injective (hinj i) (hG i) (hmaps i) h
  · by_cases hp' : ∃ j, p' ∈ Φ j '' Ω j
    · obtain ⟨j, hj⟩ := hp'
      exact absurd ⟨j, (hout p hp) ▸ (h.symm ▸ hin hj)⟩ hp
    · rwa [hout p hp, hout p' hp'] at h

end Several

end RibbonGraphB.Pushdown

end
