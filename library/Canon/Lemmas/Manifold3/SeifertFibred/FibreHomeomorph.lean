import Canon.Lemmas.Manifold3.SeifertFibred.BundleMap
import Canon.Lemmas.Manifold3.SeifertFibred.Extension
import Canon.Lemmas.Manifold3.SeifertFibred.IndexSum
import Canon.Lemmas.Manifold3.SeifertFibred.TubeOfFibred

/-!
# A homeomorphism of Seifert fibred spaces from one of the spaces of fibres

Let two closed oriented Seifert fibred spaces have homeomorphic spaces of fibres and sections off
corresponding finite sets, with tubes of one type over the points left out and one index there.
Then they are homeomorphic by a map that keeps the orientation and carries fibres to fibres: the
map of circle bundles given by the sections is extended over the cores of the tubes.

* `Manifold3.SeifertFibration.exists_fibrewise_homeomorph`: the homeomorphism.
-/

open Set Filter Topology Metric
open scoped Manifold

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
  {S : SeifertFibration M} {S' : SeifertFibration M'}

/-- A map that carries one positive open parametrisation about a point to a positive one carries
every positive parametrisation at the point to a positive one. -/
theorem IsPositiveAt.comp_of_parametrisation {φ ψ : ℂ × Circle → M} {a c : ℂ × Circle}
    (hφ : IsPositiveAt o φ a) (hφc : ContinuousAt φ a) (hψ : IsOpenEmbedding ψ) {g : M → M'}
    (hψp : IsPositiveAt o ψ c) (hgp : IsPositiveAt o' (g ∘ ψ) c) (hc : ψ c = φ a) :
    IsPositiveAt o' (g ∘ φ) a := by
  let e := hψ.toOpenPartialHomeomorph ψ
  let Z : ℂ × Circle → ℂ × Circle := fun b => e.symm (φ b)
  have hmem : φ a ∈ range ψ := ⟨c, hc⟩
  have hZa : Z a = c := by
    simp only [Z, ← hc, e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hnear : ∀ᶠ b in 𝓝 a, φ b ∈ range ψ := hφc.eventually (hψ.isOpen_range.mem_nhds hmem)
  have hψZ : ∀ b, φ b ∈ range ψ → ψ (Z b) = φ b := fun b hb =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv ψ hψ hb
  have hZc : ContinuousAt Z a := (e.symm.continuousAt (by simpa [e] using hmem)).comp hφc
  let f : ℂ × ℝ → ℂ × ℝ := fun v => coverInv c (Z (coverMap a v))
  have hf0 : f 0 = 0 := by simp [f, coverMap_zero, hZa, coverInv]
  have hfc : ContinuousAt f 0 := by
    rw [ContinuousAt, hf0]
    refine (tendsto_coverInv c).comp ?_
    rw [← hZa]
    exact hZc.tendsto.comp ((continuous_coverMap a).tendsto' 0 a (coverMap_zero a))
  have ht : Tendsto (coverMap a) (𝓝 0) (𝓝 a) :=
    (continuous_coverMap a).tendsto' 0 a (coverMap_zero a)
  have hop : IsOrientationPreservingAt f 0 :=
    IsPositiveAt.isOrientationPreservingAt_change hφc hψ hφ hψp hf0 hfc
      ((ht.eventually hnear).mono fun v hv => by
        simp only [f, coverMap_coverInv, hψZ _ hv])
  refine (IsPositiveAt.comp_cover (ψ := g ∘ ψ) (Z := Z) (f := f) (hZa.symm ▸ hgp) hf0
    (Eventually.of_forall fun v => by simp [f, hZa, coverMap_coverInv]) hop).congr ?_
  exact hnear.mono fun b hb => congrArg g (hψZ b hb)

omit [IsManifold (𝓡 3) 1 M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- An open tube shrunk radially. -/
theorem SeifertFibration.IsTube.comp_discMap {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    (h : S.IsTube p q φ) {ρ : ℝ} (hρ : 0 < ρ) :
    S.IsTube p q fun a => φ (discMap 0 ρ a.1, a.2) := by
  refine ⟨h.isOpenEmbedding.comp ((isOpenEmbedding_discMap 0 hρ).prodMap IsOpenEmbedding.id),
    h.isCoprime, h.ne_zero, fun a x => ?_⟩
  rw [h.rel_iff]
  refine exists_congr fun θ => ?_
  have key : tubeAct p q θ (discMap 0 ρ a.1, a.2) =
      (discMap 0 ρ (tubeAct p q θ a).1, (tubeAct p q θ a).2) :=
    Prod.ext (discMap_mul (u := θ ^ p) (mul_zero _) a.1).symm rfl
  rw [key]

/-- Shrinking radially keeps positivity at the centre. -/
theorem IsPositiveAt.comp_discMap {φ : ℂ × Circle → M} {w : Circle}
    (h : IsPositiveAt o φ (0, w)) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPositiveAt o (fun a => φ (discMap 0 ρ a.1, a.2)) (0, w) :=
  h.comp_radial (c := fun z => ρ * (√(1 + ‖z‖ ^ 2))⁻¹)
    (Eventually.of_forall fun z =>
      ⟨continuousAt_const.mul (ContinuousAt.inv₀ (by fun_prop) (by positivity)), by positivity⟩)
    (Eventually.of_forall fun a => by simp [discMap])

/-- Two tubes over corresponding charts are shrunk together into a given neighbourhood of their
common centre. -/
theorem SeifertFibration.IsTubeChart.exists_shrink_pair {f : Quotient S.fibres ≃ₜ Quotient S'.fibres}
    {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} {φ' : ℂ × Circle → M'} {j : ℂ → Quotient S.fibres}
    (h : S.IsTubeChart p q φ j) (hp : IsPositiveAt o φ (0, 1))
    (h' : S'.IsTubeChart p q φ' (f ∘ j)) (hp' : IsPositiveAt o' φ' (0, 1))
    {U : Set (Quotient S.fibres)} (hU : U ∈ 𝓝 (j 0)) :
    ∃ ψ ψ' i, S.IsTubeChart p q ψ i ∧ IsPositiveAt o ψ (0, 1) ∧
      S'.IsTubeChart p q ψ' (f ∘ i) ∧ IsPositiveAt o' ψ' (0, 1) ∧ i 0 = j 0 ∧ range i ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_ball.mem_iff.1
    (h.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds hU)
  obtain ⟨ρ, hρ, hρ1, hρr⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ρ ≤ r :=
    ⟨min 1 r, lt_min one_pos hr, min_le_left _ _, min_le_right _ _⟩
  have hψ := h.isTube.comp_discMap hρ
  have hψ' := h'.isTube.comp_discMap hρ
  obtain ⟨i, hi, hiψ, -⟩ := hψ.exists_chart
  have hij : ∀ a : ℂ × Circle, i (tubeProj p q a) = j (tubeProj p q (discMap 0 ρ a.1, a.2)) :=
    fun a => by rw [hiψ, h.fibreMk_eq]
  have hrad : ∀ a : ℂ × Circle, ‖tubeProj p q (discMap 0 ρ a.1, a.2)‖ < r := fun a => by
    rw [norm_tubeProj]
    have h1 : ‖discMap 0 ρ a.1‖ < ρ := mem_ball_zero_iff.1 (discMap_mem_ball 0 hρ a.1)
    exact (pow_le_of_le_one (norm_nonneg _) (h1.le.trans hρ1) h.isTube.ne_zero).trans_lt
      (h1.trans_le hρr)
  refine ⟨_, _, i, ⟨hψ, hi, hiψ⟩, hp.comp_discMap hρ, ⟨hψ', f.isOpenEmbedding.comp hi, fun a => ?_⟩,
    hp'.comp_discMap hρ, ?_, ?_⟩
  · rw [Function.comp_apply, hij]
    exact h'.fibreMk_eq _
  · have h0 : tubeProj p q ((0 : ℂ), (1 : Circle)) = 0 :=
      (tubeProj_eq_zero_iff h.isTube.ne_zero).2 rfl
    simpa [h0, discMap_zero] using hij (0, 1)
  · rintro _ ⟨v, rfl⟩
    obtain ⟨a, rfl⟩ := tubeProj_surjective (p := p) h.isTube.ne_zero v
    rw [hij]
    exact hrU (mem_ball_zero_iff.2 (hrad a))

variable [T2Space M] [T2Space M'] [CompactSpace M]

/-- **A homeomorphism over one of the spaces of fibres.** If the spaces of fibres are homeomorphic
and there are sections off corresponding finite sets, regular outside them, with tubes of one
type and one index at each point left out, then a homeomorphism keeps the orientation and carries
fibres to fibres. -/
theorem SeifertFibration.exists_fibrewise_homeomorph
    (f : Quotient S.fibres ≃ₜ Quotient S'.fibres) {E : Set (Quotient S.fibres)}
    {s : Quotient S.fibres → M} {s' : Quotient S'.fibres → M'}
    (hs : S.IsSectionOn univ E s) (hs' : S'.IsSectionOn univ (f '' E) s')
    (hreg : ∀ b ∉ E, b ∈ S.regularPart ∧ f b ∈ S'.regularPart)
    (htube : ∀ b ∈ E, ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (φ' : ℂ × Circle → M')
      (j : ℂ → Quotient S.fibres) (d : ℤ), S.IsTubeChart p q φ j ∧ IsPositiveAt o φ (0, 1) ∧
        j 0 = b ∧ S'.IsTubeChart p q φ' (f ∘ j) ∧ IsPositiveAt o' φ' (0, 1) ∧
        S.HasIndex o s b d ∧ S'.HasIndex o' s' (f b) d) :
    ∃ h : M ≃ₜ M', o.HomeomorphPreserves o' h ∧
      (∀ x y, S.fibres x y ↔ S'.fibres (h x) (h y)) ∧
        ∀ x, S'.fibreMk (h x) = f (S.fibreMk x) := by
  classical
  have := S.t2Space_fibreSpace
  have hfR : f '' (univ \ E) = univ \ f '' E := by
    rw [image_sdiff f.injective, image_univ, f.surjective.range_eq]
  -- the map off the points left out
  obtain ⟨h, k, hhc, -, hh, hk, hhs, hhp⟩ := S.exists_bundleMap
    TopManifold.boundary_eq_empty_of_chartedSpace TopManifold.boundary_eq_empty_of_chartedSpace
    o o' f (isOpen_univ.sdiff hs.finite.isClosed) (fun b hb => (hreg b hb.2).1)
    (by rintro _ ⟨b, hb, rfl⟩; exact (hreg b hb.2).2) hs.continuousOn hs.fibreMk_eq
    (hfR ▸ hs'.continuousOn) (hfR ▸ hs'.fibreMk_eq)
  -- tubes over pairwise disjoint discs
  obtain ⟨U, hU, hUd⟩ := hs.finite.t2_separation
  have hpair : ∀ b ∈ E, ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (φ' : ℂ × Circle → M')
      (j : ℂ → Quotient S.fibres), S.IsTubeChart p q φ j ∧ IsPositiveAt o φ (0, 1) ∧
        S'.IsTubeChart p q φ' (f ∘ j) ∧ IsPositiveAt o' φ' (0, 1) ∧ j 0 = b ∧ range j ⊆ U b ∧
        ∃ d, S.HasIndex o s b d ∧ S'.HasIndex o' s' (f b) d := fun b hb => by
    obtain ⟨p, q, φ, φ', j, d, hφ, hpos, rfl, hφ', hpos', hd, hd'⟩ := htube b hb
    obtain ⟨ψ, ψ', i, hψ, hψp, hψ', hψp', hi0, hiU⟩ :=
      hφ.exists_shrink_pair hpos hφ' hpos' ((hU _).2.mem_nhds (hU _).1)
    exact ⟨p, q, ψ, ψ', i, hψ, hψp, hψ', hψp', hi0, hiU, d, hd, hd'⟩
  choose p q φ φ' j hφ hpos hφ' hpos' hj0 hjU hd using hpair
  have hdis : ∀ b hb, ∀ v, v ≠ 0 → j b hb v ∈ univ \ E := fun b hb v hv => by
    refine ⟨trivial, fun hE => ?_⟩
    by_cases hbe : j b hb v = b
    · exact hv ((hφ b hb).isOpenEmbedding.injective (hbe.trans (hj0 b hb).symm))
    · exact disjoint_left.1 (hUd hb hE (Ne.symm hbe)) (hjU b hb (mem_range_self v)) (hU _).1
  have hmemR : ∀ b hb (a : ℂ × Circle), a.1 ≠ 0 → S.fibreMk (φ b hb a) ∈ univ \ E :=
    fun b hb a ha => by
      rw [← (hφ b hb).fibreMk_eq]
      exact hdis b hb _ fun h0 => ha ((tubeProj_eq_zero_iff (hφ b hb).isTube.ne_zero).1 h0)
  -- the extensions over the cores
  have hext : ∀ b (hb : b ∈ E), ∃ Φ : ℂ × Circle ≃ₜ ℂ × Circle,
      (∀ a, tubeProj (p b hb) (q b hb) (Φ a) = tubeProj (p b hb) (q b hb) a) ∧
      (∀ a, 1 ≤ ‖a.1‖ → φ' b hb (Φ a) = h (φ b hb a)) ∧
      ∀ a, IsPositiveAt o' (φ' b hb ∘ Φ) a := fun b hb => by
    obtain ⟨d, hd, hd'⟩ := hd b hb
    obtain ⟨δ, c, hδ, hsub, hc, hcs, hci⟩ :=
      (hφ b hb).exists_hasIndex (hpos b hb) hs univ_mem
    obtain ⟨δ', c', hδ', hsub', hc', hcs', hci'⟩ :=
      (hφ' b hb).exists_hasIndex (hpos' b hb) hs' univ_mem
    rw [hj0] at hci
    rw [Function.comp_apply, hj0] at hci'
    obtain ⟨r, hr, hrδ, hrδ'⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧ r ≤ δ' :=
      ⟨min δ δ', lt_min hδ hδ', min_le_left _ _, min_le_right _ _⟩
    have hle : closedBall (0 : ℂ) r \ {0} ⊆ closedBall 0 δ \ {0} :=
      sdiff_subset_sdiff_left (closedBall_subset_closedBall hrδ)
    have hle' : closedBall (0 : ℂ) r \ {0} ⊆ closedBall 0 δ' \ {0} :=
      sdiff_subset_sdiff_left (closedBall_subset_closedBall hrδ')
    have hw : Circle.winding (fun v => (c v).2) 0 r = Circle.winding (fun v => (c' v).2) 0 r := by
      rw [winding_snd_eq hr hrδ (hc.mono hsub), winding_snd_eq hr hrδ' (hc'.mono hsub'),
        hci.unique hd, hci'.unique hd']
    refine (hφ' b hb).exists_extension (hpos' b hb) (hφ b hb).isTube
      (hhc.mono ?_) ?_ (fun a ha => ?_) (fun a ha => ?_) hr
      (hc.mono (hle.trans hsub)) (hc'.mono (hle'.trans hsub'))
      (fun v hv => (hcs v (hsub (hle hv))).1) (fun v hv => (hcs' v (hsub' (hle' hv))).1)
      (fun v hv => ?_) hw one_pos
    · rintro _ ⟨a, ha, rfl⟩
      exact hmemR b hb a ha
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ he
      rw [← (hh _ (hmemR b hb a ha)).2, he, (hh _ (hmemR b hb a' ha')).2]
    · rw [(hh _ (hmemR b hb a ha)).1, ← (hφ b hb).fibreMk_eq]
      rfl
    · obtain ⟨ψ, e, hψ, hψe, -, -, hψp⟩ := hhp _ (hmemR b hb a ha)
      exact IsPositiveAt.comp_of_parametrisation ((hφ b hb).isTube.isPositiveAt_of_isPositiveAt
        (hpos b hb) a) (hφ b hb).isTube.isOpenEmbedding.continuous.continuousAt
        hψ.isOpenEmbedding (hψp e).1 (hψp e).2 hψe
    · rw [(hcs v (hsub (hle hv))).2, hhs _ (hsub (hle hv)), (hcs' v (hsub' (hle' hv))).2]
      rfl
  choose Φ hΦp hΦh hΦpos using hext
  -- the map
  let P : M → Prop := fun x => ∃ (b : Quotient S.fibres) (hb : b ∈ E), x ∈ range (φ b hb)
  obtain ⟨H, hHt, hHo⟩ : ∃ H : M → M', (∀ b hb a, H (φ b hb a) = φ' b hb (Φ b hb a)) ∧
      ∀ x, ¬ P x → H x = h x := by
    refine ⟨fun x => if hx : P x then
      φ' hx.choose hx.choose_spec.choose (Φ hx.choose hx.choose_spec.choose
        hx.choose_spec.choose_spec.choose) else h x, fun b hb a => ?_, fun x hx => dif_neg hx⟩
    have hx : P (φ b hb a) := ⟨b, hb, a, rfl⟩
    simp only [dif_pos hx]
    have key : ∀ b₁ hb₁ a₁, φ b₁ hb₁ a₁ = φ b hb a →
        φ' b₁ hb₁ (Φ b₁ hb₁ a₁) = φ' b hb (Φ b hb a) := by
      intro b₁ hb₁ a₁ he
      obtain rfl : b₁ = b := by
        by_contra hne
        have h1 := (hφ b₁ hb₁).fibreMk_eq a₁
        rw [he, ← (hφ b hb).fibreMk_eq] at h1
        exact disjoint_left.1 (hUd hb₁ hb hne) (hjU b₁ hb₁ ⟨_, h1⟩) (hjU b hb ⟨_, rfl⟩)
      rw [(hφ b₁ hb₁).isTube.isOpenEmbedding.injective he]
    exact key _ _ _ hx.choose_spec.choose_spec.choose_spec
  have hHh : ∀ b hb (a : ℂ × Circle), 1 ≤ ‖a.1‖ → H (φ b hb a) = h (φ b hb a) :=
    fun b hb a ha => (hHt b hb a).trans (hΦh b hb a ha)
  have hout : ∀ x, ¬ P x → S.fibreMk x ∈ univ \ E := fun x hx => by
    refine ⟨trivial, fun hE => hx ⟨_, hE, ?_⟩⟩
    obtain ⟨a, ha, -⟩ := (hφ _ hE).exists_eq (x := x) (hj0 _ hE).symm
    exact ⟨a, ha⟩
  have hHf : ∀ x, S'.fibreMk (H x) = f (S.fibreMk x) := fun x => by
    by_cases hx : P x
    · obtain ⟨b, hb, a, rfl⟩ := hx
      rw [hHt, ← (hφ' b hb).fibreMk_eq, hΦp, ← (hφ b hb).fibreMk_eq]
      rfl
    · rw [hHo x hx, (hh x (hout x hx)).1]
  have hinj : Function.Injective H := fun x y hxy => by
    have hb : S.fibreMk x = S.fibreMk y := f.injective (by rw [← hHf, ← hHf, hxy])
    by_cases hx : P x
    · obtain ⟨b, hb', a, rfl⟩ := hx
      obtain ⟨a', rfl, -⟩ := (hφ b hb').exists_eq (x := y)
        (hb.symm.trans ((hφ b hb').fibreMk_eq a).symm)
      rw [hHt, hHt] at hxy
      exact congrArg _ ((Φ b hb').injective ((hφ' b hb').isTube.isOpenEmbedding.injective hxy))
    · have hy : ¬ P y := by
        rintro ⟨b, hb', a, rfl⟩
        obtain ⟨a', ha', -⟩ := (hφ b hb').exists_eq (x := x)
          (hb.trans ((hφ b hb').fibreMk_eq a).symm)
        exact hx ⟨b, hb', a', ha'⟩
      rw [hHo x hx, hHo y hy] at hxy
      rw [← (hh x (hout x hx)).2, hxy, (hh y (hout y hy)).2]
  have hsurj : Function.Surjective H := fun y => by
    by_cases hy : ∃ b hb v, j b hb v = f.symm (S'.fibreMk y)
    · obtain ⟨b, hb, v, hv⟩ := hy
      obtain ⟨a, ha, -⟩ := (hφ' b hb).exists_eq (x := y) (v := v) (by
        rw [Function.comp_apply, hv, f.apply_symm_apply])
      exact ⟨φ b hb ((Φ b hb).symm a), by rw [hHt, (Φ b hb).apply_symm_apply, ha]⟩
    · have hyR : S'.fibreMk y ∈ f '' (univ \ E) := by
        refine ⟨f.symm (S'.fibreMk y), ⟨trivial, fun hE => hy ⟨_, hE, 0, hj0 _ hE⟩⟩,
          f.apply_symm_apply _⟩
      refine ⟨k y, ?_⟩
      rw [hHo, (hk y hyR).2]
      rintro ⟨b, hb, a, ha⟩
      exact hy ⟨b, hb, _, by rw [(hφ b hb).fibreMk_eq a, ha, (hk y hyR).1]⟩
  -- off the closed tubes of radius one
  let K : Set M := ⋃ b : E, φ b b.2 '' (closedBall 0 1 ×ˢ univ)
  have hK : IsClosed K := by
    have := hs.finite.to_subtype
    exact isClosed_iUnion_of_finite fun b => (((isCompact_closedBall _ _).prod
      isCompact_univ).image (hφ b b.2).isTube.isOpenEmbedding.continuous).isClosed
  have hfar : ∀ x ∉ K, S.fibreMk x ∈ univ \ E ∧ H x = h x := fun x hx => by
    by_cases hP : P x
    · obtain ⟨b, hb, a, rfl⟩ := hP
      have ha : 1 < ‖a.1‖ := not_le.1 fun hle => hx
        (mem_iUnion.2 ⟨⟨b, hb⟩, a, ⟨mem_closedBall_zero_iff.2 hle, trivial⟩, rfl⟩)
      exact ⟨hmemR b hb a (norm_pos_iff.1 (one_pos.trans ha)), hHh b hb a ha.le⟩
    · exact ⟨hout x hP, hHo x hP⟩
  have hinK : ∀ x ∈ K, ∃ b hb a, φ b hb a = x := fun x hx => by
    obtain ⟨⟨b, hb⟩, a, -, ha⟩ := mem_iUnion.1 hx
    exact ⟨b, hb, a, ha⟩
  have hRo : IsOpen (S.fibreMk ⁻¹' (univ \ E)) :=
    (isOpen_univ.sdiff hs.finite.isClosed).preimage S.continuous_fibreMk
  have hcont : Continuous H := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨b, hb, a, rfl⟩ := hinK x hx
      exact continuousAt_of_parametrisation (φ' := φ' b hb ∘ Φ b hb)
        (hφ b hb).isTube.isOpenEmbedding
        ((hφ' b hb).isTube.isOpenEmbedding.comp (Φ b hb).isOpenEmbedding)
        (hHt b hb) (mem_range_self a)
    · exact (hhc.continuousAt (hRo.mem_nhds (hfar x hx).1)).congr
        (eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hx) fun z hz => (hfar z hz).2.symm)
  let Hh : M ≃ₜ M' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H ⟨hinj, hsurj⟩)
    hcont
  refine ⟨Hh, homeomorphPreserves_of_isPositiveAt fun x => ?_, fun x y => ?_, hHf⟩
  · by_cases hx : x ∈ K
    · obtain ⟨b, hb, a, rfl⟩ := hinK x hx
      refine ⟨φ b hb, univ, a, isOpen_univ, trivial,
        (hφ b hb).isTube.isOpenEmbedding.continuous.continuousOn,
        (hφ b hb).isTube.isOpenEmbedding.injective.injOn, rfl,
        (hφ b hb).isTube.isPositiveAt_of_isPositiveAt (hpos b hb) a, ?_⟩
      exact (hΦpos b hb a).congr (Eventually.of_forall fun z => (hHt b hb z).symm)
    · obtain ⟨ψ, e, hψ, rfl, -, -, hψp⟩ := hhp x (hfar x hx).1
      refine ⟨ψ, univ, e, isOpen_univ, trivial, hψ.isOpenEmbedding.continuous.continuousOn,
        hψ.isOpenEmbedding.injective.injOn, rfl, (hψp e).1, (hψp e).2.congr ?_⟩
      exact (hψ.isOpenEmbedding.continuous.continuousAt.eventually
        (hK.isOpen_compl.mem_nhds hx)).mono fun z hz => (hfar _ hz).2.symm
  · show S.fibres.r x y ↔ S'.fibres.r (H x) (H y)
    rw [← S.fibreMk_eq_iff, ← S'.fibreMk_eq_iff, hHf, hHf, f.injective.eq_iff]

end Manifold3
