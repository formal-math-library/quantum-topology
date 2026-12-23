/-
Seifert fibrations over the sphere with at most two exceptional fibres.
-/
import Canon.Lemmas.Export.Surgery.SeifertTube
import Canon.Lemmas.Manifold3.SeifertFibred.Invariants
import Canon.Lemmas.Manifold3.SeifertIsotopy.LinearFilling
import Canon.Lemmas.Manifold3.SeifertIsotopy.SectionAbsorb
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Fibrations over the sphere with at most two exceptional fibres

Over the Riemann sphere, regular off `0` and `∞`, a section exists off these two points.  The
product over it and the linear tubes about the two fibres exhibit the manifold as two solid tori
glued to the thickened torus along linear curves, so it is the 3-sphere, a lens space or
`S² × S¹`.

## Main results

* `Manifold3.SeifertFibration.exists_change_sphereChart`: changes of the charts are positive.
* `Manifold3.SeifertFibration.exists_isSectionOn_pair`: the section.
* `Manifold3.SeifertFibration.sphere_or_lensSpace_or_product`: the three cases.
-/

open Set Filter Topology Metric
open Canon.Models.RiemannSphereOnePoint (sphereInv sphereInvHomeomorph sphereInv_coe_of_ne
  sphereInv_sphereInv sphereInv_zero)
open scoped Manifold
open Jordan (dir)

namespace Manifold3.SeifertFibration

/-- The two coordinates of the sphere. -/
theorem isOpenEmbedding_of_mem_coordinates {H : ℂ → OnePoint ℂ}
    (hH : H = (↑) ∨ H = sphereInv ∘ (↑)) : IsOpenEmbedding H := by
  rcases hH with rfl | rfl
  · exact OnePoint.isOpenEmbedding_coe
  · exact sphereInvHomeomorph.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

/-- The change between two coordinates of the sphere composed with positive embeddings is
positive. -/
theorem exists_change_sphereChart {D D' : ℂ → ℂ} (hD : IsOpenEmbedding D)
    (hD' : IsOpenEmbedding D') (hDp : ∀ v, IsOrientationPreservingAt D v)
    (hD'p : ∀ v, IsOrientationPreservingAt D' v) {H H' : ℂ → OnePoint ℂ}
    (hH : H = (↑) ∨ H = sphereInv ∘ (↑)) (hH' : H' = (↑) ∨ H' = sphereInv ∘ (↑)) {v : ℂ}
    (hv : H (D v) ∈ range (H' ∘ D')) :
    ∃ (U : Set ℂ) (G : ℂ → ℂ), IsOpen U ∧ v ∈ U ∧ ContinuousOn G U ∧
      (∀ w ∈ U, H' (D' (G w)) = H (D w)) ∧ IsOrientationPreservingAt G v := by
  have hHe := isOpenEmbedding_of_mem_coordinates hH
  have hd : IsOpenEmbedding (H' ∘ D') := (isOpenEmbedding_of_mem_coordinates hH').comp hD'
  let ed := hd.toOpenPartialHomeomorph (H' ∘ D')
  set U := (H ∘ D) ⁻¹' range (H' ∘ D')
  have hU : IsOpen U := hd.isOpen_range.preimage (hHe.comp hD).continuous
  let G : ℂ → ℂ := ed.symm ∘ H ∘ D
  have hG : ∀ w ∈ U, H' (D' (G w)) = H (D w) := by
    rintro w ⟨z, hz⟩
    show (H' ∘ D') (ed.symm ((H ∘ D) w)) = (H ∘ D) w
    rw [← hz, show ed.symm ((H' ∘ D') z) = z from hd.toOpenPartialHomeomorph_left_inv]
  have hGc : ContinuousOn G U := ed.continuousOn_symm.comp (hHe.comp hD).continuous.continuousOn
    fun w (hw : (H ∘ D) w ∈ range (H' ∘ D')) => by
      show (H ∘ D) w ∈ ed.target
      simpa [ed] using hw
  refine ⟨U, G, hU, hv, hGc, hG, ?_⟩
  have hDG : IsOrientationPreservingAt (D' ∘ G) v := by
    by_cases hsame : H' = H
    · subst hsame
      exact (hDp v).congr (eventuallyEq_of_mem (hU.mem_nhds hv) fun w hw =>
        ((isOpenEmbedding_of_mem_coordinates hH).injective (hG w hw)).symm)
    · have hinv : ∀ w ∈ U, D w ≠ 0 ∧ D' (G w) = (D w)⁻¹ := fun w hw => by
        have h1 : ((D' (G w) : ℂ) : OnePoint ℂ) = sphereInv (D w : ℂ) := by
          have h := hG w hw
          rcases hH with rfl | rfl <;> rcases hH' with rfl | rfl
          · exact absurd rfl hsame
          · simpa [sphereInv_sphereInv] using congrArg sphereInv h
          · exact h
          · exact absurd rfl hsame
        have h0 : D w ≠ 0 := fun h0 => by simp [h0] at h1
        rw [sphereInv_coe_of_ne h0] at h1
        exact ⟨h0, OnePoint.coe_injective h1⟩
      have hK : IsOrientationPreservingAt (fun z : ℂ => z⁻¹) (D v) :=
        Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_inv (hinv v hv).1)
          (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 (hinv v hv).1)))
          ((isOpen_ne.eventually_mem (hinv v hv).1).mono fun z hz => continuousAt_inv₀ hz)
      exact (hK.comp (hDp v)).congr (eventuallyEq_of_mem (hU.mem_nhds hv)
        fun w hw => (hinv w hw).2.symm)
  exact hDG.of_comp_left (hD'p _) isOpen_univ hD'.continuous.continuousOn hD'.injective.injOn
    (mem_univ _) (hGc.continuousAt (hU.mem_nhds hv))

/-- `t / √(1 + t²)` orders the non-negative numbers as they are. -/
theorem div_sqrt_le_div_sqrt_iff {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) :
    (t / √(1 + t ^ 2) ≤ k / √(1 + k ^ 2) ↔ t ≤ k) ∧
      (t / √(1 + t ^ 2) < k / √(1 + k ^ 2) ↔ t < k) := by
  have key : ∀ {t k : ℝ}, 0 ≤ t → t < k → t / √(1 + t ^ 2) < k / √(1 + k ^ 2) := by
    intro t k ht htk
    have hk : 0 ≤ k := ht.trans htk.le
    rw [div_lt_div_iff₀ (by positivity) (by positivity),
      ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  refine ⟨⟨fun h => not_lt.1 fun hlt => (key hk hlt).not_ge h, fun h => ?_⟩,
    ⟨fun h => not_le.1 fun hle => ?_, key ht⟩⟩
  · rcases h.eq_or_lt with rfl | h
    exacts [le_rfl, (key ht h).le]
  · rcases hle.eq_or_lt with rfl | hle
    exacts [lt_irrefl _ h, (key hk hle).not_gt h]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {S : SeifertFibration M}

omit [IsManifold (𝓡 3) 1 M] [T2Space M] in
/-- Over the sphere a section exists off two points outside which all fibres are regular. -/
theorem exists_isSectionOn_pair (ψ : Quotient S.fibres ≃ₜ OnePoint ℂ)
    (hψ : ∀ b, b ∉ S.regularPart →
      ψ b = ((0 : ℂ) : OnePoint ℂ) ∨ ψ b = OnePoint.infty) :
    ∃ F s, S.IsSectionOn univ F s ∧
      F ⊆ {ψ.symm ((0 : ℂ) : OnePoint ℂ), ψ.symm OnePoint.infty} := by
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace hM
  have := S.t2Space_fibreSpace
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  let H : Fin 2 → ℂ → OnePoint ℂ := ![(↑), sphereInv ∘ (↑)]
  have hH : ∀ i, IsOpenEmbedding (H i) := fun i => by
    refine isOpenEmbedding_of_mem_coordinates ?_
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  choose p q φ ρ hρ hT hfib using fun i => S.exists_adapted_tube hM
    (ψ.symm.isOpenEmbedding.comp (hH i))
  let j : Fin 2 → ℂ → Quotient S.fibres := fun i => (ψ.symm ∘ H i) ∘ discMap 0 (ρ i)
  have hj : ∀ i, IsOpenEmbedding (j i) := fun i =>
    (ψ.symm.isOpenEmbedding.comp (hH i)).comp (isOpenEmbedding_discMap 0 (hρ i))
  have hj0 : ∀ i, j i 0 = ψ.symm (H i 0) := fun i => by simp [j, discMap_zero]
  have hH0 : H 0 0 = ((0 : ℂ) : OnePoint ℂ) ∧ H 1 0 = OnePoint.infty :=
    ⟨rfl, by simp [H]⟩
  have hdet : ∀ i, ∃ a c : ℤ, a * q i - c * p i = 1 := fun i => by
    obtain ⟨x, y, hxy⟩ := (hT i).isCoprime
    exact ⟨y, -x, by linear_combination hxy⟩
  choose a c hac using hdet
  have hne : ∀ v ≠ 0, j 0 v ≠ j 0 0 := fun v hv h => hv ((hj 0).injective h)
  have hne' : ∀ v, j 0 v ≠ j 1 0 := fun v h => by
    rw [hj0, hH0.2] at h
    exact OnePoint.coe_ne_infty _ (ψ.symm.injective h)
  obtain ⟨F, s, hs, hF, -⟩ := S.exists_isSectionOn_univ hM
    (fun E hE => by
      rw [compl_eq_univ_sdiff]
      exact SurfaceHomogeneous.isPreconnected_diff_finite isOpen_univ isPreconnected_univ hE)
    hT hj (fun i x => ((hfib i) x).symm)
    (fun i k h => by
      fin_cases i <;> fin_cases k
      exacts [rfl, (hne' 0 h).elim, (hne' 0 h.symm).elim, rfl])
    hac
    (fun b hb => by
      rcases hψ b hb with h | h
      · exact ⟨0, by rw [hj0, hH0.1, ← h, ψ.symm_apply_apply]⟩
      · exact ⟨1, by rw [hj0, hH0.2, ← h, ψ.symm_apply_apply]⟩)
    (x₀ := j 0 (1 / 2)) fun i => by
      fin_cases i
      exacts [(hne _ (by norm_num)).symm, (hne' _).symm]
  have hF' : ∀ b ∈ F, b = j 0 0 ∨ b = j 1 0 ∨ b = j 0 (1 / 2) := fun b hb => by
    rcases hF hb with ⟨i, rfl⟩ | h
    · fin_cases i
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · exact Or.inr (Or.inr h)
  have hch : S.IsTubeChart (p 0) (q 0) (φ 0) (j 0) :=
    ⟨hT 0, hj 0, fun x => ((hfib 0) x).symm⟩
  obtain ⟨s', hs'⟩ := hch.exists_isSectionOn_gather hs one_pos fun v hv hv' => by
    rw [mem_sphere_zero_iff_norm] at hv
    rcases hF' _ hv' with h | h | h
    · exact hne v (fun h0 => by simp [h0] at hv) h
    · exact hne' v h
    · rw [(hj 0).injective h] at hv
      norm_num at hv
  refine ⟨_, s', hs', ?_⟩
  rintro b (rfl | ⟨hb, hb'⟩)
  · exact Or.inl ((hj0 0).trans (congrArg ψ.symm hH0.1))
  · rcases hF' b hb with rfl | rfl | rfl
    · exact absurd ⟨0, mem_closedBall_self zero_le_one, rfl⟩ hb'
    · exact Or.inr ((hj0 1).trans (congrArg ψ.symm hH0.2))
    · exact absurd ⟨1 / 2, by rw [mem_closedBall_zero_iff]; norm_num, rfl⟩ hb'

/-- **Two exceptional fibres.** A closed oriented manifold with a Seifert fibration over the
sphere that is regular off two fibres is the 3-sphere, a lens space or `S² × S¹`. -/
theorem sphere_or_lensSpace_or_product (o : Manifold.Orientation (𝓡 3) M)
    (ψ : Quotient S.fibres ≃ₜ OnePoint ℂ)
    (hψ : ∀ b, b ∉ S.regularPart →
      ψ b = ((0 : ℂ) : OnePoint ℂ) ∨ ψ b = OnePoint.infty) :
    Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  classical
  obtain ⟨E, s, hs, hE⟩ := exists_isSectionOn_pair ψ hψ
  have := S.t2Space_fibreSpace
  set R : Set (Quotient S.fibres) :=
    ({ψ.symm ((0 : ℂ) : OnePoint ℂ), ψ.symm OnePoint.infty} : Set (Quotient S.fibres))ᶜ with hR
  have hmemR : ∀ x : OnePoint ℂ, x ≠ ((0 : ℂ) : OnePoint ℂ) → x ≠ OnePoint.infty →
      ψ.symm x ∈ R := fun x h0 h1 => by
    simp only [hR, mem_compl_iff, mem_insert_iff, mem_singleton_iff, ψ.symm.injective.eq_iff]
    tauto
  -- the product
  let P : Set (ℂ → Quotient S.fibres) := {c | ∃ (H : ℂ → OnePoint ℂ) (D : ℂ → ℂ),
    (H = (↑) ∨ H = sphereInv ∘ (↑)) ∧ IsOpenEmbedding D ∧
      (∀ v, IsOrientationPreservingAt D v) ∧ c = ψ.symm ∘ H ∘ D}
  have htrans : ∀ (z : ℂ) {r : ℝ} (hr : 0 < r) v,
      IsOrientationPreservingAt (discMap z r) v := fun z r hr v => by
    have h := isOrientationPreservingAt_iff_zero.1 (Export.isOrientationPreservingAt_discMap hr v)
    refine isOrientationPreservingAt_iff_zero.2 (h.congr (Eventually.of_forall fun w => ?_))
    simp [discMap]
  obtain ⟨F, hFc, hFi, hFmk, hF1, hFs, hFp⟩ := Export.exists_positiveProduct (P := P) (R := R)
    (s := s) o
    (by
      rintro _ ⟨H, D, hH, hD, -, rfl⟩
      exact ψ.symm.isOpenEmbedding.comp ((isOpenEmbedding_of_mem_coordinates hH).comp hD))
    (fun b O hO => by
      obtain ⟨H, hH, z, hz⟩ : ∃ H : ℂ → OnePoint ℂ, (H = (↑) ∨ H = sphereInv ∘ (↑)) ∧
          ∃ z, H z = ψ b := by
        rcases eq_or_ne (ψ b) OnePoint.infty with h | h
        · exact ⟨_, Or.inr rfl, 0, by simp [h]⟩
        · obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h
          exact ⟨_, Or.inl rfl, z, hz⟩
      have hzb : ψ.symm (H z) = b := by rw [hz, ψ.symm_apply_apply]
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ((ψ.symm.continuous.comp
        (isOpenEmbedding_of_mem_coordinates hH).continuous).continuousAt.preimage_mem_nhds
          (hzb.symm ▸ hO : O ∈ 𝓝 (ψ.symm (H z))))
      refine ⟨_, ⟨H, discMap z r, hH, isOpenEmbedding_discMap z hr, htrans z hr, rfl⟩, ?_, ?_⟩
      · simp [discMap_zero, hzb]
      · rintro _ ⟨v, rfl⟩
        exact hsub (discMap_mem_ball z hr v))
    (by
      rintro _ ⟨H, D, hH, hD, hDp, rfl⟩ _ ⟨H', D', hH', hD', hD'p, rfl⟩ v ⟨w, hw⟩
      obtain ⟨U, G, hU, hv, hGc, hG, hGo⟩ := exists_change_sphereChart hD hD' hDp hD'p hH hH'
        (v := v) ⟨w, ψ.symm.injective hw⟩
      exact ⟨U, G, hU, hv, hGc, fun w hw => congrArg ψ.symm (hG w hw), hGo⟩)
    (((finite_singleton _).insert _).isClosed.isOpen_compl)
    (fun b hb => by_contra fun hb' => hb (by
      rcases hψ b hb' with h | h
      exacts [Or.inl (by rw [← h, ψ.symm_apply_apply]),
        Or.inr (by rw [mem_singleton_iff, ← h, ψ.symm_apply_apply])]))
    (hs.continuousOn.mono fun b hb => ⟨trivial, fun h => hb (hE h)⟩)
    (fun b hb => hs.fibreMk_eq b ⟨trivial, fun h => hb (hE h)⟩)
  -- the two tubes
  have htube : ∀ e ∈ P, IsOpenEmbedding e → (∀ v ≠ 0, e v ∈ R) →
      ∃ (κ : ℝ) (a p d : ℤ) (q : ℕ) (τ : Circle × closedBall (0 : ℂ) 1 → M), 0 < κ ∧
        IsCoprime (q : ℤ) d ∧ a * q - d * p = 1 ∧ IsClosedEmbedding τ ∧
        range τ = S.fibreMk ⁻¹' (e '' closedBall 0 κ) ∧
        (∀ x, ‖(x.2 : ℂ)‖ < 1 → S.fibreMk (τ x) ∈ e '' ball 0 κ) ∧
        ∀ z w : Circle, τ (z, ⟨w, mem_closedBall_zero_iff.2 (Circle.norm_coe w).le⟩) =
          F (e ((κ : ℂ) * ((w ^ q * z ^ (-p) : Circle) : ℂ)), w ^ (-d) * z ^ a) := by
    intro e he hee heR
    obtain ⟨p₁, q, φ₁, ρ, hρ, hφ₁, hfib⟩ := S.exists_adapted_tube
      (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3)) hee
    obtain ⟨p', φ, h, hpos⟩ := (show S.IsTubeChart p₁ q φ₁ (e ∘ discMap 0 ρ) from
      ⟨hφ₁, hee.comp (isOpenEmbedding_discMap 0 hρ), fun a => (hfib a).symm⟩).exists_positive o
    obtain ⟨δ, c', -, -, -, -, hci⟩ := h.exists_hasIndex hpos hs univ_mem
    rw [Function.comp_apply, discMap_zero] at hci
    obtain ⟨κ, a, p, τ, hκ, hdet, hτ, hτr, hτo, hτb⟩ := Export.exists_productTube hFc hFi hFmk hF1
      hee heR (fun a ha => hFp e he a ha) hs hci h (by simp [discMap_zero])
    exact ⟨κ, a, p, _, q, τ, hκ, ⟨a, -p, by linear_combination hdet⟩, hdet, hτ, hτr, hτo, hτb⟩
  let e₀ : ℂ → Quotient S.fibres := ψ.symm ∘ (↑) ∘ id
  obtain ⟨κ₀, a₀, p₀, d₀, q₀, τ₀, hκ₀, hc₀, hdet₀, hτ₀, hτ₀r, hτ₀o, hτ₀b⟩ := htube e₀
    ⟨_, id, Or.inl rfl, IsOpenEmbedding.id, fun v => isOrientationPreservingAt_id v, rfl⟩
    (ψ.symm.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp IsOpenEmbedding.id))
    fun v hv => hmemR _ (fun h => hv (OnePoint.coe_injective h)) (OnePoint.coe_ne_infty _)
  have hρ : (0 : ℝ) < κ₀⁻¹ := inv_pos.2 hκ₀
  let e₁ : ℂ → Quotient S.fibres := ψ.symm ∘ (sphereInv ∘ (↑)) ∘ discMap 0 κ₀⁻¹
  have hD0 : ∀ v : ℂ, v ≠ 0 → discMap 0 κ₀⁻¹ v ≠ 0 := fun v hv h =>
    hv ((isOpenEmbedding_discMap 0 hρ).injective (h.trans (discMap_zero 0 κ₀⁻¹).symm))
  obtain ⟨κ₁, a₁, p₁, d₁, q₁, τ₁, hκ₁, hc₁, hdet₁, hτ₁, hτ₁r, hτ₁o, hτ₁b⟩ := htube e₁
    ⟨_, _, Or.inr rfl, isOpenEmbedding_discMap 0 hρ, fun v => htrans 0 hρ v, rfl⟩
    (ψ.symm.isOpenEmbedding.comp ((sphereInvHomeomorph.isOpenEmbedding.comp
      OnePoint.isOpenEmbedding_coe).comp (isOpenEmbedding_discMap 0 hρ)))
    fun v hv => by
      simp only [e₁, Function.comp_apply, sphereInv_coe_of_ne (hD0 v hv)]
      exact hmemR _ (fun h => inv_ne_zero (hD0 v hv) (OnePoint.coe_injective h))
        (OnePoint.coe_ne_infty _)
  -- the radii
  obtain ⟨r₁, hr₁def⟩ : ∃ r : ℝ, r = κ₀⁻¹ * (κ₁ / √(1 + κ₁ ^ 2)) := ⟨_, rfl⟩
  have hr₁ : 0 < r₁ := by rw [hr₁def]; positivity
  have hr₁lt : r₁ < κ₀⁻¹ := by
    rw [hr₁def]
    refine mul_lt_of_lt_one_right hρ ((div_lt_one (by positivity)).2 ?_)
    exact (Real.lt_sqrt hκ₁.le).2 (by linarith)
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = r₁⁻¹ := ⟨_, rfl⟩
  have hb : κ₀ < b := by
    rw [hbdef, ← inv_inv κ₀]
    exact (inv_lt_inv₀ hρ hr₁).2 hr₁lt
  have hb0 : 0 < b := hκ₀.trans hb
  have hdisc : ∀ v : ℂ, (‖discMap 0 κ₀⁻¹ v‖ ≤ r₁ ↔ ‖v‖ ≤ κ₁) ∧
      (‖discMap 0 κ₀⁻¹ v‖ < r₁ ↔ ‖v‖ < κ₁) := fun v => by
    rw [Export.norm_discMap v hρ, hr₁def, mul_le_mul_iff_right₀ hρ, mul_lt_mul_iff_right₀ hρ]
    exact div_sqrt_le_div_sqrt_iff (norm_nonneg v) hκ₁.le
  have he₁ : ∀ u : Circle, e₁ ((κ₁ : ℂ) * u) =
      ψ.symm (((b : ℂ) * ((u⁻¹ : Circle) : ℂ) : ℂ) : OnePoint ℂ) := fun u => by
    have h1 : discMap 0 κ₀⁻¹ ((κ₁ : ℂ) * u) = (r₁ : ℂ) * u := by
      simp [discMap, Circle.norm_coe, abs_of_pos hκ₁, hr₁def]
      ring
    simp only [e₁, Function.comp_apply, h1,
      sphereInv_coe_of_ne (mul_ne_zero (Complex.ofReal_ne_zero.2 hr₁.ne') (Circle.coe_ne_zero u)),
      hbdef, Complex.ofReal_inv, Circle.coe_inv, mul_inv]
  -- the thickened torus
  let l : ℝ → ℝ := fun t => κ₀ + (b - κ₀) * ((t - 1 / 4) / (7 / 4))
  let h : AnnulusFilling.annulus → ℂ := fun x => ((l ‖(x : ℂ)‖ / ‖(x : ℂ)‖ : ℝ) : ℂ) * (x : ℂ)
  have hl : ∀ t, 1 / 4 ≤ t → t ≤ 2 → κ₀ ≤ l t ∧ l t ≤ b := fun t h1 h2 => by
    have h3 : 0 ≤ (t - 1 / 4) / (7 / 4) ∧ (t - 1 / 4) / (7 / 4) ≤ 1 := by
      constructor <;> [positivity; linarith]
    constructor <;> simp only [l] <;> nlinarith
  have hxl : ∀ x : AnnulusFilling.annulus, 1 / 4 ≤ ‖(x : ℂ)‖ ∧ ‖(x : ℂ)‖ ≤ 2 := fun x =>
    ⟨AnnulusFilling.quarter_le_norm x, AnnulusFilling.norm_le_two x⟩
  have hhn : ∀ x, ‖h x‖ = l ‖(x : ℂ)‖ := fun x => by
    obtain ⟨h1, h2⟩ := hxl x
    simp only [h, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_div, abs_norm, div_mul_cancel₀ _ (by linarith),
      abs_of_nonneg (hκ₀.le.trans (hl _ h1 h2).1)]
  have hhc : Continuous h := by
    have hn : Continuous fun x : AnnulusFilling.annulus => ‖(x : ℂ)‖ := by fun_prop
    refine (Complex.continuous_ofReal.comp ?_).mul continuous_subtype_val
    exact (by fun_prop : Continuous fun x : AnnulusFilling.annulus => l ‖(x : ℂ)‖).div hn
      fun x => ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hxl x).1).ne'
  have hhi : Function.Injective h := fun x y e => by
    have h1 := congrArg norm e
    rw [hhn, hhn] at h1
    have h2 : ‖(x : ℂ)‖ = ‖(y : ℂ)‖ := by
      have := mul_left_cancel₀ (sub_pos.2 hb).ne' (add_left_cancel h1)
      linarith
    simp only [h, h2] at e
    refine Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (div_ne_zero ?_ ?_)) e)
    · exact (hκ₀.trans_le (hl _ (hxl y).1 (hxl y).2).1).ne'
    · exact ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hxl y).1).ne'
  have hhs : ∀ v : ℂ, κ₀ ≤ ‖v‖ → ‖v‖ ≤ b → ∃ x, h x = v := fun v h1 h2 => by
    obtain ⟨t, htd⟩ : ∃ t : ℝ, t = 1 / 4 + 7 / 4 * ((‖v‖ - κ₀) / (b - κ₀)) := ⟨_, rfl⟩
    have hq : 0 ≤ (‖v‖ - κ₀) / (b - κ₀) ∧ (‖v‖ - κ₀) / (b - κ₀) ≤ 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    have ht : 1 / 4 ≤ t ∧ t ≤ 2 := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    have hn : ‖(t : ℂ) * (dir v : ℂ)‖ = t := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, Real.norm_eq_abs, mul_one,
        abs_of_nonneg (by linarith [ht.1])]
    refine ⟨⟨(t : ℂ) * (dir v : ℂ), mem_closedBall_zero_iff.2 (hn.le.trans ht.2), fun hh => ?_⟩,
      ?_⟩
    · rw [mem_ball_zero_iff, hn] at hh
      linarith [ht.1]
    have hlt : l t = ‖v‖ := by
      simp only [l, htd]
      field_simp [(sub_pos.2 hb).ne']
      ring
    simp only [h, hn, hlt]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith [ht.1]),
      Jordan.norm_mul_dir (norm_pos_iff.1 (hκ₀.trans_le h1))]
  let bs : AnnulusFilling.annulus → Quotient S.fibres := fun x => ψ.symm ((h x : ℂ) : OnePoint ℂ)
  have hbR : ∀ x, bs x ∈ R := fun x => hmemR _ (fun h0 => by
    have h1 := congrArg norm (OnePoint.coe_injective h0)
    rw [hhn, norm_zero] at h1
    linarith [(hl _ (hxl x).1 (hxl x).2).1]) (OnePoint.coe_ne_infty _)
  let j : AnnulusFilling.annulus × Circle → M := fun x => F (bs x.1, x.2)
  have hjmk : ∀ x, S.fibreMk (j x) = bs x.1 := fun x => hFmk _ (hbR x.1) _
  have hann : CompactSpace AnnulusFilling.annulus := AnnulusFilling.compactSpace_annulus
  have hj : IsClosedEmbedding j := by
    refine Continuous.isClosedEmbedding (hFc.comp_continuous ((ψ.symm.continuous.comp
      (OnePoint.continuous_coe.comp (hhc.comp continuous_fst))).prodMk continuous_snd)
      fun x => ⟨hbR x.1, mem_univ _⟩) fun x y e => ?_
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hFi ⟨hbR x.1, mem_univ _⟩ ⟨hbR y.1, mem_univ _⟩ e)
    exact Prod.ext (hhi (OnePoint.coe_injective (ψ.symm.injective e1))) e2
  -- membership
  have hj_mem : ∀ y (v : ℂ), S.fibreMk y = ψ.symm (v : OnePoint ℂ) → κ₀ ≤ ‖v‖ → ‖v‖ ≤ b →
      ∃ x, j x = y ∧ h x.1 = v := fun y v hy h1 h2 => by
    obtain ⟨x, rfl⟩ := hhs v h1 h2
    obtain ⟨u, hu⟩ := hFs y (hy ▸ hbR x)
    refine ⟨(x, u), ?_, rfl⟩
    rw [hy] at hu
    exact hu
  have hj_coord : ∀ x, ψ (S.fibreMk (j x)) = ((h x.1 : ℂ) : OnePoint ℂ) := fun x => by
    rw [hjmk, ψ.apply_symm_apply]
  have h0mem : ∀ y, y ∈ range τ₀ ↔ ∃ v : ℂ, ψ (S.fibreMk y) = (v : OnePoint ℂ) ∧ ‖v‖ ≤ κ₀ := by
    intro y
    rw [hτ₀r, mem_preimage, mem_image]
    simp only [e₀, Function.comp_apply, id_eq, mem_closedBall_zero_iff]
    exact exists_congr fun v => by rw [and_comm, ψ.symm_apply_eq, eq_comm]
  have h1mem : ∀ y, y ∈ range τ₁ ↔ ψ (S.fibreMk y) = OnePoint.infty ∨
      ∃ v : ℂ, ψ (S.fibreMk y) = (v : OnePoint ℂ) ∧ b ≤ ‖v‖ := by
    intro y
    rw [hτ₁r, mem_preimage, mem_image]
    simp only [e₁, Function.comp_apply, mem_closedBall_zero_iff, ψ.symm_apply_eq]
    constructor
    · rintro ⟨v, hv, he⟩
      rcases eq_or_ne v 0 with rfl | hv0
      · exact Or.inl (by rw [← he, discMap_zero, sphereInv_zero])
      · rw [sphereInv_coe_of_ne (hD0 v hv0)] at he
        refine Or.inr ⟨_, he.symm, ?_⟩
        rw [norm_inv, hbdef]
        exact inv_anti₀ (norm_pos_iff.2 (hD0 v hv0)) ((hdisc v).1.2 hv)
    · rintro (he | ⟨v, he, hv⟩)
      · exact ⟨0, by simpa using hκ₁.le, by rw [discMap_zero, sphereInv_zero, he]⟩
      · have hv0 : v ≠ 0 := norm_pos_iff.1 (hb0.trans_le hv)
        have hlt : ‖v⁻¹‖ ≤ r₁ := by
          rw [norm_inv, ← inv_inv r₁]
          exact inv_anti₀ (inv_pos.2 hr₁) (hbdef ▸ hv)
        obtain ⟨w, hw⟩ : v⁻¹ ∈ range (discMap 0 κ₀⁻¹) := by
          rw [discMap_eq_univBall 0 hρ, ← image_univ,
            ← OpenPartialHomeomorph.univBall_source (0 : ℂ) κ₀⁻¹]
          erw [(OpenPartialHomeomorph.univBall (0 : ℂ) κ₀⁻¹).toPartialEquiv.image_source_eq_target]
          rw [OpenPartialHomeomorph.univBall_target (0 : ℂ) hρ]
          exact mem_ball_zero_iff.2 (hlt.trans_lt hr₁lt)
        refine ⟨w, (hdisc w).1.1 (hw ▸ hlt), ?_⟩
        rw [hw, sphereInv_coe_of_ne (inv_ne_zero hv0), inv_inv, he]
  have hrange : ∀ y, y ∈ range j ↔
      ∃ v : ℂ, ψ (S.fibreMk y) = (v : OnePoint ℂ) ∧ κ₀ ≤ ‖v‖ ∧ ‖v‖ ≤ b := fun y => by
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨_, hj_coord x, hhn x.1 ▸ hl _ (hxl x.1).1 (hxl x.1).2⟩
    · rintro ⟨v, hv, h1, h2⟩
      obtain ⟨x, hx, -⟩ := hj_mem y v (by rw [← hv, ψ.symm_apply_apply]) h1 h2
      exact ⟨x, hx⟩
  let swap : closedBall (0 : ℂ) 1 × Circle ≃ₜ Circle × closedBall (0 : ℂ) 1 :=
    Homeomorph.prodComm _ _
  let g : Fin 2 → closedBall (0 : ℂ) 1 × Circle → M := ![τ₁ ∘ swap, τ₀ ∘ swap]
  have hg0 : range (g 0) = range τ₁ := swap.surjective.range_comp τ₁
  have hg1 : range (g 1) = range τ₀ := swap.surjective.range_comp τ₀
  let T : Fin 2 → Set (AnnulusFilling.annulus × Circle) :=
    ![{x | ‖(x.1 : ℂ)‖ = 2}, {x | ‖(x.1 : ℂ)‖ = 1 / 4}]
  have hann_mem : ∀ (r : ℝ), 1 / 4 ≤ r → r ≤ 2 → ∀ u : Circle,
      (r : ℂ) * (u : ℂ) ∈ AnnulusFilling.annulus := fun r h1 h2 u => by
    have hn : ‖(r : ℂ) * (u : ℂ)‖ = r := AnnulusFilling.norm_real_mul_circle (by linarith) u
    exact ⟨mem_closedBall_zero_iff.2 (hn.le.trans h2), fun hh => by
      rw [mem_ball_zero_iff, hn] at hh; linarith⟩
  let c : Fin 2 → Circle → AnnulusFilling.annulus × Circle :=
    ![fun t => (⟨_, hann_mem 2 (by norm_num) le_rfl (t ^ (-(q₁ : ℤ)))⟩, t ^ (-d₁)),
      fun t => (⟨_, hann_mem (1 / 4) le_rfl (by norm_num) (t ^ (q₀ : ℤ))⟩, t ^ (-d₀))]
  have hj2 : ∀ y, y ∈ j '' T 0 ↔ ∃ v : ℂ, ψ (S.fibreMk y) = (v : OnePoint ℂ) ∧ ‖v‖ = b := fun y => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, hj_coord x, ?_⟩
      rw [hhn, show ‖(x.1 : ℂ)‖ = 2 from hx]
      norm_num [l]
    · rintro ⟨v, hv, h1⟩
      obtain ⟨x, rfl, rfl⟩ := hj_mem y v (by rw [← hv, ψ.symm_apply_apply]) (h1 ▸ hb.le) h1.le
      refine ⟨x, ?_, rfl⟩
      rw [hhn] at h1
      have h2 : (b - κ₀) * ((‖(x.1 : ℂ)‖ - 1 / 4) / (7 / 4)) = (b - κ₀) * 1 := by
        simp only [l] at h1; linarith
      have := mul_left_cancel₀ (sub_pos.2 hb).ne' h2
      show ‖(x.1 : ℂ)‖ = 2
      linarith
  have hj4 : ∀ y, y ∈ j '' T 1 ↔ ∃ v : ℂ, ψ (S.fibreMk y) = (v : OnePoint ℂ) ∧ ‖v‖ = κ₀ :=
    fun y => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨_, hj_coord x, ?_⟩
      rw [hhn, show ‖(x.1 : ℂ)‖ = 1 / 4 from hx]
      simp [l]
    · rintro ⟨v, hv, h1⟩
      obtain ⟨x, rfl, rfl⟩ := hj_mem y v (by rw [← hv, ψ.symm_apply_apply]) h1.ge (h1 ▸ hb.le)
      refine ⟨x, ?_, rfl⟩
      rw [hhn] at h1
      have h2 : (b - κ₀) * ((‖(x.1 : ℂ)‖ - 1 / 4) / (7 / 4)) = (b - κ₀) * 0 := by
        simp only [l] at h1; linarith
      have := mul_left_cancel₀ (sub_pos.2 hb).ne' h2
      show ‖(x.1 : ℂ)‖ = 1 / 4
      linarith
  refine AnnulusFilling.sphere_or_lensSpace_or_product_of_gluing (j := j) (g := g) (T := T)
    (c := c) (α₁ := -d₁) (β₁ := -(q₁ : ℤ)) (α₂ := -d₀) (β₂ := (q₀ : ℤ))
    hc₁.symm.neg_neg hc₀.symm.neg_left rfl rfl (fun t => ⟨by simp [c], rfl⟩)
    (fun t => ⟨by simp [c], rfl⟩) ⟨hj, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [hτ₁.comp swap.isClosedEmbedding, hτ₀.comp swap.isClosedEmbedding]
  · have hd : Disjoint (range (g 0)) (range (g 1)) := by
      rw [hg0, hg1]
      refine disjoint_left.2 fun y hy hy' => ?_
      obtain ⟨v, hv, hv'⟩ := (h0mem y).1 hy'
      rcases (h1mem y).1 hy with h1 | ⟨w, hw, hw'⟩
      · exact OnePoint.coe_ne_infty v (hv.symm.trans h1)
      · obtain rfl := OnePoint.coe_injective (hv.symm.trans hw)
        linarith
    intro i k hik
    fin_cases i <;> fin_cases k
    exacts [(hik rfl).elim, hd, hd.symm, (hik rfl).elim]
  · refine eq_univ_of_forall fun y => ?_
    by_cases hinf : ψ (S.fibreMk y) = OnePoint.infty
    · exact Or.inr (mem_iUnion.2 ⟨0, hg0 ▸ (h1mem y).2 (Or.inl hinf)⟩)
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hinf
    rcases le_total ‖v‖ κ₀ with h1 | h1
    · exact Or.inr (mem_iUnion.2 ⟨1, hg1 ▸ (h0mem y).2 ⟨v, hv.symm, h1⟩⟩)
    rcases le_total b ‖v‖ with h2 | h2
    · exact Or.inr (mem_iUnion.2 ⟨0, hg0 ▸ (h1mem y).2 (Or.inr ⟨v, hv.symm, h2⟩)⟩)
    · exact Or.inl ((hrange y).2 ⟨v, hv.symm, h1, h2⟩)
  · intro i
    fin_cases i
    · ext y
      show y ∈ range j ∩ range (g 0) ↔ y ∈ j '' T 0
      rw [hg0, mem_inter_iff, hrange, h1mem, hj2]
      constructor
      · rintro ⟨⟨v, hv, -, h2⟩, h | ⟨w, hw, h3⟩⟩
        · exact absurd (hv.symm.trans h) (OnePoint.coe_ne_infty v)
        · obtain rfl := OnePoint.coe_injective (hv.symm.trans hw)
          exact ⟨v, hv, le_antisymm h2 h3⟩
      · rintro ⟨v, hv, h⟩
        exact ⟨⟨v, hv, h ▸ hb.le, h.le⟩, Or.inr ⟨v, hv, h.ge⟩⟩
    · ext y
      show y ∈ range j ∩ range (g 1) ↔ y ∈ j '' T 1
      rw [hg1, mem_inter_iff, hrange, h0mem, hj4]
      constructor
      · rintro ⟨⟨v, hv, h1, -⟩, w, hw, h3⟩
        obtain rfl := OnePoint.coe_injective (hv.symm.trans hw)
        exact ⟨v, hv, le_antisymm h3 h1⟩
      · rintro ⟨v, hv, h⟩
        exact ⟨⟨v, hv, h.ge, h ▸ hb.le⟩, v, hv, h.le⟩
  · intro i
    fin_cases i
    · ext y
      show y ∈ g 0 '' _ ↔ y ∈ j '' T 0
      rw [hj2]
      constructor
      · rintro ⟨⟨⟨z, hz⟩, w⟩, hx, rfl⟩
        obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = z :=
          ⟨⟨z, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
        refine ⟨(b : ℂ) * (((u ^ q₁ * w ^ (-p₁))⁻¹ : Circle) : ℂ), ?_,
          AnnulusFilling.norm_real_mul_circle hb0.le _⟩
        show ψ (S.fibreMk (τ₁ (w, ⟨u, _⟩))) = _
        rw [hτ₁b, he₁, hFmk _ (hmemR _ (fun h0 => mul_ne_zero (Complex.ofReal_ne_zero.2 hb0.ne')
          (Circle.coe_ne_zero _) (OnePoint.coe_injective h0)) (OnePoint.coe_ne_infty _)),
          ψ.apply_symm_apply]
      · rintro ⟨v, hv, h⟩
        obtain ⟨⟨w, z⟩, rfl⟩ : y ∈ range τ₁ := (h1mem y).2 (Or.inr ⟨v, hv, h.ge⟩)
        refine ⟨(z, w), ((mem_closedBall_zero_iff.1 z.2).lt_or_eq).resolve_left fun hlt => ?_, rfl⟩
        obtain ⟨x, hx, hxe⟩ := hτ₁o (w, z) hlt
        have hxv : sphereInv (discMap 0 κ₀⁻¹ x : ℂ) = (v : OnePoint ℂ) := by
          rw [← hv, ← hxe]
          simp [e₁]
        rcases eq_or_ne x 0 with rfl | hx0
        · simp [discMap_zero] at hxv
        rw [sphereInv_coe_of_ne (hD0 x hx0)] at hxv
        have hn := congrArg norm (OnePoint.coe_injective hxv)
        rw [norm_inv, h, hbdef, inv_inj] at hn
        exact ((hdisc x).2.2 (mem_ball_zero_iff.1 hx)).ne hn
    · ext y
      show y ∈ g 1 '' _ ↔ y ∈ j '' T 1
      rw [hj4]
      constructor
      · rintro ⟨⟨⟨z, hz⟩, w⟩, hx, rfl⟩
        obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = z :=
          ⟨⟨z, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
        refine ⟨(κ₀ : ℂ) * ((u ^ q₀ * w ^ (-p₀) : Circle) : ℂ), ?_,
          AnnulusFilling.norm_real_mul_circle hκ₀.le _⟩
        show ψ (S.fibreMk (τ₀ (w, ⟨u, _⟩))) = _
        rw [hτ₀b]
        simp only [e₀, Function.comp_apply, id_eq]
        rw [hFmk _ (hmemR _ (fun h0 => mul_ne_zero (Complex.ofReal_ne_zero.2 hκ₀.ne')
          (Circle.coe_ne_zero _) (OnePoint.coe_injective h0)) (OnePoint.coe_ne_infty _)),
          ψ.apply_symm_apply]
      · rintro ⟨v, hv, h⟩
        obtain ⟨⟨w, z⟩, rfl⟩ : y ∈ range τ₀ := (h0mem y).2 ⟨v, hv, h.le⟩
        refine ⟨(z, w), ((mem_closedBall_zero_iff.1 z.2).lt_or_eq).resolve_left fun hlt => ?_, rfl⟩
        obtain ⟨x, hx, hxe⟩ := hτ₀o (w, z) hlt
        have hxv : ((x : ℂ) : OnePoint ℂ) = (v : OnePoint ℂ) := by
          rw [← hv, ← hxe]
          simp [e₀]
        rw [OnePoint.coe_injective hxv, mem_ball_zero_iff, h] at hx
        exact lt_irrefl _ hx
  · intro i u
    fin_cases i
    · show τ₁ (1, (⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
        closedBall (0 : ℂ) 1)) = j (c 0 u)
      rw [hτ₁b, he₁]
      simp only [j, bs, c, h, Matrix.cons_val_zero, one_zpow, mul_one]
      rw [AnnulusFilling.norm_real_mul_circle (by norm_num)]
      norm_num [l]
      ring_nf
    · show τ₀ (1, (⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
        closedBall (0 : ℂ) 1)) = j (c 1 u)
      rw [hτ₀b]
      simp only [j, bs, c, h, e₀, Function.comp_apply, id_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero, one_zpow, mul_one]
      rw [AnnulusFilling.norm_real_mul_circle (by norm_num)]
      norm_num [l]
      ring_nf

end Manifold3.SeifertFibration
