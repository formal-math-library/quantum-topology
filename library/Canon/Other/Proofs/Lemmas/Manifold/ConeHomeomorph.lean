import Canon.Other.Proofs.Lemmas.Manifold.Sphere.EmbeddingOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# Homeomorphisms which are cones on isotopies of a sphere

An isotopy of the unit sphere, followed from the radius `R` down to the radius `R / 2` and coned
from there to the centre, is a homeomorphism of the manifold around a given chart: it fixes the
centre, preserves orientations and is smooth elsewhere, and moves short rays to short rays.

## Main results

* `exists_homeomorph_cone`: the homeomorphism;
* `exists_isIsotopicToIdIn_apply_eq_finite`: finitely many distinct points of a connected manifold
  are moved to any others by an isotopy.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- In a connected manifold of dimension at least two finitely many distinct points are moved to
any others by an isotopy with compact support. -/
theorem exists_isIsotopicToIdIn_apply_eq_finite {F : Type*} [TopologicalSpace F] [T2Space F]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) F] [IsManifold (𝓡 n) ∞ F] [ConnectedSpace F]
    (hn : 2 ≤ n) {ι : Type*} [Finite ι] {u v : ι → F} (hu : Injective u) (hv : Injective v) :
    ∃ g, IsIsotopicToIdIn (𝓡 n) univ g ∧ ∀ i, g (u i) = v i := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ g, IsIsotopicToIdIn (𝓡 n) univ g ∧ ∀ i ∈ s, g (u i) = v i by
    obtain ⟨g, hg, hgs⟩ := h Finset.univ
    exact ⟨g, hg, fun i => hgs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, by simp⟩
  | insert i s hi ih =>
    obtain ⟨g, hg, hgs⟩ := ih
    set S : Set F := v '' (s : Set ι)
    have hS : S.Finite := s.finite_toSet.image _
    have hx : g (u i) ∈ Sᶜ := by
      rintro ⟨k, hk, h⟩
      exact hi (hu (hg.bijective.1 ((hgs k hk).trans h)) ▸ hk)
    have hy : v i ∈ Sᶜ := by
      rintro ⟨k, hk, h⟩
      exact hi (hv h ▸ hk)
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast hn
    obtain ⟨g₁, hg₁, hg₁x⟩ := exists_isIsotopicToIdIn_apply_eq (n := n) hS.isClosed.isOpen_compl
      (isPreconnected_compl_finite (E := EuclideanSpace ℝ (Fin n)) hrank hS) hx hy
    refine ⟨g₁ ∘ g, (hg₁.mono (subset_univ _)).comp hg, fun k hk => ?_⟩
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hg₁x
    · rw [comp_apply, hgs k hk]
      exact hg₁.apply_of_notMem fun h => h ⟨k, hk, rfl⟩

/-- The direction of a vector, a fixed point of the sphere for the zero vector. -/
private def unitDirection (y : EuclideanSpace ℝ (Fin (n + 1))) : UnitSphere n :=
  if h : y = 0 then ⟨EuclideanSpace.single 0 1, by simp⟩
  else ⟨‖y‖⁻¹ • y, by simp [norm_smul, h]⟩

private theorem coe_unitDirection {y : EuclideanSpace ℝ (Fin (n + 1))} (h : y ≠ 0) :
    (unitDirection y).1 = ‖y‖⁻¹ • y := by
  simp [unitDirection, h]

private theorem smul_coe_unitDirection (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖y‖ • (unitDirection y).1 = y := by
  rcases eq_or_ne y 0 with rfl | h
  · simp
  · rw [coe_unitDirection h, smul_inv_smul₀ (norm_ne_zero_iff.2 h)]

private theorem unitDirection_smul {r : ℝ} (hr : 0 < r) (u : UnitSphere n) :
    unitDirection (r • u.1) = u := Subtype.ext <| by
  rw [coe_unitDirection (smul_ne_zero hr.ne' (ne_zero_of_mem_unit_sphere u)), norm_smul,
    norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le, inv_smul_smul₀ hr.ne']

private theorem contMDiffAt_unitDirection {y : EuclideanSpace ℝ (Fin (n + 1))} (h : y ≠ 0) :
    ContMDiffAt (𝓡 (n + 1)) (𝓡 n) ∞ unitDirection y := by
  refine (contMDiffOn_unitSphere isOpen_ne ?_).contMDiffAt (isOpen_ne.mem_nhds h)
  exact ContDiffOn.congr (fun z hz =>
    (((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.2 hz)).smul contDiffAt_id).contDiffWithinAt)
    fun z hz => coe_unitDirection hz

/-- The share of an isotopy used at a radius: all up to half of `R`, none from `R` on. -/
private def coneShare (R r : ℝ) : ℝ := smoothTransition (2 - 2 * r / R)

/-- The cone on a family of maps of the sphere, a share `τ` of it used at the centre. -/
private def coneMap (G : ℝ → UnitSphere n → UnitSphere n) (R τ : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖y‖ • (G (τ * coneShare R ‖y‖) (unitDirection y)).1

variable {G G' : ℝ → UnitSphere n → UnitSphere n} {R τ : ℝ}

private theorem norm_coneMap (y : EuclideanSpace ℝ (Fin (n + 1))) : ‖coneMap G R τ y‖ = ‖y‖ := by
  simp [coneMap, norm_smul]

private theorem coneMap_coneMap (h : ∀ t u, G' t (G t u) = u) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    coneMap G' R τ (coneMap G R τ y) = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [coneMap]
  rw [coneMap, norm_coneMap, coneMap, unitDirection_smul (norm_pos_iff.2 hy), h,
    smul_coe_unitDirection]

private theorem coneMap_of_share (h0 : ∀ u, G 0 u = u) {y : EuclideanSpace ℝ (Fin (n + 1))}
    (h : τ * coneShare R ‖y‖ = 0) : coneMap G R τ y = y := by
  rw [coneMap, h, h0, smul_coe_unitDirection]

private theorem coneMap_of_le_norm (h0 : ∀ u, G 0 u = u) (hR : 0 < R)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : R ≤ ‖y‖) : coneMap G R τ y = y := by
  refine coneMap_of_share h0 (mul_eq_zero_of_right _ ?_)
  refine smoothTransition.zero_of_nonpos (sub_nonpos.2 ?_)
  rw [le_div_iff₀ hR]
  linarith

private theorem coneMap_smul (hR : 0 < R) {s : ℝ} (hs : 0 < s) (hsR : s ≤ R / 2)
    (u : UnitSphere n) : coneMap G R 1 (s • u.1) = s • (G 1 u).1 := by
  have hn : ‖s • u.1‖ = s := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs.le]
  have hc : coneShare R s = 1 := smoothTransition.one_of_one_le (by
    rw [le_sub_comm, show (2 : ℝ) - 1 = 1 by norm_num, div_le_one hR]
    linarith)
  rw [coneMap, hn, hc, unitDirection_smul hs, one_mul]

private theorem contDiffAt_coneMap
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × UnitSphere n => G p.1 p.2)
    {q : ℝ × EuclideanSpace ℝ (Fin (n + 1))} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => coneMap G R q.1 q.2) q := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => ‖q.2‖) q :=
    (contDiffAt_norm ℝ hq).comp q contDiffAt_snd
  have hl : ContDiffAt ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => q.1 * coneShare R ‖q.2‖) q :=
    contDiffAt_fst.mul (smoothTransition.contDiff.contDiffAt.comp q
      (contDiffAt_const.sub ((contDiffAt_const.mul hn).div_const R)))
  have hm : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) (𝓡 n) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) =>
        G (q.1 * coneShare R ‖q.2‖) (unitDirection q.2)) q :=
    hG.contMDiffAt.comp q
      (hl.contMDiffAt.prodMk ((contMDiffAt_unitDirection hq).comp q contDiffAt_snd.contMDiffAt))
  have hv := (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
    (m := ∞)).contMDiffAt.comp q hm
  exact hn.smul (contMDiffAt_iff_contDiffAt.1 hv)

private theorem continuous_coneMap
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × UnitSphere n => G p.1 p.2) :
    Continuous (coneMap G R τ) := continuous_iff_continuousAt.2 fun y => by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ContinuousAt, show coneMap G R τ 0 = 0 by simp [coneMap],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneMap]
    exact tendsto_norm_zero
  · exact (contDiffAt_coneMap (R := R) hG (q := (τ, y)) hy).continuousAt.comp'
      (f := fun y => (τ, y)) (by fun_prop)

variable {M : Type*} [TopologicalSpace M]
  {κ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))}

open scoped Classical in
/-- The cone read in a chart, extended by the identity. -/
private def chartCone (κ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
    (G : ℝ → UnitSphere n → UnitSphere n) (R τ : ℝ) (x : M) : M :=
  if x ∈ κ.source then κ.symm (coneMap G R τ (κ x)) else x

private theorem chartCone_of_mem {x : M} (hx : x ∈ κ.source) :
    chartCone κ G R τ x = κ.symm (coneMap G R τ (κ x)) := if_pos hx

private theorem coneMap_mem_target (h0 : ∀ u, G 0 u = u) (hR : 0 < R)
    (hK : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ κ.target)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ κ.target) :
    coneMap G R τ y ∈ κ.target := by
  rcases le_or_gt R ‖y‖ with h | h
  · rwa [coneMap_of_le_norm h0 hR h]
  · exact hK (mem_closedBall_zero_iff.2 (by rw [norm_coneMap]; exact h.le))

private theorem chartCone_of_notMem (h0 : ∀ u, G 0 u = u) (hR : 0 < R) {x : M}
    (hx : x ∉ κ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :
    chartCone κ G R τ x = x := by
  unfold chartCone
  split_ifs with h
  · rw [coneMap_of_le_norm h0 hR, κ.left_inv h]
    exact le_of_lt (not_le.1 fun hle => hx ⟨κ x, mem_closedBall_zero_iff.2 hle, κ.left_inv h⟩)
  · rfl

private theorem chartCone_chartCone (h0 : ∀ u, G 0 u = u) (h : ∀ t u, G' t (G t u) = u)
    (hR : 0 < R) (hK : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ κ.target) (x : M) :
    chartCone κ G' R τ (chartCone κ G R τ x) = x := by
  by_cases hx : x ∈ κ.source
  · have hy := coneMap_mem_target (τ := τ) h0 hR hK (κ.map_source hx)
    rw [chartCone_of_mem hx, chartCone_of_mem (κ.map_target hy), κ.right_inv hy,
      coneMap_coneMap h, κ.left_inv hx]
  · simp [chartCone, hx]

private theorem isClosed_symm_image [T2Space M]
    (hK : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ κ.target) :
    IsClosed (κ.symm '' closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R) :=
  ((isCompact_closedBall _ _).image_of_continuousOn (κ.continuousOn_symm.mono hK)).isClosed

private theorem continuous_chartCone [T2Space M]
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × UnitSphere n => G p.1 p.2)
    (h0 : ∀ u, G 0 u = u) (hR : 0 < R)
    (hK : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ κ.target) :
    Continuous (chartCone κ G R τ) := continuous_iff_continuousAt.2 fun x => by
  by_cases hx : x ∈ κ.source
  · refine ContinuousAt.congr ?_ (eventually_of_mem (κ.open_source.mem_nhds hx)
      fun y hy => (chartCone_of_mem hy).symm)
    exact (κ.continuousAt_symm (coneMap_mem_target h0 hR hK (κ.map_source hx))).comp'
      (f := fun y => coneMap G R τ (κ y))
      ((continuous_coneMap hG).continuousAt.comp' (f := κ) (κ.continuousAt hx))
  · exact continuousAt_id.congr (eventually_of_mem
      ((isClosed_symm_image hK).isOpen_compl.mem_nhds
        fun ⟨y, hy, hyx⟩ => hx (hyx ▸ κ.map_target (hK hy)))
      fun y hy => (chartCone_of_notMem h0 hR hy).symm)

variable [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]

omit [IsManifold (𝓡 (n + 1)) ∞ M] in
private theorem contMDiffAt_chartCone [T2Space M]
    (hκ : κ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M)
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun p : ℝ × UnitSphere n => G p.1 p.2)
    (h0 : ∀ u, G 0 u = u) (hR : 0 < R)
    (hK : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R ⊆ κ.target)
    {P : M} (hP : P ∈ κ.source) (hP0 : κ P = 0) {x : M} (hx : x ≠ P) (t : ℝ) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
      (fun q : ℝ × M => chartCone κ G R q.1 q.2) (t, x) := by
  by_cases hxs : x ∈ κ.source
  · have hne : κ x ≠ 0 := fun h => hx (κ.injOn hxs hP (h.trans hP0.symm))
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (n + 1))) ∞
        (fun q : ℝ × M => (q.1, κ q.2)) (t, x) :=
      contMDiffAt_fst.prodMk_space
        ((contMDiffAt_of_mem_maximalAtlas hκ hxs).comp (t, x) contMDiffAt_snd)
    have h2 : ContMDiffAt (𝓘(ℝ).prod (𝓡 (n + 1))) (𝓡 (n + 1)) ∞
        (fun q : ℝ × M => coneMap G R q.1 (κ q.2)) (t, x) :=
      ContMDiffAt.comp (g := fun q : ℝ × EuclideanSpace ℝ (Fin (n + 1)) => coneMap G R q.1 q.2)
        (f := fun q : ℝ × M => (q.1, κ q.2)) (t, x)
        (contDiffAt_coneMap (R := R) hG (q := (t, κ x)) hne).contMDiffAt h1
    exact (((contMDiffOn_symm_of_mem_maximalAtlas hκ).contMDiffAt (κ.open_target.mem_nhds
      (coneMap_mem_target h0 hR hK (κ.map_source hxs)))).comp (t, x) h2).congr_of_eventuallyEq
      (eventually_of_mem ((κ.open_source.preimage continuous_snd).mem_nhds hxs)
        fun q hq => chartCone_of_mem hq)
  · exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
      (((isClosed_symm_image hK).isOpen_compl.preimage continuous_snd).mem_nhds
        fun ⟨y, hy, (hyx : κ.symm y = x)⟩ => hxs (hyx ▸ κ.map_target (hK hy)))
      fun q hq => chartCone_of_notMem h0 hR hq)

/-- A map of the sphere isotopic to the identity is coned in a chart at `P` to a homeomorphism of
the manifold that fixes `P`, is elsewhere a local diffeomorphism preserving orientations, and
moves the ray in the direction `u` to the ray in the direction `g u` up to a positive radius. Its
support lies in a given neighbourhood of `P`. -/
theorem exists_homeomorph_cone [T2Space M] (o : ManifoldOrientation (𝓡 (n + 1)) M)
    (hκ : κ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) {P : M} (hP : P ∈ κ.source)
    (hP0 : κ P = 0) {g : UnitSphere n → UnitSphere n}
    (hg : IsIsotopicToIdIn (𝓡 n) univ g) {U : Set M} (hU : U ∈ 𝓝 P) :
    ∃ (e : M ≃ₜ M) (ρ : ℝ), 0 < ρ ∧ e P = P ∧ (∀ x ∉ U, e x = x) ∧
      (∀ x ≠ P, IsLocalDiffeomorphAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ e x ∧
        PreservesOrientationAt o o e x) ∧
      ∀ (u : UnitSphere n) (s : ℝ), 0 < s → s ≤ ρ →
        e (κ.symm (s • u.1)) = κ.symm (s • (g u).1) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, hΦ1, -⟩ := hg
  have h0t : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ κ.target := hP0 ▸ κ.map_source hP
  obtain ⟨R, hR, hRU⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (κ.open_target.mem_nhds h0t)
    ((κ.continuousAt_symm h0t).preimage_mem_nhds (by rwa [← hP0, κ.left_inv hP])))
  have hK := hRU.trans inter_subset_left
  set G : ℝ → UnitSphere n → UnitSphere n := fun t => Φ t
  set G' : ℝ → UnitSphere n → UnitSphere n := fun t => (Φ t).symm
  have h0' : ∀ u, G' 0 u = u := fun u => by
    conv_lhs => rw [← hΦ0 u]
    exact (Φ 0).symm_apply_apply u
  have hl : ∀ t x, chartCone κ G' R t (chartCone κ G R t x) = x := fun t =>
    chartCone_chartCone hΦ0 (fun t u => (Φ t).symm_apply_apply u) hR hK
  have hr : ∀ t x, chartCone κ G R t (chartCone κ G' R t x) = x := fun t =>
    chartCone_chartCone h0' (fun t u => (Φ t).apply_symm_apply u) hR hK
  have hfix : ∀ t, chartCone κ G R t P = P := fun t => by
    rw [chartCone_of_mem hP, hP0, show coneMap G R t 0 = 0 by simp [coneMap], ← hP0, κ.left_inv hP]
  have hne : ∀ t, ∀ x ≠ P, chartCone κ G R t x ≠ P := fun t x hx h =>
    hx (LeftInverse.injective (hl t) (h.trans (hfix t).symm))
  have hf : ∀ t, ∀ x ≠ P, ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (chartCone κ G R t) x :=
    fun t x hx => (contMDiffAt_chartCone hκ hΦ hΦ0 hR hK hP hP0 hx t).comp x
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hb : ∀ t, ∀ x ≠ P, Bijective
      (differential (𝓡 (n + 1)) (𝓡 (n + 1)) (chartCone κ G R t) x) := fun t x hx =>
    bijective_differential_of_leftInverse ((hf t x hx).mdifferentiableAt (by simp))
      (((contMDiffAt_chartCone hκ hΦ' h0' hR hK hP hP0 (hne t x hx) t).comp _
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)) (hl t)
  refine ⟨⟨⟨chartCone κ G R 1, chartCone κ G' R 1, hl 1, hr 1⟩,
    continuous_chartCone hΦ hΦ0 hR hK, continuous_chartCone hΦ' h0' hR hK⟩, R / 2, half_pos hR,
    hfix 1, fun x hx => chartCone_of_notMem hΦ0 hR fun ⟨y, hy, hyx⟩ => hx (hyx ▸ (hRU hy).2),
    fun x hx => ⟨?_, ?_⟩, fun u s hs hsR => ?_⟩
  · have : Nonempty M := ⟨P⟩
    exact isLocalDiffeomorphAt_of_injOn isOpen_ne
      (fun y hy => (hf 1 y hy).contMDiffWithinAt) (LeftInverse.injective (hl 1)).injOn
      (fun y hy => hb 1 y hy) hx
  · have : IsManifold (𝓡 (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
    refine preservesOrientation_family (f := fun q : ℝ × M => chartCone κ G R q.1 q.2)
      (fun t => (contMDiffAt_chartCone hκ hΦ hΦ0 hR hK hP hP0 hx t).of_le (by simp))
      (fun t => hb t x hx) _ o ?_
    have hid : (fun z : M => chartCone κ G R 0 z) = id := funext fun z => by
      unfold chartCone
      split_ifs with h
      · rw [coneMap_of_share hΦ0 (zero_mul _), κ.left_inv h, id]
      · rfl
    show PreservesOrientation (differential (𝓡 (n + 1)) (𝓡 (n + 1))
      (fun z : M => chartCone κ G R 0 z) x).toLinearMap _
      (o.orient ((fun z : M => chartCone κ G R 0 z) x))
    rw [hid]
    exact preservesOrientationAt_id x
  · have hu : s • u.1 ∈ κ.target := hK (mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs.le]; linarith))
    show chartCone κ G R 1 _ = _
    rw [chartCone_of_mem (κ.map_target hu), κ.right_inv hu, coneMap_smul hR hs hsR, ← hΦ1]

end Canon
