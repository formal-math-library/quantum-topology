/-
Conormal fields on the ray of a handle as functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideLift

/-!
# Functions on a wide strip along the rays of the handles

Behind the edges of the pages the surface of a holomorphic disc runs along the rays of the handles.
Conormal fields with support there are functions on the wide strip. They have one component, and
their support is given by the distance from the zero of the handle.

## Main result

* `SeibergWitten.HeegaardPlug.DiscSetting.IsWideLift.exists_function_of_ray`
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer MeasureTheory Metric SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open Complex.HadamardThreeLines (verticalStrip)
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {ξ : StripSections g p}
  {F : PlugField o ι a b c thin T L} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The points on the ray of a handle belong to the sheet. -/
private theorem DiscSetting.EdgeSheet.exists_radius_eq {q : ℂ → SymmetricProductSpace S g}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t} {R : RaySheet w d} {K₁ h r₀ : ℝ}
    {j : Fin g ⊕ Fin g} (Z : D.EdgeSheet R K₁ h r₀ j) (hℓ : 0 ≤ ℓ) (hr₀ : 0 ≤ r₀)
    (hd : 0 ≤ d) (hb₁ : b₁ < D.size) (hε : ε < 1 / 2) {r : ℝ} (hr : r ∈ Icc r₀ b₁) :
    ∃ x ∈ Icc Z.back Z.front,
      R.radius ((D.field.delay j + (1 - 2 * ε) * x) / D.μ) = r := by
  set e := edgeCoord (zeroSign j)
  set ρ : ℝ → ℝ := fun x => R.radius ((D.field.delay j + (1 - 2 * ε) * x) / D.μ) with hρ
  have hσ : zeroSign j ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  have hc : 0 < 1 - 2 * ε := by linarith
  have hμ := D.pos
  have he (x : ℝ) : (e (e x)).re = x :=
    (congrArg re (edgeCoord_edgeCoord hσ x)).trans (ofReal_re x)
  have hmono : Monotone ρ := fun x y hxy => R.strictMono_radius.monotone (by gcongr)
  have hd : -D.field.delay j / (1 - 2 * ε) ≤ 0 := by
    have h1 := D.field.delay_pos hμ hd j
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le
  have hray (x : ℝ) (hx : x ∈ Icc Z.back Z.front) :
      ContinuousAt (fun x : ℝ => (Z.map (e x)).2) x ∧
        (Z.map (e x)).2 = D.field.handle j (spacePoint (ρ x, 0)) ∧
        spacePoint (ρ x, 0) ∈ (D.field.handle j).source := by
    have h1 := (Z.ray_eq (e x) (by
      rw [he]
      exact ⟨by linarith [hx.1], hx.2.trans Z.front_lt.le⟩)).1
    have h2 := (Z.mem_domain (e x) (by
      rw [he]
      exact ⟨by linarith [hx.1], by linarith [hx.2, Z.front_lt]⟩)).1.continuousAt
    rw [he] at h1
    refine ⟨?_, congrArg Prod.snd h1, D.field.axis_mem_source j ?_⟩
    · exact continuousAt_snd.comp (h2.comp (f := fun x : ℝ => e x)
        ((contDiff_edgeCoord _).continuous.comp continuous_ofReal).continuousAt)
    · have h3 := Z.radius_back.symm.trans_le (hmono hx.1)
      exact abs_lt.2 ⟨by linarith [hb₁, hr.1, hr.2],
        ((hmono hx.2).trans_eq Z.radius_front).trans_lt hb₁⟩
  have hcont : ContinuousOn ρ (Icc Z.back Z.front) := by
    have h1 : ContinuousOn (fun x : ℝ => (D.field.handle j).symm (Z.map (e x)).2 0)
        (Icc Z.back Z.front) := fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hray x hx
      refine ContinuousAt.continuousWithinAt ?_
      have h4 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 3) => v 0)
          ((D.field.handle j).symm (Z.map (e x)).2) := by fun_prop
      exact h4.comp (f := fun x : ℝ => (D.field.handle j).symm (Z.map (e x)).2)
        (((D.field.handle j).continuousAt_symm
          (h2 ▸ (D.field.handle j).map_source h3)).comp (f := fun x : ℝ => (Z.map (e x)).2) h1)
    refine h1.congr fun x hx => ?_
    obtain ⟨-, h2, h3⟩ := hray x hx
    change _ = (D.field.handle j).symm (Z.map (e x)).2 0
    rw [h2, (D.field.handle j).left_inv h3]
    simp [spacePoint]
  exact intermediate_value_Icc Z.isBarrier.le hcont
    ⟨Z.radius_back.trans_le hr.1, hr.2.trans_eq Z.radius_front.symm⟩

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [CompactSpace S] [Nonempty S] in
/-- The parts of the strip end at the sheets. -/
private theorem lt_re_edgeCoord {q : ℂ → SymmetricProductSpace S g}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t} {R : Fin g ⊕ Fin g → RaySheet w d}
    {K₁ h r₀ s : ℝ} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j} (j : Fin g ⊕ Fin g) {z : ℂ}
    (hz : z ∈ D.stripPart Z s (j.elim id id)) :
    (Z j).back - 8 * D.μ < (edgeCoord (zeroSign j) z).re := by
  obtain ⟨h1, h2⟩ := hz.1
  rcases j with i | i
  · change _ < 1 / 2 + (1 : ℝ) * (1 / 2 - z.re)
    change z.re < 1 - ((Z (.inl i)).back - 8 * D.μ) at h2
    linarith
  · change _ < 1 / 2 + (-1 : ℝ) * (1 / 2 - z.re)
    change (Z (.inr i)).back - 8 * D.μ < z.re at h1
    linarith

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- Behind the edges no points come together. -/
private theorem IsDiscPlan.mem_stripPart {q : ℂ → SymmetricProductSpace S g}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t} {R : Fin g ⊕ Fin g → RaySheet w d}
    {K₁ h r₀ s : ℝ} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j} (hs : s < ℓ) {j : Fin g ⊕ Fin g} {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioc ((Z j).back - 8 * D.μ) 0) :
    z ∈ D.stripPart Z s (j.elim id id) := by
  have hback (j : Fin g ⊕ Fin g) : (Z j).back - 8 * D.μ < 0 := by
    linarith [(Z j).isBarrier.le, (Z j).isBarrier.nonpos, D.pos]
  refine ⟨?_, fun ζ hζ hzζ => ?_⟩
  · rcases j with i | i
    · change 1 / 2 + (1 : ℝ) * (1 / 2 - z.re) ∈ _ at hz
      change z.re ∈ Ioo ((Z (.inr i)).back - 8 * D.μ) (1 - ((Z (.inl i)).back - 8 * D.μ))
      constructor <;> linarith [hz.1, hz.2, hback (.inr i)]
    · change 1 / 2 + (-1 : ℝ) * (1 / 2 - z.re) ∈ _ at hz
      change z.re ∈ Ioo ((Z (.inr i)).back - 8 * D.μ) (1 - ((Z (.inl i)).back - 8 * D.μ))
      constructor <;> linarith [hz.1, hz.2, hback (.inl i)]
  · have hσ : zeroSign j ^ 2 = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
    have h1 (z : ℂ) : (edgeCoord (zeroSign j) z).re = 1 / 2 + zeroSign j * (1 / 2 - z.re) := rfl
    have h2 := abs_le.1 ((abs_re_le_norm (z - ζ)).trans hzζ)
    rw [sub_re] at h2
    have h3 : (edgeCoord (zeroSign j) ζ).re ∈ Ioo 0 ℓ := by
      have h4 := hz.2
      rw [h1] at h4 ⊢
      rcases zeroSign_eq j with h | h <;> rw [h] at h4 ⊢ <;> constructor <;>
        linarith [hζ.1, hζ.2, h2.1, h2.2]
    have h4 : (⟨1 / 2 + zeroSign j * (1 / 2 - (edgeCoord (zeroSign j) ζ).re),
        (edgeCoord (zeroSign j) ζ).im⟩ : ℂ) = ζ := edgeCoord_edgeCoord hσ ζ
    refine ⟨h4 ▸ hP.nodup j _ h3, fun h5 => ?_⟩
    obtain ⟨i, -, h6⟩ := (hP.mem_points_iff j _ h3 _).1 (h4.symm ▸ h5)
    exact (hP.collar i _ ((hP.norm_le i _ h3).1.trans_lt (half_lt_self
      (hP.edge_mem_Ioc.1.trans_le hP.edge_le)))).2.2 ⟨0, by simp, h6.symm⟩

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- **Conormal fields on the ray of a handle are functions on the wide strip.** Their only component
is the one of the ray, and their supports are given by the distances from the zero of the handle. -/
theorem DiscSetting.IsWideLift.exists_function_of_ray
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    {R : Fin g ⊕ Fin g → RaySheet w d} {K₁ h r₀ : ℝ} {Z : ∀ j, D.EdgeSheet (R j) K₁ h r₀ j}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {ℓ' ρ N : ℝ} {K' : ℝ → ℝ} {π : ℝ × M → ℂ}
    {Λ Λ' : ℝ × M → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hZ : D.IsWideLift Z Φ ξ G ℓ' ρ N K' π Λ Λ' A C) (hr₀ : 0 ≤ r₀) (hℓ' : ℓ' ∈ Ioc 0 (ℓ / 4))
    {s : ℝ} (hs : s ∈ Ico ρ ℓ) (j : Fin g ⊕ Fin g) {r₁ r₂ : ℝ} (h₁ : r₀ ≤ r₁) (h₁₂ : r₁ ≤ r₂)
    (h₂ : r₂ ≤ b₁)
    {x : ℝ → M → ℍ[ℝ]} (hx : IsTestField univ x) (hc : IsConormal D.field.isFrame D.u D.v D.σ x)
    (hxr : ∀ t y, D.σ t y = 0 → x t y ≠ 0 →
      ∃ r ∈ Icc r₁ r₂, D.field.handle j (spacePoint (r, 0)) = y) :
    ∃ a : ℂ → EuclideanSpace ℂ (Fin g), (∀ i, IsPlaneTest (D.stripPart Z s i) fun z => a z i) ∧
      (∀ z i, a z i ≠ 0 → j.elim id id = i ∧
        (edgeCoord (zeroSign j) z).re ∈ Icc (Z j).back (Z j).front ∧
        (R j).radius ((D.field.delay j + (1 - 2 * ε) * (edgeCoord (zeroSign j) z).re) / D.μ) ∈
          Icc r₁ r₂) ∧
      (∀ t y, D.σ t y = 0 → x t y = Λ' (t, y) (a (π (t, y)))) ∧
      ∫ z, ‖a z‖ ^ 2 ≤ K' s * curveIntegral D.field.frame D.σ D.foot fun t y => ‖x t y‖ ^ 2 := by
  have hε := hP.mem_Ioc
  have hℓ := hP.edge_mem_Ioc
  have hμ := D.pos
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j ^ 2 = 1 := by
    rcases zeroSign_eq j with h | h <;> simp [h]
  set e := edgeCoord (zeroSign j) with he
  set c₁ : ℝ := 1 - 2 * ε with hc₁
  have hc0 : 0 < c₁ := by linarith [hε.2]
  have hee (z : ℂ) : e (e z) = z := edgeCoord_edgeCoord (hσ j) z
  have hec : Continuous e := (contDiff_edgeCoord _).continuous
  have hb₁ : b₁ < D.size := by
    linarith [hP.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl, D.radius_le,
      H.strictMono_radius.monotone (by linarith [hP.two_lt] : 0 ≤ d + 1), hP.nine_le]
  have hdel := D.field.delay_pos hμ (by linarith [hP.two_lt]) j
  have hd0 : -D.field.delay j / c₁ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 hdel) hc0
  set ϱ : ℝ → ℝ := fun x => (R j).radius ((D.field.delay j + c₁ * x) / D.μ) with hϱ
  have hmono : StrictMono ϱ := fun x y hxy => (R j).strictMono_radius (by gcongr)
  have hex (r : ℝ) (hr : r ∈ Icc r₁ r₂) : ∃ x ∈ Icc (Z j).back (Z j).front, ϱ x = r :=
    (Z j).exists_radius_eq hℓ.1.le hr₀ (by linarith [hP.two_lt]) hb₁ (by linarith [hε.2])
      ⟨h₁.trans hr.1, hr.2.trans h₂⟩
  obtain ⟨x₁, hx₁, hxr₁⟩ := hex r₁ ⟨le_rfl, h₁₂⟩
  obtain ⟨x₂, hx₂, hxr₂⟩ := hex r₂ ⟨h₁₂, le_rfl⟩
  -- points of the field
  have key (t : ℝ) (y : M) (h0 : D.σ t y = 0) (hy : x t y ≠ 0) : ∃ z : ℂ, z.re ∈ Icc x₁ x₂ ∧
      c₁ * z.im = t ∧ (Z j).map (e z) = (t, y) ∧ π (t, y) = e z := by
    obtain ⟨r, hr, rfl⟩ := hxr t y h0 hy
    obtain ⟨x₃, hx₃, h3⟩ := hex r hr
    have h4 : (e (e ⟨x₃, t / c₁⟩)).re = x₃ := by rw [hee]
    have h5 := ((Z j).ray_eq (e ⟨x₃, t / c₁⟩) (by
      rw [← he, h4]
      exact ⟨by linarith [hx₃.1], hx₃.2.trans (Z j).front_lt.le⟩)).1
    rw [← he, h4] at h5
    have h6 : (Z j).map (e ⟨x₃, t / c₁⟩) = (t, D.field.handle j (spacePoint (r, 0))) := by
      rw [h5, ← h3]
      exact Prod.ext (mul_div_cancel₀ t hc0.ne') rfl
    refine ⟨⟨x₃, t / c₁⟩, ⟨hmono.le_iff_le.1 (hxr₁.trans_le (hr.1.trans_eq h3.symm)),
      hmono.le_iff_le.1 (h3.trans_le (hr.2.trans_eq hxr₂.symm))⟩, mul_div_cancel₀ t hc0.ne', h6, ?_⟩
    rw [← h6]
    refine (hZ.sheet_eq j _ ?_ 0).1
    rw [← he, h4]
    exact ⟨by linarith [hx₃.1], by linarith [hx₃.2, (Z j).front_lt, hℓ'.1]⟩
  -- the function
  obtain ⟨B, hB⟩ := (hx.2.1.image continuous_fst).isBounded.exists_norm_le
  obtain ⟨a, ha, haw, haK⟩ := hZ.exists_function s hs.1 x hx hc
    (fun i => if j.elim id id = i then e '' (Icc x₁ x₂ ×ℂ Icc (-(B / c₁)) (B / c₁)) else ∅)
    (fun i => by
      split_ifs
      · exact (isCompact_Icc.reProdIm isCompact_Icc).image hec
      · exact isCompact_empty)
    (fun i => by
      split_ifs with h
      · rintro _ ⟨z, hz, rfl⟩
        subst h
        refine hP.mem_stripPart hs.2 ?_
        rw [← he, hee]
        exact ⟨by linarith [hz.1.1, hx₁.1], by linarith [hz.1.2, hx₂.2, (Z j).front_lt]⟩
      · exact empty_subset _) fun t y h0 hy => by
      obtain ⟨z, hz, ht, hzy, hπ⟩ := key t y h0 hy
      have h1 : (edgeCoord (zeroSign j) (e z)).re = z.re := by rw [← he, hee]
      refine ⟨j.elim id id, ?_, 1, ?_⟩
      · rw [if_pos rfl, hπ]
        refine mem_image_of_mem e ⟨hz, abs_le.1 ?_⟩
        have h2 := hB t ⟨_, subset_tsupport (fun p : ℝ × M => x p.1 p.2) (a := (t, y)) hy, rfl⟩
        rwa [← ht, norm_mul, Real.norm_of_nonneg hc0.le, ← le_div_iff₀' hc0] at h2
      · have h2 := hZ.sheet_eq j (e z) (by
          rw [h1]
          exact ⟨by linarith [hz.1, hx₁.1], by linarith [hz.2, hx₂.2, (Z j).front_lt, hℓ'.1]⟩)
            (EuclideanSpace.single (j.elim id id) 1)
        rw [← hzy, h2.2.2.1, PiLp.single_apply, if_pos rfl]
        refine fun h3 => one_ne_zero ((injective_iff_map_eq_zero _).1 ((Z j).injective_value _ ?_) _
          h3)
        rw [h1]
        exact ⟨by linarith [hz.1, hx₁.1], by linarith [hz.2, hx₂.2, (Z j).front_lt, hℓ.1]⟩
  have hsupp (z : ℂ) (i : Fin g) (hz : (e z).re < ℓ') (hi : a z i ≠ 0) :
      j.elim id id = i ∧ (e z).re ∈ Icc x₁ x₂ := by
    obtain ⟨j', h1, h2⟩ : ∃ j' : Fin g ⊕ Fin g, j'.elim id id = i ∧ zeroSign j' = zeroSign j :=
      ⟨j.map (fun _ => i) fun _ => i, by cases j <;> rfl, by cases j <;> rfl⟩
    have h3 : (edgeCoord (zeroSign j') z).re ∈ Ioo ((Z j').back - 8 * D.μ) ℓ' :=
      ⟨lt_re_edgeCoord j' (h1 ▸ (ha i).tsupport_subset (subset_tsupport _ hi)), h2 ▸ hz⟩
    have h3' : (edgeCoord (zeroSign j') z).re ∈ Ioo ((Z j').back - 8 * D.μ) (ℓ / 4) :=
      ⟨h3.1, h3.2.trans_le hℓ'.2⟩
    obtain ⟨h4, -, h5, -⟩ := hZ.sheet_eq j' z h3 (a z)
    obtain ⟨-, -, h6, -, h7⟩ := (Z j').mem_domain z h3'
    have h8 : x ((Z j').map z).1 ((Z j').map z).2 ≠ 0 := fun h8 => hi <| by
      rw [haw _ _ h6, Prod.mk.eta, h4, h5, h1] at h8
      exact (injective_iff_map_eq_zero _).1 ((Z j').injective_value z h3') _ h8
    obtain ⟨z', h9, -, -, h10⟩ := key _ _ h6 h8
    have h11 : z = e z' := h4.symm.trans h10
    have h12 : j' = j := by
      by_contra h12
      obtain ⟨r, hr, h13⟩ := hxr _ _ h6 h8
      refine (D.field.disjoint h12).le_bot ⟨h7, .inl (h13 ▸ (D.field.handle j).map_source
        (D.field.axis_mem_source j (abs_lt.2 ⟨?_, ?_⟩)))⟩ <;> linarith [hr.1, hr.2]
    exact ⟨h12 ▸ h1, by rwa [h11, hee]⟩
  -- the function ends before the pages
  let ψ (z : ℂ) : ℝ := Real.smoothTransition (1 - (e z).re / ℓ')
  have hψ : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((reCLM.contDiff.comp (contDiff_edgeCoord _)).div_const _))
  have hψ1 (z : ℂ) (hz : (e z).re ≤ 0) : ψ z = 1 := Real.smoothTransition.one_of_one_le <| by
    linarith [div_nonpos_of_nonpos_of_nonneg hz hℓ'.1.le]
  refine ⟨fun z => ψ z • a z, fun i => (ha i).smul hψ, fun z i hz => ?_, fun t y h0 => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := smul_ne_zero_iff.1 (show ψ z • a z i ≠ 0 from hz)
    obtain ⟨h3, h4⟩ := hsupp z i (not_le.1 fun h3 => h1 (Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.2 ((one_le_div hℓ'.1).2 h3)))) h2
    exact ⟨h3, ⟨hx₁.1.trans h4.1, h4.2.trans hx₂.2⟩, hxr₁.symm.trans_le (hmono.monotone h4.1),
      (hmono.monotone h4.2).trans_eq hxr₂⟩
  · rw [map_smul, ← haw t y h0]
    by_cases hy : x t y = 0
    · rw [hy, smul_zero]
    · obtain ⟨z, hz, -, -, h1⟩ := key t y h0 hy
      rw [hψ1, one_smul]
      rw [h1, hee]
      linarith [hz.2, hx₂.2, (Z j).front_lt]
  · have h1 := isPlaneTest_of_components ha
    have h2 : HasCompactSupport fun z => ‖a z‖ ^ 2 := h1.hasCompactSupport.comp_left
      (g := fun v : EuclideanSpace ℂ (Fin g) => ‖v‖ ^ 2) (by simp)
    refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
      ((h1.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport h2)
      (.of_forall fun z => ?_)).trans haK
    change ‖ψ z • a z‖ ^ 2 ≤ ‖a z‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg (Real.smoothTransition.nonneg _) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)) 2

end SeibergWitten.HeegaardPlug
