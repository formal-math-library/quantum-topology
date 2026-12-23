/-
The set where nothing moves, for an exact field with handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedAxis
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsideSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayCutoff
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RaySection
import Canon.Lemmas.SeibergWitten.LargeField.FlatCoordinates
import Canon.Lemmas.SeibergWitten.VortexEnd.StillSetExists
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceLength
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticTransverse

/-!
# The set where nothing moves, for a field with handles

A field that follows a holomorphic disc does not move near the zeros of the handles. There the
static section of a generator gives a vacuum, which is explicit near the axes of the handles. From
these data we get the set where nothing moves and functions that cut off the zeros, as they are used
for approximate solutions along surfaces.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_stillSet`
-/

open Complex Filter HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Near its zero the speed along the ray grows like a power of the distance. -/
theorem IsRayProfile.exists_pow_le {l : ℝ} {k m : ℝ → ℝ} (h : IsRayProfile l k m) (R : ℝ) :
    ∃ C : ℝ, ∀ t, |t| ≤ R → |t| ^ 3 ≤ C * |k t| := by
  obtain ⟨c, hc, h1⟩ := h.eventually_eq
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  have hmono : Monotone k := monotone_of_deriv_nonneg (h.contDiff_length.differentiable (by simp))
    fun t => (h.deriv_mem_Icc t).1
  have hk (t : ℝ) : k |t| ≤ |k t| := by
    rcases abs_cases t with ⟨h3, -⟩ | ⟨h3, -⟩
    · rw [h3]
      exact le_abs_self _
    · rw [h3, h.odd]
      exact neg_le_abs _
  have hε2 := h.pos (ε / 2) (half_pos hε)
  refine ⟨max c⁻¹ (R ^ 3 / k (ε / 2)), fun t ht => ?_⟩
  rcases lt_or_ge |t| ε with h3 | h3
  · have h4 : |k t| = c * |t| ^ 3 := by
      rw [h2 (y := t) (by simpa using h3), abs_mul, abs_pow, abs_of_pos hc]
    calc |t| ^ 3 = c⁻¹ * |k t| := by rw [h4, inv_mul_cancel_left₀ hc.ne']
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc |t| ^ 3 ≤ R ^ 3 := by gcongr
      _ = R ^ 3 / k (ε / 2) * k (ε / 2) := by field_simp
      _ ≤ max c⁻¹ (R ^ 3 / k (ε / 2)) * |k t| := by
        refine mul_le_mul (le_max_right _ _) ((hmono (by linarith)).trans (hk t)) hε2.le ?_
        exact (inv_pos.2 hc).le.trans (le_max_left _ _)

/-- Before the zero the speed is not positive. -/
theorem IsRayProfile.length_nonpos {l : ℝ} {k m : ℝ → ℝ} (h : IsRayProfile l k m) {t : ℝ}
    (ht : t ≤ 0) : k t ≤ 0 := by
  rcases ht.eq_or_lt with rfl | h0
  · have h1 := h.odd 0
    rw [neg_zero] at h1
    linarith
  · have h1 := h.pos (-t) (by linarith)
    rw [h.odd] at h1
    linarith

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Closed boxes along a ray are compact. -/
theorem isCompact_rayBox {σ r r' δ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    IsCompact {p : ℝ × ℂ | σ * p.1 ∈ Icc r r' ∧ ‖p.2‖ ≤ δ} := by
  have hσn (t : ℝ) : |t| = |σ * t| := by rcases hσ with rfl | rfl <;> simp
  refine isCompact_of_isClosed_isBounded ((isClosed_Icc.preimage
    (f := fun q : ℝ × ℂ => σ * q.1) (by fun_prop)).inter
      (isClosed_le (f := fun q : ℝ × ℂ => ‖q.2‖) (by fun_prop) continuous_const))
    (isBounded_closedBall.subset fun q hq => (mem_closedBall_zero_iff
      (r := max (max |r| |r'|) δ)).2 ?_)
  rw [Prod.norm_def, Real.norm_eq_abs, hσn]
  exact max_le_max (abs_le_max_abs_abs hq.1.1 hq.1.2) hq.2

/-- Boxes along a ray are convex. -/
theorem convex_rayBox (σ μ r r' δ : ℝ) : Convex ℝ (rayBox σ μ r r' δ) := by
  have h : rayBox σ μ r r' δ = (σ • LinearMap.fst ℝ ℝ ℂ) ⁻¹' Ioo (μ * r) (μ * r') ∩
      LinearMap.snd ℝ ℝ ℂ ⁻¹' ball 0 (μ * δ) := by
    ext q
    simp [rayBox]
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_ball _ _).linear_preimage _)

/-- A unit field that runs along a ray does so near the ray, to first order. -/
private theorem exists_norm_sub_line_le {F v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (Z : FlatChart he u F)
    {σ μ l : ℝ} (hσ : σ = 1 ∨ σ = -1) (hμ : 0 < μ)
    (hZ : Z.source = rayBox σ μ (-1 / 2) (l + 1 / 4) (1 / 4))
    (hvZ : ∀ t, σ * t ∈ Icc (μ * (-1 / 4)) (μ * (l + 1 / 8)) → v (Z.toFun (t, 0)) = Z.line) :
    ∃ M, ∀ p ∈ closure (rayBox σ μ (-1 / 4) l (1 / 8)),
      μ * (-1 / 4) < σ * p.1 ∨ μ / 10 < ‖p.2‖ →
        ∀ᶠ q in 𝓝 p, ‖v (Z.toFun q) - Z.line‖ ≤ M * ‖q.2‖ := by
  set B : Set (ℝ × ℂ) := {q | σ * q.1 ∈ Icc (μ * (-1 / 4)) (μ * (l + 1 / 8)) ∧ ‖q.2‖ ≤ μ / 6}
  have hBc : Convex ℝ B := by
    have h1 : B = (σ • LinearMap.fst ℝ ℝ ℂ) ⁻¹' Icc (μ * (-1 / 4)) (μ * (l + 1 / 8)) ∩
        LinearMap.snd ℝ ℝ ℂ ⁻¹' closedBall 0 (μ / 6) := by
      ext q
      simp [B]
    rw [h1]
    exact ((convex_Icc _ _).linear_preimage _).inter ((convex_closedBall _ _).linear_preimage _)
  have hBZ : B ⊆ Z.source := fun q hq => by
    rw [hZ]
    exact ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩, by linarith [hq.2]⟩
  have hf : ContDiffOn ℝ ∞ (fun q => v (Z.toFun q)) B := by
    refine contMDiffOn_iff_contDiffOn.1 (hv.comp_contMDiffOn ?_)
    exact Z.isFlatLine.isFlatRegion.contMDiffOn.mono hBZ
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (by simp) hBc (isCompact_rayBox hσ)
  refine ⟨max (K : ℝ) (20 / μ), fun p hp hp' => ?_⟩
  obtain ⟨h1, h2⟩ := closure_rayBox_subset hp
  by_cases h3 : μ / 10 < ‖p.2‖
  · filter_upwards [(isOpen_lt continuous_const (g := fun q : ℝ × ℂ => ‖q.2‖)
      (by fun_prop)).mem_nhds h3] with q hq
    have h4 : μ / 10 < ‖q.2‖ := hq
    calc ‖v (Z.toFun q) - Z.line‖ ≤ 1 + 1 := (norm_sub_le _ _).trans
          (add_le_add (norm_le_one_of_dotProduct_self (hv1 _))
            (norm_le_one_of_dotProduct_self Z.isFlatLine.isFlatRegion.dotProduct_line))
      _ = 20 / μ * (μ / 10) := by field_simp; norm_num
      _ ≤ max (K : ℝ) (20 / μ) * ‖q.2‖ := by gcongr; exact le_max_right _ _
  · have h4 : σ * p.1 ∈ Ioo (μ * (-1 / 4)) (μ * (l + 1 / 8)) :=
      ⟨hp'.resolve_right h3, by nlinarith [h1.2]⟩
    filter_upwards [(isOpen_Ioo.preimage (f := fun q : ℝ × ℂ => σ * q.1) (by fun_prop)).mem_nhds h4,
      (isOpen_lt (f := fun q : ℝ × ℂ => ‖q.2‖) (by fun_prop) continuous_const).mem_nhds
        (show ‖p.2‖ < μ / 6 by linarith)] with q hq hq2
    have h5 : (q.1, (0 : ℂ)) ∈ B := ⟨Ioo_subset_Icc_self hq, by simp; positivity⟩
    have h6 := hK.dist_le_mul q ⟨Ioo_subset_Icc_self hq, le_of_lt hq2⟩ _ h5
    rw [hvZ _ (Ioo_subset_Icc_self hq), dist_eq_norm, dist_eq_norm] at h6
    refine h6.trans ?_
    have h7 : ‖q - (q.1, 0)‖ = ‖q.2‖ := by simp [Prod.norm_def]
    rw [h7]
    gcongr
    exact le_max_left _ _

variable {o : Manifold.Orientation (𝓡 3) Y}

/-- Off the closed set the unit field is the direction of the field. -/
theorem ExactField.IsFilled.unit_eq {G : ExactField o} {V : Set Y}
    {v : Y → Fin 3 → ℝ} {l : Y → ℝ} (h : G.IsFilled V v l) {y : Y} (hy : y ∉ V) :
    G.field y ≠ 0 ∧ (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y = v y := by
  have h1 := h.pos y
  have h2 : √(G.field y ⬝ᵥ G.field y) = l y := by
    rw [h.field_eq y hy, smul_dotProduct, dotProduct_smul, h.dotProduct_self, smul_eq_mul,
      smul_eq_mul, mul_one, Real.sqrt_mul_self h1.le]
  refine ⟨fun h0 => h1.ne' ?_, by rw [h2, h.field_eq y hy, inv_smul_smul₀ h1.ne']⟩
  rw [← h2, h0, zero_dotProduct, Real.sqrt_zero]

/-- A static section for the unit field. It is changed inside a closed set, and its zeros there are
transverse. -/
private theorem exists_section [T2Space Y] [CompactSpace Y]
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {G : ExactField o} {V₀ V₁ : Set Y}
    {v : Y → Fin 3 → ℝ} {l : Y → ℝ} (hv : G.IsFilled V₀ v l) (hV₁ : IsClosed V₁)
    (hV₀₁ : V₀ ⊆ interior V₁) {J : Type*} {T : J → LinearTube e} {k : J → ℕ}
    (hT : ∀ i t, k i ≠ 0 → T i (t, 0) ∉ V₁) {Z : Set Y} {s : Y → ℍ[ℝ]}
    (hs : ∀ y, G.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
      imQ ((√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y) * s y = s y * imQ (direction he u y))
    (hsS : ∀ y ∉ V₀, IsSectionAt he u (fun y => (√(G.field y ⬝ᵥ G.field y))⁻¹ • G.field y) T k
      (univ ×ˢ Z) (fun _ => s) (0, y)) :
    ∃ x : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ x ∧
      (∀ y, imQ (v y) * x y = x y * imQ (direction he u y)) ∧
      (∀ y ∉ V₁, x y = s y ∧ IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => x) (0, y)) ∧
      ∀ y ∈ V₁, x y = 0 → ∀ w : ℍ[ℝ], imQ (v y) * w = w * imQ (direction he u y) →
        normalVector e (fun _ => x) 0 y w = 0 → w = 0 := by
  have h1 (y : Y) (hy : y ∉ V₀) : IsSectionAt he u v T k (univ ×ˢ Z) (fun _ => s) (0, y) := by
    refine (hsS y hy).congr_field (v' := fun _ => v) ?_
    filter_upwards [(hv.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
      (show ((0 : ℝ), y) ∈ Prod.snd ⁻¹' V₀ᶜ from hy)] with q hq
    exact ⟨(hv.unit_eq hq).2.symm, .rfl⟩
  obtain ⟨x, hx, hxv, hxs, hx0⟩ := exists_transverse_extension hn hn1 hv.contMDiff_unit
    hv.dotProduct_self hv.isClosed hV₀₁ (s := s) (fun y hy => by
      obtain ⟨h2, h3⟩ := hv.unit_eq hy
      rw [← h3]
      exact hs y h2) fun y hy h0 => by
        have h2 := h1 y hy.2
        exact h2.isTransverseAt hn (hv.contMDiff_unit.comp contMDiff_snd)
          (fun _ => hv.dotProduct_self) ((h2.eventually_eq_zero_iff.self_of_nhds.1 h0).resolve_right
            fun ⟨i, t, hi, h⟩ => hT i t hi (h ▸ hy.1))
  refine ⟨x, hx, hxv, fun y hy => ⟨hxs y fun h => hy (interior_subset h), ?_⟩, hx0⟩
  refine (h1 y fun h => hy (interior_subset (hV₀₁ h))).congr ?_
  filter_upwards [(hV₁.isOpen_compl.preimage continuous_snd).mem_nhds
    (show ((0 : ℝ), y) ∈ Prod.snd ⁻¹' V₁ᶜ from hy)] with q hq
  exact hxs _ fun h => hq (interior_subset h)

end

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {A : Set M} {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

namespace AlignedField

section Still

variable (hμ : 0 < μ) (hd : 0 ≤ d) (hB : H.radius (d + 1) + 1 ≤ B) {r₀ l₀ η₀ δ' : ℝ} (hr₀ : 1 ≤ r₀)
  (hη₀ : 0 < η₀) (hl₀ : 16 ≤ η₀ * l₀) (hk : ∀ r ≥ r₀, H.speed r = 1)
  (hm : ∀ r ≤ r₀ + l₀ + 3, H.rate r = 1) (hH₁ : r₀ + l₀ + 4 ≤ H.tubeLength)
  (hH₂ : H.toExactField.IsFlatRay 1 1 (r₀ + l₀ + 3) (1 / 2) H.speed H.rate spacePoint)
  (hδ' : ∀ r, deriv H.speed r ≤ δ' / 40 * H.rate r)
  {u : (x : M) → TangentSpace (𝓡 3) x}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame u))
  (hn1 : ∀ y, direction N.isFrame u y ⬝ᵥ direction N.isFrame u y = 1)
  {n₀ : Fin g ⊕ Fin g → Fin 3 → ℝ}
  (hn₀ : ∀ j, ∀ y ∈ (N.handle j).target, direction N.isFrame u y = n₀ j)
  {x₀ : Fin g ⊕ Fin g → ℍ[ℝ]}
  (hx₀ : ∀ j, ‖x₀ j‖ = 1 ∧ imQ ![zeroSign j, 0, 0] * x₀ j = -(x₀ j * imQ (n₀ j)))

include hμ hd hB hr₀ hη₀ hl₀ hm hH₁ hH₂ hn1 hn₀ hx₀

omit hη₀ hl₀ hm hH₁ hH₂ hn1 hn₀ hr₀ hx₀ hμ in
/-- The points near the ray of a handle have coordinates at the zero. -/
private theorem ray_mem_source {r₁ : ℝ} (hr₁ : r₁ + 1 ≤ H.tubeLength) (j : Fin g ⊕ Fin g)
    {q : ℂ × ℝ} (hq : q.1.re ∈ Icc (-1 / 2) r₁) (hq' : q.1.im ^ 2 + q.2 ^ 2 ≤ 1 / 16) :
    spacePoint q ∈ (N.handle j).source := by
  have hB' : H.tubeLength < B := by
    have h1 := H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)
    linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]
  have hB1 := H.one_lt_tubeLength
  rw [(N.isScaled j).source_eq, mem_ball_zero_iff]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [norm_spacePoint_sq, ← normSq_eq_norm_sq, normSq_apply]
  nlinarith [hq.1, hq.2]

/-- The coordinates near a zero. -/
private theorem exists_chart (j : Fin g ⊕ Fin g) : ∃ Z : FlatChart N.isFrame u N.field,
    Z.line = ![zeroSign j, 0, 0] ∧ Z.spinor = x₀ j ∧ ‖Z.rate‖ = (2 * μ)⁻¹ ∧
      (∀ t, Z.length t = H.speed (zeroSign j * t / μ)) ∧
      Z.source = rayBox (zeroSign j) μ (-1 / 2) (r₀ + l₀ + 7 / 4) (1 / 4) ∧
      Z.region = rayBox (zeroSign j) μ (-1 / 4) (r₀ + l₀ + 3 / 2) (1 / 8) ∧
      (∀ t : ℝ, Z.toFun (zeroSign j * (μ * t), 0) = N.handle j (spacePoint (t, 0))) ∧
      (∀ p : ℝ × ℂ, zeroSign j * p.1 ∈ Icc (μ * (-1 / 2)) (μ * (r₀ + l₀ + 7 / 4)) →
        ‖p.2‖ ≤ μ * (1 / 4) → ContinuousAt Z.toFun p ∧ ∃ q : ℂ × ℝ,
          Z.toFun p = N.handle j (spacePoint q) ∧ spacePoint q ∈ (N.handle j).source ∧
          zeroSign j * p.1 = μ * q.1.re ∧ q.1.re ∈ Icc (-1 / 2) (r₀ + l₀ + 7 / 4) ∧
            q.1.im ^ 2 + q.2 ^ 2 ≤ 1 / 16) ∧
      IsRayChart Z (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2) (1 / 8) := by
  have hl : 0 < l₀ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hl₀) hη₀.le
  have hB' : r₀ + l₀ + 4 < B := by
    have h1 := H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)
    linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]
  have h0 : N.handle j (spacePoint (0, 0)) ∈ (N.handle j).target :=
    (N.handle j).map_source (by simpa using N.axis_mem_source j (r := 0) (by simp; linarith))
  have hσ : zeroSign j * zeroSign j = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
  obtain ⟨Z, h1, h2, h3, h6, h7⟩ := (N.isScaled j).exists_flatChart (zeroSign_eq j) hμ
    (l := r₀ + l₀ + 7 / 4) (by linarith) (by linarith) (fun t ht => hm t (by linarith))
    (δ := 1 / 8) (by norm_num) (by norm_num) (hH₂.mono (by linarith) (by norm_num)) (n := n₀ j)
    (hn₀ j _ h0 ▸ hn1 _) (hn₀ j) (hx₀ j).1 (hx₀ j).2
  rw [show r₀ + l₀ + 7 / 4 - 1 / 4 = r₀ + l₀ + 3 / 2 by ring] at h7
  have h5 := h7.toFun_eq
  refine ⟨Z, h1, h2, h3, h7.length_eq, ?_, h7.region_eq, fun t => ?_, fun p hp hp' => ?_, h7⟩
  · rw [h6]
    norm_num
  · rw [h5]
    congr 2
    refine Prod.ext ?_ (by simp)
    have h8 : (zeroSign j : ℂ) * zeroSign j = 1 := by exact_mod_cast hσ
    have h9 : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    push_cast
    simp only [Complex.zero_re, ofReal_zero, zero_mul, add_zero]
    rw [← mul_assoc, h8, one_mul, mul_div_cancel_left₀ _ h9]
  · set q : ℂ × ℝ := ((zeroSign j * p.1 + p.2.re * I) / μ, zeroSign j * p.2.im / μ) with hq
    have hq1 : q.1.re = zeroSign j * p.1 / μ := by simp [hq]
    have hq2 : q.1.im ^ 2 + q.2 ^ 2 = (‖p.2‖ / μ) ^ 2 := by
      have h8 : q.1.im = p.2.re / μ := by simp [hq]
      rw [h8, hq, div_pow ‖p.2‖, ← normSq_eq_norm_sq, normSq_apply]
      field_simp
      linear_combination (p.2.im ^ 2) * hσ
    have h8 : q.1.re ∈ Icc (-1 / 2) (r₀ + l₀ + 7 / 4) := by
      rw [hq1]
      exact ⟨(le_div_iff₀' hμ).2 hp.1, (div_le_iff₀' hμ).2 hp.2⟩
    have h9 : q.1.im ^ 2 + q.2 ^ 2 ≤ 1 / 16 := by
      rw [hq2]
      exact (pow_le_pow_left₀ (by positivity) ((div_le_iff₀' hμ).2 hp') 2).trans_eq (by norm_num)
    have h10 := ray_mem_source hd hB (by linarith) j h8 h9 (N := N)
    refine ⟨?_, q, h5 p, h10, by rw [hq1]; field_simp, h8, h9⟩
    rw [show Z.toFun = fun p => N.handle j (spacePoint ((zeroSign j * p.1 + p.2.re * I) / μ,
      zeroSign j * p.2.im / μ)) from funext h5]
    refine ((N.handle j).continuousAt h10).comp (f := fun p : ℝ × ℂ => spacePoint
      ((zeroSign j * p.1 + p.2.re * I) / μ, zeroSign j * p.2.im / μ)) ?_
    refine (isBoundedLinearMap_spacePoint.continuous.comp (by fun_prop)).continuousAt

include hk hδ' hn

/-- **The set where nothing moves** of an aligned field, from a static section that is explicit near
the axes of the handles. It serves for all surfaces that continue this section. -/
theorem exists_stillSet [T2Space M] [CompactSpace M] {G₁ : ExactField o} {V V₀ : Set M}
    (hV : IsOpen V) (hV₀ : V₀ ⊆ V) {v₁ : M → Fin 3 → ℝ} {l₁ : M → ℝ}
    (hv₁ : G₁.IsFilled V₀ v₁ l₁) (hGV : ∀ y ∈ V, G₁.field y = N.field y)
    (hV₀1 : ∀ j, ∀ t ∈ Icc 0 r₀, N.handle j (spacePoint (t, 0)) ∈ V₀)
    (hV₀2 : ∀ j, ∀ t ∈ Icc (r₀ + l₀ / 2 + 1) (H.radius 1), N.handle j (spacePoint (t, 0)) ∉ V₀)
    (hv₁1 : ∀ j, ∀ t : ℝ, t ∈ Icc (-1 / 4) (r₀ + l₀ + 2) →
      v₁ (N.handle j (spacePoint (t, 0))) = zeroSign j • ![1, 0, 0])
    {J₀ : Type} {T₀ : J₀ → LinearTube N.frame} {k₀ : J₀ → ℕ}
    (hT₀ : ∀ i t, k₀ i ≠ 0 → T₀ i (t, 0) ∉ V) {Z : Set M} {s : M → ℍ[ℝ]}
    (hs : ∀ y, G₁.field y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧
      imQ ((√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) * s y =
        s y * imQ (direction N.isFrame u y))
    (hsV : ∀ y ∈ V, G₁.field y ≠ 0 → s y = 0 →
      ∃ j, ∃ t ∈ Ioc 0 (H.radius 1), N.handle j (spacePoint (t, 0)) = y)
    (hsS : ∀ y, (∀ j, ∀ r ∈ Icc 0 r₀, N.handle j (spacePoint (r, 0)) ≠ y) →
      IsSectionAt N.isFrame u (fun y => (√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) T₀ k₀
        (univ ×ˢ Z) (fun _ => s) (0, y))
    (hsD : ∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) (r₀ + l₀ + 7 / 4) →
      p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 → N.handle j (spacePoint p) ∈ V ∧
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint p)), G₁.field y ≠ 0 → s y =
          alphaPart ((√(G₁.field y ⬝ᵥ G₁.field y))⁻¹ • G₁.field y) (n₀ j) ((2 * μ) • x₀ j))
    {r₁ : ℝ} (hr₁ : r₁ + 1 ≤ H.tubeLength) (hVr : ∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ →
      p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 → N.handle j (spacePoint p) ∈ V) :
    ∃ (V₁ V₂ V' : Set M) (s' : M → ℍ[ℝ]) (St : StillSet N.isFrame u (Fin g ⊕ Fin g))
      (χ : Fin g ⊕ Fin g → M → ℝ), IsClosed V₁ ∧ IsOpen V' ∧ V₀ ⊆ V₁ ∧ V₁ ⊆ V₂ ∧ V₂ ⊆ V' ∧
      closure V' ⊆ V ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s' ∧
      (∀ y, imQ (v₁ y) * s' y = s' y * imQ (direction N.isFrame u y)) ∧
      (∀ y ∉ V₁, s' y = s y ∧
        IsSectionAt N.isFrame u v₁ T₀ k₀ (univ ×ˢ Z) (fun _ => s') (0, y)) ∧
      (∀ y ∈ V₁, s' y = 0 → ∀ w : ℍ[ℝ], imQ (v₁ y) * w = w * imQ (direction N.isFrame u y) →
        normalVector N.frame (fun _ => s') 0 y w = 0 → w = 0) ∧
      St.field = N.field ∧
      (∀ y, St.vacuum y = (√√(N.field y ⬝ᵥ N.field y) / ‖s y‖) • s y) ∧
      (∀ j, (St.chart j).toFun '' closure (St.chart j).region ⊆ (N.handle j).target) ∧
      (∀ j, IsRayChart (St.chart j) (N.handle j) H.speed (zeroSign j) μ (r₀ + l₀ + 3 / 2)
        (1 / 8)) ∧
      (∀ j, (St.chart j).spinor = x₀ j) ∧
      St.HasBoxes (fun j => rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)) ∧
      (∀ j, ∀ p : ℂ × ℝ, p.1.re ∈ Icc (-1 / 2) r₁ → p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16 →
        N.handle j (spacePoint p) ∈ V') ∧
      (∀ j, ∀ r ∈ Icc (r₀ + l₀ / 2 + 9 / 8) (H.radius 1), N.handle j (spacePoint (r, 0)) ∉ V₂) ∧
      (∀ j, ∀ r ∈ Icc (r₀ + l₀ / 2 + 5 / 4) (H.radius 1),
        N.handle j (spacePoint (r, 0)) ∉ St.carrier) ∧
      St.carrier ∪ St.domain ⊆ V' ∧ St.IsSlow δ' ∧ St.AreCutoffs η₀ χ ∧
      (∀ j, ∀ r ∈ Icc 0 (r₀ + 3 * l₀ / 4 + 5 / 4),
        ∀ᶠ y in 𝓝 (N.handle j (spacePoint (r, 0))), χ j y = 1) ∧
      ∀ {v : ℝ → M → Fin 3 → ℝ} {l : ℝ → M → ℝ} {J : Type} [Finite J] {T' : J → LinearTube N.frame}
        {k m m' : J → ℕ} {ν' : J → ℝ} {Q : Set (ℝ × M)} {q : (i : J) → Fin (m i) → ℂ → ℂ}
        {q' : (i : J) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → M → ℍ[ℝ]},
        IsSurfaceSection N.isFrame u v T' k m m' ν' V₁ Q q q' σ →
        (∀ t, ∀ y ∈ V', v t y = v₁ y ∧ l t y = l₁ y ∧ σ t y = s' y) → IsSteady N.frame l →
        (∃ c > 0, ∀ t y, c ≤ l t y) →
        (∀ p ∈ Q, p.2 ∉ V₁ → l p.1 p.2 = 1 ∧
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × M => l q.1 q.2) p = 0) →
        (∀ i t, (T' i).IsAdapted N.isFrame u (v t) 0 ∧
          ∀ p, ‖p.2‖ < (T' i).radius → l t (T' i p) = 1) →
        (Pairwise fun i j =>
          Disjoint ((T' i).image (T' i).radius) ((T' j).image (T' j).radius)) →
        (∀ i, Disjoint V' ((T' i).image (T' i).radius)) →
        St.HasSurface v l T' k m m' ν' V₂ Q q q' σ := by
  have hl : 0 < l₀ := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hl₀) hη₀.le
  have hB' : r₀ + l₀ + 4 < B := by
    have h1 := H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)
    linarith [H.tubeLength_le_core, H.le_radius 0 le_rfl]
  have hrad : H.radius 1 < B := by
    have h1 := H.strictMono_radius.monotone (by linarith : 1 ≤ d + 1)
    linarith
  choose Z' hZl hZx hZr hZk hZs hZb hZa hZp hZc using
    exists_chart hμ hd hB hr₀ hη₀ hl₀ hm hH₁ hH₂ hn1 hn₀ hx₀
  have hdisj : Pairwise fun i j => Disjoint (N.handle i).target (N.handle j).target :=
    fun i j hij => (N.disjoint hij).mono subset_union_left subset_union_left
  -- the axes behind the set, and the boxes of the coordinates
  let X (r : ℝ) : Set M := ⋃ j, (fun s : ℝ => N.handle j (spacePoint (s, 0))) ''
    Icc (r₀ + l₀ / 2 + r) (H.radius 1)
  have hX (r : ℝ) (hr : 0 ≤ r) : IsClosed (X r) := isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image_of_continuousOn fun s hs => (N.continuousAt_axis j
      (abs_lt.2 ⟨by linarith [hs.1], hs.2.trans_lt hrad⟩)).continuousWithinAt) |>.isClosed
  set Q : Fin g ⊕ Fin g → Set (ℝ × ℂ) := fun j => {p | zeroSign j * p.1 ∈
    Icc (μ * (-1 / 2)) (μ * (r₀ + l₀ + 7 / 4)) ∧ ‖p.2‖ ≤ μ * (1 / 4)}
  set E : Set M := ⋃ j, (Z' j).toFun '' Q j
  have hE : IsCompact E := isCompact_iUnion fun j => (isCompact_rayBox
    (zeroSign_eq j)).image_of_continuousOn fun p hp => (hZp j p hp.1 hp.2).1.continuousWithinAt
  have hEV : E ⊆ V := iUnion_subset fun j => image_subset_iff.2 fun p hp => by
    obtain ⟨-, q, h1, -, -, h2, h3⟩ := hZp j p hp.1 hp.2
    exact mem_preimage.2 (h1 ▸ (hsD j q h2 h3).1)
  obtain ⟨V₁, hV₁, hV₀₁, hV₁X⟩ := exists_compact_between hv₁.isClosed.isCompact
    (hV.sdiff (hX (9 / 8) (by norm_num)))
    fun y hy => ⟨hV₀ hy, fun h => by
      obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 h
      exact hV₀2 j t ⟨by linarith [ht.1], ht.2⟩ hy⟩
  obtain ⟨V₂, hV₂, hV₁₂, hV₂X⟩ := exists_compact_between hV₁ (hV.sdiff (hX _ (by norm_num))) hV₁X
  have hR₁ : IsCompact (⋃ j, N.handle j '' (spacePoint ''
      {p : ℂ × ℝ | p.1.re ∈ Icc (-1 / 2) r₁ ∧ p.1.im ^ 2 + p.2 ^ 2 ≤ 1 / 16})) :=
    isCompact_iUnion fun j => ((isCompact_setOf_re_mem r₁).image
      isBoundedLinearMap_spacePoint.continuous).image_of_continuousOn
        ((N.handle j).continuousOn.mono (image_subset_iff.2 fun p hp =>
          ray_mem_source hd hB hr₁ j hp.1 hp.2))
  obtain ⟨C, hC, hR₁C, hCV⟩ := exists_compact_between ((hV₂.union hE).union hR₁) hV
    (union_subset (union_subset (hV₂X.trans sdiff_subset) hEV) (iUnion_subset fun j =>
      image_subset_iff.2 (image_subset_iff.2 fun p hp => hVr j p hp.1 hp.2)))
  have hV₂C := subset_union_left.trans hR₁C
  obtain ⟨s', hs', hs'v, hs's, hs'0⟩ := exists_section hn hn1 hv₁ hV₁.isClosed hV₀₁ (T := T₀)
    (k := k₀) (Z := Z) (s := s) (fun i t hi h => hT₀ i t hi (hV₁X h).1) hs fun y hy =>
      hsS y fun j r hr h => hy (h ▸ hV₀1 j r hr)
  -- the points of the axes in the boxes
  have hinj (i j : Fin g ⊕ Fin g) {p : ℝ × ℂ} (hp : p ∈ Q j) {t : ℝ} (ht : t ∈ Ioc 0 (H.radius 1))
      (h : N.handle i (spacePoint (t, 0)) = (Z' j).toFun p) : i = j ∧ zeroSign j * p.1 = μ * t := by
    obtain ⟨-, q, h1, h2, h3, -⟩ := hZp j p hp.1 hp.2
    have h4 := N.axis_mem_source i (r := t) (abs_lt.2 ⟨by linarith [ht.1], ht.2.trans_lt hrad⟩)
    obtain rfl : i = j := not_not.1 fun hij => (hdisj hij).le_bot
      ⟨(N.handle i).map_source h4, h ▸ h1 ▸ (N.handle j).map_source h2⟩
    have h5 := (N.handle i).injOn h4 h2 (h.trans h1)
    have h6 : t = q.1.re := by
      simpa [spacePoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h5
    exact ⟨rfl, by rw [h3, h6]⟩
  have hη4 : 4 / η₀ ≤ l₀ / 4 := by
    rw [div_le_iff₀ hη₀]
    linarith
  choose χ hχ hχI hχs hχ1 hχd using fun j => exists_rayCutoff (Z' j) (zeroSign_eq j) hμ (hZb j) hη₀
    (r := r₀ + 3 * l₀ / 4 + 5 / 4) (by linarith)
  set R : Fin g ⊕ Fin g → Set (ℝ × ℂ) := fun j =>
    {p | zeroSign j * p.1 ∈ Icc (μ * (-1 / 4)) (μ * r₀) ∧ ‖p.2‖ ≤ μ * (1 / 10)}
  have hRQ (j : Fin g ⊕ Fin g) : R j ⊆ Q j := fun p hp =>
    ⟨⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩, by linarith [hp.2]⟩
  set K : Set M := V₂ ∪ ⋃ j, (Z' j).toFun '' R j
  have hK : IsClosed K := (hV₂.union (isCompact_iUnion fun j => (isCompact_rayBox
    (zeroSign_eq j)).image_of_continuousOn fun p hp =>
      (hZp j p (hRQ j hp).1 (hRQ j hp).2).1.continuousWithinAt)).isClosed
  have hKC : K ⊆ interior C :=
    (union_subset_union_right V₂ (iUnion_mono fun j => image_mono (hRQ j))).trans hV₂C
  have hKX : K ⊆ (X (9 / 8))ᶜ := union_subset (fun y hy => (hV₂X hy).2)
    (iUnion_subset fun j => image_subset_iff.2 fun p hp h => by
      obtain ⟨i, t, ht, h1⟩ := mem_iUnion.1 h
      have h2 := (hinj i j (hRQ j hp) ⟨by linarith [ht.1], ht.2⟩ h1).2
      nlinarith [hp.1.2, ht.1])
  have hCV' : interior C ⊆ V := interior_subset.trans hCV
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j * zeroSign j = 1 := by
    rcases zeroSign_eq j with h | h <;> simp [h]
  have hsQ (j : Fin g ⊕ Fin g) : (Z' j).source ⊆ Q j := fun p hp => by
    rw [hZs] at hp
    exact ⟨Ioo_subset_Icc_self hp.1, hp.2.le⟩
  set D : Fin g ⊕ Fin g → Set (ℝ × ℂ) := fun j =>
    rayBox (zeroSign j) μ (-1 / 8) (r₀ + l₀ / 2 + 9 / 8) (1 / 10)
  have hDZ (j : Fin g ⊕ Fin g) : closure (D j) ⊆ (Z' j).region := fun p hp => by
    obtain ⟨h1, h2⟩ := closure_rayBox_subset hp
    rw [hZb]
    exact ⟨⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩, by linarith⟩
  have hDo (j : Fin g ⊕ Fin g) : IsOpen (D j) :=
    (isOpen_Ioo.preimage (f := fun p : ℝ × ℂ => zeroSign j * p.1) (by fun_prop)).inter
      (isOpen_lt (f := fun p : ℝ × ℂ => ‖p.2‖) (by fun_prop) continuous_const)
  have hDX (j : Fin g ⊕ Fin g) (p : ℝ × ℂ) (hp : p ∈ closure (D j)) :
      (Z' j).toFun p ∈ (X (5 / 4))ᶜ := fun h => by
    obtain ⟨i, t, ht, h1⟩ := mem_iUnion.1 h
    have h2 := (hinj i j (hsQ j ((Z' j).closure_subset (subset_closure (hDZ j hp))))
      ⟨by linarith [ht.1], ht.2⟩ h1).2
    nlinarith [(closure_rayBox_subset hp).1.2, ht.1]
  -- the zeros
  have h0 (y : M) (hy : y ∈ K) (h : N.field y = 0 ∨ s y = 0) : ∃ j, y ∈ (Z' j).toFun '' D j := by
    obtain ⟨j, t, ht, rfl⟩ : ∃ j, ∃ t ∈ Ico 0 (r₀ + l₀ / 2 + 9 / 8),
        N.handle j (spacePoint (t, 0)) = y := by
      by_cases hF : N.field y = 0
      · obtain ⟨j, p, hp, rfl⟩ : ∃ j, y ∈ N.handle j '' closedBall 0 H.core := by
          by_contra! h1
          have h2 := N.dotProduct_self y h1
          rw [hF, zero_dotProduct] at h2
          exact zero_ne_one h2
        have h1 := (N.isScaled j).field_apply p (closedBall_subset_ball
          ((H.le_radius 0 le_rfl).trans_lt ((H.strictMono_radius zero_lt_one).trans hrad)) hp)
        rw [hF, eq_comm, smul_eq_zero] at h1
        refine ⟨j, 0, ⟨le_rfl, by linarith⟩, ?_⟩
        rw [H.eq_zero (h1.resolve_left fun h2 => by simpa [h2] using hσ j)]
        congr 1
        ext i
        fin_cases i <;> simp [spacePoint]
      · have hyV := hCV' (hKC hy)
        obtain ⟨j, t, ht, h1⟩ := hsV y hyV (hGV y hyV ▸ hF) (h.resolve_left hF)
        exact ⟨j, t, ⟨ht.1.le, not_le.1 fun h2 => hKX hy (mem_iUnion.2 ⟨j, t, ⟨h2, ht.2⟩, h1⟩)⟩, h1⟩
    refine ⟨j, _, ⟨?_, ?_⟩, hZa j t⟩
    · rw [← mul_assoc, hσ, one_mul]
      exact ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
    · rw [norm_zero]
      positivity
  -- the speed
  have hδ0 : 0 ≤ δ' := by
    have h1 := (H.isRayProfile.deriv_mem_Icc 0).1.trans (hδ' 0)
    rw [hm 0 (by linarith)] at h1
    linarith
  have hd0 (r : ℝ) (hr : r₀ ≤ r) : deriv H.speed r = 0 := IsLocalMax.deriv_eq_zero
    (.of_forall fun t => (H.isRayProfile.length_le_one t).trans_eq (hk r hr).symm)
  have hd1 (r : ℝ) : |deriv H.speed r| ≤ δ' / 40 := by
    rw [abs_of_nonneg (H.isRayProfile.deriv_mem_Icc r).1]
    rcases le_total r₀ r with hr | hr
    · rw [hd0 r hr]
      positivity
    · have h1 := hδ' r
      rwa [hm r (by linarith), mul_one] at h1
  have hk1 (r : ℝ) : |H.speed r| ≤ 1 := abs_le.2 ⟨by
    linarith [H.isRayProfile.length_le_one (-r), H.isRayProfile.odd r],
      H.isRayProfile.length_le_one r⟩
  have hkd (j : Fin g ⊕ Fin g) (t : ℝ) :
      |deriv (Z' j).length t| = |deriv H.speed (zeroSign j * t / μ)| / μ := by
    have h1 : (Z' j).length = fun t => H.speed (zeroSign j / μ * t) := by
      ext t
      rw [hZk, div_mul_eq_mul_div]
    have h2 : |zeroSign j| = 1 := by rcases zeroSign_eq j with h | h <;> simp [h]
    rw [h1, deriv_comp_mul_left, smul_eq_mul, abs_mul, abs_div, h2, abs_of_pos hμ,
      div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  have hδ1 (j : Fin g ⊕ Fin g) : (∀ t, |deriv (Z' j).length t| ≤ δ' * ‖(Z' j).rate‖) ∧
      ∀ p ∈ closure (Z' j).region, p ∉ D j ∨ (Z' j).toFun p ∉ K →
        (Z' j).length p.1 * |deriv (Z' j).length p.1| ≤ δ' * (‖(Z' j).rate‖ ^ 2 * ‖p.2‖) := by
    refine ⟨fun t => ?_, fun p hp h => ?_⟩
    · rw [hkd, hZr]
      calc _ ≤ δ' / 40 / μ := by gcongr; exact hd1 _
        _ ≤ δ' * (2 * μ)⁻¹ := by
          field_simp
          linarith
    · rw [hkd, hZr, hZk]
      set r := zeroSign j * p.1 / μ with hr
      have hpr : zeroSign j * p.1 = μ * r := by rw [hr]; field_simp
      have hR0 : 0 ≤ δ' * ((2 * μ)⁻¹ ^ 2 * ‖p.2‖) := by positivity
      rcases le_total r 0 with h1 | h1
      · exact (mul_nonpos_of_nonpos_of_nonneg (H.isRayProfile.length_nonpos h1)
          (by positivity)).trans hR0
      rcases le_total r₀ r with h2 | h2
      · rw [hd0 r h2, abs_zero, zero_div, mul_zero]
        exact hR0
      have h3 : μ / 10 ≤ ‖p.2‖ := by
        by_contra! h3
        refine h.elim (fun h4 => h4 ⟨?_, ?_⟩) fun h4 => h4 (Or.inr (mem_iUnion.2 ⟨j, p, ?_, rfl⟩))
        · rw [hpr]
          exact ⟨by nlinarith, by nlinarith⟩
        · linarith
        · exact ⟨hpr ▸ ⟨by nlinarith, by nlinarith⟩, by linarith⟩
      calc H.speed r * (|deriv H.speed r| / μ) ≤ 1 * (δ' / 40 / μ) := by
            gcongr
            · exact (le_abs_self _).trans (hk1 r)
            · exact hd1 r
        _ = δ' * ((2 * μ)⁻¹ ^ 2 * (μ / 10)) := by
          field_simp
          ring
        _ ≤ _ := by gcongr
  -- the points of the boxes
  have hQV (j : Fin g ⊕ Fin g) {p : ℝ × ℂ} (hp : p ∈ Q j) : (Z' j).toFun p ∈ interior C :=
    hV₂C (Or.inr (mem_iUnion.2 ⟨j, p, hp, rfl⟩))
  have hQt (j : Fin g ⊕ Fin g) {p : ℝ × ℂ} (hp : p ∈ Q j) :
      (Z' j).toFun p ∈ (N.handle j).target := by
    obtain ⟨-, q, h1, h2, -⟩ := hZp j p hp.1 hp.2
    exact h1 ▸ (N.handle j).map_source h2
  have hs1 (y : M) (hy : y ∈ interior C) (hF : N.field y ≠ 0) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s y ∧ imQ (N.field y) * s y =
        √(N.field y ⬝ᵥ N.field y) • (s y * imQ (direction N.isFrame u y)) := by
    have h1 := hs y (by rwa [hGV y (hCV' hy)])
    rw [hGV y (hCV' hy)] at h1
    refine ⟨h1.1, ?_⟩
    rw [← h1.2, imQ_smul, smul_mul_assoc, smul_inv_smul₀]
    exact Real.sqrt_ne_zero'.2 (by simpa using Matrix.dotProduct_star_self_pos_iff.2 hF)
  have hZs1 (j : Fin g ⊕ Fin g) (p : ℝ × ℂ) (hp : p ∈ (Z' j).source) :
      let y := (Z' j).toFun p
      y ∈ interior C ∧ (N.field y ≠ 0 → s y = ‖(Z' j).rate‖⁻¹ •
        alphaPart ((√(N.field y ⬝ᵥ N.field y))⁻¹ • N.field y) (direction N.isFrame u y)
          (Z' j).spinor) := by
    intro y
    have hy := hQV j (hsQ j hp)
    refine ⟨hy, fun hF => ?_⟩
    obtain ⟨-, q, h1, -, -, h2, h3⟩ := hZp j p (hsQ j hp).1 (hsQ j hp).2
    have h4 := (hsD j q h2 h3).2.self_of_nhds
    rw [← h1, hGV _ (hCV' hy)] at h4
    rw [h4 hF, hn₀ j _ (hQt j (hsQ j hp)), hZr, inv_inv, hZx, alphaPart, alphaPart, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, smul_comm]
  have hZ0 (j : Fin g ⊕ Fin g) : ∃ (n : ℕ) (C : ℝ), ∀ p ∈ closure (Z' j).region,
      |p.1| ^ n ≤ C * |(Z' j).length p.1| := by
    obtain ⟨C', h1⟩ := H.isRayProfile.exists_pow_le (r₀ + l₀ + 7 / 4)
    refine ⟨3, μ ^ 3 * C', fun p hp => ?_⟩
    have h2 := (hsQ j ((Z' j).closure_subset hp)).1
    have h3 : |p.1| = μ * |zeroSign j * p.1 / μ| := by
      rw [abs_div, abs_mul, abs_of_pos hμ, mul_div_cancel₀ _ hμ.ne']
      rcases zeroSign_eq j with h | h <;> simp [h]
    rw [hZk, h3, mul_pow, mul_assoc]
    gcongr
    refine h1 _ (abs_le.2 ⟨?_, (div_le_iff₀' hμ).2 h2.2⟩)
    exact (le_div_iff₀' hμ).2 (by nlinarith [h2.1])
  have hχΛ (j : Fin g ⊕ Fin g) : ∃ Λ > 0, ∃ c > 0, ∀ p ∈ (Z' j).region,
      (Z' j).toFun p ∈ tsupport (χ j) → |(Z' j).length p.1| ≤ Λ * ‖(Z' j).rate‖ ∧
        (‖p.2‖ < c → 0 < (Z' j).length p.1 →
          ∀ i, |frameDeriv N.frame i (χ j) ((Z' j).toFun p)| ≤ η₀ / Λ) := by
    refine ⟨2 * μ, by positivity, μ / 10, by positivity, fun p hp _ => ⟨?_, fun h1 h2 i =>
      hχd j p hp h1 ?_ i⟩⟩
    · rw [hZk, hZr, mul_inv_cancel₀ (by positivity)]
      exact hk1 _
    · by_contra! h3
      rw [hZk] at h2
      exact (H.isRayProfile.length_nonpos
        (div_nonpos_of_nonpos_of_nonneg h3 hμ.le)).not_gt h2
  have hDχ (j : Fin g ⊕ Fin g) (p : ℝ × ℂ) (hp : p ∈ closure (D j)) :
      ∀ᶠ y in 𝓝 ((Z' j).toFun p), χ j y = 1 := by
    have h1 : D j ⊆ rayBox (zeroSign j) μ (-1 / 8) (r₀ + 3 * l₀ / 4 + 5 / 4) (1 / 10) :=
      fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_le (mul_le_mul_of_nonneg_left (by linarith) hμ.le)⟩, hq.2⟩
    exact hχ1 j p (closure_mono h1 hp)
  obtain ⟨St, hSt1, hSt2, hSt3, hStD, hSt4, hSt5, hSt6, hSt7, hSt8⟩ := exists_hasSurface
    N.contMDiff hK isOpen_interior hKC (hX (5 / 4) (by norm_num)).isOpen_compl
    (hKX.trans (compl_subset_compl.2 (iUnion_mono fun j => image_mono (Icc_subset_Icc_left
      (by linarith))))) hs1 Z' (fun i j hij => (hdisj hij).mono
      (image_subset_iff.2 fun p hp => hQt i (hsQ i hp))
      (image_subset_iff.2 fun p hp => hQt j (hsQ j hp))) hZs1 hDo
    (fun j => convex_rayBox _ _ _ _ _) hDZ hDX h0 hδ1 hZ0
    (fun j => ⟨hχ j, hχI j, hχs j⟩) hDχ hχΛ
  refine ⟨V₁, V₂, interior C, s', St, χ, hV₁.isClosed, isOpen_interior,
    hV₀₁.trans interior_subset, hV₁₂.trans interior_subset, subset_union_left.trans hV₂C,
    (closure_minimal interior_subset hC.isClosed).trans hCV, hs', hs'v, hs's, hs'0, hSt1, hSt2,
    fun j => ?_, fun j => ?_, fun j => (hSt3 j).2.2.2.2.trans (hZx j), hStD,
    fun j p hp hp' => hR₁C (.inr (mem_iUnion.2 ⟨j, _, ⟨p, ⟨hp, hp'⟩, rfl⟩, rfl⟩)),
    fun j r hr h => (hV₂X h).2 (mem_iUnion.2 ⟨j, r, hr, rfl⟩),
    fun j r hr h => ?_, hSt4, hSt6, hSt7,
    fun j r hr => ?_, ?_⟩
  · rw [(hSt3 j).1, (hSt3 j).2.1]
    exact image_subset_iff.2 fun p hp => hQt j (hsQ j ((Z' j).closure_subset hp))
  · obtain ⟨h1, h2, h3, h4, -⟩ := hSt3 j
    exact ⟨h3.trans (hZc j).rate_eq, fun t => (congrFun h4 t).trans ((hZc j).length_eq t),
      fun p => (congrFun h1 p).trans ((hZc j).toFun_eq p), h2.trans (hZc j).region_eq⟩
  · exact hSt5 h (mem_iUnion.2 ⟨j, r, hr, rfl⟩)
  · rw [← hZa]
    refine hχ1 j _ (map_mem_closure (f := fun t : ℝ => (zeroSign j * t, (0 : ℂ))) (by fun_prop)
      (s := Ioo (μ * (-1 / 8)) (μ * (r₀ + 3 * l₀ / 4 + 5 / 4))) ?_ fun t ht => ⟨?_, ?_⟩)
    · rw [closure_Ioo (by nlinarith)]
      exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    · rwa [← mul_assoc, hσ, one_mul]
    · rw [norm_zero]
      positivity
  intro v l J _ T' k m m' ν' S' q q' σ hσS hσV hl1 hlc hlS hT hTT hVT
  have hσ2 : IsSurfaceSection N.isFrame u v T' k m m' ν' V₂ S' q q' σ :=
    { hσS with isMovingSectionAt := fun p hp =>
        hσS.isMovingSectionAt p fun h => hp (interior_subset (hV₁₂ h)) }
  refine hSt8 hσ2 hV₂.isClosed subset_union_left (fun t y hy => ?_) ?_ hl1 hlc
    (exists_abs_sub_one_le hn hn1 hσS hl1.toHasBoundedDerivs hV₁.isClosed hV₁₂ hlS hT hTT fun i =>
      (hVT i).mono_left ((hV₁₂.trans interior_subset).trans (subset_union_left.trans hV₂C)))
    hT hTT hVT
  · obtain ⟨h1, h2, h3⟩ := hσV t y hy.1
    have h4 : y ∉ V₁ := fun h => hy.2 (interior_subset (hV₁₂ h))
    rw [h1, h2, h3, ← hGV y (hCV' hy.1), hv₁.field_eq y fun h => h4 (interior_subset (hV₀₁ h))]
    exact ⟨rfl, (hs's y h4).1⟩
  · choose M' hM' using fun j => exists_norm_sub_line_le hv₁.contMDiff_unit hv₁.dotProduct_self
      (Z' j) (zeroSign_eq j) hμ (l := r₀ + l₀ + 3 / 2) (by rw [hZs]; congr 1; ring) fun t ht => by
        have h1 : t = zeroSign j * (μ * (zeroSign j * t / μ)) := by
          rw [mul_div_cancel₀ _ hμ.ne', ← mul_assoc, hσ, one_mul]
        rw [h1, hZa, hZl, hv₁1]
        · simp
        · exact ⟨(le_div_iff₀' hμ).2 (by linarith [ht.1]),
            (div_le_iff₀' hμ).2 (by nlinarith [ht.2])⟩
    obtain ⟨M₀, hM₀⟩ := Finite.exists_le M'
    refine ⟨M₀, fun j p hp h => ?_⟩
    have hps := (Z' j).closure_subset hp
    rw [hZb] at hp
    have h1 := closure_rayBox_subset hp
    have h2 : μ * (-1 / 4) < zeroSign j * p.1 ∨ μ / 10 < ‖p.2‖ := by
      by_contra! h2
      refine h.elim (fun h3 => ?_) fun h3 =>
        h3 (Or.inr (mem_iUnion.2 ⟨j, p, ⟨⟨h1.1.1, ?_⟩, ?_⟩, rfl⟩))
      · nlinarith [(closure_rayBox_subset h3).1.1]
      · nlinarith
      · linarith
    filter_upwards [hM' j p hp h2, (Z' j).isFlatLine.isFlatRegion.isOpen.mem_nhds hps]
      with q hq hqs t
    rw [(hσV t _ (hQV j (hsQ j hqs))).1]
    exact hq.trans (by gcongr; exact hM₀ j)

end Still

end AlignedField

end SeibergWitten.HeegaardPlug
