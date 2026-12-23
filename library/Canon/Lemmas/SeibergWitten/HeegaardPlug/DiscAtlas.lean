/-
The surface of a holomorphic disc as a wide strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeOverlap
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameNorms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges

/-!
# The surface of a disc as a wide strip

The surface of a holomorphic disc lies over a strip that is wider than the one of the disc: over the
pages it consists of the tuples of the disc, and behind the edges it goes on in the handles, with
one sheet for each handle. In a complex linear frame along the disc that is standard near the edges,
the functions on this strip are normal fields of the surface.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.exists_isAtlas`: **pages and sheets of a disc**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation FloerAnalysis.TR
open HeegaardFloer Manifold MeasureTheory Metric FurtherProofs.InstantonKnot
open SeibergWitten.DiscSurface SeibergWitten.VortexSurface Set SymmetricProductSpace Topology
open scoped BoundedContinuousFunction ComplexConjugate ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] [Nonempty S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {X : Fin g ⊕ Fin g → ℂ → ℂ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}

omit [T2Space M] [CompactSpace M] in
/-- A larger constant. -/
private theorem isCurveChart_of_le {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {τ : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ}
    {foot : ℝ × M → ℝ × M} {K K' : ℝ} {U : Set ℂ} {F : ℂ → ℝ × M} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (h : IsCurveChart he τ v σ P B d foot K U F k k' A A' C) (hK : 0 < K)
    (hK' : K ≤ K') : IsCurveChart he τ v σ P B d foot K' U F k k' A A' C :=
  { h with
    curveIntegral_le := fun φ hφ Q hQ hQU h' g hg => by
      obtain ⟨h1, h2⟩ := h.curveIntegral_le φ hφ Q hQ hQU h' g hg
      have h3 : 0 ≤ ∫ z in U, ‖g z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK' h3), h2.trans
        (mul_le_mul_of_nonneg_right hK' (nonneg_of_mul_nonneg_right (h3.trans h2) hK))⟩ }

/-- Continuous functions that agree near an edge agree at the edge. -/
private theorem eq_of_eq_near_edge {f f' : ℂ → ℂ} {j : Fin g ⊕ Fin g} {z : ℂ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hz : (edgeCoord (zeroSign j) z).re = 0) (hf : ContinuousAt f z) (hf' : ContinuousAt f' z)
    (h : ∀ x, (edgeCoord (zeroSign j) x).re ∈ Ioo 0 ℓ → f x = f' x) : f z = f' z := by
  have hσ : (zeroSign j : ℝ) ^ 2 = 1 := by cases j <;> simp [zeroSign]
  let γ (t : ℝ) : ℂ := edgeCoord (zeroSign j) (edgeCoord (zeroSign j) z + t)
  have h1 : γ 0 = z := by
    simp only [γ, ofReal_zero, add_zero]
    exact edgeCoord_edgeCoord hσ z
  have h2 : Filter.Tendsto γ (𝓝[>] 0) (𝓝 z) := by
    have h2 : ContinuousAt γ 0 := ((hasFDerivAt_edgeCoord _ _).continuousAt).comp (by fun_prop)
    exact h1 ▸ h2.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp h2) (hf'.tendsto.comp h2) ?_
  filter_upwards [Ioo_mem_nhdsGT hℓ] with t ht
  refine h _ ?_
  rwa [show (edgeCoord (zeroSign j) (γ t)).re = t by
    rw [show edgeCoord (zeroSign j) (γ t) = _ from edgeCoord_edgeCoord hσ _, add_re, hz, zero_add,
      ofReal_re]]

/-- The terms of a sheet and of a wall. -/
private theorem term_sub_wallField {W W' : Fin g → ℝ × ℝ →ᵇ ℝ} {S₀ : ℂ →L[ℝ] ℂ} {m c' : ℝ}
    {i : Fin g} {s : Bool} {q : ℝ × ℝ} (hW : W i q = if s then -m else m) (hW' : W' i q = c')
    (b : EuclideanSpace ℂ (Fin g)) : (-S₀) (b i) - wallField W W' q b i =
      -(S₀ (b i) - (c' * (b i - conj (b i)) +
        zeroSign (edgeHandle i s) * m * I * conj (b i))) := by
  rw [wallField_apply, wallMap_apply, hW, hW', neg_apply]
  have h1 : b i - conj (b i) = 2 * (b i).im * I := by
    apply Complex.ext <;> simp
    ring
  rw [h1]
  cases s <;> simp [edgeHandle, zeroSign] <;> ring

section Sheet

variable {t r : ℝ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
    (fun ζ => stripForm u (ζ.re, ζ.im)) X t} {E : Set ℂ} {π : ℝ × M → ℂ}
  {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} {A : EdgeAxis w d} {C y₀ y₁ : ℝ} {F₁ : ℂ → ℝ × M}
  {E' k : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n₂ : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ} {B : Set ℝ} {m c' : ℂ → ℝ}
  {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g} {ξ : StripSections g p}

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- The sheet behind an edge is not over the pages. -/
private theorem place_eq_two
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X)
    (hμ : D.μ ≤ ℓ / 4) (hE : D.IsOverPages (8 * D.μ) r E) (hm : D.IsMotionMap Φ ξ E π N N')
    {j : Fin g ⊕ Fin g} (hS : D.IsEdgeSheet A j C y₀ y₁ F₁ E' k n₁ n₂ S₀ B m c') {z : ℂ}
    (hz : (edgeCoord (zeroSign j) z).re ∈ Ioc (y₁ - 8 * D.μ) 0) : π (F₁ z) = 2 := by
  have hε := hP.mem_Ioc
  have hμ0 := D.pos
  refine hm.eq_two _ fun h => ?_
  obtain ⟨-, s, hs, hp⟩ | ⟨h', -⟩ := hm.exists_eq (F₁ z)
  swap
  · exact h' h
  obtain ⟨h1, -⟩ := hE.mem_region _ h _ hs
  obtain ⟨h2, h3⟩ := F.mem_source_narrowPoint hε (μ := D.μ) (x := (π (F₁ z), s))
    ⟨hE.mem_Ioo _ h, h1⟩
  have h4 : F.page (s, 2 - (narrowPoint ε D.μ (π (F₁ z), s)).1.re) = (F₁ z).2 :=
    congrArg Prod.snd hp
  rcases hz.2.lt_or_eq with h5 | h5
  · exact D.page_notMem _ h2 h3 (h4 ▸ hS.mem_support z ⟨hz.1, h5⟩)
  -- the edge itself
  · have hℓ := hP.edge_mem_Ioc
    have h6 := hS.page z ⟨h5.ge, by linarith [hℓ.1]⟩
    have hc : 1 / 2 ≤ 1 - 2 * ε := by linarith [hε.2]
    have h7 : (edgeCoord (zeroSign j) (discPlace ε D.μ z)).re ∈ Ioo 0 ℓ := by
      rw [re_edgeCoord_discPlace j (by linarith), h5, mul_zero, zero_add, mem_Ioo,
        div_lt_iff₀ (by linarith)]
      exact ⟨div_pos hμ0 (by linarith), by nlinarith [hℓ.1]⟩
    have h8 := D.field.page_mem j _ 0 ((hP.norm_le j _ h7).1.trans_lt
      (half_lt_self (hℓ.1.trans_le hP.edge_le))) ⟨by linarith [hℓ.1, hP.edge_le], by linarith⟩
    have h9 : 3 / 2 - zeroSign j * (1 / 2 - ε + 0) = 2 - (ε + (1 - 2 * ε : ℝ) * z : ℂ).re := by
      rw [add_re, ofReal_re, re_ofReal_mul]
      simp only [edgeCoord] at h5
      have h10 := zeroSign_eq j
      rcases h10 with h10 | h10 <;> rw [h10] at h5 ⊢
      · linear_combination -(1 - 2 * ε) * h5
      · linear_combination (1 - 2 * ε) * h5
    rw [h9] at h8
    have h10 := congrArg Prod.snd (F.page.injOn h2 h8 (h4.trans (congrArg Prod.snd h6)))
    rw [show 2 - (narrowPoint ε D.μ (π (F₁ z), s)).1.re = _ from h10, ← h9] at h3
    rcases zeroSign_eq j with h | h <;> rw [h] at h3 <;> linarith [h3.1, h3.2]

omit [T2Space M] [CompactSpace M] [CompactSpace S] in
/-- The points over the pages near an edge are on the sheets. -/
private theorem exists_sheet_eq
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X)
    (hμ : D.μ ≤ ℓ / 8) (hm : D.IsMotionMap Φ ξ E π N N') {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ}
    {x₀ x₁ : Fin g ⊕ Fin g → ℝ} {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M}
    {E' k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ}
    {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ} {B : Fin g ⊕ Fin g → Set ℝ}
    {m c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (hS : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E' j) (k j) (n₁ j) (n₂ j) (S₀ j) (B j)
      (m j) (c' j)) {x : ℝ × M} {z : ℂ} (hz : discPlace ε D.μ z = π x) (hx : π x ∈ E) {i : Fin g}
    {s : Bool} (hz' : (edgeCoord (zeroSign (edgeHandle i s)) z).re ∈ Ioo 0 (ℓ / 8)) :
    ∃ i', F₁ (edgeHandle i' s) z = x := by
  have hε := hP.mem_Ioc
  have hμ0 := D.pos
  obtain ⟨j, hj⟩ : ∃ j, j = edgeHandle i s := ⟨_, rfl⟩
  rw [← hj] at hz'
  obtain ⟨-, p, hp, hpx⟩ | ⟨h, -⟩ := hm.exists_eq x
  swap
  · exact absurd hx h
  have h1 : (edgeCoord (zeroSign j) (π x)).re ∈ Ioo 0 ℓ := by
    rw [← hz, re_edgeCoord_discPlace j (by linarith [hε.2]), mem_Ioo,
      div_lt_iff₀ (by linarith [hε.2])]
    have h2 : 0 < 1 - 2 * ε := by linarith [hε.2]
    have := hz'.1
    exact ⟨by positivity, by nlinarith [hz'.2, hε.1, hε.2]⟩
  have h2 := hP.mem_points_iff j _ h1 p
  rw [show (⟨1 / 2 + zeroSign j * (1 / 2 - (edgeCoord (zeroSign j) (π x)).re),
    (edgeCoord (zeroSign j) (π x)).im⟩ : ℂ) = π x from
      edgeCoord_edgeCoord (by cases j <;> simp [zeroSign]) _] at h2
  obtain ⟨j', h3, rfl⟩ := h2.1 hp
  obtain ⟨i', rfl⟩ : ∃ i', j' = edgeHandle i' s := by
    subst hj
    cases s <;> rcases j' with i' | i' <;> simp [edgeHandle, zeroSign] at h3 ⊢ <;> norm_num at h3
  rw [← h3] at hz'
  refine ⟨i', ((hS _).derivMap_eq hP (by linarith [hP.edge_mem_Ioc.1]) (z := z)
    ⟨hz'.1, by linarith [hz'.2, hP.edge_mem_Ioc.1]⟩ 0).1.trans ?_⟩
  rw [hz, h3]
  exact hpx

/-- The functions over the pages, off the set `Z`. -/
private theorem exists_isStripLift_pages (hD : IsPlugDiagram a b c T)
    (R : RegularDisc p a b s x y u n)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : IsDiscFrame R.chart R.curve G) {Z : Set ℂ}
    (hr : 0 < r) (hE : D.IsOverPages (8 * D.μ) r E) (hm : D.IsMotionMap R.chart R.curve E π N N')
    {ℓ' : ℝ} (hμ : D.μ ≤ ℓ' / 32)
    (hZE : ∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior Z → discPlace ε D.μ z ∈ E)
    {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} :
    let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
    let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
    (∀ q ∈ strip, S₁ q =
      widePotential (Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)) G
        (-D.μ / (1 - 2 * ε)) k₀ (q.1 + q.2 * I)) →
    ∃ K', IsStripLift D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor D.radius D.foot K'
      (fun _ => {z | z ∉ Z ∧ z.re ∈ Ioo (ℓ' / 2) (1 - ℓ' / 2)})
      (fun p => (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p)
      (fun p => (N p).comp ((G ((π p).re, (π p).im)).comp e))
      (fun p => (N' p).comp ((G ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e)))
      (fun _ => -(I • .id ℝ (EuclideanSpace ℂ (Fin g)))) (fun _ => .id ℝ _)
      fun z => S₁ (z.re, z.im) := by
  intro k₀ e hS₁
  have hε := hP.mem_Ioc
  have hμ0 := D.pos
  have hμε := hE.mem_Ioc.2
  have hc₁ : 1 / 2 ≤ 1 - 2 * ε := by linarith [hε.2]
  have hk : k₀ ∈ Icc (1 / 2) 2 := scale_mem_Icc hε.2 ⟨hμ0.le, by linarith [hε.2]⟩
  have hq (x : ℂ) := add_mul_discPlace (ε := ε) (μ := D.μ) (by linarith) (by linarith) x
  have hq' (ζ : ℂ) := discPlace_add_mul (ε := ε) (μ := D.μ) (by linarith) (by linarith) ζ
  let A' : Set ℂ := {ζ | ((-D.μ / (1 - 2 * ε) : ℝ) + k₀ * ζ : ℂ).re ∈ Icc (ℓ' / 2) (1 - ℓ' / 2) ∧
    ((-D.μ / (1 - 2 * ε) : ℝ) + k₀ * ζ : ℂ) ∉ interior Z}
  have hc : Continuous fun ζ : ℂ => ((-D.μ / (1 - 2 * ε) : ℝ) + k₀ * ζ : ℂ) := by fun_prop
  have hA : IsClosed A' := (isClosed_Icc.preimage (continuous_re.comp hc)).inter
    (isOpen_interior.isClosed_compl.preimage hc)
  have hAE : A' ⊆ E := fun ζ hζ =>
    hq' ζ ▸ hZE _ ⟨by linarith [hζ.1.1], by linarith [hζ.1.2]⟩ hζ.2
  obtain ⟨K₁, hK₁⟩ := hP.exists_isStripLift hD R.isWhitneyDisk R.isDiscChart
    R.isHolomorphicDisk R.isSectionOf hA (x₁ := 8 * D.μ) (by positivity) (fun ζ hζ => by
      refine ⟨?_, hE.nodup ζ (hAE hζ), fun h => (hE.mem_region ζ (hAE hζ) _ h).1 rfl⟩
      have h1 := hζ.1
      rw [← hq' ζ, re_discPlace]
      generalize ((-D.μ / (1 - 2 * ε) : ℝ) + k₀ * ζ : ℂ).re = x at h1
      have h2 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith
      rw [mem_Icc, le_div_iff₀ h2, div_le_iff₀ h2]
      constructor <;> nlinarith [h1.1, h1.2]) hG
  refine ⟨K₁, (hK₁ hE hr hAE hm (-D.μ / (1 - 2 * ε)) k₀ hk).congr
    D.isDiscSection.isCurveSetting.isRetraction
    (fun _ z hz => ⟨discPlace ε D.μ z, ⟨?_, ?_⟩, hq z⟩) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩)
      fun _ z hz => ⟨(neg_smul _ _).symm, rfl, ?_⟩⟩
  · rw [hq]
    exact Ioo_subset_Icc_self hz.2
  · rw [hq]
    exact fun h => hz.1 (interior_subset h)
  · have h1 := hS₁ (z.re, z.im) ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩, mem_univ _⟩
    simpa only [re_add_im] using h1

end Sheet

/-- **Pages and sheets of a disc.** The surface of a disc lies over a wide strip. The constant does
not depend on the setting. -/
theorem IsDiscPlan.exists_isAtlas (hD : IsPlugDiagram a b c T) (R : RegularDisc p a b s x y u n)
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) X) {ℓ' : ℝ}
    (hℓ' : 0 < ℓ') (hℓ : ℓ' ≤ ℓ / 4) {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hG : IsWideFrame R P ν X ℓ' G) :
    ∃ K' > 0, ∀ {t : ℝ} {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁
        (fun ζ => stripForm u (ζ.re, ζ.im)) X t} {r : ℝ} {E Z : Set ℂ} {π : ℝ × M → ℂ}
      {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]},
      -- the part over the pages, up to the edges
      0 < r → D.IsOverPages (8 * D.μ) r E → D.IsMotionMap R.chart R.curve E π N N' →
      D.μ ≤ ℓ' / 64 → (∀ z ∈ Z, z.re ∈ Icc (ℓ' / 2) (1 - ℓ' / 2)) →
      (∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior Z → discPlace ε D.μ z ∈ E) →
      -- the sheets
      ∀ {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
        {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M} {E' k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
        {n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ} {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ}
        {B : Fin g ⊕ Fin g → Set ℝ} {m c' : Fin g ⊕ Fin g → ℂ → ℝ}, 1 ≤ C →
      (∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E' j) (k j) (n₁ j) (n₂ j) (S₀ j) (B j)
        (m j) (c' j)) →
      -- the potential and the walls
      ∀ {S₁ : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
        {W W' : Fin g → ℝ × ℝ →ᵇ ℝ},
      let k₀ : ℝ := (1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε)
      let e := (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin g => ℂ).toContinuousLinearMap
      (∀ q ∈ strip, S₁ q =
        widePotential (Transverse.chartRep R.chart (complexStructurePath _) (CR.rep R.curve)) G
          (-D.μ / (1 - 2 * ε)) k₀ (q.1 + q.2 * I)) →
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo (x₁ (.inr i) - 4 * D.μ) 0 →
        W i (z.re, z.im) = m (.inr i) z ∧ W' i (z.re, z.im) = c' (.inr i) z) →
      (∀ i, ∀ z : ℂ, z.re ∈ Ioo 1 (1 - x₁ (.inl i) + 4 * D.μ) →
        W i (z.re, z.im) = -m (.inl i) z ∧ W' i (z.re, z.im) = c' (.inl i) z) →
      (D.edgeSheets F₁ E' k n₂ S₀).IsAtlas D.field.isFrame D.u D.v D.domain D.σ D.form D.spinor
        D.radius D.foot (max K' C) (4 * D.μ) (ℓ' / 2) Z
        (edgePlaces fun j => -D.field.delay j / (1 - 2 * ε)) (edgePlaces x₁)
        (fun p => (-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π p)
        (fun p => (N p).comp ((G ((π p).re, (π p).im)).comp e))
        (fun p => (N' p).comp ((G ((π p).re, (π p).im)).comp ((k₀ * I : ℂ) • e))) S₁ W W' := by
  have hε := hP.mem_Ioc
  have hℓ0 := hP.edge_mem_Ioc
  obtain ⟨K', hK', hK⟩ := hP.exists_frameNorm_le hD R.isWhitneyDisk R.isDiscChart
    R.isHolomorphicDisk R.isSectionOf hG.isDiscFrame
      (hG.exists_norm_le.imp fun _ h q hq => (h q hq).2)
  refine ⟨K', hK', ?_⟩
  intro t D r E Z π N N' hr hE hm hμ hZℓ hZE A C x₀ x₁ F₁ E' k n₁ n₂ S₀ B m c' hC hS S₁ W W' k₀ e
    hS₁ hW hW'
  have hμ0 := D.pos
  have hμε := hE.mem_Ioc.2
  have hc₁ : 1 / 2 ≤ 1 - 2 * ε := by linarith [hε.2]
  have hk : k₀ ∈ Icc (1 / 2) 2 := scale_mem_Icc hε.2 ⟨hμ0.le, by linarith [hε.2]⟩
  have hq (x : ℂ) := add_mul_discPlace (ε := ε) (μ := D.μ) (by linarith) (by linarith) x
  have hq' (ζ : ℂ) := discPlace_add_mul (ε := ε) (μ := D.μ) (by linarith) (by linarith) ζ
  have hfar : 1 ≤ ((-D.μ / (1 - 2 * ε) : ℝ) + k₀ * 2 : ℂ).re := by
    have h1 : ((-D.μ / (1 - 2 * ε) : ℝ) + k₀ * 2 : ℂ).re = 2 + 3 * D.μ / (1 - 2 * ε) := by
      rw [add_re, ofReal_re, re_ofReal_mul, re_ofNat]
      simp only [k₀]
      field_simp
      ring
    have h2 : 0 < 3 * D.μ / (1 - 2 * ε) := div_pos (by linarith) (by linarith)
    linarith
  have hd (i : Fin g) (s : Bool) (z : ℂ)
      (hz : z ∈ sheetPart (4 * D.μ) (ℓ' / 2) (edgePlaces x₁) i s) :
      (edgeCoord (zeroSign (edgeHandle i s)) z).re ∈
        Ioo (x₁ (edgeHandle i s) - 4 * D.μ) (ℓ' / 2) ∧
      (z.re ∈ Ioo 0 1 ↔ 0 < (edgeCoord (zeroSign (edgeHandle i s)) z).re) ∧
      (z.re ∈ Icc 0 1 ↔ 0 ≤ (edgeCoord (zeroSign (edgeHandle i s)) z).re) := by
    have h1 := mem_sheetPart_edgePlaces.1 hz
    refine ⟨h1, ?_⟩
    rw [re_edgeCoord_edgeHandle] at h1 ⊢
    cases s <;> simp only [if_true, Bool.false_eq_true, if_false, mem_Ioo, mem_Icc] at h1 ⊢ <;>
      refine ⟨⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩, fun h => ?_, fun h => ⟨?_, ?_⟩⟩ <;>
      linarith [h1.2, hℓ0.2]
  have hsub (i : Fin g) (s : Bool) : sheetPart (4 * D.μ) (ℓ' / 2) (edgePlaces x₁) i s ⊆
      edgePart (edgeHandle i s) (x₁ (edgeHandle i s) - 8 * D.μ) (ℓ / 4) := fun z hz =>
    ⟨by linarith [(hd i s z hz).1.1], by linarith [(hd i s z hz).1.2]⟩
  have hinl (i : Fin g) (s : Bool) : edgeHandle i s = .inl i ∨ edgeHandle i s = .inr i := by
    cases s <;> simp [edgeHandle]
  have hI (i : Fin g) (s : Bool) (z : ℂ)
      (hz : (edgeCoord (zeroSign (edgeHandle i s)) z).re ∈ Ioo 0 (ℓ' / 2)) : z.re ∈ Icc 0 1 := by
    rw [re_edgeCoord_edgeHandle] at hz
    cases s <;> simp only [if_true, Bool.false_eq_true, if_false] at hz <;> constructor <;>
      linarith [hz.1, hz.2, hℓ0.2]
  have key (i : Fin g) (s : Bool) (z : ℂ)
      (hz : (edgeCoord (zeroSign (edgeHandle i s)) z).re ∈ Ioo 0 (ℓ' / 2)) :=
    hm.value_collar hD hP hE hG hℓ' hℓ (by linarith) (hinl i s) (hS _) hz (hZE z (by
      rw [re_edgeCoord_edgeHandle] at hz
      cases s <;> simp only [if_true, Bool.false_eq_true, if_false] at hz <;> constructor <;>
        linarith [hz.1, hz.2, hℓ0.2]) fun h => by
      have h1 := hZℓ z (interior_subset h)
      rw [re_edgeCoord_edgeHandle] at hz
      cases s <;> simp only [if_true, Bool.false_eq_true, if_false] at hz <;>
        linarith [hz.1, hz.2, h1.1, h1.2])
  exact {
    exists_isStripLift := exists_isStripLift_pages hD R hP hG.isDiscFrame hr hE hm (by linarith)
      hZE hS₁
    integral_le := fun {a} ha => by
      obtain ⟨h1, h2⟩ := hK hr hE hm (-D.μ / (1 - 2 * ε)) k₀ hk (a := a)
        ⟨ha.contDiff, ha.hasCompactSupport, fun z hz => ⟨_, hZE z
          ⟨by linarith [(ha.tsupport_subset hz).2.1], by linarith [(ha.tsupport_subset hz).2.2]⟩
            fun h => (ha.tsupport_subset hz).1 (interior_subset h), hq z⟩⟩
      have h3 : 0 ≤ ∫ z, ‖a z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (nonneg_of_mul_nonneg_right (h3.trans h1) hK')),
          h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h3)⟩
    exists_isCurveChart := fun i s => ⟨_, hsub i s,
      isCurveChart_of_le (hS _).isCurveChart (by linarith) (le_max_right _ _)⟩
    continuousOn := fun i s => ⟨(hS _).continuousOn.mono (hsub i s),
      (hS _).contDiffOn_factor.continuousOn.mono (hsub i s),
        (hS _).isWalled.continuousOn.neg.mono (hsub i s)⟩
    mem_interior := fun i s z hz => by
      obtain ⟨h1, h2, -⟩ := (hS _).mem_region z (hsub i s hz)
      exact ⟨D.region_subset h1, h2⟩
    eq_of_eq := fun i i' s s' z z' hz hz' h => by
      have h1 : edgeHandle i s = edgeHandle i' s' := by_contra fun h1 =>
        disjoint_left.1 (D.field.disjoint h1) ((hS _).mem_region z (hsub i s hz)).2.2
          (show (F₁ (edgeHandle i s) z).2 ∈ _ from
            congrArg Prod.snd h ▸ ((hS _).mem_region z' (hsub i' s' hz')).2.2)
      obtain ⟨rfl, rfl⟩ := edgeHandle_inj.1 h1
      exact ⟨rfl, rfl, (hS _).injOn (hsub i s hz) (hsub i s hz') h⟩
    page := fun i s z hz h => by
      have h1 := key i s z ⟨(hd i s z hz).2.1.1 h, (hd i s z hz).1.2⟩
      have h2 : π (F₁ (edgeHandle i s) z) = discPlace ε D.μ z := (h1 0).1
      refine ⟨(congrArg (fun ζ => ((-D.μ / (1 - 2 * ε) : ℝ) : ℂ) + k₀ * ζ) h2).trans (hq z),
        fun b => ?_⟩
      obtain ⟨-, h3, h4, -⟩ := h1 b
      rw [← h2] at h3 h4
      exact ⟨h3, h4⟩
    notMem := fun i s z hz h => by
      have h1 := place_eq_two hP (by linarith) hE hm (hS (edgeHandle i s)) (z := z)
        ⟨by linarith [(hd i s z hz).1.1], not_lt.1 fun h1 => h ((hd i s z hz).2.1.2 h1)⟩
      change ((-D.μ / (1 - 2 * ε) : ℝ) + k₀ * π (F₁ (edgeHandle i s) z) : ℂ).re ∉ Ioo 0 1
      rw [h1]
      exact fun h2 => h2.2.not_ge hfar
    exists_point := fun i s t y h0 h h' => by
      have h1 : π (t, y) ∈ E := by
        by_contra h1
        rw [hm.eq_two _ h1] at h'
        exact h'.2.not_ge hfar
      exact exists_sheet_eq hP (by linarith) hm hS (hq' _) h1 (i := i)
        ⟨(hd i s _ h).2.1.1 h', by linarith [(hd i s _ h).1.2]⟩
    term_eq := fun i s z hz h => by
      have hz' := hsub i s hz
      refine ⟨(((hS _).factors z hz').2.2.2.1 h).2, fun b => ?_⟩
      have h1 (x : ℂ) (hx : (edgeCoord (zeroSign (edgeHandle i s)) x).re ∈ Ioo 0 (ℓ' / 2)) :
          (-S₀ (edgeHandle i s) x) (b i) = S₁ (x.re, x.im) b i := by
        rw [hS₁ _ ⟨hI i s x hx, mem_univ _⟩, re_add_im]
        exact (key i s x hx b).2.2.2.symm
      rcases ((hd i s z hz).2.2.1 h).lt_or_eq with h2 | h2
      · exact h1 z ⟨h2, (hd i s z hz).1.2⟩
      · refine eq_of_eq_near_edge (f := fun x => (-S₀ (edgeHandle i s) x) (b i))
          (f' := fun x => S₁ (x.re, x.im) b i) (half_pos hℓ') h2.symm ?_ ?_ h1
        · exact (((hS _).isWalled.continuousOn.continuousAt ((isOpen_Ioo.preimage
            (continuous_re.comp (continuous_iff_continuousAt.2 fun z =>
              (hasFDerivAt_edgeCoord _ z).continuousAt))).mem_nhds hz')).neg).clm_apply
                continuousAt_const
        · exact ((PiLp.continuous_apply 2 _ i).comp ((S₁.continuous.comp
            (continuous_re.prodMk continuous_im)).clm_apply continuous_const)).continuousAt
    norm_sub_le := fun i s z hz h => by
      have hz' := hsub i s hz
      have h0 : (edgeCoord (zeroSign (edgeHandle i s)) z).re < 0 :=
        not_le.1 fun h1 => h ((hd i s z hz).2.2.2 h1)
      have h1 := (hd i s z hz).1.1
      have h2 : W i (z.re, z.im) = (if s then -m (edgeHandle i s) z else m (edgeHandle i s) z) ∧
          W' i (z.re, z.im) = c' (edgeHandle i s) z := by
        rw [re_edgeCoord_edgeHandle] at h0 h1
        cases s
        · exact hW i z ⟨h1, h0⟩
        · exact hW' i z ⟨by linarith [show 1 - z.re < 0 from h0],
            by linarith [show x₁ (.inl i) - 4 * D.μ < 1 - z.re from h1]⟩
      refine ⟨((hS _).factors z hz').2.1, fun b => ⟨?_, fun h' => ?_⟩⟩
      · refine (congrArg norm (term_sub_wallField h2.1 h2.2 b)).trans_le ?_
        rw [norm_neg]
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right K' C) (norm_nonneg _))
        rw [re_edgeCoord_edgeHandle] at h0
        cases s
        · refine (congrArg norm ?_).trans_le ((hS (.inr i)).isWalled.left z hz' h0 (b i))
          simp only [edgeHandle, zeroSign, Bool.false_eq_true, if_false, Sum.elim_inr]
          push_cast
          ring
        · refine (congrArg norm ?_).trans_le ((hS (.inl i)).isWalled.right z hz'
            (by linarith [show 1 - z.re < 0 from h0]) (b i))
          simp only [edgeHandle, zeroSign, if_true, Sum.elim_inl]
          push_cast
          ring
      · have h3 (j : Fin g ⊕ Fin g) : -D.field.delay j / (1 - 2 * ε) < 0 :=
          div_neg_of_neg_of_pos (neg_neg_of_pos (D.field.delay_pos hμ0 (by linarith [hP.two_lt]) j))
            (by linarith)
        obtain ⟨-, -, -, h4, h5⟩ := (hS (edgeHandle i s)).axis z ⟨hz'.1, by
          rw [re_edgeCoord_edgeHandle] at h0 ⊢
          cases s
          · refine not_lt.1 fun h4 => h' ⟨h4.le, ?_⟩
            simp only [edgePlaces, if_true]
            linarith [h3 (.inl i), show z.re < 0 from h0]
          · refine not_lt.1 fun h4 => h' ⟨?_, ?_⟩
            · simp only [edgePlaces, Bool.false_eq_true, if_false]
              linarith [h3 (.inr i), show 1 - z.re < 0 from h0]
            · simp only [edgePlaces, if_true]
              linarith [show -D.field.delay (.inl i) / (1 - 2 * ε) < 1 - z.re from h4]⟩
        refine ⟨h4, sub_eq_zero.1 ((term_sub_wallField h2.1 h2.2 b).trans ?_)⟩
        rw [(h5 (b i)).1, sub_self, neg_zero] }

end SeibergWitten.HeegaardPlug
