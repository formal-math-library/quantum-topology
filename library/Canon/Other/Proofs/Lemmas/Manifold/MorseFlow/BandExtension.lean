import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.BandExtension.Shift
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LowEquiv
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SaddleBijection
import Canon.Other.Proofs.Lemmas.Manifold.ShearOrientation

/-!
# Extending surface maps which are linear in bands over the lower part

A diffeomorphism of middle surfaces which carries bands of saddles of index one to bands of such
saddles, keeping or reversing both parameters near the cores up to a translation of the first, is
the surface map of an identification of the lower parts: shifted in time, it is linear in the
charts at the saddles and extends over their orbits and over the sources.

## Main definitions and results

* `HeegaardFlow.MiddleSurface.SaddleBands.height`: the time along the tube of a saddle;
* `HeegaardFlow.MiddleSurface.timeShift`: a surface map with a shift of time;
* `HeegaardFlow.MiddleSurface.SaddleBands.exists_lowEquiv_collar`.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- The coordinates are local diffeomorphisms off both graphs. -/
theorem isLocalDiffeomorphAt_coords {x : M.carrier} (hx : x ∈ range m.collar) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ m.coords x := by
  have := m.connectedSpace
  exact ⟨(m.isLocalDiffeomorph.toPartialDiffeomorphOfInjective m.injective).symm, hx,
    fun _ _ => rfl⟩

namespace SaddleBands

variable {m} (B : m.SaddleBands) (q : H.zeros 1) {w : ℝ} {y : EuclideanSpace ℝ (Fin 3)}

/-- The time of a point of the tube of a saddle. -/
def height (p : ℝ × ℝ) : ℝ :=
  (m.coords ((B.chart q).symm (saddleTube (B.radius q) B.thickness p))).2

/-- The band and the time are the collar coordinates of the tube. -/
theorem collar_band_height (p : ℝ × ℝ) : m.collar (B.band q p, B.height q p) =
    (B.chart q).symm (saddleTube (B.radius q) B.thickness p) :=
  m.collar_coords (B.tube_mem q p).2

/-- The time is smooth on the tube. -/
theorem contDiff_height : ContDiff ℝ ∞ (B.height q) :=
  (contMDiff_snd.comp (B.contMDiff_coords_tube q)).contDiff

/-- The time has period one on the tube. -/
theorem height_add_int (x s : ℝ) (k : ℤ) : B.height q (x + k, s) = B.height q (x, s) :=
  apply_add_int_of_periodic (fun x s => by simp only [height, saddleTube_add_one]) x s k

/-- A point close to the axis of a saddle lies in the cube. -/
theorem mem_coordBox_of_near (hR : radialSq y ≤ (B.radius q / 2) ^ 2)
    (h0 : |y 0| < B.thickness * arctan w) : y ∈ coordBox (B.radius q) := fun l => by
  have := B.two_mul_thickness_le q
  have hη := B.thickness_pos
  have hr := B.radius_pos q
  simp only [radialSq] at hR
  fin_cases l
  · have := arctan_lt_pi_div_two w
    have := pi_le_four
    change |y 0| ≤ B.radius q
    nlinarith
  · exact abs_le_of_sq_le_sq (show y 1 ^ 2 ≤ B.radius q ^ 2 by nlinarith [sq_nonneg (y 2)]) hr.le
  · exact abs_le_of_sq_le_sq (show y 2 ^ 2 ≤ B.radius q ^ 2 by nlinarith [sq_nonneg (y 1)]) hr.le

/-- A point close to the axis, but not on it, flows linearly to the tube. -/
theorem exists_flow_eq_tube (hR0 : radialSq y ≠ 0) (hR : radialSq y ≤ (B.radius q / 2) ^ 2)
    (h0 : |y 0| < B.thickness * arctan w) : ∃ t p, |Prod.snd p| < w ∧
      linFlow 1 t y = saddleTube (B.radius q) B.thickness p ∧
      H.flow t ((B.chart q).symm y) =
        (B.chart q).symm (saddleTube (B.radius q) B.thickness p) := by
  have hη := B.thickness_pos
  have hr := B.radius_pos q
  have hpos : 0 < radialSq y :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hR0)
  set t := log (B.radius q / 2 / √(radialSq y))
  have hexp : exp t = B.radius q / 2 / √(radialSq y) := exp_log (by positivity)
  have ht : 0 ≤ t := log_nonneg (by
    rw [one_le_div (by positivity), sqrt_le_left (by positivity)]; exact hR)
  set z := linFlow 1 t y
  have hz0 : z 0 = exp (-t) * y 0 := by simp [z, morseSign]
  have hz : radialSq z = (B.radius q / 2) ^ 2 := by
    have : radialSq z = exp t ^ 2 * radialSq y := by simp [z, radialSq, morseSign]; ring
    rw [this, hexp, div_pow, sq_sqrt hpos.le, div_mul_cancel₀ _ hpos.ne']
  have hzy : |z 0| < B.thickness * arctan w := by
    rw [hz0, abs_mul, abs_exp]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 ht))) h0
  obtain ⟨x, hx⟩ := exists_saddleTube_eq (η := B.thickness) hr
    (y := WithLp.toLp 2 ![(0 : ℝ), z 1, z 2]) ⟨by simp, by simpa [radialSq] using hz⟩
  have hu := abs_lt.1 (show |z 0 / B.thickness| < arctan w by
    rw [abs_div, abs_of_pos hη, div_lt_iff₀ hη, mul_comm]; exact hzy)
  have harc : arctan (tan (z 0 / B.thickness)) = z 0 / B.thickness := arctan_tan
    (by linarith [arctan_lt_pi_div_two w]) (by linarith [arctan_lt_pi_div_two w])
  have hp : saddleTube (B.radius q) B.thickness (x, tan (z 0 / B.thickness)) = z := by
    ext l
    fin_cases l
    · simp [saddleTube, harc]; field_simp
    · simpa [saddleTube] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 1) hx
    · simpa [saddleTube] using congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 2) hx
  refine ⟨t, (x, tan (z 0 / B.thickness)),
    abs_lt.2 ⟨arctan_lt_arctan_iff.1 ?_, arctan_lt_arctan_iff.1 ?_⟩,
    hp.symm, ?_⟩
  · rw [harc, arctan_neg]; exact hu.1
  · rw [harc]; exact hu.2
  rw [(B.isLinearChart q).flow_symm H.isFlow H.contMDiff_field (B.box_subset q)
    (B.mem_coordBox_of_near q hR h0) (B.mem_coordBox_of_near q hz.le hzy), hp]

/-- A point on the axis of a saddle tends to it. -/
theorem tendsto_atTop_of_radialSq_eq_zero (hR : radialSq y = 0)
    (h0 : |y 0| < B.thickness * arctan w) :
    Tendsto (fun t => H.flow t ((B.chart q).symm y)) atTop (𝓝 q.1) := by
  have hb := B.mem_coordBox_of_near q (hR.trans_le (sq_nonneg _)) h0
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hR
  refine ((B.isLinearChart q).tendsto_atTop_iff H.isFlow H.contMDiff_field (B.radius_pos q)
    (B.box_subset q)).2 ⟨0, ?_⟩
  simp only [H.isFlow.map_zero, (B.chart q).right_inv (B.box_subset q hb)]
  refine ⟨(B.chart q).map_target (B.box_subset q hb), hb, fun l hl => ?_⟩
  rw [morseSign_eq_one_iff] at hl
  fin_cases l
  · simp at hl
  · simpa using e1
  · simpa using e2

/-- Close to the axis of a saddle the points off the graphs are those off the axis. -/
theorem symm_mem_range_iff (hR : radialSq y ≤ (B.radius q / 2) ^ 2)
    (h0 : |y 0| < B.thickness * arctan w) :
    (B.chart q).symm y ∈ range m.collar ↔ radialSq y ≠ 0 := by
  refine ⟨fun hx hR0 => (m.mem_range_iff.1 hx).1
    (.inr ⟨q.1, q.2, B.tendsto_atTop_of_radialSq_eq_zero q hR0 h0⟩), fun hR0 => ?_⟩
  obtain ⟨t, p, -, -, he⟩ := B.exists_flow_eq_tube q hR0 hR h0
  rw [← H.isFlow.neg_apply t ((B.chart q).symm y), he]
  exact m.flow_mem_range (B.tube_mem q p).2 _

/-- The points off the graphs with the orbits meeting small boxes at the saddles make up the
punctured lower part. -/
theorem extensionDomain_collar {κ : Type*} (v : κ ≃ H.zeros 1)
    {U : κ → Set (EuclideanSpace ℝ (Fin 3))} (hU : ∀ u, IsOpen (U u)) (hU0 : ∀ u, 0 ∈ U u)
    (hout : ∀ u, ∀ y ∈ U u, (B.chart (v u)).symm y ∉ range m.collar →
      Tendsto (fun t => H.flow t ((B.chart (v u)).symm y)) atTop (𝓝 (v u).1)) :
    extensionDomain H.flow (range m.collar) (fun u => B.chart (v u)) U =
      (H.lowPart : Set M.carrier) \ {H.source} := by
  ext x
  constructor
  · have hrange : ∀ x ∈ range m.collar, x ∈ (H.lowPart : Set M.carrier) \ {H.source} :=
      fun x hx => ⟨H.mem_lowPart_iff.2 (m.mem_range_iff.1 hx).2, fun e =>
        (m.mem_range_iff.1 hx).1 (.inl (H.mem_zeros_zero_iff.2 e))⟩
    rintro (hx | hx)
    · exact hrange x hx
    obtain ⟨u, t, hs, hy⟩ := mem_iUnion.1 hx
    refine (H.flow_mem_punctured_iff t).1 ?_
    by_cases hr : H.flow t x ∈ range m.collar
    · exact hrange _ hr
    have hlim := hout u _ hy (by rwa [(B.chart (v u)).left_inv hs])
    rw [(B.chart (v u)).left_inv hs] at hlim
    refine ⟨H.mem_lowPart_of_mem_lowGraph (.inr ⟨_, (v u).2, hlim⟩), fun e => ?_⟩
    rw [mem_singleton_iff.1 e] at hlim
    simp only [H.flow_source] at hlim
    exact H.ne_source_of_mem_zeros_one (v u).2 (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  · rintro ⟨hx, hne⟩
    by_cases hr : x ∈ range m.collar
    · exact .inl hr
    have hl : x ∈ H.lowGraph := by_contra fun hl => hr (m.mem_range_iff.2
      ⟨hl, H.mem_lowPart_iff.1 hx⟩)
    rcases hl with h | ⟨q, hq, hlim⟩
    · exact absurd (H.mem_zeros_zero_iff.1 h) hne
    obtain ⟨u, hu⟩ := v.surjective ⟨q, hq⟩
    have hc := B.isLinearChart (v u)
    replace hlim : Tendsto (fun t => H.flow t x) atTop (𝓝 (v u).1) := by rw [hu]; exact hlim
    exact .inr (mem_iUnion.2 ⟨u, ((hlim.eventually
      ((B.chart (v u)).open_source.eventually_mem hc.mem_source)).and (hlim.eventually
        (((B.chart (v u)).continuousAt hc.mem_source).preimage_mem_nhds (by
          rw [hc.map_center]; exact (hU u).mem_nhds (hU0 u))))).exists⟩)

include B in
/-- The complement of both graphs is dense in the punctured lower part. -/
theorem punctured_subset_closure :
    (H.lowPart : Set M.carrier) \ {H.source} ⊆ closure (range m.collar) := by
  rintro x ⟨hx, hne⟩
  by_cases hr : x ∈ range m.collar
  · exact subset_closure hr
  rcases by_contra fun hl => hr (m.mem_range_iff.2 ⟨hl, H.mem_lowPart_iff.1 hx⟩) with h | h
  · exact absurd (H.mem_zeros_zero_iff.1 h) hne
  obtain ⟨q, hq, hlim⟩ := h
  set φ := B.chart ⟨q, hq⟩
  have hc := B.isLinearChart ⟨q, hq⟩
  have hη : 0 < B.thickness * arctan 1 :=
    mul_pos B.thickness_pos (by rw [arctan_one]; positivity)
  set V : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | radialSq y < (B.radius ⟨q, hq⟩ / 2) ^ 2 ∧ |y 0| < B.thickness * arctan 1}
  have hV : IsOpen V := (isOpen_lt (show Continuous radialSq by unfold radialSq; fun_prop)
    continuous_const).inter
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs continuous_const)
  have hV0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ V := by
    refine ⟨?_, by simpa using hη⟩
    simpa [radialSq] using sq_pos_of_pos (half_pos (B.radius_pos ⟨q, hq⟩))
  obtain ⟨t, hs, hy⟩ := ((hlim.eventually (φ.open_source.eventually_mem hc.mem_source)).and
    (hlim.eventually ((φ.continuousAt hc.mem_source).preimage_mem_nhds
      (hV.mem_nhds (hc.map_center ▸ hV0))))).exists
  set y := φ (H.flow t x)
  have hf : Continuous fun s : ℝ => y + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hty : Tendsto (fun s : ℝ => y + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (𝓝[≠] 0) (𝓝 y) := tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hf.tendsto 0)
  have hy0 : radialSq y = 0 := by
    by_contra h
    have := (B.symm_mem_range_iff ⟨q, hq⟩ hy.1.le hy.2).2 h
    rw [φ.left_inv hs] at this
    exact hr (H.isFlow.neg_apply t x ▸ m.flow_mem_range this (-t))
  have hdense : y ∈ closure (V ∩ {z | radialSq z ≠ 0}) := by
    refine mem_closure_of_tendsto hty ?_
    obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 hy0
    filter_upwards [hty.eventually (hV.mem_nhds hy), self_mem_nhdsWithin] with s hs' hs0
    exact ⟨hs', by simpa [radialSq, sq_eq_zero_iff.1 e1, sq_eq_zero_iff.1 e2] using hs0⟩
  have hcc : φ.symm y ∈ closure (range m.collar) := by
    refine closure_mono ?_ ((φ.continuousAt_symm
      (φ.map_source hs)).continuousWithinAt.mem_closure_image hdense)
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    exact (B.symm_mem_range_iff ⟨q, hq⟩ hz.1.le hz.2).2 hz0
  rw [φ.left_inv hs] at hcc
  have := (H.isFlow.contMDiff_time (-t)).continuous.continuousWithinAt.mem_closure_image hcc
  rw [H.isFlow.neg_apply] at this
  exact closure_mono (t := range m.collar)
    (image_subset_iff.2 fun z hz => m.flow_mem_range hz (-t)) this

end SaddleBands

variable {M₁ M₂ : ClosedOrientedManifold 3} {H₁ : HeegaardFlow M₁} {H₂ : HeegaardFlow M₂}
  {m₁ : H₁.MiddleSurface} {m₂ : H₂.MiddleSurface}

/-- A diffeomorphism of the surfaces with a shift of time, in the products with the line. -/
def timeShift (ψ : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier)
    {δ : m₁.surface.carrier → ℝ} (hδ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δ) :
    (m₁.surface.carrier × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯
      (m₂.surface.carrier × ℝ) where
  toFun z := (ψ z.1, z.2 + δ z.1)
  invFun z := (ψ.symm z.1, z.2 - δ (ψ.symm z.1))
  left_inv z := by simp
  right_inv z := by simp
  contMDiff_toFun :=
    (ψ.contMDiff.comp contMDiff_fst).prodMk (contMDiff_snd.add (hδ.comp contMDiff_fst))
  contMDiff_invFun := (ψ.symm.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_snd.sub (hδ.comp (ψ.symm.contMDiff.comp contMDiff_fst)))

/-- A time shift of an orientation-preserving diffeomorphism preserves orientations. -/
theorem preservesOrientationAt_timeShift {ψ : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier}
    (hψ : IsOrientationPreserving m₁.surface.orientation m₂.surface.orientation ψ)
    {δ : m₁.surface.carrier → ℝ} (hδ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δ)
    (z : m₁.surface.carrier × ℝ) :
    PreservesOrientationAt (m₁.surface.orientation.prod ManifoldOrientation.real)
      (m₂.surface.orientation.prod ManifoldOrientation.real) (timeShift ψ hδ) z := by
  have hw : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      fun y : m₁.surface.carrier × ℝ => y.2 + δ y.1 := contMDiff_snd.add (hδ.comp contMDiff_fst)
  refine (preservesOrientationAt_shear_iff (ψ.mdifferentiable (by simp) _)
    (bijective_differential (ψ.isLocalDiffeomorph _) (by simp)) (hw.mdifferentiable (by simp) _)
    ?_).2 (hψ z.1)
  have h : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun y : m₁.surface.carrier × ℝ => y.2 + δ y.1) z _ :=
    (hasMFDerivAt_snd z).add (HasMFDerivAt.comp (g := δ) (f := Prod.fst) z
      (hδ.mdifferentiable (by simp) z.1).hasMFDerivAt (hasMFDerivAt_fst z))
  rw [differential, h.mfderiv]
  change (0 : ℝ) < 1 + (differential (𝓡 2) 𝓘(ℝ) δ z.1 0 : ℝ)
  simp

/-- A diffeomorphism of middle surfaces linear in bands of the saddles is, shifted in time, the
surface map of an identification of the lower parts. -/
theorem SaddleBands.exists_lowEquiv_collar (B₁ : m₁.SaddleBands) (B₂ : m₂.SaddleBands)
    (ψ : m₁.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ m₂.surface.carrier)
    (hψ : IsOrientationPreserving m₁.surface.orientation m₂.surface.orientation ψ)
    (σ : H₁.zeros 1 ≃ H₂.zeros 1)
    (hband : ∀ q, ∃ a b c w : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ 0 < w ∧
      ∀ x s, |s| < w → ψ (B₁.band q (x, s)) = B₂.band (σ q) (a * x + c, b * s)) :
    ∃ (e : LowEquiv H₁ H₂) (δ : m₁.surface.carrier → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ) ∞ δ ∧
      ∀ p t, e.toFun (m₁.collar (p, t)) = m₂.collar (ψ p, t + δ p) := by
  choose a b c w ha hb hw hψb using hband
  choose L hL hLval hLtube using fun q : H₁.zeros 1 => exists_linearEquiv_saddleTube
    (B₁.radius_pos q) (B₂.radius_pos (σ q)) B₁.thickness_pos B₂.thickness_pos (ha q) (hb q) (c q)
  -- the time shift
  obtain ⟨δ, hδ, hδb⟩ := exists_contMDiff_eq_on_bands (e := fun q => B₁.band q) B₁.isAnnularBand
    B₁.disjoint
    (f := fun q p => B₂.height (σ q) (a q * p.1 + c q, b q * p.2) - B₁.height q p)
    (fun q => ((B₂.contDiff_height (σ q)).comp (((contDiff_const.mul contDiff_fst).add
      contDiff_const).prodMk (contDiff_const.mul contDiff_snd))).sub (B₁.contDiff_height q))
    (fun q x s => by
      have h1 := B₁.height_add_int q x s 1
      have h2 : ∀ k : ℤ, B₂.height (σ q) (a q * x + c q + k, b q * s) =
          B₂.height (σ q) (a q * x + c q, b q * s) := B₂.height_add_int _ _ _
      rcases ha q with e | e <;> simp only [e] at h2 ⊢
      · have h3 := h2 1
        push_cast at h1 h3
        rw [h1, show 1 * (x + 1) + c q = 1 * x + c q + 1 by ring, h3]
      · have h3 := h2 (-1)
        push_cast at h1 h3
        rw [h1, show -1 * (x + 1) + c q = -1 * x + c q + -1 by ring, h3])
  set S := timeShift ψ hδ
  -- the map between the complements of the graphs
  set g : M₁.carrier → M₂.carrier := fun x => m₂.collar (S (m₁.coords x))
  set g' : M₂.carrier → M₁.carrier := fun x => m₁.collar (S.symm (m₂.coords x))
  have hgflow : ∀ x t, x ∈ range m₁.collar → g (H₁.flow t x) = H₂.flow t (g x) := fun x t hx => by
    change m₂.collar (S (m₁.coords (H₁.flow t x))) =
      H₂.flow t (m₂.collar (ψ (m₁.foot x), (m₁.coords x).2 + δ (m₁.foot x)))
    rw [m₁.coords_flow hx, m₂.flow_collar, ← add_assoc]
    rfl
  have hgd : ∀ x ∈ range m₁.collar, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g x := fun x hx =>
    ((m₁.isLocalDiffeomorphAt_coords hx).comp (K := (𝓡 2).prod 𝓘(ℝ))
      (P := m₂.surface.carrier × ℝ) (g := S) (hg := S.isLocalDiffeomorph _)).comp (K := 𝓡 3)
      (P := M₂.carrier) (g := m₂.collar) (hg := m₂.isLocalDiffeomorph _)
  have hgd' : ∀ x ∈ range m₂.collar, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g' x := fun x hx =>
    ((m₂.isLocalDiffeomorphAt_coords hx).comp (K := (𝓡 2).prod 𝓘(ℝ))
      (P := m₁.surface.carrier × ℝ) (g := S.symm) (hg := S.symm.isLocalDiffeomorph _)).comp
      (K := 𝓡 3) (P := M₁.carrier) (g := m₁.collar) (hg := m₁.isLocalDiffeomorph _)
  have hgo : ∀ x ∈ range m₁.collar,
      PreservesOrientationAt M₁.orientation M₂.orientation g x := by
    rintro _ ⟨z, rfl⟩
    have h : g ∘ m₁.collar = m₂.collar ∘ S := funext fun z => by
      simp only [g, comp_apply, coords_collar]
    refine PreservesOrientationAt.of_comp_right (f := m₁.collar)
      (o := m₁.surface.orientation.prod ManifoldOrientation.real) (m₁.preservesOrientation z) ?_
      ((hgd _ (mem_range_self z)).mdifferentiableAt (by simp))
      (m₁.isLocalDiffeomorph.mdifferentiable (by simp) z)
    rw [h]
    exact PreservesOrientationAt.comp
      (show PreservesOrientationAt (m₂.surface.orientation.prod ManifoldOrientation.real)
        M₂.orientation m₂.collar (S z) from m₂.preservesOrientation _)
      (preservesOrientationAt_timeShift hψ hδ z)
      (m₂.isLocalDiffeomorph.mdifferentiable (by simp) _) (S.mdifferentiable (by simp) z)
  -- the boxes
  set w' := fun q => min (w q) 1
  have hw' : ∀ q, 0 < B₁.thickness * arctan (w' q) := fun q =>
    mul_pos B₁.thickness_pos (by
      rw [← arctan_zero]; exact arctan_lt_arctan_iff.2 (lt_min (hw q) one_pos))
  set U : H₁.zeros 1 → Set (EuclideanSpace ℝ (Fin 3)) := fun q =>
    {y | radialSq y < (B₁.radius q / 2) ^ 2 ∧ |y 0| < B₁.thickness * arctan (w' q)}
  have hU : ∀ q, IsOpen (U q) := fun q =>
    (isOpen_lt (show Continuous radialSq by unfold radialSq; fun_prop) continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs continuous_const)
  have hU0 : ∀ q, (0 : EuclideanSpace ℝ (Fin 3)) ∈ U q := fun q => by
    refine ⟨?_, by simpa using hw' q⟩
    simpa [radialSq] using sq_pos_of_pos (half_pos (B₁.radius_pos q))
  have hLU : ∀ q, ∀ y ∈ U q, radialSq (L q y) ≤ (B₂.radius (σ q) / 2) ^ 2 ∧
      |L q y 0| < B₂.thickness * arctan (w' q) := fun q y hy => by
    rw [(hLval q y).1, (hLval q y).2]
    have := B₁.thickness_pos
    have := B₂.thickness_pos
    have := B₁.radius_pos q
    refine ⟨(mul_le_mul_of_nonneg_left hy.1.le (sq_nonneg _)).trans_eq (by field_simp), ?_⟩
    exact (mul_lt_mul_of_pos_left hy.2 (by positivity)).trans_eq (by field_simp)
  have haxis : ∀ z : EuclideanSpace ℝ (Fin 3),
      (∀ l, morseSign 1 l = 1 → z l = 0) ↔ radialSq z = 0 := fun z => by
    refine ⟨fun h => ?_, fun h l hl => ?_⟩
    · simp [radialSq, h 1 (morseSign_eq_one_iff.2 (by norm_num)),
        h 2 (morseSign_eq_one_iff.2 (by norm_num))]
    · obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
      rw [morseSign_eq_one_iff] at hl
      fin_cases l
      · simp at hl
      · simpa using e1
      · simpa using e2
  have hout₁ : ∀ q, ∀ y ∈ U q, (B₁.chart q).symm y ∉ range m₁.collar ↔ radialSq y = 0 :=
    fun q y hy => by rw [B₁.symm_mem_range_iff q hy.1.le hy.2, not_not]
  have hout₂ : ∀ q, ∀ y ∈ U q,
      (B₂.chart (σ q)).symm (L q y) ∉ range m₂.collar ↔ radialSq (L q y) = 0 :=
    fun q y hy => by rw [B₂.symm_mem_range_iff _ (hLU q y hy).1 (hLU q y hy).2, not_not]
  -- in the boxes the map is linear
  have hgl : ∀ q, ∀ y ∈ U q, (B₁.chart q).symm y ∈ range m₁.collar →
      g ((B₁.chart q).symm y) = (B₂.chart (σ q)).symm (L q y) := fun q y hy hyr => by
    obtain ⟨t, p, hp, hlin, hflow⟩ := B₁.exists_flow_eq_tube q
      ((B₁.symm_mem_range_iff q hy.1.le hy.2).1 hyr) hy.1.le hy.2
    have htube : g ((B₁.chart q).symm (saddleTube (B₁.radius q) B₁.thickness p)) =
        (B₂.chart (σ q)).symm (L q (saddleTube (B₁.radius q) B₁.thickness p)) := by
      rw [hLtube, ← B₂.collar_band_height, ← B₁.collar_band_height]
      simp only [g, coords_collar]
      obtain ⟨x, s⟩ := p
      change m₂.collar (ψ (B₁.band q (x, s)), B₁.height q (x, s) + δ (B₁.band q (x, s))) = _
      rw [hψb q x s (hp.trans_le (min_le_left _ _)), hδb q x s (hp.trans_le (min_le_right _ _))]
      simp
    rw [← hflow, hgflow _ _ hyr, ← hlin, linFlow_map_of_commutes (hL q),
      ← (B₂.isLinearChart (σ q)).flow_symm H₂.isFlow H₂.contMDiff_field (B₂.box_subset _)
        (B₂.mem_coordBox_of_near _ (hLU q y hy).1 (hLU q y hy).2)] at htube
    · have := congrArg (H₂.flow (-t)) htube
      rwa [H₂.isFlow.neg_apply, H₂.isFlow.neg_apply] at this
    · rw [← linFlow_map_of_commutes (hL q), hlin, hLtube]
      exact saddleTube_mem_coordBox B₂.thickness_pos.le (B₂.two_mul_thickness_le _) _
  obtain ⟨h, h', hh, -, -, hto, hto', hli, hri, hhd, hhd'⟩ := exists_linear_extension_inverse
    (p := fun q : H₁.zeros 1 => q.1) (q := fun q => (σ q).1) (L := L) (U := U) (g := g) (g' := g')
    H₁.isFlow H₂.isFlow H₁.contMDiff_field H₂.contMDiff_field B₁.isLinearChart
    (fun q => B₂.isLinearChart (σ q)) B₁.radius_pos (fun q => B₂.radius_pos (σ q)) B₁.box_subset
    (fun q => B₂.box_subset (σ q)) Subtype.val_injective
    (Subtype.val_injective.comp σ.injective) hL hU
    (fun q y hy => B₁.mem_coordBox_of_near q hy.1.le hy.2)
    (fun q y hy => B₂.mem_coordBox_of_near _ (hLU q y hy).1 (hLU q y hy).2)
    m₁.isLocalDiffeomorph.isOpen_range m₂.isLocalDiffeomorph.isOpen_range
    (fun x t hx => m₁.flow_mem_range hx t) (fun x t hx => m₂.flow_mem_range hx t)
    (fun _ _ => mem_range_self _) (fun _ _ => mem_range_self _)
    (fun x hx => by simp only [g, g', coords_collar, Diffeomorph.symm_apply_apply,
      m₁.collar_coords hx])
    (fun x hx => by simp only [g, g', coords_collar, Diffeomorph.apply_symm_apply,
      m₂.collar_coords hx])
    hgflow hgd hgd' (d := 1) (.inl rfl)
    (fun q y hy => (hout₁ q y hy).trans (haxis y).symm)
    (fun q y hy => (hout₂ q y hy).trans (haxis _).symm) hgl
  have hdom := B₁.extensionDomain_collar (Equiv.refl _) hU hU0 fun q y hy hn =>
    B₁.tendsto_atTop_of_radialSq_eq_zero q ((hout₁ q y hy).1 hn) hy.2
  have hdom' := B₂.extensionDomain_collar σ (U := fun q => L q '' U q)
    (fun q => (L q).toHomeomorph.isOpenMap _ (hU q)) (fun q => ⟨0, hU0 q, map_zero _⟩) fun q z => by
      rintro ⟨y, hy, rfl⟩ hn
      exact B₂.tendsto_atTop_of_radialSq_eq_zero _ ((hout₂ q y hy).1 hn) (hLU q y hy).2
  change extensionDomain H₁.flow (range m₁.collar) B₁.chart U = _ at hdom
  rw [hdom] at hto hto' hli hhd
  rw [hdom'] at hto hto' hri hhd'
  obtain ⟨e, he⟩ := exists_lowEquiv hto hto' hli hri (fun x hx => (hhd x hx).1)
    (fun x hx => (hhd' x hx).1) (fun x hx => (hhd x hx).2) B₁.punctured_subset_closure
    fun x hx _ => (hgo x hx).congr
      (eventually_of_mem (m₁.isLocalDiffeomorph.isOpen_range.mem_nhds hx) hh)
  refine ⟨e, δ, hδ, fun p t => ?_⟩
  rw [he ⟨m₁.collar_mem_lowPart _, fun h => (m₁.mem_range_iff.1 (mem_range_self (p, t))).1
    (.inl (H₁.mem_zeros_zero_iff.2 h))⟩, hh (mem_range_self _)]
  change m₂.collar (S (m₁.coords (m₁.collar (p, t)))) = _
  rw [coords_collar]
  rfl

end Canon.HeegaardFlow.MiddleSurface
