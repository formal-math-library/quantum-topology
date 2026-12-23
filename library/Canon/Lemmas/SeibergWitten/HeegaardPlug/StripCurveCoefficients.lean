/-
The coefficients of wide curves that consist of strips.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.SheetFactors
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticSheets

/-!
# The coefficients of curves that consist of strips

The functions on a wide curve and their linearised equation are determined by its strips. So the
curve does not move if its strips do not, and two curves have the same coefficients at the times
when they have the same strips.

## Main results

* `SeibergWitten.HeegaardPlug.IsStripCurve.isStatic`: **the wide curve of static strips**.
* `SeibergWitten.HeegaardPlug.IsStripCurve.wall_eq`: the walls of two curves.
* `SeibergWitten.HeegaardPlug.IsStripCurve.coefficient_eq`: **the coefficient of the derivative in
  the time** for two curves.
-/

open Complex Manifold SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The factors of a chart are determined by its coefficients. -/
private theorem eq_of_factor {n₁ n₂ m₁ m₂ : ℂ} (h1 : ‖n₁ - 1‖ ≤ 1 / 8)
    (h2 : ∀ b : ℂ, n₁ * (I * b) = n₂ * (I * b) ∧ -(n₁ * (m₁ * b)) = -(n₂ * (m₂ * b))) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have h3 : n₁ = n₂ := by simpa [I_ne_zero] using (h2 1).1
  have h4 : n₁ ≠ 0 := fun h4 => by norm_num [h4] at h1
  subst h3
  exact ⟨rfl, by simpa [h4] using (h2 1).2⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {g : ℕ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {K r ℓ t : ℝ} {τ : Fin g ≃ Fin g} {a : Fin g → Bool → ℂ}
  {G : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {p q : Fin g → Bool → ℝ}
  {F : Fin g → ℂ → ℝ × Y} {E : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m c : Fin g → ℂ → ℝ}
  {A A' C : Fin g → ℂ → ℂ →L[ℝ] ℂ} {π₀ : ℝ × Y → ℂ}
  {L₀ L₀' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n n' : Fin g → ℂ → ℂ} {S : Fin g → ℂ → ℂ →L[ℝ] ℂ} {X : WideCurve Y g}

omit [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The derivatives of a static section. -/
private theorem derivMap_static {σ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ s, σ s = σ 0) {p p' : ℝ × Y}
    (h : p.2 = p'.2) : derivMap e σ p = derivMap e σ p' := by
  ext1 b
  rw [derivMap_apply, derivMap_apply, funext hσ, h]
  simp [pathDeriv]

/-- The values of functions on strips that do not move. -/
private theorem IsStripCurve.value_eq
    (h : IsStripCurve he u K r ℓ τ a G p q F E m c A A' C π₀ L₀ L₀' k' n n' S X)
    (hv : ∀ s, X.v s = X.v 0) (hσ : ∀ s, X.σ s = X.σ 0) {i : Fin g}
    (hF : ∃ K, IsSurfaceChart he X.v K {z | z.re ∈ stripInterval τ r q i} (F i) (E i) (A i) (A' i)
      (C i))
    (hF₀ : ∀ z : ℂ, z.re ∈ stripInterval τ r q i → F i z = (t * z.im, (F i z.re).2) ∧
      E i z = E i z.re ∧ A i z = A i z.re ∧ A' i z = A' i z.re) {z : ℂ}
    (hz : z.re ∈ stripInterval τ r q i) : k' i z = k' i z.re := by
  obtain ⟨K', hF⟩ := hF
  have hz' : (z.re : ℂ).re ∈ stripInterval τ r q i := hz
  obtain ⟨h1, h2, h3, h4⟩ := hF₀ z hz
  obtain ⟨h5, -, h6, h7⟩ := h.factor i z hz
  obtain ⟨-, -, h8, h9⟩ := h.factor i z.re hz'
  obtain ⟨h10, -⟩ := eq_of_factor (n₂ := n i z.re) (m₂ := n' i z.re) h5 fun b =>
    ⟨by rw [← (h6 b).1, h3, (h8 b).1], by rw [← (h6 b).2.1, h4, (h8 b).2.1]⟩
  have h11 {w : ℂ} (hw : w.re ∈ stripInterval τ r q i) : surfaceMap he (F i) (E i) w =
      surfaceMap he (fun z => (t * z.im, (F i z.re).2)) (fun z => E i z.re) w.re := by
    obtain ⟨N, H, J, hH, hwN, hN⟩ := hF.exists_isComplexChart w hw
    have hHw := hH.contMDiffOn.contMDiffAt (hH.isOpen.mem_nhds hwN)
    have hev : ∀ᶠ x in 𝓝 w, (x, (0 : ℂ)) ∈ N :=
      (Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually (hH.isOpen.mem_nhds hwN)
    have hι {k : WithTop ℕ∞} : ContDiff ℝ k fun x : ℂ => (x, (0 : ℂ)) :=
      contDiff_id.prodMk contDiff_const
    have hFw := (hHw.comp w (f := fun x : ℂ => (x, (0 : ℂ)))
      hι.contMDiff.contMDiffAt).congr_of_eventuallyEq
        (f₁ := F i) (hev.mono fun x hx => (hN x hx).2.1.symm)
    exact surfaceMap_eq_of_static (p := fun x : ℝ => (F i x).2) (W := fun x : ℝ => E i x)
      (hFw.of_le (by simp))
      ((hF.isOpen.eventually_mem hw).mono fun z hz => (hF₀ z hz).1) (hF₀ w hw).2.1
  have h12 : surfaceMap he (F i) (E i) z = surfaceMap he (F i) (E i) z.re := by
    rw [h11 hz, h11 hz', ofReal_re]
  have h13 : (F i z).2 = (F i z.re).2 := (congrArg Prod.snd h1 :)
  ext1 b
  have h14 := h7 b _ (hF.mfderiv_eq hz 1)
  rw [h12, h10, h2, derivMap_static hσ h13, hv, h13, ← hv (F i z.re).1,
    ← h9 b _ (hF.mfderiv_eq hz' 1)] at h14
  exact mul_left_cancel₀ ((hF.linearIndependent_surfaceMap hz').ne_zero 0) h14

/-- **The wide curve of static strips** is static. -/
theorem IsStripCurve.isStatic
    (h : IsStripCurve he u K r ℓ τ a G p q F E m c A A' C π₀ L₀ L₀' k' n n' S X) (hr : 0 < r)
    (hℓ : ℓ ≤ 1 / 2) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) (ht : t ≠ 0)
    (hv : ∀ s, X.v s = X.v 0) (hσ : ∀ s, X.σ s = X.σ 0)
    (hf : ∀ s y, ‖X.σ 0 y‖ < X.d → X.foot (s, y) = (s, (X.foot (0, y)).2))
    (hF : ∀ i, ∃ K, IsSurfaceChart he X.v K {z | z.re ∈ stripInterval τ r q i} (F i) (E i) (A i)
      (A' i) (C i))
    (hF₀ : ∀ i, ∀ z : ℂ, z.re ∈ stripInterval τ r q i → F i z = (t * z.im, (F i z.re).2) ∧
      E i z = E i z.re ∧ A i z = A i z.re ∧ A' i z = A' i z.re) : X.IsStatic t := by
  have hk {i : Fin g} {z : ℂ} (hz : z.re ∈ stripInterval τ r q i) :=
    h.value_eq hv hσ (hF i) (hF₀ i) hz
  have hD {i : Fin g} {z : ℂ} (hz : z.re ∈ stripInterval τ r q i) :
      (derivMap e X.σ (F i z)).comp (E i z) = (derivMap e X.σ (F i z.re)).comp (E i z.re) := by
    have h1 : (F i z).2 = (F i z.re).2 := (congrArg Prod.snd (hF₀ i z hz).1 :)
    rw [(hF₀ i z hz).2.1, derivMap_static hσ h1]
  refine h.isJoined.isStatic ht hv hσ hf (fun s y hs s' => ?_) fun i s z hz => ?_
  · obtain ⟨i, hi⟩ := h.exists_eq (s, y) (Ioo_subset_Icc_self hs)
    set z := π₀ (s, y)
    have hz (x : ℝ) : (⟨z.re, x⟩ : ℂ).re ∈ stripInterval τ r q i :=
      ⟨by linarith [hs.1, (hq (τ i)).1], by linarith [hs.2, (hq i).2]⟩
    have h1 : F i ⟨z.re, s' / t⟩ = (s', y) := by
      rw [(hF₀ i _ (hz _)).1, mul_div_cancel₀ s' ht]
      exact Prod.ext rfl (congrArg Prod.snd ((hF₀ i z (hz z.im)).1.symm.trans hi) :)
    obtain ⟨h2, h3⟩ := h.page i ⟨z.re, s' / t⟩ (Ioo_subset_Icc_self hs)
    obtain ⟨-, h4⟩ := h.page i z (Ioo_subset_Icc_self hs)
    rw [h1] at h2 h3
    rw [hi] at h4
    refine ⟨h2, ContinuousLinearMap.ext fun b => ?_, ContinuousLinearMap.ext fun b => ?_⟩
    · rw [(h3 b).1, (h4 b).1, ← h1, ← hi]
      exact DFunLike.congr_fun ((hD (hz (s' / t))).trans (hD (hz z.im)).symm) (G z.re b i)
    · rw [(h3 b).2, (h4 b).2, hk (hz (s' / t)), hk (hz z.im)]
  · have hz' : z.re ∈ stripInterval τ r q (stripIndex τ i s) :=
      edgeInterval_subset_stripInterval hr hq hℓ (i, s) hz
    refine ⟨?_, ?_, ?_⟩
    · exact (hF₀ (stripIndex τ i s) z hz').1
    · change ((derivMap e X.σ (F (stripIndex τ i s) z)).comp (E (stripIndex τ i s) z)).comp _ = _
      rw [hD hz']
      rfl
    · change (k' (stripIndex τ i s) z).comp _ = _
      rw [hk hz']
      rfl

section Walls

variable {K₁ ς T T₁ t' : ℝ} {Q : Fin g → ℝ → Y} {W : Fin g → ℝ → ℂ →L[ℝ] ℍ[ℝ]}
  {a₁ : Fin g → Bool → ℂ}
  {G₁ : ℝ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)} {p₁ : Fin g → Bool → ℝ}
  {F₁ : Fin g → ℂ → ℝ × Y} {E₁ : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]} {m₁ c₁ : Fin g → ℂ → ℝ}
  {A₁ A₁' C₁ : Fin g → ℂ → ℂ →L[ℝ] ℂ} {π₁ : ℝ × Y → ℂ}
  {L₁ L₁' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]} {k₁' : Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {n₁ n₁' : Fin g → ℂ → ℂ} {S₁ : Fin g → ℂ → ℂ →L[ℝ] ℂ} {X₁ : WideCurve Y g}

/-- **Curves with the same walls on their strips** have the same walls. -/
theorem IsStripCurve.wall_eq
    (h : IsStripCurve he u K r ℓ τ a G p q F E m c A A' C π₀ L₀ L₀' k' n n' S X)
    (h₁ : IsStripCurve he u K₁ r ℓ τ a₁ G₁ p₁ q F₁ E₁ m₁ c₁ A₁ A₁' C₁ π₁ L₁ L₁' k₁' n₁ n₁' S₁ X₁)
    (hr : 0 < r) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    (h0 : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, X.m i (x, t) = X₁.m i (x, t') ∧ X.c i (x, t) = X₁.c i (x, t'))
    (hm : ∀ i, ∀ x ∈ stripInterval τ r q i,
      m i ⟨x, t⟩ = m₁ i ⟨x, t'⟩ ∧ c i ⟨x, t⟩ = c₁ i ⟨x, t'⟩) (i : Fin g) (x : ℝ) :
    X.m i (x, t) = X₁.m i (x, t') ∧ X.c i (x, t) = X₁.c i (x, t') := by
  let D : Set ℝ := {x | X.m i (x, t) = X₁.m i (x, t') ∧ X.c i (x, t) = X₁.c i (x, t')}
  have hD : IsClosed D := (isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_eq (by fun_prop) (by fun_prop))
  have h1 : Ioo (q i false - r) (q i true + r) ⊆ D := fun x hx => by
    rcases lt_or_ge x 0 with h2 | h2
    · obtain ⟨j, rfl⟩ := τ.surjective i
      obtain ⟨h3, h4⟩ := hm j x ⟨hx.1, by linarith [(hq j).2]⟩
      have h5 := h.wall_left j ⟨x, t⟩ ⟨hx.1, h2⟩
      have h6 := h₁.wall_left j ⟨x, t'⟩ ⟨hx.1, h2⟩
      exact ⟨h5.1.trans (h3.trans h6.1.symm), h5.2.trans (h4.trans h6.2.symm)⟩
    rcases le_or_gt x 1 with h3 | h3
    · exact h0 i x ⟨h2, h3⟩
    · obtain ⟨h4, h5⟩ := hm i x ⟨by linarith [(hq (τ i)).1], hx.2⟩
      have h6 := h.wall_right i ⟨x, t⟩ ⟨h3, hx.2⟩
      have h7 := h₁.wall_right i ⟨x, t'⟩ ⟨h3, hx.2⟩
      exact ⟨h6.1.trans ((congrArg _ h4).trans h7.1.symm), h6.2.trans (h5.trans h7.2.symm)⟩
  have h2 := hD.closure_subset_iff.2 h1
  rw [closure_Ioo (by linarith [(hq i).1, (hq i).2])] at h2
  obtain ⟨h3, h4⟩ := h.wall_behind i x t
  obtain ⟨h5, h6⟩ := h₁.wall_behind i x t'
  rw [h3, h4, h5, h6]
  exact h2 ⟨le_max_left _ _, max_le (by linarith [(hq i).1, (hq i).2]) (min_le_right _ _)⟩

/-- The coefficient of the derivative in the time behind the edges. -/
private theorem IsStripCurve.apply_eq
    (h : IsStripCurve he u K r ℓ τ a G p q F E m c A A' C π₀ L₀ L₀' k' n n' S X)
    (hS : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (hF : AreRestingStrips he t ς T r τ q Q W F E A A' C X) (ha : ∀ i s, a i s ≠ 0) {ℓ₁ : ℝ}
    (hL : IsWideLift r ℓ₁ X.Z p₁ q he u X.v X.Ω X.σ X.P X.B X.d X.foot K₁ X.π X.L X.L' X.S X.m X.c
      X.A X.C) (hZ : X.Z = ∅) (hr : 0 < r) (hℓ : ℓ ≤ 1 / 2) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true)
    {i : Fin g} {s : Bool} {z : ℂ} (hz : z ∈ sheetPart r ℓ q i s) (hz' : z.re ∉ Icc 0 1)
    (b : EuclideanSpace ℂ (Fin g)) : X.A z b i = n' (stripIndex τ i s) z * b i := by
  have h1 : z.re ∈ stripInterval τ r q (stripIndex τ i s) :=
    edgeInterval_subset_stripInterval hr hq hℓ (i, s) hz
  obtain ⟨K', hF'⟩ := hF.exists_isSurfaceChart (stripIndex τ i s)
  obtain ⟨U, hU, h2⟩ := h.isAtlas.exists_isCurveChart i s
  obtain ⟨h3, -, -, h4⟩ := h.factor (stripIndex τ i s) z h1
  have h5 : Function.Injective (k' (stripIndex τ i s) z) :=
    (injective_iff_map_eq_zero _).2 fun b hb => by
      have h6 := h4 b _ (hF'.mfderiv_eq h1 1)
      rw [hb, mul_zero, eq_comm, neg_eq_zero, mul_eq_zero, or_iff_right (norm_ne_zero_iff.1 (by
        rw [norm_imQ (hS.dotProduct_self _ _)]
        exact one_ne_zero))] at h6
      have h7 := (hF'.norm_derivMap hS (fun z hz => (hF.mem_interior _ z hz).1) h1
        (n (stripIndex τ i s) z * b)).1
      rw [h6, norm_zero, mul_zero, norm_le_zero_iff] at h7
      exact (mul_eq_zero.1 h7).resolve_left fun h8 => by norm_num [h8] at h3
  refine h.isJoined.apply_eq hL (hZ ▸ isClosed_empty) hU h2 (fun z hz =>
    (h.isAtlas.mem_interior i s z hz).2) (h5.comp (mul_right_injective₀ (ha _ s))) hz ?_ hz' b
  rw [hZ]
  refine ⟨notMem_empty _, ?_⟩
  cases s
  · have h6 : z.re ∈ Ioo (q i false - r) ℓ := hz
    exact ⟨h6.1, by linarith [h6.2, (hq i).2]⟩
  · have h6 : z.re ∈ Ioo (1 - ℓ) (q i true + r) := hz
    exact ⟨by linarith [h6.1, (hq i).1], h6.2⟩

/-- **Curves with the same strips at a time** have the same coefficients there. -/
theorem IsStripCurve.coefficient_eq
    (h : IsStripCurve he u K r ℓ τ a G p q F E m c A A' C π₀ L₀ L₀' k' n n' S X)
    (h₁ : IsStripCurve he u K₁ r ℓ τ a₁ G₁ p₁ q F₁ E₁ m₁ c₁ A₁ A₁' C₁ π₁ L₁ L₁' k₁' n₁ n₁' S₁ X₁)
    (hS : IsCurveSetting he u X.v X.Ω X.σ X.P X.B X.d X.foot X.R)
    (hS₁ : IsCurveSetting he u X₁.v X₁.Ω X₁.σ X₁.P X₁.B X₁.d X₁.foot X₁.R)
    (hF : AreRestingStrips he t ς T r τ q Q W F E A A' C X)
    (hF₁ : AreRestingStrips he t ς T₁ r τ q Q W F₁ E₁ A₁ A₁' C₁ X₁) (ha : ∀ i s, a i s ≠ 0)
    (ha₁ : ∀ i s, a₁ i s ≠ 0) {ℓ₁ K₂ K₃ : ℝ} {p₂ p₃ : Fin g → Bool → ℝ}
    (hL : IsWideLift r ℓ₁ X.Z p₂ q he u X.v X.Ω X.σ X.P X.B X.d X.foot K₂ X.π X.L X.L' X.S X.m X.c
      X.A X.C)
    (hL₁ : IsWideLift r ℓ₁ X₁.Z p₃ q he u X₁.v X₁.Ω X₁.σ X₁.P X₁.B X₁.d X₁.foot K₃ X₁.π X₁.L X₁.L'
      X₁.S X₁.m X₁.c X₁.A X₁.C) (hZ : X.Z = ∅) (hZ₁ : X₁.Z = ∅) (hr : 0 < r)
    (hℓ : ℓ ∈ Ioc 0 (1 / 2)) (hq : ∀ i, q i false ≤ 0 ∧ 1 ≤ q i true) {z : ℂ}
    (hz : ∀ i, z.re ∈ stripInterval τ r q i → A i z = A₁ i z ∧ A' i z = A₁' i z) {i : Fin g}
    (hi : z.re ∈ Ioo (q i false - r) (q i true + r) \ Icc 0 1) (b : EuclideanSpace ℂ (Fin g)) :
    X.A z b i = X₁.A z b i := by
  obtain ⟨s, hs⟩ : ∃ s, z ∈ sheetPart r ℓ q i s := by
    rcases lt_or_ge z.re 0 with h1 | h1
    · exact ⟨false, hi.1.1, h1.trans hℓ.1⟩
    · exact ⟨true, by linarith [not_le.1 fun h2 => hi.2 ⟨h1, h2⟩, hℓ.1], hi.1.2⟩
  have h1 : z.re ∈ stripInterval τ r q (stripIndex τ i s) :=
    edgeInterval_subset_stripInterval hr hq hℓ.2 (i, s) hs
  obtain ⟨h2, -, h3, -⟩ := h.factor (stripIndex τ i s) z h1
  obtain ⟨-, -, h4, -⟩ := h₁.factor (stripIndex τ i s) z h1
  obtain ⟨h5, h6⟩ := hz _ h1
  have h7 : n' (stripIndex τ i s) z = n₁' (stripIndex τ i s) z :=
    (eq_of_factor (n₂ := n₁ (stripIndex τ i s) z) h2 fun b =>
      ⟨by rw [← (h3 b).1, h5, (h4 b).1], by rw [← (h3 b).2.1, h6, (h4 b).2.1]⟩).2
  rw [h.apply_eq hS hF ha hL hZ hr hℓ.2 hq hs hi.2, h7,
    h₁.apply_eq hS₁ hF₁ ha₁ hL₁ hZ₁ hr hℓ.2 hq hs hi.2]

end Walls

end SeibergWitten.HeegaardPlug
