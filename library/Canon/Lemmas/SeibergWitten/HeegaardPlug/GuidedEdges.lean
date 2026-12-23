/-
Fields whose lines behind the pages follow given edges.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuide
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedCollar

/-!
# Fields that follow edges

The lines of an aligned field behind the pages can be turned in such a way that they follow the
edges of a holomorphic disc and lead them to the axes of the handles. If the edges converge, then
the field runs from one static field to another.

## Main definitions

* `SeibergWitten.HeegaardPlug.AlignedField.guide`: the curve from an edge to the axis of a handle.
* `SeibergWitten.HeegaardPlug.AlignedField.edgeForm`: the one-form that turns the lines.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.exists_isGuided_of_isEdge`: fields that follow edges.
-/

open Complex Filter HeegaardFloer Manifold Set SymmetricProductSpace Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A guide with larger bounds. -/
theorem IsGuide.mono {σ K K' κ ℓ η μ d D : ℝ} {ν : ℂ × ℝ → ℂ} {h : ℝ → ℝ} {ξ : ℝ × ℝ → ℂ}
    {V : ℝ × ℂ × ℝ → ℂ × ℝ} (H : IsGuide σ K κ ℓ η μ d D ν h ξ V) (hK : K ≤ K') (hμ : 0 < μ)
    (hh : ∀ t, 0 ≤ h t) : IsGuide σ K' κ ℓ η μ d D ν h ξ V := by
  have h1 (p : Prop) [Decidable p] : (if p then K else K / μ) ≤ if p then K' else K' / μ := by
    split_ifs
    exacts [hK, div_le_div_of_nonneg_right hK hμ.le]
  have h2 (u : ℂ × ℝ) (r : ℝ) : 0 ≤ stripNorm r u := by
    unfold stripNorm
    positivity
  refine { H with
    norm_curve_le := fun s t ht => ?_
    stripNorm_sub_le_mul := fun s p hp ht => (H.stripNorm_sub_le_mul s p hp ht).trans
      (mul_le_mul_of_nonneg_right hK hμ.le)
    stripNorm_fderiv_le := fun s p hp x u => (H.stripNorm_fderiv_le s p hp x u).trans
      (add_le_add (mul_le_mul_of_nonneg_right hK (abs_nonneg x))
        (mul_le_mul_of_nonneg_right (h1 _) (h2 _ _)))
    abs_fderiv_le := fun s t ht => (H.abs_fderiv_le s t ht).trans
      (mul_le_mul_of_nonneg_right (h1 _) (Real.exp_pos _).le) }
  obtain ⟨h3, h4, h5⟩ := H.norm_curve_le s t ht
  exact ⟨h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hμ.le) (hh t)),
    h4.trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le), h5.trans (h1 _)⟩

namespace Guide

variable (E : Guide) (r : ℝ → ℝ)

/-- The one-form is periodic. -/
theorem cutForm_add_period (hE : E.period ≠ 0) (s t : ℝ) (z : ℂ) (k : ℤ) :
    E.cutForm r (s, z + k * E.period, t) = E.cutForm r (s, z, t) := by
  have h1 : E.wave (s, z + k * E.period, t) = E.wave (s, z, t) := by
    have h2 : 2 * π * (z + k * E.period - E.curve (s, t)).re / E.period =
        2 * π * (z - E.curve (s, t)).re / E.period + k * (2 * π) := by
      simp
      field_simp
      ring
    simp only [wave, h2, Real.sin_add_int_mul_two_pi]
  have h2 : (z + k * (E.period : ℂ)).im = z.im := by simp
  simp [cutForm, form, h1]

/-- The one-form vanishes behind the cut. -/
theorem cutForm_eq_zero {x : ℝ × ℂ × ℝ} (hr : 0 < r x.2.2) (hx : 3 / 2 * r x.2.2 ≤ |x.2.1.im|) :
    E.cutForm r x = 0 := by
  have h1 : 2 ≤ (x.2.1.im / r x.2.2) ^ 2 := by
    rw [← sq_abs, abs_div, abs_of_pos hr]
    have h2 : 3 / 2 ≤ |x.2.1.im| / r x.2.2 := (le_div_iff₀ hr).2 hx
    nlinarith
  rw [cutForm, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

end Guide

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- The image of a periodic strip of the lines is compact. -/
private theorem ExactField.IsLineStrip.isCompact_image {F : ExactField o} {τ w : ℝ}
    {D : Set (ℂ × ℝ)} {n : ℂ × ℝ → M} (h : F.IsLineStrip τ w D n) (hw : 0 < w) {r : ℝ → ℝ}
    (hr : Continuous r) {s t : ℝ} (hC : {p : ℂ × ℝ | |p.1.im| ≤ r p.2 ∧ p.2 ∈ Icc s t} ⊆ D) :
    IsCompact (n '' {p : ℂ × ℝ | |p.1.im| ≤ r p.2 ∧ p.2 ∈ Icc s t}) := by
  set C : Set (ℂ × ℝ) := {p | |p.1.im| ≤ r p.2 ∧ p.2 ∈ Icc s t}
  have h1 : n '' C = n '' (C ∩ {p | p.1.re ∈ Icc 0 w}) := by
    refine subset_antisymm ?_ (image_mono inter_subset_left)
    rintro _ ⟨p, hp, rfl⟩
    have h2 : (p.1 + (-⌊p.1.re / w⌋ : ℤ) * w, p.2) ∈ C := by simpa [C] using hp
    refine ⟨_, ⟨h2, ?_⟩, ((h.eq_iff _ _ (hC hp) (hC h2)).2 ⟨_, rfl⟩).symm⟩
    have h3 := Int.floor_le (p.1.re / w)
    have h4 := Int.lt_floor_add_one (p.1.re / w)
    rw [le_div_iff₀ hw] at h3
    rw [div_lt_iff₀ hw] at h4
    constructor <;> simp <;> linarith
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s t) hr.continuousOn
  have h2 : IsCompact ((Icc 0 w ×ℂ Icc (-R) R) ×ˢ Icc s t) :=
    (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  have h3 : IsCompact (C ∩ {p | p.1.re ∈ Icc 0 w}) := by
    refine h2.of_isClosed_subset ?_ fun p hp => ⟨⟨hp.2, abs_le.1 ?_⟩, hp.1.2⟩
    · exact ((isClosed_le (by fun_prop) (hr.comp continuous_snd)).inter
        (isClosed_Icc.preimage continuous_snd)).inter
          (isClosed_Icc.preimage (continuous_re.comp continuous_fst))
    · exact hp.1.1.trans ((le_abs_self _).trans (hR _ hp.1.2))
  rw [h1]
  exact h3.image_of_continuousOn fun p hp =>
    (h.contMDiffAt p (hC hp.1)).continuousAt.continuousWithinAt

/-- A bent field has the old form where the one-forms vanish. -/
theorem ExactField.IsBent.form_eq_of_eq_zero {J : Type*} {N : ExactField o} {n : J → ℂ × ℝ → M}
    {D : J → Set (ℂ × ℝ)} {f : J → ℂ × ℝ → ℝ × ℝ} {G : ExactField o} (h : N.IsBent n D f G)
    {τ w : ℝ} (hτ : τ ≠ 0) {j : J} (hn : N.IsLineStrip τ w (D j) (n j)) {p : ℂ × ℝ} (hp : p ∈ D j)
    (h0 : f j p = 0) : G.form (n j p) = N.form (n j p) := by
  ext v
  obtain ⟨u, hu⟩ := ((hn.isLocalDiffeomorphAt hτ hp).mfderivToContinuousLinearEquiv
    (by simp)).surjective (v 0)
  have h1 : v = fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (n j) p u := funext fun i => by
    rw [Subsingleton.elim i 0, ← hu]
    rfl
  rw [h1]
  exact (h.form_apply j p hp u).trans (by simp [h0])

/-- A moving field that changes in a larger set. -/
theorem IsMovingField.mono {G : ℝ → ExactField o} {A A' : Set M} {N N' : ExactField o}
    (h : IsMovingField G A N N') (hA : A ⊆ A') : IsMovingField G A' N N' :=
  { h with form_eq := fun t x hx => h.form_eq t x fun hx' => hx (hA hx') }

/-- A field that follows a disc, with larger bounds and nearer to the edges. -/
theorem AlignedField.IsGuided.mono {N : AlignedField F A H P ν ε δ μ B} {K K' κ ℓ ℓ' η : ℝ}
    {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {X : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ X) (hμ : 0 < μ)
    (hK : K ≤ K') (hℓ : ℓ' ≤ ℓ) (hη : 2 * K' * μ < η) : N.IsGuided K' κ ℓ' η q G ξ X :=
  { h with
    mul_lt := hη
    isGuide := fun j => by
      have h1 := (h.isGuide j).mono hK hμ fun t => (neckHeight_pos H.stretch_pos hμ.ne' t).le
      exact { h1 with
        contDiffOn_curve := h1.contDiffOn_curve.mono
          (prod_mono_right (Ioo_subset_Ioo_left (neg_le_neg hℓ)))
        exists_norm_le := fun k => (h1.exists_norm_le k).imp fun _ h2 s t ht =>
          h2 s t (Ioo_subset_Ioo_left (neg_le_neg hℓ) ht) }
    points_eq := fun j s t ht => h.points_eq j s t (Ioc_subset_Ioc_left (neg_le_neg hℓ) ht) }

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B)

/-- The curve from the edge `f` to the axis of the handle. -/
def guide (j : Fin g ⊕ Fin g) (f : ℝ × ℝ → ℂ) : Guide :=
  edgeGuide w (zeroSign j) μ d (N.delay j) (ν j) (N.height j) f

/-- The one-form that turns the lines in the direction of this curve. -/
def edgeForm (η : ℝ) (j : Fin g ⊕ Fin g) (f : ℝ × ℝ → ℂ) : ℝ × ℂ × ℝ → ℝ × ℝ :=
  (N.guide j f).cutForm fun t => η * N.height j t / 2

/-- Near the pages the curve is the edge. -/
theorem curve_guide (hμ : 0 < μ) (j : Fin g ⊕ Fin g) (f : ℝ × ℝ → ℂ) (s : ℝ) {t : ℝ}
    (ht : t ≤ μ / 16) : (N.guide j f).curve (s, t) = f (s, μ - t) := by
  have h1 : 1 ≤ 2 - 16 * t / μ := by
    have : 16 * t / μ ≤ 1 := (div_le_one hμ).2 (by linarith)
    linarith
  simp [guide, edgeGuide, edgeCurve, Real.smoothTransition.one_of_one_le h1]

/-- The strips behind the pages are disjoint coordinates along the lines. -/
theorem isLineStrip_strip {η : ℝ} (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j))
    (j : Fin g ⊕ Fin g) :
    N.IsLineStrip (-zeroSign j) w (N.strip η j) (N.line j) := by
  refine (N.isLineStrip j).mono ?_ (hN j)
  have h1 : Continuous (N.height j) :=
    (contDiff_neckHeight (μ := μ) (D := N.delay j) H.contDiff_stretch).continuous
  exact (isOpen_Ioo.preimage continuous_snd).inter (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|)
    (g := fun p => η * N.height j p.2) (by fun_prop) (by fun_prop))

/-- The one-forms of edges are not zero in a compact part of the strips only. -/
theorem exists_edgeForm_eq_zero {η : ℝ} (hw : 0 < w) (hμ : 0 < μ) (hη : 0 < η)
    (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j)) :
    ∃ C : Fin g ⊕ Fin g → Set (ℂ × ℝ), (∀ j, C j ⊆ N.strip η j) ∧
      (∀ j, IsCompact (N.line j '' C j)) ∧ ∀ j f s,
        (∀ p ∈ N.strip η j, p.2 ≤ μ / 16 ∨ N.delay j - μ ≤ p.2 → N.edgeForm η j f (s, p) = 0) →
          ∀ p ∈ N.strip η j \ C j, N.edgeForm η j f (s, p) = 0 := by
  have h0 (j t) : 0 < N.height j t := neckHeight_pos H.stretch_pos hμ.ne' t
  have h1 (j) : Continuous (N.height j) :=
    (contDiff_neckHeight (μ := μ) (D := N.delay j) H.contDiff_stretch).continuous
  have h2 (j) : {p : ℂ × ℝ | |p.1.im| ≤ 3 / 4 * (η * N.height j p.2) ∧
      p.2 ∈ Icc (μ / 16) (N.delay j - μ)} ⊆ N.strip η j := fun p hp =>
    ⟨⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩,
      hp.1.trans_lt (by linarith [mul_pos hη (h0 j p.2)])⟩
  refine ⟨_, h2, fun j => (N.isLineStrip_strip hN j).isCompact_image hw
    (r := fun t => 3 / 4 * (η * N.height j t)) (by fun_prop) (h2 j), fun j f s hf p hp => ?_⟩
  by_cases hp' : p.2 ≤ μ / 16 ∨ N.delay j - μ ≤ p.2
  · exact hf p hp.1 hp'
  · rw [not_or, not_le, not_le] at hp'
    have h3 : 3 / 4 * (η * N.height j p.2) < |p.1.im| :=
      lt_of_not_ge fun h => hp.2 ⟨h, hp'.1.le, hp'.2.le⟩
    exact Guide.cutForm_eq_zero _ _ (by have := h0 j p.2; positivity) (by linarith)

/-- The one-forms of edges depend on the point only. -/
theorem edgeForm_eq {η : ℝ} (hw : 0 < w) (hN : ∀ j, N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j))
    (j : Fin g ⊕ Fin g) (f : ℝ × ℝ → ℂ) (s : ℝ) {p q : ℂ × ℝ} (hp : p ∈ N.strip η j)
    (hq : q ∈ N.strip η j) (h : N.line j p = N.line j q) :
    N.edgeForm η j f (s, p) = N.edgeForm η j f (s, q) := by
  obtain ⟨k, rfl⟩ := ((N.isLineStrip j).eq_iff p q (hN j hp) (hN j hq)).1 h
  exact ((N.guide j f).cutForm_add_period _ hw.ne' s p.2 p.1 k).symm

/-- **Fields that follow edges.** -/
theorem exists_isGuided_of_isEdge [T2Space M] [CompactSpace M] {δ₀ κ ℓ : ℝ} (hw : 0 < w)
    (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hℓ : 0 < ℓ) (C : ℕ → ℝ) :
    ∃ d₀, ∀ d ≥ d₀, ∀ H : Handle w d, ∃ K : ℝ, ∀ H' : Handle w d, H'.stretch = H.stretch →
      H'.radius = H.radius → ∀ (thin : Set (S × ℝ)) (F : PlugField o ι a b c thin T L) (A : Set M)
        (ε δ B : ℝ), δ ∈ Ioc 0 δ₀ → H.radius (d + 1) + 1 ≤ B →
      ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioc 0 η₁, ∀ᶠ μ in 𝓝[>] 0, ∀ (N : AlignedField F A H' P ν ε δ μ B)
        (f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ), (∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) →
        let φ j := N.edgeForm η j (f j)
        (∀ s, ∃ G, N.IsBent N.line (N.strip η) (fun j p => φ j (s, p)) G) ∧
        ∀ G : ℝ → ExactField o, (∀ s, N.IsBent N.line (N.strip η) (fun j p => φ j (s, p)) (G s)) →
          (∀ q : ℂ → SymmetricProductSpace S g,
            (∀ (j : Fin g ⊕ Fin g) (s : ℝ), ∀ t ∈ Ioc (-ℓ) 0, ∀ p,
              p ∈ points (narrowDisc ε μ q ⟨1 / 2 + zeroSign j * (1 / 2 - ε + t), s⟩) ↔
                ∃ i, zeroSign i = zeroSign j ∧ p = P i (f i (s, μ - t))) →
            N.IsGuided K κ ℓ η q G (fun j => (N.guide j (f j)).curve) fun j => curlField (φ j)) ∧
          ∀ (x y : Fin g ⊕ Fin g → ℝ) (G₁ G₂ : ExactField o),
            (∀ j, Tendsto (fun s => f j (s, 0)) atBot (𝓝 (x j : ℂ)) ∧
              Tendsto (fun s => f j (s, 0)) atTop (𝓝 (y j : ℂ))) →
            N.IsStill η x G₁ → N.IsStill η y G₂ → IsMovingField G A G₁ G₂ := by
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    cases j
    exacts [.inl rfl, .inr rfl]
  have hσ' (j : Fin g ⊕ Fin g) : -zeroSign j = 1 ∨ -zeroSign j = -1 := by
    rcases hσ j with h | h <;> simp [h]
  choose d₀ hd₀ using fun j => (hP j).2.exists_isGuide (hP j).1.injective_mfderiv hw hδ₀ (hσ j) hκ
    (mul_pos two_pos hℓ) C
  obtain ⟨d₁, hd₁⟩ := Finite.exists_le d₀
  refine ⟨max d₁ 3, fun d hd H => ?_⟩
  have hd2 : 2 < d := by linarith [(le_max_right _ _).trans hd]
  choose K η₁ hη₁ hguide using fun j => hd₀ j d ((hd₁ j).trans ((le_max_left _ _).trans hd)) H
  choose η₂ hη₂ hends using fun j => (hP j).2.exists_norm_cutForm_sub_le hw hδ₀
    (hP j).1.injective_mfderiv (hσ j) hκ (mul_pos two_pos hℓ) C hd2 H
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le K
  refine ⟨K₁, fun H' hS hR thin F A ε δ B hδ hB => ?_⟩
  obtain ⟨η₃, hη₃, hstrip⟩ := exists_forall_mem_strip (F := F) (A := A) (ε := ε) (H := H') (B := B)
    hw hδ.1 (fun j => (hP j).2.mono hδ.2) (by rwa [hR])
  obtain ⟨⟨η₀, hη₀⟩, hη₀'⟩ := Finite.exists_ge fun j =>
    (⟨min (η₁ j) (η₂ j), lt_min (hη₁ j) (hη₂ j)⟩ : Ioi (0 : ℝ))
  refine ⟨min η₀ (η₃ / 2), lt_min hη₀ (half_pos hη₃), fun η hη => ?_⟩
  have hη' (j) : η ≤ min (η₁ j) (η₂ j) := (hη.2.trans (min_le_left _ _)).trans (hη₀' j)
  have hη3 : η < η₃ := by linarith [hη.2.trans (min_le_right η₀ (η₃ / 2))]
  have h1 := eventually_all.2 fun j => hguide j η ⟨hη.1, (hη' j).trans (min_le_left _ _)⟩
  have h2 := eventually_all.2 fun j => hends j η ⟨hη.1, (hη' j).trans (min_le_right _ _)⟩
  have h3 : ∀ᶠ μ in 𝓝[>] (0 : ℝ), 2 * K₁ * μ < η := by
    have h3 : Tendsto (fun μ => 2 * K₁ * μ) (𝓝[>] 0) (𝓝 (2 * K₁ * 0)) :=
      ((continuous_const_mul (2 * K₁)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact h3.eventually_lt_const (by simpa using hη.1)
  filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with μ hguide hends hKμ hμ N f hf φ
  have hμ : 0 < μ := hμ
  have hh (j) : N.height j = neckHeight H.stretch μ (N.delay j) := by rw [height, hS]
  have hneck (j) : IsNeck H μ (N.delay j) (ν j) := by
    refine ⟨(N.lt_delay j).le, fun t ht => ?_⟩
    rw [N.turn_eq j 0 t (by simpa using hδ.1) ht, hS]
    simp [neckHeight]
  have hN' (j) (p : ℂ × ℝ) (ht : p.2 ∈ Ioo 0 (N.delay j)) (hp : |p.1.im| ≤ η * N.height j p.2) :
      p ∈ N.strip η₃ j :=
    ⟨ht, hp.trans_lt (mul_lt_mul_of_pos_right hη3 (neckHeight_pos H'.stretch_pos hμ.ne' _))⟩
  have hN'' (j) : N.strip η j ⊆ N.strip η₃ j := fun p hp => hN' j p hp.1 hp.2.le
  have hN (j) : N.strip η j ⊆ lineDomain δ μ (-δ) (N.delay j) := fun p hp =>
    (hstrip μ hμ N j p (hN'' j hp)).1
  have hline := N.isLineStrip_strip hN
  have hdisj : Pairwise fun i j => Disjoint (N.line i '' N.strip η i) (N.line j '' N.strip η j) :=
    fun i j hij => (N.disjoint hij).mono ((image_mono (hN i)).trans subset_union_right)
      ((image_mono (hN j)).trans subset_union_right)
  have hguide' {j f} (hf : IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) f) :
      ContDiffOn ℝ ∞ (N.edgeForm η j f) (univ ×ˢ N.strip η j) ∧
        IsGuide (zeroSign j) K₁ κ ℓ η μ d (N.delay j) (N.turn j) (N.height j) (N.guide j f).curve
          (curlField (N.edgeForm η j f)) := by
    have h4 := hguide j (N.delay j) f hf (hneck j)
    rw [← hh, mul_div_cancel_left₀ ℓ two_ne_zero] at h4
    exact ⟨h4.1, h4.2.mono (hK₁ j) hμ fun t => (neckHeight_pos H'.stretch_pos hμ.ne' t).le⟩
  have hends' {j f} (hf : IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) f) :=
    hends j (N.delay j) f hf (hneck j)
  simp only [← hh] at hends'
  obtain ⟨X, hX, hXc, hX0⟩ := N.exists_edgeForm_eq_zero hw hμ hη.1 hN
  have hslice {j f} (hf : IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) f) (s : ℝ) :
      ContDiffOn ℝ ∞ (fun p => N.edgeForm η j f (s, p)) (N.strip η j) :=
    (hguide' hf).1.comp (contDiff_prodMk_right s).contDiffOn fun p hp => ⟨trivial, hp⟩
  have hzero {j f} (hf : IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) f) (s : ℝ) :=
    hX0 j f s ((hends' hf).1 s)
  refine ⟨fun s => exists_isBent hσ' hline hdisj hX hXc (fun j => hslice (hf j) s)
    (fun j => hzero (hf j) s) fun j p hp q hq => N.edgeForm_eq hw hN j (f j) s hp hq,
    fun G hG => ⟨fun q hq => ?_, fun x y G₁ G₂ hxy h₁ h₂ => ?_⟩⟩
  · refine ⟨hKμ, fun j p ht hp => (hstrip μ hμ N j p (hN' j p ht hp)).1,
      fun j p hp => (hstrip μ hμ N j p (hN'' j hp)).2.1,
      fun j p hp => (hstrip μ hμ N j p (hN'' j hp)).2.2, fun j => (hguide' (hf j)).2,
      fun s => (hG s).frame_eq, fun s x hx => ?_, fun j s t ht p => ?_, fun j s p hp =>
      (hG s).vector_field (τ := fun j => -zeroSign j) (f := φ) (hσ' j) (hline j)
        (hguide' (hf j)).1 hp (hstrip μ hμ N j p (hN'' j hp)).2.2⟩
    · by_cases hx' : x ∈ ⋃ j, N.line j '' N.strip η j
      · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx'
        refine (hG s).form_eq_of_eq_zero (by rcases hσ' j with h | h <;> simp [h]) (hline j) hp
          ((hends' (hf j)).1 s p hp ?_)
        by_contra! h
        exact hx j p hp h rfl
      · exact (hG s).form_eq x hx'
    · rw [hq j s t ht p]
      simp only [N.curve_guide hμ _ _ _ (ht.2.trans (by positivity))]
  · have hC (k) (j : Fin g ⊕ Fin g) : 0 ≤ C k := (hf j).nonneg (mul_pos two_pos hℓ) k
    have hle (j) (s : ℝ) : ‖f j (s, 0)‖ ≤ C 0 :=
      (hf j).norm_le s 0 ⟨by linarith, by linarith⟩
    have hx (j) : IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) fun _ => (x j : ℂ) :=
      isEdge_const (by simpa using le_of_tendsto (hxy j).1.norm (.of_forall (hle j))) (hC · j)
    have hy (j) : IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) fun _ => (y j : ℂ) :=
      isEdge_const (by simpa using le_of_tendsto (hxy j).2.norm (.of_forall (hle j))) (hC · j)
    refine (isMovingField_of_isBent hσ' hline hX hXc hκ (fun j => (hguide' (hf j)).1)
      (fun j => hslice (hx j) 0) (fun j => hslice (hy j) 0)
      (fun j s p hp => ⟨hzero (hf j) s p hp, hzero (hx j) 0 p hp, hzero (hy j) 0 p hp⟩)
      (fun j k => ?_) hG h₁ h₂).mono ?_
    · obtain ⟨K₁, -, hK₁⟩ := (hends' (hf j)).2 (x j) k
      obtain ⟨K₂, hK₂, -⟩ := (hends' (hf j)).2 (y j) k
      have hconst (z : ℝ) : (fun p : ℝ × ℂ × ℝ => φ j p - N.edgeForm η j (fun _ => z) (0, p.2))
          = φ j - N.edgeForm η j fun _ => z := funext fun p => by
        rw [Pi.sub_apply, edgeForm, guide, ← cutForm_edgeGuide_const _ _ _ _ _ _ _ _ _ p.1]
      refine ⟨max K₁ K₂, fun s p hp => ⟨fun hs => ?_, fun hs => ?_⟩⟩
      · rw [hconst]
        exact (hK₁ (hxy j).1 s hs p hp).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
      · rw [hconst]
        exact (hK₂ (hxy j).2 s hs p hp).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    · refine iUnion_subset fun j => ?_
      rintro _ ⟨p, hp, rfl⟩
      exact N.line_mem j p (hN j (hX j hp)) (hX j hp).1.1

end AlignedField

end SeibergWitten.HeegaardPlug
