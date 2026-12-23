/-
Short extension along Euclidean factors from plain isotopy extension.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Controlled.Basic
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Grid
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Torus
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Torus.Chart

/-!
# Short extension from isotopy extension

When isotopies extend on a part, short isotopies extend shortly along every Euclidean factor
inside it.  Over balls this is the torus trick, in coordinates centred so that the punctures of
the torus chart form a subgroup; without coordinates it is plain extension, with the high points
fixed.  Over compact sets it follows by the grid.

## Main definitions

* `Topology.EuclideanFactor.recentre P w`: the factor with the coordinate diminished by `w`.

## Main results

* `Topology.IsotopyExtensionIn.absoluteExtension`.
* `Topology.IsotopyExtensionIn.shortExtension`.
-/

open Set Filter Metric
open scoped Topology

noncomputable section

namespace Topology

namespace EuclideanFactor

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : ConicallySmoothStratifiedSpace}

/-- The factor with the coordinate diminished by `w`. -/
def recentre (P : EuclideanFactor V Y) (w : V) : EuclideanFactor V Y where
  domain := P.domain
  coord y := P.coord y - w
  shift := P.shift
  height := P.height
  isOpen_domain := P.isOpen_domain
  continuousOn_coord := P.continuousOn_coord.sub continuousOn_const
  continuousOn_height := P.continuousOn_height
  shift_mem := P.shift_mem
  coord_shift v y hy := by rw [P.coord_shift v hy]; abel
  height_shift := P.height_shift
  shift_zero := P.shift_zero
  shift_shift := P.shift_shift
  continuousOn_shift := P.continuousOn_shift
  smooth_shift F _ _ S θ hS hθ := by
    have hp : ContDiff ℝ (⊤ : ℕ∞) fun q : F × V => (q.1, q.2 - w) :=
      contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
    exact P.smooth_shift F ((fun q => (q.1, q.2 - w)) ⁻¹' S) (fun q => θ (q.1, q.2 - w))
      (hS.preimage hp.continuous) (hθ.comp hp.contDiffOn fun _ hq => hq)
  isCompact_block B hB l := by
    have hblock := P.isCompact_block ((fun v => v + w) '' B)
      (hB.image (continuous_id.add continuous_const)) l
    convert hblock using 1
    ext y
    simp only [mem_ofPred_eq, mem_image, ← eq_sub_iff_add_eq, exists_eq_right]

theorem recentre_over_ball (P : EuclideanFactor V Y) (w a : V) (r : ℝ) :
    (P.recentre w).over (ball a r) = P.over (ball (a + w) r) := by
  ext y
  show y ∈ P.domain ∧ P.coord y - w ∈ ball a r ↔ y ∈ P.domain ∧ P.coord y ∈ ball (a + w) r
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, sub_sub, add_comm w a]

theorem recentre_over_closedBall (P : EuclideanFactor V Y) (w a : V) (r : ℝ) :
    (P.recentre w).over (closedBall a r) = P.over (closedBall (a + w) r) := by
  ext y
  show y ∈ P.domain ∧ P.coord y - w ∈ closedBall a r ↔
    y ∈ P.domain ∧ P.coord y ∈ closedBall (a + w) r
  rw [mem_closedBall, mem_closedBall, dist_eq_norm, dist_eq_norm, sub_sub, add_comm w a]

/-- A short isotopy fixing nothing is short for the recentred factor. -/
theorem IsShortIsotopy.recentre {P : EuclideanFactor V Y} {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : PartialFamily (ℝ × E) Y} {U : Set E} {a w : V} {r h ρ δ : ℝ}
    (hs : P.IsShortIsotopy H U (ball (a + w) r) ∅ h ρ δ) :
    (P.recentre w).IsShortIsotopy H U (ball a r) ∅ h ρ δ where
  startsAtId := hs.startsAtId
  mem_source τ hτ e he y hy := hs.mem_source τ hτ e he y (P.recentre_over_ball w a r ▸ hy)
  mem_domain τ hτ e he y hy := hs.mem_domain τ hτ e he y (P.recentre_over_ball w a r ▸ hy)
  dist_lt τ hτ e he y hy :=
    (dist_sub_right _ _ w).trans_lt (hs.dist_lt τ hτ e he y (P.recentre_over_ball w a r ▸ hy))
  eq_of_le_height τ hτ e he y hy hy' :=
    hs.eq_of_le_height τ hτ e he y (P.recentre_over_ball w a r ▸ hy) hy'
  eventually_eq _ hz := hz.elim

/-- Without coordinates extension is short: points above the height are fixed by it. -/
theorem absoluteExtension_of_subsingleton [Subsingleton V] {O : Set Y.carrier}
    (hIE : IsotopyExtensionIn Y O) (P : EuclideanFactor V Y) (hO : P.domain ⊆ O) :
    P.AbsoluteExtension := by
  refine ⟨2, one_lt_two, fun a r h h' ε hr hh hε => ⟨1, one_pos,
    fun E _ _ _ H U K hU hK hKU hs => ?_⟩⟩
  have hball : ∀ B : Set V, a ∈ B → B = univ := fun B ha =>
    eq_univ_of_forall fun v => Subsingleton.elim a v ▸ ha
  rw [hball _ (mem_ball_self hr)] at hs ⊢
  have hover : ∀ {y : Y.carrier}, y ∈ P.domain → y ∈ P.over (univ : Set V) :=
    fun hy => ⟨hy, mem_univ _⟩
  obtain ⟨h₁, hh₁, hh₁'⟩ := exists_between hh
  have huniv : IsCompact (univ : Set V) := subsingleton_univ.finite.isCompact
  let block : ℝ → Set Y.carrier := fun l => {y | y ∈ P.domain ∧ P.coord y ∈ univ ∧ P.height y ≤ l}
  have hblock : ∀ l, IsCompact (block l) := P.isCompact_block univ huniv
  let A : Set (E × Y.carrier) := K ×ˢ {y ∈ block h' | h₁ ≤ P.height y}
  have hA : IsClosed A :=
    hK.isClosed.prod ((hblock h').isClosed.isClosed_le continuousOn_const
      (P.continuousOn_height.mono fun _ hy => hy.1))
  -- above the height `h` the isotopy stands still near the parameters in `K`
  have hhigh : ∀ e ∈ K, ∀ y ∈ P.domain, h < P.height y → ∀ᶠ w in 𝓝 (e, y), ∀ τ : ℝ,
      ((Real.smoothTransition τ, w.1), w.2) ∈ H.source ∧
        H.fn ((Real.smoothTransition τ, w.1), w.2) = w.2 := by
    intro e he y hy hy'
    have hopen : IsOpen (P.domain ∩ P.height ⁻¹' Ioi h) :=
      P.continuousOn_height.isOpen_inter_preimage P.isOpen_domain isOpen_Ioi
    filter_upwards [prod_mem_nhds (hU.mem_nhds (hKU he)) (hopen.mem_nhds ⟨hy, hy'⟩)] with w hw τ
    have hτ : Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    exact ⟨hs.mem_source _ hτ w.1 hw.1 w.2 (hover hw.2.1),
      hs.eq_of_le_height _ hτ w.1 hw.1 w.2 (hover hw.2.1) (le_of_lt hw.2.2)⟩
  have hHA : H.clamp.FixedNear A := fun z hz =>
    (hhigh z.1 hz.1 z.2 hz.2.1.1 (hh₁.trans_le hz.2.2)).mono fun w hw τ => hw τ
  have htr : H.clamp.TracksIn (K ×ˢ block h₁)
      (univ ×ˢ (P.over univ ∩ P.height ⁻¹' Iio h')) := by
    rintro ⟨e, y⟩ ⟨he, hy, -, hyh⟩ τ -
    have hτ : Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    have hsrc := hs.mem_source _ hτ e (hKU he) y (hover hy)
    have hdom := hs.mem_domain _ hτ e (hKU he) y (hover hy)
    refine ⟨hsrc, trivial, hover hdom, ?_⟩
    show P.height (H.fn ((Real.smoothTransition τ, e), y)) < h'
    by_contra! hge
    have hsrc' := hs.mem_source _ hτ e (hKU he) _ (hover hdom)
    have heq := H.eq_of_fn_eq hsrc hsrc'
      (hs.eq_of_le_height _ hτ e (hKU he) _ (hover hdom) (hh.le.trans hge)).symm
    rw [← heq] at hge
    linarith
  obtain ⟨Ψ, hΨ⟩ := hIE E H.clamp (K ×ˢ block h₁) (univ ×ˢ (P.over univ ∩ P.height ⁻¹' Iio h')) A
    hs.startsAtId.clamp (hK.prod (hblock h₁)) (isOpen_univ.prod (isOpen_below isOpen_univ h'))
    (fun z hz => ⟨trivial, hO hz.2.1.1⟩) hA hHA htr
  refine ⟨Ψ, ⟨hΨ.isMove, ?_, hΨ.eq_self, fun _ hz => hz.elim,
    fun e he => hΨ.trivial e he.clamp⟩, fun e y _ => by
      rw [Subsingleton.elim (P.coord (Ψ.fn (e, y))) (P.coord y), dist_self]
      exact hε⟩
  rw [hball _ (mem_closedBall_self (by positivity))]
  rintro ⟨e, y⟩ ⟨he, hy, -⟩
  rcases le_or_gt (P.height y) h₁ with hle | hgt
  · refine (hΨ.exact_near (e, y) ⟨he, hy, trivial, hle⟩).mono fun w hw => ?_
    simpa [PartialFamily.clamp_fn, Real.smoothTransition.one] using hw
  have hid : ∀ᶠ w in 𝓝 (e, y), Ψ.fn w = w.2 := by
    rcases le_or_gt (P.height y) h' with hle' | hgt'
    · exact hΨ.fixed (e, y) ⟨he, ⟨hy, trivial, hle'⟩, hgt.le⟩
    · have hopen : IsOpen (P.domain ∩ P.height ⁻¹' Ioi h') :=
        P.continuousOn_height.isOpen_inter_preimage P.isOpen_domain isOpen_Ioi
      filter_upwards [prod_mem_nhds univ_mem (hopen.mem_nhds ⟨hy, hgt'⟩)] with w hw
      exact hΨ.eq_self w fun hW => lt_asymm (show P.height w.2 < h' from hW.2.2)
        (show h' < P.height w.2 from hw.2.2)
  filter_upwards [hid, hhigh e he y hy (hh₁.trans hgt)] with w hw hw'
  have h1 := hw' 1
  rw [Real.smoothTransition.one] at h1
  exact ⟨h1.1, hw.trans h1.2.symm⟩

end EuclideanFactor

variable {Y : ConicallySmoothStratifiedSpace} {O : Set Y.carrier} {n : ℕ}

/-- **Short extension over balls**: when isotopies extend on a part, short isotopies extend
shortly over balls along every Euclidean factor inside it. -/
theorem IsotopyExtensionIn.absoluteExtension (hIE : IsotopyExtensionIn Y O)
    (P : EuclideanFactor (Fin n → ℝ) Y) (hO : P.domain ⊆ O) : P.AbsoluteExtension := by
  cases n with
  | zero => exact EuclideanFactor.absoluteExtension_of_subsingleton hIE P hO
  | succ m =>
    obtain ⟨ρ₀, hρ₀, R₀, hR₀, hchart⟩ := exists_isTorusChart m
    have hN : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    obtain ⟨κ, hκ, hκρ, hκN⟩ : ∃ κ > (0 : ℝ),
        κ * (R₀ + 1) ≤ ρ₀ ∧ (((m + 1 : ℕ) : ℝ) + 1) * κ < 1 := by
      refine ⟨min (ρ₀ / (R₀ + 1)) (1 / (((m + 1 : ℕ) : ℝ) + 2)),
        lt_min (by positivity) (by positivity), ?_, ?_⟩
      · exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
      · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hN.le).trans_lt ?_
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
    have hκ1 : κ < 1 := lt_of_le_of_lt (le_mul_of_one_le_left hκ.le (by
      have := Nat.cast_nonneg (α := ℝ) (m + 1)
      linarith)) hκN
    refine ⟨2 / κ, by rw [gt_iff_lt, one_lt_div hκ]; linarith, fun a r h h' ε hr hh hε => ?_⟩
    obtain ⟨q, Γ, b, hq⟩ := hchart (r / (R₀ + 1)) (by positivity)
    obtain ⟨ψ, hψ⟩ := exists_isBallCompression b (mul_pos hκ hr)
      (show (((m + 1 : ℕ) : ℝ) + 1) * (κ * r) < r by
        rw [← mul_assoc]; exact mul_lt_of_lt_one_left hr hκN)
    have hρ : κ * r ≤ r / (R₀ + 1) * ρ₀ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < R₀ + 1)]
      calc κ * r * (R₀ + 1) = κ * (R₀ + 1) * r := by ring
        _ ≤ ρ₀ * r := mul_le_mul_of_nonneg_right hκρ hr.le
        _ = r * ρ₀ := mul_comm _ _
    have hR : r / (R₀ + 1) * R₀ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    have hr₂ : r / (2 / κ) < κ * r := by
      rw [div_div_eq_mul_div, mul_comm r κ]
      exact half_lt_self (mul_pos hκ hr)
    obtain ⟨δ, hδ, hsol⟩ := (P.recentre (a - b)).exists_torus_solution hIE hO hq hψ hρ hR hr₂ hh hε
    refine ⟨δ, hδ, fun E _ _ _ H U K hU hK hKU hs => ?_⟩
    obtain ⟨Ψ, hΨ, hd⟩ := hsol E H U K hU hK hKU
      (EuclideanFactor.IsShortIsotopy.recentre (by rwa [add_sub_cancel]))
    rw [P.recentre_over_closedBall, P.recentre_over_ball, add_sub_cancel] at hΨ
    exact ⟨Ψ, hΨ, fun e y hy => (dist_sub_right _ _ (a - b)).symm.trans_lt (hd e y hy)⟩

/-- **Short extension**: when isotopies extend on a part, short isotopies extend shortly along
every Euclidean factor inside it. -/
theorem IsotopyExtensionIn.shortExtension (hIE : IsotopyExtensionIn Y O)
    (P : EuclideanFactor (Fin n → ℝ) Y) (hO : P.domain ⊆ O) : P.ShortExtension :=
  EuclideanFactor.shortExtension_of_absoluteExtension fun _ Q hQ =>
    hIE.absoluteExtension Q (hQ ▸ hO)

end Topology

end
