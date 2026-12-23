import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Conjugation
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.GraphLoop
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Shear
import Canon.Other.Proofs.Lemmas.Manifold.DrawnCircleEquation

/-!
# A bundle passes a point along a row

A bundle of points far to the south-west and a point on the second axis, above the row at the
height `2`, run to that row and below it. Any way of doing so in which the bundle passes first is
homotopic, with a motion carried along, to that motion seen backwards through three shears.

## Main definitions

* `Canon.PlaneMotion.IsBandConfig`, `Canon.PlaneMotion.bandTracks`
* `Canon.PlaneMotion.bandMotion`

## Main results

* `Canon.PlaneMotion.IsBandConfig.homotopic_carried`
-/

noncomputable section

open Set
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion


/-- `1` near `0`, `0` from the distance `3 / 16` on. -/
def stemBump (x : ℝ) : ℝ := smoothTransition (16 * x + 3) * smoothTransition (3 - 16 * x)

lemma contDiff_stemBump : ContDiff ℝ ∞ stemBump :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma stemBump_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 8) : stemBump x = 1 := by
  rw [abs_le] at hx
  rw [stemBump, smoothTransition.one_of_one_le (by linarith [hx.1]),
    smoothTransition.one_of_one_le (by linarith [hx.2]), one_mul]

lemma stemBump_of_le_abs {x : ℝ} (hx : 3 / 16 ≤ |x|) : stemBump x = 0 := by
  rcases le_abs.1 hx with h | h
  · rw [stemBump, smoothTransition.zero_of_nonpos (x := 3 - 16 * x) (by linarith), mul_zero]
  · rw [stemBump, smoothTransition.zero_of_nonpos (x := 16 * x + 3) (by linarith), zero_mul]

lemma stemBump_mem (x : ℝ) : stemBump x ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

/-- The lift of everything west of `-1` by `A`. -/
def westLift (A : ℝ) : PlaneMotion :=
  shearIm (fun x => A * smoothTransition (-8 * x - 8))
    (contDiff_const.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- The shift by `2` to the east of a band of width `δ` about the row at the height `2`. -/
def rowShift (δ : ℝ) : PlaneMotion :=
  shearRe (fun y => 2 * (smoothTransition ((y - (2 - δ)) / δ) *
      smoothTransition ((2 + δ - y) / δ)))
    (contDiff_const.mul ((smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).mul
      (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))))

/-- The drop of the second axis by `y`. -/
def stemDrop (y : ℝ) : PlaneMotion :=
  shearIm (fun x => -y * stemBump x) (contDiff_const.mul contDiff_stemBump)

/-- The bundle first: lift, shift and drop. -/
def bandMotion (L yp δ : ℝ) : PlaneMotion :=
  (westLift (2 - L)).trans ((rowShift δ).trans (stemDrop yp))

/-- A bundle `R` at the height `L` west of `-1`, points `Q` below it and `S` on the axis east
of `1`, and the height `yp` of a point on the second axis. -/
structure IsBandConfig (L yp δ : ℝ) (R Q S : Set ℂ) : Prop where
  delta_mem : δ ∈ Ioc (0 : ℝ) (1 / 4)
  two_lt : 2 + δ ≤ yp
  L_lt : L < -1
  bundle : ∀ q ∈ R, q.re ∈ Icc (-3 / 2 : ℝ) (-9 / 8) ∧ q.im = L
  below : ∀ q ∈ Q, q.re ∈ Icc (-3 / 2 : ℝ) (-9 / 8) ∧ q.im ≤ L - δ
  row : ∀ q ∈ S, 1 ≤ q.re ∧ q.im = 0

/-- The points of the configuration. -/
def bandPoints (yp : ℝ) (R Q S : Set ℂ) : Set ℂ := S ∪ {⟨0, yp⟩} ∪ R ∪ Q

open Classical in
/-- The point runs on the second axis by `η`, the bundle by `ξ` and `ρ`, the points below it are
lifted by `μ`. -/
def bandTracks (L yp : ℝ) (η ρ μ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ) (q : ℂ) (z : ℝ) : ℂ :=
  if q = ⟨0, yp⟩ then ⟨0, η z⟩
  else if q.re < 0 then (if q.im = L then ⟨ξ q z, ρ z⟩ else ⟨q.re, q.im + μ z⟩)
  else q

/-- The profiles of a way of running which gives tracks. -/
structure IsBandData (L yp : ℝ) (R : Set ℂ) (η ρ μ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ) : Prop where
  contDiff_eta : ContDiff ℝ ∞ η
  contDiff_rho : ContDiff ℝ ∞ ρ
  contDiff_mu : ContDiff ℝ ∞ μ
  contDiff_xi : ∀ q ∈ R, ContDiff ℝ ∞ (ξ q)
  ends : ∀ z ∉ Ioo (0 : ℝ) 1, η z = yp ∧ ρ z = L ∧ μ z = 0 ∧ ∀ q ∈ R, ξ q z = q.re
  eta_mem : ∀ z, η z ∈ Icc 0 yp
  rho_mem : ∀ z, ρ z ∈ Icc L 2
  mu_mem : ∀ z, μ z ∈ Icc 0 (ρ z - L)
  xi_mem : ∀ q ∈ R, ∀ z, ξ q z ∈ Icc (-4 : ℝ) 4
  strictMono : ∀ q ∈ R, ∀ q' ∈ R, q.re < q'.re → ∀ z, ξ q z < ξ q' z
  on_row : ∀ q ∈ R, ∀ z, ξ q z ≠ q.re → ρ z = 2
  miss : ∀ q ∈ R, ∀ z, ξ q z = 0 → η z ≠ ρ z

variable {L yp δ : ℝ} {R Q S C : Set ℂ} {η η' ρ ρ' μ μ' : ℝ → ℝ} {ξ ξ' : ℂ → ℝ → ℝ}

lemma bandTracks_point (η ρ μ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ) (z : ℝ) :
    bandTracks L yp η ρ μ ξ ⟨0, yp⟩ z = ⟨0, η z⟩ := if_pos rfl

namespace IsBandConfig

variable (h : IsBandConfig L yp δ R Q S)

include h

lemma cases {q : ℂ} (hq : q ∈ bandPoints yp R Q S) :
    (q = ⟨0, yp⟩) ∨ (q ∈ R ∧ q ≠ ⟨0, yp⟩ ∧ q.re < 0) ∨
      (q ∈ Q ∧ q ≠ ⟨0, yp⟩ ∧ q.re < 0 ∧ q.im ≠ L) ∨ (q ∈ S ∧ q ≠ ⟨0, yp⟩ ∧ ¬q.re < 0) := by
  have h2 := h.two_lt
  have hd := h.delta_mem.1
  rcases hq with ((hq | hq) | hq) | hq
  · obtain ⟨a, b⟩ := h.row q hq
    exact .inr (.inr (.inr ⟨hq, fun e => by simp [e] at a; linarith, by linarith⟩))
  · exact .inl (mem_singleton_iff.1 hq)
  · obtain ⟨⟨-, a⟩, b⟩ := h.bundle q hq
    exact .inr (.inl ⟨hq, fun e => by simp [e] at a; linarith, by linarith⟩)
  · obtain ⟨⟨-, a⟩, b⟩ := h.below q hq
    exact .inr (.inr (.inl ⟨hq, fun e => by simp [e] at a; linarith, by linarith,
      fun e => by linarith⟩))

lemma tracks_bundle {q : ℂ} (hq : q ∈ R) (η ρ μ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ) (z : ℝ) :
    bandTracks L yp η ρ μ ξ q z = ⟨ξ q z, ρ z⟩ := by
  obtain ⟨⟨-, a⟩, b⟩ := h.bundle q hq
  rw [bandTracks, if_neg (fun e => by simp [e] at a; linarith), if_pos (by linarith), if_pos b]

lemma tracks_below {q : ℂ} (hq : q ∈ Q) (η ρ μ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ) (z : ℝ) :
    bandTracks L yp η ρ μ ξ q z = ⟨q.re, q.im + μ z⟩ := by
  obtain ⟨⟨-, a⟩, b⟩ := h.below q hq
  rw [bandTracks, if_neg (fun e => by simp [e] at a; linarith), if_pos (by linarith),
    if_neg (by linarith [h.delta_mem.1])]

lemma tracks_row {q : ℂ} (hq : q ∈ S) (η ρ μ : ℝ → ℝ) (ξ : ℂ → ℝ → ℝ) :
    bandTracks L yp η ρ μ ξ q = fun _ => q := by
  obtain ⟨a, b⟩ := h.row q hq
  funext z
  rw [bandTracks, if_neg (fun e => by simp [e] at a; linarith), if_neg (by linarith)]

/-- Such profiles give tracks in a set that holds the points and the strip between them. -/
theorem isTracks_bandTracks (hD : IsBandData L yp R η ρ μ ξ) (hS : bandPoints yp R Q S ⊆ C)
    (hC : ∀ w : ℂ, w.re ∈ Icc (-4 : ℝ) 4 → w.im ∈ Icc L yp → w ∈ C)
    (hQC : ∀ q ∈ Q, ∀ t ∈ Icc 0 (2 - L), (⟨q.re, q.im + t⟩ : ℂ) ∈ C) :
    IsTracks C (bandPoints yp R Q S) (bandTracks L yp η ρ μ ξ) where
  contDiff q hq := by
    have mk : ∀ {a b : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
        ContDiff ℝ ∞ fun z => (⟨a z, b z⟩ : ℂ) :=
      fun ha hb => Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · rw [funext (bandTracks_point η ρ μ ξ)]
      exact mk contDiff_const hD.contDiff_eta
    · rw [funext (h.tracks_bundle hR η ρ μ ξ)]
      exact mk (hD.contDiff_xi q hR) hD.contDiff_rho
    · rw [funext (h.tracks_below hQ η ρ μ ξ)]
      exact mk contDiff_const (contDiff_const.add hD.contDiff_mu)
    · rw [h.tracks_row hS']
      exact contDiff_const
  ends q hq z hz := by
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hD.ends z hz
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · rw [bandTracks_point, e₁]
    · rw [h.tracks_bundle hR, e₂, e₄ q hR]
      exact Complex.ext rfl (h.bundle q hR).2.symm
    · rw [h.tracks_below hQ, e₃, add_zero]
    · rw [h.tracks_row hS']
  mem q hq z := by
    have hp := h.two_lt
    have hd := h.delta_mem.1
    have hL := h.L_lt
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · rw [bandTracks_point]
      exact hC _ ⟨by norm_num, by norm_num⟩
        ⟨by show L ≤ η z; linarith [(hD.eta_mem z).1], (hD.eta_mem z).2⟩
    · rw [h.tracks_bundle hR]
      exact hC _ (hD.xi_mem q hR z)
        ⟨(hD.rho_mem z).1, by show ρ z ≤ yp; linarith [(hD.rho_mem z).2]⟩
    · rw [h.tracks_below hQ]
      exact hQC q hQ _ ⟨(hD.mu_mem z).1, by linarith [(hD.mu_mem z).2, (hD.rho_mem z).2]⟩
    · rw [h.tracks_row hS']
      exact hS hq
  injective := by
    have hd := h.delta_mem.1
    have pR : ∀ q ∈ R, ∀ z, (⟨0, η z⟩ : ℂ) ≠ ⟨ξ q z, ρ z⟩ := fun q hq z e => by
      rw [Complex.mk.injEq] at e
      exact hD.miss q hq z e.1.symm e.2
    have pQ : ∀ q ∈ Q, ∀ z, (⟨0, η z⟩ : ℂ) ≠ ⟨q.re, q.im + μ z⟩ := fun q hq z e => by
      rw [Complex.mk.injEq] at e
      linarith [(h.below q hq).1.2]
    have pS : ∀ q ∈ S, ∀ t : ℝ, (⟨0, t⟩ : ℂ) ≠ q := fun q hq t e => by
      have := (h.row q hq).1
      rw [← e] at this
      simp at this
      linarith
    have RQ : ∀ q ∈ R, ∀ q' ∈ Q, ∀ z, (⟨ξ q z, ρ z⟩ : ℂ) ≠ ⟨q'.re, q'.im + μ z⟩ :=
      fun q hq q' hq' z e => by
        rw [Complex.mk.injEq] at e
        linarith [(hD.mu_mem z).2, (h.below q' hq').2]
    have RS : ∀ q ∈ R, ∀ q' ∈ S, ∀ z, (⟨ξ q z, ρ z⟩ : ℂ) ≠ q' := fun q hq q' hq' z e => by
      obtain ⟨a, b⟩ := h.row q' hq'
      rw [← e] at a b
      simp at a b
      have : ξ q z = q.re := by
        by_contra hne
        linarith [hD.on_row q hq z hne]
      linarith [(h.bundle q hq).1.2]
    have QS : ∀ q ∈ Q, ∀ q' ∈ S, ∀ t : ℝ, (⟨q.re, t⟩ : ℂ) ≠ q' := fun q hq q' hq' t e => by
      have := (h.row q' hq').1
      rw [← e] at this
      simp at this
      linarith [(h.below q hq).1.2]
    intro q hq q' hq' z e
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩ <;>
      rcases h.cases hq' with rfl | ⟨hR', -⟩ | ⟨hQ', -⟩ | ⟨hS'', -⟩
    · rfl
    · rw [bandTracks_point, h.tracks_bundle hR'] at e
      exact (pR q' hR' z e).elim
    · rw [bandTracks_point, h.tracks_below hQ'] at e
      exact (pQ q' hQ' z e).elim
    · rw [bandTracks_point, h.tracks_row hS''] at e
      exact (pS q' hS'' _ e).elim
    · rw [bandTracks_point, h.tracks_bundle hR] at e
      exact (pR q hR z e.symm).elim
    · rw [h.tracks_bundle hR, h.tracks_bundle hR'] at e
      have e1 := congrArg Complex.re e
      simp at e1
      rcases lt_trichotomy q.re q'.re with hlt | heq | hgt
      · exact absurd e1 (hD.strictMono q hR q' hR' hlt z).ne
      · exact Complex.ext heq ((h.bundle q hR).2.trans (h.bundle q' hR').2.symm)
      · exact absurd e1.symm (hD.strictMono q' hR' q hR hgt z).ne
    · rw [h.tracks_bundle hR, h.tracks_below hQ'] at e
      exact (RQ q hR q' hQ' z e).elim
    · rw [h.tracks_bundle hR, h.tracks_row hS''] at e
      exact (RS q hR q' hS'' z e).elim
    · rw [bandTracks_point, h.tracks_below hQ] at e
      exact (pQ q hQ z e.symm).elim
    · rw [h.tracks_below hQ, h.tracks_bundle hR'] at e
      exact (RQ q' hR' q hQ z e.symm).elim
    · rw [h.tracks_below hQ, h.tracks_below hQ', Complex.mk.injEq] at e
      exact Complex.ext e.1 (by linarith [e.2])
    · rw [h.tracks_below hQ, h.tracks_row hS''] at e
      exact (QS q hQ q' hS'' _ e).elim
    · rw [bandTracks_point, h.tracks_row hS'] at e
      exact (pS q hS' _ e.symm).elim
    · rw [h.tracks_bundle hR', h.tracks_row hS'] at e
      exact (RS q' hR' q hS' z e.symm).elim
    · rw [h.tracks_below hQ', h.tracks_row hS'] at e
      exact (QS q' hQ' q hS' _ e.symm).elim
    · rw [h.tracks_row hS', h.tracks_row hS''] at e
      exact e

/-- Data that interpolate linearly through data give a homotopy of the carried tracks. -/
theorem homotopic_carried_line
    (hS : bandPoints yp R Q S ⊆ C)
    (hC : ∀ w : ℂ, w.re ∈ Icc (-4 : ℝ) 4 → w.im ∈ Icc L yp → w ∈ C)
    (hQC : ∀ q ∈ Q, ∀ t ∈ Icc 0 (2 - L), (⟨q.re, q.im + t⟩ : ℂ) ∈ C)
    {G : PlaneMotion} (hG : G.SupportedIn C)
    (hG1 : ∀ w : ℂ, w = 0 ∨ w.im = 2 ∨ w.re ≤ -1 → G.toFun 1 w = w)
    (hGS : ∀ q ∈ S, G.toFun 1 q = q)
    (hD : ∀ s ∈ Icc (0 : ℝ) 1, IsBandData L yp R (fun z => (1 - s) * η z + s * η' z)
      (fun z => (1 - s) * ρ z + s * ρ' z) (fun z => (1 - s) * μ z + s * μ' z)
      (fun q z => (1 - s) * ξ q z + s * ξ' q z))
    (hwait : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), (η z = 0 ∧ η' z = 0) ∧ (ρ z = 2 ∧ ρ' z = 2) ∧
      (μ z = μ (1 / 2) ∧ μ' z = μ' (1 / 2)) ∧
      ∀ q ∈ R, ξ q z = ξ q (1 / 2) ∧ ξ' q z = ξ' q (1 / 2)) :
    Homotopic C (bandPoints yp R Q S) (carried (bandTracks L yp η ρ μ ξ) G.tracks)
      (carried (bandTracks L yp η' ρ' μ' ξ') G.tracks) := by
  set Γ : ℝ → ℂ → ℝ → ℂ := fun s => bandTracks L yp (fun z => (1 - s) * η z + s * η' z)
    (fun z => (1 - s) * ρ z + s * ρ' z) (fun z => (1 - s) * μ z + s * μ' z)
    (fun q z => (1 - s) * ξ q z + s * ξ' q z)
  have h₀ := hD 0 (by simp)
  have h₁ := hD 1 (by simp)
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at h₀ h₁
  have hη0 := h₀.contDiff_eta
  have hη1 := h₁.contDiff_eta
  have hsm : ∀ q ∈ bandPoints yp R Q S, ContDiff ℝ ∞ fun x : ℝ × ℝ => Γ x.1 q x.2 := by
    have mk : ∀ {a b : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
        ContDiff ℝ ∞ fun x => (⟨a x, b x⟩ : ℂ) :=
      fun ha hb => Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
    have lin : ∀ {a b : ℝ → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
        ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) * a x.2 + x.1 * b x.2 := fun ha hb =>
      ((contDiff_const.sub contDiff_fst).mul (ha.comp contDiff_snd)).add
        (contDiff_fst.mul (hb.comp contDiff_snd))
    intro q hq
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · simp only [Γ, bandTracks_point]
      exact mk contDiff_const (lin hη0 hη1)
    · simp only [Γ, h.tracks_bundle hR]
      exact mk (lin (h₀.contDiff_xi q hR) (h₁.contDiff_xi q hR))
        (lin h₀.contDiff_rho h₁.contDiff_rho)
    · simp only [Γ, h.tracks_below hQ]
      exact mk contDiff_const (contDiff_const.add (lin h₀.contDiff_mu h₁.contDiff_mu))
    · simp only [Γ, h.tracks_row hS']
      exact contDiff_const
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, IsTracks C (bandPoints yp R Q S) (Γ s) := fun s hs =>
    h.isTracks_bandTracks (hD s hs) hS hC hQC
  have hw : ∀ s, ∀ q ∈ bandPoints yp R Q S, ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3),
      Γ s q z = Γ s q (1 / 2) := fun s q hq z hz => by
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, d⟩ := hwait z hz
    obtain ⟨⟨e, e'⟩, ⟨f, f'⟩, -⟩ := hwait (1 / 2) ⟨by norm_num, by norm_num⟩
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · simp only [Γ, bandTracks_point, a, a', e, e']
    · simp only [Γ, h.tracks_bundle hR, b, b', f, f', (d q hR).1, (d q hR).2]
    · simp only [Γ, h.tracks_below hQ, c, c']
    · simp only [Γ, h.tracks_row hS']
  have hG' : ∀ s ∈ Icc (0 : ℝ) 1, IsTracks C
      ((fun q => Γ s q (1 / 2)) '' bandPoints yp R Q S) G.tracks := fun s hs => by
    refine isTracks_tracks hG (image_subset_iff.2 fun q hq => (hσ s hs).mem q hq _) ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨e, e'⟩, ⟨f, f'⟩, -⟩ := hwait (1 / 2) ⟨by norm_num, by norm_num⟩
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · refine hG1 _ (.inl ?_)
      simp only [Γ, bandTracks_point, e, e']
      apply Complex.ext <;> simp
    · refine hG1 _ (.inr (.inl ?_))
      simp only [Γ, h.tracks_bundle hR, f, f']
      ring
    · refine hG1 _ (.inr (.inr ?_))
      simp only [Γ, h.tracks_below hQ]
      linarith [(h.below q hQ).1.2]
    · simp only [Γ, h.tracks_row hS']
      exact hGS q hS'
  refine .single (IsHomotopyStep.of_family (Γ := fun s => carried (Γ s) G.tracks) (fun q hq => ?_)
    (fun s hs => (hσ s hs).carried (hw s) (hG' s hs)) (fun q _ => ?_) fun q _ => ?_)
  · have hmid : ContDiff ℝ ∞ fun x : ℝ × ℝ => Γ x.1 q (1 / 2) :=
      (hsm q hq).comp (f := fun x : ℝ × ℝ => (x.1, (1 / 2 : ℝ)))
        (contDiff_fst.prodMk contDiff_const)
    exact (hsm q hq).add ((G.contDiff_toFun_comp le_rfl
      ((contDiff_const.mul contDiff_snd).sub contDiff_const) hmid).sub hmid)
  · simp [Γ]
  · simp [Γ]

lemma band_at_two : smoothTransition (((2 : ℝ) - (2 - δ)) / δ) *
    smoothTransition ((2 + δ - 2) / δ) = 1 := by
  have := h.delta_mem.1
  rw [sub_sub_cancel, add_sub_cancel_left, div_self this.ne', smoothTransition.one, one_mul]

lemma band_eq_zero {y : ℝ} (hy : y ≤ 2 - δ ∨ 2 + δ ≤ y) :
    smoothTransition ((y - (2 - δ)) / δ) * smoothTransition ((2 + δ - y) / δ) = 0 := by
  have := h.delta_mem.1
  rcases hy with hy | hy
  · rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) this.le),
      zero_mul]
  · rw [smoothTransition.zero_of_nonpos (x := (2 + δ - y) / δ)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) this.le), mul_zero]

/-- The shears applied to a point of the configuration. -/
theorem bandMotion_toFun {q : ℂ} (hq : q ∈ bandPoints yp R Q S) (a : ℝ) :
    (bandMotion L yp δ).toFun a q =
      bandTracks L yp (fun a => yp * (1 - smoothTransition (4 * a - 3)))
      (fun a => L + (2 - L) * smoothTransition (2 * a))
      (fun a => (2 - L) * smoothTransition (2 * a))
      (fun q a => q.re + 2 * smoothTransition (4 * a - 2)) q a := by
  have hd := h.delta_mem
  have hp := h.two_lt
  have hL := h.L_lt
  have hk : smoothTransition (4 * a - 2) ≠ 0 → smoothTransition (2 * a) = 1 := fun hne =>
    smoothTransition.one_of_one_le (by
      by_contra hc
      exact hne (smoothTransition.zero_of_nonpos (by linarith)))
  have hv : smoothTransition (4 * a - 3) ≠ 0 → smoothTransition (4 * a - 2) = 1 := fun hne =>
    smoothTransition.one_of_one_le (by
      by_contra hc
      exact hne (smoothTransition.zero_of_nonpos (by linarith)))
  have key : ∀ x y, (bandMotion L yp δ).toFun a ⟨x, y⟩ =
      (let y' := y + smoothTransition (2 * a) * ((2 - L) * smoothTransition (-8 * x - 8))
      let x' := x + smoothTransition (4 * a - 2) * (2 * (smoothTransition ((y' - (2 - δ)) / δ) *
        smoothTransition ((2 + δ - y') / δ)))
      ⟨x', y' + smoothTransition (4 * a - 3) * (-yp * stemBump x')⟩) := fun x y => by
    simp only [bandMotion, westLift, rowShift, stemDrop, trans_toFun, shearIm_toFun_mk,
      shearRe_toFun_mk]
    rw [show 2 * (2 * a - 1) = 4 * a - 2 by ring, show 4 * a - 2 - 1 = 4 * a - 3 by ring]
  rw [← Complex.eta q, key, Complex.eta]
  rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
  · rw [bandTracks_point]
    dsimp only
    simp only [mul_zero, zero_sub, zero_add]
    simp only [smoothTransition.zero_of_nonpos (show (-8 : ℝ) ≤ 0 by norm_num), mul_zero,
      add_zero, h.band_eq_zero (.inr hp), stemBump_of_abs_le (show |(0 : ℝ)| ≤ 1 / 8 by norm_num)]
    apply Complex.ext <;> simp
    ring
  · obtain ⟨⟨a₁, a₂⟩, b⟩ := h.bundle q hR
    rw [h.tracks_bundle hR]
    simp only [smoothTransition.one_of_one_le (show 1 ≤ -8 * q.re - 8 by linarith), mul_one, b]
    have hband : smoothTransition (4 * a - 2) *
        (2 * (smoothTransition ((L + smoothTransition (2 * a) * (2 - L) - (2 - δ)) / δ) *
          smoothTransition ((2 + δ - (L + smoothTransition (2 * a) * (2 - L))) / δ))) =
        2 * smoothTransition (4 * a - 2) := by
      by_cases hu : smoothTransition (4 * a - 2) = 0
      · simp [hu]
      · rw [hk hu, one_mul, add_sub_cancel, h.band_at_two]
        ring
    have hdrop : smoothTransition (4 * a - 3) *
        (-yp * stemBump (q.re + 2 * smoothTransition (4 * a - 2))) = 0 := by
      by_cases hu : smoothTransition (4 * a - 3) = 0
      · simp [hu]
      · rw [hv hu, stemBump_of_le_abs (le_abs.2 (.inl (by linarith)))]
        ring
    rw [hband, hdrop, add_zero, mul_comm (2 - L)]
  · obtain ⟨⟨-, a₂⟩, b⟩ := h.below q hQ
    rw [h.tracks_below hQ]
    have hy : q.im + smoothTransition (2 * a) * (2 - L) ≤ 2 - δ := by
      nlinarith [smoothTransition.le_one (2 * a)]
    simp only [smoothTransition.one_of_one_le (show 1 ≤ -8 * q.re - 8 by linarith), mul_one,
      h.band_eq_zero (.inl hy), mul_zero, add_zero,
      stemBump_of_le_abs (x := q.re) (le_abs.2 (.inr (by linarith)))]
    rw [mul_comm (2 - L)]
  · obtain ⟨a₁, b⟩ := h.row q hS'
    rw [h.tracks_row hS']
    simp only [smoothTransition.zero_of_nonpos (show -8 * q.re - 8 ≤ 0 by linarith), mul_zero,
      add_zero, h.band_eq_zero (.inl (by linarith [hd.2] : q.im ≤ 2 - δ)),
      stemBump_of_le_abs (x := q.re) (le_abs.2 (.inl (by linarith)))]

/-- Any way in which the bundle passes first is homotopic, with a motion carried along, to that
motion seen backwards through the shears. -/
theorem homotopic_carried (hS : bandPoints yp R Q S ⊆ C)
    (hC : ∀ w : ℂ, w.re ∈ Icc (-4 : ℝ) 4 → w.im ∈ Icc L yp → w ∈ C)
    (hQC : ∀ q ∈ Q, ∀ t ∈ Icc 0 (2 - L), (⟨q.re, q.im + t⟩ : ℂ) ∈ C)
    {G : PlaneMotion} (hG : G.SupportedIn C)
    (hG1 : ∀ w : ℂ, w = 0 ∨ w.im = 2 ∨ w.re ≤ -1 → G.toFun 1 w = w)
    (hGS : ∀ q ∈ S, G.toFun 1 q = q)
    (hmem : ∀ q ∈ bandPoints yp R Q S, ∀ u v, (bandMotion L yp δ).toFun u
      ((bandMotion L yp δ).invFun 1 (G.toFun v ((bandMotion L yp δ).toFun 1 q))) ∈ C)
    (hD : IsBandData L yp R η ρ (fun _ => 0) ξ)
    (hpass : ∀ q ∈ R, ∀ z, η z ≤ 2 → ρ z = 2 ∧ 0 < ξ q z)
    (hwait : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), η z = 0 ∧ ρ z = 2 ∧
      ∀ q ∈ R, ξ q z = ξ q (1 / 2)) :
    Homotopic C (bandPoints yp R Q S) (carried (bandTracks L yp η ρ (fun _ => 0) ξ) G.tracks)
      (G.changeCoordinates (bandMotion L yp δ).symm).tracks := by
  have hd := h.delta_mem
  have hp := h.two_lt
  have hL := h.L_lt
  set α : ℝ → ℝ := fun z => smoothTransition (3 * z) * smoothTransition (3 - 3 * z)
  have hα : ContDiff ℝ ∞ α := (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hα₀ : ∀ z ∉ Ioo (0 : ℝ) 1, α z = 0 := fun z hz => by
    rcases not_and_or.1 hz with hz | hz <;> rw [not_lt] at hz
    · simp [α, smoothTransition.zero_of_nonpos (show 3 * z ≤ 0 by linarith)]
    · simp [α, smoothTransition.zero_of_nonpos (show 3 - 3 * z ≤ 0 by linarith)]
  have hα₁ : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), α z = 1 := fun z hz => by
    simp [α, smoothTransition.one_of_one_le (show 1 ≤ 3 * z by linarith [hz.1]),
      smoothTransition.one_of_one_le (show 1 ≤ 3 - 3 * z by linarith [hz.2])]
  set k : ℝ → ℝ := fun z => smoothTransition (2 * α z) with hkdef
  set u : ℝ → ℝ := fun z => smoothTransition (4 * α z - 2) with hudef
  set v : ℝ → ℝ := fun z => smoothTransition (4 * α z - 3) with hvdef
  have hks : ContDiff ℝ ∞ k := smoothTransition.contDiff.comp (contDiff_const.mul hα)
  have hus : ContDiff ℝ ∞ u :=
    smoothTransition.contDiff.comp ((contDiff_const.mul hα).sub contDiff_const)
  have hvs : ContDiff ℝ ∞ v :=
    smoothTransition.contDiff.comp ((contDiff_const.mul hα).sub contDiff_const)
  have k01 : ∀ z, k z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have u01 : ∀ z, u z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have v01 : ∀ z, v z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  have hout : ∀ z ∉ Ioo (0 : ℝ) 1, k z = 0 ∧ u z = 0 ∧ v z = 0 := fun z hz => by
    simp [k, u, v, hα₀ z hz, smoothTransition.zero_of_nonpos]
  have hin : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), k z = 1 ∧ u z = 1 ∧ v z = 1 := fun z hz => by
    simp only [k, u, v, hα₁ z hz]
    exact ⟨smoothTransition.one_of_one_le (by norm_num),
      smoothTransition.one_of_one_le (by norm_num), smoothTransition.one_of_one_le (by norm_num)⟩
  have huk : ∀ z, u z ≠ 0 → k z = 1 := fun z hne => smoothTransition.one_of_one_le (by
    by_contra hc
    exact hne (smoothTransition.zero_of_nonpos (by linarith)))
  have hvu : ∀ z, v z ≠ 0 → u z = 1 := fun z hne => smoothTransition.one_of_one_le (by
    by_contra hc
    exact hne (smoothTransition.zero_of_nonpos (by linarith)))
  -- the further profiles
  set ρ₁ : ℝ → ℝ := fun z => ρ z + (2 - ρ z) * k z with hρ₁
  set ξ₁ : ℂ → ℝ → ℝ := fun q z => ξ q z + (q.re + 2 - ξ q z) * u z with hξ₁
  set ρ₂ : ℝ → ℝ := fun z => L + (2 - L) * k z with hρ₂
  set ξ₂ : ℂ → ℝ → ℝ := fun q z => q.re + 2 * u z with hξ₂
  set η₂ : ℝ → ℝ := fun z => yp * (1 - v z) with hη₂
  set μ₂ : ℝ → ℝ := fun z => (2 - L) * k z with hμ₂
  have hre : ∀ q ∈ R, q.re ∈ Icc (-3 / 2 : ℝ) (-9 / 8) := fun q hq => (h.bundle q hq).1
  have pos₁ : ∀ q ∈ R, ∀ z, η z ≤ 2 → 0 < ξ₁ q z := fun q hq z hz => by
    have := (hpass q hq z hz).2
    obtain ⟨a, b⟩ := u01 z
    have := (hre q hq).1
    simp only [hξ₁]
    rcases b.lt_or_eq with hb | hb
    · nlinarith [mul_nonneg a (show (0 : ℝ) ≤ q.re + 2 by linarith)]
    · rw [hb]
      linarith
  have row₁ : ∀ q ∈ R, ∀ z, ξ₁ q z ≠ q.re → ρ₁ z = 2 := fun q hq z hne => by
    by_cases hu : u z = 0
    · simp only [hξ₁, hu, mul_zero, add_zero] at hne
      simp [hρ₁, hD.on_row q hq z hne]
    · simp [hρ₁, huk z hu]
  have late : ∀ q ∈ R, ∀ z, η₂ z ≤ 2 → k z = 1 ∧ u z = 1 ∧ 0 < q.re + 2 := fun q hq z hz => by
    have hv0 : v z ≠ 0 := fun e => by
      simp only [hη₂, e, sub_zero, mul_one] at hz
      linarith [hd.1]
    exact ⟨huk z (by rw [hvu z hv0]; exact one_ne_zero), hvu z hv0, by linarith [(hre q hq).1]⟩
  -- when the point is down the bundle is on the row and east of it
  have miss : ∀ {η' ρ' : ℝ → ℝ} {ξ' : ℂ → ℝ → ℝ}, (∀ z, ρ' z ≤ 2) →
      (∀ q ∈ R, ∀ z, η' z ≤ 2 → 0 < ξ' q z) → ∀ q ∈ R, ∀ z, ξ' q z = 0 → η' z ≠ ρ' z :=
    fun hle hpos q hq z e eq => by
      linarith [hpos q hq z (eq ▸ hle z)]
  have hwait₁ : ∀ z ∈ Icc (1 / 3 : ℝ) (2 / 3), ρ₁ z = 2 ∧ η₂ z = 0 ∧ μ₂ z = 2 - L ∧ ρ₂ z = 2 ∧
      ∀ q, ξ₁ q z = q.re + 2 ∧ ξ₂ q z = q.re + 2 := fun z hz => by
    obtain ⟨a, b, c⟩ := hin z hz
    simp [hρ₁, hη₂, hμ₂, hρ₂, hξ₁, hξ₂, a, b, c]
  have hhalf := hwait₁ (1 / 2) ⟨by norm_num, by norm_num⟩
  have data : ∀ {η' ρ' μ' : ℝ → ℝ} {ξ' : ℂ → ℝ → ℝ}, ContDiff ℝ ∞ η' → ContDiff ℝ ∞ ρ' →
      ContDiff ℝ ∞ μ' → (∀ q ∈ R, ContDiff ℝ ∞ (ξ' q)) →
      (∀ z ∉ Ioo (0 : ℝ) 1, η' z = yp ∧ ρ' z = L ∧ μ' z = 0 ∧ ∀ q ∈ R, ξ' q z = q.re) →
      (∀ z, η' z ∈ Icc 0 yp) → (∀ z, ρ' z ∈ Icc L 2) → (∀ z, μ' z ∈ Icc 0 (ρ' z - L)) →
      (∀ q ∈ R, ∀ z, ξ' q z ∈ Icc (-4 : ℝ) 4) →
      (∀ q ∈ R, ∀ q' ∈ R, q.re < q'.re → ∀ z, ξ' q z < ξ' q' z) →
      (∀ q ∈ R, ∀ z, ξ' q z ≠ q.re → ρ' z = 2) → (∀ q ∈ R, ∀ z, η' z ≤ 2 → 0 < ξ' q z) →
      IsBandData L yp R η' ρ' μ' ξ' :=
    fun a b c d e f g i j k' l m =>
      ⟨a, b, c, d, e, f, g, i, j, k', l, miss (fun z => (g z).2) m⟩
  have hρ₁m : ∀ z, ρ₁ z ∈ Icc L 2 := fun z => by
    obtain ⟨a, b⟩ := hD.rho_mem z
    obtain ⟨c, e⟩ := k01 z
    simp only [hρ₁, mem_Icc]
    constructor <;> nlinarith [mul_nonneg c (sub_nonneg.2 b)]
  have hρ₂m : ∀ z, ρ₂ z ∈ Icc L 2 := fun z => by
    obtain ⟨c, e⟩ := k01 z
    simp only [hρ₂, mem_Icc]
    constructor <;> nlinarith
  have hξ₁s : ∀ q ∈ R, ContDiff ℝ ∞ (ξ₁ q) := fun q hq =>
    (hD.contDiff_xi q hq).add ((contDiff_const.sub (hD.contDiff_xi q hq)).mul hus)
  have hξ₁m : ∀ q ∈ R, ∀ z, ξ₁ q z ∈ Icc (-4 : ℝ) 4 := fun q hq z => by
    obtain ⟨a, b⟩ := hD.xi_mem q hq z
    obtain ⟨c, e⟩ := u01 z
    obtain ⟨i, j⟩ := hre q hq
    simp only [hξ₁, mem_Icc]
    constructor <;>
      nlinarith [mul_le_mul_of_nonneg_left (show q.re + 2 ≤ 4 by linarith) c,
        mul_le_mul_of_nonneg_left (show -4 ≤ q.re + 2 by linarith) c,
        mul_le_mul_of_nonneg_left a (sub_nonneg.2 e),
        mul_le_mul_of_nonneg_left b (sub_nonneg.2 e)]
  have hξ₁i : ∀ q ∈ R, ∀ q' ∈ R, q.re < q'.re → ∀ z, ξ₁ q z < ξ₁ q' z :=
    fun q hq q' hq' hlt z => by
      obtain ⟨c, e⟩ := u01 z
      have := hD.strictMono q hq q' hq' hlt z
      simp only [hξ₁]
      rcases e.lt_or_eq with e | e
      · nlinarith [mul_pos (sub_pos.2 e) (sub_pos.2 this)]
      · rw [e]
        linarith
  have hξ₂m : ∀ q ∈ R, ∀ z, ξ₂ q z ∈ Icc (-4 : ℝ) 4 := fun q hq z => by
    obtain ⟨c, e⟩ := u01 z
    obtain ⟨i, j⟩ := hre q hq
    simp only [hξ₂, mem_Icc]
    constructor <;> linarith
  have hη₂m : ∀ z, η₂ z ∈ Icc 0 yp := fun z => by
    obtain ⟨c, e⟩ := v01 z
    simp only [hη₂, mem_Icc]
    constructor <;> nlinarith [hd.1]
  have hmix : ∀ {a b lo hi s : ℝ}, s ∈ Icc (0 : ℝ) 1 → a ∈ Icc lo hi → b ∈ Icc lo hi →
      (1 - s) * a + s * b ∈ Icc lo hi := fun hs ha hb =>
    (convex_Icc _ _) ha hb (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel _ _)
  have lin : ∀ {a b : ℝ → ℝ} (s : ℝ), ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      ContDiff ℝ ∞ fun z => (1 - s) * a z + s * b z := fun s ha hb =>
    (contDiff_const.mul ha).add (contDiff_const.mul hb)
  have hρ₁s : ContDiff ℝ ∞ ρ₁ := hD.contDiff_rho.add ((contDiff_const.sub hD.contDiff_rho).mul hks)
  have hρ₂s : ContDiff ℝ ∞ ρ₂ := contDiff_const.add (contDiff_const.mul hks)
  have hμ₂s : ContDiff ℝ ∞ μ₂ := contDiff_const.mul hks
  have hξ₂s : ∀ q, ContDiff ℝ ∞ (ξ₂ q) := fun q => contDiff_const.add (contDiff_const.mul hus)
  have hη₂s : ContDiff ℝ ∞ η₂ := contDiff_const.mul (contDiff_const.sub hvs)
  have zero_mem : ∀ {ρ' : ℝ → ℝ}, (∀ z, ρ' z ∈ Icc L 2) → ∀ s : ℝ, ∀ z,
      (1 - s) * 0 + s * 0 ∈ Icc 0 (ρ' z - L) := fun hm s z => by
    simp [(hm z).1]
  have step := fun {η η' ρ ρ' μ μ' : ℝ → ℝ} {ξ ξ' : ℂ → ℝ → ℝ} hline hw =>
    h.homotopic_carried_line (η := η) (η' := η') (ρ := ρ) (ρ' := ρ') (μ := μ) (μ' := μ') (ξ := ξ)
      (ξ' := ξ') hS hC hQC hG hG1 hGS hline hw
  refine ((((step (η' := η) (ρ' := ρ₁) (μ' := fun _ => 0) (ξ' := ξ) ?_ ?_).trans
    (step (η' := η) (ρ' := ρ₁) (μ' := fun _ => 0) (ξ' := ξ₁) ?_ ?_)).trans
    (step (η' := η₂) (ρ' := ρ₁) (μ' := fun _ => 0) (ξ' := ξ₁) ?_ ?_)).trans
    ((step (η' := η₂) (ρ' := ρ₁) (μ' := fun _ => 0) (ξ' := ξ₂) ?_ ?_).trans
    ((step (η' := η₂) (ρ' := ρ₂) (μ' := fun _ => 0) (ξ' := ξ₂) ?_ ?_).trans
    (step (η' := η₂) (ρ' := ρ₂) (μ' := μ₂) (ξ' := ξ₂) ?_ ?_)))).trans ?_
  -- the bundle up
  · intro s hs
    refine data (lin s hD.contDiff_eta hD.contDiff_eta) (lin s hD.contDiff_rho hρ₁s)
      (lin s contDiff_const contDiff_const) (fun q hq => lin s (hD.contDiff_xi q hq)
        (hD.contDiff_xi q hq)) (fun z hz => ?_) (fun z => hmix hs (hD.eta_mem z) (hD.eta_mem z))
      (fun z => hmix hs (hD.rho_mem z) (hρ₁m z))
      (zero_mem (fun z => hmix hs (hD.rho_mem z) (hρ₁m z)) s)
      (fun q hq z => hmix hs (hD.xi_mem q hq z) (hD.xi_mem q hq z))
      (fun q hq q' hq' hlt z => by linarith [hD.strictMono q hq q' hq' hlt z])
      (fun q hq z hne => ?_) fun q hq z hz => ?_
    · obtain ⟨a, b, -, d⟩ := hD.ends z hz
      obtain ⟨e, -, -⟩ := hout z hz
      refine ⟨by rw [a]; ring, by simp [hρ₁, b, e]; ring, by ring, fun q hq => ?_⟩
      rw [d q hq]; ring
    · have : ρ z = 2 := hD.on_row q hq z fun e => hne (by rw [e]; ring)
      simp [hρ₁, this]; ring
    · linarith [(hpass q hq z (by linarith)).2]
  · intro z hz
    obtain ⟨a, b, c⟩ := hwait z hz
    obtain ⟨d, -⟩ := hwait₁ z hz
    exact ⟨⟨a, a⟩, ⟨b, d⟩, ⟨rfl, rfl⟩, fun q hq => ⟨c q hq, c q hq⟩⟩
  -- the bundle along the row
  · intro s hs
    refine data (lin s hD.contDiff_eta hD.contDiff_eta) (lin s hρ₁s hρ₁s)
      (lin s contDiff_const contDiff_const) (fun q hq => lin s (hD.contDiff_xi q hq) (hξ₁s q hq))
      (fun z hz => ?_) (fun z => hmix hs (hD.eta_mem z) (hD.eta_mem z))
      (fun z => hmix hs (hρ₁m z) (hρ₁m z)) (zero_mem (fun z => hmix hs (hρ₁m z) (hρ₁m z)) s)
      (fun q hq z => hmix hs (hD.xi_mem q hq z) (hξ₁m q hq z))
      (fun q hq q' hq' hlt z => ?_) (fun q hq z hne => ?_) fun q hq z hz => ?_
    · obtain ⟨a, b, -, d⟩ := hD.ends z hz
      obtain ⟨e, e', -⟩ := hout z hz
      refine ⟨by rw [a]; ring, by simp [hρ₁, b, e]; ring, by ring, fun q hq => ?_⟩
      simp [hξ₁, d q hq, e']; ring
    · have h1 := hD.strictMono q hq q' hq' hlt z
      have h2 := hξ₁i q hq q' hq' hlt z
      rcases hs.1.lt_or_eq with h0 | h0
      · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h1).le]
      · subst h0; linarith
    · rw [show (1 - s) * ρ₁ z + s * ρ₁ z = ρ₁ z by ring]
      by_cases h1 : ξ₁ q z = q.re
      · have h0 : ξ q z ≠ q.re := fun e => hne (by rw [h1, e]; ring)
        simp [hρ₁, hD.on_row q hq z h0]
      · exact row₁ q hq z h1
    · have h1 := (hpass q hq z (by linarith)).2
      have h2 := pos₁ q hq z (by linarith)
      rcases hs.1.lt_or_eq with h0 | h0
      · nlinarith [mul_pos h0 h2, mul_nonneg (sub_nonneg.2 hs.2) h1.le]
      · subst h0; linarith
  · intro z hz
    obtain ⟨a, b, c⟩ := hwait z hz
    obtain ⟨d, -, -, -, e⟩ := hwait₁ z hz
    exact ⟨⟨a, a⟩, ⟨d, d⟩, ⟨rfl, rfl⟩,
      fun q hq => ⟨c q hq, (e q).1.trans (hhalf.2.2.2.2 q).1.symm⟩⟩
  -- the point later
  · intro s hs
    refine data (lin s hD.contDiff_eta hη₂s) (lin s hρ₁s hρ₁s)
      (lin s contDiff_const contDiff_const) (fun q hq => lin s (hξ₁s q hq) (hξ₁s q hq))
      (fun z hz => ?_) (fun z => hmix hs (hD.eta_mem z) (hη₂m z))
      (fun z => hmix hs (hρ₁m z) (hρ₁m z)) (zero_mem (fun z => hmix hs (hρ₁m z) (hρ₁m z)) s)
      (fun q hq z => hmix hs (hξ₁m q hq z) (hξ₁m q hq z))
      (fun q hq q' hq' hlt z => by linarith [hξ₁i q hq q' hq' hlt z]) (fun q hq z hne => ?_)
      fun q hq z hz => ?_
    · obtain ⟨a, b, -, d⟩ := hD.ends z hz
      obtain ⟨e, e', e''⟩ := hout z hz
      refine ⟨by simp [hη₂, a, e'']; ring, by simp [hρ₁, b, e]; ring, by ring, fun q hq => ?_⟩
      simp [hξ₁, d q hq, e']; ring
    · rw [show (1 - s) * ρ₁ z + s * ρ₁ z = ρ₁ z by ring]
      exact row₁ q hq z fun e => hne (by rw [e]; ring)
    · rw [show (1 - s) * ξ₁ q z + s * ξ₁ q z = ξ₁ q z by ring]
      by_cases h0 : η z ≤ 2
      · exact pos₁ q hq z h0
      · have h1 : η₂ z ≤ 2 := by
          by_contra h1
          rw [not_le] at h0 h1
          rcases hs.1.lt_or_eq with h2 | h2
          · nlinarith [mul_pos h2 (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h0).le]
          · subst h2; linarith
        obtain ⟨-, b, c⟩ := late q hq z h1
        simp [hξ₁, b]
        linarith
  · intro z hz
    obtain ⟨a, -, -⟩ := hwait z hz
    obtain ⟨d, d', -, -, e⟩ := hwait₁ z hz
    exact ⟨⟨a, d'⟩, ⟨d, d⟩, ⟨rfl, rfl⟩, fun q _ =>
      ⟨(e q).1.trans (hhalf.2.2.2.2 q).1.symm, (e q).1.trans (hhalf.2.2.2.2 q).1.symm⟩⟩
  -- the standard way along the row
  · intro s hs
    refine data (lin s hη₂s hη₂s) (lin s hρ₁s hρ₁s)
      (lin s contDiff_const contDiff_const) (fun q hq => lin s (hξ₁s q hq) (hξ₂s q))
      (fun z hz => ?_) (fun z => hmix hs (hη₂m z) (hη₂m z))
      (fun z => hmix hs (hρ₁m z) (hρ₁m z)) (zero_mem (fun z => hmix hs (hρ₁m z) (hρ₁m z)) s)
      (fun q hq z => hmix hs (hξ₁m q hq z) (hξ₂m q hq z))
      (fun q hq q' hq' hlt z => ?_) (fun q hq z hne => ?_) fun q hq z hz => ?_
    · obtain ⟨a, b, -, d⟩ := hD.ends z hz
      obtain ⟨e, e', e''⟩ := hout z hz
      refine ⟨by simp [hη₂, e'']; ring, by simp [hρ₁, b, e]; ring, by ring, fun q hq => ?_⟩
      simp [hξ₁, hξ₂, d q hq, e']; ring
    · have h1 := hξ₁i q hq q' hq' hlt z
      have h2 : ξ₂ q z < ξ₂ q' z := by simp [hξ₂, hlt]
      rcases hs.1.lt_or_eq with h0 | h0
      · nlinarith [mul_pos h0 (sub_pos.2 h2), mul_nonneg (sub_nonneg.2 hs.2) (sub_pos.2 h1).le]
      · subst h0; linarith
    · rw [show (1 - s) * ρ₁ z + s * ρ₁ z = ρ₁ z by ring]
      by_cases h1 : ξ₁ q z = q.re
      · by_cases hu : u z = 0
        · exact absurd (by simp [hξ₂, hu, h1]; ring) hne
        · simp [hρ₁, huk z hu]
      · exact row₁ q hq z h1
    · obtain ⟨-, b, c⟩ := late q hq z (by linarith)
      simp [hξ₁, hξ₂, b]
      linarith
  · intro z hz
    obtain ⟨d, d', -, -, e⟩ := hwait₁ z hz
    exact ⟨⟨d', d'⟩, ⟨d, d⟩, ⟨rfl, rfl⟩, fun q _ =>
      ⟨(e q).1.trans (hhalf.2.2.2.2 q).1.symm, (e q).2.trans (hhalf.2.2.2.2 q).2.symm⟩⟩
  -- the standard way up
  · intro s hs
    refine data (lin s hη₂s hη₂s) (lin s hρ₁s hρ₂s)
      (lin s contDiff_const contDiff_const) (fun q _ => lin s (hξ₂s q) (hξ₂s q))
      (fun z hz => ?_) (fun z => hmix hs (hη₂m z) (hη₂m z))
      (fun z => hmix hs (hρ₁m z) (hρ₂m z)) (zero_mem (fun z => hmix hs (hρ₁m z) (hρ₂m z)) s)
      (fun q hq z => hmix hs (hξ₂m q hq z) (hξ₂m q hq z))
      (fun q hq q' hq' hlt z => by simp [hξ₂]; linarith) (fun q hq z hne => ?_) fun q hq z hz => ?_
    · obtain ⟨a, b, -, d⟩ := hD.ends z hz
      obtain ⟨e, e', e''⟩ := hout z hz
      refine ⟨by simp [hη₂, e'']; ring, by simp [hρ₁, hρ₂, b, e]; ring, by ring, fun q hq => ?_⟩
      simp [hξ₂, e']; ring
    · have hu : u z ≠ 0 := fun e => hne (by simp [hξ₂, e]; ring)
      simp [hρ₁, hρ₂, huk z hu]
      ring
    · obtain ⟨-, b, c⟩ := late q hq z (by linarith)
      simp [hξ₂, b]
      linarith
  · intro z hz
    obtain ⟨d, d', -, g, e⟩ := hwait₁ z hz
    exact ⟨⟨d', d'⟩, ⟨d, g⟩, ⟨rfl, rfl⟩, fun q _ =>
      ⟨(e q).2.trans (hhalf.2.2.2.2 q).2.symm, (e q).2.trans (hhalf.2.2.2.2 q).2.symm⟩⟩
  -- the points below along with the bundle
  · intro s hs
    refine data (lin s hη₂s hη₂s) (lin s hρ₂s hρ₂s)
      (lin s contDiff_const hμ₂s) (fun q _ => lin s (hξ₂s q) (hξ₂s q))
      (fun z hz => ?_) (fun z => hmix hs (hη₂m z) (hη₂m z))
      (fun z => hmix hs (hρ₂m z) (hρ₂m z)) (fun z => ?_)
      (fun q hq z => hmix hs (hξ₂m q hq z) (hξ₂m q hq z))
      (fun q hq q' hq' hlt z => by simp [hξ₂]; linarith) (fun q hq z hne => ?_) fun q hq z hz => ?_
    · obtain ⟨e, e', e''⟩ := hout z hz
      refine ⟨by simp [hη₂, e'']; ring, by simp [hρ₂, e]; ring, by simp [hμ₂, e],
        fun q hq => by simp [hξ₂, e']; ring⟩
    · rw [show (1 - s) * ρ₂ z + s * ρ₂ z - L = μ₂ z by simp [hρ₂, hμ₂]; ring]
      have hm : 0 ≤ μ₂ z := mul_nonneg (by linarith) (k01 z).1
      constructor <;> nlinarith [hs.1, hs.2]
    · have hu : u z ≠ 0 := fun e => hne (by simp [hξ₂, e]; ring)
      simp [hρ₂, huk z hu]
      ring
    · obtain ⟨-, b, c⟩ := late q hq z (by linarith)
      simp [hξ₂, b]
      linarith
  · intro z hz
    obtain ⟨-, d', d'', g, e⟩ := hwait₁ z hz
    exact ⟨⟨d', d'⟩, ⟨g, g⟩, ⟨rfl, d''.trans hhalf.2.2.1.symm⟩, fun q _ =>
      ⟨(e q).2.trans (hhalf.2.2.2.2 q).2.symm, (e q).2.trans (hhalf.2.2.2.2 q).2.symm⟩⟩
  -- the standard way is that of the shears
  have hsh := fun q (hq : q ∈ bandPoints yp R Q S) z =>
    (h.bandMotion_toFun hq (α z)).trans (show _ = bandTracks L yp η₂ ρ₂ μ₂ ξ₂ q z from rfl)
  refine Homotopic.trans (Homotopic.of_eq (Homotopic.right (step (η := η₂) (η' := η₂) (ρ := ρ₂)
    (ρ' := ρ₂) (μ := μ₂) (μ' := μ₂) (ξ := ξ₂) (ξ' := ξ₂) ?_ ?_)) fun q hq => funext fun z => ?_)
    (homotopic_carried_tracks hmem (fun q hq => ?_) hα hα₀ hα₁)
  · intro s hs
    refine data (lin s hη₂s hη₂s) (lin s hρ₂s hρ₂s) (lin s hμ₂s hμ₂s)
      (fun q _ => lin s (hξ₂s q) (hξ₂s q))
      (fun z hz => ?_) (fun z => hmix hs (hη₂m z) (hη₂m z))
      (fun z => hmix hs (hρ₂m z) (hρ₂m z)) (fun z => ?_)
      (fun q hq z => hmix hs (hξ₂m q hq z) (hξ₂m q hq z))
      (fun q hq q' hq' hlt z => by simp [hξ₂]; linarith) (fun q hq z hne => ?_) fun q hq z hz => ?_
    · obtain ⟨e, e', e''⟩ := hout z hz
      refine ⟨by simp [hη₂, e'']; ring, by simp [hρ₂, e]; ring, by simp [hμ₂, e],
        fun q hq => by simp [hξ₂, e']; ring⟩
    · rw [show (1 - s) * ρ₂ z + s * ρ₂ z - L = μ₂ z by simp [hρ₂, hμ₂]; ring,
        show (1 - s) * μ₂ z + s * μ₂ z = μ₂ z by ring]
      exact ⟨mul_nonneg (by linarith) (k01 z).1, le_rfl⟩
    · have hu : u z ≠ 0 := fun e => hne (by simp [hξ₂, e]; ring)
      simp [hρ₂, huk z hu]
      ring
    · obtain ⟨-, b, c⟩ := late q hq z (by linarith)
      simp [hξ₂, b]
      linarith
  · intro z hz
    obtain ⟨-, d', d'', g, e⟩ := hwait₁ z hz
    exact ⟨⟨d', d'⟩, ⟨g, g⟩, ⟨d''.trans hhalf.2.2.1.symm, d''.trans hhalf.2.2.1.symm⟩, fun q _ =>
      ⟨(e q).2.trans (hhalf.2.2.2.2 q).2.symm, (e q).2.trans (hhalf.2.2.2.2 q).2.symm⟩⟩
  · simp only [carried]
    rw [← hsh q hq z, ← hsh q hq (1 / 2)]
  · have e := hsh q hq (1 / 2)
    rw [hα₁ _ ⟨by norm_num, by norm_num⟩] at e
    rw [e]
    rcases h.cases hq with rfl | ⟨hR, -⟩ | ⟨hQ, -⟩ | ⟨hS', -⟩
    · refine hG1 _ (.inl ?_)
      rw [bandTracks_point, hhalf.2.1]
      apply Complex.ext <;> simp
    · refine hG1 _ (.inr (.inl ?_))
      rw [h.tracks_bundle hR]
      exact hhalf.2.2.2.1
    · refine hG1 _ (.inr (.inr ?_))
      rw [h.tracks_below hQ]
      linarith [(h.below q hQ).1.2]
    · rw [h.tracks_row hS']
      exact hGS q hS'

end IsBandConfig

end Canon.PlaneMotion
