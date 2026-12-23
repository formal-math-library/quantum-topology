/-
The horizontal and vertical prongs of a flat cover as rays parametrised by transverse measure.
-/
import Canon.Lemmas.Surface.FlatCover.CompleteLeaves
import Canon.Lemmas.Surface.FlatCover.Scaling
import Canon.Lemmas.Surface.FlatCover.Sweep

/-!
# Prongs

A horizontal prong is an infinite horizontal segment which starts along an even edge of a quarter
at a special point, a vertical one starts along an odd edge.  Without saddle connections two
prongs with a common point are equal with equal parameters, a segment through a point of a prong
stays on it, and deck transformations and stretch maps carry prongs to prongs.  All statements on
vertical prongs are those on horizontal ones of the exchanged structure.

* `StandardForms.CurveGraph.IsHProng`, `IsVProng`, `isVProng_iff_rotate`, `IsProngBasis`.
* `StandardForms.CurveGraph.hprong_eqOn_of_meet`, `hprong_reparam`, `isHProng_stretch`.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}

/-- A horizontal prong: an infinite ray which starts along an even edge of a quarter. -/
def IsHProng (D : FlatCover G X) (h : ℝ → X) : Prop :=
  D.IsHSeg h (Ioi 0) ∧ ∃ (q : D.Special) (j : ℤ),
    ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = D.quarter q (2 * j) t

/-- A vertical prong: an infinite ray which starts along an odd edge of a quarter. -/
def IsVProng (D : FlatCover G X) (v : ℝ → X) : Prop :=
  D.IsVSeg v (Ioi 0) ∧ ∃ (q : D.Special) (j : ℤ),
    ∀ᶠ t in 𝓝[>] (0 : ℝ), v t = D.quarter q (2 * j + 1) t

/-- A family of horizontal prongs with one representative of each orbit. -/
def IsProngBasis (D : FlatCover G X) {κ : Type*} (r : κ → ℝ → X) : Prop :=
  (∀ i, IsHProng D (r i)) ∧
    (∀ h, IsHProng D h → ∃ i, ∃ γ : G, EqOn h (fun t => γ • r i t) (Ioi 0)) ∧
    ∀ i j, ∀ γ : G, ∀ t : ℝ, 0 < t → γ • r i t = r j t → i = j

/-- The horizontal segments of the exchanged structure are the vertical ones, on a set of
parameters which does not matter for the direction. -/
theorem isHSeg_rotate_iff_isVSeg {g : ℝ → X} {s : Set ℝ} :
    D.rotate.IsHSeg g s ↔ D.IsVSeg g s := by
  rw [isHSeg_rotate]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using h.comp_const_sub 0 (s' := s) fun u hu => by simpa using hu
  · simpa using h.comp_const_sub 0 (s' := -s) fun u hu => by simpa using hu

/-- The vertical prongs are the horizontal prongs of the exchanged structure. -/
theorem isVProng_iff_rotate {v : ℝ → X} : IsVProng D v ↔ IsHProng D.rotate v := by
  refine and_congr isHSeg_rotate_iff_isVSeg.symm (exists_congr fun q => ⟨?_, ?_⟩)
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, hj.mono fun t ht => ?_⟩
    rw [ht]
    show _ = D.quarter q (2 * (j + 1) - 1) t
    congr 1
    ring
  · rintro ⟨j, hj⟩
    refine ⟨j - 1, hj.mono fun t ht => ?_⟩
    rw [ht]
    show D.quarter q (2 * j - 1) t = _
    congr 1
    ring

/-- A translate of a prong is a prong. -/
theorem isHProng_smul {h : ℝ → X} (hh : IsHProng D h) (γ : G) :
    IsHProng D (fun t => γ • h t) := by
  obtain ⟨hs, q, j, hj⟩ := hh
  obtain ⟨q', s, ⟨a, rfl⟩, -, hq⟩ := D.smul_quarter γ q
  refine ⟨hs.smul γ, q', j + a, ?_⟩
  filter_upwards [hj, Ioo_mem_nhdsGT D.radius_pos] with t ht ht'
  rw [ht, hq _ _ (ofReal_mem_quarterDisc ht')]
  congr 1
  ring

/-- A translate of a vertical prong is one. -/
theorem isVProng_smul {v : ℝ → X} (hv : IsVProng D v) (γ : G) : IsVProng D (fun t => γ • v t) :=
  isVProng_iff_rotate.2 (isHProng_smul (isVProng_iff_rotate.1 hv) γ)

variable [T2Space X]

/-- A germ at the end of a segment: no segment continues past a special point. -/
theorem not_germ_of_mem {g : ℝ → X} {s : Set ℝ} (hg : D.IsHSeg g s) {τ : ℝ} (hτ : 0 < τ)
    (hs : Icc (-τ) 0 ⊆ s) (q : D.Special) (k : ℤ) :
    ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), g (-t) = D.quarter q k t := fun H =>
  (hg.mono hs).not_germ (neg_lt_zero.2 hτ) q k (H.mono fun t ht => by rw [zero_sub, ht])

/-- Prongs with one germ are equal. -/
theorem hprong_eqOn_of_germ {h h' : ℝ → X} (hh : D.IsHSeg h (Ioi 0)) (hh' : D.IsHSeg h' (Ioi 0))
    {q : D.Special} {k : ℤ} (e : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = D.quarter q k t)
    (e' : ∀ᶠ t in 𝓝[>] (0 : ℝ), h' t = D.quarter q k t) : EqOn h h' (Ioi 0) :=
  fun t (ht : 0 < t) => (hh.mono Ioo_subset_Ioi_self).eqOn_of_germ (b := t + 1)
    (hh'.mono Ioo_subset_Ioi_self) e e' ⟨ht, lt_add_one t⟩

/-- A prong is an edge of a quarter up to the radius of the stars. -/
theorem hprong_eqOn_quarter (hns : D.NoSaddle) {h : ℝ → X} (hh : IsHProng D h) :
    ∃ (q : D.Special) (j : ℤ), ∀ t ∈ Ioo 0 D.radius, h t = D.quarter q (2 * j) t := by
  obtain ⟨hs, q, j, hj⟩ := hh
  obtain ⟨p, hp, hpq⟩ := exists_prong hns q j
  refine ⟨q, j, fun t ht => ?_⟩
  rw [← hpq t ht]
  refine hprong_eqOn_of_germ hs hp hj ?_ ht.1
  filter_upwards [Ioo_mem_nhdsGT D.radius_pos] with t ht using hpq t ht

/-- Prongs with a common point have the same parameter there and are equal. -/
theorem hprong_eqOn_of_meet (hns : D.NoSaddle) {h h' : ℝ → X} (hh : IsHProng D h)
    (hh' : IsHProng D h') {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (e : h t = h' t') :
    t = t' ∧ EqOn h h' (Ioi 0) := by
  suffices key : ∀ (h h' : ℝ → X), IsHProng D h → IsHProng D h' → ∀ t t', 0 < t → t ≤ t' →
      h t = h' t' → t = t' ∧ EqOn h h' (Ioi 0) by
    rcases le_total t t' with hle | hle
    · exact key h h' hh hh' t t' ht hle e
    · obtain ⟨h1, h2⟩ := key h' h hh' hh t' t ht' hle e.symm
      exact ⟨h1.symm, h2.symm⟩
  rintro h h' ⟨hs, q, j, hj⟩ ⟨hs', q', j', hj'⟩ t t' ht htt e
  have ht' : 0 < t' := ht.trans_le htt
  rcases hs.eventuallyEq_or_reverse hs' (Ioi_mem_nhds ht) (Ioi_mem_nhds ht') e with h1 | h1
  · have heq : EqOn h (fun u => h' (u + (t' - t))) (Ioi 0) := by
      refine hs.eqOn (hs'.comp_add_const _ fun u (hu : 0 < u) => by
        show 0 < u + (t' - t); linarith) isPreconnected_Ioi ht ?_
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with u hu
      rw [← hu]
      congr 1
      ring
    rcases htt.eq_or_lt with rfl | hlt
    · exact ⟨rfl, fun u hu => by simpa using heq hu⟩
    exfalso
    refine not_germ_of_mem (hs'.comp_const_sub (t' - t) (s' := Iio (t' - t))
      fun u (hu : u < t' - t) => by show 0 < t' - t - u; linarith) one_pos
      (fun u hu => show u < t' - t by linarith [hu.2]) q (2 * j) ?_
    filter_upwards [hj, self_mem_nhdsWithin] with u hu (hu0 : 0 < u)
    rw [← hu, heq hu0]
    congr 1
    ring
  · exfalso
    have hm : MapsTo (fun u => t + t' - u) (Ioo 0 (t + t')) (Ioi 0) := fun u hu => by
      show 0 < t + t' - u; linarith [hu.2]
    have heq : EqOn h (fun u => h' (t + t' - u)) (Ioo 0 (t + t')) := by
      refine (hs.mono Ioo_subset_Ioi_self).eqOn (hs'.comp_const_sub _ hm) isPreconnected_Ioo
        (t := t) ⟨ht, by linarith⟩ ?_
      filter_upwards [h1.filter_mono nhdsWithin_le_nhds] with u hu
      rw [← hu]
      congr 1
      ring
    refine hns h (t + t') q q' (2 * j) (2 * j') (by linarith) (hs.mono Ioo_subset_Ioi_self) hj ?_
    filter_upwards [hj', Ioo_mem_nhdsGT (show (0 : ℝ) < t + t' by linarith)] with u hu hu'
    rw [heq ⟨by linarith [hu'.2], by linarith [hu'.1]⟩, ← hu]
    simp

/-- A segment through a point of a prong stays on it at positive parameters. -/
theorem hprong_reparam {h g : ℝ → X} (hh : IsHProng D h) {s : Set ℝ} (hg : D.IsHSeg g s)
    (hs : IsPreconnected s) {t₀ τ : ℝ} (ht : t₀ ∈ s) (hτ : 0 < τ) (e : g t₀ = h τ) :
    ∃ σ : ℤˣ, ∀ u ∈ s, 0 < ((σ : ℤ) : ℝ) * (u - t₀) + τ ∧
      g u = h (((σ : ℤ) : ℝ) * (u - t₀) + τ) := by
  obtain ⟨hh, q, j, hj⟩ := hh
  obtain ⟨σ, hσ⟩ := hg.exists_line_eq ht hh (z := (τ : ℂ)) (mem_image_of_mem _ hτ)
    ((continuous_const.add continuous_id).tendsto' 0 τ (by simp) |>.eventually (Ioi_mem_nhds hτ)
      |>.mono fun r hr => ⟨τ + r, hr, by push_cast; rfl⟩) (by simpa using e)
  set φ : ℝ → ℝ := fun u => ((σ : ℤ) : ℝ) * (u - t₀) + τ with hφdef
  have hσ2 : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hmono : ∀ x y z, x ∈ Icc y z → φ x ∈ uIcc (φ y) (φ z) := fun x y z hx => by
    simp only [hφdef, mem_uIcc]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast
    · exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact Or.inr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  set s' := s ∩ φ ⁻¹' Ioi 0
  have hs' : IsPreconnected s' := by
    refine Set.OrdConnected.isPreconnected (hs.ordConnected.inter ⟨fun y hy z hz x hx => ?_⟩)
    show 0 < φ x
    have h1 : 0 < φ y := hy
    have h2 : 0 < φ z := hz
    rcases mem_uIcc.1 (hmono x y z hx) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hline : D.IsHSeg (fun u => h (φ u)) s' := by
    refine (hh.comp_affine σ (τ - ((σ : ℤ) : ℝ) * t₀) (s' := s') fun u hu => ?_).congr
      fun u _ => ?_
    · have h1 : 0 < φ u := hu.2
      simp only [hφdef] at h1
      simp only [mem_Ioi]
      linarith
    · show h _ = h _
      congr 1
      simp only [hφdef]
      ring
  have heq : EqOn g (fun u => h (φ u)) s' := by
    refine (hg.mono inter_subset_left).eqOn hline hs' (t := t₀)
      ⟨ht, by simpa [φ] using hτ⟩ ?_
    filter_upwards [hσ.filter_mono (nhdsWithin_mono _ inter_subset_left)] with u hu
    rw [hu]
    simp [φ]
    ring_nf
  refine ⟨σ, fun u hu => ?_⟩
  by_cases hpos : 0 < φ u
  · exact ⟨hpos, heq ⟨hu, hpos⟩⟩
  exfalso
  set u₀ := t₀ - ((σ : ℤ) : ℝ) * τ
  have hφu : ∀ x, φ x = ((σ : ℤ) : ℝ) * (x - u₀) := fun x => by
    simp only [φ, u₀]
    linear_combination (-τ) * hσ2
  have hin : ∀ x ∈ Icc 0 τ, u₀ + ((σ : ℤ) : ℝ) * x ∈ s := fun x hx => by
    refine hs.ordConnected.uIcc_subset hu ht ?_
    have h1 := not_lt.1 hpos
    simp only [φ] at h1
    rw [mem_uIcc]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast [u₀] at h1 ⊢
    · exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact Or.inr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine not_germ_of_mem (hg.comp_affine (-σ) u₀ (s' := Icc (-τ) 0) fun x hx => ?_) hτ subset_rfl
    q (2 * j) ?_
  · have := hin (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [add_comm] using this
  · filter_upwards [hj, Ioo_mem_nhdsGT hτ] with x hx hx'
    have h1 : φ (u₀ + ((σ : ℤ) : ℝ) * x) = x := by
      rw [hφu]; linear_combination x * hσ2
    have h2 := heq ⟨hin x (Ioo_subset_Icc_self hx'), show 0 < φ _ by rw [h1]; exact hx'.1⟩
    simp only [h1] at h2
    rw [← hx, ← h2]
    congr 1
    push_cast
    ring

/-- A complete leaf meets no prong. -/
theorem hprong_notMem_range {h l : ℝ → X} (hh : IsHProng D h) (hl : D.IsHSeg l univ) {τ : ℝ}
    (hτ : 0 < τ) : h τ ∉ range l := by
  rintro ⟨t₀, e⟩
  obtain ⟨σ, hσ⟩ := hprong_reparam hh hl isPreconnected_univ (mem_univ t₀) hτ e
  have := (hσ (t₀ - ((σ : ℤ) : ℝ) * τ) (mem_univ _)).1
  rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at this

/-- A stretch map carries prongs to prongs. -/
theorem isHProng_stretch {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hc : 0 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) {h : ℝ → X} (hh : IsHProng D h) :
    IsHProng D (fun t => Φ (h (t / c))) := by
  obtain ⟨hh, q, j, hj⟩ := hh
  have himg : (c * ·) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext t
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact mul_pos hc hu,
      fun ht => ⟨t / c, div_pos ht hc, by field_simp⟩⟩
  have hs : D.IsHSeg (fun t => Φ (h (t / c))) (Ioi 0) := himg ▸ hh.stretch hΦ
  refine ⟨hs, ?_⟩
  have hg : D.IsHSeg (fun x => Φ (h ((1 - x) / c))) (Ico 0 1) :=
    hs.comp_const_sub 1 fun x hx => show 0 < 1 - x by linarith [hx.2]
  rcases hg.extends_or_germ one_pos with ⟨T', hT', g', hg', he⟩ | ⟨q', k, hk⟩
  · exfalso
    have hk := IsHSeg.stretch hΦ' hg'
    refine (hk.mono (s' := Icc 0 c⁻¹) fun x hx => ⟨c * x, ⟨mul_nonneg hc.le hx.1, ?_⟩, ?_⟩).not_germ
      (inv_pos.2 hc) q (2 * j) ?_
    · have := (mul_le_mul_of_nonneg_left hx.2 hc.le).trans_eq (mul_inv_cancel₀ hc.ne')
      linarith
    · field_simp
    · filter_upwards [hj, Ioo_mem_nhdsGT (inv_pos.2 hc)] with x hx hx'
      have h1 : (c⁻¹ - x) / c⁻¹ = 1 - c * x := by field_simp
      have h2 : c * x ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hc hx'.1, by
        simpa [hc.ne'] using mul_lt_mul_of_pos_left hx'.2 hc⟩
      rw [h1, he ⟨by linarith [h2.2], by linarith [h2.1]⟩]
      simp [hc.ne', hx]
  · obtain ⟨i, hi⟩ := D.even_of_germ hg
      (mem_of_superset (Ioo_mem_nhdsLT one_pos) Ioo_subset_Ico_self) hk
    refine ⟨q', i, hk.mono fun t ht => ?_⟩
    rw [two_mul, ← hi, ← ht]
    simp

/-- A stretch map carries vertical prongs to vertical prongs. -/
theorem isVProng_stretch {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hc : 0 < c) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) {v : ℝ → X} (hv : IsVProng D v) :
    IsVProng D (fun t => Φ (v (t * c))) := by
  have h := isHProng_stretch (inv_pos.2 hc) hΦ.rotate (by simpa using hΦ'.rotate)
    (isVProng_iff_rotate.1 hv)
  simpa [isVProng_iff_rotate, div_inv_eq_mul] using h

/-- A vertical prong is an edge of a quarter up to the radius of the stars. -/
theorem vprong_eqOn_quarter (hns : D.rotate.NoSaddle) {v : ℝ → X} (hv : IsVProng D v) :
    ∃ (q : D.Special) (j : ℤ), ∀ t ∈ Ioo 0 D.radius, v t = D.quarter q (2 * j + 1) t := by
  obtain ⟨q, j, hj⟩ := hprong_eqOn_quarter hns (isVProng_iff_rotate.1 hv)
  refine ⟨q, j - 1, fun t ht => ?_⟩
  rw [hj t ht]
  show D.quarter q (2 * j - 1) t = _
  congr 1
  ring

/-- Vertical prongs with a common point have the same parameter there and are equal. -/
theorem vprong_eqOn_of_meet (hns : D.rotate.NoSaddle) {v v' : ℝ → X} (hv : IsVProng D v)
    (hv' : IsVProng D v') {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (e : v t = v' t') :
    t = t' ∧ EqOn v v' (Ioi 0) :=
  hprong_eqOn_of_meet hns (isVProng_iff_rotate.1 hv) (isVProng_iff_rotate.1 hv') ht ht' e

/-- A vertical segment through a point of a vertical prong stays on it. -/
theorem vprong_reparam {v g : ℝ → X} (hv : IsVProng D v) {s : Set ℝ} (hg : D.IsVSeg g s)
    (hs : IsPreconnected s) {t₀ τ : ℝ} (ht : t₀ ∈ s) (hτ : 0 < τ) (e : g t₀ = v τ) :
    ∃ σ : ℤˣ, ∀ u ∈ s, 0 < ((σ : ℤ) : ℝ) * (u - t₀) + τ ∧
      g u = v (((σ : ℤ) : ℝ) * (u - t₀) + τ) :=
  hprong_reparam (isVProng_iff_rotate.1 hv) (isHSeg_rotate_iff_isVSeg.2 hg) hs ht hτ e

end StandardForms.CurveGraph
