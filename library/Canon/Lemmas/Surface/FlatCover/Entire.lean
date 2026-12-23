/-
A flat cover without special points is developed by the whole plane.
-/
import Canon.Lemmas.Surface.FlatCover.Natural
import Canon.Lemmas.Surface.FlatCover.Star
import Mathlib.Analysis.Convex.Basic

/-!
# Flat covers without special points

Without special points every point is the centre of an embedded square of a fixed size, so a
natural map of a square extends to all larger squares and there is a natural map of the whole
plane onto the cover.  The deck transformations act in it by translations, so they commute.

* `Surface.FlatCover.exists_entire`: the natural map of the plane.
* `Surface.FlatCover.exists_entire_surjective`: it is onto and the deck group translates it.
* `Surface.FlatCover.commute_of_isEmpty_special`: the deck group is commutative.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X}

/-- The open square around a point. -/
theorem isOpen_square (z : ℂ) (r : ℝ) :
    IsOpen {v : ℂ | |(v - z).re| < r ∧ |(v - z).im| < r} :=
  (isOpen_lt (f := fun v : ℂ => |(v - z).re|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun v : ℂ => |(v - z).im|) (by fun_prop) continuous_const)

/-- The open square around a point is convex. -/
theorem convex_square (z : ℂ) (r : ℝ) :
    Convex ℝ {v : ℂ | |(v - z).re| < r ∧ |(v - z).im| < r} := by
  have h : {v : ℂ | |(v - z).re| < r ∧ |(v - z).im| < r} =
      reLm ⁻¹' Ioo (z.re - r) (z.re + r) ∩ imLm ⁻¹' Ioo (z.im - r) (z.im + r) := by
    ext v
    simp only [sub_re, sub_im, mem_ofPred_eq, abs_lt, mem_inter_iff, mem_preimage, reLm_coe,
      imLm_coe, mem_Ioo]
    constructor <;> rintro ⟨⟨a, b⟩, c, d⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [h]
  exact ((convex_Ioo _ _).linear_preimage reLm).inter ((convex_Ioo _ _).linear_preimage imLm)

/-- A natural map of a square extends to the square enlarged by the size of the embedded ones. -/
theorem exists_extension [T2Space X] {ρ : ℝ}
    (hsq : ∀ x : X, ∃ f : ℂ → X, f 0 = x ∧
      IsNatural D.charts f {z | |z.re| < ρ ∧ |z.im| < ρ})
    {R : ℝ} (hR : 0 < R) (hρ : 0 < ρ) {g : ℂ → X}
    (hg : IsNatural D.charts g {v | |(v - 0).re| < R ∧ |(v - 0).im| < R}) :
    ∃ g' : ℂ → X, IsNatural D.charts g' {v | |(v - 0).re| < R + ρ ∧ |(v - 0).im| < R + ρ} ∧
      EqOn g' g {v | |(v - 0).re| < R ∧ |(v - 0).im| < R} := by
  classical
  set U := {v : ℂ | |(v - 0).re| < R ∧ |(v - 0).im| < R} with hU
  -- the square around a point of the domain, in the parameter of `g`
  have hloc : ∀ z ∈ U, ∃ f : ℂ → X, IsNatural D.charts f {v | |(v - z).re| < ρ ∧ |(v - z).im| < ρ} ∧
      EqOn g f (U ∩ {v | |(v - z).re| < ρ ∧ |(v - z).im| < ρ}) := by
    intro z hz
    obtain ⟨f₀, hf₀, hf⟩ := hsq (g z)
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine hf hg (w := 0) (by simpa using hρ) hz hf₀
    have hm : MapsTo (fun v => ((σ : ℤ) : ℂ) * v + -(((σ : ℤ) : ℂ) * z))
        {v | |(v - z).re| < ρ ∧ |(v - z).im| < ρ} {w | |w.re| < ρ ∧ |w.im| < ρ} := fun v hv => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
          mem_ofPred_eq, neg_neg, add_re, add_im, neg_re, neg_im, sub_re, sub_im] at hv ⊢ <;>
        [exact hv; exact ⟨by rw [abs_sub_comm] at hv; simpa [← sub_eq_neg_add] using hv.1,
          by rw [abs_sub_comm v.im] at hv; simpa [← sub_eq_neg_add] using hv.2⟩]
    refine ⟨fun v => f₀ (((σ : ℤ) : ℂ) * v + -(((σ : ℤ) : ℂ) * z)), hf.comp_affine σ _ hm,
      fun v hv => ?_⟩
    have := hσ (U ∩ {v | |(v - z).re| < ρ ∧ |(v - z).im| < ρ}) inter_subset_left
      ((convex_square 0 R).inter (convex_square z ρ)).isPreconnected ⟨hz, by simpa using hρ⟩
      (fun v hv => by
        show ((σ : ℤ) : ℂ) * (v - z) + 0 ∈ _
        rw [show ((σ : ℤ) : ℂ) * (v - z) + 0 = ((σ : ℤ) : ℂ) * v + -(((σ : ℤ) : ℂ) * z) by ring]
        exact hm hv.2) hv
    exact this.trans (congrArg f₀ (by ring))
  choose f hf hfg using hloc
  -- two squares agree where they meet
  have hagree : ∀ (z₁ : ℂ) (h₁ : z₁ ∈ U) (z₂ : ℂ) (h₂ : z₂ ∈ U),
      EqOn (f z₁ h₁) (f z₂ h₂) ({v | |(v - z₁).re| < ρ ∧ |(v - z₁).im| < ρ} ∩
        {v | |(v - z₂).re| < ρ ∧ |(v - z₂).im| < ρ}) := by
    intro z₁ h₁ z₂ h₂ v hv
    set m : ℂ := (z₁ + z₂) / 2 with hm
    have hre : |(z₁ - z₂).re| < 2 * ρ := by
      have := abs_sub_le z₁.re v.re z₂.re
      rw [abs_sub_comm z₁.re v.re] at this
      simp only [mem_inter_iff, mem_ofPred_eq, sub_re] at hv ⊢
      linarith [hv.1.1, hv.2.1]
    have him : |(z₁ - z₂).im| < 2 * ρ := by
      have := abs_sub_le z₁.im v.im z₂.im
      rw [abs_sub_comm z₁.im v.im] at this
      simp only [mem_inter_iff, mem_ofPred_eq, sub_im] at hv ⊢
      linarith [hv.1.2, hv.2.2]
    have hmU : m ∈ U := by
      simp only [hU, sub_zero, mem_ofPred_eq, hm, div_ofNat_re, div_ofNat_im, add_re, add_im,
        abs_lt] at h₁ h₂ ⊢
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₁.1.1, h₁.1.2, h₁.2.1, h₁.2.2, h₂.1.1, h₂.1.2,
        h₂.2.1, h₂.2.2]
    have hmI : m ∈ {v | |(v - z₁).re| < ρ ∧ |(v - z₁).im| < ρ} ∩
        {v | |(v - z₂).re| < ρ ∧ |(v - z₂).im| < ρ} := by
      simp only [mem_inter_iff, mem_ofPred_eq, hm, sub_re, sub_im, div_ofNat_re, div_ofNat_im,
        add_re, add_im, abs_lt] at hre him ⊢
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    refine D.eqOn_of_eventuallyEq ((hf z₁ h₁).mono inter_subset_left)
      ((hf z₂ h₂).mono inter_subset_right)
      ((convex_square z₁ ρ).inter (convex_square z₂ ρ)).isPreconnected hmI ?_ hv
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_square 0 R).mem_nhds hmU),
      self_mem_nhdsWithin] with u hu hu'
    rw [← hfg z₁ h₁ ⟨hu, hu'.1⟩, ← hfg z₂ h₂ ⟨hu, hu'.2⟩]
  -- the nearest point of the domain, shrunk towards the centre
  have hnear : ∀ v ∈ {v : ℂ | |(v - 0).re| < R + ρ ∧ |(v - 0).im| < R + ρ},
      ((R / (R + ρ) : ℝ) : ℂ) * v ∈ U ∧
        v ∈ {w | |(w - ((R / (R + ρ) : ℝ) : ℂ) * v).re| < ρ ∧
          |(w - ((R / (R + ρ) : ℝ) : ℂ) * v).im| < ρ} := by
    intro v hv
    have hRρ : 0 < R + ρ := by linarith
    have hc : R / (R + ρ) = 1 - ρ / (R + ρ) := by field_simp; ring
    simp only [sub_zero, mem_ofPred_eq] at hv
    refine ⟨?_, ?_⟩
    · simp only [hU, sub_zero, mem_ofPred_eq, re_ofReal_mul, im_ofReal_mul, abs_mul,
        abs_of_pos (div_pos hR hRρ)]
      refine ⟨?_, ?_⟩ <;> rw [div_mul_eq_mul_div, div_lt_iff₀ hRρ] <;>
        [nlinarith [hv.1]; nlinarith [hv.2]]
    · simp only [mem_ofPred_eq, sub_re, sub_im, re_ofReal_mul, im_ofReal_mul, hc]
      rw [show v.re - (1 - ρ / (R + ρ)) * v.re = ρ / (R + ρ) * v.re by ring,
        show v.im - (1 - ρ / (R + ρ)) * v.im = ρ / (R + ρ) * v.im by ring, abs_mul, abs_mul,
        abs_of_pos (div_pos hρ hRρ)]
      refine ⟨?_, ?_⟩ <;> rw [div_mul_eq_mul_div, div_lt_iff₀ hRρ] <;>
        [nlinarith [hv.1]; nlinarith [hv.2]]
  refine ⟨fun v => if h : ((R / (R + ρ) : ℝ) : ℂ) * v ∈ U then f _ h v else g v, ?_, fun v hv => ?_⟩
  · refine IsNatural.of_nhdsWithin fun v hv => ?_
    obtain ⟨hz, hvz⟩ := hnear v hv
    refine ⟨_ ∩ _, ⟨hvz, hv⟩, inter_mem (mem_nhdsWithin_of_mem_nhds
      ((isOpen_square _ ρ).mem_nhds hvz)) self_mem_nhdsWithin,
      ((hf _ hz).mono inter_subset_left).congr fun u hu => ?_⟩
    obtain ⟨hz', huz'⟩ := hnear u hu.2
    simp only [dif_pos hz']
    exact hagree _ hz _ hz' ⟨hu.1, huz'⟩
  · have hv' : v ∈ {v : ℂ | |(v - 0).re| < R + ρ ∧ |(v - 0).im| < R + ρ} :=
      ⟨hv.1.trans (by linarith), hv.2.trans (by linarith)⟩
    obtain ⟨hz, hvz⟩ := hnear v hv'
    simp only [dif_pos hz]
    exact (hfg _ hz ⟨hv, hvz⟩).symm

/-- **Development without special points.** A natural map of the whole plane starts at every
point of a flat cover without special points. -/
theorem exists_entire [T2Space X] [IsEmpty D.Special] (x₀ : X) :
    ∃ Φ : ℂ → X, IsNatural D.charts Φ univ ∧ Φ 0 = x₀ := by
  obtain ⟨ρ, hρ, hsq'⟩ := D.exists_square
  have hsq : ∀ x : X, ∃ f : ℂ → X, f 0 = x ∧
      IsNatural D.charts f {z | |z.re| < ρ ∧ |z.im| < ρ} := fun x => by
    obtain ⟨f, h0, hf, -⟩ := hsq' ρ ⟨hρ, le_rfl⟩ x (fun q => isEmptyElim q) fun q => isEmptyElim q
    exact ⟨f, h0, hf⟩
  let Q : ℕ → Set ℂ := fun n =>
    {v | |(v - 0).re| < ρ * (n + 1) ∧ |(v - 0).im| < ρ * (n + 1)}
  obtain ⟨f₀, hf₀, hf⟩ := hsq x₀
  have hstep : ∀ (n : ℕ) (g : {g : ℂ → X // IsNatural D.charts g (Q n)}),
      ∃ g' : {g : ℂ → X // IsNatural D.charts g (Q (n + 1))}, EqOn g'.1 g.1 (Q n) := by
    rintro n ⟨g, hg⟩
    obtain ⟨g', hg', he⟩ := exists_extension hsq (by positivity) hρ hg
    refine ⟨⟨g', ?_⟩, he⟩
    convert hg' using 1
    simp only [Q]
    push_cast
    ring_nf
  choose next hnext using hstep
  let seq : ∀ n, {g : ℂ → X // IsNatural D.charts g (Q n)} := fun n =>
    Nat.rec ⟨f₀, by simpa [Q] using hf⟩ next n
  have hmono : Monotone Q := fun m n hmn v hv => by
    have : ρ * ((m : ℝ) + 1) ≤ ρ * (n + 1) := by
      have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
      nlinarith
    exact ⟨hv.1.trans_le this, hv.2.trans_le this⟩
  have hseq : ∀ m n, m ≤ n → EqOn (seq n).1 (seq m).1 (Q m) := fun m n hmn => by
    induction n, hmn using Nat.le_induction with
    | base => exact eqOn_refl _ _
    | succ n hmn ih => exact ((hnext n (seq n)).mono (hmono hmn)).trans ih
  have hex : ∀ v : ℂ, ∃ n, v ∈ Q n := fun v => by
    obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ / ρ)
    rw [div_lt_iff₀ hρ] at hn
    refine ⟨n, ?_, ?_⟩ <;> rw [sub_zero] <;>
      nlinarith [abs_re_le_norm v, abs_im_le_norm v]
  choose N hN using hex
  have hval : ∀ n, ∀ v ∈ Q n, (seq (N v)).1 v = (seq n).1 v := fun n v hv => by
    rcases le_total (N v) n with h | h
    · exact (hseq _ _ h (hN v)).symm
    · exact hseq _ _ h hv
  refine ⟨fun v => (seq (N v)).1 v, IsNatural.of_nhdsWithin fun v _ => ?_, ?_⟩
  · exact ⟨Q (N v), hN v, mem_nhdsWithin_of_mem_nhds ((isOpen_square 0 _).mem_nhds (hN v)),
      (seq (N v)).2.congr fun u hu => (hval _ u hu).symm⟩
  · show (seq (N 0)).1 0 = x₀
    rw [hval 0 0 (by simpa [Q] using hρ)]
    exact hf₀

/-- Only the identity fixes a point. -/
theorem eq_one_of_smul_eq (D : FlatCover G X) {γ : G} {x : X} (h : γ • x = x) : γ = 1 := by
  obtain ⟨U, hU, hd⟩ := D.exists_nhds_disjoint x
  exact hd γ ⟨x, ⟨x, mem_of_mem_nhds hU, h⟩, mem_of_mem_nhds hU⟩

/-- **The plane covers a flat cover without special points.** It does so by a natural map in
which every deck transformation is a translation. -/
theorem exists_entire_surjective [T2Space X] [PreconnectedSpace X] [Nonempty X]
    [IsEmpty D.Special] :
    ∃ Φ : ℂ → X, IsNatural D.charts Φ univ ∧ Function.Surjective Φ ∧
      ∀ γ : G, ∃ t : ℂ, ∀ v, γ • Φ v = Φ (v + t) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨Φ, hΦ, -⟩ := D.exists_entire x₀
  -- the natural map is onto
  have hopen : IsOpen (range Φ) := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨z, rfl⟩ := hx
    rw [← D.map_nhds_eq hΦ isOpen_univ (mem_univ z)]
    exact range_mem_map
  have hclosed : IsClosed (range Φ) := by
    obtain ⟨ρ, hρ, hsq⟩ := D.exists_square
    refine isClosed_iff_clusterPt.2 fun x hx => ?_
    obtain ⟨f, hf0, hf, -⟩ := hsq ρ ⟨hρ, le_rfl⟩ x (fun q => isEmptyElim q) fun q => isEmptyElim q
    have hmem : f '' {z | |z.re| < ρ ∧ |z.im| < ρ} ∈ 𝓝 x := by
      rw [← hf0, ← D.map_nhds_eq hf (by simpa using isOpen_square 0 ρ) (by simpa using hρ)]
      exact image_mem_map ((by simpa using isOpen_square 0 ρ :
        IsOpen {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ}).mem_nhds (by simpa using hρ))
    obtain ⟨y, ⟨w, hw, rfl⟩, z, hz⟩ := clusterPt_iff_nonempty.1 hx hmem (mem_principal_self _)
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine hΦ hf (mem_univ z) hw hz
    refine ⟨_, (hσ _ subset_rfl ?_ hw (mapsTo_univ _ _) (by simpa using hρ : (0 : ℂ) ∈ _)).symm.trans
      hf0⟩
    simpa using (convex_square 0 ρ).isPreconnected
  have hsurj : range Φ = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, mem_range_self 0⟩
  -- every deck transformation is a translation of the parameter
  have htrans : ∀ γ : G, ∃ t : ℂ, ∀ v, γ • Φ v = Φ (v + t) := fun γ => by
    obtain ⟨w, hw⟩ := (hsurj ▸ mem_univ (γ • Φ 0) : γ • Φ 0 ∈ range Φ)
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine hΦ (D.natural_smul hΦ γ) (mem_univ w) (mem_univ 0) hw
    have h := hσ univ subset_rfl isPreconnected_univ (mem_univ 0) (mapsTo_univ _ _)
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨w, fun v => (h (mem_univ v)).trans (by simp)⟩
    · have hγ : γ = 1 := D.eq_one_of_smul_eq
        ((h (mem_univ (w / 2))).trans (congrArg Φ (by push_cast; ring)))
      exact ⟨0, fun v => by simp [hγ]⟩
  exact ⟨Φ, hΦ, range_eq_univ.1 hsurj, htrans⟩

/-- **A flat cover without special points has a commutative deck group.** -/
theorem commute_of_isEmpty_special [T2Space X] [PreconnectedSpace X] [Nonempty X]
    [IsEmpty D.Special] (a b : G) : a * b = b * a := by
  obtain ⟨Φ, -, -, htrans⟩ := D.exists_entire_surjective
  obtain ⟨s, hs⟩ := htrans a
  obtain ⟨t, ht⟩ := htrans b
  refine (inv_mul_eq_one.1 (D.eq_one_of_smul_eq (γ := (b * a)⁻¹ * (a * b)) (x := Φ 0) ?_)).symm
  rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, ht, hs, hs, ht, add_assoc, add_assoc,
    add_comm t s]

end Surface.FlatCover
