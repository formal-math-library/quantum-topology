/-
The curve passes the separating circle of its pair.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Euler
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.CapSlide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.HalfEllipse
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.Position
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Descent.TameDisc
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Band

/-!
# The curve past the ellipse about its two holes

On a level in the coordinates of a grid the curve is isotopic to a loop round one of the two holes
made of half the ellipse about them and of the chord between. The chord is an arc of the circle of
a disc, and slid across a thick disc with that rim it leaves the inside of the ellipse. So an
isotopy of the manifold carries the curve into the level off the part round it.

## Main results

* `Manifold3.SeifertIsotopy.IsCuffBand.exists_openBand`
* `Manifold3.SeifertIsotopy.exists_pass_band`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff unitInterval ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {L γ n n' : Set M} {Λ : AddSubgroup (ℤ × ℤ)}
  {Φ : ℝ × ℝ → M}

/-- A point of the box of width one on the side `τ` is a hole only if it is its centre. -/
theorem eq_centre_of_mem_holes {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {z : ℝ × ℝ}
    (hx : |z.1 - (1 + τ * (3 / 8))| < 1 / 2) (hy : |z.2 - 1 / 2| < 1 / 2)
    (hz : z ∈ (bandData Λ).holes) : z = (1 + τ / 2, 1 / 2) := by
  obtain ⟨k, l, rfl⟩ : ∃ k l : ℤ, z = ((k : ℝ) + 1 / 2, (l : ℝ) + 1 / 2) := by
    obtain ⟨v, -, e | e⟩ := mem_holes_bandData.1 hz
    · exact ⟨v.1, v.2, e⟩
    · refine ⟨v.1 + 1, v.2, e.trans ?_⟩
      push_cast
      exact Prod.ext (by ring) rfl
  rw [abs_lt] at hx hy
  obtain rfl : l = 0 := by
    have : |((l : ℤ) : ℝ)| < 1 := abs_lt.2 ⟨by simp at hy; linarith, by simp at hy; linarith⟩
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
  rcases hτ with rfl | rfl
  · obtain rfl : k = 1 := by
      have : |(((k - 1 : ℤ)) : ℝ)| < 1 := by
        push_cast; exact abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
    norm_num
  · obtain rfl : k = 0 := by
      have : |((k : ℤ) : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    norm_num

/-- An integral vector with both entries less than one in size is zero. -/
theorem eq_zero_of_abs_lt_one {v : ℤ × ℤ} (h1 : |(v.1 : ℝ)| < 1) (h2 : |(v.2 : ℝ)| < 1) : v = 0 :=
  Prod.ext (Int.abs_lt_one_iff.1 (by exact_mod_cast h1)) (Int.abs_lt_one_iff.1 (by exact_mod_cast h2))

variable (hΦ : GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) (bandData Λ) Φ)
include hΦ

/-- The upright lines close up: a least vertical period. -/
theorem exists_vertical_period (hn : IsCompact (n ∩ L)) (hnγ : Disjoint n γ) :
    ∃ Q : ℕ, 0 < Q ∧ ((0 : ℤ), (Q : ℤ)) ∈ Λ ∧
      ∀ m : ℤ, ((0 : ℤ), m) ∈ Λ → |m| < Q → m = 0 := by
  have hline : ∀ y : ℝ, ((1 : ℝ), y) ∉ (bandData Λ).holes := fun y =>
    notMem_holes_of_line 1 (Or.inl (by simp))
  have hex : ∃ Q : ℕ, 0 < Q ∧ ((0 : ℤ), (Q : ℤ)) ∈ Λ := by
    choose w hw hwx using fun x : ↥(n ∩ L) =>
      hΦ.image_eq.ge (show (x : M) ∈ L \ γ from ⟨x.2.2, hnγ.notMem_of_mem_left x.2.1⟩)
    choose V hV hVe using fun x : ↥(n ∩ L) => hΦ.isOpen_image
      (ball (w x) (1 / 4) ∩ (bandData Λ).holesᶜ) inter_subset_right
      (isOpen_ball.inter (isOpen_compl_holes _))
    obtain ⟨T, hT⟩ := hn.elim_finite_subcover V hV fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩,
      ((hVe ⟨x, hx⟩).le ⟨_, ⟨mem_ball_self (by norm_num), hw _⟩, hwx _⟩).1⟩
    have hmem : ∀ k : ℕ, Φ ((1 : ℝ), (k : ℝ)) ∈ n ∩ L := fun k =>
      (hΦ.preimage_upright _ (hline k)).2 ⟨1, by simp⟩
    choose x hxT hxV using fun k : ℕ => mem_iUnion₂.1 (hT (hmem k))
    obtain ⟨i, -, j, -, hne, hij⟩ := (infinite_univ (α := ℕ)).exists_ne_map_eq_of_mapsTo
      (fun k _ => hxT k) T.finite_toSet
    have hlift : ∀ k : ℕ, ∃ v ∈ Λ, dist (((1 : ℝ), (k : ℝ)) + intShift v) (w (x k)) < 1 / 4 :=
      fun k => by
      obtain ⟨u, ⟨hu, huH⟩, hue⟩ := (hVe (x k)).ge ⟨hxV k, (hmem k).2⟩
      obtain ⟨v, hv, hvu⟩ := (hΦ.apply_eq_iff _ _ (hline k) huH).1 hue.symm
      exact ⟨v, hv, hvu ▸ hu⟩
    obtain ⟨v, hv, hvd⟩ := hlift i
    obtain ⟨v', hv', hvd'⟩ := hlift j
    rw [← hij] at hvd'
    have hd : dist (((1 : ℝ), (i : ℝ)) + intShift v) (((1 : ℝ), (j : ℝ)) + intShift v') < 1 := by
      linarith [dist_triangle_right (((1 : ℝ), (i : ℝ)) + intShift v)
        (((1 : ℝ), (j : ℝ)) + intShift v') (w (x i))]
    simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, Prod.fst_add, Prod.snd_add, intShift] at hd
    have h0 : (v.1 - v'.1, (i : ℤ) - j + (v.2 - v'.2)) = (0 : ℤ × ℤ) := eq_zero_of_abs_lt_one
      (by push_cast; simpa using hd.1)
      (by push_cast; convert hd.2 using 1; congr 1; ring_nf)
    obtain ⟨h01, h02⟩ := Prod.ext_iff.1 h0
    simp at h01 h02
    have hsub : ((0 : ℤ), (i : ℤ) - j) ∈ Λ := by
      convert Λ.sub_mem hv' hv using 1
      ext <;> simp <;> omega
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨j - i, by omega, ?_⟩
      convert Λ.neg_mem hsub using 1
      ext <;> simp
      omega
    · refine ⟨i - j, by omega, ?_⟩
      convert hsub using 1
      ext <;> simp
      omega
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun m hm hlt => ?_⟩
  by_contra h0
  have hmem : ((0 : ℤ), (m.natAbs : ℤ)) ∈ Λ := by
    rcases Int.natAbs_eq m with h | h
    · rwa [← h]
    · have := Λ.neg_mem hm
      rw [h] at this
      simpa using this
  have := Nat.find_min' hex ⟨Int.natAbs_pos.2 h0, hmem⟩
  rw [Int.abs_eq_natAbs] at hlt
  omega

/-- The circle of the disc is the image of the upright line `re = 1`, with a band about it. -/
theorem exists_upright_band (hcharts : Port.HasPlaneCharts ↥L) (hn : IsProperDiscRel L n)
    (hL : IsCompact L) [T2Space M] (hnγ : Disjoint n γ) :
    ∃ e : Circle × ℝ → ↥L, IsOpenEmbedding e ∧ (range fun z => (e (z, 0) : M)) = n ∩ L ∧
      ∀ y y' : ℝ, Φ (1, y) = Φ (1, y') → y' - y ∈ Ioo (-1 : ℝ) 1 → y = y' := by
  have hline : ∀ a y : ℝ, a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → ((1 + a : ℝ), y) ∉ (bandData Λ).holes := by
    intro a y ha hH
    obtain ⟨v, -, e | e⟩ := mem_holes_bandData.1 hH <;> have e1 := congrArg Prod.fst e <;>
      simp only at e1
    · have h1 : ((0 : ℤ) : ℝ) < (v.1 : ℝ) := by push_cast; linarith [ha.1]
      have h2 : (v.1 : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ha.2]
      rw [Int.cast_lt] at h1 h2
      omega
    · have h1 : ((-1 : ℤ) : ℝ) < (v.1 : ℝ) := by push_cast; linarith [ha.1]
      have h2 : (v.1 : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [ha.2]
      rw [Int.cast_lt] at h1 h2
      omega
  have hsame : ∀ {a a' y y' : ℝ}, a ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) → a' ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      Φ (1 + a, y) = Φ (1 + a', y') → ∃ m : ℤ, ((0 : ℤ), m) ∈ Λ ∧ a = a' ∧ y' = y + m := by
    intro a a' y y' ha ha' h
    obtain ⟨v, hv, e⟩ := (hΦ.apply_eq_iff _ _ (hline a y ha) (hline a' y' ha')).1 h
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2
    have h1 : v.1 = 0 := Int.abs_lt_one_iff.1 (by
      have : |(v.1 : ℝ)| < 1 := abs_lt.2
        ⟨by linarith [ha.2, ha'.1], by linarith [ha.1, ha'.2]⟩
      exact_mod_cast this)
    refine ⟨v.2, by convert hv using 1; ext <;> simp [h1], ?_, e2⟩
    rw [h1] at e1
    push_cast at e1
    linarith
  obtain ⟨Q, hQ, hQΛ, hQmin⟩ := exists_vertical_period hΦ (hn.isCompact.inter_right hL.isClosed) hnγ
  have h0mem : (0 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by norm_num
  let a : ℝ → ℝ := fun r => Real.arctan r / (2 * Real.pi)
  have ha : ∀ r, a r ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun r => by
    have h1 := Real.neg_pi_div_two_lt_arctan r
    have h2 := Real.arctan_lt_pi_div_two r
    have hpi := Real.pi_pos
    constructor <;> simp only [a]
    · rw [lt_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  let f : ℝ × ℝ → ↥L := fun q =>
    ⟨Φ (1 + a q.2, Q * (q.1 / (2 * Real.pi))), (apply_mem_band hΦ (hline _ _ (ha _))).1⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk (hΦ.continuousOn.comp_continuous ?_ fun q => hline _ _ (ha _)) _
    fun_prop
  have hper : ∀ φ φ' z, Circle.exp φ = Circle.exp φ' → f (φ, z) = f (φ', z) := by
    intro φ φ' z h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    refine Subtype.ext ((hΦ.apply_eq_iff _ _ (hline _ _ (ha _)) (hline _ _ (ha _))).2
      ⟨(0, -(k * Q)), ?_, ?_⟩)
    · convert Λ.zsmul_mem hQΛ (-k) using 1
      ext <;> simp
    · ext
      · simp
      · simp only [Prod.snd_add, hk]
        push_cast
        field_simp
        ring
  let e : Circle × ℝ → ↥L := fun p => f (Complex.arg (p.1 : ℂ), p.2)
  have he : Continuous e := continuous_periodic_comp_arg hfc hper
  have hei : Injective e := fun p p' h => by
    obtain ⟨m, hm, haa, hy⟩ := hsame (ha _) (ha _) (congrArg Subtype.val h)
    have hr : p.2 = p'.2 := Real.arctan_injective ((div_left_inj' (by positivity)).1 haa)
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hm0 : m = 0 := hQmin m hm (by
      have b1 := Complex.arg_le_pi (p.1 : ℂ); have b2 := Complex.neg_pi_lt_arg (p.1 : ℂ)
      have b3 := Complex.arg_le_pi (p'.1 : ℂ); have b4 := Complex.neg_pi_lt_arg (p'.1 : ℂ)
      have hpi := Real.pi_pos
      have : |(m : ℝ)| < ((Q : ℤ) : ℝ) := by
        rw [show (m : ℝ) = Q * ((Complex.arg (p'.1 : ℂ) - Complex.arg (p.1 : ℂ)) / (2 * Real.pi)) by
          field_simp at hy ⊢; linarith, abs_mul, abs_of_pos hQ', Int.cast_natCast]
        refine mul_lt_of_lt_one_right hQ' ?_
        rw [abs_lt, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
        constructor <;> linarith
      exact_mod_cast this)
    rw [hm0, Int.cast_zero, add_zero, mul_right_inj' hQ'.ne', div_left_inj' (by positivity)] at hy
    exact Prod.ext ((Circle.exp_arg p.1).symm.trans
      ((congrArg Circle.exp hy.symm).trans (Circle.exp_arg p'.1))) hr
  have hmid : ∀ z, (e (z, 0) : M) ∈ n ∩ L := fun z => by
    refine (hΦ.preimage_upright _ (hline _ _ (ha 0))).2 ⟨1, ?_⟩
    simp [a]
  refine ⟨e, isOpenEmbedding_band hcharts he hei, ?_, fun y y' h hd => ?_⟩
  · obtain ⟨fn, hfn, hfnr⟩ := hn.isSimpleClosedCurve_inter
    have hsub : ∀ z, (e (z, 0) : M) ∈ range fn := fun z => hfnr ▸ hmid z
    let c : Circle → Circle := fun z => hfn.toHomeomorph.symm ⟨_, hsub z⟩
    have hc : Continuous c := hfn.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp (he.comp (by fun_prop))).subtype_mk _)
    have hci : Injective c := fun z z' h => by
      have h1 := congrArg Subtype.val (hfn.toHomeomorph.symm.injective h)
      exact (Prod.mk.inj (hei (Subtype.ext h1))).1
    refine Subset.antisymm (range_subset_iff.2 hmid) fun x hx => ?_
    obtain ⟨w, rfl⟩ := hfnr.ge hx
    obtain ⟨z, hz⟩ : w ∈ range c := by
      by_contra hw
      have hne : ∀ z, ((c z / -w : Circle) : ℂ) ∈ Complex.slitPlane := fun z => by
        refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hw ⟨z, ?_⟩, Circle.coe_ne_zero _⟩
        have h1 : c z / -w = -1 := Circle.injective_arg (h.trans (by
          rw [Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] :
            Complex.arg ((-1 : Circle) : ℂ) = Real.pi).symm)
        rw [div_eq_iff_eq_mul, neg_mul_neg, one_mul] at h1
        exact h1
      refine Circle.not_injective_of_continuous_real
        (f := fun z => Complex.arg ((c z / -w : Circle) : ℂ)) (continuous_iff_continuousAt.2 fun z =>
          (Complex.continuousAt_arg (hne z)).comp (f := fun z => ((c z / -w : Circle) : ℂ))
            (continuous_subtype_val.comp (hc.div' continuous_const)).continuousAt)
        fun z z' h => hci (div_left_inj.1 (Circle.injective_arg h))
    refine ⟨z, ?_⟩
    have h1 := congrArg Subtype.val (hfn.toHomeomorph.apply_symm_apply ⟨_, hsub z⟩)
    rw [← hz]
    exact h1.symm
  · obtain ⟨m, -, -, hm⟩ := hsame (a := 0) (a' := 0) h0mem h0mem (by simpa using h)
    have : m = 0 := Int.abs_lt_one_iff.1 (by
      have : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hd.1], by linarith [hd.2]⟩
      exact_mod_cast this)
    simp [this] at hm
    linarith

/-- The chord is a cap of any parametrisation of the circle of the disc. -/
theorem exists_chord_cap {c : Circle → M} (hc : IsEmbedding c) (hcr : range c = n ∩ L)
    (hinj : ∀ y y' : ℝ, Φ (1, y) = Φ (1, y') → y' - y ∈ Ioo (-1 : ℝ) 1 → y = y') :
    ∃ (ζ : Circle) (κ : ℝ), κ ∈ Ioo (-1 : ℝ) 1 ∧
      (∀ u, c u = Φ (1, 1 / 4) ∨ c u = Φ (1, 3 / 4) → (conj (ζ : ℂ) * u).re = κ) ∧
      (∀ y ∈ Icc (1 / 4 : ℝ) (3 / 4), ∃ u, c u = Φ (1, y) ∧ κ ≤ (conj (ζ : ℂ) * u).re) ∧
      ∀ y ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ u, c u = Φ (1, y) → κ < (conj (ζ : ℂ) * u).re := by
  have hline : ∀ y : ℝ, ((1 : ℝ), y) ∉ (bandData Λ).holes := fun y =>
    notMem_holes_of_line 1 (Or.inl (by simp))
  have hmem : ∀ y : ℝ, Φ (1, y) ∈ range c := fun y =>
    hcr ▸ (hΦ.preimage_upright _ (hline y)).2 ⟨1, by simp⟩
  set v : ℝ → Circle := fun y => hc.toHomeomorph.symm ⟨_, hmem y⟩
  have hv : ∀ y, c (v y) = Φ (1, y) := fun y =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply _)
  have hvc : Continuous v := hc.toHomeomorph.symm.continuous.comp
    ((hΦ.continuousOn.comp_continuous (by fun_prop) hline).subtype_mk _)
  set p : Circle := -v 0
  have hslit : ∀ y ∈ Icc (1 / 4 : ℝ) (3 / 4), ((v y / p : Circle) : ℂ) ∈ Complex.slitPlane :=
    fun y hy => by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, Circle.coe_ne_zero _⟩
    have h1 : v y / p = -1 := Circle.injective_arg (h.trans (by
      rw [Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] :
        Complex.arg ((-1 : Circle) : ℂ) = Real.pi).symm)
    rw [div_eq_iff_eq_mul, neg_mul_neg, one_mul] at h1
    have := hinj y 0 (by rw [← hv, ← hv, h1]) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    linarith [hy.1]
  set l : ℝ → ℝ := fun y => Complex.arg ((v y / p : Circle) : ℂ)
  have hlc : ContinuousOn l (Icc (1 / 4 : ℝ) (3 / 4)) := fun y hy =>
    ((Complex.continuousAt_arg (hslit y hy)).comp (f := fun y => ((v y / p : Circle) : ℂ))
      (continuous_subtype_val.comp (hvc.div' continuous_const)).continuousAt).continuousWithinAt
  have hli : InjOn l (Icc (1 / 4 : ℝ) (3 / 4)) := fun y hy y' hy' h =>
    hinj y y' (by rw [← hv, ← hv, div_left_inj.1 (Circle.injective_arg h)])
      ⟨by linarith [hy.2, hy'.1], by linarith [hy.1, hy'.2]⟩
  set A := l (1 / 4)
  set B := l (3 / 4)
  set w := |B - A| / 2 with hw
  set m := (A + B) / 2
  have hne : A ≠ B := fun h => by
    have := hli (by norm_num) (by norm_num) h
    norm_num at this
  have hw0 : 0 < w := by
    have : 0 < |B - A| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
    positivity
  have hwpi : w < Real.pi := by
    have b1 := Complex.arg_le_pi ((v (1 / 4) / p : Circle) : ℂ)
    have b2 := Complex.neg_pi_lt_arg ((v (1 / 4) / p : Circle) : ℂ)
    have b3 := Complex.arg_le_pi ((v (3 / 4) / p : Circle) : ℂ)
    have b4 := Complex.neg_pi_lt_arg ((v (3 / 4) / p : Circle) : ℂ)
    have : |B - A| < 2 * Real.pi :=
      abs_lt.2 ⟨by simp only [A, B, l]; linarith, by simp only [A, B, l]; linarith⟩
    linarith
  set ζ : Circle := p * Circle.exp m
  have hre : ∀ y, (conj (ζ : ℂ) * v y).re = Real.cos (l y - m) := fun y => by
    have h1 : Circle.exp (l y - m) = ζ⁻¹ * v y := by
      rw [Circle.exp_sub, Circle.exp_arg, div_div, inv_mul_eq_div]
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← h1, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re]
  have hbtw : ∀ y ∈ Icc (1 / 4 : ℝ) (3 / 4), |l y - m| ≤ w ∧
      (|l y - m| = w → y = 1 / 4 ∨ y = 3 / 4) := by
    intro y hy
    have hl0 : (1 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by norm_num
    have hl1 : (3 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by norm_num
    rcases hlc.strictMonoOn_of_injOn_Icc' (by norm_num) hli with h | h
    · have h1 : A ≤ l y := h.monotoneOn hl0 hy hy.1
      have h2 : l y ≤ B := h.monotoneOn hy hl1 hy.2
      rw [hw, abs_of_nonneg (by linarith : 0 ≤ B - A)]
      refine ⟨abs_le.2 ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩, fun e => ?_⟩
      rcases eq_or_eq_neg_of_abs_eq e with e' | e'
      · exact Or.inr (hli hy hl1 (show l y = B by simp only [m] at e'; linarith))
      · exact Or.inl (hli hy hl0 (show l y = A by simp only [m] at e'; linarith))
    · have h1 : l y ≤ A := h.antitoneOn hl0 hy hy.1
      have h2 : B ≤ l y := h.antitoneOn hy hl1 hy.2
      rw [hw, abs_of_nonpos (by linarith : B - A ≤ 0)]
      refine ⟨abs_le.2 ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩, fun e => ?_⟩
      rcases eq_or_eq_neg_of_abs_eq e with e' | e'
      · exact Or.inl (hli hy hl0 (show l y = A by simp only [m] at e'; linarith))
      · exact Or.inr (hli hy hl1 (show l y = B by simp only [m] at e'; linarith))
  refine ⟨ζ, Real.cos w, ⟨?_, ?_⟩, fun u hu => ?_, fun y hy => ⟨v y, hv y, ?_⟩, fun y hy u hu => ?_⟩
  · rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hw0.le le_rfl hwpi
  · rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hwpi.le hw0
  · rcases hu with hu | hu <;> rw [← hv] at hu <;> rw [hc.injective hu, hre, hw]
    · rw [← Real.cos_abs, show l (1 / 4) - m = -((B - A) / 2) by simp only [m, A]; ring,
        abs_neg, abs_div, abs_two]
    · rw [← Real.cos_abs, show l (3 / 4) - m = (B - A) / 2 by simp only [m, B]; ring, abs_div,
        abs_two]
  · rw [hre, ← Real.cos_abs (l y - m)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hwpi.le (hbtw y hy).1
  · rw [← hv] at hu
    rw [hc.injective hu, hre, ← Real.cos_abs (l y - m)]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hwpi.le ?_
    refine lt_of_le_of_ne (hbtw y (Ioo_subset_Icc_self hy)).1 fun e => ?_
    rcases (hbtw y (Ioo_subset_Icc_self hy)).2 e with h | h <;> linarith [hy.1, hy.2]

/-- A parallel of the curve lies near one of the two holes. -/
theorem exists_hole_parallel [T2Space M] {e₀ : Circle × ℝ → ↥L}
    (he₀ : IsOpenEmbedding e₀) (hmid : (range fun z => (e₀ (z, 0) : M)) = γ) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ s : ℝ, ∀ u, ∃ z, z ∉ (bandData Λ).holes ∧
      dist z (1 + τ / 2, 1 / 2) < 1 / 8 ∧ Φ z = e₀ (u, s) := by
  set K := Φ '' {z | ∀ h ∈ (bandData Λ).holes, (1 / 8 : ℝ) ≤ dist z h}
  have hK : IsClosed K := (hΦ.isCompact_image _ (by norm_num)).isClosed
  have hKγ : Disjoint K γ := disjoint_left.2 fun _ ⟨z, hz, e⟩ hx => by
    have hzH : z ∉ (bandData Λ).holes := fun h => by
      have := hz z h
      rw [dist_self] at this
      norm_num at this
    exact (apply_mem_band hΦ hzH).2 (e.symm ▸ hx)
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ := generalized_tube_lemma
    (isCompact_univ (X := Circle)) (isCompact_singleton (x := (0 : ℝ)))
    (hK.isOpen_compl.preimage (continuous_subtype_val.comp he₀.continuous)) (by
      rintro ⟨u, s⟩ ⟨-, rfl : s = 0⟩
      exact hKγ.notMem_of_mem_right (hmid ▸ mem_range_self u))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  set s := ε / 2
  have hpre : ∀ u, ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ ∃ z, z ∉ (bandData Λ).holes ∧
      dist z (1 + τ / 2, 1 / 2) < 1 / 8 ∧ Φ z = e₀ (u, s) := fun u => by
    have hγn : (e₀ (u, s) : M) ∉ γ := fun h => by
      rw [← hmid] at h
      obtain ⟨u', hu'⟩ := h
      have := (Prod.mk.inj (he₀.injective (Subtype.ext hu'))).2
      simp only [s] at this
      linarith
    obtain ⟨z, hz, e⟩ := hΦ.image_eq.ge ⟨(e₀ (u, s)).2, hγn⟩
    have hnK : (e₀ (u, s) : M) ∉ K := hUV (mk_mem_prod (hU (mem_univ u)) (hball (by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)))
    obtain ⟨h, hh, hlt⟩ : ∃ h ∈ (bandData Λ).holes, dist z h < 1 / 8 := by
      by_contra! hall
      exact hnK ⟨z, hall, e⟩
    obtain ⟨v, hv, rfl | rfl⟩ := mem_holes_bandData.1 hh
    · refine ⟨-1, Or.inr rfl, z + intShift (-v), add_intShift_notMem_holes (Λ.neg_mem hv) hz, ?_,
        (apply_add_intShift hΦ (Λ.neg_mem hv) hz).trans e⟩
      rw [← dist_add_right _ _ (intShift v)]
      convert hlt using 2 <;> ext <;> simp <;> ring
    · refine ⟨1, Or.inl rfl, z + intShift (-v), add_intShift_notMem_holes (Λ.neg_mem hv) hz, ?_,
        (apply_add_intShift hΦ (Λ.neg_mem hv) hz).trans e⟩
      rw [← dist_add_right _ _ (intShift v)]
      convert hlt using 2 <;> ext <;> simp <;> ring
  choose O hO hOe using fun τ : ℝ => hΦ.isOpen_image
    (ball ((1 + τ / 2, 1 / 2) : ℝ × ℝ) (1 / 8) ∩ (bandData Λ).holesᶜ) inter_subset_right
    (isOpen_ball.inter (isOpen_compl_holes _))
  have hdisj : ∀ x ∈ L, x ∈ O 1 → x ∈ O (-1) → False := by
    intro x hx h1 h2
    obtain ⟨z, ⟨hz, hzH⟩, rfl⟩ := (hOe 1).ge ⟨h1, hx⟩
    obtain ⟨w, ⟨hw, hwH⟩, e⟩ := (hOe (-1)).ge ⟨h2, hx⟩
    obtain ⟨v, hv, rfl⟩ := (hΦ.apply_eq_iff _ _ hwH hzH).1 e
    simp only [mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff, Prod.fst_add, Prod.snd_add,
      abs_lt] at hz hw
    have h' : (v.1 - 1, v.2) = (0 : ℤ × ℤ) := eq_zero_of_abs_lt_one
      (by push_cast; exact abs_lt.2 ⟨by linarith [hz.1.1, hw.1.2], by linarith [hz.1.2, hw.1.1]⟩)
      (by exact abs_lt.2 ⟨by linarith [hz.2.1, hw.2.2], by linarith [hz.2.2, hw.2.1]⟩)
    obtain ⟨a1, a2⟩ := Prod.ext_iff.1 h'
    simp at a1 a2
    exact notMem_lattice_band hΦ (by convert hv using 1; ext <;> simp <;> omega)
  set S : Set M := range fun u => (e₀ (u, s) : M)
  have hS : IsPreconnected S := isPreconnected_range
    (continuous_subtype_val.comp (he₀.continuous.comp (by fun_prop)))
  have hcov : S ⊆ O 1 ∪ O (-1) := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨τ, rfl | rfl, z, hzH, hz, e⟩ := hpre u
    · exact Or.inl ((hOe 1).le ⟨z, ⟨hz, hzH⟩, e⟩).1
    · exact Or.inr ((hOe (-1)).le ⟨z, ⟨hz, hzH⟩, e⟩).1
  have hside : S ⊆ O 1 ∨ S ⊆ O (-1) := by
    by_contra! hboth
    obtain ⟨x, hx, hx1⟩ := not_subset.1 hboth.1
    obtain ⟨y, hy, hy2⟩ := not_subset.1 hboth.2
    obtain ⟨w, hw, hw1, hw2⟩ := hS _ _ (hO 1) (hO (-1)) hcov
      ⟨y, hy, (hcov hy).resolve_right hy2⟩ ⟨x, hx, (hcov hx).resolve_left hx1⟩
    obtain ⟨u, rfl⟩ := hw
    exact hdisj _ (e₀ (u, s)).2 hw1 hw2
  rcases hside with h | h
  · refine ⟨1, Or.inl rfl, s, fun u => ?_⟩
    obtain ⟨z, ⟨hz, hzH⟩, e⟩ := (hOe 1).ge ⟨h ⟨u, rfl⟩, (e₀ (u, s)).2⟩
    exact ⟨z, hzH, hz, e⟩
  · refine ⟨-1, Or.inr rfl, s, fun u => ?_⟩
    obtain ⟨z, ⟨hz, hzH⟩, e⟩ := (hOe (-1)).ge ⟨h ⟨u, rfl⟩, (e₀ (u, s)).2⟩
    exact ⟨z, hzH, hz, e⟩

omit hΦ in
/-- The band of a cuff, stretched to the whole line. -/
theorem IsCuffBand.exists_openBand (hcharts : Port.HasPlaneCharts ↥L) {g : GridData}
    {Ψ : ℝ × ℝ → M} {b : Circle × ℝ → M} (hb : IsCuffBand L γ g Ψ b) :
    ∃ e : Circle × ℝ → ↥L, IsOpenEmbedding e ∧ (range fun z => (e (z, 0) : M)) = γ := by
  obtain ⟨O, -, hOe⟩ := hb.isOpen_image _ subset_rfl
    (isOpen_lt (continuous_snd.abs : Continuous fun p : Circle × ℝ => |p.2|) continuous_const)
  set σ' : Circle × ℝ → Circle × ℝ := fun p => (p.1, p.2 / (1 + |p.2|))
  have hσ' : ∀ p, |(σ' p).2| < 1 := fun p => by
    simp only [σ']
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + |p.2|), div_lt_one (by positivity)]
    linarith
  let e : Circle × ℝ → ↥L := fun p => ⟨b (σ' p), (hOe.le ⟨_, hσ' p, rfl⟩).2⟩
  have hc : Continuous σ' := continuous_fst.prodMk (continuous_snd.div (by fun_prop)
    fun p => (by positivity : (0 : ℝ) < 1 + |p.2|).ne')
  refine ⟨e, isOpenEmbedding_band hcharts ((hb.continuousOn.comp_continuous hc hσ').subtype_mk _)
    fun p q h => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hb.injOn (hσ' p) (hσ' q) (congrArg Subtype.val h))
    simp only [σ'] at h1 h2
    refine Prod.ext h1 ?_
    have hp : (0 : ℝ) < 1 + |p.2| := by positivity
    have hq : (0 : ℝ) < 1 + |q.2| := by positivity
    rw [div_eq_div_iff hp.ne' hq.ne'] at h2
    rcases le_or_gt 0 p.2 with a | a <;> rcases le_or_gt 0 q.2 with c | c
    · rw [abs_of_nonneg a, abs_of_nonneg c] at h2; linarith
    · rw [abs_of_nonneg a, abs_of_neg c] at h2; nlinarith
    · rw [abs_of_neg a, abs_of_nonneg c] at h2; nlinarith
    · rw [abs_of_neg a, abs_of_neg c] at h2; linarith
  · simpa [e, σ'] using hb.range_middle

/-- **The curve passes the ellipse.** -/
theorem exists_pass_band [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] {h : M → ℝ} {t : ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hLt : L = h ⁻¹' {t}) (hγL : γ ⊆ L)
    {e₀ : Circle × ℝ → ↥L} (he₀ : IsOpenEmbedding e₀)
    (hmid : (range fun z => (e₀ (z, 0) : M)) = γ)
    (hess : ∃ g : C(Circle, M), Injective g ∧ range g = γ ∧ ¬g.Nullhomotopic)
    (hn : IsProperDiscRel L n) (hnA : n ⊆ h ⁻¹' Iic t) (hnγ : Disjoint n γ) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧ k '' γ ⊆ L ∧
      Disjoint (k '' γ) (γ ∪ Φ '' bandInner Λ) := by
  subst hLt
  have h10 := notMem_lattice_band hΦ
  have hLc : IsCompact (h ⁻¹' {t}) := (isClosed_singleton.preimage hh.continuous).isCompact
  have : CompactSpace ↥(h ⁻¹' {t}) := isCompact_iff_compactSpace.1 hLc
  have hcharts : Port.HasPlaneCharts ↥(h ⁻¹' {t}) := hasPlaneCharts_level hh hreg
  obtain ⟨τ, hτ, s, hs⟩ := exists_hole_parallel hΦ he₀ hmid
  -- the band about the hole
  have hboxH : ∀ p, holeBand τ p ∉ (bandData Λ).holes := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := holeBand_mem hτ p
    exact h3 (eq_centre_of_mem_holes hτ h1 h2 hp)
  let e : Circle × ℝ → ↥(h ⁻¹' {t}) := fun p =>
    ⟨Φ (holeBand τ p), (apply_mem_band hΦ (hboxH p)).1⟩
  have he : IsOpenEmbedding e := isOpenEmbedding_band hcharts
    ((hΦ.continuousOn.comp_continuous continuous_holeBand hboxH).subtype_mk _) fun p p' hpp => by
      obtain ⟨v, hv, hv'⟩ := (hΦ.apply_eq_iff _ _ (hboxH p) (hboxH p')).1 (congrArg Subtype.val hpp)
      obtain ⟨a1, a2, -⟩ := holeBand_mem hτ p
      obtain ⟨b1, b2, -⟩ := holeBand_mem hτ p'
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hv'
      simp only [Prod.fst_add, Prod.snd_add] at e1 e2
      rw [abs_lt] at a1 a2 b1 b2
      have hv0 : v = 0 := eq_zero_of_abs_lt_one
        (abs_lt.2 ⟨by linarith [a1.2, b1.1], by linarith [a1.1, b1.2]⟩)
        (abs_lt.2 ⟨by linarith [a2.2, b2.1], by linarith [a2.1, b2.2]⟩)
      exact injective_holeBand hτ (by rw [hv', hv0]; ext <;> simp)
  have hpar : ∀ u, e₀ (u, s) ∈ range e := fun u => by
    obtain ⟨z, hzH, hz, hze⟩ := hs u
    obtain ⟨p, rfl⟩ := exists_holeBand_eq hτ hz fun e1 => hzH (by
      rw [e1]
      rcases hτ with rfl | rfl
      · exact mem_holes_bandData.2 ⟨0, Λ.zero_mem, Or.inr (by norm_num)⟩
      · exact mem_holes_bandData.2 ⟨0, Λ.zero_mem, Or.inl (by norm_num)⟩)
    exact ⟨p, Subtype.ext hze⟩
  choose p hp hpu using @exists_round_halfLoop τ
  have hloopH : ∀ u, halfLoop τ u ∉ (bandData Λ).holes := fun u => hp u ▸ hboxH (p u)
  let δ : C(Circle, ↥(h ⁻¹' {t})) :=
    ⟨fun u => ⟨Φ (halfLoop τ u), (apply_mem_band hΦ (hloopH u)).1⟩,
      (hΦ.continuousOn.comp_continuous continuous_halfLoop hloopH).subtype_mk _⟩
  have hδe : ∀ u, e (p u) = δ u := fun u => Subtype.ext (congrArg Φ (hp u))
  have hpc : Continuous p := by
    have : p = fun u => he.isEmbedding.toHomeomorph.symm ⟨δ u, p u, hδe u⟩ := funext fun u =>
      he.injective (by rw [hδe, ← he.isEmbedding.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply])
    rw [this]
    exact he.isEmbedding.toHomeomorph.symm.continuous.comp (δ.continuous.subtype_mk _)
  obtain ⟨H, hH, hH0, hH1⟩ := exists_isotopy_band_round he₀ he (by
      obtain ⟨g, hgi, hgr, hgn⟩ := hess
      intro hnull
      have h1 := hnull.comp_right (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(h ⁻¹' {t}), M))
      refine hgn (Circle.nullhomotopic_of_range_eq ?_ ?_ (hmid.trans hgr.symm) h1)
      · exact IsEmbedding.subtypeVal.comp (he₀.isEmbedding.comp (isEmbedding_prodMkLeft 0))
      · exact (g.continuous.isClosedEmbedding hgi).isEmbedding)
    hpar (δ := δ) (fun u v huv => injective_halfLoop hτ <| by
      rw [← hp u, ← hp v, he.injective ((hδe u).trans (huv.trans (hδe v).symm))])
    (w := ⟨p, hpc⟩) hδe (not_nullhomotopic_of_ne_neg hpu)
  obtain ⟨Θ, δΘ, hΘ, -, -⟩ := Thin.exists_isBandFlow hh hreg
  obtain ⟨k₁, hk₁, -, -, hk₁L⟩ := exists_isotopicThrough_extend_level hh.continuous hΘ H hH hH0
  -- the thick disc
  obtain ⟨en, hen, henr, hinj⟩ := exists_upright_band hΦ hcharts hn hLc hnγ
  obtain ⟨fd, hfd, hfdn, -⟩ := id hn
  have hin : ∀ z : Circle, (en (z, 0) : M) ∈ range fd := fun z => by
    rw [hfdn]
    exact (henr.le ⟨z, rfl⟩).1
  obtain ⟨d, hd, hdt, -, hdr⟩ := exists_thickDisc_of_band hh hreg hen
    (g := ⟨fun z => ⟨en (z, 0), show h _ ≤ t from le_of_eq (en (z, 0)).2⟩,
      ((continuous_subtype_val.comp (hen.continuous.comp (by fun_prop))).subtype_mk _)⟩)
    (fun z => rfl) (by
      have : ContractibleSpace (closedBall (0 : ℂ) 1) := Circle.contractibleSpace_closedBall
      let back : C(Circle, closedBall (0 : ℂ) 1) := ⟨fun z => hfd.toHomeomorph.symm ⟨_, hin z⟩,
        hfd.toHomeomorph.symm.continuous.comp
          ((continuous_subtype_val.comp (hen.continuous.comp (by fun_prop))).subtype_mk _)⟩
      convert (Circle.nullhomotopic_of_contractibleSpace back).comp_right
        (⟨fun z => ⟨fd z, show h (fd z) ≤ t from hnA (hfdn ▸ mem_range_self z)⟩,
          hfd.continuous.subtype_mk _⟩ : C(closedBall (0 : ℂ) 1, ↥(h ⁻¹' Iic t))) using 1
      ext z
      exact (congrArg Subtype.val (hfd.toHomeomorph.apply_symm_apply ⟨_, hin z⟩)).symm)
  let c : Circle → M := fun z => d ((z : ℂ), 0)
  have hc : IsEmbedding c :=
    (hd.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).comp Circle.isEmbedding_coe
  obtain ⟨ζ, κ, hκ, hend, hchord, hopen⟩ := exists_chord_cap hΦ hc (hdr.trans henr) hinj
  -- the slide
  set C : Set M := Φ '' {z | bandGauge z = 1}
  have hgH : ∀ z, bandGauge z = 1 → z ∉ (bandData Λ).holes := fun z hz =>
    notMem_holes_of_bandGauge_eq h10 hz
  have hcpt : IsCompact {z : ℝ × ℝ | bandGauge z = 1} := by
    rw [← range_bandPoint]
    exact isCompact_range continuous_bandPoint
  have hC : IsClosed C := (hcpt.image_of_continuousOn (hΦ.continuousOn.mono hgH)).isClosed
  obtain ⟨f, hf, hfC, hfcap⟩ := exists_isotopicThrough_cap hd hC ζ hκ fun z hz hzC => by
    obtain ⟨q, hq, hqe⟩ := hzC
    have hz1 : ‖z‖ = 1 := (hdt (z, 0)).1 (hqe ▸ (apply_mem_band hΦ (hgH q hq)).1)
    refine ⟨hz1, hend ⟨z, mem_sphere_zero_iff_norm.2 hz1⟩ ?_⟩
    have hqn : Φ q ∈ n ∩ h ⁻¹' {t} := by
      rw [hqe, ← henr, ← hdr]
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz1⟩, rfl⟩
    obtain ⟨k, hk⟩ := (hΦ.preimage_upright q (hgH q hq)).1 hqn
    have hb := abs_le.1 (abs_le_of_bandGauge_le (le_of_eq hq)).1
    obtain rfl : k = 1 := by
      have : |(((k - 1 : ℤ)) : ℝ)| < 1 := by
        push_cast; exact abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
    have hq2 : q.2 = 1 / 4 ∨ q.2 = 3 / 4 := by
      have hq1 : bandGauge q = 1 := hq
      simp [bandGauge, hk] at hq1
      rcases hq1 with h' | h'
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    show d (z, 0) = _ ∨ d (z, 0) = _
    rw [← hqe]
    rcases hq2 with h' | h'
    · exact Or.inl (congrArg Φ (Prod.ext (by simpa using hk) h'))
    · exact Or.inr (congrArg Φ (Prod.ext (by simpa using hk) h'))
  obtain ⟨hcover, -, -⟩ := band_cut hΦ hγL
  have hCin : ∀ x ∈ C, x ∈ h ⁻¹' {t} ∧ x ∉ γ ∪ Φ '' bandInner Λ := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨(apply_mem_band hΦ (hgH q hq)).1, fun hbad => ?_⟩
    exact (hcover.ge (Or.inr hbad)).2 ⟨q, hq, rfl⟩
  have hgoal : ∀ u, f (δ u : M) ∈ h ⁻¹' {t} ∧ f (δ u : M) ∉ γ ∪ Φ '' bandInner Λ := fun u => by
    rcases halfLoop_cases hτ u with hu | ⟨hu, huy⟩
    · have hmem : (δ u : M) ∈ C := ⟨_, hu, rfl⟩
      rw [show f (δ u : M) = δ u from hfC hmem]
      exact hCin _ hmem
    obtain ⟨z, hz, hzκ⟩ := hchord _ huy
    obtain ⟨w, hw, hwκ, hfw⟩ := hfcap z (Circle.norm_coe z) hzκ
    have hδz : (δ u : M) = d ((z : ℂ), 0) := by
      show Φ (halfLoop τ u) = c z
      rw [hz]
      exact congrArg Φ (Prod.ext hu rfl)
    rw [hδz, hfw]
    have hwn : d (w, 0) ∈ n ∩ h ⁻¹' {t} := by
      rw [← henr, ← hdr]
      exact ⟨⟨w, mem_sphere_zero_iff_norm.2 hw⟩, rfl⟩
    refine ⟨hwn.2, ?_⟩
    rintro (hbad | ⟨q, ⟨⟨v, hv, hvlt⟩, hqH⟩, hqe⟩)
    · exact hnγ.notMem_of_mem_left hwn.1 hbad
    have hqH' := add_intShift_notMem_holes (Λ.neg_mem hv) hqH
    have hq' := apply_add_intShift hΦ (Λ.neg_mem hv) hqH
    obtain ⟨k, hk⟩ := (hΦ.preimage_upright _ hqH').1 (by rw [hq', hqe]; exact hwn)
    set q' := q + intShift (-v)
    have hlt : bandGauge q' < 1 := by
      convert hvlt using 2; ext <;> simp [q'] <;> ring
    have hb := abs_le.1 (abs_le_of_bandGauge_le hlt.le).1
    obtain rfl : k = 1 := by
      have : |(((k - 1 : ℤ)) : ℝ)| < 1 := by
        push_cast; exact abs_lt.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast this))
    have hy : q'.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
      simp [bandGauge, hk] at hlt
      have := abs_lt.1 (show |q'.2 - 2⁻¹| < 1 / 4 by linarith)
      norm_num at this ⊢
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have := hopen _ hy ⟨w, mem_sphere_zero_iff_norm.2 hw⟩ (by
      show d (w, 0) = _
      rw [← hqe, ← hq']
      exact congrArg Φ (Prod.ext (by simpa using hk) rfl))
    exact absurd hwκ (not_le.2 this)
  have himg : ∀ x ∈ γ, ∃ u, k₁ x = δ u := fun x hx => by
    obtain ⟨u, rfl⟩ := hmid.ge hx
    obtain ⟨v, hv⟩ := hH1.le (mem_image_of_mem _ (mem_range_self u))
    exact ⟨v, by rw [hk₁L _ (e₀ (u, 0)).2]; exact congrArg Subtype.val hv.symm⟩
  refine ⟨f * k₁, by simpa using hf.mul hk₁, ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := himg x hx
    show f (k₁ x) ∈ _
    rw [hu]
    exact (hgoal u).1
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu⟩ := himg x hx
    show f (k₁ x) ∉ _
    rw [hu]
    exact (hgoal u).2

end Manifold3.SeifertIsotopy
