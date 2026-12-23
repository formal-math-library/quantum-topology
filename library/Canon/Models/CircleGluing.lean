import Canon.Geometry.Manifold.Topological.EmbeddingCategory
import Canon.Models.Circle
import Mathlib.Analysis.Normed.Group.AddCircle


open Topology Set CategoryTheory MonoidalCategory

noncomputable section

namespace TopMfld.CircleModel

local instance factTwelve' : Fact (0 < (12 : ℝ)) := ⟨by norm_num⟩

def coord : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)

def sq (s : ℝ) : ℝ := s / (1 + |s|)

theorem one_add_abs_pos (s : ℝ) : 0 < 1 + |s| := by positivity

theorem strictMono_sq : StrictMono sq := fun a b h ↦ by
  simp only [sq]
  rw [div_lt_div_iff₀ (one_add_abs_pos a) (one_add_abs_pos b)]
  rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]; nlinarith
  · linarith
  · rw [abs_of_neg ha, abs_of_nonneg hb]; nlinarith
  · rw [abs_of_neg ha, abs_of_neg hb]; nlinarith

theorem continuous_sq : Continuous sq :=
  continuous_id.div (continuous_const.add continuous_abs) fun s ↦ (one_add_abs_pos s).ne'

theorem sq_neg (s : ℝ) : sq (-s) = -sq s := by
  simp only [sq, abs_neg, neg_div]

theorem abs_sq (s : ℝ) : |sq s| = |s| / (1 + |s|) := by
  rw [sq, abs_div, abs_of_pos (one_add_abs_pos s)]

theorem abs_sq_lt_one (s : ℝ) : |sq s| < 1 := by
  rw [abs_sq, div_lt_one (one_add_abs_pos s)]; linarith

theorem abs_sq_lt_half {s : ℝ} (hs : |s| < 1) : |sq s| < 1 / 2 := by
  rw [abs_sq, div_lt_iff₀ (one_add_abs_pos s)]; linarith

theorem abs_sq_lt_third {s : ℝ} (hs : |s| < 1 / 2) : |sq s| < 1 / 3 := by
  rw [abs_sq, div_lt_iff₀ (one_add_abs_pos s)]; linarith

theorem half_lt_abs_sq {s : ℝ} (hs : 1 < |s|) : 1 / 2 < |sq s| := by
  rw [abs_sq, lt_div_iff₀ (one_add_abs_pos s)]; linarith

theorem third_lt_abs_sq {s : ℝ} (hs : 1 / 2 < |s|) : 1 / 3 < |sq s| := by
  rw [abs_sq, lt_div_iff₀ (one_add_abs_pos s)]; linarith

theorem sq_pos {s : ℝ} (hs : 0 < s) : 0 < sq s := div_pos hs (one_add_abs_pos s)

def up (s : ℝ) : ℝ := 1 + Real.exp s

def down (s : ℝ) : ℝ := -(1 + Real.exp (-s))

theorem strictMono_up : StrictMono up := fun a b h ↦ by
  simp only [up, add_lt_add_iff_left, Real.exp_lt_exp]; exact h

theorem strictMono_down : StrictMono down := fun a b h ↦ by
  simp only [down, neg_lt_neg_iff, add_lt_add_iff_left, Real.exp_lt_exp]; linarith

theorem continuous_up : Continuous up := continuous_const.add Real.continuous_exp

theorem continuous_down : Continuous down :=
  (continuous_const.add (Real.continuous_exp.comp continuous_neg)).neg

theorem one_lt_up (s : ℝ) : 1 < up s := by simp only [up]; linarith [Real.exp_pos s]

theorem down_lt (s : ℝ) : down s < -1 := by simp only [down]; linarith [Real.exp_pos (-s)]

theorem down_eq (s : ℝ) : down s = -up (-s) := rfl

theorem isOpenEmbedding_of_strictMono {u : ℝ → ℝ} (hu : StrictMono u) (hc : Continuous u) :
    IsOpenEmbedding u := by
  refine .of_continuous_injective_isOpenMap hc hu.injective fun s hs ↦ ?_
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hs x hx
  refine ⟨Set.Ioo (u (x - ε / 2)) (u (x + ε / 2)), fun y hy ↦ ?_, isOpen_Ioo,
    hu (by linarith), hu (by linarith)⟩
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (by linarith) hc.continuousOn
    (Set.Ioo_subset_Icc_self hy)
  refine ⟨z, hball ?_, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hz.1, hz.2]

theorem isOpenEmbedding_sumElim_of_ne {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → ℝ} {q : Y → ℝ} (hp : IsOpenEmbedding p) (hq : IsOpenEmbedding q)
    (hne : ∀ x y, p x ≠ q y) : IsOpenEmbedding (Sum.elim p q) := by
  refine .of_continuous_injective_isOpenMap (hp.continuous.sumElim hq.continuous) ?_
    (hp.isOpenMap.sumElim hq.isOpenMap)
  rintro (x | x) (y | y) h
  · exact congrArg _ (hp.injective h)
  · exact (hne x y h).elim
  · exact (hne y x h.symm).elim
  · exact congrArg _ (hq.injective h)

theorem isOpenEmbedding_coe_comp {X : Type*} [TopologicalSpace X] {p : X → ℝ}
    (hp : IsOpenEmbedding p) (c : ℝ) (hc : ∀ x, p x ∈ Ioo c (c + 12)) :
    IsOpenEmbedding fun x ↦ ((p x : ℝ) : S1) := by
  refine .of_continuous_injective_isOpenMap ((AddCircle.continuous_mk' 12).comp hp.continuous)
    (fun x y h ↦ hp.injective ?_) (QuotientAddGroup.isOpenMap_coe.comp hp.isOpenMap)
  obtain ⟨k, hk⟩ := exists_int_of_coe_eq h
  have h1 := hc x
  have h2 := hc y
  have k1 : (k : ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have k2 : (-1 : ℝ) < k := by linarith [h1.1, h1.2, h2.1, h2.2]
  have : k = 0 := by
    have a : k < 1 := by exact_mod_cast k1
    have b : -1 < k := by exact_mod_cast k2
    omega
  subst this
  simp only [Int.cast_zero, mul_zero] at hk
  linarith

def arcEmb (P : ℝ → ℝ) (hP : StrictMono P) (hc : Continuous P) (c : ℝ)
    (hr : ∀ s, P s ∈ Ioo c (c + 12)) : euclidean 1 ⟶ circle :=
  homMk (M := euclidean 1) (N := circle) (fun x ↦ ((P (coord x) : ℝ) : S1))
    (isOpenEmbedding_coe_comp ((isOpenEmbedding_of_strictMono hP hc).comp coord.isOpenEmbedding)
      c fun _ ↦ hr _)

def arcEmb₂ (P Q : ℝ → ℝ) (hP : StrictMono P) (hQ : StrictMono Q) (hcP : Continuous P)
    (hcQ : Continuous Q) (hPQ : ∀ s t, P s < Q t) (c : ℝ) (hrP : ∀ s, P s ∈ Ioo c (c + 12))
    (hrQ : ∀ s, Q s ∈ Ioo c (c + 12)) : euclidean 1 ⊗ euclidean 1 ⟶ circle :=
  homMk (M := euclidean 1 ⊗ euclidean 1) (N := circle)
    (fun z ↦ ((Sum.elim (P ∘ coord) (Q ∘ coord) z : ℝ) : S1))
    (isOpenEmbedding_coe_comp (isOpenEmbedding_sumElim_of_ne
      ((isOpenEmbedding_of_strictMono hP hcP).comp coord.isOpenEmbedding)
      ((isOpenEmbedding_of_strictMono hQ hcQ).comp coord.isOpenEmbedding)
      fun _ _ ↦ (hPQ _ _).ne) c fun z ↦ by rcases z with z | z; exacts [hrP _, hrQ _])

def collarFun (x : S1) : ℝ := ‖x‖ / 3 - 1

theorem norm_coe {t : ℝ} (ht : |t| ≤ 6) : ‖((t : ℝ) : S1)‖ = |t| :=
  (AddCircle.norm_coe_eq_abs_iff (p := (12 : ℝ)) (by norm_num)).2 (by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 12)]; linarith)

theorem collarFun_mem (x : S1) : collarFun x ∈ Icc (-1 : ℝ) 1 := by
  have h := AddCircle.norm_le_half_period (p := (12 : ℝ)) (x := x) (by norm_num)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 12)] at h
  exact ⟨by simp only [collarFun]; linarith [norm_nonneg x], by simp only [collarFun]; linarith⟩

def collar : C(circle, Icc (-1 : ℝ) 1) :=
  ⟨fun x ↦ ⟨collarFun x, collarFun_mem x⟩, by
    refine Continuous.subtype_mk ?_ _
    change Continuous fun x : S1 ↦ ‖x‖ / 3 - 1
    fun_prop⟩

theorem collar_coe {t : ℝ} (ht : |t| ≤ 6) :
    (collar (((t : ℝ) : S1) : circle) : ℝ) = |t| / 3 - 1 := by
  change collarFun ((t : ℝ) : S1) = _
  rw [collarFun, norm_coe ht]

theorem collar_six {r : ℝ} (hr : |r| ≤ 1) :
    (collar (((6 * r : ℝ) : S1) : circle) : ℝ) = 2 * |r| - 1 := by
  rw [collar_coe (by rw [abs_mul]; norm_num; linarith), abs_mul]; norm_num; ring

theorem collar_six_add {r : ℝ} (hr : |r| ≤ 1) :
    (collar (((6 + 6 * r : ℝ) : S1) : circle) : ℝ) = 1 - 2 * |r| := by
  rcases le_or_gt r 0 with h | h
  · have h' : -1 ≤ r := (abs_le.1 hr).1
    rw [collar_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos h,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 6 + 6 * r)]
    ring
  · have e : ((6 + 6 * r : ℝ) : S1) = ((6 * r - 6 : ℝ) : S1) := by
      rw [← coe_sub_twelve (6 + 6 * r)]; congr 1; ring
    have h' : r ≤ 1 := (abs_le.1 hr).2
    rw [e, collar_coe (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith),
      abs_of_pos h]
    ring

def sqInv (r : ℝ) : ℝ := r / (1 - |r|)

theorem sqInv_sq (s : ℝ) : sqInv (sq s) = s := by
  have h := one_add_abs_pos s
  rw [sqInv, abs_sq, sq]
  have h2 : 1 - |s| / (1 + |s|) = 1 / (1 + |s|) := by field_simp; ring
  rw [h2]
  field_simp

theorem sq_sqInv {r : ℝ} (hr : |r| < 1) : sq (sqInv r) = r := by
  have h : 0 < 1 - |r| := by linarith
  have ha : |sqInv r| = |r| / (1 - |r|) := by rw [sqInv, abs_div, abs_of_pos h]
  rw [sq, ha, sqInv]
  have h2 : 1 + |r| / (1 - |r|) = 1 / (1 - |r|) := by field_simp; ring
  rw [h2]
  field_simp

theorem continuous_sqInv : Continuous fun r : Ioo (-1 : ℝ) 1 ↦ sqInv r :=
  continuous_subtype_val.div (continuous_const.sub (continuous_abs.comp continuous_subtype_val))
    fun r ↦ (sub_pos.2 (abs_lt.2 r.2)).ne'

def sqHomeo : ℝ ≃ₜ Ioo (-1 : ℝ) 1 where
  toFun s := ⟨sq s, abs_lt.1 (abs_sq_lt_one s)⟩
  invFun r := sqInv r
  left_inv s := sqInv_sq s
  right_inv r := Subtype.ext (sq_sqInv (abs_lt.2 r.2))
  continuous_toFun := continuous_sq.subtype_mk _
  continuous_invFun := continuous_sqInv

abbrev Fib : Type := PUnit.{1} ⊕ PUnit.{1}

def cylCoord : (euclidean 1 ⊗ euclidean 1 : TopMfld 1) ≃ₜ Fib × Ioo (-1 : ℝ) 1 :=
  (Homeomorph.sumCongr ((coord.trans sqHomeo).trans (Homeomorph.punitProd _).symm)
    (((coord.trans (Homeomorph.neg ℝ)).trans sqHomeo).trans
      (Homeomorph.punitProd _).symm)).trans (Homeomorph.sumProdDistrib).symm

theorem cylCoord_inl (w : EuclideanSpace ℝ (Fin 1)) :
    cylCoord (Sum.inl w) = (Sum.inl PUnit.unit, sqHomeo (coord w)) := rfl

theorem cylCoord_inr (w : EuclideanSpace ℝ (Fin 1)) :
    cylCoord (Sum.inr w) = (Sum.inr PUnit.unit, sqHomeo (-coord w)) := rfl

def ιM : euclidean 1 ⟶ circle :=
  arcEmb (fun s ↦ 6 * sq s) (fun _ _ h ↦ by have := strictMono_sq h; linarith)
    (continuous_const.mul continuous_sq) (-6) fun s ↦ by
      have := abs_lt.1 (abs_sq_lt_one s); constructor <;> linarith

def ιP : euclidean 1 ⟶ circle :=
  arcEmb (fun s ↦ 6 + 6 * sq s) (fun _ _ h ↦ by have := strictMono_sq h; linarith)
    (continuous_const.add (continuous_const.mul continuous_sq)) 0 fun s ↦ by
      have := abs_lt.1 (abs_sq_lt_one s); constructor <;> linarith

def ιC : euclidean 1 ⊗ euclidean 1 ⟶ circle :=
  arcEmb₂ (fun s ↦ 3 + 3 * sq s) (fun s ↦ 9 + 3 * sq s)
    (fun _ _ h ↦ by have := strictMono_sq h; linarith)
    (fun _ _ h ↦ by have := strictMono_sq h; linarith)
    (continuous_const.add (continuous_const.mul continuous_sq))
    (continuous_const.add (continuous_const.mul continuous_sq))
    (fun s t ↦ by
      have := abs_lt.1 (abs_sq_lt_one s); have := abs_lt.1 (abs_sq_lt_one t); linarith) 0
    (fun s ↦ by have := abs_lt.1 (abs_sq_lt_one s); constructor <;> linarith)
    (fun s ↦ by have := abs_lt.1 (abs_sq_lt_one s); constructor <;> linarith)

theorem collar_ιC_inl (w : EuclideanSpace ℝ (Fin 1)) :
    (collar (ιC (Sum.inl w)) : ℝ) = sq (coord w) := by
  have := abs_lt.1 (abs_sq_lt_one (coord w))
  change (collar (((3 + 3 * sq (coord w) : ℝ) : S1) : circle) : ℝ) = _
  rw [collar_coe (by rw [abs_le]; constructor <;> linarith), abs_of_pos (by linarith)]; ring

theorem collar_ιC_inr (w : EuclideanSpace ℝ (Fin 1)) :
    (collar (ιC (Sum.inr w)) : ℝ) = -sq (coord w) := by
  have := abs_lt.1 (abs_sq_lt_one (coord w))
  have e : ((9 + 3 * sq (coord w) : ℝ) : S1) = ((3 * sq (coord w) - 3 : ℝ) : S1) := by
    rw [← coe_sub_twelve (9 + 3 * sq (coord w))]; congr 1; ring
  change (collar (((9 + 3 * sq (coord w) : ℝ) : S1) : circle) : ℝ) = _
  rw [e, collar_coe (by rw [abs_le]; constructor <;> linarith), abs_of_neg (by linarith)]; ring

theorem exists_rep (a : ℝ) (x : S1) : ∃ t ∈ Ico a (a + 12), ((t : ℝ) : S1) = x := by
  have hx : x ∈ ((↑) : ℝ → S1) '' Ico a (a + 12) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  exact hx

theorem range_ιM : Set.range ιM = {x | (collar x : ℝ) < 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (collar (((6 * sq (coord y) : ℝ) : S1) : circle) : ℝ) < 1
    rw [collar_six (abs_sq_lt_one _).le]; linarith [abs_sq_lt_one (coord y)]
  · intro hx
    obtain ⟨t, ht, rfl⟩ := exists_rep (-6) x
    have h6 : |t| ≤ 6 := abs_le.2 ⟨ht.1, by linarith [ht.2]⟩
    have hx' : (collar (((t : ℝ) : S1) : circle) : ℝ) < 1 := hx
    rw [collar_coe h6] at hx'
    have hr : |t / 6| < 1 := by rw [abs_div]; norm_num; linarith
    refine ⟨coord.symm (sqInv (t / 6)), ?_⟩
    change (((6 * sq (coord (coord.symm (sqInv (t / 6)))) : ℝ) : S1)) = _
    rw [Homeomorph.apply_symm_apply, sq_sqInv hr]; congr 1; ring

theorem range_ιP : Set.range ιP = {x | -1 < (collar x : ℝ)} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change -1 < (collar (((6 + 6 * sq (coord y) : ℝ) : S1) : circle) : ℝ)
    rw [collar_six_add (abs_sq_lt_one _).le]; linarith [abs_sq_lt_one (coord y)]
  · intro hx
    obtain ⟨t, ht, rfl⟩ := exists_rep 0 x
    have ht0 : t ≠ 0 := by
      rintro rfl
      have hx' : -1 < (collar (((0 : ℝ) : S1) : circle) : ℝ) := hx
      rw [collar_coe (by norm_num)] at hx'
      norm_num at hx'
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hr : |(t - 6) / 6| < 1 := by
      rw [abs_lt]; constructor
      · rw [lt_div_iff₀ (by norm_num)]; linarith
      · rw [div_lt_iff₀ (by norm_num)]; linarith [ht.2]
    refine ⟨coord.symm (sqInv ((t - 6) / 6)), ?_⟩
    change (((6 + 6 * sq (coord (coord.symm (sqInv ((t - 6) / 6)))) : ℝ) : S1)) = _
    rw [Homeomorph.apply_symm_apply, sq_sqInv hr]; congr 1; ring

theorem range_ιC : Set.range ιC = {x | (collar x : ℝ) ∈ Ioo (-1) 1} := by
  ext x
  constructor
  · rintro ⟨y | y, rfl⟩
    · change (collar (ιC (Sum.inl y)) : ℝ) ∈ Ioo (-1) 1
      rw [collar_ιC_inl]; exact abs_lt.1 (abs_sq_lt_one _)
    · change (collar (ιC (Sum.inr y)) : ℝ) ∈ Ioo (-1) 1
      rw [collar_ιC_inr]; have := abs_lt.1 (abs_sq_lt_one (coord y)); constructor <;> linarith
  · intro hx
    obtain ⟨t, ht, rfl⟩ := exists_rep 0 x
    have hx' : (collar (((t : ℝ) : S1) : circle) : ℝ) ∈ Ioo (-1) 1 := hx
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [collar_coe (by norm_num)] at hx'
      norm_num at hx'
    have ht6 : t ≠ 6 := by
      rintro rfl
      rw [collar_coe (by norm_num)] at hx'
      norm_num at hx'
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    rcases lt_or_gt_of_ne ht6 with h | h
    · have hr : |(t - 3) / 3| < 1 := by
        rw [abs_lt]; constructor
        · rw [lt_div_iff₀ (by norm_num)]; linarith
        · rw [div_lt_iff₀ (by norm_num)]; linarith
      refine ⟨Sum.inl (coord.symm (sqInv ((t - 3) / 3))), ?_⟩
      change (((3 + 3 * sq (coord (coord.symm (sqInv ((t - 3) / 3)))) : ℝ) : S1)) = _
      rw [Homeomorph.apply_symm_apply, sq_sqInv hr]; congr 1; ring
    · have hr : |(t - 9) / 3| < 1 := by
        rw [abs_lt]; constructor
        · rw [lt_div_iff₀ (by norm_num)]; linarith
        · rw [div_lt_iff₀ (by norm_num)]; linarith [ht.2]
      refine ⟨Sum.inr (coord.symm (sqInv ((t - 9) / 3))), ?_⟩
      change (((9 + 3 * sq (coord (coord.symm (sqInv ((t - 9) / 3)))) : ℝ) : S1)) = _
      rw [Homeomorph.apply_symm_apply, sq_sqInv hr]; congr 1; ring

def triv : {x : circle // (collar x : ℝ) ∈ Ioo (-1) 1} ≃ₜ Fib × Ioo (-1 : ℝ) 1 :=
  (Homeomorph.setCongr range_ιC.symm).trans (ιC.2.isEmbedding.toHomeomorph.symm.trans cylCoord)

theorem triv_ιC (z : (euclidean 1 ⊗ euclidean 1 : TopMfld 1))
    (h : (collar (ιC z) : ℝ) ∈ Ioo (-1) 1) : triv ⟨ιC z, h⟩ = cylCoord z := by
  change cylCoord (ιC.2.isEmbedding.toHomeomorph.symm ⟨ιC z, _⟩) = cylCoord z
  congr 1
  exact ιC.2.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)

theorem triv_snd (x : {x : circle // (collar x : ℝ) ∈ Ioo (-1) 1}) :
    ((triv x).2 : ℝ) = collar x.1 := by
  obtain ⟨z, hz⟩ : x.1 ∈ Set.range ιC := range_ιC ▸ x.2
  obtain ⟨x, hx⟩ := x
  subst hz
  rw [triv_ιC]
  rcases z with w | w
  · rw [cylCoord_inl, collar_ιC_inl]; rfl
  · rw [cylCoord_inr, collar_ιC_inr]
    change sq (-coord w) = _
    rw [sq_neg]

theorem segment_lt (t : unitInterval) {a a' b b' : ℝ} (ha : a < a') (hb : b < b') :
    (1 - t) * a + t * b < (1 - t) * a' + t * b' := by
  rcases eq_or_lt_of_le t.2.2 with h | h
  · rw [h]; linarith
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 ha), mul_nonneg t.2.1 (sub_pos.2 hb).le]

theorem isOpenEmbedding_segment (t : unitInterval) {u v : ℝ → ℝ} (hu : StrictMono u)
    (hv : StrictMono v) (hcu : Continuous u) (hcv : Continuous v) :
    IsOpenEmbedding fun s ↦ (1 - t) * u s + t * v s :=
  isOpenEmbedding_of_strictMono (fun _ _ h ↦ segment_lt t (hu h) (hv h)) (by fun_prop)

theorem joined_id_of_coord (f : euclidean 1 ⟶ euclidean 1) {u : ℝ → ℝ}
    (hf : ∀ x, coord (f x) = u (coord x)) (hu : StrictMono u) (hc : Continuous u) :
    Joined f (𝟙 _) := by
  let F : C(unitInterval × EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1)) :=
    ⟨fun p ↦ coord.symm ((1 - p.1) * u (coord p.2) + p.1 * coord p.2), by fun_prop⟩
  refine ⟨{ toFun := fun t ↦ ⟨F.curry t, coord.symm.isOpenEmbedding.comp
              ((isOpenEmbedding_segment t hu strictMono_id hc continuous_id).comp
                coord.isOpenEmbedding)⟩
            continuous_toFun := F.curry.continuous.subtype_mk _
            source' := ?_
            target' := ?_ }⟩
  · refine TopMfld.hom_ext fun x ↦ ?_
    change coord.symm ((1 - 0) * u (coord x) + 0 * coord x) = f x
    rw [← hf]
    simp only [sub_zero, one_mul, zero_mul, add_zero, Homeomorph.symm_apply_apply]
  · refine TopMfld.hom_ext fun x ↦ ?_
    change coord.symm ((1 - 1) * u (coord x) + 1 * coord x) = x
    simp only [sub_self, zero_mul, one_mul, zero_add, Homeomorph.symm_apply_apply]

theorem joined_circle {X : TopMfld 1} (f g : X ⟶ circle) (pf pg : X → ℝ) (hpf : Continuous pf)
    (hpg : Continuous pg) (hf : ∀ x, f x = ((pf x : ℝ) : S1)) (hg : ∀ x, g x = ((pg x : ℝ) : S1))
    (h : ∀ t : unitInterval, ∃ F : X → ℝ, IsOpenEmbedding F ∧
      ∀ x, F x = (1 - t) * pf x + t * pg x)
    (c : unitInterval → ℝ) (hc : ∀ t x, (1 - t) * pf x + t * pg x ∈ Ioo (c t) (c t + 12)) :
    Joined f g := by
  replace h (t : unitInterval) : IsOpenEmbedding fun x ↦ (1 - t) * pf x + t * pg x := by
    obtain ⟨F, hF, hFe⟩ := h t
    exact (funext hFe : F = _) ▸ hF
  let F : C(unitInterval × X, circle) :=
    ⟨fun p ↦ (((1 - p.1) * pf p.2 + p.1 * pg p.2 : ℝ) : S1),
      (AddCircle.continuous_mk' 12).comp (by fun_prop)⟩
  refine ⟨{ toFun := fun t ↦ ⟨F.curry t, isOpenEmbedding_coe_comp (h t) (c t) (hc t)⟩
            continuous_toFun := F.curry.continuous.subtype_mk _
            source' := ?_
            target' := ?_ }⟩
  · refine TopMfld.hom_ext fun x ↦ ?_
    change (((1 - 0) * pf x + 0 * pg x : ℝ) : S1) = f x
    rw [hf]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
  · refine TopMfld.hom_ext fun x ↦ ?_
    change (((1 - 1) * pf x + 1 * pg x : ℝ) : S1) = g x
    rw [hg]
    simp only [sub_self, zero_mul, one_mul, zero_add]

theorem abs_sq_sq (s : ℝ) : |sq (sq s)| < 1 / 2 := abs_sq_lt_half (abs_sq_lt_one s)

theorem abs_sq_sq_sq (s : ℝ) : |sq (sq (sq s))| < 1 / 3 := abs_sq_lt_third (abs_sq_sq s)

theorem sq_up (s : ℝ) : 1 / 2 < sq (up s) ∧ sq (up s) < 1 := by
  have hp : 0 < up s := by linarith [one_lt_up s]
  have h := half_lt_abs_sq (show 1 < |up s| by rw [abs_of_pos hp]; exact one_lt_up s)
  rw [abs_of_pos (sq_pos hp)] at h
  exact ⟨h, (abs_lt.1 (abs_sq_lt_one _)).2⟩

theorem sq_down (s : ℝ) : -1 < sq (down s) ∧ sq (down s) < -1 / 2 := by
  rw [down_eq, sq_neg]
  have := sq_up (-s)
  constructor <;> linarith

theorem sq_sq_up (s : ℝ) : 1 / 3 < sq (sq (up s)) ∧ sq (sq (up s)) < 1 / 2 := by
  have hu := sq_up s
  have hp : 0 < sq (up s) := by linarith
  have h := third_lt_abs_sq (show 1 / 2 < |sq (up s)| by rw [abs_of_pos hp]; exact hu.1)
  rw [abs_of_pos (sq_pos hp)] at h
  exact ⟨h, (abs_lt.1 (abs_sq_sq (up s))).2⟩

theorem sq_sq_down (s : ℝ) : -1 / 2 < sq (sq (down s)) ∧ sq (sq (down s)) < -1 / 3 := by
  rw [down_eq, sq_neg, sq_neg]
  have := sq_sq_up (-s)
  constructor <;> linarith

def emb (u : ℝ → ℝ) (hu : StrictMono u) (hc : Continuous u) : euclidean 1 ⟶ euclidean 1 :=
  homMk (M := euclidean 1) (N := euclidean 1) (fun x ↦ coord.symm (u (coord x)))
    (coord.symm.isOpenEmbedding.comp
      ((isOpenEmbedding_of_strictMono hu hc).comp coord.isOpenEmbedding))

theorem isOpenEmbedding_coord {u : ℝ → ℝ} (hu : StrictMono u) (hc : Continuous u) :
    IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin 1) ↦ u (coord x) :=
  (isOpenEmbedding_of_strictMono hu hc).comp coord.isOpenEmbedding

def actR : euclidean 1 ⊗ (euclidean 1 ⊗ euclidean 1) ⟶ euclidean 1 :=
  homMk (M := euclidean 1 ⊗ (euclidean 1 ⊗ euclidean 1)) (N := euclidean 1)
    (fun z ↦ coord.symm (Sum.elim (fun x ↦ sq (coord x))
      (Sum.elim (fun x ↦ up (coord x)) fun x ↦ down (coord x)) z))
    (coord.symm.isOpenEmbedding.comp (isOpenEmbedding_sumElim_of_ne
      (isOpenEmbedding_coord strictMono_sq continuous_sq)
      (isOpenEmbedding_sumElim_of_ne (isOpenEmbedding_coord strictMono_up continuous_up)
        (isOpenEmbedding_coord strictMono_down continuous_down)
        fun x y ↦ by have := one_lt_up (coord x); have := down_lt (coord y); linarith)
      fun x y ↦ by
        have := abs_lt.1 (abs_sq_lt_one (coord x))
        rcases y with y | y
        · have := one_lt_up (coord y); simp only [Sum.elim_inl]; linarith
        · have := down_lt (coord y); simp only [Sum.elim_inr]; linarith))

def actL : (euclidean 1 ⊗ euclidean 1) ⊗ euclidean 1 ⟶ euclidean 1 :=
  homMk (M := (euclidean 1 ⊗ euclidean 1) ⊗ euclidean 1) (N := euclidean 1)
    (fun z ↦ coord.symm (Sum.elim (Sum.elim (fun x ↦ down (coord x)) fun x ↦ up (coord x))
      (fun x ↦ sq (coord x)) z))
    (coord.symm.isOpenEmbedding.comp (isOpenEmbedding_sumElim_of_ne
      (isOpenEmbedding_sumElim_of_ne (isOpenEmbedding_coord strictMono_down continuous_down)
        (isOpenEmbedding_coord strictMono_up continuous_up)
        fun x y ↦ by have := one_lt_up (coord y); have := down_lt (coord x); linarith)
      (isOpenEmbedding_coord strictMono_sq continuous_sq)
      fun x y ↦ by
        have := abs_lt.1 (abs_sq_lt_one (coord y))
        rcases x with x | x
        · have := down_lt (coord x); simp only [Sum.elim_inl]; linarith
        · have := one_lt_up (coord x); simp only [Sum.elim_inr]; linarith))

def glue : euclidean 1 ⊗ euclidean 1 ⟶ circle :=
  arcEmb₂ (fun s ↦ 6 * sq (sq s)) (fun s ↦ 6 + 6 * sq (sq s))
    (fun _ _ h ↦ by have := strictMono_sq (strictMono_sq h); linarith)
    (fun _ _ h ↦ by have := strictMono_sq (strictMono_sq h); linarith)
    (continuous_const.mul (continuous_sq.comp continuous_sq))
    (continuous_const.add (continuous_const.mul (continuous_sq.comp continuous_sq)))
    (fun s t ↦ by
      have := abs_lt.1 (abs_sq_sq s); have := abs_lt.1 (abs_sq_sq t); linarith) (-3)
    (fun s ↦ by have := abs_lt.1 (abs_sq_sq s); constructor <;> linarith)
    (fun s ↦ by have := abs_lt.1 (abs_sq_sq s); constructor <;> linarith)

theorem collar_ιM (x : EuclideanSpace ℝ (Fin 1)) :
    (collar (ιM x) : ℝ) = 2 * |sq (coord x)| - 1 :=
  collar_six (abs_sq_lt_one _).le

theorem collar_ιP (x : EuclideanSpace ℝ (Fin 1)) :
    (collar (ιP x) : ℝ) = 1 - 2 * |sq (coord x)| :=
  collar_six_add (abs_sq_lt_one _).le

theorem fiberwise_actR : ∃ u : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1, StrictMono u ∧
    ∀ (y : (euclidean 1 ⊗ euclidean 1 : TopMfld 1)) (hy : (collar (ιC y) : ℝ) ∈ Ioo (-1) 1),
      ∃ h : (collar (ιM (actR (Sum.inr y))) : ℝ) ∈ Ioo (-1) 1,
        triv ⟨_, h⟩ = ((triv ⟨_, hy⟩).1, u (triv ⟨_, hy⟩).2) := by
  refine ⟨fun r ↦ ⟨2 * sq (up (sqInv r)) - 1, by have := sq_up (sqInv r); constructor <;> linarith⟩,
    fun a b hab ↦ ?_, fun y hy ↦ ?_⟩
  · have h : sqInv a < sqInv b := strictMono_sq.lt_iff_lt.1 (by
      rw [sq_sqInv (abs_lt.2 a.2), sq_sqInv (abs_lt.2 b.2)]; exact hab)
    change 2 * sq (up (sqInv a)) - 1 < 2 * sq (up (sqInv b)) - 1
    linarith [strictMono_sq (strictMono_up h)]
  rcases y with w | w
  · have hd := sq_up (coord w)
    have hr : |2 * sq (up (coord w)) - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have e : ιM (actR (Sum.inr (Sum.inl w))) =
        ιC (Sum.inl (coord.symm (sqInv (2 * sq (up (coord w)) - 1)))) := by
      change ((6 * sq (up (coord w)) : ℝ) : S1) =
        ((3 + 3 * sq (coord (coord.symm (sqInv (2 * sq (up (coord w)) - 1)))) : ℝ) : S1)
      rw [Homeomorph.apply_symm_apply, sq_sqInv hr]; congr 1; ring
    have hmem : (collar (ιC (Sum.inl (coord.symm (sqInv (2 * sq (up (coord w)) - 1))))) : ℝ) ∈
        Ioo (-1) 1 := by rw [collar_ιC_inl]; exact abs_lt.1 (abs_sq_lt_one _)
    refine ⟨by rw [e]; exact hmem, ?_⟩
    rw [show (⟨_, _⟩ : {x : circle // (collar x : ℝ) ∈ Ioo (-1) 1}) = ⟨_, hmem⟩ from
      Subtype.ext e]
    erw [triv_ιC, triv_ιC]
    refine Prod.ext rfl (Subtype.ext ?_)
    change sq (coord (coord.symm (sqInv (2 * sq (up (coord w)) - 1)))) =
      2 * sq (up (sqInv (sq (coord w)))) - 1
    rw [sqInv_sq, Homeomorph.apply_symm_apply, sq_sqInv hr]
  · have hd := sq_down (coord w)
    have hr : |2 * sq (down (coord w)) + 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have e : ιM (actR (Sum.inr (Sum.inr w))) =
        ιC (Sum.inr (coord.symm (sqInv (2 * sq (down (coord w)) + 1)))) := by
      change ((6 * sq (down (coord w)) : ℝ) : S1) =
        ((9 + 3 * sq (coord (coord.symm (sqInv (2 * sq (down (coord w)) + 1)))) : ℝ) : S1)
      rw [Homeomorph.apply_symm_apply, sq_sqInv hr,
        ← coe_sub_twelve (9 + 3 * (2 * sq (down (coord w)) + 1))]
      congr 1; ring
    have hmem : (collar (ιC (Sum.inr (coord.symm (sqInv (2 * sq (down (coord w)) + 1))))) : ℝ) ∈
        Ioo (-1) 1 := by
      rw [collar_ιC_inr]; have := abs_lt.1 (abs_sq_lt_one (coord (coord.symm
        (sqInv (2 * sq (down (coord w)) + 1))))); constructor <;> linarith
    refine ⟨by rw [e]; exact hmem, ?_⟩
    rw [show (⟨_, _⟩ : {x : circle // (collar x : ℝ) ∈ Ioo (-1) 1}) = ⟨_, hmem⟩ from
      Subtype.ext e]
    erw [triv_ιC, triv_ιC]
    refine Prod.ext rfl (Subtype.ext ?_)
    change sq (-coord (coord.symm (sqInv (2 * sq (down (coord w)) + 1)))) =
      2 * sq (up (sqInv (sq (-coord w)))) - 1
    rw [sqInv_sq, Homeomorph.apply_symm_apply, sq_neg, sq_sqInv hr, down_eq, sq_neg]
    ring

theorem fiberwise_actL : ∃ u : Ioo (-1 : ℝ) 1 → Ioo (-1 : ℝ) 1, StrictMono u ∧
    ∀ (y : (euclidean 1 ⊗ euclidean 1 : TopMfld 1)) (hy : (collar (ιC y) : ℝ) ∈ Ioo (-1) 1),
      ∃ h : (collar (ιP (actL (Sum.inl y))) : ℝ) ∈ Ioo (-1) 1,
        triv ⟨_, h⟩ = ((triv ⟨_, hy⟩).1, u (triv ⟨_, hy⟩).2) := by
  refine ⟨fun r ↦ ⟨1 + 2 * sq (down (sqInv r)),
    by have := sq_down (sqInv r); constructor <;> linarith⟩, fun a b hab ↦ ?_, fun y hy ↦ ?_⟩
  · have h : sqInv a < sqInv b := strictMono_sq.lt_iff_lt.1 (by
      rw [sq_sqInv (abs_lt.2 a.2), sq_sqInv (abs_lt.2 b.2)]; exact hab)
    change 1 + 2 * sq (down (sqInv a)) < 1 + 2 * sq (down (sqInv b))
    linarith [strictMono_sq (strictMono_down h)]
  rcases y with w | w
  · have hd := sq_down (coord w)
    have hr : |1 + 2 * sq (down (coord w))| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have e : ιP (actL (Sum.inl (Sum.inl w))) =
        ιC (Sum.inl (coord.symm (sqInv (1 + 2 * sq (down (coord w)))))) := by
      change ((6 + 6 * sq (down (coord w)) : ℝ) : S1) =
        ((3 + 3 * sq (coord (coord.symm (sqInv (1 + 2 * sq (down (coord w)))))) : ℝ) : S1)
      rw [Homeomorph.apply_symm_apply, sq_sqInv hr]; congr 1; ring
    have hmem : (collar (ιC (Sum.inl (coord.symm (sqInv (1 + 2 * sq (down (coord w))))))) : ℝ) ∈
        Ioo (-1) 1 := by rw [collar_ιC_inl]; exact abs_lt.1 (abs_sq_lt_one _)
    refine ⟨by rw [e]; exact hmem, ?_⟩
    rw [show (⟨_, _⟩ : {x : circle // (collar x : ℝ) ∈ Ioo (-1) 1}) = ⟨_, hmem⟩ from
      Subtype.ext e]
    erw [triv_ιC, triv_ιC]
    refine Prod.ext rfl (Subtype.ext ?_)
    change sq (coord (coord.symm (sqInv (1 + 2 * sq (down (coord w)))))) =
      1 + 2 * sq (down (sqInv (sq (coord w))))
    rw [sqInv_sq, Homeomorph.apply_symm_apply, sq_sqInv hr]
  · have hd := sq_up (coord w)
    have hr : |2 * sq (up (coord w)) - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have e : ιP (actL (Sum.inl (Sum.inr w))) =
        ιC (Sum.inr (coord.symm (sqInv (2 * sq (up (coord w)) - 1)))) := by
      change ((6 + 6 * sq (up (coord w)) : ℝ) : S1) =
        ((9 + 3 * sq (coord (coord.symm (sqInv (2 * sq (up (coord w)) - 1)))) : ℝ) : S1)
      rw [Homeomorph.apply_symm_apply, sq_sqInv hr]; congr 1; ring
    have hmem : (collar (ιC (Sum.inr (coord.symm (sqInv (2 * sq (up (coord w)) - 1))))) : ℝ) ∈
        Ioo (-1) 1 := by
      rw [collar_ιC_inr]; have := abs_lt.1 (abs_sq_lt_one (coord (coord.symm
        (sqInv (2 * sq (up (coord w)) - 1))))); constructor <;> linarith
    refine ⟨by rw [e]; exact hmem, ?_⟩
    rw [show (⟨_, _⟩ : {x : circle // (collar x : ℝ) ∈ Ioo (-1) 1}) = ⟨_, hmem⟩ from
      Subtype.ext e]
    erw [triv_ιC, triv_ιC]
    refine Prod.ext rfl (Subtype.ext ?_)
    change sq (-coord (coord.symm (sqInv (2 * sq (up (coord w)) - 1)))) =
      1 + 2 * sq (down (sqInv (sq (-coord w))))
    rw [sqInv_sq, Homeomorph.apply_symm_apply, sq_neg, sq_sqInv hr, down_eq, neg_neg, sq_neg]
    ring

theorem lt_actR (x : EuclideanSpace ℝ (Fin 1)) (y : (euclidean 1 ⊗ euclidean 1 : TopMfld 1)) :
    (collar (ιM (actR (Sum.inl x))) : ℝ) < collar (ιM (actR (Sum.inr y))) := by
  have h1 : |sq (coord (actR (Sum.inl x)))| < 1 / 2 := abs_sq_sq (coord x)
  have k1 := collar_ιM (actR (Sum.inl x))
  have k2 := collar_ιM (actR (Sum.inr y))
  rcases y with w | w
  · have h2 : 1 / 2 < |sq (coord (actR (Sum.inr (Sum.inl w))))| := by
      have := (sq_up (coord w)).1
      exact this.trans_le (le_abs_self _)
    linarith
  · have h2 : 1 / 2 < |sq (coord (actR (Sum.inr (Sum.inr w))))| := by
      have := (sq_down (coord w)).2
      exact (by linarith : (1 / 2 : ℝ) < -sq (down (coord w))).trans_le (neg_le_abs _)
    linarith

theorem lt_actL (y : (euclidean 1 ⊗ euclidean 1 : TopMfld 1)) (x : EuclideanSpace ℝ (Fin 1)) :
    (collar (ιP (actL (Sum.inl y))) : ℝ) < collar (ιP (actL (Sum.inr x))) := by
  have h1 : |sq (coord (actL (Sum.inr x)))| < 1 / 2 := abs_sq_sq (coord x)
  have k1 := collar_ιP (actL (Sum.inr x))
  have k2 := collar_ιP (actL (Sum.inl y))
  rcases y with w | w
  · have h2 : 1 / 2 < |sq (coord (actL (Sum.inl (Sum.inl w))))| := by
      have := (sq_down (coord w)).2
      exact (by linarith : (1 / 2 : ℝ) < -sq (down (coord w))).trans_le (neg_le_abs _)
    linarith
  · have h2 : 1 / 2 < |sq (coord (actL (Sum.inl (Sum.inr w))))| := by
      have := (sq_up (coord w)).1
      exact this.trans_le (le_abs_self _)
    linarith

theorem lt_glue (x y : EuclideanSpace ℝ (Fin 1)) :
    (collar (glue (Sum.inl x)) : ℝ) < collar (glue (Sum.inr y)) := by
  change (collar (((6 * sq (sq (coord x)) : ℝ) : S1) : circle) : ℝ) <
    collar (((6 + 6 * sq (sq (coord y)) : ℝ) : S1) : circle)
  rw [collar_six ((abs_sq_sq _).le.trans (by norm_num)), collar_six_add
    ((abs_sq_sq _).le.trans (by norm_num))]
  linarith [abs_sq_sq (coord x), abs_sq_sq (coord y)]

def a₁ (s : ℝ) : ℝ := 6 * sq (sq (sq s))
def a₂ (s : ℝ) : ℝ := 6 * sq (sq (up s))
def a₃ (s : ℝ) : ℝ := 6 * sq (sq (down s))
def a₄ (s : ℝ) : ℝ := 6 + 6 * sq (sq s)
def b₁ (s : ℝ) : ℝ := 6 * sq (sq s)
def b₂ (s : ℝ) : ℝ := 6 + 6 * sq (sq (down s))
def b₃ (s : ℝ) : ℝ := 6 * sq (sq (up s)) - 6
def b₄ (s : ℝ) : ℝ := 6 + 6 * sq (sq (sq s))

theorem strictMono_ab :
    StrictMono a₁ ∧ StrictMono a₂ ∧ StrictMono a₃ ∧ StrictMono a₄ ∧
      StrictMono b₁ ∧ StrictMono b₂ ∧ StrictMono b₃ ∧ StrictMono b₄ := by
  refine ⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_,
    fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩
  · have := strictMono_sq (strictMono_sq (strictMono_sq h)); simp only [a₁]; linarith
  · have := strictMono_sq (strictMono_sq (strictMono_up h)); simp only [a₂]; linarith
  · have := strictMono_sq (strictMono_sq (strictMono_down h)); simp only [a₃]; linarith
  · have := strictMono_sq (strictMono_sq h); simp only [a₄]; linarith
  · have := strictMono_sq (strictMono_sq h); simp only [b₁]; linarith
  · have := strictMono_sq (strictMono_sq (strictMono_down h)); simp only [b₂]; linarith
  · have := strictMono_sq (strictMono_sq (strictMono_up h)); simp only [b₃]; linarith
  · have := strictMono_sq (strictMono_sq (strictMono_sq h)); simp only [b₄]; linarith

theorem continuous_ab :
    Continuous a₁ ∧ Continuous a₂ ∧ Continuous a₃ ∧ Continuous a₄ ∧
      Continuous b₁ ∧ Continuous b₂ ∧ Continuous b₃ ∧ Continuous b₄ :=
  ⟨continuous_const.mul (continuous_sq.comp (continuous_sq.comp continuous_sq)),
    continuous_const.mul (continuous_sq.comp (continuous_sq.comp continuous_up)),
    continuous_const.mul (continuous_sq.comp (continuous_sq.comp continuous_down)),
    continuous_const.add (continuous_const.mul (continuous_sq.comp continuous_sq)),
    continuous_const.mul (continuous_sq.comp continuous_sq),
    continuous_const.add (continuous_const.mul (continuous_sq.comp
      (continuous_sq.comp continuous_down))),
    (continuous_const.mul (continuous_sq.comp (continuous_sq.comp continuous_up))).sub
      continuous_const,
    continuous_const.add (continuous_const.mul (continuous_sq.comp
      (continuous_sq.comp continuous_sq)))⟩

theorem bounds_ab (s : ℝ) :
    (-2 < a₁ s ∧ a₁ s < 2) ∧ (2 < a₂ s ∧ a₂ s < 3) ∧ (-3 < a₃ s ∧ a₃ s < -2) ∧
      (3 < a₄ s ∧ a₄ s < 9) ∧ (-3 < b₁ s ∧ b₁ s < 3) ∧ (3 < b₂ s ∧ b₂ s < 4) ∧
      (-4 < b₃ s ∧ b₃ s < -3) ∧ (4 < b₄ s ∧ b₄ s < 8) := by
  have h1 := abs_lt.1 (abs_sq_sq_sq s)
  have h2 := sq_sq_up s
  have h3 := sq_sq_down s
  have h4 := abs_lt.1 (abs_sq_sq s)
  simp only [a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

theorem seg_mem (t : unitInterval) {a b : ℝ} (ha : -3 < a ∧ a < 9) (hb : -4 < b ∧ b < 8) :
    (1 - t) * a + t * b ∈
      Ioo ((1 - (t : ℝ)) * (-3) + t * (-4)) ((1 - (t : ℝ)) * (-3) + t * (-4) + 12) :=
  ⟨segment_lt t ha.1 hb.1, by have := segment_lt t ha.2 hb.2; linarith⟩

theorem joined_coeq :
    Joined (actR ▷ (euclidean 1) ≫ glue)
      ((α_ (euclidean 1) (euclidean 1 ⊗ euclidean 1) (euclidean 1)).hom ≫
        (euclidean 1) ◁ actL ≫ glue) := by
  obtain ⟨m₁, m₂, m₃, m₄, n₁, n₂, n₃, n₄⟩ := strictMono_ab
  obtain ⟨c₁, c₂, c₃, c₄, d₁, d₂, d₃, d₄⟩ := continuous_ab
  refine joined_circle _ _
    (Sum.elim (Sum.elim (fun x ↦ a₁ (coord x))
      (Sum.elim (fun x ↦ a₂ (coord x)) fun x ↦ a₃ (coord x))) fun x ↦ a₄ (coord x))
    (Sum.elim (Sum.elim (fun x ↦ b₁ (coord x))
      (Sum.elim (fun x ↦ b₂ (coord x)) fun x ↦ b₃ (coord x))) fun x ↦ b₄ (coord x))
    ((((c₁.comp coord.continuous).sumElim ((c₂.comp coord.continuous).sumElim
      (c₃.comp coord.continuous))).sumElim (c₄.comp coord.continuous)))
    ((((d₁.comp coord.continuous).sumElim ((d₂.comp coord.continuous).sumElim
      (d₃.comp coord.continuous))).sumElim (d₄.comp coord.continuous)))
    (by rintro ((x | x | x) | x) <;> rfl) ?_ (fun t ↦ ?_)
    (fun t : unitInterval ↦ (1 - (t : ℝ)) * (-3) + t * (-4))
    (fun t ↦ ?_)
  · rintro ((x | x | x) | x)
    · rfl
    · rfl
    · change ((6 + 6 * sq (sq (up (coord x))) : ℝ) : S1) = ((b₃ (coord x) : ℝ) : S1)
      rw [← coe_sub_twelve (6 + 6 * sq (sq (up (coord x))))]; congr 1; simp only [b₃]; ring
    · rfl
  · have q (u v : ℝ → ℝ) (hu : StrictMono u) (hv : StrictMono v) (hcu : Continuous u)
        (hcv : Continuous v) :
        IsOpenEmbedding fun x : EuclideanSpace ℝ (Fin 1) ↦
          (1 - t) * u (coord x) + t * v (coord x) :=
      isOpenEmbedding_coord (u := fun s ↦ (1 - t) * u s + t * v s)
        (fun _ _ h ↦ segment_lt t (hu h) (hv h)) (by fun_prop)
    refine ⟨Sum.elim (Sum.elim (fun x ↦ (1 - t) * a₁ (coord x) + t * b₁ (coord x))
          (Sum.elim (fun x ↦ (1 - t) * a₂ (coord x) + t * b₂ (coord x))
            fun x ↦ (1 - t) * a₃ (coord x) + t * b₃ (coord x)))
          (fun x ↦ (1 - t) * a₄ (coord x) + t * b₄ (coord x)), ?_,
        by rintro ((x | x | x) | x) <;> rfl⟩
    refine isOpenEmbedding_sumElim_of_ne (isOpenEmbedding_sumElim_of_ne (q _ _ m₁ n₁ c₁ d₁)
      (isOpenEmbedding_sumElim_of_ne (q _ _ m₂ n₂ c₂ d₂) (q _ _ m₃ n₃ c₃ d₃) fun x y ↦ ?_)
      fun x y ↦ ?_) (q _ _ m₄ n₄ c₄ d₄) fun x y ↦ ?_
    · have bx := bounds_ab (coord x); have b_y := bounds_ab (coord y)
      exact (segment_lt t (by linarith [b_y.2.2.1.2, bx.2.1.1])
        (by linarith [b_y.2.2.2.2.2.2.1.2, bx.2.2.2.2.2.1.1])).ne'
    · have bx := bounds_ab (coord x)
      rcases y with y | y
      · have b_y := bounds_ab (coord y)
        exact (segment_lt t (by linarith [bx.1.2, b_y.2.1.1])
          (by linarith [bx.2.2.2.2.1.2, b_y.2.2.2.2.2.1.1])).ne
      · have b_y := bounds_ab (coord y)
        exact (segment_lt t (by linarith [b_y.2.2.1.2, bx.1.1])
          (by linarith [b_y.2.2.2.2.2.2.1.2, bx.2.2.2.2.1.1])).ne'
    · have b_y := bounds_ab (coord y)
      rcases x with x | x | x
      · have bx := bounds_ab (coord x)
        exact (segment_lt t (by linarith [bx.1.2, b_y.2.2.2.1.1])
          (by linarith [bx.2.2.2.2.1.2, b_y.2.2.2.2.2.2.2.1])).ne
      · have bx := bounds_ab (coord x)
        exact (segment_lt t (by linarith [bx.2.1.2, b_y.2.2.2.1.1])
          (by linarith [bx.2.2.2.2.2.1.2, b_y.2.2.2.2.2.2.2.1])).ne
      · have bx := bounds_ab (coord x)
        exact (segment_lt t (by linarith [bx.2.2.1.2, b_y.2.2.2.1.1])
          (by linarith [bx.2.2.2.2.2.2.1.2, b_y.2.2.2.2.2.2.2.1])).ne
  · rintro ((x | x | x) | x) <;> have b := bounds_ab (coord x)
    · exact seg_mem t (a := a₁ (coord x)) (b := b₁ (coord x))
        ⟨by linarith [b.1.1], by linarith [b.1.2]⟩
        ⟨by linarith [b.2.2.2.2.1.1], by linarith [b.2.2.2.2.1.2]⟩
    · exact seg_mem t (a := a₂ (coord x)) (b := b₂ (coord x))
        ⟨by linarith [b.2.1.1], by linarith [b.2.1.2]⟩
        ⟨by linarith [b.2.2.2.2.2.1.1], by linarith [b.2.2.2.2.2.1.2]⟩
    · exact seg_mem t (a := a₃ (coord x)) (b := b₃ (coord x))
        ⟨by linarith [b.2.2.1.1], by linarith [b.2.2.1.2]⟩
        ⟨by linarith [b.2.2.2.2.2.2.1.1], by linarith [b.2.2.2.2.2.2.1.2]⟩
    · exact seg_mem t (a := a₄ (coord x)) (b := b₄ (coord x))
        ⟨by linarith [b.2.2.2.1.1], by linarith [b.2.2.2.1.2]⟩
        ⟨by linarith [b.2.2.2.2.2.2.2.1], by linarith [b.2.2.2.2.2.2.2.2]⟩

theorem fib_locallyEuclidean (z : Fib) :
    ∃ U : TopologicalSpace.Opens Fib, z ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin (1 - 1))) :=
  ⟨⟨{z}, isOpen_discrete _⟩, Set.mem_singleton z,
    ⟨@Homeomorph.homeomorphOfUnique _ _ _ _ ⟨⟨⟨z, Set.mem_singleton z⟩⟩,
      fun a ↦ Subtype.ext (Set.mem_singleton_iff.1 a.2)⟩
      ⟨⟨0⟩, fun a ↦ PiLp.ext fun i ↦ absurd i.2
        (by simp only [Nat.add_one_sub_one, tsub_self, not_lt_zero, not_false_eq_true])⟩⟩⟩

theorem joined_actR_inl :
    Joined (homMk (N := euclidean 1 ⊗ (euclidean 1 ⊗ euclidean 1)) Sum.inl
      IsOpenEmbedding.inl ≫ actR) (𝟙 (euclidean 1)) :=
  joined_id_of_coord _ (u := sq) (fun _ ↦ rfl) strictMono_sq continuous_sq

theorem joined_actL_inr :
    Joined (homMk (N := (euclidean 1 ⊗ euclidean 1) ⊗ euclidean 1) Sum.inr
      IsOpenEmbedding.inr ≫ actL) (𝟙 (euclidean 1)) :=
  joined_id_of_coord _ (u := sq) (fun _ ↦ rfl) strictMono_sq continuous_sq

theorem exists_joined_glue_inl :
    ∃ e : euclidean 1 ⟶ euclidean 1, Joined e (𝟙 (euclidean 1)) ∧
      homMk (N := euclidean 1 ⊗ euclidean 1) Sum.inl IsOpenEmbedding.inl ≫ glue = e ≫ ιM :=
  ⟨emb sq strictMono_sq continuous_sq,
    joined_id_of_coord _ (fun _ ↦ rfl) strictMono_sq continuous_sq, hom_ext fun _ ↦ rfl⟩

theorem exists_joined_glue_inr :
    ∃ e : euclidean 1 ⟶ euclidean 1, Joined e (𝟙 (euclidean 1)) ∧
      homMk (N := euclidean 1 ⊗ euclidean 1) Sum.inr IsOpenEmbedding.inr ≫ glue = e ≫ ιP :=
  ⟨emb sq strictMono_sq continuous_sq,
    joined_id_of_coord _ (fun _ ↦ rfl) strictMono_sq continuous_sq, hom_ext fun _ ↦ rfl⟩

end TopMfld.CircleModel
