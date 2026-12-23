import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarNarrowing
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarPointProfile

/-!
# Models of patterns

A pattern of some function cut by ends has a model on equally spaced knots. Composed with the
interpolation through the knots of any family of that pattern it gives a family on the same sides
of the centres, so the family can be joined to it by convex combinations, and the knots can then
be slid to equally spaced ones.

## Main definitions

* `Canon.Bordism.CutPattern.model`: the function of a pattern on equally spaced knots.
* `Canon.Bordism.CutPattern.slide`: the family of the model on given knots.
* `Canon.Bordism.PointProfile.blend`: the convex combinations with the model.
-/

open CategoryTheory Set Filter Topology
open scoped ContDiff

namespace Canon.Bordism

variable {a b l : ℕ}

/-- A smooth increasing map taking equally spaced points to given knots. -/
theorem exists_knotInverse {N : ℕ} {c : Fin (N + 2) → ℝ} (hc : StrictMono c) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      ∀ i : Fin (N + 2), g (((i : ℕ) : ℝ) / (N + 1)) = c i := by
  have hm : StrictMono (knotMap c) := strictMono_of_deriv_pos (deriv_knotMap_pos hc)
  have hs : Function.Surjective (knotMap c) := fun y ↦ by
    have hp := knotSlope_pos hc
    set r := (y - knotMap c 0) / knotSlope c
    have e : knotSlope c * r = y - knotMap c 0 := by simp only [r]; field_simp
    have hmem : y ∈ Icc (knotMap c (-|r|)) (knotMap c |r|) := by
      have h₁ := knotSlope_mul_le hc (show (0 : ℝ) ≤ |r| from abs_nonneg r)
      have h₂ := knotSlope_mul_le hc (show -|r| ≤ (0 : ℝ) from neg_nonpos.2 (abs_nonneg r))
      have h₃ := mul_le_mul_of_nonneg_left (le_abs_self r) hp.le
      have h₄ := mul_le_mul_of_nonneg_left (neg_abs_le r) hp.le
      constructor <;> linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (neg_le_self (abs_nonneg r))
      (contDiff_knotMap c).continuous.continuousOn hmem
    exact ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hm.orderIsoOfSurjective _ hs
  have hsymm : ContDiff ℝ ∞ e.symm := e.toHomeomorph.contDiff_symm_deriv (f' := deriv (knotMap c))
    (fun t ↦ (deriv_knotMap_pos hc t).ne')
    (fun t ↦ ((contDiff_knotMap c).differentiable (by simp) t).hasDerivAt) (contDiff_knotMap c)
  refine ⟨e.symm, hsymm, fun t ↦ ?_, fun i ↦ ?_⟩
  · have hd : Differentiable ℝ e.symm := hsymm.differentiable (by simp)
    have h1 : deriv (knotMap c ∘ e.symm) t = 1 := by
      rw [show knotMap c ∘ e.symm = id from funext e.apply_symm_apply]
      simp
    rw [deriv_comp t ((contDiff_knotMap c).differentiable (by simp) _) (hd t)] at h1
    exact pos_of_mul_pos_right (h1.symm ▸ one_pos) (deriv_knotMap_pos hc _).le
  · rw [← knotMap_knot hc i]
    exact e.symm_apply_apply _

namespace CutPattern

variable (π : CutPattern a b)

/-- The pattern is that of a function cut by ends. -/
def IsRealised : Prop := ∃ e q, IsCutSlice b e q ∧ cutPattern b e q = π

/-- The function `Q` models the pattern: carried to equally spaced knots it is one of a function
of that pattern. -/
def IsModel (Q : ℝ → ℝ) : Prop :=
  ∃ (e : Fin (2 * a + 2) → ℝ) (q g : ℝ → ℝ) (z : Fin (π.num + 2) → ℝ),
    IsCutSlice b e q ∧ ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧
      (∀ i : Fin (π.num + 2), g (((i : ℕ) : ℝ) / (π.num + 1)) = z i) ∧
      StrictMono z ∧ range z = cutKnots b e q ∧
      z 0 = e 0 ∧ z (Fin.last _) = e (Fin.last _) ∧ (∀ i, z (π.node i) = e i) ∧
      (∀ p k, π.above p k ↔ cutLevel b p < q ((z k.castSucc + z k.succ) / 2)) ∧ Q = q ∘ g

theorem exists_isModel (h : π.IsRealised) : ∃ Q, π.IsModel Q := by
  obtain ⟨e, q, hq, rfl⟩ := h
  obtain ⟨-, hm, hr, h₀, h₁⟩ := hq.cutKnot_spec
  obtain ⟨g, hg, hg', hgi⟩ := exists_knotInverse hm
  exact ⟨_, e, q, g, _, hq, hg, hg', hgi, hm, hr, h₀, h₁,
    fun i ↦ Function.invFun_eq (hr.symm.subset (hq.end_mem_cutKnots i)), fun _ _ ↦ Iff.rfl, rfl⟩

open Classical in
/-- A model of the pattern, if it is that of some function. -/
noncomputable def model : ℝ → ℝ := if h : π.IsRealised then (π.exists_isModel h).choose else 0

theorem isModel_model (h : π.IsRealised) : π.IsModel π.model := by
  rw [model, dif_pos h]
  exact (π.exists_isModel h).choose_spec

/-- The model carried to increasing knots is cut by the knots at the ends. -/
theorem isCutSlice_model (h : π.IsRealised) {z : Fin (π.num + 2) → ℝ} (hz : StrictMono z) :
    IsCutSlice b (z ∘ π.node) (π.model ∘ knotMap z) := by
  obtain ⟨e, q, g, z', hq, hg, hg', hgi, -, -, -, -, hnode, -, hQ⟩ := π.isModel_model h
  rw [hQ]
  refine hq.comp (hg.comp (contDiff_knotMap z)) (fun t ↦ ?_) fun i ↦ ?_
  · show 0 < deriv (g ∘ knotMap z) t
    rw [deriv_comp t (hg.differentiable (by simp) _)
      ((contDiff_knotMap z).differentiable (by simp) t)]
    exact mul_pos (hg' _) (deriv_knotMap_pos hz t)
  · simp [knotMap_knot hz, hgi, hnode]

/-- A function of the pattern and the model on its knots are on the same sides. -/
theorem sameSide_model {e : Fin (2 * a + 2) → ℝ} {q : ℝ → ℝ} (hs : IsCutSlice b e q)
    (hp : cutPattern b e q = π) {t : ℝ} (ht : t ∈ Icc (e 0) (e (Fin.last _))) (p : Fin (b + 1)) :
    let C := π.model ∘ knotMap (cutKnot b e q π.num)
    (cutLevel b p < q t ↔ cutLevel b p < C t) ∧
      (q t = cutLevel b p → C t = cutLevel b p ∧ 0 < deriv q t * deriv C t) ∧
      (C t = cutLevel b p → q t = cutLevel b p) := by
  subst hp
  obtain ⟨-, hm, hr, h₀, h₁⟩ := hs.cutKnot_spec
  obtain ⟨e', q', g, z', hq', hg, hg', hgi, hm', hr', h₀', h₁', -, habove, hQ⟩ :=
    (cutPattern b e q).isModel_model ⟨e, q, hs, rfl⟩
  set z := cutKnot b e q (cutPattern b e q).num
  set ψ := g ∘ knotMap z
  intro C
  have hdψ : ∀ t, 0 < deriv ψ t := fun t ↦ by
    rw [deriv_comp t (hg.differentiable (by simp) _)
      ((contDiff_knotMap z).differentiable (by simp) t)]
    exact mul_pos (hg' _) (deriv_knotMap_pos hm t)
  have hC : C = q' ∘ ψ := by simp only [C, hQ]; rfl
  have hψz : ∀ i, ψ (z i) = z' i := fun i ↦ by simp [ψ, knotMap_knot hm, hgi]
  obtain ⟨A, B, D⟩ := IsCutSlice.sameSide hs hq' hm hr h₀ h₁ hm' hr' h₀' h₁'
    (fun p k ↦ habove p k) (strictMono_of_deriv_pos hdψ) hψz ht p
  rw [hC]
  refine ⟨A, fun hp ↦ ⟨(B hp).1, ?_⟩, D⟩
  rw [deriv_comp t (hq'.smooth.differentiable (by simp) _)
    ((hg.comp (contDiff_knotMap z)).differentiable (by simp) t), ← mul_assoc]
  exact mul_pos (B hp).2 (hdψ t)

/-- The family of the model on moving knots. -/
noncomputable def slide (h : π.IsRealised) (z : C(TopologicalSimplex l, Fin (π.num + 2) → ℝ))
    (hz : ∀ s, StrictMono (z s)) : PointProfile a b l where
  ends := ⟨fun s i ↦ z s (π.node i),
    continuous_pi fun _ ↦ (continuous_apply _).comp z.continuous⟩
  fn y := π.model (knotMap (z y.2) y.1)
  smooth := by
    obtain ⟨e, q, g, z', hq, hg, -, -, -, -, -, -, -, -, hQ⟩ := π.isModel_model h
    exact (IsSmoothAlongFibres.of_contDiff (U := univ) (hQ ▸ hq.smooth.comp hg :
      ContDiff ℝ ∞ π.model)).comp (isSmoothAlongFibres_knotMap z.continuous hz) isOpen_univ
      isOpen_univ (mapsTo_univ _ _)
  slice s := π.isCutSlice_model h (hz s)

end CutPattern

namespace PointProfile

variable (x : PointProfile a b l) {π : CutPattern a b} (hπ : ∀ s, x.pattern s = π)

/-- The knots of a family of a pattern. -/
noncomputable def patternKnots : C(TopologicalSimplex l, Fin (π.num + 2) → ℝ) where
  toFun := x.knots π.num
  continuous_toFun :=
    x.continuous_knots (s₀ := Classical.arbitrary _) (by rw [hπ])

theorem strictMono_patternKnots (s : TopologicalSimplex l) :
    StrictMono (x.patternKnots hπ s) :=
  (x.knots_spec (s₀ := s) (by rw [hπ]) s).1

include hπ in
theorem isRealised : π.IsRealised :=
  ⟨_, _, x.slice (Classical.arbitrary _), hπ _⟩

theorem ends_eq_patternKnots (s : TopologicalSimplex l) (i : Fin (2 * a + 2)) :
    x.patternKnots hπ s (π.node i) = x.ends s i := by
  have h := (x.knots_spec (s₀ := s) (N := π.num) (by rw [hπ]) s).2.1
  have e := Function.invFun_eq (h.symm.subset ((x.slice s).end_mem_cutKnots i))
  obtain rfl := hπ s
  exact e

/-- The convex combinations with the model on the knots. -/
noncomputable def blend (v : C(TopologicalSimplex l, unitInterval)) : PointProfile a b l where
  ends := x.ends
  fn y := (1 - (v y.2 : ℝ)) * x.fn y +
    (v y.2 : ℝ) *
    (π.slide (x.isRealised hπ) (x.patternKnots hπ) (x.strictMono_patternKnots hπ)).fn y
  smooth := by
    have hv : Continuous fun s ↦ (v s : ℝ) := continuous_subtype_val.comp v.continuous
    have h₁ : IsSmoothAlongFibres
        (fun q : ℝ × TopologicalSimplex l ↦ (1 - (v q.2 : ℝ)) * q.1) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ (1 - x.2) * x.1) (by fun_prop)
        hv univ
    have h₂ : IsSmoothAlongFibres (fun q : ℝ × TopologicalSimplex l ↦ (v q.2 : ℝ) * q.1) univ :=
      IsSmoothAlongFibres.of_contDiff_param (g := fun x : ℝ × ℝ ↦ x.2 * x.1) (by fun_prop) hv univ
    exact (h₁.comp x.smooth isOpen_univ isOpen_univ
        (mapsTo_univ _ _)).add
      (h₂.comp (π.slide (x.isRealised hπ) _ (x.strictMono_patternKnots hπ)).smooth
          isOpen_univ isOpen_univ
        (mapsTo_univ _ _))
  slice s := by
    set w : ℝ := (v s : ℝ)
    obtain ⟨hw₀, hw₁⟩ : 0 ≤ w ∧ w ≤ 1 := (v s).2
    set q := fun t ↦ x.fn (t, s)
    set C := π.model ∘ knotMap (cutKnot b (x.ends s) q π.num)
    have hs := x.slice s
    have hC : IsCutSlice b (x.ends s) C := by
      have := π.isCutSlice_model (x.isRealised hπ) (x.strictMono_patternKnots hπ s)
      rwa [show x.patternKnots hπ s ∘ π.node = x.ends s from
        funext fun i ↦ x.ends_eq_patternKnots hπ s i] at this
    show IsCutSlice b (x.ends s) fun t ↦ (1 - w) * q t + w * C t
    refine ⟨hs.strictMono, (contDiff_const.mul hs.smooth).add (contDiff_const.mul hC.smooth),
      fun t ht p hp ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨hlt, heq, heq'⟩ := π.sameSide_model hs (hπ s) ht p
      rcases lt_trichotomy (q t) (cutLevel b p) with h | h | h
      · exfalso
        have hC' : C t < cutLevel b p := (not_lt.1 fun h' ↦ h.not_gt (hlt.2 h')).lt_of_ne
          fun e ↦ h.ne (heq' e)
        rcases hw₁.lt_or_eq with hw | hw
        · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hw), mul_le_mul_of_nonneg_left hC'.le hw₀]
        · rw [hw] at hp; linarith
      · obtain ⟨-, hd⟩ := heq h
        have e : deriv (fun t ↦ (1 - w) * q t + w * C t) t =
            (1 - w) * deriv q t + w * deriv C t :=
          (((hs.smooth.differentiable (by simp) t).hasDerivAt.const_mul (1 - w)).add
            ((hC.smooth.differentiable (by simp) t).hasDerivAt.const_mul w)).deriv
        rw [e]
        intro h0
        rcases mul_pos_iff.1 hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
          rcases hw₁.lt_or_eq with hw | hw
        · nlinarith [mul_pos (sub_pos.2 hw) h₁, mul_nonneg hw₀ h₂.le]
        · rw [hw] at h0; linarith
        · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hw) h₁,
            mul_nonpos_of_nonneg_of_nonpos hw₀ h₂.le]
        · rw [hw] at h0; linarith
      · exfalso
        have hC' := hlt.1 h
        rcases hw₁.lt_or_eq with hw | hw
        · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hw), mul_le_mul_of_nonneg_left hC'.le hw₀]
        · rw [hw] at hp; linarith
    · have hull : ∀ {t}, t ∈ Icc (x.ends s (IntervalFamily.leftNode i))
          (x.ends s (IntervalFamily.rightNode i)) → t ∈ Icc (x.ends s 0) (x.ends s (Fin.last _)) :=
        fun ht ↦ ⟨(hs.strictMono.monotone (Fin.zero_le _)).trans ht.1,
          ht.2.trans (hs.strictMono.monotone (Fin.le_last _))⟩
      refine (hs.side i).imp (fun H t ht p ↦ ?_) fun H t ht p ↦ ?_
      · have h := H t ht p
        have hC' := (π.sameSide_model hs (hπ s) (hull ht) p).1.1 h
        rcases hw₁.lt_or_eq with hw | hw
        · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hw), mul_le_mul_of_nonneg_left hC'.le hw₀]
        · rw [hw]; linarith
      · have h := H t ht p
        obtain ⟨hlt, -, heq'⟩ := π.sameSide_model hs (hπ s) (hull ht) p
        have hC' : C t < cutLevel b p := (not_lt.1 fun h' ↦ h.not_gt (hlt.2 h')).lt_of_ne
          fun e ↦ h.ne (heq' e)
        rcases hw₁.lt_or_eq with hw | hw
        · nlinarith [mul_lt_mul_of_pos_left h (sub_pos.2 hw), mul_le_mul_of_nonneg_left hC'.le hw₀]
        · rw [hw]; linarith

end PointProfile

end Canon.Bordism
