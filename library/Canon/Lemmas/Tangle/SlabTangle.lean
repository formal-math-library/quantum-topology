/-
Changes of parametrisation and isotopy of (1,1)-tangles in the slab.
-/
import Canon.Tangle.SlabTangle
import Canon.Lemmas.Tangle.Reparam
import Canon.Lemmas.Analysis.GaussLinking.Similarity
import Canon.Lemmas.Analysis.GaussLinking.Symmetry
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# (1,1)-tangles in the slab: reparametrisation and isotopy

* `SlabTangle.comp`: a (1,1)-tangle composed with a diffeomorphism of the interval and the
  circles.
* `SlabTangle.Isotopic.equivalence`: isotopy is an equivalence relation.
* `SlabTangle.Isotopic.gaussLinking_eq`: up to a permutation of the circles and a sign, isotopic
  tangles have the same linking integrals of circles.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- An increasing diffeomorphism of `ℝ` conjugated by `t ↦ -t` is one. -/
theorem IsIncrDiffeo.conj_neg {ψ : ℝ → ℝ} (h : IsIncrDiffeo ψ) :
    IsIncrDiffeo fun t => -ψ (-t) := by
  refine ⟨(h.contDiff.comp contDiff_neg).neg, fun t => ?_, fun y => ?_⟩
  · have hd : HasDerivAt (fun t => -ψ (-t)) (-(deriv ψ (-t) * -1)) t :=
      ((h.hasDerivAt (-t)).comp t (hasDerivAt_neg' t)).neg
    rw [hd.deriv]
    simpa using h.deriv_pos (-t)
  · obtain ⟨x, hx⟩ := h.surjective (-y)
    exact ⟨-x, by simp [hx]⟩

end TangleB

namespace SlabTangle

open TangleB GaussLinking

variable {c : ℕ}

/-- A signed lift of a diffeomorphism of the circle: `ψ` or `-ψ` for an increasing lift `ψ`. -/
def IsCircleLift (θ : ℝ → ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, IsIncrDiffeo ψ ∧ (∀ t, ψ (t + 1) = ψ t + 1) ∧ (θ = ψ ∨ θ = fun t => -ψ t)

theorem IsCircleLift.comp {θ η : ℝ → ℝ} (h : IsCircleLift θ) (h' : IsCircleLift η) :
    IsCircleLift (θ ∘ η) := by
  obtain ⟨a, ha, ha1, hθ⟩ := h
  obtain ⟨b, hb, hb1, hη⟩ := h'
  have hn : ∀ t, a (-(t + 1)) = a (-t) - 1 := fun t => by
    have e := ha1 (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at e
    linarith
  rcases hη with rfl | rfl
  · refine ⟨fun t => a (η t), ha.comp hb, fun t => by simp only [hb1, ha1], ?_⟩
    rcases hθ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · refine ⟨fun t => -a (-b t), ha.conj_neg.comp hb, fun t => by simp only [hb1, hn]; ring, ?_⟩
    rcases hθ with rfl | rfl
    · exact Or.inr (funext fun t => by simp)
    · exact Or.inl rfl

/-- The signed lifts are invertible. -/
theorem IsCircleLift.exists_inverse {θ : ℝ → ℝ} (h : IsCircleLift θ) :
    ∃ η, IsCircleLift η ∧ ∀ t, θ (η t) = t := by
  obtain ⟨a, ha, ha1, rfl | rfl⟩ := h
  · exact ⟨Function.invFun θ, ⟨_, ha.invFun, ha.invFun_add_one ha1, Or.inl rfl⟩, ha.apply_invFun⟩
  · refine ⟨fun t => Function.invFun a (-t), ⟨_, ha.invFun.conj_neg, fun t => ?_,
      Or.inr (funext fun t => by simp)⟩, fun t => by simp [ha.apply_invFun]⟩
    have e := ha.invFun_add_one ha1 (-(t + 1))
    rw [show -(t + 1) + 1 = -t by ring] at e
    linarith

/-- Points that a periodic component carries to one point differ by an integer, and come from one
component only. -/
theorem circle_eq_imp (e : SlabTangle c) {j j' : Fin c} {t t' : ℝ}
    (h : e.circle j t = e.circle j' t') : j = j' ∧ ∃ n : ℤ, t - t' = n := by
  have red : ∀ k s, e.circle k (Int.fract s) = e.circle k s := fun k s => by
    rw [Int.fract, ← mul_one ((⌊s⌋ : ℤ) : ℝ)]
    exact (e.circle_periodic k).sub_int_mul_eq ⌊s⌋
  obtain ⟨hj, ht⟩ := e.circle_injective j j' _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ _
    ⟨Int.fract_nonneg t', Int.fract_lt_one t'⟩ (by rw [red, red, h])
  obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 ht
  exact ⟨hj, n, hn⟩

/-- The composite of a (1,1)-tangle with a diffeomorphism of the interval and the circles that
fixes the ends of the interval. -/
noncomputable def comp (e : SlabTangle c) {φ : ℝ → ℝ} (hφ : IsIncrDiffeo φ) (h0 : φ 0 = 0)
    (h1 : φ 1 = 1) (σ : Equiv.Perm (Fin c)) {θ : Fin c → ℝ → ℝ}
    (hθ : ∀ j, IsCircleLift (θ j)) : SlabTangle c where
  arc t := e.arc (φ t)
  circle j t := e.circle (σ j) (θ j t)
  arc_contDiff := e.arc_contDiff.comp hφ.contDiff
  circle_contDiff j := by
    obtain ⟨ψ, hψ, -, h | h⟩ := hθ j <;> rw [h]
    · exact (e.circle_contDiff _).comp hψ.contDiff
    · exact (e.circle_contDiff _).comp hψ.contDiff.neg
  circle_periodic j t := by
    obtain ⟨ψ, -, hψ1, h | h⟩ := hθ j <;> simp only [h, hψ1]
    · exact e.circle_periodic (σ j) (ψ t)
    · rw [show -(ψ t + 1) = -ψ t - 1 by ring]
      exact (e.circle_periodic (σ j)).sub_eq _
  arc_deriv_ne_zero t ht := by
    have hd := ((e.arc_contDiff.differentiable (by simp)) (φ t)).hasDerivAt.scomp t
      (hφ.hasDerivAt t)
    rw [show (fun t => e.arc (φ t)) = e.arc ∘ φ from rfl, hd.deriv]
    exact smul_ne_zero (hφ.deriv_pos t).ne' (e.arc_deriv_ne_zero _ (hφ.mem_Icc h0 h1 ht))
  circle_deriv_ne_zero j t := by
    have he := ((e.circle_contDiff (σ j)).differentiable (by simp))
    obtain ⟨ψ, hψ, -, h | h⟩ := hθ j <;> simp only [h]
    · have hd := ((he (ψ t)).hasDerivAt.scomp t (hψ.hasDerivAt t))
      rw [show (fun t => e.circle (σ j) (ψ t)) = e.circle (σ j) ∘ ψ from rfl, hd.deriv]
      exact smul_ne_zero (hψ.deriv_pos t).ne' (e.circle_deriv_ne_zero _ _)
    · have hd := ((he (-ψ t)).hasDerivAt.scomp t (hψ.hasDerivAt t).neg)
      rw [show (fun t => e.circle (σ j) (-ψ t)) = e.circle (σ j) ∘ (-ψ) from rfl, hd.deriv]
      exact smul_ne_zero (neg_ne_zero.2 (hψ.deriv_pos t).ne') (e.circle_deriv_ne_zero _ _)
  arc_injOn t ht t' ht' h :=
    hφ.strictMono.injective (e.arc_injOn (hφ.mem_Icc h0 h1 ht) (hφ.mem_Icc h0 h1 ht') h)
  circle_injective j j' t ht t' ht' h := by
    obtain ⟨hj, n, hn⟩ := e.circle_eq_imp h
    obtain rfl := σ.injective hj
    refine ⟨rfl, ?_⟩
    obtain ⟨ψ, hψ, hψ1, h' | h'⟩ := hθ j <;> simp only [h'] at hn
    · exact hψ.eq_of_sub_eq_int hψ1 ht ht' hn
    · exact hψ.eq_of_sub_eq_int hψ1 ht ht' (n := -n) (by push_cast; linarith)
  arc_ne_circle j t ht t' := e.arc_ne_circle _ _ (hφ.mem_Icc h0 h1 ht) _
  arc_zero_height := by simp only [h0]; exact e.arc_zero_height
  arc_one_height := by simp only [h1]; exact e.arc_one_height
  arc_height_mem t ht := e.arc_height_mem _ (hφ.mem_Ioo h0 h1 ht)
  circle_height_mem j t := e.circle_height_mem _ _

theorem isReparametrization_iff {D e : SlabTangle c} :
    D.IsReparametrization e ↔
      ∃ φ : ℝ → ℝ, ∃ _ : IsIncrDiffeo φ, φ 0 = 0 ∧ φ 1 = 1 ∧
        ∃ σ : Equiv.Perm (Fin c), ∃ θ : Fin c → ℝ → ℝ, (∀ j, IsCircleLift (θ j)) ∧
          EqOn D.arc (fun t => e.arc (φ t)) (Icc 0 1) ∧
          ∀ j t, D.circle j t = e.circle (σ j) (θ j t) := by
  constructor
  · rintro ⟨⟨φ, hφ, h0, h1, ha⟩, σ, hc⟩
    choose ψ hψ hψ1 hor using hc
    have h : ∀ j, ∃ θ, IsCircleLift θ ∧ ∀ t, D.circle j t = e.circle (σ j) (θ t) := fun j =>
      (hor j).elim (fun h => ⟨ψ j, ⟨ψ j, hψ j, hψ1 j, Or.inl rfl⟩, h⟩)
        fun h => ⟨fun t => -ψ j t, ⟨ψ j, hψ j, hψ1 j, Or.inr rfl⟩, h⟩
    choose θ hθ hθe using h
    exact ⟨φ, hφ, h0, h1, σ, θ, hθ, ha, hθe⟩
  · rintro ⟨φ, hφ, h0, h1, σ, θ, hθ, ha, hc⟩
    refine ⟨⟨φ, hφ, h0, h1, ha⟩, σ, fun j => ?_⟩
    obtain ⟨ψ, hψ, hψ1, h | h⟩ := hθ j
    · exact ⟨ψ, hψ, hψ1, Or.inl fun t => by rw [hc, h]⟩
    · exact ⟨ψ, hψ, hψ1, Or.inr fun t => by rw [hc, h]⟩

theorem IsReparametrization.refl (e : SlabTangle c) : e.IsReparametrization e :=
  ⟨⟨_, isIncrDiffeo_id, rfl, rfl, fun _ _ => rfl⟩, Equiv.refl _,
    fun _ => ⟨_, isIncrDiffeo_id, fun _ => rfl, Or.inl fun _ => rfl⟩⟩

theorem isReparametrization_comp (e : SlabTangle c) {φ : ℝ → ℝ} (hφ : IsIncrDiffeo φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (σ : Equiv.Perm (Fin c)) {θ : Fin c → ℝ → ℝ}
    (hθ : ∀ j, IsCircleLift (θ j)) : (e.comp hφ h0 h1 σ hθ).IsReparametrization e :=
  isReparametrization_iff.2 ⟨φ, hφ, h0, h1, σ, θ, hθ, fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsReparametrization.trans {D D' e : SlabTangle c} (h : D.IsReparametrization D')
    (h' : D'.IsReparametrization e) : D.IsReparametrization e := by
  obtain ⟨φ, hφ, h0, h1, σ, θ, hθ, ha, hc⟩ := isReparametrization_iff.1 h
  obtain ⟨φ', hφ', h0', h1', σ', θ', hθ', ha', hc'⟩ := isReparametrization_iff.1 h'
  refine isReparametrization_iff.2 ⟨fun t => φ' (φ t), hφ'.comp hφ, by simp [h0, h0'],
    by simp [h1, h1'], σ.trans σ', fun j => θ' (σ j) ∘ θ j, fun j => (hθ' _).comp (hθ j),
    fun t ht => (ha ht).trans (ha' (hφ.mem_Icc h0 h1 ht)), fun j t => ?_⟩
  rw [hc, hc']
  rfl

/-! ### Isotopy -/

theorem Isotopic.refl (e : SlabTangle c) : e.Isotopic e :=
  ⟨fun _ => e, (e.arc_contDiff.comp contDiff_snd).contDiffOn,
    fun j => ((e.circle_contDiff j).comp contDiff_snd).contDiffOn,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, rfl, .refl e⟩

/-- A tangle is isotopic to every tangle with the same underlying unoriented, unnumbered
image obtained by a change of parametrisation. -/
theorem IsReparametrization.isotopic {D e : SlabTangle c} (h : D.IsReparametrization e) :
    D.Isotopic e :=
  ⟨fun _ => D, (D.arc_contDiff.comp contDiff_snd).contDiffOn,
    fun j => ((D.circle_contDiff j).comp contDiff_snd).contDiffOn,
    fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl, rfl, h⟩

theorem Isotopic.ends_eq {e e' : SlabTangle c} (h : e.Isotopic e') :
    e'.arc 0 = e.arc 0 ∧ e'.arc 1 = e.arc 1 := by
  obtain ⟨F, -, -, hends, -, -, ⟨φ, -, h0, h1, ha⟩, -⟩ := h
  have e0 := ha 0 (left_mem_Icc.2 zero_le_one)
  have e1 := ha 1 (right_mem_Icc.2 zero_le_one)
  rw [h0] at e0
  rw [h1] at e1
  obtain ⟨a, b⟩ := hends 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨e0 ▸ a, e1 ▸ b⟩

/-- Isotopy is symmetric. -/
theorem Isotopic.symm {e e' : SlabTangle c} (h : e.Isotopic e') : e'.Isotopic e := by
  obtain ⟨he0, he1⟩ := h.ends_eq
  obtain ⟨F, hFa, hFc, hends, hF0a, hF0c, hF1⟩ := h
  obtain ⟨φ, hφ, h0, h1, σ, θ, hθ, ha, hc⟩ := isReparametrization_iff.1 hF1
  choose η hη hθη using fun j => (hθ j).exists_inverse
  have hφ' := hφ.invFun
  have i0 : Function.invFun φ 0 = 0 := by rw [← h0, hφ.invFun_apply, h0]
  have i1 : Function.invFun φ 1 = 1 := by rw [← h1, hφ.invFun_apply, h1]
  refine ⟨fun s => (F (1 - s)).comp hφ' i0 i1 σ.symm (θ := fun k => η (σ.symm k))
    (fun k => hη _), ?_, fun k => ?_, ?_, ?_, ?_, ?_⟩
  · exact hFa.comp ((contDiff_const.sub contDiff_fst).prodMk
      (hφ'.contDiff.comp contDiff_snd)).contDiffOn
      fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hφ'.mem_Icc i0 i1 hp.2⟩
  · have hη' : ContDiff ℝ ∞ (η (σ.symm k)) := by
      obtain ⟨ψ, hψ, -, h | h⟩ := hη (σ.symm k) <;> rw [h]
      exacts [hψ.contDiff, hψ.contDiff.neg]
    exact (hFc (σ.symm k)).comp ((contDiff_const.sub contDiff_fst).prodMk
      (hη'.comp contDiff_snd)).contDiffOn
      fun p hp => ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, mem_univ _⟩
  · intro s hs
    obtain ⟨a, b⟩ := hends (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp only [SlabTangle.comp, i0, i1]
    exact ⟨a.trans he0.symm, b.trans he1.symm⟩
  · intro t ht
    simp only [SlabTangle.comp, sub_zero]
    rw [ha (hφ'.mem_Icc i0 i1 ht)]
    simp [hφ.apply_invFun]
  · funext k t
    simp only [SlabTangle.comp, sub_zero, hc, Equiv.apply_symm_apply]
    rw [hθη]
  · simp only [sub_self]
    refine (isReparametrization_comp _ _ _ _ _ _).trans (isReparametrization_iff.2
      ⟨_, isIncrDiffeo_id, rfl, rfl, Equiv.refl _, fun _ t => t,
        fun _ => ⟨_, isIncrDiffeo_id, fun _ => rfl, Or.inl rfl⟩, hF0a, fun j t => ?_⟩)
    rw [hF0c]
    rfl

/-- Isotopy is transitive. -/
theorem Isotopic.trans {e e' e'' : SlabTangle c} (h : e.Isotopic e') (h' : e'.Isotopic e'') :
    e.Isotopic e'' := by
  obtain ⟨F, hFa, hFc, hends, hF0a, hF0c, hF1⟩ := h
  obtain ⟨G, hGa, hGc, hends', hG0a, hG0c, hG1⟩ := h'
  obtain ⟨φ, hφ, h0, h1, σ, θ, hθ, ha, hc⟩ := isReparametrization_iff.1 hF1
  let G' : ℝ → SlabTangle c := fun s => (G s).comp hφ h0 h1 σ hθ
  have hG'a : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (G' p.1).arc p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hGa.comp (contDiff_fst.prodMk (hφ.contDiff.comp contDiff_snd)).contDiffOn
      fun p hp => ⟨hp.1, hφ.mem_Icc h0 h1 hp.2⟩
  have hG'c : ∀ j, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (G' p.1).circle j p.2)
      (Icc 0 1 ×ˢ univ) := fun j => by
    have hθ' : ContDiff ℝ ∞ (θ j) := by
      obtain ⟨ψ, hψ, -, h | h⟩ := hθ j <;> rw [h]
      exacts [hψ.contDiff, hψ.contDiff.neg]
    exact (hGc (σ j)).comp (contDiff_fst.prodMk (hθ'.comp contDiff_snd)).contDiffOn
      fun p hp => ⟨hp.1, mem_univ _⟩
  let u : ℝ → ℝ := fun s => Real.smoothTransition (3 * s)
  let v : ℝ → ℝ := fun s => Real.smoothTransition (3 * s - 2)
  have hu : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hv : ContDiff ℝ ∞ v :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hu1 : ∀ s, 1 / 3 ≤ s → u s = 1 := fun s hs =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hv0 : ∀ s, s ≤ 2 / 3 → v s = 0 := fun s hs =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hu' : ∀ s, u s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hv' : ∀ s, v s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let H : ℝ → SlabTangle c := fun s => if s ≤ 1 / 2 then F (u s) else G' (v s)
  -- the two halves agree in the middle third
  have key : ∀ (f g : ℝ × ℝ → ℝ × ℝ × ℝ) (S : Set ℝ),
      ContDiffOn ℝ ∞ f (Icc 0 1 ×ˢ S) → ContDiffOn ℝ ∞ g (Icc 0 1 ×ˢ S) →
      (∀ t ∈ S, f (1, t) = g (0, t)) →
      ContDiffOn ℝ ∞ (fun p => if p.1 ≤ 1 / 2 then f (u p.1, p.2) else g (v p.1, p.2))
        (Icc 0 1 ×ˢ S) := by
    intro f g S hf hg hfg
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    by_cases hp1 : p.1 < 2 / 3
    · refine ⟨{q | q.1 < 2 / 3}, isOpen_lt continuous_fst continuous_const, hp1, ?_⟩
      refine ((hf.comp ((hu.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun q hq => ⟨hu' _, hq.2⟩).mono inter_subset_left).congr fun q hq => ?_
      have hq1 : q.1 < 2 / 3 := hq.2
      dsimp only [Function.comp_apply]
      split_ifs with h
      · rfl
      · rw [hu1 q.1 (by linarith [not_le.1 h]), hv0 q.1 hq1.le, hfg _ hq.1.2]
    · refine ⟨{q | 1 / 2 < q.1}, isOpen_lt continuous_const continuous_fst,
        by show 1 / 2 < p.1; linarith [not_lt.1 hp1], ?_⟩
      refine ((hg.comp ((hv.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
        fun q hq => ⟨hv' _, hq.2⟩).mono inter_subset_left).congr fun q hq => ?_
      have hq1 : 1 / 2 < q.1 := hq.2
      dsimp only [Function.comp_apply]
      rw [if_neg (not_le.2 hq1)]
  have hja : ∀ t ∈ Icc (0 : ℝ) 1, (F 1).arc t = (G' 0).arc t := fun t ht =>
    (ha ht).trans (hG0a (hφ.mem_Icc h0 h1 ht)).symm
  have hjc : ∀ j t, (F 1).circle j t = (G' 0).circle j t := fun j t => by
    show _ = (G 0).circle (σ j) (θ j t)
    rw [hc, hG0c]
  refine ⟨H, (key _ _ _ hFa hG'a hja).congr fun p _ => ?_,
    fun j => (key _ _ _ (hFc j) (hG'c j) fun t _ => hjc j t).congr fun p _ => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [H]; split_ifs <;> rfl
  · simp only [H]; split_ifs <;> rfl
  · intro s _
    simp only [H]
    split_ifs
    · exact hends _ (hu' s)
    · obtain ⟨a, b⟩ := hends' _ (hv' s)
      simp only [G', SlabTangle.comp, h0, h1]
      have h01 := hends 1 (right_mem_Icc.2 zero_le_one)
      rw [a, b, ← h01.1, ← h01.2, ha (left_mem_Icc.2 zero_le_one),
        ha (right_mem_Icc.2 zero_le_one)]
      simp only [h0, h1, and_self]
  · have : u 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simpa [H, this] using hF0a
  · have : u 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simpa [H, this] using hF0c
  · have : v 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [H, show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false, this]
    exact (isReparametrization_comp _ _ _ _ _ _).trans hG1

/-- Isotopy of (1,1)-tangles is an equivalence relation. -/
theorem Isotopic.equivalence : Equivalence (Isotopic (c := c)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- Up to a permutation of the circles and a sign for each pair, isotopic tangles have the same
linking integrals of their circles. -/
theorem Isotopic.gaussLinking_eq {e e' : SlabTangle c} (h : e.Isotopic e') :
    ∃ σ : Equiv.Perm (Fin c), ∀ j k, j ≠ k →
      gaussLinking 1 (e.circle j) (e.circle k) =
          gaussLinking 1 (e'.circle (σ j)) (e'.circle (σ k)) ∨
        gaussLinking 1 (e.circle j) (e.circle k) =
          -gaussLinking 1 (e'.circle (σ j)) (e'.circle (σ k)) := by
  obtain ⟨F, -, hFc, -, -, hF0c, -, σ, hσ⟩ := h
  refine ⟨σ, fun j k hjk => ?_⟩
  have hsm : ∀ i, ContDiff ℝ 2
      fun p : ℝ × ℝ => (F (Real.smoothTransition p.1)).circle i p.2 := fun i =>
    contDiff_infty.1 ((hFc i).comp_contDiff
      ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
      fun p => ⟨⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, mem_univ _⟩) 2
  have hconst := gaussLinking_eq_of_smooth_family
    (g₁ := fun u s => (F (Real.smoothTransition u)).circle j s)
    (g₂ := fun u t => (F (Real.smoothTransition u)).circle k t) (hsm j) (hsm k)
    (fun u s => (F _).circle_periodic j s) (fun u t => (F _).circle_periodic k t)
    (fun u _ _ e => hjk ((F _).circle_eq_imp e).1) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, hF0c] at hconst
  rw [hconst]
  obtain ⟨ψ, hψ, hψ1, hj⟩ := hσ j
  obtain ⟨χ, hχ, hχ1, hk⟩ := hσ k
  set a := e'.circle (σ j) with hadef
  set b := e'.circle (σ k) with hbdef
  have ha := e'.circle_periodic (σ j)
  have hb := e'.circle_periodic (σ k)
  have han : Function.Periodic (fun t => a (-t)) 1 := fun t => by
    show a (-(t + 1)) = a (-t)
    rw [show -(t + 1) = -t - 1 by ring]; exact ha.sub_eq _
  have hbn : Function.Periodic (fun t => b (-t)) 1 := fun t => by
    show b (-(t + 1)) = b (-t)
    rw [show -(t + 1) = -t - 1 by ring]; exact hb.sub_eq _
  have hne : ∀ s t, a s ≠ b t := fun s t e => hjk (σ.injective (e'.circle_eq_imp e).1)
  have hψ2 := contDiff_infty.1 hψ.contDiff 2
  have hχ2 := contDiff_infty.1 hχ.contDiff 2
  have a2 : ContDiff ℝ 2 a := contDiff_infty.1 (e'.circle_contDiff _) 2
  have b2 : ContDiff ℝ 2 b := contDiff_infty.1 (e'.circle_contDiff _) 2
  have an2 : ContDiff ℝ 2 fun t => a (-t) := a2.comp contDiff_neg
  have bn2 : ContDiff ℝ 2 fun t => b (-t) := b2.comp contDiff_neg
  rcases hj with hj | hj <;> rcases hk with hk | hk
  · left
    rw [funext hj, funext hk,
      gaussLinking_comp_reparam a2 b2 ha hb (fun s t => hne s t) hψ2 hχ2 hψ1 hχ1]
  · right
    rw [funext hj, funext hk, gaussLinking_comp_reparam (c₂ := fun t => b (-t)) a2 bn2 ha hbn
      (fun s t => hne s _) hψ2 hχ2 hψ1 hχ1, gaussLinking_comp_neg_right a hb]
  · right
    rw [funext hj, funext hk, gaussLinking_comp_reparam (c₁ := fun t => a (-t)) an2 b2 han hb
      (fun s t => hne _ t) hψ2 hχ2 hψ1 hχ1, gaussLinking_comp_neg_left b ha]
  · left
    rw [funext hj, funext hk, gaussLinking_comp_reparam (c₁ := fun t => a (-t))
      (c₂ := fun t => b (-t)) an2 bn2 han hbn (fun s t => hne _ _) hψ2 hχ2 hψ1 hχ1,
      gaussLinking_comp_neg_left _ ha, gaussLinking_comp_neg_right a hb, neg_neg]

end SlabTangle
