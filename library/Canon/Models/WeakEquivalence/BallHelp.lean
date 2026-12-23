import Canon.Models.WeakEquivalence.Pairs

open scoped unitInterval Topology

noncomputable section

namespace WeakEquivalence

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

/-- The vector `s - m` from the centre of the cube. -/
def cubeOff (s : Fin n → I) : Fin n → ℝ := fun i => (s i : ℝ) - 1 / 2

/-- `ν(s) = 1 - 2 ‖s - m‖`, in the supremum norm. -/
def cubeMargin (s : Fin n → I) : ℝ := 1 - 2 * ‖cubeOff s‖

/-- `cubeOff` is continuous. -/
theorem continuous_cubeOff : Continuous (cubeOff (n := n)) := by
  refine continuous_pi fun j => ?_
  have hj : Continuous fun s : Fin n → I => (s j : ℝ) :=
    continuous_subtype_val.comp (continuous_apply j)
  exact hj.sub continuous_const

/-- `cubeMargin` is continuous. -/
theorem continuous_cubeMargin : Continuous (cubeMargin (n := n)) :=
  continuous_const.sub (continuous_const.mul continuous_cubeOff.norm)

/-- A point of the cube is at distance at most `1/2` from the centre. -/
theorem norm_cubeOff_le (s : Fin n → I) : ‖cubeOff s‖ ≤ 1 / 2 := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hcoord : ∀ j, ‖cubeOff s j‖ ≤ 1 / 2 := by
    intro j
    rw [Real.norm_eq_abs, abs_le, cubeOff]
    exact ⟨by linarith [(s j).2.1], by linarith [(s j).2.2]⟩
  exact (pi_norm_le_iff_of_nonneg hhalf).2 hcoord

/-- `0 ≤ ν(s)`. -/
theorem cubeMargin_nonneg (s : Fin n → I) : 0 ≤ cubeMargin s := by
  have := norm_cubeOff_le s
  rw [cubeMargin]; linarith

/-- `ν` vanishes exactly on the boundary of the cube. -/
theorem cubeMargin_eq_zero_iff (s : Fin n → I) : cubeMargin s = 0 ↔ s ∈ Cube.boundary (Fin n) := by
  have h1 : cubeMargin s = 0 ↔ ¬ ‖cubeOff s‖ < 1 / 2 := by
    have := norm_cubeOff_le s
    rw [cubeMargin, not_lt]
    constructor <;> intro h <;> linarith
  rw [h1, pi_norm_lt_iff (by norm_num), not_forall]
  refine exists_congr fun i => ?_
  rw [Real.norm_eq_abs, abs_lt, cubeOff, not_and_or, not_lt, not_lt]
  have h0 := (s i).2.1
  have h1' := (s i).2.2
  constructor
  · rintro (h | h)
    · exact Or.inl (Subtype.ext (show (s i : ℝ) = 0 by linarith))
    · exact Or.inr (Subtype.ext (show (s i : ℝ) = 1 by linarith))
  · rintro (h | h)
    · left; rw [h]; norm_num
    · right; rw [h]; norm_num

/-- `cubeOff` is injective. -/
theorem cubeOff_injective : Function.Injective (cubeOff (n := n)) := fun s s' h =>
  funext fun i => Subtype.ext (by have := congrFun h i; simp only [cubeOff] at this; linarith)

/-- The function `α (1 - α) - 2 ‖y‖` of `(α, y)`, whose non-negativity cuts out the lens. -/
def lensFun (p : Fin (n + 1) → ℝ) : ℝ := p 0 * (1 - p 0) - 2 * ‖Fin.tail p‖

/-- The lens `{(α, y) | 2 ‖y‖ ≤ α (1 - α)}`. -/
abbrev Lens (n : ℕ) : Type := {p : Fin (n + 1) → ℝ | 0 ≤ lensFun p}

/-- The boundary `2 ‖y‖ = α (1 - α)` of the lens. -/
def lensBoundary (n : ℕ) : Set (Lens n) := {p | lensFun (p : Fin (n + 1) → ℝ) = 0}

/-- Dropping the first coordinate of a vector of `ℝⁿ⁺¹` is continuous. -/
theorem continuous_realTail : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
  continuous_pi fun i => continuous_apply i.succ

/-- `lensFun` is continuous. -/
theorem continuous_lensFun : Continuous (lensFun (n := n)) :=
  ((continuous_apply 0).mul (continuous_const.sub (continuous_apply 0))).sub
    (continuous_const.mul continuous_realTail.norm)

/-- `lensFun` is concave. -/
theorem lensFun_concave (y z : Fin (n + 1) → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * lensFun y + b * lensFun z ≤ lensFun (a • y + b • z) := by
  have ht : Fin.tail (a • y + b • z) = a • Fin.tail y + b • Fin.tail z := rfl
  have hn : ‖Fin.tail (a • y + b • z)‖ ≤ a * ‖Fin.tail y‖ + b * ‖Fin.tail z‖ := by
    rw [ht]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hb' : b = 1 - a := by linarith
  simp only [lensFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (y 0 - z 0))]

/-- The first coordinate of a point of the lens is at least `0`. -/
theorem Lens.zero_le (p : Lens n) : 0 ≤ (p : Fin (n + 1) → ℝ) 0 := by
  have h : 0 ≤ lensFun (p : Fin (n + 1) → ℝ) := p.2
  have h2 := norm_nonneg (Fin.tail (p : Fin (n + 1) → ℝ))
  rw [lensFun] at h
  by_contra hneg
  rw [not_le] at hneg
  nlinarith

/-- The first coordinate of a point of the lens is at most `1`. -/
theorem Lens.le_one (p : Lens n) : (p : Fin (n + 1) → ℝ) 0 ≤ 1 := by
  have h : 0 ≤ lensFun (p : Fin (n + 1) → ℝ) := p.2
  have h2 := norm_nonneg (Fin.tail (p : Fin (n + 1) → ℝ))
  rw [lensFun] at h
  by_contra hneg
  rw [not_le] at hneg
  nlinarith

/-- The lens is bounded. -/
theorem isBounded_lens : Bornology.IsBounded {p : Fin (n + 1) → ℝ | 0 ≤ lensFun p} := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := 1)).subset fun p hp => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  have h0 := Lens.zero_le ⟨p, hp⟩
  have h1 := Lens.le_one ⟨p, hp⟩
  have hp' : 0 ≤ p 0 * (1 - p 0) - 2 * ‖Fin.tail p‖ := hp
  have h0' : 0 ≤ p 0 := h0
  have h1' : p 0 ≤ 1 := h1
  refine Fin.cases ?_ fun i => ?_
  · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · have h2 : ‖Fin.tail p i‖ ≤ ‖Fin.tail p‖ := norm_le_pi_norm _ i
    have h3 : ‖p i.succ‖ ≤ ‖Fin.tail p‖ := h2
    nlinarith

/-- The pair (lens, boundary) is homeomorphic to the pair (closed ball, sphere). -/
theorem exists_lens_homeomorph_ball (n : ℕ) :
    ∃ e : Lens n ≃ₜ Ball (n + 1), ∀ p, p ∈ lensBoundary n ↔ e p ∈ ballSphere (n + 1) :=
  exists_homeomorph_ball_of_concave lensFun continuous_lensFun lensFun_concave
    (Fin.cons (1 / 2) 0) (by
      rw [lensFun, Fin.cons_zero, Fin.tail_cons, norm_zero]; norm_num) isBounded_lens

/-- The scalar `t ν(s)` of a point `(t, s)` of the cube. -/
def lensScale (y : Fin (n + 1) → I) : ℝ := (y 0 : ℝ) * cubeMargin (Fin.tail y)

/-- `0 ≤ t ν(s)`. -/
theorem lensScale_nonneg (y : Fin (n + 1) → I) : 0 ≤ lensScale y :=
  mul_nonneg (y 0).2.1 (cubeMargin_nonneg _)

/-- The vector `t ν(s) (1, s - m)`. -/
def lensVec (y : Fin (n + 1) → I) : Fin (n + 1) → ℝ :=
  Fin.cons (lensScale y) (lensScale y • cubeOff (Fin.tail y))

/-- At `t ν(s) (1, s - m)` the function `lensFun` takes the value `t (1 - t) ν(s)²`. -/
theorem lensFun_lensVec (y : Fin (n + 1) → I) :
    lensFun (lensVec y) = (y 0 : ℝ) * (1 - (y 0 : ℝ)) * cubeMargin (Fin.tail y) ^ 2 := by
  have hn : 2 * ‖cubeOff (Fin.tail y)‖ = 1 - cubeMargin (Fin.tail y) := by rw [cubeMargin]; ring
  rw [lensFun, lensVec, Fin.cons_zero, Fin.tail_cons, norm_smul,
    Real.norm_of_nonneg (lensScale_nonneg y), lensScale]
  linear_combination (-(y 0 : ℝ) * cubeMargin (Fin.tail y)) * hn

/-- The map `(t, s) ↦ t ν(s) (1, s - m)` from the cube to the lens. -/
def lensMap (y : Fin (n + 1) → I) : Lens n :=
  ⟨lensVec y, by
    change 0 ≤ lensFun (lensVec y)
    rw [lensFun_lensVec]
    exact mul_nonneg (mul_nonneg (y 0).2.1 (sub_nonneg.2 (y 0).2.2)) (sq_nonneg _)⟩

/-- `lensScale` is continuous. -/
theorem continuous_lensScale : Continuous (lensScale (n := n)) :=
  (continuous_subtype_val.comp (continuous_apply 0)).mul
    (continuous_cubeMargin.comp (continuous_pi fun i => continuous_apply i.succ))

/-- `lensMap` is continuous. -/
theorem continuous_lensMap : Continuous (lensMap (n := n)) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_lensScale
  · exact continuous_lensScale.mul ((continuous_apply j).comp
      (continuous_cubeOff.comp (continuous_pi fun i => continuous_apply i.succ)))

/-- `J` is the set where `t ν(s) = 0`. -/
theorem mem_cubeJ_iff (y : Fin (n + 1) → I) : y ∈ cubeJ n ↔ lensScale y = 0 := by
  rw [lensScale, mul_eq_zero, cubeMargin_eq_zero_iff]
  exact or_congr ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩ Iff.rfl

/-- The boundary of `I × Iⁿ` is `J` together with the top `t = 1`. -/
theorem mem_boundary_iff (y : Fin (n + 1) → I) :
    y ∈ Cube.boundary (Fin (n + 1)) ↔ y ∈ cubeJ n ∨ y 0 = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases (fun hi => ?_) (fun j hj => ?_) i
    · exact hi.elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact Or.inl (Or.inr ⟨j, hj⟩)
  · rintro ((h | ⟨j, hj⟩) | h)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨j.succ, hj⟩
    · exact ⟨0, Or.inr h⟩

/-- The boundary of the cube is the preimage of the boundary of the lens. -/
theorem lensMap_mem_boundary_iff (y : Fin (n + 1) → I) :
    lensMap y ∈ lensBoundary n ↔ y ∈ Cube.boundary (Fin (n + 1)) := by
  change lensFun (lensVec y) = 0 ↔ _
  rw [lensFun_lensVec, mem_boundary_iff, mem_cubeJ_iff, lensScale, mul_eq_zero, mul_eq_zero,
    mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Subtype.ext h.symm)
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr (congrArg Subtype.val h).symm)

/-- The apex of the lens, the image of `J`. -/
def lensApex (n : ℕ) : Lens n := ⟨0, by
  change 0 ≤ lensFun (0 : Fin (n + 1) → ℝ)
  have : Fin.tail (0 : Fin (n + 1) → ℝ) = 0 := rfl
  rw [lensFun, this, norm_zero]; simp⟩

/-- `lensMap` sends `J` to the apex. -/
theorem lensMap_of_mem_cubeJ {y : Fin (n + 1) → I} (hy : y ∈ cubeJ n) : lensMap y = lensApex n := by
  refine Subtype.ext (funext fun i => ?_)
  change lensVec y i = 0
  rw [lensVec, (mem_cubeJ_iff y).1 hy, zero_smul]
  exact Fin.cases rfl (fun j => rfl) i

/-- Two points of the cube with the same image in the lens are equal or both in `J`. -/
theorem eq_or_mem_cubeJ_of_lensMap_eq {y y' : Fin (n + 1) → I} (h : lensMap y = lensMap y') :
    y = y' ∨ (y ∈ cubeJ n ∧ y' ∈ cubeJ n) := by
  have hv : lensVec y = lensVec y' := congrArg Subtype.val h
  have h0 : lensScale y = lensScale y' := by
    have := congrFun hv 0
    rwa [lensVec, lensVec, Fin.cons_zero, Fin.cons_zero] at this
  by_cases hz : lensScale y = 0
  · exact Or.inr ⟨(mem_cubeJ_iff y).2 hz, (mem_cubeJ_iff y').2 (h0 ▸ hz)⟩
  · left
    have ht : lensScale y • cubeOff (Fin.tail y) = lensScale y' • cubeOff (Fin.tail y') := by
      have := congrArg Fin.tail hv
      rwa [lensVec, lensVec, Fin.tail_cons, Fin.tail_cons] at this
    rw [← h0] at ht
    have hs : Fin.tail y = Fin.tail y' := cubeOff_injective (smul_right_injective _ hz ht)
    have hm : cubeMargin (Fin.tail y) ≠ 0 := fun hm => hz (by rw [lensScale, hm, mul_zero])
    have ht0 : (y 0 : ℝ) = (y' 0 : ℝ) := by
      rw [lensScale, lensScale, ← hs] at h0
      exact mul_right_cancel₀ hm h0
    funext i
    exact Fin.cases (Subtype.ext ht0) (fun j => congrFun hs j) i

/-- `lensMap` is surjective. -/
theorem lensMap_surjective : Function.Surjective (lensMap (n := n)) := by
  intro p
  have hp : 0 ≤ (p : Fin (n + 1) → ℝ) 0 * (1 - (p : Fin (n + 1) → ℝ) 0) -
      2 * ‖Fin.tail (p : Fin (n + 1) → ℝ)‖ := p.2
  set α := (p : Fin (n + 1) → ℝ) 0 with hα
  set v := Fin.tail (p : Fin (n + 1) → ℝ) with hv
  have hα0 : 0 ≤ α := Lens.zero_le p
  have hα1 : α ≤ 1 := Lens.le_one p
  have hpc : (p : Fin (n + 1) → ℝ) = Fin.cons α v := (Fin.cons_self_tail _).symm
  by_cases hz : α = 0
  · refine ⟨fun _ => 0, ?_⟩
    rw [lensMap_of_mem_cubeJ (Or.inl rfl)]
    refine Subtype.ext ?_
    have hv0 : v = 0 := norm_le_zero_iff.1 (by rw [hz] at hp; linarith)
    rw [hpc, hz, hv0]
    exact funext fun i => Fin.cases rfl (fun j => rfl) i
  · have hαpos : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hz)
    have hvn : ‖α⁻¹ • v‖ ≤ (1 - α) / 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hα0, inv_mul_le_iff₀ hαpos]
      linarith
    have hcoord : ∀ i, |(α⁻¹ • v) i| ≤ (1 - α) / 2 := fun i =>
      (norm_le_pi_norm (α⁻¹ • v) i).trans hvn
    let s : Fin n → I := fun i => ⟨1 / 2 + (α⁻¹ • v) i, by
      have := abs_le.1 (hcoord i); constructor <;> linarith [this.1, this.2]⟩
    have hoff : cubeOff s = α⁻¹ • v := funext fun i => by simp only [cubeOff, s]; ring
    have hm : α ≤ cubeMargin s := by rw [cubeMargin, hoff]; linarith
    have hmpos : 0 < cubeMargin s := lt_of_lt_of_le hαpos hm
    let t : I := ⟨α / cubeMargin s, div_nonneg hα0 hmpos.le, (div_le_one hmpos).2 hm⟩
    refine ⟨Fin.cons t s, Subtype.ext ?_⟩
    have hsc : lensScale (Fin.cons t s : Fin (n + 1) → I) = α := by
      rw [lensScale, Fin.cons_zero, Fin.tail_cons]
      exact div_mul_cancel₀ α hmpos.ne'
    change lensVec (Fin.cons t s) = _
    rw [lensVec, hsc, Fin.tail_cons, hoff, smul_smul, mul_inv_cancel₀ hz, one_smul, hpc]

/-- A continuous surjection from a compact space to a Hausdorff space lets continuous maps that are
constant on its fibres descend. -/
theorem exists_descend {A B Z : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Z] [CompactSpace A] [T2Space B] (q : A → B) (hq : Continuous q)
    (hs : Function.Surjective q) (g : C(A, Z)) (hg : ∀ a a', q a = q a' → g a = g a') :
    ∃ g' : C(B, Z), ∀ a, g' (q a) = g a := by
  have hQ : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hs
  have hfac : ∀ a, g (Function.surjInv hs (q a)) = g a := fun a =>
    hg _ _ (Function.surjInv_eq hs (q a))
  refine ⟨⟨fun b => g (Function.surjInv hs b), hQ.continuous_iff.2 ?_⟩, hfac⟩
  exact g.continuous.congr fun a => (hfac a).symm

/-- `CubeHelp` gives `Help` for the lens. -/
theorem CubeHelp.help_lens {f : C(X, Y)} (H : CubeHelp f n) : Help f (Lens n) (lensBoundary n) := by
  intro a b hab
  have hapex : lensApex n ∈ lensBoundary n := by
    rw [← lensMap_of_mem_cubeJ (y := fun _ => 0) (Or.inl rfl), lensMap_mem_boundary_iff]
    exact ⟨0, Or.inl rfl⟩
  have htop : ∀ s : Fin n → I, lensMap (Fin.cons 1 s) ∈ lensBoundary n := fun s =>
    (lensMap_mem_boundary_iff _).2 ⟨0, Or.inr rfl⟩
  let v : C(Fin n → I, X) := ⟨fun s => a ⟨lensMap (Fin.cons 1 s), htop s⟩,
    a.continuous.comp (Continuous.subtype_mk (continuous_lensMap.comp
      (continuous_pi fun i => Fin.cases (motive := fun i => Continuous fun s : Fin n → I =>
        (Fin.cons 1 s : Fin (n + 1) → I) i) continuous_const (fun j => continuous_apply j) i)) _)⟩
  let u : C(Fin (n + 1) → I, Y) := b.comp ⟨lensMap, continuous_lensMap⟩
  obtain ⟨w, hwJ, hwtop, ⟨F⟩⟩ := H (a ⟨lensApex n, hapex⟩) v u
    (fun s hs => congrArg a (Subtype.ext (lensMap_of_mem_cubeJ (Or.inr hs))))
    (fun y hy => by
      change b (lensMap y) = _
      rw [lensMap_of_mem_cubeJ hy]
      exact (hab ⟨lensApex n, hapex⟩).symm)
    (fun s => (hab ⟨lensMap (Fin.cons 1 s), htop s⟩).symm)
  obtain ⟨c, hc⟩ := exists_descend lensMap continuous_lensMap lensMap_surjective w
    (fun y y' h => (eq_or_mem_cubeJ_of_lensMap_eq h).elim (fun e => by rw [e])
      fun ⟨hy, hy'⟩ => (hwJ y hy).trans (hwJ y' hy').symm)
  obtain ⟨G, hG⟩ := exists_descend (Prod.map id lensMap : I × (Fin (n + 1) → I) → I × Lens n)
    (continuous_id.prodMap continuous_lensMap) (Function.surjective_id.prodMap lensMap_surjective)
    F.toContinuousMap (fun p p' h => by
      have h1 : p.1 = p'.1 := (Prod.ext_iff.1 h).1
      have h2 : lensMap p.2 = lensMap p'.2 := (Prod.ext_iff.1 h).2
      rcases eq_or_mem_cubeJ_of_lensMap_eq h2 with e | ⟨hy, hy'⟩
      · rw [Prod.ext h1 e]
      · have hb1 := (mem_boundary_iff p.2).2 (Or.inl hy)
        have hb2 := (mem_boundary_iff p'.2).2 (Or.inl hy')
        change F (p.1, p.2) = F (p'.1, p'.2)
        rw [F.eq_fst _ hb1, F.eq_fst _ hb2]
        change f (w p.2) = f (w p'.2)
        rw [hwJ _ hy, hwJ _ hy'])
  refine ⟨c, fun z => ?_, ⟨?_⟩⟩
  · obtain ⟨y, hy⟩ := lensMap_surjective (z : Lens n)
    have hyb : y ∈ Cube.boundary (Fin (n + 1)) := by
      rw [← lensMap_mem_boundary_iff, hy]; exact z.2
    rw [← hy, hc]
    rcases (mem_boundary_iff y).1 hyb with hJ | h1
    · rw [hwJ y hJ]
      exact congrArg a (Subtype.ext ((lensMap_of_mem_cubeJ hJ).symm.trans hy))
    · have hy1 : y = Fin.cons 1 (Fin.tail y) := by rw [← h1, Fin.cons_self_tail]
      rw [hy1, hwtop]
      exact congrArg a (Subtype.ext ((congrArg lensMap hy1.symm).trans hy))
  · exact
      { toFun := G
        continuous_toFun := G.continuous
        map_zero_left := fun p => by
          obtain ⟨y, rfl⟩ := lensMap_surjective p
          exact (hG (0, y)).trans ((F.apply_zero y).trans (congrArg f (hc y).symm))
        map_one_left := fun p => by
          obtain ⟨y, rfl⟩ := lensMap_surjective p
          exact (hG (1, y)).trans (F.apply_one y)
        prop' := fun t p hp => by
          obtain ⟨y, rfl⟩ := lensMap_surjective p
          exact (hG (t, y)).trans ((F.eq_fst t ((lensMap_mem_boundary_iff y).1 hp)).trans
            (congrArg f (hc y).symm)) }

/-- `CubeHelp f n` gives `Help` for the closed ball of `ℝⁿ⁺¹`. -/
theorem CubeHelp.help_ball {f : C(X, Y)} (H : CubeHelp f n) :
    Help f (Ball (n + 1)) (ballSphere (n + 1)) := by
  obtain ⟨e, he⟩ := exists_lens_homeomorph_ball n
  refine Help.of_homeomorph e.symm (fun x => ?_) H.help_lens
  rw [he (e.symm x), e.apply_symm_apply]

/-- A weak homotopy equivalence has `Help` for the point `Ball 0`. Only surjectivity on path
components is used. -/
theorem help_ball_zero {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) :
    Help f (Ball 0) (ballSphere 0) := by
  intro a b _
  have hsub : Subsingleton (Ball 0) := inferInstance
  obtain ⟨ξ, hξ⟩ := hf.1.2 (ZerothHomotopy.mk (b ⟨0, by simp⟩))
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective ξ
  have hj : Joined (f x) (b ⟨0, by simp⟩) := Quotient.exact (s := pathSetoid Y) hξ
  obtain ⟨γ⟩ := hj
  refine ⟨ContinuousMap.const _ x, fun z => ?_, ⟨?_⟩⟩
  · have hz : ‖((z : Ball 0) : EuclideanSpace ℝ (Fin 0))‖ = 1 := z.2
    rw [Subsingleton.elim ((z : Ball 0) : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hz
    exact absurd hz zero_ne_one
  · exact
      { toFun := fun p => γ p.1
        continuous_toFun := γ.continuous.comp continuous_fst
        map_zero_left := fun _ => γ.source
        map_one_left := fun z => γ.target.trans (congrArg b (Subsingleton.elim _ _))
        prop' := fun t z hz => by
          have hz' : ‖(z : EuclideanSpace ℝ (Fin 0))‖ = 1 := hz
          rw [Subsingleton.elim (z : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hz'
          exact absurd hz' zero_ne_one }

end WeakEquivalence
