/-
The number of sides of a paired disc on a torus.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.PairedDisc
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Periods
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Rotate
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Sides of a paired disc on a torus

Integers on the sides, opposite on paired sides, give a map of the glued space to the circle.  Its
periods depend linearly on them and vanish only for differences of integers on the vertices.  So
on a torus the pairs of sides exceed the vertices by at most one, and there are at least two pairs.

## Main results

* `LowDimensionalTopology.Tower.PairedDisc.card_le`, `LowDimensionalTopology.Tower.PairedDisc.two_lt`.
-/

open Set Metric Relation

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The boundary function that rises by `w i` along side `i`. -/
def sideSum {n : ℕ} (w : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin n, w j * min (max (u * n - j) 0) 1

/-- The function on a side. -/
theorem sideSum_side {n : ℕ} (w : Fin n → ℝ) (i : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sideSum w (((i : ℝ) + s) / n) = ∑ j ∈ Finset.univ.filter (· < i), w j + w i * s := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (i.pos).ne'
  rw [sideSum, Finset.sum_filter, show w i * s = ∑ j, if j = i then w j * s else 0 by simp,
    ← Finset.sum_add_distrib]
  · simp only [div_mul_cancel₀ _ hn]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with h | rfl | h
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [if_pos h, if_neg h.ne, add_zero, max_eq_left (by linarith [hs.1]),
        min_eq_right (by linarith [hs.1]), mul_one]
    · rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, add_sub_cancel_left, max_eq_left hs.1,
        min_eq_left hs.2]
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [if_neg h.not_gt, if_neg h.ne', add_zero, max_eq_right (by linarith [hs.2]),
        min_eq_left zero_le_one, mul_zero]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T : Set W} {n K : ℕ}

namespace PairedDisc

variable (D : PairedDisc T n K) {c : C(ℂ, T)}

/-- The points of the corners. -/
def vertices : Finset W :=
  open Classical in Finset.univ.image fun i => D.map (side n i 0)

/-- The start of every side is a vertex. -/
theorem map_side_zero_mem (i : Fin n) : D.map (side n i 0) ∈ D.vertices := by
  classical exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

/-- A function on the square with equal values on glued points descends. -/
theorem exists_descend {Y : Type*} [TopologicalSpace Y] {G : ℝ × ℝ → Y}
    (hG : ContinuousOn G (closedBall 0 1))
    (h : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, G (side n i s) = G (side n (D.pair i) (1 - s))) :
    ∃ g : C(T, Y), ∀ z (hz : z ∈ closedBall (0 : ℝ × ℝ) 1),
      g ⟨D.map z, D.mapsTo_map hz⟩ = G z := by
  have hinv : ∀ z w, EqvGen (PairRel D.pair) z w → G z = G w := fun z w hzw => by
    induction hzw with
    | rel a b hab => obtain ⟨i, s, hs, rfl, rfl⟩ := hab; exact h i s hs
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hg : ∀ z ∈ closedBall (0 : ℝ × ℝ) 1, G (D.sect (D.map z)) = G z := fun z hz =>
    hinv _ _ (D.eqvGen_of_map_eq _ (D.mapsTo_sect (D.mapsTo_map hz)) z hz
      (D.map_sect _ (D.mapsTo_map hz)))
  have hT : D.map '' closedBall 0 1 = T :=
    (D.mapsTo_map.image_subset).antisymm fun x hx => ⟨_, D.mapsTo_sect hx, D.map_sect x hx⟩
  have hc : ContinuousOn (G ∘ D.sect) T :=
    (continuousOn_image_of_comp (g := G ∘ D.sect) (isCompact_closedBall _ _) D.continuousOn_map
      (hG.congr fun z hz => hg z hz)).mono hT.ge
  exact ⟨⟨T.domRestrict (G ∘ D.sect), hc.domRestrict⟩, fun z hz => hg z hz⟩

/-- Every point is the image of a point of the square. -/
theorem exists_map_eq (x : T) :
    ∃ z, ∃ hz : z ∈ closedBall (0 : ℝ × ℝ) 1, x = ⟨D.map z, D.mapsTo_map hz⟩ :=
  ⟨_, D.mapsTo_sect x.2, Subtype.ext (D.map_sect x x.2).symm⟩

/-- **At least two pairs.**  On a torus there are more than two sides. -/
theorem two_lt (D : PairedDisc T n K) (hc : IsLatticeCover c) : 2 < n := by
  by_contra hn
  push Not at hn
  obtain ⟨f, hf⟩ := hc.exists_periods_eq (1, 0)
  suffices ∃ g : C(T, ℝ), ∀ x, Circle.exp (2 * Real.pi * g x) = f x by
    rw [hc.periods_eq_zero_iff.2 this] at hf
    exact zero_ne_one (congrArg Prod.fst hf : (0 : ℤ) = 1)
  let r : ℝ × ℝ → ℝ × ℝ := fun y => (max (-1) (min 1 y.1), max (-1) (min 1 y.2))
  have hr : ∀ y, r y ∈ closedBall (0 : ℝ × ℝ) 1 := fun y => by
    simp [r, Prod.norm_def, abs_le]
  have hr' : ∀ y ∈ closedBall (0 : ℝ × ℝ) 1, r y = y := fun y hy => by
    simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hy
    simp [r, hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  let f' : C(ℝ × ℝ, Circle) := ⟨fun y => f ⟨D.map (r y), D.mapsTo_map (hr y)⟩,
    f.continuous.comp (Continuous.subtype_mk
      (D.continuousOn_map.comp_continuous (by fun_prop) hr) _)⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f' 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f' 0 e₀ he₀
  have hG : ∀ z (hz : z ∈ closedBall (0 : ℝ × ℝ) 1),
      Circle.exp (L z) = f ⟨D.map z, D.mapsTo_map hz⟩ := fun z hz => by
    rw [show Circle.exp (L z) = f' z from congrFun hL z]
    exact congrArg f (Subtype.ext (congrArg D.map (hr' z hz)))
  have hside : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      L (side n i s) / (2 * Real.pi) = L (side n (D.pair i) (1 - s)) / (2 * Real.pi) := by
    intro i s hs
    have hint : ∀ t : Icc (0 : ℝ) 1, ∃ m : ℤ, L (side n i t.1) / (2 * Real.pi) -
        L (side n (D.pair i) (1 - t.1)) / (2 * Real.pi) = m := fun t => by
      have h : Circle.exp (L (side n i t.1)) = Circle.exp (L (side n (D.pair i) (1 - t.1))) := by
        rw [hG _ (side_mem _ _), hG _ (side_mem _ _)]
        exact congrArg f (Subtype.ext (D.map_side i t.1 t.2))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      exact ⟨m, by rw [hm]; field_simp; ring⟩
    have := eq_of_intValued (by unfold side; fun_prop) hint ⟨s, hs⟩
      ⟨0, left_mem_Icc.2 zero_le_one⟩
    simp only [sub_zero] at this
    have hcorner : side n (D.pair i) 1 = side n i 0 := by
      rw [side, show ((D.pair i : ℕ) : ℝ) + 1 = ((D.pair i + 1 : ℕ) : ℝ) + 0 by push_cast; ring]
      refine perimeter_eq_side ?_ 0
      have := D.pair_ne i
      rw [ne_eq, Fin.ext_iff] at this
      have := (D.pair i).isLt
      have := i.isLt
      interval_cases n <;> omega
    rw [hcorner, sub_self] at this
    linarith
  obtain ⟨g, hg⟩ := D.exists_descend (G := fun z => L z / (2 * Real.pi)) (by fun_prop) hside
  refine ⟨g, fun x => ?_⟩
  obtain ⟨z, hz, rfl⟩ := D.exists_map_eq x
  rw [hg z hz, mul_div_cancel₀ _ Real.two_pi_pos.ne', hG z hz]

/-- **The count.**  On a torus the pairs of sides exceed the vertices by at most one. -/
theorem card_le (D : PairedDisc T n K) (hc : IsLatticeCover c) : n ≤ 2 * (D.vertices.card + 1) := by
  classical
  have hn : 0 < n := (Nat.zero_le 2).trans_lt (D.two_lt hc)
  have : NeZero n := ⟨hn.ne'⟩
  let P : Finset (Fin n) := Finset.univ.filter fun i => i < D.pair i
  have hmem : ∀ i, i ∉ P → D.pair i ∈ P := fun i hi => by
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, D.pair_pair i] at hi ⊢
    exact lt_of_le_of_ne (not_lt.1 hi) (D.pair_ne i)
  have hnP : n = 2 * P.card := by
    have h : Pᶜ = P.image D.pair := by
      ext i
      simp only [Finset.mem_compl, Finset.mem_image]
      refine ⟨fun hi => ⟨_, hmem i hi, D.pair_pair i⟩, ?_⟩
      rintro ⟨j, hj, rfl⟩ h'
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, D.pair_pair j] at hj h'
      exact lt_asymm hj h'
    have := Finset.card_add_card_compl P
    rw [h, Finset.card_image_of_injective _ D.pair_pair.injective, Fintype.card_fin] at this
    omega
  -- the antisymmetric extension
  let ext : (P → ℤ) → Fin n → ℤ := fun w i =>
    if h : i ∈ P then w ⟨i, h⟩ else -w ⟨D.pair i, hmem i h⟩
  have hanti : ∀ w i, ext w (D.pair i) = -ext w i := fun w i => by
    by_cases h : i ∈ P
    · have h' : D.pair i ∉ P := fun h' => by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, D.pair_pair i] at h h'
        exact lt_asymm h h'
      simp only [ext, dif_pos h, dif_neg h']
      exact congrArg Neg.neg (congrArg w (Subtype.ext (D.pair_pair i)))
    · simp [ext, dif_neg h, dif_pos (hmem i h)]
  have hadd : ∀ v w i, ext (v + w) i = ext v i + ext w i := fun v w i => by
    by_cases h : i ∈ P <;> simp [ext, h]; ring
  have hsum : ∀ w, ∑ i, (ext w i : ℝ) = 0 := fun w =>
    Finset.sum_involution (fun i _ => D.pair i) (fun i _ => by rw [hanti]; simp)
      (fun i _ _ => D.pair_ne i) (fun i _ => Finset.mem_univ _) fun i _ => D.pair_pair i
  let Θ : (P → ℤ) → ℝ × ℝ → ℝ := fun w =>
    radial 0 (loopMap (sideSum fun i => (ext w i : ℝ)))
  have hends : ∀ w, sideSum (fun i => (ext w i : ℝ)) 0 = sideSum (fun i => (ext w i : ℝ)) 1 := by
    intro w
    have h0 : ∀ j : Fin n, min (max ((0 : ℝ) * n - j) 0) 1 = 0 := fun j => by simp
    have h1 : ∀ j : Fin n, min (max ((1 : ℝ) * n - j) 0) 1 = 1 := fun j => by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      rw [max_eq_left (by linarith), min_eq_right (by linarith)]
    simp only [sideSum, h0, h1, mul_zero, mul_one, Finset.sum_const_zero, hsum]
  have hΘ : ∀ w i, ∀ s ∈ Icc (0 : ℝ) 1, Θ w (side n i s) =
      ((∑ j ∈ Finset.univ.filter (· < i), ext w j : ℤ) : ℝ) + ext w i * s := fun w i s hs => by
    rw [show Θ w (side n i s) = loopMap (sideSum fun i => (ext w i : ℝ)) (side n i s) from
      radial_eq (by simp [side]), side, loopMap_perimeter (hends w) (sideArg_mem i hs),
      sideSum_side _ i hs]
    push_cast; rfl
  have hΘc : ∀ w, Continuous (Θ w) := fun w => continuous_radial _
    (continuousOn_loopMap (by unfold sideSum; fun_prop) (hends w))
  have hflip : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (1 - s) ∈ Icc (0 : ℝ) 1 := fun hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  choose f hf using fun w => D.exists_descend
    (G := fun z => Circle.exp (2 * Real.pi * Θ w z)) (by have := hΘc w; fun_prop) fun i s hs => by
      rw [hΘ w i s hs, hΘ w _ _ (hflip hs), hanti]
      refine exp_turn_eq.2 ⟨(∑ j ∈ Finset.univ.filter (· < i), ext w j) -
        (∑ j ∈ Finset.univ.filter (· < D.pair i), ext w j) + ext w i, ?_⟩
      push_cast; ring
  have hfmul : ∀ v w, f (v + w) = f v * f w := fun v w => ContinuousMap.ext fun x => by
    obtain ⟨z, hz, rfl⟩ := D.exists_map_eq x
    rw [ContinuousMap.mul_apply, hf _ z hz, hf _ z hz, hf _ z hz, ← Circle.exp_add, ← mul_add]
    congr 2
    simp only [Θ, radial, loopMap, sideSum, hadd, Int.cast_add, add_mul, Finset.sum_add_distrib,
      smul_eq_mul]
    ring
  let π : (P → ℤ) →ₗ[ℤ] ℤ × ℤ := (AddMonoidHom.mk' (fun w => periods c (f w)) fun v w => by
    rw [hfmul, hc.periods_mul]).toIntLinearMap
  let nxt : Fin n → D.vertices := fun i => ⟨_, D.map_side_zero_mem (i + 1)⟩
  let δ : (D.vertices → ℤ) →ₗ[ℤ] (P → ℤ) :=
    { toFun := fun h i => h (nxt i) - h ⟨_, D.map_side_zero_mem i⟩
      map_add' := fun h h' => by ext i; simp; ring
      map_smul' := fun a h => by ext i; simp; ring }
  have hker : LinearMap.ker π ≤ LinearMap.range δ := fun w hw => by
    obtain ⟨g, hg⟩ := hc.periods_eq_zero_iff.1 (show periods c (f w) = 0 from hw)
    have hgint : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ m : ℤ,
        g ⟨D.map (side n i s), D.mapsTo_map (side_mem i s)⟩ = Θ w (side n i s) + m := fun i s _ =>
      exp_turn_eq.1 ((hg _).trans (hf w _ (side_mem i s)))
    have hint : ∀ p : D.vertices, ∃ m : ℤ, ∀ hp : (p : W) ∈ T, g ⟨p, hp⟩ = m := fun p => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 p.2
      obtain ⟨m, hm⟩ := hgint i 0 (left_mem_Icc.2 zero_le_one)
      refine ⟨(∑ j ∈ Finset.univ.filter (· < i), ext w j) + m, fun hp => ?_⟩
      rw [show (⟨(p : W), hp⟩ : T) = ⟨_, D.mapsTo_map (side_mem i 0)⟩ from Subtype.ext hi.symm, hm,
        hΘ w i 0 (left_mem_Icc.2 zero_le_one)]
      push_cast; ring
    choose h hh using hint
    refine ⟨h, funext fun i => ?_⟩
    have hd : ∀ t : Icc (0 : ℝ) 1, ∃ m : ℤ,
        g ⟨D.map (side n i.1 t.1), D.mapsTo_map (side_mem _ _)⟩ - Θ w (side n i.1 t.1) = m :=
      fun t => let ⟨m, hm⟩ := hgint i.1 t.1 t.2; ⟨m, by rw [hm]; ring⟩
    have key := eq_of_intValued (Y := Icc (0 : ℝ) 1) (H := fun t =>
      g ⟨D.map (side n i.1 t.1), D.mapsTo_map (side_mem _ _)⟩ - Θ w (side n i.1 t.1))
      (((g.continuous.comp (Continuous.subtype_mk
      (D.continuousOn_map.comp_continuous (by unfold side; fun_prop) fun t => side_mem _ _) _)).sub
        ((hΘc w).comp (by unfold side; fun_prop)))) hd ⟨1, right_mem_Icc.2 zero_le_one⟩
          ⟨0, left_mem_Icc.2 zero_le_one⟩
    have hnext : D.map (side n i.1 1) = D.map (side n (i.1 + 1) 0) := by
      refine congrArg D.map ?_
      rw [side, show ((i.1 : ℕ) : ℝ) + 1 = ((i.1 + 1 : ℕ) : ℝ) + 0 by push_cast; ring]
      exact perimeter_eq_side (by rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]) 0
    simp only at key
    simp only [hΘ w i.1 1 (right_mem_Icc.2 zero_le_one),
      hΘ w i.1 0 (left_mem_Icc.2 zero_le_one)] at key
    rw [show (⟨D.map (side n i.1 1), D.mapsTo_map (side_mem i.1 1)⟩ : T) =
        ⟨(nxt i.1 : W), by
          have := D.mapsTo_map (side_mem i.1 1); rwa [hnext] at this⟩ from Subtype.ext hnext,
      hh (nxt i.1), hh ⟨_, D.map_side_zero_mem i.1⟩] at key
    have : ((h (nxt i.1) - h ⟨_, D.map_side_zero_mem i.1⟩ : ℤ) : ℝ) = (w i : ℝ) := by
      have e : ext w i.1 = w i := by simp [ext, i.2]
      rw [← e]; push_cast; linarith
    exact_mod_cast this
  have hV : 0 < D.vertices.card := Finset.card_pos.2 ⟨_, D.map_side_zero_mem 0⟩
  have h1 : Module.finrank ℤ (LinearMap.range δ) + 1 ≤ D.vertices.card := by
    have e := (LinearMap.ker δ).finrank_quotient_add_finrank
    rw [δ.quotKerEquivRange.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at e
    have : 0 < Module.finrank ℤ (LinearMap.ker δ) := by
      have : Nontrivial (LinearMap.ker δ) :=
        ⟨⟨⟨fun _ => 1, by ext i; simp [δ]⟩, 0, fun e => by
          have := congrFun (congrArg Subtype.val e) ⟨_, D.map_side_zero_mem 0⟩
          simp at this⟩⟩
      exact Module.finrank_pos
    omega
  have h2 : Module.finrank ℤ (LinearMap.range π) ≤ 2 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_prod])
  have h3 := (LinearMap.ker π).finrank_quotient_add_finrank
  rw [π.quotKerEquivRange.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h3
  have h4 := Submodule.finrank_mono hker
  omega

end PairedDisc

end LowDimensionalTopology.Tower
