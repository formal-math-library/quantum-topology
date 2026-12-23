/-
A real function on a triangle of a triangulation takes some value three times.
-/
import Canon.Lemmas.Triangulation.Realization
import Canon.Triangulation.Simplex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three points with the same value

* `TriangulationB.exists_three_points_of_continuousOn`: a function continuous on a triangle has
  the same value at three different points of it.
-/

open Set

namespace TriangulationB

/-- A continuous real function on a triangle takes some value at three different points. -/
theorem exists_three_points_of_continuousOn {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (s : T.Simplex 2) {g : X → ℝ}
    (hg : ContinuousOn g (T.toHomeomorph ''
      {p | (p : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1})) :
    ∃ a ∈ T.toHomeomorph ''
        {p | (p : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1},
      ∃ b ∈ T.toHomeomorph ''
        {p | (p : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1},
      ∃ c ∈ T.toHomeomorph ''
        {p | (p : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1},
      g a = g b ∧ g b = g c ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  classical
  have hcard : s.1.card = 3 := s.2.2
  let P : (Fin T.numVertices → ℝ) → Prop := fun p => p ∈ AbstractSimplicialComplex.closedFace s.1
  let pt : {p // P p} → X := fun p => T.toHomeomorph
    ⟨p.1, AbstractSimplicialComplex.closedFace_subset_realization T.complex s.2.1 p.2⟩
  have hpt : ∀ p, pt p ∈ T.toHomeomorph ''
      {p | (p : Fin T.numVertices → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1} :=
    fun p => ⟨_, p.2, rfl⟩
  have hinj : Function.Injective pt := fun p q h => by
    have := congrArg Subtype.val (T.toHomeomorph.injective h)
    exact Subtype.ext this
  have hcont : Continuous fun p => g (pt p) :=
    hg.comp_continuous (T.toHomeomorph.continuous.comp
      (continuous_subtype_val.subtype_mk _)) hpt
  suffices ∃ p q r, g (pt p) = g (pt q) ∧ g (pt q) = g (pt r) ∧ p ≠ q ∧ q ≠ r ∧ p ≠ r by
    obtain ⟨p, q, r, h1, h2, h3, h4, h5⟩ := this
    exact ⟨pt p, hpt p, pt q, hpt q, pt r, hpt r, h1, h2, hinj.ne h3, hinj.ne h4, hinj.ne h5⟩
  obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.1 hcard
  have hv : ∀ v ∈ s.1, P (Pi.single v 1) := fun v hv =>
    AbstractSimplicialComplex.single_mem_closedFace hv
  let corner : (v : Fin T.numVertices) → v ∈ s.1 → {p // P p} := fun v h => ⟨_, hv v h⟩
  have hcorner : ∀ v w hv hw, v ≠ w → corner v hv ≠ corner w hw := fun v w hv hw h e => by
    have := congrFun (congrArg Subtype.val e) v
    simp [corner, h] at this
  by_cases hsame : ∀ v hv w hw, g (pt (corner v hv)) = g (pt (corner w hw))
  · have ha : a ∈ s.1 := by simp [habc]
    have hb : b ∈ s.1 := by simp [habc]
    have hc : c ∈ s.1 := by simp [habc]
    exact ⟨corner a ha, corner b hb, corner c hc, hsame a ha b hb, hsame b hb c hc,
      hcorner a b ha hb hab, hcorner b c hb hc hbc, hcorner a c ha hc hac⟩
  push Not at hsame
  obtain ⟨v, hvs, w, hws, hne⟩ := hsame
  have hvw : v ≠ w := by
    rintro rfl
    exact hne rfl
  obtain ⟨u, hus, huv, huw⟩ : ∃ u ∈ s.1, u ≠ v ∧ u ≠ w := by
    by_contra h
    push Not at h
    have hsub : s.1 ⊆ {v, w} := fun u hu => by
      by_cases e : u = v
      · simp [e]
      · simp [h u hu e]
    have h1 := Finset.card_le_card hsub
    have h2 : ({v, w} : Finset (Fin T.numVertices)).card ≤ 2 := Finset.card_le_two
    omega
  let curve : Fin 3 → ℝ → Fin T.numVertices → ℝ := fun k t =>
    ((1 - t) * (1 - (k : ℝ) * (t * (1 - t)))) • Pi.single v 1 +
      (t * (1 - (k : ℝ) * (t * (1 - t)))) • Pi.single w 1 +
        ((k : ℝ) * (t * (1 - t))) • Pi.single u 1
  have hbound : ∀ (k : Fin 3), ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ (k : ℝ) * (t * (1 - t)) ∧ (k : ℝ) * (t * (1 - t)) ≤ 1 / 2 := fun k t ht => by
    have hk : (k : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.2
    have h0 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    exact ⟨mul_nonneg k.1.cast_nonneg h0, by nlinarith [sq_nonneg (t - 1 / 2)]⟩
  have hP : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, P (curve k t) := fun k t ht => by
    obtain ⟨h0, h1⟩ := hbound k t ht
    refine ⟨⟨fun x => ?_, ?_⟩, fun x hx => ?_⟩
    · simp only [curve, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      have := mul_nonneg (sub_nonneg.2 ht.2) (show (0 : ℝ) ≤ 1 - k * (t * (1 - t)) by linarith)
      have := mul_nonneg ht.1 (show (0 : ℝ) ≤ 1 - k * (t * (1 - t)) by linarith)
      split_ifs <;> linarith
    · simp only [curve, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, if_true]
      ring
    · have : x ≠ v ∧ x ≠ w ∧ x ≠ u :=
        ⟨fun e => hx (e ▸ hvs), fun e => hx (e ▸ hws), fun e => hx (e ▸ hus)⟩
      simp [curve, this]
  let f : Fin 3 → ℝ → ℝ := fun k t =>
    g (pt ⟨curve k (projIcc (0 : ℝ) 1 zero_le_one t),
      hP k _ (projIcc (0 : ℝ) 1 zero_le_one t).2⟩)
  have hf : ∀ k, Continuous (f k) := fun k => by
    refine hcont.comp (Continuous.subtype_mk ?_ _)
    have : Continuous (curve k) := by fun_prop
    exact this.comp (continuous_subtype_val.comp continuous_projIcc)
  set r := (g (pt (corner v hvs)) + g (pt (corner w hws))) / 2
  have h0 : ∀ k, f k 0 = g (pt (corner v hvs)) := fun k => by
    refine congrArg (fun p => g (pt p)) (Subtype.ext ?_)
    simp [curve, corner]
  have h1 : ∀ k, f k 1 = g (pt (corner w hws)) := fun k => by
    refine congrArg (fun p => g (pt p)) (Subtype.ext ?_)
    simp [curve, corner]
  have hex : ∀ k, ∃ t ∈ Ioo (0 : ℝ) 1, f k t = r := fun k => by
    obtain ⟨t, ht, htr⟩ : ∃ t ∈ uIcc (0 : ℝ) 1, f k t = r := by
      refine intermediate_value_uIcc (hf k).continuousOn ?_
      rw [h0, h1, mem_uIcc]
      rcases le_total (g (pt (corner v hvs))) (g (pt (corner w hws))) with h | h
      · exact Or.inl ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
      · exact Or.inr ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
    rw [uIcc_of_le zero_le_one] at ht
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, htr⟩
    · rintro rfl
      rw [h0] at htr
      exact hne (by simp only [r] at htr; linarith)
    · rintro rfl
      rw [h1] at htr
      exact hne (by simp only [r] at htr; linarith)
  choose t ht htr using hex
  have hq : ∀ k, projIcc (0 : ℝ) 1 zero_le_one (t k) = ⟨t k, Ioo_subset_Icc_self (ht k)⟩ :=
    fun k => projIcc_of_mem _ _
  let q : Fin 3 → {p // P p} := fun k => ⟨curve k (t k), hP k _ (Ioo_subset_Icc_self (ht k))⟩
  have hgq : ∀ k, g (pt (q k)) = r := fun k => by
    rw [← htr k]
    simp only [f, q, hq]
  have hqinj : Function.Injective q := fun k l e => by
    have e' := congrArg Subtype.val e
    have eu := congrFun e' u
    have ew := congrFun e' w
    simp [q, curve, huv, huw, hvw.symm, huw.symm] at eu ew
    obtain ⟨-, hk⟩ := hbound k (t k) (Ioo_subset_Icc_self (ht k))
    have ht' : t k = t l := by
      rw [eu] at ew hk
      exact mul_right_cancel₀ (show 1 - (l : ℝ) * (t l * (1 - t l)) ≠ 0 by linarith) ew
    rw [ht'] at eu
    have hpos : t l * (1 - t l) ≠ 0 := (mul_pos (ht l).1 (sub_pos.2 (ht l).2)).ne'
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ hpos eu))
  exact ⟨q 0, q 1, q 2, by rw [hgq, hgq], by rw [hgq, hgq], hqinj.ne (by decide),
    hqinj.ne (by decide), hqinj.ne (by decide)⟩

end TriangulationB
