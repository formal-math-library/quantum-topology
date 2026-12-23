/-
Changes of crossings between different classes of components that lead to split links.
-/
import Canon.Lemmas.Diagram.LayeredCrossingChange
import Canon.Lemmas.StandardForms.BatsonSeed.ClassBalls
import Canon.Lemmas.Khovanov.BatsonSeedSplitting
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Layering a diagram by classes of components

A map `c` from the numbers of the components to the natural numbers sorts them into classes.  A
crossing is inverted when the class with the larger number passes over.  Changing such a crossing
keeps the isotopy classes of the sublinks on the classes, and a diagram without inverted crossings
is a diagram of a link with the classes in disjoint balls.

## Main results

* `StandardForms.BatsonSeed.exists_change_inverted`: one change.
* `StandardForms.BatsonSeed.exists_classBalls_of_no_inverted`: no inverted crossing.
* `StandardForms.BatsonSeed.exists_unmixed_numberedDiagram_of_classBalls`: a diagram without
  crossings between classes.
-/

open scoped Manifold ContDiff
open Metric Knot Knot.Link Diagram

namespace StandardForms

namespace BatsonSeed

variable {n : ℕ}

/-- **A sublink depends only on its own curves and crossings.** -/
theorem sublink_isotopic_of_projection {D D' : PlaneDiagram n}
    {L L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L) (h' : D'.IsProjectionOf L') (hcurve : ∀ i t, D' i t = D i t) {m : ℕ}
    (f : Fin m ↪ Fin n)
    (hov : ∀ a b s t, D (f a) s = D (f b) t → ¬ SameParam a b s t →
      (D'.IsOver (f a) s ↔ D.IsOver (f a) s)) :
    (L'.sublink f).IsotopicB (L.sublink f) := by
  have heq : D'.subdiagram f = D.subdiagram f := by
    refine PlaneDiagram.ext (fun a t => hcurve (f a) t) fun a s => ?_
    change (D'.IsOver (f a) s ∧ ∃ b t, D' (f a) s = D' (f b) t ∧ ¬ SameParam a b s t) ↔
      (D.IsOver (f a) s ∧ ∃ b t, D (f a) s = D (f b) t ∧ ¬ SameParam a b s t)
    simp only [hcurve]
    refine and_congr_left ?_
    rintro ⟨b, t, hst, hne⟩
    exact hov a b s t hst hne
  have h2 := h'.subdiagram f
  rw [heq] at h2
  exact h2.isotopic (h.subdiagram f)

/-- **A layered diagram is a diagram of a split link.**  If at every crossing of two different
classes the one with the smaller number is on top, the diagram is the projection of a link whose
classes lie in disjoint balls and whose sublinks on single classes are isotopic to those of the
given link. -/
theorem exists_layeredClasses {c : Fin n → ℕ} {D : PlaneDiagram n}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (h : D.IsProjectionOf L)
    (hlay : ∀ i j s t, c i ≠ c j → D i s = D j t → (D.IsOver i s ↔ c i < c j)) :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (p : ℕ → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ℝ),
      D.IsProjectionOf M ∧
      (∀ a b, a ≠ b → Disjoint (closedBall (p a) (r a)) (closedBall (p b) (r b))) ∧
      (∀ i t, M i t ∈ closedBall (p (c i)) (r (c i))) ∧
      ∀ (m : ℕ) (f : Fin m ↪ Fin n) (a : ℕ), (∀ k, c (f k) = a) →
        (M.sublink f).IsotopicB (L.sublink f) := by
  classical
  obtain ⟨R, hR0, hR⟩ := exists_bound_family (δ := fun _ i t => L i t)
    (fun i => (L.contDiff i).continuous.comp continuous_snd) fun _ _ i => L.periodic i
  have hLR : ∀ i t, ‖L i t‖ ≤ R := hR 0 ⟨le_rfl, zero_le_one⟩
  have hz : ∀ i t, |L i t 2| ≤ R := fun i t => by
    have h2 := PiLp.norm_apply_le (L i t) 2
    rw [Real.norm_eq_abs] at h2
    exact h2.trans (hLR i t)
  -- the centres of the balls, one above the other
  let v : ℕ → EuclideanSpace ℝ (Fin 3) := fun a =>
    EuclideanSpace.single 2 (-(a : ℝ) * (2 * R + 1))
  have hv2 : ∀ a : ℕ, v a 2 = -(a : ℝ) * (2 * R + 1) := fun a => by simp [v]
  have hgap : ∀ a b : ℕ, a < b → v b 2 + (2 * R + 1) ≤ v a 2 := fun a b hab => by
    have h1 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    rw [hv2, hv2]
    nlinarith
  have hdisj : ∀ a b, a ≠ b → Disjoint (closedBall (v a) R) (closedBall (v b) R) := fun a b hab =>
    closedBall_disjoint_closedBall <| by
      have h2 := PiLp.norm_apply_le (v a - v b) 2
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
      rw [dist_eq_norm]
      refine lt_of_lt_of_le ?_ h2
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · linarith [hgap a b hlt, le_abs_self (v a 2 - v b 2)]
      · linarith [hgap b a hlt, neg_abs_le (v a 2 - v b 2)]
  have hmem : ∀ i t, L i t + v (c i) ∈ closedBall (v (c i)) R := fun i t => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
    exact hLR i t
  let M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
    ofContDiff (fun i t => L i t + v (c i)) (fun i => (L.contDiff i).add contDiff_const)
      (fun i t => by
        show L i (t + 2 * Real.pi) + v (c i) = L i t + v (c i)
        rw [L.periodic i t])
      (fun i t => by
        rw [show deriv (fun t => L i t + v (c i)) t = deriv (L i) t from deriv_add_const (v (c i))]
        exact L.deriv_ne_zero i t)
      (fun i j s t hst => by
        by_cases hij : c i = c j
        · rw [hij] at hst
          exact L.injective (add_right_cancel hst)
        · exact absurd (hst ▸ hmem j t) (Set.disjoint_left.1 (hdisj _ _ hij) (hmem i s)))
  have hproj : ∀ x a, vertProj (x + v a) = vertProj x := fun x a => by
    ext k
    fin_cases k <;> simp [vertProj, v]
  refine ⟨M, v, fun _ => R, ⟨fun i t => ?_, fun i j s t hst hne => ?_⟩, hdisj, hmem,
    fun m f a hf => ?_⟩
  · show D i t = vertProj (L i t + v (c i))
    rw [hproj, h.1 i t]
  · show D.IsOver i s ↔ (L j t + v (c j)) 2 < (L i s + v (c i)) 2
    simp only [PiLp.add_apply]
    by_cases hij : c i = c j
    · rw [h.2 i j s t hst hne, hij]
      exact (add_lt_add_iff_right _).symm
    · rw [hlay i j s t hij hst]
      have h1 := abs_le.1 (hz i s)
      have h2 := abs_le.1 (hz j t)
      refine ⟨fun hlt => by linarith [hgap _ _ hlt, h1.1, h2.2], fun hlt => ?_⟩
      by_contra hji
      linarith [hgap _ _ (lt_of_le_of_ne (not_lt.1 hji) (Ne.symm hij)), h1.2, h2.1]
  · have e : M.sublink f = (L.sublink f).translate (v a) := by
      ext1 k t
      show L (f k) t + v (c (f k)) = L (f k) t + v a
      rw [hf k]
    rw [e]
    exact (L.sublink f).translate_isotopic (v a)

variable {c : Fin n → ℕ} {P : PD} {o : P.Orientation} {e : P.Component ≃ Fin n}
  {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The crossings at which the class with the larger number passes over. -/
def invertedCrossings (c : Fin n → ℕ) (P : PD) (e : P.Component ≃ Fin n) : Finset P.Crossing :=
  Finset.univ.filter fun x => c (e (P.underComponent x)) < c (e (P.overComponent x))

/-- **One change of an inverted crossing** gives a numbered diagram of a link with the same
sublinks on single classes and with fewer inverted crossings. -/
theorem exists_change_inverted (hP : P.IsNumberedDiagramOfSphere o K e) {x : P.Crossing}
    (hx : x ∈ invertedCrossings c P e) :
    ∃ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      (P.crossingChange x).IsNumberedDiagramOfSphere (o.crossingChange x) K₁ e ∧
      (invertedCrossings c (P.crossingChange x) e).card < (invertedCrossings c P e).card ∧
      ∀ (m : ℕ) (f : Fin m ↪ Fin n) (a : ℕ), (∀ k, c (f k) = a) →
        (K₁.sublink f).IsotopicB (K.sublink f) := by
  classical
  obtain ⟨L, D, comp, par, hK, ⟨L', hLL', hproj⟩, hm, he⟩ := hP
  have hlt : c (e (P.underComponent x)) < c (e (P.overComponent x)) :=
    (Finset.mem_filter.1 hx).2
  obtain ⟨D', hcurve, hov, hm'⟩ := hm.exists_crossingChange x
  obtain ⟨L₁, hL₁⟩ := D'.exists_isProjectionOf
  refine ⟨L₁.toSphere, ⟨L₁, D', comp, par, IsotopicB.refl _, hL₁.isDiagramOf, hm', fun d => he d⟩,
    ?_, fun m f a hf => ?_⟩
  · have hnum := PD.numbers_crossingChange e x
    have key : ∀ y : P.Crossing,
        (c ((e : (P.crossingChange x).Component ≃ Fin n) ((P.crossingChange x).underComponent y)) <
          c ((e : (P.crossingChange x).Component ≃ Fin n) ((P.crossingChange x).overComponent y))) →
        c (e (P.underComponent y)) < c (e (P.overComponent y)) ∧ y ≠ x := by
      intro y h1
      rw [(hnum y).1, (hnum y).2] at h1
      by_cases hy : y = x
      · subst hy
        simp only [if_true] at h1
        exact absurd h1 (lt_asymm hlt)
      · simp only [if_neg hy] at h1
        exact ⟨h1, hy⟩
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun y hy =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (key y (Finset.mem_filter.1 hy).2).1⟩).2
        ⟨x, hx, fun h => (key x (Finset.mem_filter.1 h).2).2 rfl⟩)
  · have h₁ : (L₁.sublink f).IsotopicB (L'.sublink f) :=
      sublink_isotopic_of_projection hproj hL₁ hcurve f fun i j s t hst hne => by
        rw [hov]
        have hne' : ¬ SameParam (f i) (f j) s t := mt (sameParam_embedding_iff f).1 hne
        refine ⟨fun h' => h'.2 fun hp => ?_, fun h' => ⟨fun _ hp => ?_, fun _ => h'⟩⟩
        all_goals
          have hns := hm.not_sameParam x
          have hp' : D (f j) t = D (comp (x, 0)) (par (x, 0)) := hst.symm.trans hp
          have hcc : c (comp (x, 0)) = c (comp (x, 1)) := by
            rcases D.sameParam_or_sameParam (hm.apply_eq x) hp hns with h0 | h1 <;>
              rcases D.sameParam_or_sameParam (hm.apply_eq x) hp' hns with k0 | k1
            · exact absurd (h0.trans k0.symm) hne'
            · rw [← h0.1, ← k1.1, hf i, hf j]
            · rw [← k0.1, ← h1.1, hf j, hf i]
            · exact absurd (h1.trans k1.symm) hne'
          have hne2 := hlt.ne
          unfold PD.overComponent PD.underComponent at hne2
          cases ho : P.oddOver x <;> simp [ho, he, hcc] at hne2
    exact ((IsotopicB.toSphere (h₁ : (L₁.sublink f).IsotopicB (L'.sublink f))).trans
      (((hK.trans (IsotopicB.toSphere hLL')).sublink f).symm))

/-- **No inverted crossing.**  Then the link is isotopic to a link of `ℝ³` with the classes in
disjoint balls and with isotopic sublinks on single classes. -/
theorem exists_classBalls_of_no_inverted (hP : P.IsNumberedDiagramOfSphere o K e)
    (h0 : invertedCrossings c P e = ∅) :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (p : ℕ → EuclideanSpace ℝ (Fin 3)) (r : ℕ → ℝ), K.IsotopicB M.toSphere ∧
      (∀ a b, a ≠ b → Disjoint (closedBall (p a) (r a)) (closedBall (p b) (r b))) ∧
      (∀ i t, M i t ∈ closedBall (p (c i)) (r (c i))) ∧
      ∀ (m : ℕ) (f : Fin m ↪ Fin n) (a : ℕ), (∀ k, c (f k) = a) →
        (M.sublink f).toSphere.IsotopicB (K.sublink f) := by
  obtain ⟨L, D, comp, par, hK, ⟨L', hLL', hproj⟩, hm, he⟩ := hP
  have hle : ∀ x, c (e (P.overComponent x)) ≤ c (e (P.underComponent x)) := fun x =>
    not_lt.1 fun hlt => Finset.eq_empty_iff_forall_notMem.1 h0 x
      (Finset.mem_filter.2 ⟨Finset.mem_univ x, hlt⟩)
  have hlay : ∀ i j s t, c i ≠ c j → D i s = D j t → (D.IsOver i s ↔ c i < c j) := by
    intro i j s t hij hst
    have hne : ¬ SameParam i j s t := fun h => hij (congrArg c h.1)
    constructor
    · intro hi
      obtain ⟨x, h1, h2⟩ := hm.exists_numbers_of_isOver he hst hne hi
      exact lt_of_le_of_ne (h1 ▸ h2 ▸ hle x) hij
    · intro hlt
      by_contra hi
      have hj : D.IsOver j t := by
        by_contra hj
        exact hi ((D.isOver_xor hst hne).2 hj)
      obtain ⟨x, h1, h2⟩ := hm.exists_numbers_of_isOver he hst.symm (fun h => hne h.symm) hj
      exact absurd hlt (not_lt.2 (h1 ▸ h2 ▸ hle x))
  obtain ⟨M, p, r, hM, hdisj, hmem, hsub⟩ := exists_layeredClasses hproj hlay
  refine ⟨M, p, r, hK.trans (IsotopicB.toSphere (hLL'.trans (hproj.isotopic hM))), hdisj, hmem,
    fun m f a hf => ?_⟩
  exact (IsotopicB.toSphere (hsub m f a hf : (M.sublink f).IsotopicB (L'.sublink f))).trans
    ((hK.trans (IsotopicB.toSphere hLL')).sublink f).symm

/-- **A diagram without crossings between classes** of a link isotopic to one with the classes in
disjoint balls. -/
theorem exists_unmixed_numberedDiagram_of_classBalls {ι : Type*} {c : Fin n → ι}
    {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {p : ι → EuclideanSpace ℝ (Fin 3)} {r : ι → ℝ} (hK : K.IsotopicB M.toSphere)
    (hdisj : ∀ i j, c i ≠ c j →
      Disjoint (closedBall (p (c i)) (r (c i))) (closedBall (p (c j)) (r (c j))))
    (hmem : ∀ i t, M i t ∈ closedBall (p (c i)) (r (c i))) :
    ∃ (Q : PD) (q : Q.Orientation) (g : Q.Component ≃ Fin n),
      Q.IsNumberedDiagramOfSphere q K g ∧
        ∀ x, c (g (Q.overComponent x)) = c (g (Q.underComponent x)) := by
  obtain ⟨L', D, hiso, hproj, hsep⟩ := exists_isotopic_separatedClasses M p r hdisj hmem
  obtain ⟨Q, q, comp, par, hm⟩ := PD.exists_presents D
  obtain ⟨g, hg⟩ := hm.exists_componentEquiv
  refine ⟨Q, q, g, ⟨L', D, comp, par, hK.trans (IsotopicB.toSphere hiso), hproj.isDiagramOf, hm, hg⟩,
    fun x => ?_⟩
  have hc : c (g (Q.componentOf (x, 1))) = c (g (Q.componentOf (x, 0))) := by
    rw [hg, hg]
    exact (hsep _ _ _ _ (hm.2.1 x).1).symm
  unfold PD.overComponent PD.underComponent
  cases Q.oddOver x
  · simp only [Bool.false_eq_true, if_false, hc]
  · simp only [if_true, hc]

end BatsonSeed

end StandardForms
