/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.CrossingCount
import Canon.Lemmas.MarkedSurface.SnakeGraph.ItineraryPath
import Canon.Lemmas.MarkedSurface.SnakeGraph.PathCurve
import Canon.Lemmas.Topology.EquivariantLiftHomotopy

/-!
# Every closed loop that does not contract has a closed path of triangles

The deck transformation of a loop translates some lifted triangle by the least number of steps in
the tree of lifted triangles. The steps from that triangle to its translate project to a path of
triangles that closes up without turning back, and the straight curve along it has the same deck
transformation, so it is freely homotopic to the loop.

## Main results

* `FareySet.IdealTriangulation.exists_step_toward`: a step towards another lifted triangle.
* `MarkedSurface.Realisation.exists_followsLoop_of_not_nullhomotopic`: the closed path.
-/

open Set Filter Topology FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace FareySet.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G C E ι : Type*} [Group G] [CircularOrder C]
  [MulAction G C] [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E} {U : IdealTriangulation G p cusp ι} {m : ℕ}
  {T₀ : Surface.IdealTriangulation S (Fin m) ι} {π : C × C × C → Fin m × Fin 3}

/-- Two lifted faces with two consecutive cusps in common are one face with one numbering. -/
theorem IsLiftedFace.eq_of_two {f f' : Fin m} {X Y : Fin 3 → C} (hX : U.IsLiftedFace π f X)
    (hY : U.IsLiftedFace π f' Y) {k k' : Fin 3} (h0 : X k = Y k') (h1 : X (k + 1) = Y (k' + 1)) :
    f = f' ∧ k = k' ∧ X = Y := by
  obtain ⟨hc, hp⟩ := hX k
  obtain ⟨hc', hp'⟩ := hY k'
  rw [h0, h1] at hc hp
  have h2 := hc.unique U.not_crosses hc'
  rw [h2, hp'] at hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  refine ⟨rfl, rfl, funext fun j => ?_⟩
  rcases (show ∀ k j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 by decide) k' j with
    rfl | rfl | rfl
  exacts [h0, h1, h2]

/-- A translate of a lifted face is a lifted face over the same face. -/
theorem IsLiftedFace.smul (hπ : IsCornerMap G U.label T₀.side π) {f : Fin m} {X : Fin 3 → C}
    (hX : U.IsLiftedFace π f X) (g : G) : U.IsLiftedFace π f fun k => g • X k := by
  intro k
  obtain ⟨hc, hp⟩ := hX k
  have := U.isFareyAction
  have hc' : IsCorner U.label (g • X k) (g • X (k + 1)) (g • X (k + 2)) :=
    isCorner_smul U.label_smul _ hc
  exact ⟨hc', ((hπ.eq_iff _ _ _ _ _ _ hc hc').2 ⟨g, rfl⟩).symm.trans hp⟩

/-- A lifted face with a second one on the side of the first at each of its sides is that face,
with the same numbering. -/
theorem IsLiftedFace.eq_of_forall_tripleOnArc {f f₀ : Fin m} {X B : Fin 3 → C}
    (hX : U.IsLiftedFace π f X) (hB : U.IsLiftedFace π f₀ B)
    (h : ∀ k, TripleOnArc (X (k + 1)) (X k) (B 0, B 1, B 2)) : f = f₀ ∧ X = B := by
  have e := eq_rotation_of_tripleOnArc (hX 0).1.1 (hB 0).1.1 (h 0) (h 1) (h 2)
  simp only [Prod.mk.injEq] at e
  rcases e with ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩ | ⟨e0, e1, -⟩
  · exact ⟨(hX.eq_of_two hB (k := 0) (k' := 0) e0.symm e1.symm).1,
      (hX.eq_of_two hB (k := 0) (k' := 0) e0.symm e1.symm).2.2⟩
  · exact ⟨(hX.eq_of_two hB (k := 1) (k' := 0) e0.symm e1.symm).1,
      (hX.eq_of_two hB (k := 1) (k' := 0) e0.symm e1.symm).2.2⟩
  · exact ⟨(hX.eq_of_two hB (k := 2) (k' := 0) e0.symm e1.symm).1,
      (hX.eq_of_two hB (k := 2) (k' := 0) e0.symm e1.symm).2.2⟩

/-- **A step in the tree of lifted triangles.**  From a lifted face either every side has a
second lifted face on the side of the first, or some adjacent face is one step nearer. -/
theorem exists_step_toward (hπ : IsCornerMap G U.label T₀.side π) {f : Fin m} {X B : Fin 3 → C}
    (hX : U.IsLiftedFace π f X) {f₀ : Fin m} (hB : U.IsLiftedFace π f₀ B) :
    (∀ k, TripleOnArc (X (k + 1)) (X k) (B 0, B 1, B 2)) ∨
    ∃ (k l : Fin 3) (f' : Fin m) (Y : Fin 3 → C), U.IsLiftedFace π f' Y ∧ (f, k) ≠ (f', l) ∧
      T₀.side f k = T₀.side f' l ∧ Y l = X (k + 1) ∧ Y (l + 1) = X k ∧
      TripleOnArc (X k) (X (k + 1)) (B 0, B 1, B 2) ∧
      (sepSet U.label (B 0, B 1, B 2) (X 0, X 1, X 2)).ncard =
        (sepSet U.label (B 0, B 1, B 2) (Y 0, Y 1, Y 2)).ncard + 1 ∧
      (sepSet U.label (X 0, X 1, X 2) (Y 0, Y 1, Y 2)).ncard ≤ 1 := by
  by_cases hall : ∀ k, TripleOnArc (X (k + 1)) (X k) (B 0, B 1, B 2)
  · exact Or.inl hall
  obtain ⟨k, hk⟩ := not_forall.1 hall
  obtain ⟨hc, hp⟩ := hX k
  have hk : TripleOnArc (X k) (X (k + 1)) (B 0, B 1, B 2) :=
    ((hB 0).1.tripleOnArc_or U.label_eq_none_of_isDiag U.not_crosses hc.2.1).resolve_right hk
  obtain ⟨u, hu⟩ : ∃ u, sbtw (X k) u (X (k + 1)) := by
    rcases exists_sbtw_of_tripleOnArc (hB 0).1.1 hk with h | h | h <;> exact ⟨_, h⟩
  obtain ⟨w, hw, hw1, hw2⟩ :=
    exists_face_of_label U.not_crosses U.finite_crosses U.exists_crosses hc.2.1 hu
  have hc' : IsCorner U.label (X (k + 1)) (X k) w :=
    ⟨sbtw_cyclic_right hw, by rw [Sym2.eq_swap]; exact hc.2.1, hw1, hw2⟩
  obtain ⟨Y, hY, hl, hl', hl''⟩ := exists_isLiftedFace_of_isCorner hπ hc'
    (f := (π (X (k + 1), X k, w)).1) (k := (π (X (k + 1), X k, w)).2) rfl
  set f' := (π (X (k + 1), X k, w)).1
  set l := (π (X (k + 1), X k, w)).2
  have hne : (f, k) ≠ (f', l) := by
    intro e
    obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ hc hc').1 (hp.trans e)
    simp only [Prod.smul_mk, Prod.mk.injEq] at hg
    have := U.isFareyAction
    have hgg : g * g = 1 := IsFareyAction.eq_one_of_smul_eq _ _ _ hc.ne_fst_snd
      (by rw [mul_smul, hg.1, hg.2.1]) (by rw [mul_smul, hg.2.1, hg.1])
    have h1 : g = 1 := U.eq_one_of_pow_eq_one g 2 two_ne_zero (by rw [sq]; exact hgg)
    rw [h1, one_smul] at hg
    exact hc.ne_fst_snd hg.1
  have hside : T₀.side f k = T₀.side f' l := by
    have e1 := hπ.label_eq _ _ _ hc
    have e2 := hπ.label_eq _ _ _ hc'
    rw [hp] at e1
    rw [Sym2.eq_swap] at e2
    exact Option.some_injective _ (e1.symm.trans e2)
  have hrot : ∀ A : C × C × C, sepSet U.label A (X k, X (k + 1), X (k + 2)) =
      sepSet U.label A (X 0, X 1, X 2) ∧
      sepSet U.label A (X (k + 1), X k, w) = sepSet U.label A (Y 0, Y 1, Y 2) := fun A => by
    refine ⟨by rw [← cornerAt_vertices, sepSet_cornerAt], ?_⟩
    rw [← hl, ← hl', ← hl'', ← cornerAt_vertices, sepSet_cornerAt]
  refine Or.inr ⟨k, l, f', Y, hY, hne, hside, hl, hl', hk, ?_, ?_⟩
  · rcases ncard_sepSet_adjacent U.label_eq_none_of_isDiag U.not_crosses U.finite_crosses
      (hB 0).1 hc hc' with ⟨-, h⟩ | ⟨h, -⟩
    · simp only [zero_add] at h
      rwa [(hrot _).1, (hrot _).2] at h
    · exact absurd ⟨hk, by simpa using h⟩ (not_tripleOnArc_both (hB 0).1.1)
  · have h0 : (sepSet U.label (X k, X (k + 1), X (k + 2))
        (X k, X (k + 1), X (k + 2))).ncard = 0 := by
      rw [eq_empty_of_forall_notMem (s := sepSet U.label _ _)
        fun t ht => not_separates_self hc.1 ht.2, ncard_empty]
    rcases ncard_sepSet_adjacent U.label_eq_none_of_isDiag U.not_crosses U.finite_crosses
      hc hc hc' with ⟨-, h⟩ | ⟨-, h⟩
    · omega
    · rw [sepSet_comm (X 0, X 1, X 2), ← (hrot _).1, sepSet_comm, ← (hrot _).2]
      omega

/-- The face nothing separates from a second one has every side with that face on its side. -/
theorem forall_tripleOnArc_of_ncard_eq_zero (hπ : IsCornerMap G U.label T₀.side π) {f : Fin m}
    {X B : Fin 3 → C} (hX : U.IsLiftedFace π f X) {f₀ : Fin m} (hB : U.IsLiftedFace π f₀ B)
    (h : (sepSet U.label (B 0, B 1, B 2) (X 0, X 1, X 2)).ncard = 0) :
    ∀ k, TripleOnArc (X (k + 1)) (X k) (B 0, B 1, B 2) :=
  (exists_step_toward hπ hX hB).resolve_right fun ⟨_, _, _, _, _, _, _, _, _, _, e, _⟩ => by omega

/-- Nothing separates a face all whose sides have a second face on their side from that face. -/
theorem ncard_sepSet_eq_zero {f f₀ : Fin m} {X B : Fin 3 → C} (hX : U.IsLiftedFace π f X)
    (hB : U.IsLiftedFace π f₀ B)
    (h : ∀ k, TripleOnArc (X (k + 1)) (X k) (B 0, B 1, B 2)) :
    (sepSet U.label (B 0, B 1, B 2) (X 0, X 1, X 2)).ncard = 0 := by
  rw [(hX.eq_of_forall_tripleOnArc hB h).2,
    eq_empty_of_forall_notMem (s := sepSet U.label (B 0, B 1, B 2) (B 0, B 1, B 2))
      fun t ht => not_separates_self (hB 0).1.1 ht.2, ncard_empty]

/-- **A geodesic chain to a lifted face over the same labels.**  The steps from a lifted face to
another one, as many as separate them, none turning back. -/
theorem exists_chain (hπ : IsCornerMap G U.label T₀.side π) {f₀ : Fin m} {B : Fin 3 → C}
    (hB : U.IsLiftedFace π f₀ B) (n : ℕ) {f : Fin m} {X : Fin 3 → C}
    (hX : U.IsLiftedFace π f X)
    (hn : (sepSet U.label (B 0, B 1, B 2) (X 0, X 1, X 2)).ncard = n) :
    ∃ (fc : ℕ → Fin m) (cl : ℕ → Fin 3 → C) (ex en : ℕ → Fin 3),
      cl 0 = X ∧ fc 0 = f ∧ (∀ i ≤ n, U.IsLiftedFace π (fc i) (cl i)) ∧
      (∀ k, TripleOnArc (cl n (k + 1)) (cl n k) (B 0, B 1, B 2)) ∧
      ∀ i < n, (fc i, ex i) ≠ (fc (i + 1), en i) ∧
        T₀.side (fc i) (ex i) = T₀.side (fc (i + 1)) (en i) ∧
        cl (i + 1) (en i) = cl i (ex i + 1) ∧ cl (i + 1) (en i + 1) = cl i (ex i) ∧
        TripleOnArc (cl i (ex i)) (cl i (ex i + 1)) (B 0, B 1, B 2) ∧
        (sepSet U.label (cl i 0, cl i 1, cl i 2) (cl (i + 1) 0, cl (i + 1) 1, cl (i + 1) 2)).ncard
          ≤ 1 := by
  induction n generalizing f X with
  | zero =>
    exact ⟨fun _ => f, fun _ => X, fun _ => 0, fun _ => 0, rfl, rfl, fun _ _ => hX,
      forall_tripleOnArc_of_ncard_eq_zero hπ hX hB hn, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    rcases exists_step_toward hπ hX hB with h | ⟨k, l, f', Y, hY, hne, hs, h0, h1, hk, hc, hxy⟩
    · rw [ncard_sepSet_eq_zero hX hB h] at hn
      omega
    obtain ⟨fc, cl, ex, en, hcl0, hfc0, hf, hend, hstep⟩ := ih hY (by omega)
    refine ⟨fun i => i.casesOn f fc, fun i => i.casesOn X cl, fun i => i.casesOn k ex,
      fun i => i.casesOn l en, rfl, rfl, fun i hi => ?_, hend, fun i hi => ?_⟩
    · cases i with
      | zero => exact hX
      | succ i => exact hf i (by omega)
    · cases i with
      | zero =>
        subst hfc0 hcl0
        exact ⟨hne, hs, h0, h1, hk, hxy⟩
      | succ i => exact hstep i (by omega)

/-- **The axis of a translation.**  A deck transformation other than the identity translates some
lifted face along a chain that does not turn back, where it closes up either. -/
theorem exists_periodic_chain (hπ : IsCornerMap G U.label T₀.side π) {g : G} (hg : g ≠ 1)
    {f₁ : Fin m} {X₁ : Fin 3 → C} (hX₁ : U.IsLiftedFace π f₁ X₁) :
    ∃ (n : ℕ) (fc : ℕ → Fin m) (cl : ℕ → Fin 3 → C) (ex en : ℕ → Fin 3),
      0 < n ∧ fc n = fc 0 ∧ (∀ i ≤ n, U.IsLiftedFace π (fc i) (cl i)) ∧
      (∀ k, cl n k = g • cl 0 k) ∧
      (∀ i < n, (fc i, ex i) ≠ (fc (i + 1), en i) ∧
        T₀.side (fc i) (ex i) = T₀.side (fc (i + 1)) (en i) ∧
        cl (i + 1) (en i) = cl i (ex i + 1) ∧ cl (i + 1) (en i + 1) = cl i (ex i)) ∧
      (∀ i, i + 1 < n → en i ≠ ex (i + 1)) ∧ en (n - 1) ≠ ex 0 := by
  classical
  have := U.isFareyAction
  let D : (Fin 3 → C) → ℕ := fun X =>
    (sepSet U.label (g • X 0, g • X 1, g • X 2) (X 0, X 1, X 2)).ncard
  have hex : ∃ d, ∃ f X, U.IsLiftedFace π f X ∧ D X = d := ⟨_, f₁, X₁, hX₁, rfl⟩
  obtain ⟨f, X, hX, hD⟩ := Nat.find_spec hex
  set n := Nat.find hex
  have hB := hX.smul hπ g
  obtain ⟨fc, cl, ex, en, hcl0, hfc0, hf, hend, hstep⟩ := exists_chain hπ hB n hX hD
  -- the last face is the translate of the first, with the same numbering
  have hlast := (hf n le_rfl).eq_of_forall_tripleOnArc hB hend
  have hpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · refine absurd ?_ hg
      have e : X = fun k => g • X k := by
        rw [← hlast.2, h, hcl0]
      exact IsFareyAction.eq_one_of_smul_eq g _ _ (hX.ne 0) (congrFun e 0).symm
        (congrFun e (0 + 1)).symm
    · exact h
  have hturn : ∀ i, i + 1 < n → en i ≠ ex (i + 1) := by
    intro i hi e
    obtain ⟨-, -, e0, e1, hk, -⟩ := hstep i (by omega)
    obtain ⟨-, -, -, -, hk', -⟩ := hstep (i + 1) hi
    rw [← e, e0, e1] at hk'
    exact not_tripleOnArc_both (hB 0).1.1 ⟨hk, hk'⟩
  refine ⟨n, fc, cl, ex, en, hpos, hlast.1.trans hfc0.symm, hf,
    fun k => by rw [congrFun hlast.2 k, hcl0],
    fun i hi => ⟨(hstep i hi).1, (hstep i hi).2.1, (hstep i hi).2.2.1, (hstep i hi).2.2.2.1⟩,
    hturn, fun e => ?_⟩
  obtain ⟨hne, -, e0, e1, -, -⟩ := hstep (n - 1) (by omega)
  obtain ⟨hne0, -, f0, f1, -, -⟩ := hstep 0 hpos
  have hnn : n - 1 + 1 = n := by omega
  rw [hnn, hlast.2] at e0 e1
  rw [hcl0] at f0 f1
  -- the face before the last would be the translate of the second
  have hsame := ((hf 1 hpos).smul hπ g).eq_of_two (hf (n - 1) (by omega)) (k := en 0)
    (k' := ex (n - 1)) (by simp only [f0, ← e1, e]) (by simp only [f1, ← e0, e])
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | h1
  · rw [show n - 1 = 0 by omega] at e
    refine hne0 ?_
    rw [e, show (0 : ℕ) + 1 = n from h1, hlast.1, hfc0]
  · have hle : ∀ j, 1 ≤ j → j ≤ n →
        (sepSet U.label (cl 1 0, cl 1 1, cl 1 2) (cl j 0, cl j 1, cl j 2)).ncard ≤ j - 1 := by
      intro j hj hjn
      induction j, hj using Nat.le_induction with
      | base =>
        rw [eq_empty_of_forall_notMem
          (s := sepSet U.label (cl 1 0, cl 1 1, cl 1 2) (cl 1 0, cl 1 1, cl 1 2))
          fun t ht => not_separates_self (hf 1 hpos 0).1.1 ht.2, ncard_empty]
      | succ j hj ih =>
        have hj' := ih (by omega)
        have h := ncard_sepSet_le U.label_eq_none_of_isDiag U.not_crosses U.finite_crosses
          (hf 1 hpos 0).1 (hf j (by omega) 0).1 (hf (j + 1) hjn 0).1
        have h' := (hstep j (by omega)).2.2.2.2.2
        omega
    have hmin := Nat.find_le (h := hex)
      (n := D (cl 1)) ⟨fc 1, cl 1, hf 1 hpos, rfl⟩
    have h := hle (n - 1) (by omega) (by omega)
    rw [sepSet_comm] at h
    have e' := hsame.2.2
    simp only [D] at hmin
    rw [congrFun e' 0, congrFun e' 1, congrFun e' 2] at hmin
    omega

end FareySet.IdealTriangulation

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

/-- **Every closed loop that does not contract is homotopic to one that follows a closed path of
triangles.** -/
theorem Realisation.exists_followsLoop_of_not_nullhomotopic (R : Realisation o T)
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ¬ ζ.Nullhomotopic) :
    ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d)
      (η : C(Circle, {x : S // x ∉ (↑M : Set S)})), ζ.Homotopic η ∧ c.FollowsLoop η := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  have := L.isQuotientCoveringMap.toContinuousConstSMul
  have hpc : Continuous p := L.isQuotientCoveringMap.isCoveringMap.continuous
  have hsmul : ∀ (a : G) e, p (a • e) = p e := fun a e => L.isQuotientCoveringMap.map_smul a
  obtain ⟨g, K, hK, hKp, hKg⟩ := L.exists_isLoopDeck
    (CrossingPath.continuous_loopCurve ζ.continuous) (CrossingPath.periodic_loopCurve ζ)
  have hg : g ≠ 1 := by
    rintro rfl
    exact hζ (Circle.nullhomotopic_of_lift hpc hsmul (g := (1 : G)) (fun e => one_smul G e) hK
      (by simpa using hKg 0) ζ fun t _ => hKp t)
  obtain ⟨x⟩ : Nonempty (Fin R.faceCount) := by
    obtain ⟨f, -, -⟩ := R.triangulation.exists_faceMap_eq (ζ 1)
    exact ⟨f⟩
  obtain ⟨X₁, hX₁⟩ := exists_isLiftedFace hπ x
  obtain ⟨n, fc, cl, ex, en, hn, hclosed, hf, hlast, hstep, hturn, hwrap⟩ :=
    exists_periodic_chain hπ hg hX₁
  have hlab : ∀ j : Fin n, ∃ i, R.triangulation.side (fc j) (ex j) = Sum.inl i := by
    intro j
    obtain ⟨hne, hsame, -⟩ := hstep j j.2
    rcases h : R.triangulation.side (fc j) (ex j) with i | b
    · exact ⟨i, rfl⟩
    · obtain ⟨q, -, hq⟩ := (R.isBoundaryEdge_iff (Sum.inr b)).2 rfl
      exact absurd ((hq (_, _) h).trans (hq (_, _) (hsame.symm.trans h)).symm) hne
  choose lab hlab using hlab
  let c : CrossingPath R.triangulation.side n :=
    { exists_triangulation := R.triangulation.exists_side_eq
      face := fun j => fc j
      exit := fun j => ex j
      entry := fun j => en j
      label := lab
      side_exit := fun j => by simpa using hlab j
      side_entry := fun j => by
        simp only [Fin.val_succ]
        exact (hstep j j.2).2.1.symm.trans (hlab j)
      exit_ne_entry := fun j => by simpa using (hstep j j.2).1
      entry_ne_exit := fun j j' h => h ▸ hturn j (h ▸ j'.2) }
  have hcl : c.IsClosed := ⟨hn, by simpa [c] using hclosed.symm, fun j j' h h' => by
    show en j ≠ ex j'
    rwa [show (j : ℕ) = n - 1 by omega, h']⟩
  obtain ⟨γ, t, h, hp, h01, hh, hpos, hoff⟩ := c.exists_passesThrough_closed hn hcl.2.1
  -- the closed curve
  let γ' : ℝ → {x : S // x ∉ (↑M : Set S)} := fun s =>
    ⟨γ (Int.fract s), hoff _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩⟩
  have hγ' : Continuous γ' := (hp.1.comp_fract'' h01).subtype_mk _
  have hsurj : Function.Surjective fun s : ℝ => Circle.exp (2 * Real.pi * s) := fun z =>
    ⟨Complex.arg (z : ℂ) / (2 * Real.pi),
      by simp [mul_div_cancel₀, Real.pi_ne_zero, Circle.exp_arg]⟩
  have hq : Topology.IsQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
    Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap.comp
      (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isQuotientMap
  have hfac : ∀ a b : ℝ, Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) →
      γ' a = γ' b := fun a b e => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
    have : a = b + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    exact Subtype.ext (congrArg γ (by rw [this, Int.fract_add_intCast]))
  let η₀ : Circle → {x : S // x ∉ (↑M : Set S)} := fun z => γ' (Function.surjInv hsurj z)
  have hη : ∀ s, η₀ (Circle.exp (2 * Real.pi * s)) = γ' s := fun s =>
    hfac _ _ (Function.surjInv_eq hsurj _)
  let η : C(Circle, {x : S // x ∉ (↑M : Set S)}) :=
    ⟨η₀, hq.continuous_iff.2 (hγ'.congr fun s => (hη s).symm)⟩
  have heq : EqOn (fun s => (η (Circle.exp (2 * Real.pi * s))).1) γ (Icc 0 1) := fun s hs => by
    show (η₀ _).1 = _
    rw [hη]
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp [γ', h01]
    · simp [γ', Int.fract_eq_self.2 ⟨hs.1, hlt⟩]
  have hpη : c.PassesThrough (fun s => (η (Circle.exp (2 * Real.pi * s))).1) t h := by
    obtain ⟨hγ, ht, ht0, htl, hhc, hin, hside⟩ := hp
    refine ⟨hγ.congr heq, ht, ht0, htl, hhc, fun j s hs => ?_, hside⟩
    obtain ⟨hx, hps, e⟩ := hin j s hs
    exact ⟨hx, hps, e.trans (heq ⟨ht0.symm.le.trans ((ht.monotone (Fin.zero_le _)).trans hs.1.le),
      (hs.2.le.trans (ht.monotone (Fin.le_last _))).trans htl.le⟩).symm⟩
  have hfollow : c.FollowsLoop η := ⟨hcl, 0, t, h, by simpa using hpη, hh, hpos⟩
  -- its deck transformation is conjugate to that of the loop
  obtain ⟨g', cl', ⟨K', hK', hKp', hKg'⟩, hcl', hlink', hg'⟩ :=
    hfollow.exists_isLoopDeck (ContinuousMap.Homotopic.refl η) hπ hL
  obtain ⟨a, ha⟩ := (hπ.eq_iff _ _ _ _ _ _ (hf 0 (Nat.zero_le _) 0).1 (hcl' 0 (by omega) 0).1).1
    ((hf 0 (Nat.zero_le _) 0).2.trans (hcl' 0 (by omega) 0).2.symm)
  have hsync : ∀ i ≤ n, ∀ k, cl' i k = a • cl i k := by
    intro i hi
    induction i with
    | zero =>
      intro k
      simp only [Prod.smul_mk, Prod.mk.injEq] at ha
      exact (congrFun (((hf 0 (Nat.zero_le _)).smul hπ a).eq_of_two (hcl' 0 (by omega))
        (k := 0) (k' := 0) ha.1 ha.2.1).2.2 k).symm
    | succ i ih =>
      intro k
      obtain ⟨e0, e1⟩ := hlink' i (by omega)
      obtain ⟨-, -, d0, d1⟩ := hstep i (by omega)
      exact (congrFun (((hf (i + 1) hi).smul hπ a).eq_of_two (hcl' (i + 1) (by omega))
        (k := en i) (k' := en i)
        (by rw [e0, ih (by omega)]; simp only [c, d0])
        (by rw [e1, ih (by omega)]; simp only [c, d1])).2.2 k).symm
  have hconj : g' = a * g * a⁻¹ := by
    have key : ∀ k, g' • a • cl 0 k = a • g • cl 0 k := fun k => by
      rw [← hsync 0 (Nat.zero_le _), ← hg' k, hsync n le_rfl, hlast]
    have : (a * g)⁻¹ * (g' * a) = 1 := IsFareyAction.eq_one_of_smul_eq _ _ _
      ((hf 0 (Nat.zero_le _)).ne 0)
      (by rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, key])
      (by rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, key])
    rw [eq_mul_inv_iff_mul_eq]
    exact (inv_mul_eq_one.1 this).symm
  have hhom : ζ.Homotopic η := by
    refine Circle.homotopic_of_lifts hpc hsmul (g := g) hK (hK'.const_smul a⁻¹)
      (by simpa using hKg 0) ?_ ζ η (fun s _ => hKp s) fun s _ => ?_
    · show a⁻¹ • K' 1 = g • a⁻¹ • K' 0
      rw [show (1 : ℝ) = 0 + 1 by simp, hKg', hconj, ← mul_smul, ← mul_smul]
      congr 1
      group
    · show p (a⁻¹ • K' s) = _
      rw [hsmul, hKp']
      rfl
  exact ⟨n, c, η, hhom, hfollow⟩

end MarkedSurface
