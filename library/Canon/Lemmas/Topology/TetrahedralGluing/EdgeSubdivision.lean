/-
Subdividing the edges of a gluing.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.EdgeStarring
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Canon.Lemmas.Topology.TetrahedralGluing.FaceSubdivision
import Canon.Lemmas.Topology.TetrahedralGluing.Subdivision

/-!
# Gluings subdivided at edges

The tetrahedra of the face subdivision around an edge form a ring, walked by the steps of flags
that keep the first two labels.  When no edge is glued to itself reversed, starring the middle of
every edge gives the barycentric subdivision, and so a gluing of several tetrahedra is joined to
its barycentric subdivision by the four moves, keeping marks at the old vertices.
-/

open Equiv

namespace TetrahedralGluing

variable {σ : Type} (K : TetrahedralGluing σ)

/-- The marks of the old vertices in the barycentric subdivision. -/
def subdivisionMarks (m : σ × Fin 4 → Prop) (c : (σ × Perm (Fin 4)) × Fin 4) : Prop :=
  c.2 = 0 ∧ m (c.1.1, c.1.2 0)

/-- The tetrahedron of the face subdivision at the edge of the first two labels of a flag. -/
def flagFace (x : σ × Perm (Fin 4)) : FaceFlag σ :=
  (x.1, ⟨(x.2 3, x.2 2), x.2.injective.ne (by decide)⟩)

/-- A flag, or the flag with the other end of its first edge. -/
def endFlag (x : σ × Perm (Fin 4)) (e : Fin 2) : σ × Perm (Fin 4) :=
  (x.1, x.2 * if e = 1 then 1 else swap 0 1)

/-- The oriented edge of the first two labels of a flag. -/
def flagEdge (x : σ × Perm (Fin 4)) : K.EndPair :=
  K.endPair (x.1, x.2 0, x.2 1)

/-- The steps that keep the first two labels keep the oriented edge. -/
theorem flagEdge_flagStep {k : Fin 4} (hk : k = 2 ∨ k = 3) (x : σ × Perm (Fin 4)) :
    K.flagEdge (K.flagStep k x) = K.flagEdge x := by
  rcases hk with rfl | rfl
  · simp [flagEdge, flagStep, swap_apply_of_ne_of_ne]
  · exact K.endPair_map (x.2.injective.ne (by decide)) (x.2.injective.ne (by decide))

/-- Permutations of four labels with two values in common. -/
theorem eq_or_eq_mul_swap (p q : Perm (Fin 4)) (h3 : p 3 = q 3) (h2 : p 2 = q 2) :
    q = p ∨ q = p * swap 0 1 := by
  have key : ∀ r : Perm (Fin 4), r 3 = 3 → r 2 = 2 → r = 1 ∨ r = swap 0 1 := by decide +kernel
  exact (key (p⁻¹ * q) (by simp [← h3]) (by simp [← h2])).imp (fun e => (inv_mul_eq_one.1 e).symm)
    inv_mul_eq_iff_eq_mul.1

/-- Two different labels are the last two of some order. -/
theorem exists_perm_last : ∀ a k : Fin 4, a ≠ k → ∃ p : Perm (Fin 4), p 3 = a ∧ p 2 = k := by
  decide +kernel

/-- Permutations of four labels with three values in common are equal. -/
theorem perm_eq_of_three (p q : Perm (Fin 4)) (h1 : p 1 = q 1) (h2 : p 2 = q 2)
    (h3 : p 3 = q 3) : p = q := by
  have key : ∀ r : Perm (Fin 4), r 1 = 1 → r 2 = 2 → r 3 = 3 → r = 1 := by decide +kernel
  exact inv_mul_eq_one.1 (key (p⁻¹ * q) (by simp [← h1]) (by simp [← h2]) (by simp [← h3]))

/-- The face subdivision is exchanged for the barycentric subdivision by starring the edges. -/
theorem markedEquivalent_subdivision_of_face [Finite σ] {m : σ × Fin 4 → Prop}
    (hm : K.RespectsGluing m) (hrev : K.HasNoReversedEdge) :
    MarkedEquivalent ⟨faceSubdivision K, faceMarks m⟩ ⟨subdivision K, subdivisionMarks m⟩ := by
  classical
  let idx := Finite.equivFin K.EndPair
  let S := {x : σ × Perm (Fin 4) // idx (K.flagEdge x) < idx (K.reverse (K.flagEdge x))}
  have hflip : ∀ x : σ × Perm (Fin 4),
      K.flagEdge (x.1, x.2 * swap 0 1) = K.reverse (K.flagEdge x) := fun x => by
    simp [flagEdge]
  have hor : ∀ x : σ × Perm (Fin 4), idx (K.flagEdge x) < idx (K.reverse (K.flagEdge x)) ↔
      ¬idx (K.flagEdge (x.1, x.2 * swap 0 1)) <
        idx (K.reverse (K.flagEdge (x.1, x.2 * swap 0 1))) := by
    intro x
    have hne : K.flagEdge x ≠ K.reverse (K.flagEdge x) :=
      hrev x.1 (x.2 0) (x.2 1) (x.2.injective.ne (by decide))
    have hrr : K.reverse (K.reverse (K.flagEdge x)) = K.flagEdge x := rfl
    rw [hflip, hrr, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (idx.injective.ne hne)⟩
  let step : ∀ k : Fin 4, k = 2 ∨ k = 3 → S → S := fun k hk x =>
    ⟨K.flagStep k x.1, by rw [K.flagEdge_flagStep hk]; exact x.2⟩
  let r : S → S → Prop := fun x y => y = step 2 (.inl rfl) x ∨ y = step 3 (.inr rfl) x
  let O : Quot r → Type := fun j => {x : S // Quot.mk r x = j}
  let move : ∀ (j : Quot r) (k : Fin 4), k = 2 ∨ k = 3 → O j → O j := fun j k hk x =>
    ⟨step k hk x.1, (Quot.sound (by rcases hk with rfl | rfl <;> [exact .inl rfl; exact .inr rfl]
      : r x.1 (step k hk x.1))).symm.trans x.2⟩
  let R : ∀ j, EdgeCycle (O j) := fun j =>
    { left := move j 2 (.inl rfl)
      right := move j 3 (.inr rfl)
      left_left := fun o => Subtype.ext (Subtype.ext (K.flagStep_flagStep 2 o.1.1))
      right_right := fun o => Subtype.ext (Subtype.ext (K.flagStep_flagStep 3 o.1.1))
      left_ne := fun o h => K.flagStep_ne 2 o.1.1 (congrArg (fun o : O j => o.1.1) h)
      right_ne := fun o h => K.flagStep_ne 3 o.1.1 (congrArg (fun o : O j => o.1.1) h)
      connected := fun A hA hcl => by
        obtain ⟨a, ha⟩ := hA
        have mem : ∀ x y : S, r x y → ((∀ h, (⟨x, h⟩ : O j) ∈ A) ↔ ∀ h, (⟨y, h⟩ : O j) ∈ A) := by
          intro x y hxy
          have hj : Quot.mk r x = Quot.mk r y := Quot.sound hxy
          rcases hxy with rfl | rfl
          · exact ⟨fun h h' => (hcl _ (h (hj.trans h'))).1, fun h h' => by
              have := (hcl _ (h (hj.symm.trans h'))).1
              convert this
              exact (Subtype.ext (K.flagStep_flagStep 2 x.1)).symm⟩
          · exact ⟨fun h h' => (hcl _ (h (hj.trans h'))).2, fun h h' => by
              have := (hcl _ (h (hj.symm.trans h'))).2
              convert this
              exact (Subtype.ext (K.flagStep_flagStep 3 x.1)).symm⟩
        refine Set.eq_univ_of_forall fun o => ?_
        have := congrArg (Quot.lift (fun x => ∀ h, (⟨x, h⟩ : O j) ∈ A) fun x y h =>
          propext (mem x y h)) (a.2.trans o.2.symm)
        exact (this.mp fun _ => ha) o.2 }
  have hne : ∀ j, Nonempty (O j) := fun j =>
    let ⟨x, hx⟩ := Quot.exists_rep j
    ⟨⟨x, hx⟩⟩
  let P := Patch.sigma fun j => Patch.ring (R j)
  let Q := Patch.sigma fun j => Patch.edgeStar (R j)
  have hface : Function.Bijective fun x : S => flagFace x.1 := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨t, p⟩, hp⟩ ⟨⟨t', q⟩, hq⟩ h
      simp only [flagFace, Prod.mk.injEq, Subtype.mk.injEq] at h
      obtain ⟨rfl, h3, h2⟩ := h
      rcases eq_or_eq_mul_swap p q h3 h2 with rfl | rfl
      · rfl
      · exact absurd hq ((hor (t, p)).1 hp)
    · rintro ⟨t, ⟨⟨a, k⟩, hak⟩⟩
      obtain ⟨p, rfl, rfl⟩ := exists_perm_last a k hak
      by_cases hp : idx (K.flagEdge (t, p)) < idx (K.reverse (K.flagEdge (t, p)))
      · exact ⟨⟨_, hp⟩, rfl⟩
      · refine ⟨⟨(t, p * swap 0 1), not_not.1 ((hor (t, p)).not.1 hp)⟩, ?_⟩
        simp [flagFace, swap_apply_of_ne_of_ne]
  have hend : Function.Bijective fun x : S × Fin 2 => endFlag x.1.1 x.2 := by
    refine ⟨?_, fun y => ?_⟩
    · rintro ⟨⟨⟨t, p⟩, hp⟩, e⟩ ⟨⟨⟨t', q⟩, hq⟩, e'⟩ h
      obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
      all_goals obtain rfl | rfl : e' = 0 ∨ e' = 1 := by omega
      all_goals simp [endFlag] at h
      all_goals obtain ⟨rfl, h⟩ := h
      · obtain rfl := h
        rfl
      · subst h
        exact absurd hq ((hor (t, p)).1 hp)
      · subst h
        exact absurd hp ((hor (t, q)).1 hq)
      · obtain rfl := h
        rfl
    · by_cases hy : idx (K.flagEdge y) < idx (K.reverse (K.flagEdge y))
      · exact ⟨(⟨y, hy⟩, 1), by simp [endFlag]⟩
      · exact ⟨(⟨(y.1, y.2 * swap 0 1), not_not.1 ((hor y).not.1 hy)⟩, 0),
          by simp [endFlag, mul_assoc]⟩
  let e : (Σ j, O j) ≃ FaceFlag σ :=
    (Equiv.sigmaFiberEquiv (Quot.mk r)).trans (Equiv.ofBijective _ hface)
  let d : (Σ j, O j × Fin 2) ≃ σ × Perm (Fin 4) :=
    (Equiv.sigmaProdDistrib O (Fin 2)).symm.trans
      (((Equiv.sigmaFiberEquiv (Quot.mk r)).prodCongr (Equiv.refl _)).trans
        (Equiv.ofBijective _ hend))
  let π : (Σ j, O j) → Perm (Fin 4) := fun x => x.2.1.1.2
  let ρ : (Σ j, O j × Fin 2) → Perm (Fin 4) := fun x => if x.2.2 = 1 then 1 else swap 0 1
  have he : ∀ j (o : O j), e ⟨j, o⟩ = flagFace o.1.1 := fun j o => rfl
  have hd : ∀ j (o : O j) i, d ⟨j, o, i⟩ = endFlag o.1.1 i := fun j o i => rfl
  have hP : P.HasInner (faceSubdivision K) e π := by
    rintro ⟨⟨j, o⟩, c⟩ g h
    change Sum.map _ _ ((Patch.ring (R j)).partner (.inl (o, c))) = _ at h
    have h3 : o.1.1.2 2 ≠ o.1.1.2 3 := o.1.1.2.injective.ne (by decide)
    fin_cases c
    · simp [Patch.ring] at h
    · simp [Patch.ring] at h
    · simp [Patch.ring] at h
      subst h
      simp [he, π, P, R, move, step, flagFace, faceSubdivision, Patch.sigma, Patch.ring, flagStep,
        h3, swap_apply_apply, mul_assoc, swap_comm]
    · simp [Patch.ring] at h
      subst h
      simp [he, π, P, R, move, step, flagFace, faceSubdivision, Patch.sigma, Patch.ring, flagStep,
        mul_assoc, K.vertexMap_self]
  have hQ : Q.HasInner (subdivision K) d ρ := by
    rintro ⟨⟨j, o, i⟩, c⟩ g h
    change Sum.map _ _ ((Patch.edgeStar (R j)).partner (.inl ((o, i), c))) = _ at h
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals fin_cases c
    all_goals simp [Patch.edgeStar, endLabel] at h
    all_goals subst h
    all_goals simp [hd, ρ, Q, R, move, step, endFlag, subdivision, Patch.sigma, Patch.edgeStar,
      endLabel, flagStep, swap_apply_of_ne_of_ne, mul_assoc,
      show swap (2 : Fin 4) 3 * swap 0 1 = swap 0 1 * swap 2 3 by decide]
  obtain ⟨C, hC⟩ := P.exists_context (faceSubdivision K) e π hP
  refine (P.markedEquivalent_of_context (faceSubdivision K) (faceMarks m) e π hP C hC).symm.trans
    ?_
  let p : Quot r → Prop × Prop := Quot.lift (fun x => (m (x.1.1, x.1.2 0), m (x.1.1, x.1.2 1))) (by
    rintro x y (rfl | rfl)
    · simp [step, flagStep, swap_apply_of_ne_of_ne]
    · have := fun c hc => propext (hm x.1.1 (x.1.2 3) c hc)
      exact (Prod.ext (this _ (x.1.2.injective.ne (by decide)))
        (this _ (x.1.2.injective.ne (by decide)))).symm)
  have hp : ∀ j (o : O j), p j = (m (o.1.1.1, o.1.1.2 0), m (o.1.1.1, o.1.1.2 1)) := fun j o =>
    (congrArg p o.2).symm
  have hold : (fun c : (Σ j, O j) × Fin 4 => faceMarks m (e c.1, π c.1 c.2)) =
      Patch.sigmaMarks fun j => Patch.ringMarks (p j).1 (p j).2 := by
    funext ⟨⟨j, o⟩, c⟩
    simp only [Patch.sigmaMarks, hp j o, faceMarks, he, flagFace, π, Patch.ringMarks,
      EmbeddingLike.apply_eq_iff_eq, ne_eq]
    fin_cases c <;> simp
  have hnew : (fun c : (Σ j, O j × Fin 2) × Fin 4 => subdivisionMarks m (d c.1, ρ c.1 c.2)) =
      Patch.sigmaMarks fun j => Patch.edgeStarMarks (p j).1 (p j).2 := by
    funext ⟨⟨j, o, i⟩, c⟩
    simp only [Patch.sigmaMarks, hp j o, subdivisionMarks, hd, endFlag, ρ, Patch.edgeStarMarks,
      Patch.ringMarks]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals fin_cases c <;> simp [endLabel, swap_apply_of_ne_of_ne]
  rw [hold]
  have : ∀ j, Finite (O j) := fun j => Subtype.finite
  refine ((Patch.MarkedEquivalent.sigma fun j =>
    Patch.markedEquivalent_edgeStar (R j) (p j).1 (p j).2) _ C _).trans ?_
  rw [← hnew]
  refine Q.markedEquivalent_of_context (subdivision K) (subdivisionMarks m) d ρ hQ C
    fun b b' hb => ?_
  obtain ⟨h1, h2⟩ := hC b b' hb
  obtain ⟨j, o, i⟩ := b
  obtain ⟨j', o', i'⟩ := b'
  have hP' : ∀ j (o : O j) (i : Fin 2), P.portSite e π ⟨j, o, i⟩ =
      ((flagFace o.1.1, o.1.1.2 (endLabel i)), o.1.1.2 * swap (endLabel i) 3) := fun j o i => by
    simp [Patch.portSite, P, he, π, Patch.portFace, Patch.sigma, Patch.ring]
  have hQ' : ∀ j (o : O j) (i : Fin 2), Q.portSite d ρ ⟨j, o, i⟩ =
      ((endFlag o.1.1 i, 1), (if i = 1 then 1 else swap 0 1) * swap (endLabel i) 3) :=
    fun j o i => by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals simp [Patch.portSite, Q, hd, ρ, Patch.portFace, Patch.sigma, Patch.edgeStar,
      endLabel]
  simp only [hP'] at h1 h2
  simp only [hQ']
  set u := o.1.1
  set u' := o'.1.1
  set s : Perm (Fin 4) := if i = 1 then 1 else swap 0 1 with hs
  set s' : Perm (Fin 4) := if i' = 1 then 1 else swap 0 1 with hs'
  have sfix : ∀ i : Fin 2, (if i = 1 then 1 else swap (0 : Fin 4) 1) 1 = endLabel i ∧
      (if i = 1 then 1 else swap (0 : Fin 4) 1) 2 = 2 ∧
      (if i = 1 then 1 else swap (0 : Fin 4) 1) 3 = 3 ∧ endLabel i ≠ 2 ∧ endLabel i ≠ 3 := by
    decide +kernel
  obtain ⟨s1, s2, s3, hi2, hi3⟩ := sfix i
  obtain ⟨t1, t2, t3, -, -⟩ := sfix i'
  rw [← hs] at s1 s2 s3
  rw [← hs'] at t1 t2 t3
  have hne3 : u.2 (endLabel i) ≠ u.2 3 := u.2.injective.ne hi3
  have hne2 : u.2 (endLabel i) ≠ u.2 2 := u.2.injective.ne hi2
  simp only [faceSubdivision, flagFace, hne3, hne2, dite_false, if_false, Prod.ext_iff,
    Subtype.ext_iff] at h1 h2
  obtain ⟨⟨ht, h13, h12⟩, h11⟩ := h1
  have hflag : u'.2 * s' = u.2 * s * swap 1 2 := by
    refine perm_eq_of_three _ _ ?_ ?_ ?_ <;>
      simp [t1, t2, t3, s1, s2, s3, swap_apply_of_ne_of_ne, h13, h12, h11]
  refine ⟨Prod.ext (Prod.ext ?_ ?_) rfl, ?_⟩
  · simp [subdivision, flagStep, endFlag, u, u', ht]
  · simp [subdivision, flagStep, endFlag, ← hs, ← hs', hflag]
  · change (1 : Perm (Fin 4)) = _
    have hC' : C.map (.inr ⟨j, o, i⟩) = (u'.2 * swap (endLabel i') 3)⁻¹ *
        swap (u.2 2) (u.2 (endLabel i)) * (u.2 * swap (endLabel i) 3) := by
      rw [h2]
      group
    have hsw : swap (u.2 2) (u.2 (endLabel i)) = u.2 * s * swap 1 2 * (u.2 * s)⁻¹ := by
      rw [← swap_apply_apply, Perm.mul_apply, Perm.mul_apply, s1, s2, swap_comm]
    have hu : u'.2 = u.2 * s * swap 1 2 * s'⁻¹ := by rw [← hflag, mul_inv_cancel_right]
    have hsq : ∀ i : Fin 2, (if i = 1 then 1 else swap (0 : Fin 4) 1) ^ (2 : ℤ) = 1 := fun i => by
      rw [zpow_two]
      split <;> simp
    rw [hC', hsw, hu]
    group
    rw [zpow_neg, hs, hsq i, ← zpow_two, hs', hsq i']
    simp

/-- A gluing of several tetrahedra without reversed edges is joined to its barycentric
subdivision by the four moves, keeping marks at its vertices. -/
theorem markedEquivalent_subdivision [Finite σ] [Nontrivial σ] {m : σ × Fin 4 → Prop}
    (hm : K.RespectsGluing m) (hrev : K.HasNoReversedEdge) :
    MarkedEquivalent ⟨K, m⟩ ⟨subdivision K, subdivisionMarks m⟩ :=
  ((K.markedEquivalent_coneSubdivision m).trans (K.markedEquivalent_faceSubdivision hm)).trans
    (K.markedEquivalent_subdivision_of_face hm hrev)

end TetrahedralGluing
