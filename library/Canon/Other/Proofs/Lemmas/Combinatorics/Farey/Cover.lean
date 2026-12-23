import Canon.Other.Proofs.Lemmas.Combinatorics.Farey.Word
import Canon.Other.Proofs.Skein.ChekhovFock.Gluing

/-!
# Developing a triangle gluing along the Farey tessellation

The darts of a gluing, its pairs of a face and a side, carry a permutation of order three and an
involution that takes a dart to the other dart of its edge and fixes the darts of boundary edges.
So the free product acts on darts and every dart develops the gluing along the whole tessellation:
each word gives the dart lying on its oriented Farey edge. The deck group is the stabiliser.
-/

noncomputable section

namespace Canon.TriangleGluing

open ModularWord
open Fin.NatCast

variable {E F : Type*} (G : TriangleGluing E F)

open Classical in
/-- The other dart of the edge of a dart, or the dart itself on a boundary edge. -/
def oppDart (p : F × Fin 3) : F × Fin 3 :=
  if h : ∃ q, q ≠ p ∧ G.side q.1 q.2 = G.side p.1 p.2 then h.choose else p

/-- The incidences of an edge are finitely many. -/
lemma incidences_finite (e : E) : (G.incidences e).Finite :=
  Set.finite_of_ncard_ne_zero (by
    rcases G.ncard_incidences e with h | h <;> rw [incidences, h] <;> norm_num)

/-- An edge has no three different darts. -/
lemma eq_of_third_dart {p q r : F × Fin 3} (hq : G.side q.1 q.2 = G.side p.1 p.2)
    (hr : G.side r.1 r.2 = G.side p.1 p.2) (hqp : q ≠ p) (hrp : r ≠ p) : q = r := by
  by_contra hqr
  have hsub : ({p, q, r} : Set (F × Fin 3)) ⊆ G.incidences (G.side p.1 p.2) := by
    rintro x (rfl | rfl | rfl)
    exacts [rfl, hq, hr]
  have h := Set.ncard_le_ncard hsub (G.incidences_finite _)
  rw [Set.ncard_insert_of_notMem (by simp [hqp.symm, hrp.symm]) (by simp),
    Set.ncard_pair hqr] at h
  rcases G.ncard_incidences (G.side p.1 p.2) with h' | h' <;>
    rw [incidences, h'] at h <;> omega

/-- The other dart lies on the same edge. -/
@[simp] lemma side_oppDart (p : F × Fin 3) :
    G.side (G.oppDart p).1 (G.oppDart p).2 = G.side p.1 p.2 := by
  unfold oppDart
  split
  next h => exact h.choose_spec.2
  next => rfl

/-- A second dart on the edge of a dart is the other dart. -/
lemma oppDart_eq {p q : F × Fin 3} (h : G.side q.1 q.2 = G.side p.1 p.2) (hne : q ≠ p) :
    G.oppDart p = q := by
  unfold oppDart
  have hex : ∃ q, q ≠ p ∧ G.side q.1 q.2 = G.side p.1 p.2 := ⟨q, hne, h⟩
  rw [dif_pos hex]
  exact G.eq_of_third_dart hex.choose_spec.2 h hex.choose_spec.1 hne

/-- Two darts of one edge are equal or other to each other. -/
lemma eq_or_oppDart_eq {p q : F × Fin 3} (h : G.side q.1 q.2 = G.side p.1 p.2) :
    q = p ∨ q = G.oppDart p :=
  (eq_or_ne q p).imp_right fun hne => (G.oppDart_eq h hne).symm

/-- Passing to the other dart is an involution. -/
@[simp] lemma oppDart_oppDart (p : F × Fin 3) : G.oppDart (G.oppDart p) = p := by
  rcases eq_or_ne (G.oppDart p) p with h | h
  · rw [h, h]
  · exact G.oppDart_eq (G.side_oppDart p).symm h.symm

/-- A dart is its own other dart exactly on a boundary edge. -/
lemma oppDart_eq_self_iff (p : F × Fin 3) :
    G.oppDart p = p ↔ G.IsBoundaryEdge (G.side p.1 p.2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Set.ncard_eq_one.2 ⟨p, Set.eq_singleton_iff_unique_mem.2 ⟨rfl, fun q hq => ?_⟩⟩
    by_contra hne
    exact hne ((G.oppDart_eq hq hne).symm.trans h)
  · obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 h
    have h₁ : p ∈ G.incidences (G.side p.1 p.2) := rfl
    have h₂ : G.oppDart p ∈ G.incidences (G.side p.1 p.2) := G.side_oppDart p
    rw [ha, Set.mem_singleton_iff] at h₁ h₂
    rw [h₂, ← h₁]

/-- The involution of darts. -/
def dartFlip : Equiv.Perm (F × Fin 3) :=
  Function.Involutive.toPerm G.oppDart G.oppDart_oppDart

/-- The passage to the previous side of the same face. -/
def dartRot : Equiv.Perm (F × Fin 3) := Equiv.prodCongr (Equiv.refl F) (Equiv.subRight 1)

lemma dartFlip_sq : G.dartFlip ^ 2 = 1 := by
  ext1 p
  simp only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  exact G.oppDart_oppDart p

lemma dartRot_cube : dartRot (F := F) ^ 3 = 1 := by
  ext1 ⟨f, k⟩
  simp [dartRot, pow_three, Equiv.Perm.mul_apply]
  fin_cases k <;> rfl

/-- The action of the free product on darts. -/
def dartHom : ModularWord →* Equiv.Perm (F × Fin 3) :=
  ModularWord.lift G.dartFlip dartRot G.dartFlip_sq dartRot_cube

/-- The dart developed onto the oriented edge of a word, from the dart `d` on the base edge. -/
def develop (d : F × Fin 3) (g : ModularWord) : F × Fin 3 := (G.dartHom g)⁻¹ d

@[simp] lemma develop_one (d : F × Fin 3) : G.develop d 1 = d := by simp [develop]

/-- Development along a product. -/
lemma develop_mul (d : F × Fin 3) (g h : ModularWord) :
    G.develop d (g * h) = G.develop (G.develop d g) h := by
  simp [develop, Equiv.Perm.mul_apply]

/-- Turning the oriented edge round passes to the other dart. -/
@[simp] lemma develop_flipGen (d : F × Fin 3) : G.develop d flipGen = G.oppDart d := by
  simp only [develop, dartHom, lift_flipGen]
  rfl

/-- Rotating the triangle passes to the next side. -/
@[simp] lemma develop_rotGen (d : F × Fin 3) : G.develop d rotGen = (d.1, d.2 + 1) := by
  simp only [develop, dartHom, lift_rotGen]
  rw [Equiv.Perm.inv_eq_iff_eq]
  simp [dartRot]

/-- A power of the rotation moves as many sides on. -/
lemma develop_rotGen_pow (d : F × Fin 3) (k : ℕ) :
    G.develop d (rotGen ^ k) = (d.1, d.2 + (k : Fin 3)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, develop_mul, ih, develop_rotGen]
    simp [add_assoc]

/-- Development along the inverse leads back. -/
lemma develop_inv {d d' : F × Fin 3} {g : ModularWord} (h : G.develop d g = d') :
    G.develop d' g⁻¹ = d := by
  rw [← h, ← develop_mul, mul_inv_cancel, develop_one]

/-- The deck group of a dart: the words developing it onto itself. -/
def deck (d : F × Fin 3) : Subgroup ModularWord :=
  (MulAction.stabilizer (Equiv.Perm (F × Fin 3)) d).comap G.dartHom

lemma mem_deck {d : F × Fin 3} {g : ModularWord} : g ∈ G.deck d ↔ G.develop d g = d := by
  rw [deck, Subgroup.mem_comap, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def, develop,
    Equiv.Perm.inv_eq_iff_eq, eq_comm]

/-- Deck transformations do not change the developed darts. -/
lemma develop_deck_mul {d : F × Fin 3} {γ : ModularWord} (h : γ ∈ G.deck d) (g : ModularWord) :
    G.develop d (γ * g) = G.develop d g := by
  rw [develop_mul, G.mem_deck.1 h]

/-- Words with the same developed dart differ by a deck transformation. -/
lemma develop_eq_iff {d : F × Fin 3} {g h : ModularWord} :
    G.develop d g = G.develop d h ↔ g * h⁻¹ ∈ G.deck d := by
  rw [mem_deck, develop_mul]
  constructor
  · intro e; rw [e, ← develop_mul, mul_inv_cancel, develop_one]
  · intro e
    have := congrArg (fun x => G.develop x h) e
    simpa [← develop_mul, mul_assoc] using this

end Canon.TriangleGluing

end
