import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Straight

/-!
# A block of a strip

The diagram of a strip whose strands run straight, but for a block of neighbouring strands which
enter a hole. Blocks stack hole in hole, and a straight block leaves the straight strip.
-/

noncomputable section

namespace Canon.ArcCode

open Sum Relation

variable {n m a : ℕ} (h : a + n ≤ m)

/-- The one hole of a block. -/
abbrev blockHoles (n : ℕ) : Fin 1 → ℕ := fun _ => n + n

/-- The place in the strip of a strand of the block. -/
def blockIndex (c : Fin n) : Fin m := ⟨a + c, by omega⟩

/-- A strand is one of the block or lies outside it. -/
theorem exists_blockIndex (j : Fin m) :
    (∃ c, j = blockIndex h c) ∨ ∀ c, j ≠ blockIndex h c := by
  by_cases hj : ∃ c, j = blockIndex h c
  exacts [.inl hj, .inr fun c hc => hj ⟨c, hc⟩]

/-- Where a strand of a strip with a block starts: at an end `e` of the hole, or at the other end
`o` of the strip. -/
def blockStart (e : Fin n → Fin (n + n)) (o : Fin m → Fin (m + m)) (j : Fin m) :
    Point (blockHoles n) (m + m) :=
  if hj : a ≤ j ∧ (j : ℕ) < a + n then inl ⟨0, e ⟨j - a, by omega⟩⟩ else inr (o j)

/-- The pairing of a block. -/
def blockPairing : Point (blockHoles n) (m + m) → Point (blockHoles n) (m + m)
  | inl ⟨_, x⟩ => inr (endCases (fun c => outerEnd (blockIndex h c))
      (fun c => innerEnd (blockIndex h c)) x)
  | inr o => endCases (blockStart (a := a) outerEnd innerEnd)
      (blockStart (a := a) innerEnd outerEnd) o

theorem blockPairing_hole_outerEnd (i : Fin 1) (c : Fin n) :
    blockPairing h (inl ⟨i, outerEnd c⟩) = inr (outerEnd (blockIndex h c)) :=
  congrArg inr (endCases_outerEnd _ _ c)

theorem blockPairing_hole_innerEnd (i : Fin 1) (c : Fin n) :
    blockPairing h (inl ⟨i, innerEnd c⟩) = inr (innerEnd (blockIndex h c)) :=
  congrArg inr (endCases_innerEnd _ _ c)

theorem blockPairing_outerEnd_blockIndex (c : Fin n) :
    blockPairing h (inr (outerEnd (blockIndex h c))) = inl ⟨0, outerEnd c⟩ := by
  have hc : a ≤ (blockIndex h c : ℕ) ∧ (blockIndex h c : ℕ) < a + n :=
    ⟨Nat.le_add_right a c, Nat.add_lt_add_left c.isLt a⟩
  refine (endCases_outerEnd _ _ _).trans ((dif_pos hc).trans ?_)
  exact congrArg (fun x : Fin n => (inl ⟨0, outerEnd x⟩ : Point (blockHoles n) (m + m)))
    (Fin.ext (Nat.add_sub_cancel_left a c))

theorem blockPairing_innerEnd_blockIndex (c : Fin n) :
    blockPairing h (inr (innerEnd (blockIndex h c))) = inl ⟨0, innerEnd c⟩ := by
  have hc : a ≤ (blockIndex h c : ℕ) ∧ (blockIndex h c : ℕ) < a + n :=
    ⟨Nat.le_add_right a c, Nat.add_lt_add_left c.isLt a⟩
  refine (endCases_innerEnd _ _ _).trans ((dif_pos hc).trans ?_)
  exact congrArg (fun x : Fin n => (inl ⟨0, innerEnd x⟩ : Point (blockHoles n) (m + m)))
    (Fin.ext (Nat.add_sub_cancel_left a c))

theorem not_inBlock {j : Fin m} (hj : ∀ c, j ≠ blockIndex h c) :
    ¬(a ≤ j ∧ (j : ℕ) < a + n) := fun hj' =>
  hj ⟨j - a, by omega⟩ (Fin.ext (Nat.add_sub_cancel' hj'.1).symm)

theorem blockPairing_outerEnd {j : Fin m} (hj : ∀ c, j ≠ blockIndex h c) :
    blockPairing h (inr (outerEnd j)) = inr (innerEnd j) :=
  (endCases_outerEnd _ _ j).trans (dif_neg (not_inBlock h hj))

theorem blockPairing_innerEnd {j : Fin m} (hj : ∀ c, j ≠ blockIndex h c) :
    blockPairing h (inr (innerEnd j)) = inr (outerEnd j) :=
  (endCases_innerEnd _ _ j).trans (dif_neg (not_inBlock h hj))

theorem blockPairing_blockPairing (x : Point (blockHoles n) (m + m)) :
    blockPairing h (blockPairing h x) = x := by
  rcases x with ⟨i, r⟩ | o
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := n) r
    · rw [blockPairing_hole_outerEnd, blockPairing_outerEnd_blockIndex]
    · rw [blockPairing_hole_innerEnd, blockPairing_innerEnd_blockIndex]
  · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end o <;> obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
    · rw [blockPairing_outerEnd_blockIndex, blockPairing_hole_outerEnd]
    · rw [blockPairing_outerEnd h hj, blockPairing_innerEnd h hj]
    · rw [blockPairing_innerEnd_blockIndex, blockPairing_hole_innerEnd]
    · rw [blockPairing_innerEnd h hj, blockPairing_outerEnd h hj]

theorem blockPairing_ne (x : Point (blockHoles n) (m + m)) : blockPairing h x ≠ x := by
  have hne : ∀ j : Fin m, (outerEnd j : Fin (m + m)) ≠ innerEnd j := fun j e => by
    have := val_innerEnd j
    have := congrArg Fin.val e
    simp only [outerEnd, Fin.val_castAdd] at *
    omega
  rcases x with ⟨i, r⟩ | o
  · exact inr_ne_inl
  · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end o <;> obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
    · rw [blockPairing_outerEnd_blockIndex]; exact inl_ne_inr
    · rw [blockPairing_outerEnd h hj]; exact fun e => hne j (inr_injective e).symm
    · rw [blockPairing_innerEnd_blockIndex]; exact inl_ne_inr
    · rw [blockPairing_innerEnd h hj]; exact fun e => hne j (inr_injective e)

include h in
/-- The partial sums through the block split off the part before it. -/
theorem prefixSum_block (f : Fin m → ZMod 2) (t : ℕ) (ht : t ≤ n) :
    prefixSum f (a + t) = prefixSum f a + prefixSum (fun c => f (blockIndex h c)) t := by
  induction t with
  | zero => simp [prefixSum]
  | succ t ih =>
    have h₁ := prefixSum_succ f ⟨a + t, by omega⟩
    have h₂ := prefixSum_succ (fun c => f (blockIndex h c)) ⟨t, by omega⟩
    simp only at h₁ h₂
    rw [← Nat.add_assoc, h₁, ih (by omega), h₂, add_assoc]
    rfl

/-- The strip of straight strands with a hole for a block of them. -/
def block : ArcCode (blockHoles n) (m + m) :=
  .mk
    (numFreeCircles := 0)
    (arc := Function.Involutive.toPerm (blockPairing h) (blockPairing_blockPairing h))
    (arc_arc := blockPairing_blockPairing h)
    (arc_ne := blockPairing_ne h)
    (isPlanar := isPlanarPairing_of_faceFunction (blockPairing_blockPairing h)
      (blockPairing_ne h) fun g hg hhole hrim => by
        let b : Fin (m + m) → ZMod 2 := fun o => g (inr o)
        let u : Fin (n + n) → ZMod 2 := fun x => g (inl ⟨0, x⟩)
        let bo : Fin m → ZMod 2 := fun j => b (outerEnd j)
        let bi : Fin m → ZMod 2 := fun j => b (innerEnd j)
        have huo : (fun c => bo (blockIndex h c)) = fun c => u (outerEnd c) := funext fun c =>
          (congrArg g (blockPairing_hole_outerEnd h 0 c)).symm.trans (hg (inl ⟨0, outerEnd c⟩))
        have hui : (fun c => bi (blockIndex h c)) = fun c => u (innerEnd c) := funext fun c =>
          (congrArg g (blockPairing_hole_innerEnd h 0 c)).symm.trans (hg (inl ⟨0, innerEnd c⟩))
        have houtside : ∀ j, (∀ c, j ≠ blockIndex h c) → bi j = bo j := fun j hj =>
          (congrArg g (blockPairing_outerEnd h hj)).symm.trans (hg (inr (outerEnd j)))
        -- before and after the block both sides of the strip have one partial sum
        have hblock : prefixSum (fun c => u (innerEnd c)) n =
            prefixSum (fun c => u (outerEnd c)) n := by
          rw [prefixSum_self, prefixSum_self]
          have := sum_ends u
          rw [show ∑ x, u x = 0 from hhole 0] at this
          exact (CharTwo.add_eq_zero.1 this.symm).symm
        have hend : prefixSum bi a = prefixSum bo a →
            prefixSum bi (a + n) = prefixSum bo (a + n) := fun e => by
          rw [prefixSum_block h bi n le_rfl, prefixSum_block h bo n le_rfl, e, huo, hui, hblock]
        have hbelow : ∀ t, t ≤ a → prefixSum bi t = prefixSum bo t := by
          intro t ht
          induction t with
          | zero => rfl
          | succ t ih =>
            have hj : ∀ c, (⟨t, by omega⟩ : Fin m) ≠ blockIndex h c := fun c e => by
              have : t = a + c := congrArg Fin.val e
              omega
            rw [prefixSum_succ bi ⟨t, by omega⟩, prefixSum_succ bo ⟨t, by omega⟩, houtside _ hj]
            exact congrArg (· + _) (ih (by omega))
        have habove : ∀ t, a + n + t ≤ m →
            prefixSum bi (a + n + t) = prefixSum bo (a + n + t) := by
          intro t ht
          induction t with
          | zero => exact hend (hbelow a le_rfl)
          | succ t ih =>
            have hj : ∀ c, (⟨a + n + t, by omega⟩ : Fin m) ≠ blockIndex h c := fun c e => by
              have : a + n + t = a + c := congrArg Fin.val e
              omega
            rw [← Nat.add_assoc, prefixSum_succ bi ⟨a + n + t, by omega⟩,
              prefixSum_succ bo ⟨a + n + t, by omega⟩, houtside _ hj]
            exact congrArg (· + _) (ih (by omega))
        have hsame : ∀ j : Fin m, (∀ c, j ≠ blockIndex h c) →
            prefixSum bi j = prefixSum bo j := fun j hj => by
          rcases not_and_or.1 (not_inBlock h hj) with hj' | hj'
          · exact hbelow j (by omega)
          · rw [show (j : ℕ) = a + n + (j - (a + n)) by omega]
            exact habove _ (by omega)
        have hrimOuter : ∀ j : Fin m,
            prefixSum b (outerEnd j + 1 : ℕ) = prefixSum bo j + bo j := fun j => by
          rw [prefixSum_succ b (outerEnd j)]
          exact congrArg (· + _) (prefixSum_outerEnd b j j.isLt.le)
        have hrimInner : ∀ j : Fin m, prefixSum b (innerEnd j + 1 : ℕ) = prefixSum bi j
            := fun j => by
          rw [show (innerEnd j : ℕ) + 1 = m + m - j by have := val_innerEnd j; omega,
            prefixSum_innerEnd hrim _ j.isLt.le]
        have hholeOuter : ∀ c : Fin n,
            prefixSum u (outerEnd c : ℕ) = prefixSum (fun c => u (outerEnd c)) c := fun c =>
          prefixSum_outerEnd u c c.isLt.le
        have hholeInner : ∀ c : Fin n, prefixSum u (innerEnd c : ℕ) + u (innerEnd c) =
            prefixSum (fun c => u (innerEnd c)) c := fun c => by
          rw [← prefixSum_succ, show (innerEnd c : ℕ) + 1 = n + n - c by
            have := val_innerEnd c; omega, prefixSum_innerEnd (hhole 0) _ c.isLt.le]
        have hinto : ∀ c : Fin n, prefixSum b (outerEnd (blockIndex h c) + 1 : ℕ) =
            prefixSum bo a + prefixSum u (outerEnd c : ℕ) + u (outerEnd c) := fun c => by
          rw [hrimOuter, show ((blockIndex h c : Fin m) : ℕ) = a + c from rfl,
            prefixSum_block h bo c c.isLt.le, huo, congrFun huo c, hholeOuter]
        have hout : ∀ c : Fin n, prefixSum b (innerEnd (blockIndex h c) + 1 : ℕ) =
            prefixSum bo a + prefixSum u (innerEnd c : ℕ) + u (innerEnd c) := fun c => by
          rw [hrimInner, show ((blockIndex h c : Fin m) : ℕ) = a + c from rfl,
            prefixSum_block h bi c c.isLt.le, hui, hbelow a le_rfl, add_assoc (prefixSum bo a),
            hholeInner]
        refine ⟨Sum.elim (fun y => prefixSum bo a + prefixSum (fun j => g (inl ⟨y.1, j⟩)) y.2)
          fun o => prefixSum b (o + 1), ?_, ?_⟩
        · rintro (⟨i, r⟩ | o)
          · show _ + prefixSum (fun j => g (inl ⟨i, j⟩)) (finRotate _ r) = _
            rw [prefixSum_finRotate (hhole i) r, ← add_assoc]
            rfl
          · exact prefixSum_finRotate_symm hrim o
        · rintro (⟨i, r⟩ | o)
          · obtain rfl : i = 0 := Subsingleton.elim _ _
            obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := n) r
            · show Sum.elim _ _ (blockPairing h (inl ⟨0, outerEnd c⟩)) = _
              rw [blockPairing_hole_outerEnd]
              exact hinto c
            · show Sum.elim _ _ (blockPairing h (inl ⟨0, innerEnd c⟩)) = _
              rw [blockPairing_hole_innerEnd]
              exact hout c
          · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end o <;>
              obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
            · show Sum.elim _ _ (blockPairing h (inr (outerEnd (blockIndex h c)))) = _
              rw [blockPairing_outerEnd_blockIndex]
              show prefixSum bo a + prefixSum u (outerEnd c : ℕ) =
                prefixSum b (outerEnd (blockIndex h c) + 1 : ℕ) + bo (blockIndex h c)
              rw [hinto, congrFun huo c, add_assoc (prefixSum bo a + _),
                CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
            · show Sum.elim _ _ (blockPairing h (inr (outerEnd j))) = _
              rw [blockPairing_outerEnd h hj]
              show prefixSum b (innerEnd j + 1 : ℕ) = prefixSum b (outerEnd j + 1 : ℕ) + bo j
              rw [hrimOuter, hrimInner, hsame j hj, add_assoc,
                CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
            · show Sum.elim _ _ (blockPairing h (inr (innerEnd (blockIndex h c)))) = _
              rw [blockPairing_innerEnd_blockIndex]
              show prefixSum bo a + prefixSum u (innerEnd c : ℕ) =
                prefixSum b (innerEnd (blockIndex h c) + 1 : ℕ) + bi (blockIndex h c)
              rw [hout, congrFun hui c, add_assoc (prefixSum bo a + _),
                CharTwo.add_self_eq_zero (R := ZMod 2), add_zero]
            · show Sum.elim _ _ (blockPairing h (inr (innerEnd j))) = _
              rw [blockPairing_innerEnd h hj]
              show prefixSum b (outerEnd j + 1 : ℕ) = prefixSum b (innerEnd j + 1 : ℕ) + bi j
              rw [hrimOuter, hrimInner, hsame j hj, houtside j hj])

/-- The inner diagrams when blocks are stacked. -/
def blockInner (i : Fin 2) : ArcCode (blockHoles n) (stackHoles m i) :=
  match i with
  | 0 => block h
  | 1 => block h

/-- The inner diagram when a stack is put into a block. -/
def stackInner (n : ℕ) (i : Fin 1) : ArcCode (stackHoles n) (blockHoles n i) :=
  stack n

/-- Either way the holes are two of `n + n` points. -/
theorem compHoles_blockInner : ∀ p : Fin (∑ _ : Fin 2, 1),
    compHoles (fun (_ : Fin 2) (_ : Fin 1) => n + n) p =
      compHoles (fun _ : Fin 1 => stackHoles n) p := by
  intro p
  fin_cases p <;> rfl

/-- A point of the stacked blocks as a point of the block of the stack. -/
def blockCast : Point (compHoles fun (_ : Fin 2) (_ : Fin 1) => n + n) (m + m) →
    Point (compHoles fun _ : Fin 1 => stackHoles n) (m + m) :=
  Sum.map (fun y => ⟨y.1, Fin.cast (compHoles_blockInner y.1) y.2⟩) id

/-- Blocks stacked are the block of the stack. -/
theorem stack_comp_block :
    ((stack m).comp (blockInner h)).numFreeCircles =
        ((block h).comp (stackInner n)).numFreeCircles ∧
      ∀ x, blockCast (((stack m).comp (blockInner h)).arc x) =
        ((block h).comp (stackInner n)).arc (blockCast x) := by
  let E := blockInner h
  let q := compPointEquiv (fun (_ : Fin 2) (_ : Fin 1) => n + n) (m + m)
  let q' := compPointEquiv (fun _ : Fin 1 => stackHoles n) (m + m)
  have he := fun i => (E i).arc_arc
  have hB : ∀ c, blockCast (q (inl ⟨(1 : Fin 2), (0 : Fin 1), c⟩)) =
      q' (inl ⟨(0 : Fin 1), (1 : Fin 2), c⟩) := fun c => rfl
  have hA : ∀ c, blockCast (q (inl ⟨(0 : Fin 2), (0 : Fin 1), c⟩)) =
      q' (inl ⟨(0 : Fin 1), (0 : Fin 2), c⟩) := fun c => rfl
  have hR : ∀ o, blockCast (q (inr o)) = q' (inr o) := fun o => rfl
  -- the path of a strand outside the block
  have hline : ∀ j, (∀ c, j ≠ blockIndex h c) →
      (stack m).glueSetoid (fun i => (E i).arc) (inr (inr (outerEnd j)))
          (inl ⟨(1 : Fin 2), inr (innerEnd j)⟩) ∧
        (stack m).glueSetoid (fun i => (E i).arc) (inl ⟨(0 : Fin 2), inr (outerEnd j)⟩)
          (inr (inr (innerEnd j))) ∧
        (stack m).glueSetoid (fun i => (E i).arc) (inr (inr (outerEnd j)))
          (inr (inr (innerEnd j))) := fun j hj => by
    have h₁ : (stack m).glueSetoid (fun i => (E i).arc) (inr (inr (outerEnd j)))
        (inl ⟨(1 : Fin 2), inr (innerEnd j)⟩) :=
      .trans _ _ _ (glueSetoid_outer (stack m) E (stackPairing_rim_outerEnd m j))
        (.trans _ _ _ (.symm _ _ (.rel _ _ (.inr rfl))) (glueSetoid_inner (stack m) E
          (i := (1 : Fin 2)) (x := inr (outerEnd j)) (blockPairing_outerEnd h hj)))
    have h₂ : (stack m).glueSetoid (fun i => (E i).arc) (inl ⟨(0 : Fin 2), inr (outerEnd j)⟩)
        (inr (inr (innerEnd j))) :=
      .trans _ _ _ (glueSetoid_inner (stack m) E (i := (0 : Fin 2))
        (blockPairing_outerEnd h hj))
        (.trans _ _ _ (.rel _ _ (.inr rfl))
          (glueSetoid_outer (stack m) E (stackPairing_zero_innerEnd m j)))
    exact ⟨h₁, h₂, .trans _ _ _ h₁ (.trans _ _ _ (.rel _ _ (.inr rfl))
      (.trans _ _ _ (glueSetoid_outer (stack m) E (stackPairing_one_innerEnd m j))
        (.trans _ _ _ (.symm _ _ (.rel _ _ (.inr rfl))) h₂)))⟩
  have hrimS : ∀ i j, ∃ a, (stackInner n i).arc (inr j) = inl a := by
    intro i r
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := n) r
    exacts [⟨_, stackPairing_rim_outerEnd n c⟩, ⟨_, stackPairing_rim_innerEnd n c⟩]
  refine ⟨?_, ?_⟩
  · have hloops : (stack m).loops (fun i => (E i).arc) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
      simp only [loops, Finset.mem_filter, Finset.mem_image] at hS
      obtain ⟨⟨x, -, rfl⟩, hfree⟩ := hS
      suffices ∃ z, (stack m).glueSetoid (fun i => (E i).arc) x
          (remainingIncl (stackHoles m) z) from
        this.elim fun z hz => hfree z (((stack m).mem_glueClass_iff he).2 hz)
      have hin : ∀ i r, ∃ z, (stack m).glueSetoid (fun i => (E i).arc) (inl ⟨i, inr r⟩)
          (remainingIncl (stackHoles m) z) := by
        intro i r
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        all_goals
          obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end (m := m) r <;>
            obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
        · exact ⟨inl ⟨_, (0 : Fin 1), outerEnd c⟩, glueSetoid_inner (stack m) E
            (i := (0 : Fin 2)) (blockPairing_outerEnd_blockIndex h c)⟩
        · exact ⟨inr (innerEnd j), (hline j hj).2.1⟩
        · exact ⟨inl ⟨_, (0 : Fin 1), innerEnd c⟩, glueSetoid_inner (stack m) E
            (i := (0 : Fin 2)) (blockPairing_innerEnd_blockIndex h c)⟩
        · exact ⟨inr (innerEnd j), .trans _ _ _ (glueSetoid_inner (stack m) E (i := (0 : Fin 2))
            (blockPairing_innerEnd h hj)) (hline j hj).2.1⟩
        · exact ⟨inl ⟨_, (0 : Fin 1), outerEnd c⟩, glueSetoid_inner (stack m) E
            (i := (1 : Fin 2)) (blockPairing_outerEnd_blockIndex h c)⟩
        · exact ⟨inr (outerEnd j), .trans _ _ _ (.rel _ _ (.inr rfl))
            (glueSetoid_outer (stack m) E (stackPairing_one_outerEnd m j))⟩
        · exact ⟨inl ⟨_, (0 : Fin 1), innerEnd c⟩, glueSetoid_inner (stack m) E
            (i := (1 : Fin 2)) (blockPairing_innerEnd_blockIndex h c)⟩
        · exact ⟨inr (outerEnd j), .symm _ _ (hline j hj).1⟩
      rcases x with ⟨i, z | r⟩ | ⟨i, r⟩ | o
      · exact ⟨inl ⟨i, z⟩, .refl _⟩
      · exact hin i r
      · obtain ⟨z, hz⟩ := hin i r
        exact ⟨z, .trans _ _ _ (.symm _ _ (.rel _ _ (.inr rfl))) hz⟩
      · exact ⟨inr o, .refl _⟩
    rw [numFreeCircles_comp _ _ hrimS]
    show (stack m).numFreeCircles + ∑ i, (E i).numFreeCircles +
      ((stack m).loops fun i => (E i).arc).card = _
    rw [hloops, Fin.sum_univ_two, Fin.sum_univ_one]
    rfl
  -- each arc is followed from either end
  have both : ∀ {u v u' v'}, ((stack m).comp E).arc u = v ∧
      ((block h).comp (stackInner n)).arc u' = v' → blockCast u = u' → blockCast v = v' →
        blockCast (((stack m).comp E).arc u) = ((block h).comp (stackInner n)).arc (blockCast u) ∧
          blockCast (((stack m).comp E).arc v) =
            ((block h).comp (stackInner n)).arc (blockCast v) := by
    rintro u v u' v' ⟨e, e'⟩ hu hv
    subst hu hv e
    exact ⟨e'.symm, by rw [ArcCode.arc_arc, ← e', ArcCode.arc_arc]⟩
  have houter : ∀ c, ((stack m).comp E).arc (q (inl ⟨(1 : Fin 2), (0 : Fin 1), outerEnd c⟩)) =
        q (inr (outerEnd (blockIndex h c))) ∧
      ((block h).comp (stackInner n)).arc (q' (inl ⟨(0 : Fin 1), (1 : Fin 2), outerEnd c⟩)) =
        q' (inr (outerEnd (blockIndex h c))) := fun c =>
    ⟨compArc_of_rim (stack m) E (i := (1 : Fin 2)) (a := ⟨(0 : Fin 1), outerEnd c⟩)
        (blockPairing_hole_outerEnd h 0 c) (stackPairing_one_outerEnd m _),
      compArc_of_rim (block h) (stackInner n) (i := (0 : Fin 1))
        (a := ⟨(1 : Fin 2), outerEnd c⟩) (stackPairing_one_outerEnd n c)
        (blockPairing_hole_outerEnd h 0 c)⟩
  have hinner : ∀ c, ((stack m).comp E).arc (q (inl ⟨(0 : Fin 2), (0 : Fin 1), innerEnd c⟩)) =
        q (inr (innerEnd (blockIndex h c))) ∧
      ((block h).comp (stackInner n)).arc (q' (inl ⟨(0 : Fin 1), (0 : Fin 2), innerEnd c⟩)) =
        q' (inr (innerEnd (blockIndex h c))) := fun c =>
    ⟨compArc_of_rim (stack m) E (i := (0 : Fin 2)) (a := ⟨(0 : Fin 1), innerEnd c⟩)
        (blockPairing_hole_innerEnd h 0 c) (stackPairing_zero_innerEnd m _),
      compArc_of_rim (block h) (stackInner n) (i := (0 : Fin 1))
        (a := ⟨(0 : Fin 2), innerEnd c⟩) (stackPairing_zero_innerEnd n c)
        (blockPairing_hole_innerEnd h 0 c)⟩
  have hbetween : ∀ c,
      ((stack m).comp E).arc (q (inl ⟨(0 : Fin 2), (0 : Fin 1), outerEnd c⟩)) =
        q (inl ⟨(1 : Fin 2), (0 : Fin 1), innerEnd c⟩) ∧
      ((block h).comp (stackInner n)).arc (q' (inl ⟨(0 : Fin 1), (0 : Fin 2), outerEnd c⟩)) =
        q' (inl ⟨(0 : Fin 1), (1 : Fin 2), innerEnd c⟩) := fun c =>
    ⟨compArc_of_outer (stack m) E (i := (0 : Fin 2)) (i' := (1 : Fin 2))
        (a := ⟨(0 : Fin 1), outerEnd c⟩) (b := ⟨(0 : Fin 1), innerEnd c⟩)
        (blockPairing_hole_outerEnd h 0 c) (stackPairing_zero_outerEnd m _)
        (blockPairing_hole_innerEnd h 0 c),
      compArc_of_inner (block h) (stackInner n) (i := (0 : Fin 1))
        (a := ⟨(0 : Fin 2), outerEnd c⟩) (b := ⟨(1 : Fin 2), innerEnd c⟩)
        (stackPairing_zero_outerEnd n c)⟩
  have hstraight : ∀ j, (∀ c, j ≠ blockIndex h c) →
      ((stack m).comp E).arc (q (inr (outerEnd j))) = q (inr (innerEnd j)) ∧
      ((block h).comp (stackInner n)).arc (q' (inr (outerEnd j))) = q' (inr (innerEnd j)) :=
    fun j hj => by
      have hne : (outerEnd j : Fin (m + m)) ≠ innerEnd j := fun e =>
        blockPairing_ne h (inr (outerEnd j)) ((blockPairing_outerEnd h hj).trans
          (congrArg inr e.symm))
      exact ⟨((stack m).compArc_apply E _).trans (congrArg _ (((stack m).pathPartner_eq_iff _ _).2
          ⟨fun e => hne (inr_injective e), ((stack m).mem_glueClass_iff he).2
            (hline j hj).2.2⟩)),
        ((block h).compArc_apply (stackInner n) _).trans (congrArg _
          (((block h).pathPartner_eq_iff _ _).2 ⟨fun e => hne (inr_injective e),
            ((block h).mem_glueClass_iff fun i => (stackInner n i).arc_arc).2
              (glueSetoid_outer (block h) (stackInner n) (blockPairing_outerEnd h hj))⟩))⟩
  intro x
  obtain ⟨y, rfl⟩ := q.surjective x
  rcases y with ⟨i, p, r⟩ | o
  · obtain rfl : p = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := n) r
      exacts [(both (hbetween c) (hA _) (hB _)).1, (both (hinner c) (hA _) (hR _)).1]
    · obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := n) r
      exacts [(both (houter c) (hB _) (hR _)).1, (both (hbetween c) (hA _) (hB _)).2]
  · obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end o <;> obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
    exacts [(both (houter c) (hB _) (hR _)).2, (both (hstraight j hj) (hR _) (hR _)).1,
      (both (hinner c) (hA _) (hR _)).2, (both (hstraight j hj) (hR _) (hR _)).2]

/-- The inner diagram when a block is straight. -/
def straightBlockInner (n : ℕ) (i : Fin 1) : ArcCode noHoles (blockHoles n i) :=
  straight n

/-- A straight block leaves the straight strip. -/
theorem block_comp_straight :
    ((block h).comp (straightBlockInner n)).numFreeCircles = (straight m).numFreeCircles ∧
      ∀ o : Fin (m + m), ((block h).comp (straightBlockInner n)).arc (inr o) =
        inr (endCases innerEnd outerEnd o) := by
  let E := straightBlockInner n
  have he := fun i => (E i).arc_arc
  have hout : ∀ c, (block h).glueSetoid (fun i => (E i).arc) (inr (inr (outerEnd (blockIndex h c))))
      (inl ⟨(0 : Fin 1), inr (outerEnd c)⟩) := fun c =>
    .trans _ _ _ (glueSetoid_outer (block h) E (blockPairing_outerEnd_blockIndex h c))
      (.symm _ _ (.rel _ _ (.inr rfl)))
  have hin : ∀ c, (block h).glueSetoid (fun i => (E i).arc) (inl ⟨(0 : Fin 1), inr (innerEnd c)⟩)
      (inr (inr (innerEnd (blockIndex h c)))) := fun c =>
    .trans _ _ _ (.rel _ _ (.inr rfl))
      (glueSetoid_outer (block h) E (blockPairing_hole_innerEnd h 0 c))
  have hpath : ∀ j, (block h).glueSetoid (fun i => (E i).arc) (inr (inr (outerEnd j)))
      (inr (inr (innerEnd j))) := fun j => by
    obtain ⟨c, rfl⟩ | hj := exists_blockIndex h j
    · exact .trans _ _ _ (hout c) (.trans _ _ _ (glueSetoid_inner (block h) E (i := (0 : Fin 1))
        (straightPairing_outerEnd n c)) (hin c))
    · exact glueSetoid_outer (block h) E (blockPairing_outerEnd h hj)
  refine ⟨?_, fun o => ?_⟩
  · have hloops : (block h).loops (fun i => (E i).arc) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun S hS => ?_
      simp only [loops, Finset.mem_filter, Finset.mem_image] at hS
      obtain ⟨⟨x, -, rfl⟩, hfree⟩ := hS
      suffices ∃ z, (block h).glueSetoid (fun i => (E i).arc) x (inr (inr z)) from
        this.elim fun z hz => hfree (inr z) (((block h).mem_glueClass_iff he).2 hz)
      have hfill : ∀ i r, ∃ z, (block h).glueSetoid (fun i => (E i).arc) (inl ⟨i, inr r⟩)
          (inr (inr z)) := by
        intro i r
        obtain rfl : i = 0 := Subsingleton.elim _ _
        obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_end (m := n) r
        exacts [⟨_, .symm _ _ (hout c)⟩, ⟨_, hin c⟩]
      rcases x with ⟨i, z | r⟩ | ⟨i, r⟩ | o
      · exact (show Fin 0 from z.1).elim0
      · exact hfill i r
      · obtain ⟨z, hz⟩ := hfill i r
        exact ⟨z, .trans _ _ _ (.symm _ _ (.rel _ _ (.inr rfl))) hz⟩
      · exact ⟨o, .refl _⟩
    show (block h).numFreeCircles + ∑ i, (E i).numFreeCircles +
      ((block h).loops fun i => (E i).arc).card = _
    rw [hloops, Fin.sum_univ_one]
    rfl
  obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_end o
  all_goals
    have hne : (outerEnd j : Fin (m + m)) ≠ innerEnd j := fun e => by
      have := val_innerEnd j
      have := congrArg Fin.val e
      simp only [outerEnd, Fin.val_castAdd] at *
      omega
    have hjoin : ((block h).comp E).arc (inr (outerEnd j)) = inr (innerEnd j) :=
      ((block h).compArc_apply E (inr (outerEnd j))).trans (congrArg _
        (((block h).pathPartner_eq_iff _ _).2 ⟨fun e => hne (inr_injective e),
          ((block h).mem_glueClass_iff he).2 (hpath j)⟩))
  · rw [endCases_outerEnd]
    exact hjoin
  · rw [endCases_innerEnd, ← hjoin]
    exact ((block h).comp E).arc_arc _

end Canon.ArcCode

end
