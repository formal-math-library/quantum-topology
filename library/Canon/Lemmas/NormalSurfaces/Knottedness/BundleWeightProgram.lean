/-
The weights of the parallelity bundle on codes as programs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleExclusion
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleRun

/-!
# The weights of the bundle as programs

The Euler weight of a gap looks at walks with as many steps as there are darts. A step writes no
number that exceeds the written ones by more than one, so the walks, the weights and the places at
which these change are computed in polynomial time.

## Main results

* `CompressedPattern.flipPlace_le`, `CompressedPattern.glueInCode_le`,
  `CompressedPattern.mateInCode_le`: the steps write no large numbers.
* `CompressedPattern.polyTime_chiCode`, `CompressedPattern.polyTime_markedCode`,
  `CompressedPattern.polyTime_changePlaces`.
-/

namespace NormalSurfaces.Knottedness.CompressedPattern

open OrbitCount Complexity Complexity.PCode

attribute [local instance] intCode

variable (m : CompressedPattern)

/-- The step on gaps writes numbers at most one above a bound of its input and of the code. -/
def IsBoundedStep (s : ℕ × ℕ → ℕ × ℕ) : Prop :=
  ∀ g B, m.writtenBound ≤ B → g.1 ≤ B → g.2 ≤ B → (s g).1 ≤ B + 1 ∧ (s g).2 ≤ B + 1

/-- The numbers read from the code are written in it. -/
theorem countAt_le_writtenBound (d : ℕ) : m.countAt d ≤ m.writtenBound := by
  refine le_trans ?_ ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  rw [countAt]
  rcases lt_or_ge d m.2.1.length with hd | hd
  · rw [List.getD_eq_getElem _ _ hd]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getElem_mem hd)
  · rw [List.getD_eq_default _ _ hd]
    exact Nat.zero_le _

/-- The darts read from the table are written in it. -/
theorem at_le_writtenBound (d : ℕ) :
    m.table.flipAt d ≤ m.writtenBound ∧ m.table.glueAt d ≤ m.writtenBound := by
  rw [writtenBound]
  rcases lt_or_ge d m.table.length with hd | hd
  · have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
      (f := fun r : ℕ × ℕ × Fin 3 × ℕ × Bool => r.1 + r.2.1 + r.2.2.2.1) (List.getElem_mem hd))
    simp only [DartTable.flipAt, DartTable.glueAt, DartTable.row, List.getD_eq_getElem _ _ hd]
    omega
  · simp [DartTable.flipAt, DartTable.glueAt, DartTable.row, hd]

/-- Flipping writes no large number. -/
theorem flipPlace_le : m.IsBoundedStep m.flipPlace := fun g B hB _ _ => by
  have := (m.at_le_writtenBound g.1).1
  have := m.countAt_le_writtenBound g.1
  simp only [flipPlace]
  omega

/-- Gluing writes no large number. -/
theorem glueInCode_le (excl : List (ℕ × ℕ)) : m.IsBoundedStep (m.glueInCode excl) :=
  fun g B hB h₁ h₂ => by
  have := (m.at_le_writtenBound g.1).2
  have := m.countAt_le_writtenBound g.1
  rw [glueInCode]
  split_ifs <;> exact ⟨by omega, by omega⟩

/-- Crossing a strip writes no large number. -/
theorem mateInCode_le (excl : List (ℕ × ℕ)) : m.IsBoundedStep (m.mateInCode excl) := by
  intro g B hB h₁ h₂
  have key : (m.arcAt g.1 g.2).1 ≤ B ∧ (m.arcAt g.1 g.2).2 ≤ B := by
    unfold CompressedPattern.arcAt
    generalize hf : List.find? _ _ = o
    rcases o with _ | e
    · exact ⟨h₁, h₂⟩
    · have := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem
        (f := fun b : ArcBundle => b.dart' + b.first' + b.width) (List.mem_of_find?_eq_some hf))
      unfold writtenBound at hB
      simp only [Option.map_some, Option.getD_some]
      omega
  rw [mateInCode]
  split_ifs <;> exact ⟨by omega, by omega⟩

variable {α : Type} [PCode α] {m : α → CompressedPattern} {excl : α → List (ℕ × ℕ)}

/-- The bound on the written numbers is computed in polynomial time. -/
theorem polyTime_writtenBound (hm : PolyTime m) : PolyTime fun x => (m x).writtenBound :=
  ((polyTime_listSum (PolyTime.map (g := fun (_ : α) (r : ℕ × ℕ × Fin 3 × ℕ × Bool) =>
      r.1 + r.2.1 + r.2.2.2.1)
      ((PolyTime.snd'.fst.add PolyTime.snd'.snd.fst).add PolyTime.snd'.snd.snd.snd.fst)
      (polyTime_table hm))).add (polyTime_listSum hm.snd.fst)).add
    (polyTime_listSum (PolyTime.map (g := fun (_ : α) (b : ArcBundle) =>
      b.dart' + b.first' + b.width)
      ((PolyTime.snd'.snd.snd.fst.add PolyTime.snd'.snd.snd.snd.fst).add
        PolyTime.snd'.snd.snd.snd.snd) hm.snd.snd))

/-- A listed gap is recognised in polynomial time. -/
theorem polyTime_decide_mem {l : α → List (ℕ × ℕ)} {g : α → ℕ × ℕ} (hl : PolyTime l)
    (hg : PolyTime g) : PolyTime fun x => decide (g x ∈ l x) :=
  polyTime_decideMem (((PolyTime.natEq PolyTime.fst'.fst PolyTime.snd'.fst).band
    (PolyTime.natEq PolyTime.fst'.snd PolyTime.snd'.snd)).congr fun p => by
      obtain ⟨⟨a, b⟩, c, d⟩ := p
      simp [Bool.decide_and]) hl hg |>.congr fun _ => decide_eq_decide.2 Iff.rfl

variable {g : α → ℕ × ℕ}

/-- The flipped gap is computed in polynomial time. -/
theorem polyTime_flipPlace (hm : PolyTime m) (hg : PolyTime g) :
    PolyTime fun x => (m x).flipPlace (g x) :=
  (DartTable.polyTime_flipAt (polyTime_table hm) hg.fst).prodMk
    ((polyTime_countAt hm hg.fst).natSub hg.snd)

/-- The glued gap is computed in polynomial time. -/
theorem polyTime_glueInCode (hm : PolyTime m) (he : PolyTime excl) (hg : PolyTime g) :
    PolyTime fun x => (m x).glueInCode (excl x) (g x) := by
  have hnew := (DartTable.polyTime_glueAt (polyTime_table hm) hg.fst).prodMk
    ((polyTime_countAt hm hg.fst).natSub hg.snd)
  refine (PolyTime.bif ((DartTable.polyTime_decide_kindAt 0 (polyTime_table hm) hg.fst).band
    ((polyTime_decide_mem he hg).bnot.band (polyTime_decide_mem he hnew).bnot)) hnew hg).congr
    fun x => ?_
  rw [glueInCode, Bool.cond_eq_ite]
  exact if_congr (by simp) rfl rfl

/-- The gap across a strip is computed in polynomial time. -/
theorem polyTime_mateInCode (hm : PolyTime m) (he : PolyTime excl) (hg : PolyTime g) :
    PolyTime fun x => (m x).mateInCode (excl x) (g x) := by
  have harc := polyTime_arcAt hm hg.fst hg.snd
  refine (PolyTime.bif (polyTime_decide_mem he hg).bnot
    (harc.fst.prodMk (harc.snd.add (polyTime_const 1))) hg).congr fun x => ?_
  rw [mateInCode, Bool.cond_eq_ite]
  exact if_congr (by simp) rfl rfl

/-- Whether a dart is least along a walk is computed in polynomial time. -/
theorem polyTime_leastCode {a b : α → ℕ × ℕ → ℕ × ℕ} (hm : PolyTime m) (hg : PolyTime g)
    (ha : PolyTime fun p : α × (ℕ × ℕ) => a p.1 p.2)
    (hb : PolyTime fun p : α × (ℕ × ℕ) => b p.1 p.2)
    (ha' : ∀ x, (m x).IsBoundedStep (a x)) (hb' : ∀ x, (m x).IsBoundedStep (b x)) :
    PolyTime fun x => (m x).leastCode (a x) (b x) (g x) := by
  have hm₁ : PolyTime fun q : α × ℕ => m q.1 := hm.comp PolyTime.fst'
  have hit : ∀ {f : α → ℕ × ℕ}, PolyTime f → PolyTime fun q : α × ℕ =>
      (fun z => b q.1 (a q.1 z))^[min q.2 (m q.1).table.length] (f q.1) := by
    intro f hf
    let T : α × ℕ → ℕ := fun q =>
      (m q.1).writtenBound + (f q.1).1 + (f q.1).2 + 2 * (m q.1).table.length
    have hT : PolyTime T :=
      (((polyTime_writtenBound hm₁).add (hf.fst.comp PolyTime.fst')).add
        (hf.snd.comp PolyTime.fst')).add
        ((polyTime_const 2).mul (polyTime_table hm₁).natLength)
    obtain ⟨qT, hqT⟩ := hT.size_le
    refine polyTime_iterate_of_invariant (f := fun (q : α × ℕ) z => b q.1 (a q.1 z))
      (n := fun q => min q.2 (m q.1).table.length)
      (hb.comp (PolyTime.fst'.fst.prodMk (ha.comp (PolyTime.fst'.fst.prodMk PolyTime.snd'))))
      (hf.comp PolyTime.fst') (PolyTime.snd'.unaryMin (polyTime_table hm₁).length)
      (fun q i z => z.1 ≤ (m q.1).writtenBound + (f q.1).1 + (f q.1).2 + 2 * i ∧
        z.2 ≤ (m q.1).writtenBound + (f q.1).1 + (f q.1).2 + 2 * i)
      (2 * qT) (fun q => ⟨by omega, by omega⟩) ?_ ?_
    · intro q i z _ hz
      obtain ⟨e₁, e₂⟩ := ha' q.1 z _ (by omega) hz.1 hz.2
      obtain ⟨e₃, e₄⟩ := hb' q.1 _ _ (by omega) e₁ e₂
      exact ⟨e₃.trans (by omega), e₄.trans (by omega)⟩
    · intro q i z hi hz
      have hsize : ∀ k ≤ T q, size k ≤ qT.eval (size q) := fun k hk =>
        ((size_nat k).le.trans ((Nat.size_le_size hk).trans (size_nat _).ge)).trans (hqT q)
      have := hsize z.1 (hz.1.trans (by dsimp only [T]; omega))
      have := hsize z.2 (hz.2.trans (by dsimp only [T]; omega))
      rw [size_prod z, Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega
  have hlist : PolyTime fun x => (List.range (m x).table.length).flatMap fun k =>
      [(fun z => b x (a x z))^[min k (m x).table.length] (g x),
        (fun z => b x (a x z))^[min k (m x).table.length] (a x (g x))] :=
    PolyTime.flatMap (g := fun x k => [(fun z => b x (a x z))^[min k (m x).table.length] (g x),
      (fun z => b x (a x z))^[min k (m x).table.length] (a x (g x))])
      ((hit hg).cons ((hit (ha.comp (polyTime_id.prodMk hg))).cons (polyTime_const [])))
      (PolyTime.listRange (polyTime_table hm).length)
  refine (PolyTime.bif (PolyTime.all (p := fun x (e : ℕ × ℕ) => decide ((g x).1 ≤ e.1))
    ((hg.fst.comp PolyTime.fst').natLE PolyTime.snd'.fst) hlist)
    (polyTime_const (1 : ℤ)) (polyTime_const 0)).congr fun x => ?_
  have e : walkList (a x) (b x) (m x).table.length (g x) =
      (List.range (m x).table.length).flatMap fun k =>
        [(fun z => b x (a x z))^[min k (m x).table.length] (g x),
          (fun z => b x (a x z))^[min k (m x).table.length] (a x (g x))] := by
    refine List.flatMap_congr fun k hk => ?_
    rw [min_eq_left (List.mem_range.1 hk).le]
    rfl
  rw [leastCode, e, Bool.cond_eq_ite]

variable {d i : α → ℕ}

/-- **The Euler weight is computed in polynomial time.** -/
theorem polyTime_chiCode (hm : PolyTime m) (he : PolyTime excl) (hd : PolyTime d)
    (hi : PolyTime i) : PolyTime fun x => (m x).chiCode (excl x) (d x) (i x) := by
  have hm₁ : PolyTime fun p : α × (ℕ × ℕ) => m p.1 := hm.comp PolyTime.fst'
  have he₁ : PolyTime fun p : α × (ℕ × ℕ) => excl p.1 := he.comp PolyTime.fst'
  have hf := polyTime_flipPlace hm₁ PolyTime.snd'
  have hglue := polyTime_glueInCode hm₁ he₁ PolyTime.snd'
  have hmate := polyTime_mateInCode hm₁ he₁ PolyTime.snd'
  have hg := hd.prodMk hi
  have h₁ : PolyTime fun x =>
      (m x).leastCode (m x).flipPlace ((m x).glueInCode (excl x)) (d x, i x) :=
    polyTime_leastCode (a := fun x => (m x).flipPlace) (b := fun x => (m x).glueInCode (excl x))
      hm hg hf hglue (fun x => flipPlace_le (m x)) fun x => glueInCode_le (m x) (excl x)
  have h₂ : PolyTime fun x =>
      (m x).leastCode ((m x).mateInCode (excl x)) ((m x).glueInCode (excl x)) (d x, i x) :=
    polyTime_leastCode (a := fun x => (m x).mateInCode (excl x))
      (b := fun x => (m x).glueInCode (excl x)) hm hg hmate hglue
      (fun x => mateInCode_le (m x) (excl x)) fun x => glueInCode_le (m x) (excl x)
  have h₃ : PolyTime fun x =>
      (m x).leastCode (m x).flipPlace ((m x).mateInCode (excl x)) (d x, i x) :=
    polyTime_leastCode (a := fun x => (m x).flipPlace) (b := fun x => (m x).mateInCode (excl x))
      hm hg hf hmate (fun x => flipPlace_le (m x)) fun x => mateInCode_le (m x) (excl x)
  refine (PolyTime.bif (polyTime_decide_mem he hg) (polyTime_const (0 : ℤ))
    (polyTime_intAdd (polyTime_intAdd h₁ (polyTime_intNeg h₂)) h₃)).congr fun x => ?_
  rw [chiCode, Bool.cond_eq_ite, sub_eq_add_neg]
  exact if_congr (by simp) rfl rfl

/-- The marked weight is computed in polynomial time. -/
theorem polyTime_markedCode (hm : PolyTime m) (he : PolyTime excl) (hd : PolyTime d)
    (hi : PolyTime i) : PolyTime fun x => (m x).markedCode (excl x) (d x) (i x) := by
  refine (PolyTime.bif ((polyTime_decide_mem he (hd.prodMk hi)).bnot.band
    ((DartTable.polyTime_decide_kindAt 1 (polyTime_table hm) hd).band
      (DartTable.polyTime_markAt (polyTime_table hm) hd)))
    (polyTime_const (1 : ℤ)) (polyTime_const 0)).congr fun x => ?_
  rw [markedCode, Bool.cond_eq_ite]
  exact if_congr (by simp) rfl rfl

/-- The places of change are computed in polynomial time. -/
theorem polyTime_changePlaces (hm : PolyTime m) (he : PolyTime excl) (hd : PolyTime d) :
    PolyTime fun x => (m x).changePlaces (excl x) (d x) := by
  have hsub := (polyTime_countAt (hm.comp PolyTime.fst') (hd.comp PolyTime.fst')).natSub
    (PolyTime.snd' (α := α) (β := ℕ × ℕ)).snd
  exact PolyTime.flatMap (g := fun x g => [g.2, g.2 + 1, (m x).countAt (d x) - g.2,
      (m x).countAt (d x) - g.2 + 1])
    (PolyTime.snd'.snd.cons ((PolyTime.snd'.snd.add (polyTime_const 1)).cons
      (hsub.cons ((hsub.add (polyTime_const 1)).cons (polyTime_const []))))) he

end NormalSurfaces.Knottedness.CompressedPattern
