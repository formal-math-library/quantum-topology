import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ChordProducts
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.ChordRealisation
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.CupSlide
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.PairAlgebra

/-!
# Words in the arcs of a mesh as glued chord diagrams

When the arcs of a mesh are numbered by strands and the circles of a gluing run through them in
the order of the mesh, upwards on the rising arcs, the class of a word in pairs of arcs is the
glued diagram of the chords between the strands, and the read-off value of an element that
realises a series at the operators of the pairs is the glued part of the series.

## Main results

* `Canon.Kontsevich.Mesh.listClass_eq_glue`: the class of a word.
* `Canon.Kontsevich.Mesh.readOff_eq_glue_of_realizes`: the read-off value.
-/

noncomputable section

namespace Canon.Kontsevich.Mesh

open FiniteType FiniteType.Gluing

variable {n N m : ℕ} {M : Mesh n} {up : M.Arc → Prop} {e : Fin N ≃ M.Arc}
  {p : Fin n → List (Fin N × Bool)}

open scoped Classical in
/-- The circles run through the arcs in the order of the mesh, with the rising ones upwards. -/
def FollowsArcs (up : M.Arc → Prop) (e : Fin N ≃ M.Arc) (p : Fin n → List (Fin N × Bool)) :
    Prop :=
  ∀ c, (p c).IsRotated ((List.finRange (M.num c)).map fun k => (e.symm ⟨c, k⟩, decide (up ⟨c, k⟩)))

/-- The sign of a glued stack of chords is the product of the signs of the arcs of their ends. -/
theorem glueSign_stackedChords (hrot : FollowsArcs up e p) (q : Fin m → Fin N × Fin N) :
    (glueSign p (ChordWord.stackedChords q).word : ℂ) =
      ∏ j, M.arcSign up (e (q j).1) * M.arcSign up (e (q j).2) := by
  classical
  have hc : ∀ c (g : Fin N × Bool → ℤ), ((p c).map g).prod =
      ∏ k, g (e.symm ⟨c, k⟩, decide (up ⟨c, k⟩)) := fun c g => by
    rw [((hrot c).perm.map g).prod_eq, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
    rfl
  rw [glueSign]
  simp only [hc]
  rw [← Fintype.prod_sigma' fun c k => if decide (up ⟨c, k⟩) = true then (1 : ℤ)
    else (-1) ^ ((ChordWord.stackedChords q).word (.inr (e.symm ⟨c, k⟩))).length, Int.cast_prod]
  have hlen : ∀ s, ((ChordWord.stackedChords q).word (.inr s)).length =
      ∑ j, ((if s = (q j).1 then 1 else 0) + if s = (q j).2 then 1 else 0) := fun s => by
    simp only [ChordWord.stackedChords, Sum.elim_inr, List.length_flatMap, List.map_reverse,
      List.sum_reverse, ← List.ofFn_eq_map, List.sum_ofFn, List.length_append,
      apply_ite List.length, List.length_cons, List.length_nil, zero_add]
  refine (Finset.prod_congr rfl fun a _ => show _ = M.arcSign up a ^
      ((ChordWord.stackedChords q).word (.inr (e.symm a))).length from ?_).trans ?_
  · obtain ⟨c, k⟩ := a
    by_cases h : up ⟨c, k⟩ <;> simp [h, arcSign]
  · simp only [hlen, ← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [pow_add, Finset.prod_mul_distrib]
    simp [pow_ite, Equiv.symm_apply_eq]

/-- The class of a word in pairs of different arcs is the glued stack of the chords. -/
theorem listClass_eq_glue (hp : IsGluing p) (hrot : FollowsArcs up e p)
    (q : Fin m → Fin N × Fin N) (hq : ∀ j, (q j).1 ≠ (q j).2) :
    M.listClass up m (List.ofFn fun j => (e (q j).1, e (q j).2)) =
      ChordSpace.ofFramed ℂ (FramedChordSpace.glue hp
        (FramedChordSpace.ofDiagram ℂ (.mk (ChordWord.stackedChords q)))) := by
  classical
  set A : Fin m × Bool → M.Arc := fun z => if z.2 then e (q z.1).2 else e (q z.1).1 with hAdef
  have hA : ∀ j, A (j, false) ≠ A (j, true) := fun j => by simpa [hAdef] using hq j
  rw [listClass, dif_pos (List.length_ofFn ..),
    show M.arcsOf m (List.ofFn fun j => (e (q j).1, e (q j).2)) (List.length_ofFn ..) = A from
      funext fun z => by simp [arcsOf, hAdef],
    FramedChordSpace.glue_ofDiagram_mk, glueClass, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ,
    glueSign_stackedChords hrot, arcsClass]
  simp only [show ∀ j, A (j, false) = e (q j).1 from fun j => rfl,
    show ∀ j, A (j, true) = e (q j).2 from fun j => rfl]
  congr 1
  rw [ChordWord.classOf_congr_order (w' := (pairingWord (M.levelPairing up A wordHeight)).word)
    (fun x => ?_), ChordWord.classOf_word_fin, ChordSpace.ofFramed_ofDiagram, pairingDiagram]
  rcases x with c | c
  swap; · exact c.elim0
  set piecesOn : Fin (M.num c) → List (Fin m × Bool) := fun k =>
    (if up ⟨c, k⟩ then (List.finRange m).reverse else List.finRange m).flatMap fun j =>
      (if ⟨c, k⟩ = A (j, false) then [(j, false)] else []) ++
        if ⟨c, k⟩ = A (j, true) then [(j, true)] else [] with hpieces
  have hmem : ∀ k z, z ∈ piecesOn k → A z = ⟨c, k⟩ := fun k z hz => by
    simp only [hpieces, List.mem_flatMap, List.mem_append] at hz
    obtain ⟨j, -, hz | hz⟩ := hz <;> split_ifs at hz with h <;> simp_all
  have hsort : sortedEnds (M.levelPairing up A wordHeight) (.inl c) =
      (List.finRange (M.num c)).flatMap piecesOn := by
    refine sortedEnds_eq (levelPairing_injective (separated_wordHeight hA)) _ (fun z => ?_)
      (List.pairwise_flatMap.2 ⟨fun k _ => ?_, ?_⟩)
    · rw [endpoints_levelPairing]
      refine ⟨fun hz => ?_, fun hz => ?_⟩
      · obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hz
        simp [levelPoint, hmem k z hk]
      · obtain ⟨j, s⟩ := z
        rcases hb : A (j, s) with ⟨c', k⟩
        rw [hb] at hz
        obtain rfl : c' = c := Sum.inl_injective hz
        refine List.mem_flatMap.2 ⟨k, List.mem_finRange _, ?_⟩
        simp only [hpieces, List.mem_flatMap, List.mem_append]
        refine ⟨j, by split_ifs <;> simp, ?_⟩
        cases s
        · exact .inl (by simp [← hb])
        · exact .inr (by simp [← hb])
    · simp only [hpieces]
      refine List.pairwise_flatMap.2 ⟨fun j _ => ?_, ?_⟩
      · by_cases h : (⟨c, k⟩ : M.Arc) = A (j, false)
        · rw [if_pos h, if_neg fun h' => hA j (h.symm.trans h'), List.append_nil]
          exact List.pairwise_singleton ..
        · rw [if_neg h, List.nil_append]
          split_ifs <;> simp
      · have hin : ∀ j, ∀ x ∈ (if (⟨c, k⟩ : M.Arc) = A (j, false) then [(j, false)] else []) ++
            (if (⟨c, k⟩ : M.Arc) = A (j, true) then [(j, true)] else []),
            A x = ⟨c, k⟩ ∧ x.1 = j := fun j x hx => by
          simp only [List.mem_append] at hx
          rcases hx with hx | hx <;> split_ifs at hx with h <;> simp_all
        have hlt : ∀ i j : Fin m, (up ⟨c, k⟩ ∧ j < i ∨ ¬up ⟨c, k⟩ ∧ i < j) →
            ∀ x, A x = ⟨c, k⟩ ∧ x.1 = i → ∀ y, A y = ⟨c, k⟩ ∧ y.1 = j →
            (endpoints (M.levelPairing up A wordHeight) x).2 <
              (endpoints (M.levelPairing up A wordHeight) y).2 := fun i j h x hx y hy => by
          rw [endpoints_levelPairing, endpoints_levelPairing, hx.1, hy.1]
          refine (M.levelPoint_lt_iff up _ _ _).2 ?_
          simpa [wordHeight, hx.2, hy.2] using h
        split_ifs with h
        · exact (List.pairwise_reverse.2 (List.pairwise_lt_finRange m)).imp fun {i j} hij x hx y hy
              =>
            hlt i j (.inl ⟨h, hij⟩) x (hin i x hx) y (hin j y hy)
        · exact (List.pairwise_lt_finRange m).imp fun {i j} hij x hx y hy =>
            hlt i j (.inr ⟨h, hij⟩) x (hin i x hx) y (hin j y hy)
    · refine (List.pairwise_lt_finRange _).imp fun {k l} hkl x hx y hy => ?_
      rw [endpoints_levelPairing, endpoints_levelPairing, hmem k x hx, hmem l y hy]
      exact M.lt_of_precedes hkl (M.levelPoint_mem up _ _) (M.levelPoint_mem up _ _)
  show List.IsRotated ((p c).flatMap (piece (ChordWord.stackedChords q).word))
    ((pairingWord (M.levelPairing up A wordHeight)).word (.inl c))
  rw [pairingWord_word, hsort, List.map_flatMap]
  refine (isRotated_flatMap (hrot c) _).trans ?_
  rw [List.flatMap_map]
  refine ⟨0, (List.rotate_zero _).trans (List.flatMap_congr fun k _ => ?_)⟩
  by_cases h : up ⟨c, k⟩
  · simp [hpieces, piece, h, ChordWord.stackedChords, List.map_flatMap, apply_ite (List.map _),
      hAdef, Equiv.symm_apply_eq]
  · simp only [hpieces, piece, h, ChordWord.stackedChords, List.map_flatMap, List.reverse_flatMap,
      List.reverse_reverse, Function.comp_def, decide_false, Bool.false_eq_true, if_false,
      Sum.elim_inr]
    refine List.flatMap_congr fun j _ => ?_
    by_cases h' : (⟨c, k⟩ : M.Arc) = e (q j).1 <;>
      simp [h', hq j, hAdef, Equiv.symm_apply_eq, apply_ite (List.map _), apply_ite List.reverse]

/-- A word of pairs in the listed order has the class of the word of the pairs as given. -/
theorem listClass_flatMap_pairList (u : List (M.Arc × M.Arc)) :
    ∀ z : List (M.Arc × M.Arc), (∀ x ∈ z, x.1 ≠ x.2) → (∀ x ∈ u, x.1 ≠ x.2) →
      M.listClass up m (z ++ (u.flatMap fun x => M.pairList x.1 x.2).map Subtype.val) =
        M.listClass up m (z ++ u) := by
  induction u with
  | nil => simp
  | cons x u ih =>
    intro z hz hu
    obtain ⟨a, b⟩ := x
    have hab : a ≠ b := hu (a, b) (by simp)
    have hu' : ∀ x ∈ u, x.1 ≠ x.2 := fun y hy => hu y (by simp [hy])
    have hext : ∀ w : M.Arc × M.Arc, w.1 ≠ w.2 → ∀ x ∈ z ++ [w], x.1 ≠ x.2 := fun w hw y hy => by
      rcases List.mem_append.1 hy with h | h
      · exact hz y h
      · rwa [List.mem_singleton.1 h]
    rcases M.precedes_or hab with h | h
    · simpa [pairList, h] using ih (z ++ [(a, b)]) (hext _ hab) hu'
    · rw [← listClass_flip hab hz hu']
      simpa [pairList, h, h.not_swap] using ih (z ++ [(b, a)]) (hext _ hab.symm) hu'

/-- The read-off value of an element that realises a series at the operators of the pairs is the
glued part of order `m` of the series. -/
theorem readOff_eq_glue_of_realizes (hp : IsGluing p) (hrot : FollowsArcs up e p)
    {Y : (M.pairMap up m).Operator} {y : ChordSeries ℂ N}
    (h : ChordSeries.Realizes m (fun a b => M.pairOp up m (e a) (e b)) Y y) :
    (M.pairMap up m).readOff Y =
      ChordSpace.ofFramed ℂ (FramedChordSpace.glue hp (ChordSeries.component ℂ N m y)) := by
  obtain ⟨f, rfl, hf⟩ := h
  set T := fun a b => M.pairOp up m (e a) (e b)
  have hy : ChordSeries.component ℂ N m y = ChordSeries.component ℂ N m (ChordSeries.chordLift f) :=
      by
    rw [← sub_eq_zero, ← map_sub, ChordSeries.component, LinearMap.comp_apply,
      hf m (Nat.lt_succ_self m), map_zero]
  rw [hy]
  have htop : f ∈ Subalgebra.toSubmodule
      (Algebra.adjoin ℂ (Set.range (FreeAlgebra.ι ℂ (X := ChordSeries.StrandPair N)))) := by
    rw [FreeAlgebra.adjoin_range_ι]; trivial
  rw [Algebra.adjoin_eq_span] at htop
  clear hf hy
  induction htop using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    obtain ⟨u, rfl⟩ : ∃ u : List (ChordSeries.StrandPair N), u.map (FreeAlgebra.ι ℂ) = l :=
      (Set.range_list_map (FreeAlgebra.ι ℂ)).ge hl
    obtain ⟨k, q, rfl⟩ : ∃ k, ∃ q : Fin k → ChordSeries.StrandPair N, List.ofFn q = u :=
      ⟨_, u.get, List.ofFn_get u⟩
    simp only [ChordSeries.familyLift, ChordSeries.chordLift, map_list_prod, List.map_ofFn,
      Function.comp_def, FreeAlgebra.lift_ι_apply]
    set arcs := List.ofFn fun j => (e (q j).1.1, e (q j).1.2)
    have harcs : ∀ x ∈ arcs, x.1 ≠ x.2 := by
      simp only [arcs, List.mem_ofFn]
      rintro _ ⟨j, rfl⟩
      simpa using (q j).2
    rw [show (List.ofFn fun j => T (q j).1.1 (q j).1.2).prod =
      ((arcs.flatMap fun x => M.pairList x.1 x.2).map (M.pairMap up m).op).prod by
        rw [List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map, List.map_ofFn]
        exact congrArg _ (congrArg _ (funext fun j =>
          pairOp_eq_prod (e.injective.ne (q j).2))),
      (M.pairMap up m).readOff_prod]
    refine (listClass_flatMap_pairList arcs [] (by simp) harcs).trans ?_
    rw [List.nil_append]
    obtain ⟨hk, hne⟩ := ChordSeries.component_prod_singleChord (R := ℂ) fun j => (q j).1
    rcases eq_or_ne m k with rfl | hmk
    · rw [hk]
      exact listClass_eq_glue hp hrot _ fun j => (q j).2
    · rw [hne m hmk, map_zero, map_zero, listClass, dif_neg (by simp [arcs]; omega)]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

end Canon.Kontsevich.Mesh
