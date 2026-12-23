import Canon.Lemmas.WFoam.Translate.TanAutSeries
import Canon.Lemmas.WFoam.StrandMap.CableSwitch
import Canon.Lemmas.WFoam.Eval.Symmetry
import Canon.Lemmas.KashiwaraVergne.AssociatorTder
import Canon.Lemmas.WFoam.HorizontalAssociator
import Canon.WFoam.Compatible
import Canon.WFoam.HorizontalAssociator
import Canon.WFoam.VertexAut
import Canon.Lemmas.WFoam.Translate.AssociatorEquation

/-!
# The twist equation and the associator equation between series of arrows

A homomorphic expansion with the value `V` at the vertex is compatible with an expansion of
knotted graphs at the twist and at the associator when two equations between series of arrows on
two and on three strands hold. By Lemma 4.28 they are equations between tangential automorphisms,
the twist equation and the associator equation of Theorem 4.27 for the automorphism `F` of `V`.
The image of a chord under `α` is the sum of its two arrows, the derivation `t^{i,j}`.

## Main definitions

* `WFoamB.StrandWords.chordArrows`: the sum of the two arrows between two strands.

## Main results

* `WFoamB.StrandWords.IsTanAutSeries.cableSeries`, `IsTanAutSeries.placeSeries`: cofaces.
* `WFoamB.StrandWords.evalGen_eq_treeSeries_lieEval`: Lie series of chords are series of trees.
* `WFoamB.StrandWords.isTwistSolution_iff_series`: the twist equation.
* `WFoamB.StrandWords.isAssociatorSolution_iff_series`: the associator equation.
-/

open GradedCompletion (component exp log)
open FreeAlgebra (gradedPart)
open KV KV.Ass

namespace WFoamB

attribute [local instance] LieRing.ofAssociativeRing

namespace StrandWords

variable {m n : ℕ} {K : Type*} [Field K]

/-- Moving an invertible left factor to the other side. -/
private theorem eq_mul_iff_mul_eq {M : Type*} [Monoid M] {a a' x y : M} (h : a' * a = 1)
    (h' : a * a' = 1) : x = a' * y ↔ a * x = y :=
  ⟨fun e => by rw [e, ← mul_assoc, h', one_mul], fun e => by rw [← e, ← mul_assoc, h, one_mul]⟩

/-! ### Substitution of letters -/

/-- Substituting letters for the variables renames the letters in every degree. -/
theorem component_subst_gen_comp (f : Fin m → Fin n) (g : Ass K (Fin m)) (d : ℕ) :
    component (gradedPart K (Fin n)) d (subst (fun l => Ass.gen (f l)) g) =
      renameLetters K f (component (gradedPart K (Fin m)) d g) := by
  have h : (fun l => (Ass.gen (f l) : Ass K (Fin n))) = fun l : Fin m =>
      FreeAlgebra.lift K (Ass.gen : Fin n → Ass K (Fin n)) (FreeAlgebra.ι K (f l)) :=
    funext fun l => (FreeAlgebra.lift_ι_apply _ _).symm
  rw [h]
  exact Ass.component_subst_lift_gen (fun l => FreeAlgebra.ι_mem_gradedPart_one _) g d

/-- Drawing strands on others puts the new letters for the old ones. -/
theorem strandSum_eq_gen {f : Fin m → Fin n} {s : Fin n → Option (Fin m)}
    (hs : ∀ i l, s i = some l ↔ f l = i) :
    strandSum K s = fun l => Ass.gen (f l) := by
  funext l
  rw [strandSum, Finset.sum_eq_single (f l)]
  · intro i hi hne
    exact absurd ((hs i l).1 (Finset.mem_filter.1 hi).2).symm hne
  · intro h
    exact (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hs _ _).2 rfl⟩)).elim

/-- Drawing every strand on itself changes nothing. -/
theorem ins_some (a : Fin n → Ass K (Fin n)) : ins (fun i => some i) a = a := by
  funext i
  rw [ins_apply_of_eq_some a rfl, strandSum_eq_gen (f := id) (fun i l => by simp [eq_comm])]
  exact Ass.subst_gen_self _

/-! ### Cofaces of series that give automorphisms -/

variable [CharZero K]

namespace IsTanAutSeries

variable {X : ArrowAlgebra.Series K n} {a : Fin n → Ass K (Fin n)}

/-- The normal form with given automorphism. -/
theorem exists_eq_exp (h : IsTanAutSeries X (tanExp a)) (ha : a ∈ tder K n) :
    ∃ g : Ass K (Fin n),
      X = exp (ArrowAlgebra.wheelsOfTr (tr.mk g)) * exp (treeSeries a) := by
  obtain ⟨D, b, hX, hD⟩ := h.exists_eq_exp_mul_exp
  obtain ⟨g, rfl⟩ := tr.mk_surjective b
  obtain rfl : a = D := tanExp_injOn_tder ha D.2 hD
  exact ⟨g, hX⟩

/-- Cabling gives the coface of the automorphism. -/
theorem cableSeries (h : IsTanAutSeries X (tanExp a)) (ha : a ∈ tder K n) (f : Fin m → Fin n) :
    IsTanAutSeries (ArrowAlgebra.cableSeries K f X)
      (tanExp (ins (fun j => some (f j)) a)) := by
  obtain ⟨g, hX⟩ := h.exists_eq_exp ha
  have ha' : ins (fun j => some (f j)) a ∈ tder K m := ins_mem_tder _ ha
  have hU : ArrowAlgebra.cableSeries K f X *
      adjointSeries K (ArrowAlgebra.cableSeries K f X) = 1 := by
    have e := congrArg (ArrowAlgebra.cableSeries K f) h.unitary
    rwa [map_mul, map_one, adjointSeries, ArrowAlgebra.cableSeries_switchSeries,
      ArrowAlgebra.cableSeries_tailSignSeries] at e
  have e : ArrowAlgebra.cableSeries K f X =
      exp (ArrowAlgebra.wheelsOfTr (tr.mk (subst (strandSum K fun j => some (f j)) g))) *
        exp (treeSeries (ins (fun j => some (f j)) a)) := by
    rw [← cableSeries_wheelSum, treeSeries_coe ⟨_, ha'⟩,
      ← cableSeries_upper_zero f ⟨a, ha⟩, ← treeSeries_coe, hX, map_mul]
    exact congrArg₂ (· * ·) (GradedCompletion.map_exp _ _ _) (GradedCompletion.map_exp _ _ _)
  rw [e] at hU ⊢
  exact isTanAutSeries_exp_wheelSum_mul_exp_treeSeries ha' _
    ((ArrowAlgebra.mul_adjoint_eq_one_iff (fun k => (mem_tder_iff.1 ha' k).1) _).1 hU)

/-- Drawing on some of the strands gives the coface of the automorphism. -/
theorem placeSeries (h : IsTanAutSeries X (tanExp a)) (ha : a ∈ tder K n) {f : Fin n → Fin m}
    (hf : Function.Injective f) {s : Fin m → Option (Fin n)}
    (hs : ∀ i l, s i = some l ↔ f l = i) :
    IsTanAutSeries (ArrowAlgebra.placeSeries K f hf X) (tanExp (ins s a)) := by
  obtain ⟨g, hX⟩ := h.exists_eq_exp ha
  have ha' : ins s a ∈ tder K m := ins_mem_tder _ ha
  have hU : ArrowAlgebra.placeSeries K f hf X *
      adjointSeries K (ArrowAlgebra.placeSeries K f hf X) = 1 := by
    rw [adjointSeries, ArrowAlgebra.tailSignSeries_placeSeries,
      ArrowAlgebra.switchSeries_placeSeries, ← map_mul]
    exact (congrArg _ h.unitary).trans (map_one _)
  have ht : ArrowAlgebra.placeSeries K f hf (treeSeries a) = treeSeries (ins s a) := by
    refine placeSeries_treeSeries hf (fun i d => ?_) fun q hq => ?_
    · rw [ins_apply_of_eq_some a ((hs _ _).2 rfl), strandSum_eq_gen hs, component_subst_gen_comp]
    · refine ins_apply_of_eq_none a ?_
      by_contra hne
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hne
      exact hq l ((hs q l).1 hl)
  have hw : ArrowAlgebra.placeSeries K f hf (ArrowAlgebra.wheelsOfTr (tr.mk g)) =
      ArrowAlgebra.wheelsOfTr (tr.mk (subst (strandSum K s) g)) :=
    placeSeries_wheelSum hf fun d => by
      rw [strandSum_eq_gen hs, component_subst_gen_comp]
  have e : ArrowAlgebra.placeSeries K f hf X =
      exp (ArrowAlgebra.wheelsOfTr (tr.mk (subst (strandSum K s) g))) *
        exp (treeSeries (ins s a)) := by
    rw [← hw, ← ht, hX, map_mul]
    exact congrArg₂ (· * ·) (GradedCompletion.map_exp _ _ _) (GradedCompletion.map_exp _ _ _)
  rw [e] at hU ⊢
  exact isTanAutSeries_exp_wheelSum_mul_exp_treeSeries ha' _
    ((ArrowAlgebra.mul_adjoint_eq_one_iff (fun k => (mem_tder_iff.1 ha' k).1) _).1 hU)

end IsTanAutSeries

/-! ### Chords -/

variable (K) in
/-- The image of a chord between two strands: the sum of the two arrows between them. -/
noncomputable def chordArrows (i j : Fin n) : ArrowAlgebra.degreePart K n 1 :=
  ⟨ArrowAlgebra.of K (StrandDiagram.arrow i j) + ArrowAlgebra.of K (StrandDiagram.arrow j i), by
    rw [← treeMap_ι, ← treeMap_ι]
    exact Submodule.add_mem _ (treeMap_mem_degreePart (FreeAlgebra.ι_mem_gradedPart_one _) _)
      (treeMap_mem_degreePart (FreeAlgebra.ι_mem_gradedPart_one _) _)⟩

omit [CharZero K] in
/-- The term of degree `d` of a letter. -/
theorem component_gen (i : Fin n) (d : ℕ) :
    component (gradedPart K (Fin n)) d (Ass.gen i : Ass K (Fin n)) =
      if d = 1 then FreeAlgebra.ι K i else 0 := by
  have h := Ass.component_lift_gen_of_mem (FreeAlgebra.ι_mem_gradedPart_one (K := K) i) d
  rwa [FreeAlgebra.lift_ι_apply] at h

omit [CharZero K] in
/-- The derivation `t^{i,j}` is the sum of the two arrows. -/
theorem treeSeries_infBraid {i j : Fin n} (hij : i ≠ j) :
    treeSeries (infBraid K n i j) =
      GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K n) 1 (chordArrows K i j) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_treeSeries, GradedCompletion.component_ofHomogeneous,
    Fintype.sum_eq_add i j hij fun k hk => by simp [infBraid, hk.1, hk.2]]
  simp only [infBraid, ↓reduceIte, if_neg hij.symm]
  rw [component_gen, component_gen]
  split_ifs
  · rw [chordArrows, treeMap_ι, treeMap_ι, add_comm]
  · simp

omit [CharZero K] in
/-- The arrow is the derivation `(0, x)`. -/
theorem arrowSeries_eq_treeSeries :
    ArrowAlgebra.arrowSeries K = treeSeries (![0, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_treeSeries, ArrowAlgebra.arrowSeries, GradedCompletion.component_ofHomogeneous,
    Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_add, component_gen]
  split_ifs
  · rw [coe_homogeneous (by decide), treeMap_ι]
  · simp

/-- A Lie series of series of trees is the series of trees of its value at the derivations. -/
theorem evalGen_eq_treeSeries_lieEval {k : ℕ} {Λ : Ass K (Fin k)} (hΛ : Λ ∈ lie K (Fin k))
    {c : Fin k → Fin n → Ass K (Fin n)} (hc : ∀ y, c y ∈ tder K n)
    {x : Fin k → ArrowAlgebra.degreePart K n 1}
    (hx : ∀ y, treeSeries (c y) = Ass.evalGen x (Ass.gen y)) :
    Ass.evalGen x Λ = treeSeries (lieEval Λ c) := by
  have hl : ∀ a ∈ tder K n, ∀ i, a i ∈ lie K (Fin n) := fun a ha i => (mem_tder_iff.1 ha i).1
  have key : ∀ w : List (Fin k),
      treeSeries (bracketWord c w) = Ass.evalGen x (FreeAlgebra.lift K Ass.gen
          (commWord (FreeAlgebra.ι K) w)) ∧
        commWord (FreeAlgebra.ι K) w ∈ gradedPart K (Fin k) w.length := by
    intro w
    cases w with
    | nil => exact ⟨by simp [bracketWord, commWord], Submodule.zero_mem _⟩
    | cons y w =>
      suffices ∀ (a : Fin n → Ass K (Fin n)) (p : FreeAlgebra K (Fin k)) (e : ℕ),
          a ∈ tder K n → treeSeries a = Ass.evalGen x (FreeAlgebra.lift K Ass.gen p) →
          p ∈ gradedPart K (Fin k) e →
          treeSeries (w.foldl (fun acc z => tbr acc (c z)) a) = Ass.evalGen x
              (FreeAlgebra.lift K Ass.gen (w.foldl
                (fun acc z => acc * FreeAlgebra.ι K z - FreeAlgebra.ι K z * acc) p)) ∧
            w.foldl (fun acc z => acc * FreeAlgebra.ι K z - FreeAlgebra.ι K z * acc) p ∈
              gradedPart K (Fin k) (e + w.length) by
        have h := this (c y) (FreeAlgebra.ι K y) 1 (hc y)
          (by rw [FreeAlgebra.lift_ι_apply, hx]) (FreeAlgebra.ι_mem_gradedPart_one y)
        rw [List.length_cons, add_comm]
        exact h
      induction w with
      | nil => exact fun a p e _ h hp => ⟨h, hp⟩
      | cons z w ih =>
        intro a p e ha h hp
        rw [List.foldl_cons, List.foldl_cons, List.length_cons,
          show e + (w.length + 1) = e + 1 + w.length by omega]
        have hz := FreeAlgebra.ι_mem_gradedPart_one (K := K) z
        refine ih _ _ _ (tbr_mem_tder ha (hc z)) ?_
          (Submodule.sub_mem _ (SetLike.mul_mem_graded hp hz)
            (add_comm 1 e ▸ SetLike.mul_mem_graded hz hp))
        rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, ← h, FreeAlgebra.lift_ι_apply,
          ← hx, ← Ring.lie_def]
        exact (lie_treeSeries (hl a ha) (hl _ (hc z))).symm
  refine GradedCompletion.ext fun d => ?_
  have hd := lift_eq_sum_commWord (FreeAlgebra.ι K) (mem_lie_iff.1 hΛ d) (Ass.component_mem d Λ)
  rw [show FreeAlgebra.lift K (FreeAlgebra.ι K (X := Fin k)) = AlgHom.id K _ from
    FreeAlgebra.hom_ext (funext fun i => by simp), AlgHom.id_apply] at hd
  have e : ∀ w : List (Fin k),
      ∑ j, treeMap K j (component (gradedPart K (Fin n)) d (bracketWord c w j)) =
        if d = w.length then FreeAlgebra.lift K (fun y => (x y : ArrowAlgebra K n))
          (commWord (FreeAlgebra.ι K) w) else 0 := fun w => by
    rw [← component_treeSeries, (key w).1, Ass.component_evalGen,
      Ass.component_lift_gen_of_mem (key w).2]
    split_ifs <;> simp
  rw [Ass.component_evalGen, component_treeSeries, hd, map_smul, map_sum]
  simp only [lieEval, Ass.component_sum, map_sum, map_smul]
  rw [Finset.sum_comm, Finset.sum_eq_single d]
  · rw [← Finset.smul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
    rw [← Finset.smul_sum, e, if_pos (List.length_ofFn).symm, coeff_eq_repr_component,
      List.length_ofFn]
  · intro e' _ he
    rw [← Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_zero, smul_zero]
    intro w _
    rw [← Finset.smul_sum, e, if_neg (by rw [List.length_ofFn]; exact Ne.symm he), smul_zero]
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) h

omit [CharZero K] in
/-- The value at substituted letters is the value at the chosen elements. -/
theorem evalGen_subst_gen_comp {k l : ℕ} (x : Fin l → ArrowAlgebra.degreePart K n 1)
    (g : Fin k → Fin l) (f : Ass K (Fin k)) :
    Ass.evalGen x (subst (fun y => Ass.gen (g y)) f) = Ass.evalGen (fun y => x (g y)) f := by
  refine GradedCompletion.ext fun d => ?_
  rw [Ass.component_evalGen, Ass.component_evalGen, component_subst_gen_comp]
  exact AlgHom.congr_fun (FreeAlgebra.hom_ext (funext fun y => by simp [renameLetters]) :
    (FreeAlgebra.lift K fun i => (x i : ArrowAlgebra K n)).comp (renameLetters K g) =
      FreeAlgebra.lift K fun y => (x (g y) : ArrowAlgebra K n)) _

/-- The chords of an associator between the strands `i`, `j`, `k` give the operator
`Ψ^{i,j,k}`. -/
theorem isTanAutSeries_assocAut {Ψ : Ass K (Fin 2)} (hΨ : IsDrinfeldAssociator Ψ) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) :
    IsTanAutSeries (Ass.evalGen ![chordArrows K i j, chordArrows K j k] Ψ)
      (assocAut Ψ i j k) := by
  obtain ⟨h0, hlie⟩ := hΨ.log_mem_lie
  set Λ := log Ψ
  set c : Fin 2 → Fin n → Ass K (Fin n) := ![infBraid K n i j, infBraid K n j k]
  have hc : ∀ y, c y ∈ tder K n := by
    intro y
    fin_cases y
    exacts [infBraid_mem_tder hij, infBraid_mem_tder hjk]
  have hd : ∀ y, div (c y) = 0 := by
    intro y
    fin_cases y
    exacts [div_infBraid hij, div_infBraid hjk]
  have hψ := lieEval_mem_tder Λ hc
  have hj : jac (lieEval Λ c) = 0 :=
    (jac_eq_zero_iff fun l => coeff_nil_of_mem_tder hψ l).2 (div_lieEval_eq_zero _ hc hd)
  have hop : assocAut Ψ i j k = tanExp (lieEval Λ c) := by
    rw [tanExp_lieEval_log h0 hlie (tder_le_tupleDegGE_one _ (infBraid_mem_tder hij))
      (tder_le_tupleDegGE_one _ (infBraid_mem_tder hjk))]
    rfl
  rw [hop, ← GradedCompletion.exp_log h0, Ass.evalGen_exp,
    evalGen_eq_treeSeries_lieEval hlie hc fun y => by
      rw [Ass.evalGen_gen]
      fin_cases y
      exacts [treeSeries_infBraid hij, treeSeries_infBraid hjk]]
  exact isTanAutSeries_exp_treeSeries hψ hj

omit [CharZero K] in
/-- A chord commutes with the sum of the two arrows of each of the chords next to it. -/
theorem commute_chordArrows_add {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    Commute (chordArrows K i j : ArrowAlgebra K n)
      ((chordArrows K i l : ArrowAlgebra K n) + chordArrows K j l) := by
  have ha := infBraid_mem_tder (K := K) hij
  have hb := Submodule.add_mem _ (infBraid_mem_tder (K := K) hil) (infBraid_mem_tder hjl)
  have h0 : tbr (infBraid K n i j) (infBraid K n i l + infBraid K n j l) = 0 :=
    tupleDer_injOn_tder (tbr_mem_tder ha hb) (Submodule.zero_mem _) (by
      rw [tupleDer_tbr, tupleDer_zero]
      exact sub_eq_zero (G := Module.End K (Ass K (Fin n))) |>.2
        (commute_tupleDer_infBraid_add hij hil hjl).eq)
  have e := (lie_treeSeries (fun k => (mem_tder_iff.1 ha k).1)
    fun k => (mem_tder_iff.1 hb k).1).trans ((congrArg treeSeries h0).trans (map_zero _))
  rw [map_add, treeSeries_infBraid hij, treeSeries_infBraid hil, treeSeries_infBraid hjl,
    Ring.lie_def, sub_eq_zero, ← map_add] at e
  have e2 := congrArg (component (ArrowAlgebra.degreePart K n) 2) e
  simp only [GradedCompletion.component_mul, GradedCompletion.component_ofHomogeneous] at e2
  simpa [Finset.Nat.antidiagonal_succ, commute_iff_eq] using e2

omit [CharZero K] in
/-- At the chords a series that is `Ψ(t¹², t²³)` modulo the relations takes the value of `Ψ`. -/
theorem evalGen_chords_eq {Φ : Ass K (Fin 3)} {Ψ : Ass K (Fin 2)} (hΦ : ∀ d,
      FreeAlgebra.lift K ![ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
          ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide),
          ChordDiagram.HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]
          (component (gradedPart K (Fin 3)) d Φ) =
        FreeAlgebra.lift K ![ChordDiagram.HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
            ChordDiagram.HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]
          (component (gradedPart K (Fin 2)) d Ψ)) :
    Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ =
      Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 1 2] Ψ := by
  have hc : ∀ i j : Fin 3, chordArrows K i j = chordArrows K j i := fun i j =>
    Subtype.ext (add_comm _ _)
  have key : ∀ {i j l : Fin 3}, i ≠ j → i ≠ l → j ≠ l → Commute
      (chordArrows K i j : ArrowAlgebra K 3) ((chordArrows K i j : ArrowAlgebra K 3) +
        ((chordArrows K i l : ArrowAlgebra K 3) + chordArrows K j l)) :=
    fun hij hil hjl => (Commute.refl _).add_right (commute_chordArrows_add hij hil hjl)
  refine GradedCompletion.ext fun d => ?_
  rw [Ass.component_evalGen, Ass.component_evalGen,
    lift_eq_of_lift_chord_eq hΦ fun a => ?_]
  · exact congrArg (fun z => FreeAlgebra.lift K z _) (funext fun a => by fin_cases a <;> rfl)
  · fin_cases a
    · simpa [add_assoc] using key (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    · simpa [hc 2 1, add_comm, add_left_comm, add_assoc] using
        key (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide)
    · simpa [hc 1 0, hc 2 0, add_comm, add_left_comm, add_assoc] using
        key (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)

/-- The three kinds of chords on three strands, in the order `t¹²`, `t¹³`, `t²³`. -/
theorem isTanAutSeries_evalGen {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ) :
    IsTanAutSeries
      (Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ)
      (opEval Φ ![tupleDer (infBraid K 3 0 1), tupleDer (infBraid K 3 0 2),
        tupleDer (infBraid K 3 1 2)]) := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := hA
  rw [opEval_eq_assocAut_of_lift_chord_eq hΦ, evalGen_chords_eq hΦ]
  exact isTanAutSeries_assocAut hΨ (by decide) (by decide)

/-! ### The two equations -/

/-- The series of a vertex value gives the inverse of the exchange of the strands in `F`. -/
theorem isTanAutSeries_of_isVertexTangentialAut {V : ArrowAlgebra.Series K 2} {u : tder K 2}
    (hV : IsVertexTangentialAut V u) (hU : V * adjointSeries K V = 1) :
    IsTanAutSeries V (tanExp (ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2)))) := by
  obtain ⟨b, D, rfl, hD⟩ := hV
  have e : ins ![some 1, some 0] (u : Fin 2 → Ass K (Fin 2)) = (D : Fin 2 → Ass K (Fin 2)) := by
    rw [tanExp_injOn_tder u.2 (ins_mem_tder _ D.2) hD, ins_ins]
    refine Eq.trans ?_ (ins_some _)
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e]
  rw [← treeSeries_coe] at hU ⊢
  exact isTanAutSeries_exp_wheelSum_mul_exp_treeSeries D.2 b
    ((ArrowAlgebra.mul_adjoint_eq_one_iff (fun k => (mem_tder_iff.1 D.2 k).1) b).1 hU)

/-- **The twist equation.** With the crossing on the left and the chord on the right. -/
theorem isTwistSolution_iff_series {V : ArrowAlgebra.Series K 2} {u : tder K 2}
    (hV : IsVertexTangentialAut V u) (hU : V * adjointSeries K V = 1) :
    IsTwistSolution u ↔
      V * exp ((1 / 2 : K) • GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (chordArrows K 0 1)) =
        ArrowAlgebra.crossingSeries K true *
          ArrowAlgebra.placeSeries K ![1, 0] (by decide) V := by
  have h := isTanAutSeries_of_isVertexTangentialAut hV hU
  set u' := (u : Fin 2 → Ass K (Fin 2))
  have ht : (1 / 2 : K) • infBraid K 2 0 1 ∈ tder K 2 :=
    Submodule.smul_mem _ _ (infBraid_mem_tder (by decide))
  have hR : (![0, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) ∈ tder K 2 := by
    refine mem_tder_iff.2 fun k => ?_
    fin_cases k
    · exact ⟨LieSubalgebra.zero_mem _, by simp⟩
    · exact ⟨gen_mem_lie 0, by simp [coeff_gen]⟩
  have hjR : jac (![0, Ass.gen 0] : Fin 2 → Ass K (Fin 2)) = 0 := by
    refine (jac_eq_zero_iff fun k => coeff_nil_of_mem_tder hR k).2 ?_
    simp [div_apply, Fin.sum_univ_two, partialDeriv_gen]
  have hjt : jac ((1 / 2 : K) • infBraid K 2 0 1) = 0 := by
    refine (jac_eq_zero_iff fun k => coeff_nil_of_mem_tder ht k).2 ?_
    rw [map_smul, div_infBraid (by decide), smul_zero]
  have h1 := h.mul (isTanAutSeries_exp_treeSeries ht hjt)
  rw [map_smul, treeSeries_infBraid (by decide)] at h1
  have hRs := isTanAutSeries_exp_treeSeries hR hjR
  rw [← arrowSeries_eq_treeSeries] at hRs
  have hP := h.placeSeries (ins_mem_tder _ u.2) (f := (![1, 0] : Fin 2 → Fin 2)) (by decide)
    (s := ![some 1, some 0]) (by decide)
  have e : ins ![some 1, some 0] (ins ![some 1, some 0] u') = u' := by
    rw [ins_ins]
    refine Eq.trans ?_ (ins_some u')
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [e] at hP
  rw [ArrowAlgebra.crossingSeries, if_pos rfl, h1.eq_iff (hRs.mul hP), IsTwistSolution]
  simp only [mul_assoc]
  exact eq_mul_iff_mul_eq (tanExp_neg_mul_tanExp _) (tanExp_mul_tanExp_neg _)

/-- **The associator equation.** With the four vertices and the value of the associator. -/
theorem isAssociatorSolution_iff_series {Φ : Ass K (Fin 3)} (hA : IsHorizontalChordAssociator Φ)
    {V : ArrowAlgebra.Series K 2} {u : tder K 2} (hV : IsVertexTangentialAut V u)
    (hU : V * adjointSeries K V = 1) :
    IsAssociatorSolution Φ u ↔
      ArrowAlgebra.placeSeries K ![0, 1] (by decide) V *
          ArrowAlgebra.cableSeries K ![0, 0, 1] V *
          Ass.evalGen ![chordArrows K (0 : Fin 3) 1, chordArrows K 0 2, chordArrows K 1 2] Φ =
        ArrowAlgebra.placeSeries K ![1, 2] (by decide) V *
          ArrowAlgebra.cableSeries K ![0, 1, 1] V := by
  have h := isTanAutSeries_of_isVertexTangentialAut hV hU
  have hu := ins_mem_tder (![some 1, some 0] : Fin 2 → Option (Fin 2)) u.2
  set u' := (u : Fin 2 → Ass K (Fin 2))
  have e : ∀ (s t : Fin 3 → Option (Fin 2)), (∀ i, (s i).bind ![some 1, some 0] = t i) →
      ins s (ins ![some 1, some 0] u') = ins t u' := fun s t h => by rw [ins_ins, funext h]
  have hA1 := h.placeSeries hu (f := (![0, 1] : Fin 2 → Fin 3)) (by decide)
    (s := ![some 0, some 1, none]) (by decide)
  have hA2 := h.cableSeries hu (![0, 0, 1] : Fin 3 → Fin 2)
  have hC := h.placeSeries hu (f := (![1, 2] : Fin 2 → Fin 3)) (by decide)
    (s := ![none, some 0, some 1]) (by decide)
  have hE := h.cableSeries hu (![0, 1, 1] : Fin 3 → Fin 2)
  rw [e _ ![some 1, some 0, none] (by decide)] at hA1
  rw [e _ ![some 1, some 1, some 0] (by decide)] at hA2
  rw [e _ ![none, some 1, some 0] (by decide)] at hC
  rw [e _ ![some 1, some 0, some 0] (by decide)] at hE
  rw [((hA1.mul hA2).mul (isTanAutSeries_evalGen hA)).eq_iff (hC.mul hE),
    hA.isAssociatorSolution_iff]
  set a := ins (K := K) ![some 1, some 1, some 0] u' with ha
  set b := ins (K := K) ![some 1, some 0, none] u' with hb
  rw [mul_assoc (tanExp (-a) * tanExp (-b))]
  refine eq_mul_iff_mul_eq ?_ ?_
  · rw [mul_assoc, ← mul_assoc (tanExp (-b)), tanExp_neg_mul_tanExp, one_mul,
      tanExp_neg_mul_tanExp]
  · rw [mul_assoc, ← mul_assoc (tanExp a), tanExp_mul_tanExp_neg, one_mul, tanExp_mul_tanExp_neg]

end StrandWords

end WFoamB
