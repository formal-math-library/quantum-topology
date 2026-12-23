import Canon.Lemmas.Hecke.Seminormal.Bridge
import Canon.Lemmas.Hecke.TensorShapes
import Canon.Lemmas.QuantumSchurWeyl.DoubleCentralizer

/-!
# Shapes and weights in tensor space

An element of the Hecke algebra that kills the Specht modules of the diagrams with at most `N`
rows kills the words in `N` letters.  For each such diagram the idempotent of its row reading
tableau does not kill the word of the row numbers, whose weight is the diagram.

* `QuantumSchurWeyl.tensorHecke_eq_zero`: the kernel.
* `QuantumSchurWeyl.exists_weight_vector`: the word.
-/

namespace QuantumSchurWeyl

open HeckeAlgebraB HeckeAlgebraB.TensorRep HeckeAlgebraB.Seminormal

variable {K : Type*} [Field K] {N n : ℕ}

/-- The tensor representation kills what kills all Specht modules with at most `N` rows. -/
theorem tensorHecke_eq_zero (q : Kˣ) (hgen : IsGeneric ((q : K) * q))
    {x : HeckeAlgebraB K ((q : K) * q - 1) ((q : K) * q) n}
    (hx : ∀ μ : YD n, μ.1.colLen 0 ≤ N → yrep hgen μ x = 0) :
    tensorHecke (N := N) (q : K) x = 0 := by
  have ht : ContentRep.Admissible (q * q) := (isGeneric_iff_admissible (q * q)).1 hgen
  refine ContentRep.rep_eq_zero_of_seminormalRep (t := q * q) (I := Fin N) ht (q : K) rfl
    (Fintype.card_fin N).le x fun U V hU => ?_
  by_cases hsh : U.shape = V.shape
  · exact (yrep_eq_zero_iff_seminormalRep (t := q * q) ht hgen ⟨U.shape, U.card_shape⟩ x).1
      (hx _ hU) U V rfl hsh.symm
  · exact ContentRep.seminormalRep_apply_of_shape_ne ht x U V hsh

/-- For a diagram with at most `N` rows some standard tableau and some word of that weight are
such that an element acting as the projection to the tableau does not kill the word. -/
theorem exists_weight_vector (q : Kˣ) (hgen : IsGeneric ((q : K) * q)) (μ : YoungDiagram)
    (hμ : μ.card = n) (hN : μ.colLen 0 ≤ N) :
    ∃ (t : Seminormal.Std μ.cells n) (x : HeckeAlgebraB K ((q : K) * q - 1) ((q : K) * q) n)
      (r : Fin n → Fin N),
      (∀ v, yrep hgen ⟨μ, hμ⟩ x v = v t • Finsupp.single t 1) ∧
      (∀ ν : YD n, ν.1 ≠ μ → yrep hgen ν x = 0) ∧
      (∀ a : Fin N, letterCount r a = μ.rowLen a) ∧
      tensorHecke (q : K) x (bas r) ≠ 0 := by
  have ht : ContentRep.Admissible (q * q) := (isGeneric_iff_admissible (q * q)).1 hgen
  obtain ⟨U, hU, hrow⟩ := YoungDiagram.exists_std_rowReading μ hμ
  have hlt : ∀ j : Fin n, (U.box j).1 < N := fun j =>
    lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 (U.shape.isLowerSet
      (show (((U.box j).1, 0) : ℕ × ℕ) ≤ U.box j from ⟨le_rfl, Nat.zero_le _⟩)
      (YoungDiagram.Std.mem_shape.2 ⟨j, rfl⟩))) (hU ▸ hN)
  let r : Fin n → Fin N := fun j => ⟨(U.box j).1, hlt j⟩
  have hr : Monotone r := by
    intro i j hij
    rcases hij.lt_or_eq with h | rfl
    · rcases hrow i j h with h' | h'
      · exact Fin.le_def.2 h'.le
      · exact Fin.le_def.2 h'.1.le
    · exact le_rfl
  refine ⟨(stdEquiv μ n).symm ⟨U, hU⟩, ContentRep.matUnit ht U U, r,
    fun v => yrep_matUnit_apply (t := q * q) ht hgen U ⟨μ, hμ⟩ _ rfl v, fun ν hν => ?_,
    fun a => ?_, fun h0 => ?_⟩
  · refine hom_ext_single fun s => ?_
    rw [LinearMap.zero_apply]
    refine yrep_matUnit_single_of_ne (t := q * q) ht hgen U ν s fun hs => hν ?_
    rw [← hU, ← (stdEquiv ν.1 n s).2]
    exact YoungDiagram.ext (congrArg (Finset.image · Finset.univ) hs)
  · rw [YoungDiagram.rowLen_eq_card, letterCount]
    refine Finset.card_bij (fun j _ => U.box j) (fun j hj => ?_)
      (fun i _ j _ h => U.isStdSeq.1 h) fun c hc => ?_
    · rw [YoungDiagram.mem_row_iff, ← hU]
      exact ⟨YoungDiagram.Std.mem_shape.2 ⟨j, rfl⟩,
        congrArg Fin.val (Finset.mem_filter.1 hj).2⟩
    · rw [YoungDiagram.mem_row_iff, ← hU, YoungDiagram.Std.mem_shape] at hc
      obtain ⟨⟨j, rfl⟩, hj⟩ := hc
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.ext hj⟩, rfl⟩
  · have hmem : ContentRep.matUnit ht U U ∈ rowIdeal ((q * q : Kˣ) : K) r :=
      (rep_bas_eq_zero_iff ((q * q : Kˣ) : K) (q : K) rfl q.ne_zero hr _).1 h0
    have h1 := ContentRep.seminormalRep_apply_eq_zero_of_mem_rowIdeal ht U (fun a ha =>
      U.box_succ_of_rowReading hrow (posL a) (ContentRep.posL_val_succ_lt a)
        (congrArg Fin.val ha)) hmem U
    rw [ContentRep.seminormalRep_matUnit ht rfl, Matrix.single_apply_same] at h1
    exact one_ne_zero h1

end QuantumSchurWeyl
