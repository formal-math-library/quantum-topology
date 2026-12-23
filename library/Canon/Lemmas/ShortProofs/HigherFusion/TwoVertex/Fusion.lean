import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.HigherFusion.FusionTwo.Classification.UnitMap
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Adjoint
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Gray
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Semisimple

/-!
# The two-vertex model is locally finite semisimple with fusion endomorphisms of the units

The categories of 2-morphisms are finite semisimple, every 1-morphism has adjoints, the
endomorphisms of each unit are fusion and each unit detects the endomorphisms of its vertex.

## Main results

* `ShortProofs.HigherFusion.TwoVertex.isFiniteSemisimple`, `isFusion_endUnit`,
  `detectedByUnit`, `exists_not_isZero`.
-/

universe u

open CategoryTheory Limits Bicategory HigherFusion TensorCat

namespace ShortProofs.HigherFusion.TwoVertex

variable {k : Type u} [Field k] {i j : Fin 2}

theorem isFiniteSemisimple (h2 : (2 : k) ≠ 0) (x y : (gray k).hom i j) :
    CategoryTheory.Linear.IsFiniteSemisimple k (x ⟶ y) :=
  ⟨isSemisimpleCategory h2, finite_hom, exists_simples h2⟩

omit [Field k] in
/-- The states of a unit: the zero state and its flip. -/
theorem eq_or_eq_shift (i : Fin 2) {s : State} (hs : s ∈ states i.val) :
    s = List.replicate i.val 0 ∨ s = shift 1 (List.replicate i.val 0) := by
  rw [mem_states] at hs
  fin_cases i
  · exact Or.inl (List.eq_nil_of_length_eq_zero hs)
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hs
    rcases eq_zero_or_one b with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp [shift])

theorem exists_scalar_unit (φ : idArrow (unitObj k i) ⟶ idArrow (unitObj k i)) :
    ∃ c : k, φ = c • 𝟙 _ := by
  refine ⟨Mat.toFun φ (List.replicate i.val 0) [] [], hom_ext' fun s a b h => ?_⟩
  obtain rfl := mem_basis_nil.1 h.2.1
  obtain rfl := mem_basis_nil.1 h.2.2.1
  rw [toFun_smul, toFun_id, if_pos ⟨h.1, mem_basis_nil.2 rfl, rfl⟩, mul_one]
  rcases eq_or_eq_shift i h.1 with rfl | rfl
  · rfl
  · have h' := φ.equivariant _ _ _ (show Compatible (idArrow (unitObj k i)).word
      (idArrow (unitObj k i)).word i.val (List.replicate i.val 0) [] [] from
      ⟨mem_states.2 (List.length_replicate), mem_basis_nil.2 rfl, mem_basis_nil.2 rfl, rfl, rfl,
        rfl⟩)
    simpa [idArrow, flip, sign, total, unitSign_zero] using h'

theorem bijective_algebraMap_endUnit (i : Fin 2) :
    Function.Bijective (algebraMap k (End (𝟙 ((gray k).unit i)))) := by
  have hne : (𝟙 (idArrow (unitObj k i)) : idArrow (unitObj k i) ⟶ _) ≠ 0 := fun h => by
    have := congrArg (fun f => Mat.toFun f (List.replicate i.val 0) [] []) h
    simp only [toFun_id, toFun_zero] at this
    rw [if_pos ⟨mem_states.2 (List.length_replicate), mem_basis_nil.2 rfl, trivial⟩] at this
    exact one_ne_zero this
  refine ⟨fun c d h => ?_, fun f => ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    exact smul_left_injective k hne h
  · obtain ⟨c, hc⟩ := exists_scalar_unit f
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩

theorem hasAdjoints_gray {x y : (gray k).hom i j} (f : x ⟶ y) : HasAdjoints f :=
  hasAdjoints f

/-- The endomorphisms of each unit form a fusion category. -/
theorem isFusion_endUnit (h2 : (2 : k) ≠ 0) (i : Fin 2) : IsFusion k ((gray k).EndUnit i) :=
  haveI : HasFiniteBiproducts ((gray k).EndUnit i) :=
    hasFiniteBiproducts (k := k) (x := unitObj k i) (y := unitObj k i)
  let S : Key (unitObj k i) (unitObj k i) → Arrow (unitObj k i) (unitObj k i) := simpleArrow
  SemisimpleAbelian.isFusion_of_family k (C := (gray k).EndUnit i) S
    (fun q q' f => SemisimpleAbelian.eq_zero_or_isIso_of_split k S
      (fun _ φ => exists_eq_smul_id φ) (fun _ _ h φ => eq_zero_of_ne h2 h φ) q q' f)
    (fun _ _ => finite_hom _ _) (exists_bicone h2)
    (nonempty_rigidCategory_end (a := (gray k).unit i) fun f => hasAdjoints_gray f)
    inferInstance inferInstance (bijective_algebraMap_endUnit i)

theorem isZero_iff {x y : Obj k i j} (V : Arrow x y) :
    IsZero V ↔ ∀ s ∈ states x.bits, basis V.word s = ∅ := by
  rw [IsZero.iff_id_eq_zero]
  refine ⟨fun h s hs => Finset.eq_empty_iff_forall_notMem.2 fun a ha => ?_, fun h => ?_⟩
  · have := congrArg (fun f => Mat.toFun f s a a) h
    simp only [toFun_id, toFun_zero] at this
    rw [if_pos ⟨hs, ha, trivial⟩] at this
    exact one_ne_zero this
  · exact hom_ext' fun s a b hc => absurd hc.2.1 (by rw [h s hc.1]; exact Finset.notMem_empty a)

/-- The lines from every state to the unit of the vertex, keeping the first bit. -/
def detectorLines (y : Obj k i i) : Lines y.bits i.val where
  T := {z // z ∈ states y.bits}
  start z := z.1
  stop z := z.1.take i.val
  flux z := (z.1.take i.val).headD 0 + (z.1.drop (y.bits - i.val)).headD 0
  parity _ := 0
  sign _ := 0
  flip z := ⟨shift 1 z.1, mem_states_shift 1 z.2⟩
  length_start z := mem_states.1 z.2
  length_stop z := by rw [List.length_take, mem_states.1 z.2]; exact min_eq_left y.left_le
  flip_flip z := Subtype.ext (by simp [CharTwo.add_self_eq_zero])
  start_flip _ := rfl
  stop_flip z := (shift_take 1 _ _).symm
  flux_flip z := by
    by_cases hi : i.val = 0
    · have hd : z.1.drop y.bits = [] := List.drop_eq_nil_of_le (mem_states.1 z.2).le
      simp [hi, ← shift_drop, hd]
    · have h₁ : z.1.take i.val ≠ [] := fun h => by
        have := congrArg List.length h
        rw [List.length_take, mem_states.1 z.2, List.length_nil] at this
        have := y.left_le; omega
      have h₂ : z.1.drop (y.bits - i.val) ≠ [] := fun h => by
        have := congrArg List.length h
        rw [List.length_drop, mem_states.1 z.2, List.length_nil] at this
        have := y.left_le; omega
      rw [← shift_take, ← shift_drop, headD_shift h₁, headD_shift h₂, add_add_add_comm,
        CharTwo.add_self_eq_zero, add_zero]
  parity_flip _ := rfl
  sign_flip _ := rfl

omit [Field k] in
theorem detectorLines_respects (y : Obj k i i) : (detectorLines y).Respects i i := fun z => by
  have hl := mem_states.1 z.2
  refine ⟨by simp [detectorLines, List.take_take], ?_⟩
  simp only [detectorLines, Nat.sub_self, List.drop_zero]
  fin_cases i
  · simp [List.drop_eq_nil_of_le hl.le]
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (show (z.1.take 1).length = 1 by
      rw [List.length_take, hl]; exact min_eq_left y.left_le)
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (show (z.1.drop (y.bits - 1)).length = 1 by
      rw [List.length_drop, hl]; have := y.left_le; simp at this; omega)
    simp [ha, hb, shift, add_comm a b, ← add_assoc, CharTwo.add_self_eq_zero]

/-- Each unit detects the endomorphisms of its vertex. -/
theorem detectedByUnit (i : Fin 2) :
    ((gray k).hom i i).DetectedBy fun _ : PUnit.{1} => (gray k).unit i := by
  intro y' y h H
  let D : Arrow y (unitObj k i) := (detectorLines y).arrow (detectorLines_respects y)
  refine (isZero_iff h).2 fun s hs => Finset.eq_empty_iff_forall_notMem.2 fun a ha => ?_
  have hz := (isZero_iff (compArrow h D)).1 (H PUnit.unit D) s hs
  have hes := endState_mem_states h hs ha
  have hd : [(detectorLines y).code ⟨_, hes⟩] ∈ basis D.word (endState h.word s a) :=
    (detectorLines y).code_mem_basis ⟨_, hes⟩
  have hm := (append_mem_basis (length_of_mem ha)).2 ⟨ha, hd⟩
  exact Finset.notMem_empty _ (hz ▸ hm)

/-- No morphism between two vertices is zero. -/
theorem not_isZero (x : (gray k).hom i j) : ¬ IsZero (𝟙 x) := by
  let y : Obj k i j := x
  intro h
  have := (isZero_iff (𝟙 y)).1 h (List.replicate y.bits 0) (mem_states.2 List.length_replicate)
  exact Finset.notMem_empty [] (this ▸ mem_basis_nil.2 rfl)

/-- No 2-category of morphisms is zero. -/
theorem exists_not_isZero (i j : Fin 2) : ∃ x : (gray k).hom i j, ¬ IsZero (𝟙 x) :=
  ⟨(⟨1, by omega, by omega⟩ : Obj k i j), not_isZero _⟩

end ShortProofs.HigherFusion.TwoVertex
