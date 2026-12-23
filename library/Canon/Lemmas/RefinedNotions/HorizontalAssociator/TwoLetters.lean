import Canon.Lemmas.ChordDiagram.DrinfeldKohnoComul
import Canon.Lemmas.ChordDiagram.ThreeStrands
import Canon.Lemmas.Links3.StrandChord.HorizontalEmbedding
import Canon.Lemmas.StrandChord.DrinfeldSeries
import Mathlib.RingTheory.Flat.Basic

/-!
# Group-like series of horizontal chords on three strands

A group-like series of horizontal chord diagrams on three strands that becomes `1` when the second
strand is deleted is the value `φ(t¹², t²³)` of a group-like series `φ` in two letters.

The sum of the three chords is central. Split every chord as `σ + τ`, where `σ` fixes `t¹²` and
`t²³` and sends `t¹³` to `-t¹² - t²³`, and `τ` kills `t¹²` and `t²³` and sends `t¹³` to the central
sum. So the identity is the convolution of two algebra maps `σ`, `τ` whose values commute, and a
group-like series is the product of its two values. The second of them depends only on what is left
when the second strand is deleted.

## Main results

* `RefinedNotions.exists_isGroupLike_evalChords_eq`: the series `φ`.
-/

open scoped TensorProduct

namespace RefinedNotions

open StrandChord ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion
open Published3 (HorizontalEmbedding.toChords HorizontalEmbedding.toChords_chord
  HorizontalEmbedding.toChords_injective)

namespace HorizontalAssociator

/-- Two algebra maps out of the horizontal chord diagrams on three strands agree if they agree at
the three chords. -/
theorem algHom_ext_three {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
    {f g : HorizontalAlgebra k 3 →ₐ[k] B}
    (h01 : f (HorizontalAlgebra.chord k 0 1 (by decide)) =
      g (HorizontalAlgebra.chord k 0 1 (by decide)))
    (h12 : f (HorizontalAlgebra.chord k 1 2 (by decide)) =
      g (HorizontalAlgebra.chord k 1 2 (by decide)))
    (h02 : f (HorizontalAlgebra.chord k 0 2 (by decide)) =
      g (HorizontalAlgebra.chord k 0 2 (by decide))) : f = g := by
  refine HorizontalAlgebra.algHom_ext fun c => ?_
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  change f (HorizontalAlgebra.chord k i j h) = g (HorizontalAlgebra.chord k i j h)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl h
    | assumption
    | (rw [HorizontalAlgebra.chord_comm]; assumption)

variable {K : Type*} [Field K]

/-- The embedding of the horizontal chord diagrams in all chord diagrams respects the
comultiplications. -/
theorem comul_toChords {n : ℕ} (x : HorizontalAlgebra K n) :
    ChordAlgebra.comul K (Fin n) (HorizontalEmbedding.toChords K n x) =
      Algebra.TensorProduct.map (HorizontalEmbedding.toChords K n)
        (HorizontalEmbedding.toChords K n) (chordsComul K n x) := by
  refine DFunLike.congr_fun (f := (CompletedChordAlgebra.comulHom K).comp
    (HorizontalEmbedding.toChords K n)) (g := (Algebra.TensorProduct.map
      (HorizontalEmbedding.toChords K n) (HorizontalEmbedding.toChords K n)).comp
        (chordsComul K n)) (HorizontalAlgebra.algHom_ext fun c => ?_) x
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  change ChordAlgebra.comul K (Fin n) (HorizontalEmbedding.toChords K n
      (HorizontalAlgebra.chord K i j h)) = Algebra.TensorProduct.map _ _
        (chordsComul K n (HorizontalAlgebra.chord K i j h))
  rw [HorizontalEmbedding.toChords_chord, ChordAlgebra.comul_of_chord, chordsComul_chord, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    HorizontalEmbedding.toChords_chord, map_one]

/-- A series of horizontal chord diagrams is group-like if it is group-like among all chord
diagrams. -/
theorem chordsComul_eq_sum {n : ℕ} {c : ℕ → HorizontalAlgebra K n}
    {a : CompletedChordAlgebra K (Fin n)} (hca : ∀ d,
      component (ChordAlgebra.degreePart K (Fin n)) d a = HorizontalEmbedding.toChords K n (c d))
    (ha : CompletedChordAlgebra.IsComulSquare K a) (d : ℕ) :
    chordsComul K n (c d) = ∑ p ∈ Finset.antidiagonal d, c p.1 ⊗ₜ[K] c p.2 := by
  refine TensorProduct.map_injective_of_flat_flat
    (HorizontalEmbedding.toChords K n).toLinearMap (HorizontalEmbedding.toChords K n).toLinearMap
    (HorizontalEmbedding.toChords_injective n) (HorizontalEmbedding.toChords_injective n) ?_
  have h := ha d
  rw [hca, comul_toChords] at h
  refine h.trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [hca, hca]; rfl

/-- The sum of the three chords is central. -/
theorem commute_sum (x : HorizontalAlgebra K 3) :
    Commute x (HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide) +
      HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide) +
        HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) := by
  set s := HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide) +
      HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide) +
        HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide) with hs
  have key {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
      (h : s = HorizontalAlgebra.chord K i j hij +
        (HorizontalAlgebra.chord K i l hil + HorizontalAlgebra.chord K j l hjl)) :
      Commute (HorizontalAlgebra.chord K i j hij) s :=
    h ▸ (Commute.refl _).add_right (HorizontalAlgebra.chord_mul_add i j l hij hil hjl)
  have h01 := key (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide)
    (by rw [hs]; abel)
  have h12 := key (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
    (by rw [hs, HorizontalAlgebra.chord_comm K 1 0, HorizontalAlgebra.chord_comm K 2 0]; abel)
  have h02 := key (i := 0) (j := 2) (l := 1) (by decide) (by decide) (by decide)
    (by rw [hs, HorizontalAlgebra.chord_comm K 2 1]; abel)
  induction x using HorizontalAlgebra.induction_on with
  | algebraMap r => exact Algebra.commute_algebraMap_left r _
  | ι c =>
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    change Commute (HorizontalAlgebra.chord K i j h) _
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | assumption
      | (rw [HorizontalAlgebra.chord_comm]; assumption)
  | add x y hx hy => exact hx.add_left hy
  | mul x y hx hy => exact hx.mul_left hy

/-- The embedding of the horizontal chord diagrams in all chord diagrams respects the deletion of
strands. -/
theorem toChords_restrict {m n : ℕ} (φ : Fin m → Fin n) (hφ : Function.Injective φ)
    (x : HorizontalAlgebra K n) :
    HorizontalEmbedding.toChords K m (HorizontalAlgebra.restrict K φ hφ x) =
      ChordAlgebra.pull K (fun a => some (φ a)) (HorizontalEmbedding.toChords K n x) := by
  refine DFunLike.congr_fun (f := (HorizontalEmbedding.toChords K m).comp
    (HorizontalAlgebra.restrict K φ hφ)) (g := (ChordAlgebra.pull K fun a => some (φ a)).comp
      (HorizontalEmbedding.toChords K n)) (HorizontalAlgebra.algHom_ext fun c => ?_) x
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  change HorizontalEmbedding.toChords K m (HorizontalAlgebra.restrict K φ hφ
    (HorizontalAlgebra.chord K i j h)) = ChordAlgebra.pull K (fun a => some (φ a))
      (HorizontalEmbedding.toChords K n (HorizontalAlgebra.chord K i j h))
  rw [HorizontalEmbedding.toChords_chord, ChordAlgebra.pull_of_chord K _ h]
  by_cases hi : i ∈ Set.range φ
  · by_cases hj : j ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hi
      obtain ⟨b, rfl⟩ := hj
      rw [HorizontalAlgebra.restrict_chord, HorizontalEmbedding.toChords_chord]
      simp [hφ.eq_iff, Finset.filter_eq']
    · rw [HorizontalAlgebra.restrict_chord_of_notMem φ hφ i j h (.inr hj), map_zero]
      refine (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_).symm
      exact absurd ⟨b, Option.some_injective _ (Finset.mem_filter.1 hb).2⟩ hj
  · rw [HorizontalAlgebra.restrict_chord_of_notMem φ hφ i j h (.inl hi), map_zero]
    refine (Finset.sum_eq_zero fun a ha => ?_).symm
    exact absurd ⟨a, Option.some_injective _ (Finset.mem_filter.1 ha).2⟩ hi

variable (K) in
/-- The algebra map from the horizontal chord diagrams on three strands to the noncommutative
polynomials `K⟨A, B⟩` that sends `t¹²` to `A`, `t²³` to `B` and `t¹³` to `-A - B`. -/
noncomputable def toLetters : HorizontalAlgebra K 3 →ₐ[K] FreeAlgebra K (Fin 2) :=
  HorizontalAlgebra.liftFamily
    (threeStrandFamily (FreeAlgebra.ι K 0) (FreeAlgebra.ι K 1)
      (-(FreeAlgebra.ι K 0 + FreeAlgebra.ι K 1)))
    (threeStrandFamily_comm _ _ _)
    (threeStrandFamily_mul_add (by rw [add_neg_cancel]; exact Commute.zero_right _)
      (by rw [add_neg_cancel]; exact Commute.zero_right _))
    fun i j l m hij hlm hil him hjl hjm =>
      (not_four_distinct_fin_three i j l m hij hlm hil him hjl hjm).elim

variable (K) in
/-- The algebra map from the noncommutative polynomials `K⟨A, B⟩` to the horizontal chord diagrams
on three strands that sends `A` to `t¹²` and `B` to `t²³`. -/
noncomputable def ofLetters : FreeAlgebra K (Fin 2) →ₐ[K] HorizontalAlgebra K 3 :=
  FreeAlgebra.lift K ![HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide),
    HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide)]

/-- The sum of two algebra maps with commuting values is the product of their values at a group-like
series. -/
theorem liftAdd_apply {n : ℕ} {B : Type*} [Ring B] [Algebra K B]
    {σ τ : HorizontalAlgebra K n →ₐ[K] B} (h : ∀ x y, Commute (σ x) (τ y))
    {c : ℕ → HorizontalAlgebra K n}
    (hc : ∀ d, chordsComul K n (c d) = ∑ p ∈ Finset.antidiagonal d, c p.1 ⊗ₜ[K] c p.2) (d : ℕ) :
    HorizontalAlgebra.liftAdd σ τ h (c d) =
      ∑ p ∈ Finset.antidiagonal d, σ (c p.1) * τ (c p.2) := by
  have key : (Algebra.TensorProduct.lift σ τ h).comp (chordsComul K n) =
      HorizontalAlgebra.liftAdd σ τ h := by
    refine HorizontalAlgebra.algHom_ext fun c => ?_
    obtain ⟨i, j, hij, rfl⟩ := Chord.exists_eq_mk c
    rw [HorizontalAlgebra.liftAdd_ι]
    change Algebra.TensorProduct.lift σ τ h
      (chordsComul K n (HorizontalAlgebra.chord K i j hij)) = _
    rw [chordsComul_chord, map_add, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, map_one, map_one, mul_one, one_mul]
    rfl
  rw [← key, AlgHom.comp_apply, hc, map_sum]
  exact Finset.sum_congr rfl fun p _ => Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- A group-like series of horizontal chord diagrams on three strands that becomes `1` when the
second strand is deleted is not changed when `t¹³` is replaced by `-t¹² - t²³`. -/
theorem ofLetters_toLetters {c : ℕ → HorizontalAlgebra K 3}
    (hc : ∀ d, chordsComul K 3 (c d) = ∑ p ∈ Finset.antidiagonal d, c p.1 ⊗ₜ[K] c p.2)
    (h1 : ∀ d, HorizontalAlgebra.restrict K (Fin.succAbove (1 : Fin 3))
      Fin.succAbove_right_injective (c d) = if d = 0 then 1 else 0) (d : ℕ) :
    ofLetters K (toLetters K (c d)) = c d := by
  let r : HorizontalAlgebra K 2 →ₐ[K] HorizontalAlgebra K 3 := HorizontalAlgebra.liftCommute
    (fun _ => HorizontalAlgebra.chord K (0 : Fin 3) 1 (by decide) +
      HorizontalAlgebra.chord K (1 : Fin 3) 2 (by decide) +
        HorizontalAlgebra.chord K (0 : Fin 3) 2 (by decide)) fun _ _ => Commute.refl _
  have hr (x : HorizontalAlgebra K 3) (y : HorizontalAlgebra K 2) : Commute x (r y) := by
    induction y using HorizontalAlgebra.induction_on with
    | algebraMap t =>
      rw [AlgHom.commutes]
      exact Algebra.commute_algebraMap_right t x
    | ι c =>
      rw [HorizontalAlgebra.liftCommute_ι]
      exact commute_sum x
    | add y z hy hz =>
      rw [map_add]
      exact hy.add_right hz
    | mul y z hy hz =>
      rw [map_mul]
      exact hy.mul_right hz
  have key : HorizontalAlgebra.liftAdd ((ofLetters K).comp (toLetters K))
      (r.comp (HorizontalAlgebra.restrict K (Fin.succAbove (1 : Fin 3))
        Fin.succAbove_right_injective)) (fun x y => hr _ _) = AlgHom.id K _ := by
    refine algHom_ext_three ((HorizontalAlgebra.liftAdd_ι _ _ _ _).trans ?_)
      ((HorizontalAlgebra.liftAdd_ι _ _ _ _).trans ?_)
      ((HorizontalAlgebra.liftAdd_ι _ _ _ _).trans ?_)
    · change ofLetters K (toLetters K (HorizontalAlgebra.chord K 0 1 _)) +
        r (HorizontalAlgebra.restrict K _ _ (HorizontalAlgebra.chord K 0 1 _)) =
          HorizontalAlgebra.chord K 0 1 _
      rw [HorizontalAlgebra.restrict_chord_of_notMem _ _ _ _ _ (.inr (by decide)), map_zero,
        add_zero, toLetters, HorizontalAlgebra.liftFamily_chord,
        threeStrandFamily_zero_one, ofLetters, FreeAlgebra.lift_ι_apply]
      rfl
    · change ofLetters K (toLetters K (HorizontalAlgebra.chord K 1 2 _)) +
        r (HorizontalAlgebra.restrict K _ _ (HorizontalAlgebra.chord K 1 2 _)) =
          HorizontalAlgebra.chord K 1 2 _
      rw [HorizontalAlgebra.restrict_chord_of_notMem _ _ _ _ _ (.inl (by decide)), map_zero,
        add_zero, toLetters, HorizontalAlgebra.liftFamily_chord,
        threeStrandFamily_one_two, ofLetters, FreeAlgebra.lift_ι_apply]
      rfl
    · have h02 : HorizontalAlgebra.restrict K (Fin.succAbove (1 : Fin 3))
          Fin.succAbove_right_injective (HorizontalAlgebra.chord K 0 2 (by decide)) =
            HorizontalAlgebra.chord K 0 1 (by decide) := HorizontalAlgebra.restrict_chord _ _ 0 1 _
      change ofLetters K (toLetters K (HorizontalAlgebra.chord K 0 2 _)) +
        r (HorizontalAlgebra.restrict K _ _ (HorizontalAlgebra.chord K 0 2 _)) =
          HorizontalAlgebra.chord K 0 2 _
      rw [h02, toLetters, HorizontalAlgebra.liftFamily_chord,
        threeStrandFamily_zero_two, ofLetters, map_neg, map_add, FreeAlgebra.lift_ι_apply,
        FreeAlgebra.lift_ι_apply]
      refine (congrArg _ (HorizontalAlgebra.liftCommute_ι _ _ _)).trans ?_
      exact neg_add_cancel_left _ _
  have h := liftAdd_apply (fun x y => hr _ _) hc d (σ := (ofLetters K).comp (toLetters K))
    (τ := r.comp (HorizontalAlgebra.restrict K (Fin.succAbove (1 : Fin 3))
        Fin.succAbove_right_injective))
  rw [key, AlgHom.id_apply, Finset.sum_eq_single_of_mem (d, 0) (by simp)] at h
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, if_pos rfl, map_one, mul_one] at h
    exact h.symm
  · rintro ⟨i, j⟩ hij hne
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, if_neg, map_zero, mul_zero]
    rintro rfl
    exact hne (by simpa using hij)

/-- The map to the noncommutative polynomials keeps the degree. -/
theorem toLetters_mem {d : ℕ} {x : HorizontalAlgebra K 3}
    (hx : x ∈ HorizontalAlgebra.gradedPart K 3 d) :
    toLetters K x ∈ FreeAlgebra.gradedPart K (Fin 2) d := by
  have h1 : Submodule.map (toLetters K).toLinearMap
      (Submodule.span K (Set.range (HorizontalAlgebra.ι K))) ≤
        Submodule.span K (Set.range (FreeAlgebra.ι K)) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
    change toLetters K (HorizontalAlgebra.chord K i j h) ∈ _
    rw [toLetters, HorizontalAlgebra.liftFamily_chord]
    have hι (y : Fin 2) : FreeAlgebra.ι K y ∈ Submodule.span K (Set.range (FreeAlgebra.ι K)) :=
      Submodule.subset_span ⟨y, rfl⟩
    unfold threeStrandFamily
    split_ifs
    exacts [hι 0, hι 1, Submodule.neg_mem _ (Submodule.add_mem _ (hι 0) (hι 1))]
  rw [HorizontalAlgebra.gradedPart_eq_pow] at hx
  have h := Submodule.mem_map_of_mem (f := (toLetters K).toLinearMap) hx
  rw [Submodule.map_pow] at h
  exact pow_le_pow_left' h1 d h

/-- The map to the noncommutative polynomials respects the comultiplications. -/
theorem freeComul_toLetters (x : HorizontalAlgebra K 3) :
    Associator.freeComul K (Fin 2) (toLetters K x) =
      Algebra.TensorProduct.map (toLetters K) (toLetters K) (chordsComul K 3 x) := by
  refine DFunLike.congr_fun (f := (Associator.freeComul K (Fin 2)).comp (toLetters K))
    (g := (Algebra.TensorProduct.map (toLetters K) (toLetters K)).comp (chordsComul K 3))
      (HorizontalAlgebra.algHom_ext fun c => ?_) x
  obtain ⟨i, j, h, rfl⟩ := Chord.exists_eq_mk c
  change Associator.freeComul K (Fin 2) (toLetters K (HorizontalAlgebra.chord K i j h)) =
    Algebra.TensorProduct.map _ _ (chordsComul K 3 (HorizontalAlgebra.chord K i j h))
  rw [chordsComul_chord, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
    map_one, toLetters, HorizontalAlgebra.liftFamily_chord, threeStrandFamily]
  split_ifs
  · exact FreeAlgebra.lift_ι_apply _ _
  · exact FreeAlgebra.lift_ι_apply _ _
  · simp only [map_neg, map_add, Associator.freeComul, FreeAlgebra.lift_ι_apply,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel

end HorizontalAssociator

open HorizontalAssociator

variable {K : Type*} [Field K]

/-- **Group-like series of horizontal chords on three strands are series in `t¹²` and `t²³`.** If
all terms of a group-like series of chord diagrams on three strands are horizontal, and if it
becomes `1` when the second strand is deleted, it is the value `φ(t¹², t²³)` of a group-like series
`φ` in two letters. -/
theorem exists_isGroupLike_evalChords_eq {c : ℕ → HorizontalAlgebra K 3}
    (hc : ∀ d, c d ∈ HorizontalAlgebra.gradedPart K 3 d) {a : CompletedChordAlgebra K (Fin 3)}
    (hca : ∀ d, component (ChordAlgebra.degreePart K (Fin 3)) d a =
      HorizontalEmbedding.toChords K 3 (c d))
    (h0 : component (ChordAlgebra.degreePart K (Fin 3)) 0 a = 1)
    (ha : CompletedChordAlgebra.IsComulSquare K a)
    (h1 : CompletedChordAlgebra.delete K 1 a = 1) :
    ∃ φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)), Associator.IsGroupLike φ ∧
      CompletedChordAlgebra.evalChords K 1 φ = a := by
  have hΔ := chordsComul_eq_sum hca ha
  have hδ (d : ℕ) : HorizontalAlgebra.restrict K (Fin.succAbove (1 : Fin 3))
      Fin.succAbove_right_injective (c d) = if d = 0 then 1 else 0 := by
    refine HorizontalEmbedding.toChords_injective 2 ?_
    have h := congrArg (component (ChordAlgebra.degreePart K (Fin 2)) d) h1
    rw [CompletedChordAlgebra.delete, CompletedChordAlgebra.pull, component_map, hca,
      component_one] at h
    rw [toChords_restrict, h]
    split_ifs <;> simp
  obtain ⟨φ, hφ⟩ : ∃ φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2)), ∀ d,
      component (FreeAlgebra.gradedPart K (Fin 2)) d φ = toLetters K (c d) :=
    ⟨⟨PowerSeries.mk fun d => toLetters K (c d), fun d => by
      rw [PowerSeries.coeff_mk]
      exact toLetters_mem (hc d)⟩, fun d =>
        PowerSeries.coeff_mk d fun d => toLetters K (c d)⟩
  refine ⟨φ, ⟨?_, fun d => ?_⟩, GradedCompletion.ext fun d => ?_⟩
  · have h : c 0 = 1 := HorizontalEmbedding.toChords_injective 3
      ((hca 0).symm.trans (h0.trans (map_one (HorizontalEmbedding.toChords K 3)).symm))
    rw [hφ, h, map_one]
  · simp only [hφ]
    rw [freeComul_toLetters, hΔ, map_sum]
    rfl
  · rw [CompletedChordAlgebra.evalChords, component_map, hφ, hca]
    refine Eq.trans (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun y => ?_) :
      _ = (HorizontalEmbedding.toChords K 3).comp (ofLetters K)) (toLetters K (c d)))
        (congrArg (HorizontalEmbedding.toChords K 3) (ofLetters_toLetters hΔ hδ d))
    fin_cases y <;> simp [ofLetters, HorizontalEmbedding.toChords_chord]

end RefinedNotions
