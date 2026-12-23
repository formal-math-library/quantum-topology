import Canon.Lemmas.WFoam.Structure.Spanning
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The coproduct of arrow diagrams on strands

The coproduct of `𝒜ˢʷ(↑ₙ)` sends a diagram to the sum, over the ways to split the set of its
arrows in two, of the tensor product of the two smaller diagrams. It respects TC, 4T and RI, as
a moved end that loses its partner has the same place on both sides of it, and it is
multiplicative. The trees and the wheels are primitive: a bracket of heads that is split
vanishes.

## Main results

* `WFoamB.StrandWords.comul`: the coproduct, as a map of algebras.
* `WFoamB.StrandWords.comul_cls`: its value on a class of words.
* `WFoamB.StrandWords.comul_of_mem_connected`: the connected classes are primitive.
-/

namespace WFoamB

open scoped TensorProduct

namespace StrandWords

variable {n : ℕ} {K : Type*} [Field K]

/-! ### Keeping some of the arrows -/

/-- The words with only the ends of the arrows selected by `P`. -/
def keep (P : ℕ → Bool) : Words n →* Words n where
  toFun w := fun i => FreeMonoid.ofList ((toLists w i).filter fun x => P (Sum.elim id id x))
  map_one' := funext fun _ => rfl
  map_mul' w w' := funext fun i => by
    change FreeMonoid.ofList ((toLists w i ++ toLists w' i).filter _) = _
    rw [List.filter_append, FreeMonoid.ofList_append]
    rfl

theorem toLists_keep (P : ℕ → Bool) (w : Words n) (i : Fin n) :
    toLists (keep P w) i = (toLists w i).filter fun x => P (Sum.elim id id x) := rfl

theorem letters_keep (P : ℕ → Bool) (w : Words n) :
    letters (keep P w) = (letters w).filter fun x => P (Sum.elim id id x) := by
  unfold letters ArrowWord.ends
  rw [List.filter_flatMap]
  exact List.flatMap_congr fun i _ => toLists_keep P w i

theorem keep_congr {P Q : ℕ → Bool} {w : Words n}
    (h : ∀ x ∈ letters w, P (Sum.elim id id x) = Q (Sum.elim id id x)) : keep P w = keep Q w := by
  funext i
  apply FreeMonoid.toList.injective
  exact List.filter_congr fun x hx => h x (mem_letters_of_mem hx)

theorem keep_eq_self {P : ℕ → Bool} {w : Words n}
    (h : ∀ x ∈ letters w, P (Sum.elim id id x) = true) : keep P w = w := by
  funext i
  apply FreeMonoid.toList.injective
  exact List.filter_eq_self.2 fun x hx => h x (mem_letters_of_mem hx)

theorem keep_eq_one {P : ℕ → Bool} {w : Words n}
    (h : ∀ x ∈ letters w, P (Sum.elim id id x) = false) : keep P w = 1 := by
  funext i
  apply FreeMonoid.toList.injective
  exact List.filter_eq_nil_iff.2 fun x hx => by simp [h x (mem_letters_of_mem hx)]

theorem keep_relabelHom (σ : ℕ → ℕ) (P : ℕ → Bool) (w : Words n) :
    keep P (relabelHom σ w) = relabelHom σ (keep (P ∘ σ) w) := by
  funext i
  apply FreeMonoid.toList.injective
  change (toLists (relabelHom σ w) i).filter _ = toLists (relabelHom σ (keep (P ∘ σ) w)) i
  rw [toLists_relabelHom, toLists_relabelHom]
  simp only [ArrowWord.rename, toLists_keep, List.filter_map]
  congr 1
  exact List.filter_congr fun x _ => by cases x <;> rfl

/-- An end whose arrow is not kept is dropped wherever it stands. -/
theorem keep_moveHom_of_not {P : ℕ → Bool} {m m' : Letter} (hm : P (Sum.elim id id m) = false)
    (below : Bool) (w : Words n) : keep P (moveHom m m' below w) = keep P w := by
  funext i
  apply FreeMonoid.toList.injective
  change ((toLists w i).flatMap (ArrowWord.move m m' below)).filter _ = (toLists w i).filter _
  induction toLists w i with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.filter_append, ih]
    unfold ArrowWord.move
    by_cases h1 : e = m
    · subst h1
      simp [hm]
    · by_cases h2 : e = m'
      · subst h2
        cases below <;> simp [h1, hm, List.filter_cons] <;> split_ifs <;> simp
      · simp [h1, h2, List.filter_cons]
        split_ifs <;> simp

/-- Keeping commutes with moving a kept end next to a kept end. -/
theorem keep_moveHom {P : ℕ → Bool} {m m' : Letter} (hm : P (Sum.elim id id m) = true)
    (hm' : P (Sum.elim id id m') = true) (below : Bool) (w : Words n) :
    keep P (moveHom m m' below w) = moveHom m m' below (keep P w) := by
  funext i
  apply FreeMonoid.toList.injective
  change ((toLists w i).flatMap (ArrowWord.move m m' below)).filter _ =
    ((toLists w i).filter _).flatMap (ArrowWord.move m m' below)
  induction toLists w i with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.filter_cons]
    unfold ArrowWord.move
    by_cases h1 : e = m
    · subst h1
      simp [hm]
    · by_cases h2 : e = m'
      · subst h2
        cases below <;> simp [h1, hm, hm']
      · simp [h1, h2, List.filter_cons]
        split_ifs <;> simp [h1, h2]

/-- When one of the two ends is dropped the side of the other does not matter. -/
theorem keep_moveHom_congr {P : ℕ → Bool} {m m' : Letter}
    (h : P (Sum.elim id id m) ≠ P (Sum.elim id id m')) (w : Words n) :
    keep P (moveHom m m' true w) = keep P (moveHom m m' false w) := by
  funext i
  apply FreeMonoid.toList.injective
  change ((toLists w i).flatMap (ArrowWord.move m m' true)).filter _ =
    ((toLists w i).flatMap (ArrowWord.move m m' false)).filter _
  rw [List.filter_flatMap, List.filter_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  unfold ArrowWord.move
  by_cases h1 : e = m
  · subst h1
    simp
  · by_cases h2 : e = m'
    · subst h2
      cases hm : P (Sum.elim id id m) <;> simp [hm] at h <;> simp [h1, h, hm]
    · simp [h1, h2]

/-- The arrows in a finite set. -/
abbrev inSet (T : Finset ℕ) : ℕ → Bool := fun a => decide (a ∈ T)

/-- The arrows outside a finite set. -/
abbrev outSet (T : Finset ℕ) : ℕ → Bool := fun a => decide (a ∉ T)

theorem letters_keep_endsOf {w : Words n} {S : Finset ℕ}
    (hw : (letters w : Multiset Letter) = endsOf S) {U : Finset ℕ} (hU : U ⊆ S) {P : ℕ → Bool}
    (hP : ∀ a ∈ S, (P a = true ↔ a ∈ U)) : (letters (keep P w) : Multiset Letter) = endsOf U := by
  have hn : ∀ T : Finset ℕ, (endsOf T).Nodup := fun T =>
    Multiset.nodup_add.2 ⟨T.nodup.map Sum.inl_injective, T.nodup.map Sum.inr_injective, by
      simp [Multiset.disjoint_left]⟩
  have hw' : (letters w).Nodup := Multiset.coe_nodup.1 (hw ▸ hn S)
  rw [letters_keep]
  refine (Multiset.Nodup.ext (Multiset.coe_nodup.2 (hw'.filter _)) (hn U)).2 fun x => ?_
  rw [Multiset.mem_coe, List.mem_filter, ← Multiset.mem_coe, hw, mem_endsOf, mem_endsOf]
  exact ⟨fun h => (hP _ h.1).1 h.2, fun h => ⟨hU h, (hP _ (hU h)).2 h⟩⟩

theorem letters_keep_inSet {w : Words n} {S T : Finset ℕ}
    (hw : (letters w : Multiset Letter) = endsOf S) (hT : T ⊆ S) :
    (letters (keep (inSet T) w) : Multiset Letter) = endsOf T :=
  letters_keep_endsOf hw hT fun a _ => by simp

theorem letters_keep_outSet {w : Words n} {S : Finset ℕ}
    (hw : (letters w : Multiset Letter) = endsOf S) (T : Finset ℕ) :
    (letters (keep (outSet T) w) : Multiset Letter) = endsOf (S \ T) :=
  letters_keep_endsOf hw Finset.sdiff_subset fun a ha => by simp [ha]

theorem endsOf_injective : Function.Injective endsOf := fun S T h => Finset.ext fun a => by
  rw [← show Sum.elim id id (Sum.inl a : Letter) = a from rfl, ← mem_endsOf, h, mem_endsOf]

theorem letters_relabelHom_endsOf {σ : ℕ → ℕ} {w : Words n} {S : Finset ℕ}
    (hσ : Set.InjOn σ S) (hw : (letters w : Multiset Letter) = endsOf S) :
    (letters (relabelHom σ w) : Multiset Letter) = endsOf (S.image σ) := by
  rw [letters_relabelHom, ← Multiset.map_coe, hw]
  unfold endsOf
  rw [Finset.image_val_of_injOn hσ, Multiset.map_add, Multiset.map_map, Multiset.map_map,
    Multiset.map_map, Multiset.map_map]
  rfl

theorem wordClass_relabelHom_of_complete {σ : ℕ → ℕ} {w : Words n} (hc : Complete w)
    (hc' : Complete (relabelHom σ w)) : wordClass K (relabelHom σ w) = wordClass K w := by
  have e : ArrowWord.rename (number (relabelHom σ w) ∘ σ) (toLists w) =
      ArrowWord.rename (number (relabelHom σ w)) (toLists (relabelHom σ w)) := by
    rw [toLists_relabelHom]
    funext i
    simp [ArrowWord.rename, List.map_map, Sum.map_comp_map]
  rw [wordClass_eq_of_rename K hc' (number (relabelHom σ w)) (isValid_number hc'),
    wordClass_eq_of_rename K hc (number (relabelHom σ w) ∘ σ) (by rw [e]; exact isValid_number hc'),
    e]

/-! ### The coproduct on words -/

variable (K) in
/-- A tuple of words split into the arrows of `T` and the others. -/
noncomputable def splitHom (T : Finset ℕ) : WordAlg K n →ₐ[K] WordAlg K n ⊗[K] WordAlg K n :=
  MonoidAlgebra.lift K (WordAlg K n ⊗[K] WordAlg K n) (Words n)
    { toFun := fun w => MonoidAlgebra.single (keep (inSet T) w) 1 ⊗ₜ[K]
        MonoidAlgebra.single (keep (outSet T) w) 1
      map_one' := by
        rw [map_one, map_one, Algebra.TensorProduct.one_def, MonoidAlgebra.one_def]
      map_mul' := fun w w' => by
        rw [map_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one] }

theorem splitHom_single (T : Finset ℕ) (w : Words n) :
    splitHom K T (MonoidAlgebra.single w 1) = MonoidAlgebra.single (keep (inSet T) w) 1 ⊗ₜ[K]
      MonoidAlgebra.single (keep (outSet T) w) 1 := by
  rw [splitHom, MonoidAlgebra.lift_single, one_smul]
  rfl

variable (K) in
/-- The sum over the splittings of the arrows of `S` of the tensor products of the classes. -/
noncomputable def comulWord (S : Finset ℕ) :
    WordAlg K n →ₗ[K] ArrowAlgebra K n ⊗[K] ArrowAlgebra K n :=
  ∑ T ∈ S.powerset, TensorProduct.map (cls K) (cls K) ∘ₗ (splitHom K T).toLinearMap

theorem comulWord_apply (S : Finset ℕ) (x : WordAlg K n) : comulWord K S x =
    ∑ T ∈ S.powerset, TensorProduct.map (cls K) (cls K) (splitHom K T x) := by
  simp [comulWord, LinearMap.sum_apply]

theorem comulWord_single (S : Finset ℕ) (w : Words n) :
    comulWord K S (MonoidAlgebra.single w 1) =
      ∑ T ∈ S.powerset, wordClass K (keep (inSet T) w) ⊗ₜ[K] wordClass K (keep (outSet T) w) := by
  rw [comulWord_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [splitHom_single, TensorProduct.map_tmul, cls_single, cls_single, one_smul, one_smul]

theorem comulWord_relabel {σ : ℕ → ℕ} {w : Words n} {S : Finset ℕ} (hσ : Set.InjOn σ S)
    (hw : (letters w : Multiset Letter) = endsOf S) :
    comulWord K (S.image σ) (MonoidAlgebra.single (relabelHom σ w) 1) =
      comulWord K S (MonoidAlgebra.single w 1) := by
  rw [comulWord_single, comulWord_single, Finset.powerset_image, Finset.sum_image]
  · refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    have hmem : ∀ x ∈ letters w, Sum.elim id id x ∈ S := fun x hx => by
      rwa [← Multiset.mem_coe, hw, mem_endsOf] at hx
    have hiff : ∀ a ∈ S, (σ a ∈ T.image σ ↔ a ∈ T) := fun a ha => by
      refine ⟨fun h => ?_, Finset.mem_image_of_mem σ⟩
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
      exact hσ (hT hb) ha e ▸ hb
    have e1 : keep (inSet (T.image σ) ∘ σ) w = keep (inSet T) w :=
      keep_congr fun x hx => decide_eq_decide.2 (hiff _ (hmem x hx))
    have e2 : keep (outSet (T.image σ) ∘ σ) w = keep (outSet T) w :=
      keep_congr fun x hx => decide_eq_decide.2 (not_congr (hiff _ (hmem x hx)))
    rw [keep_relabelHom, keep_relabelHom, e1, e2]
    have c1 := letters_keep_inSet hw hT
    have c2 := letters_keep_outSet hw T
    rw [wordClass_relabelHom_of_complete (complete_of_letters_eq c1)
        (complete_of_letters_eq (letters_relabelHom_endsOf (hσ.mono (by exact_mod_cast hT)) c1)),
      wordClass_relabelHom_of_complete (complete_of_letters_eq c2)
        (complete_of_letters_eq
          (letters_relabelHom_endsOf (hσ.mono (by exact_mod_cast Finset.sdiff_subset)) c2))]
  · intro T hT T' hT' e
    rw [Finset.mem_coe, Finset.mem_powerset] at hT hT'
    change T.image σ = T'.image σ at e
    refine Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩
    · obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e ▸ Finset.mem_image_of_mem σ ha)
      exact hσ (hT' hb) (hT ha) e' ▸ hb
    · obtain ⟨b, hb, e'⟩ := Finset.mem_image.1 (e.symm ▸ Finset.mem_image_of_mem σ ha)
      exact hσ (hT hb) (hT' ha) e' ▸ hb

/-! ### The coproduct of the algebra -/

variable (K) in
/-- The coproduct of a diagram. -/
noncomputable def comulDiagram (D : StrandDiagram n) : ArrowAlgebra K n ⊗[K] ArrowAlgebra K n :=
  comulWord K (Finset.range D.degree)
    (MonoidAlgebra.single (fun i => FreeMonoid.ofList (D.1 i)) 1)

theorem comulDiagram_reattach {D : StrandDiagram n} {m m' : Letter}
    (hm : Sum.elim id id m < D.degree) (hm' : Sum.elim id id m' < D.degree) (hne : m ≠ m')
    (below : Bool) :
    comulDiagram K (D.reattach m m' below) =
      comulWord K (Finset.range D.degree) (MonoidAlgebra.single
        (moveHom m m' below fun i => FreeMonoid.ofList (D.1 i)) 1) := by
  have h1 := (ArrowWord.IsValid.mem_ends D.2 m).2 hm
  have h2 := (ArrowWord.IsValid.mem_ends D.2 m').2 hm'
  have hd : (D.reattach m m' below).degree = D.degree := by
    unfold StrandDiagram.degree
    rw [StrandDiagram.reattach_val D h1 h2 hne]
    exact (ArrowWord.isValid_move D.2 h1 h2 hne below).1
  unfold comulDiagram
  rw [hd, StrandDiagram.reattach_val D h1 h2 hne]
  rfl

theorem respects_comulDiagram :
    ArrowAlgebra.Respects K (comulDiagram K : StrandDiagram n → _) := by
  have hc : ∀ (D : StrandDiagram n) (T : Finset ℕ), T ⊆ Finset.range D.degree →
      Complete (keep (inSet T) fun i => FreeMonoid.ofList (D.1 i)) ∧
        Complete (keep (outSet T) fun i => FreeMonoid.ofList (D.1 i)) := fun D T hT =>
    ⟨complete_of_letters_eq (letters_keep_inSet (letters_diagram D) hT),
      complete_of_letters_eq (letters_keep_outSet (letters_diagram D) T)⟩
  have hmem : ∀ (D : StrandDiagram n) (T : Finset ℕ) (x : Letter),
      T ⊆ Finset.range D.degree → Sum.elim id id x < D.degree →
      (Sum.elim id id x ∈ T → x ∈ letters (keep (inSet T) fun i => FreeMonoid.ofList (D.1 i))) ∧
      (Sum.elim id id x ∉ T →
        x ∈ letters (keep (outSet T) fun i => FreeMonoid.ofList (D.1 i))) := fun D T x hT hx =>
    ⟨fun h => by
      rw [← Multiset.mem_coe, letters_keep_inSet (letters_diagram D) hT, mem_endsOf]
      exact h,
    fun h => by
      rw [← Multiset.mem_coe, letters_keep_outSet (letters_diagram D) T, mem_endsOf]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hx, h⟩⟩
  refine ⟨fun D D' σ h => ?_, fun D a b ha hb hab => ?_, fun D a b ha hb hab => ?_,
    fun D a ha => ?_⟩
  · have hw : (fun i => FreeMonoid.ofList (D'.1 i)) =
        relabelHom σ fun i => FreeMonoid.ofList (D.1 i) := by
      funext i
      apply FreeMonoid.toList.injective
      change D'.1 i = toLists (relabelHom σ _) i
      rw [toLists_relabelHom, h]
      rfl
    have hl := letters_diagram D'
    rw [hw] at hl
    have hσ : Set.InjOn σ (Finset.range D.degree : Set ℕ) := by
      have hn := (complete_of_letters_eq hl).1
      rw [letters_relabelHom] at hn
      intro x hx y hy e
      rw [Finset.coe_range, Set.mem_Iio] at hx hy
      have hx' := (ArrowWord.IsValid.mem_ends D.2 (Sum.inl x)).2 hx
      have hy' := (ArrowWord.IsValid.mem_ends D.2 (Sum.inl y)).2 hy
      exact Sum.inl_injective (List.inj_on_of_nodup_map hn hx' hy' (congrArg Sum.inl e))
    unfold comulDiagram
    rw [hw, ← endsOf_injective
        (hl.symm.trans (letters_relabelHom_endsOf hσ (letters_diagram D))).symm,
      comulWord_relabel hσ (letters_diagram D)]
  · simp only [ArrowAlgebra.sumTerms, StrandDiagram.tcTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, one_smul, Int.cast_neg, neg_smul, add_zero,
      ← sub_eq_add_neg]
    rw [comulDiagram_reattach (m := Sum.inl a) (m' := Sum.inl b) ha hb (by simpa using hab),
      comulDiagram_reattach (m := Sum.inl a) (m' := Sum.inl b) ha hb (by simpa using hab),
      comulWord_single, comulWord_single, sub_eq_zero]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    by_cases h1 : a ∈ T <;> by_cases h2 : b ∈ T
    · simp only [keep_moveHom (P := inSet T) (m := Sum.inl a) (m' := Sum.inl b) (by simp [h1])
          (by simp [h2]),
        keep_moveHom_of_not (P := outSet T) (m := Sum.inl a) (by simp [h1])]
      congr 1
      exact wordClass_tc K (hc D T hT).1 hab ((hmem D T (Sum.inl a) hT ha).1 h1)
        ((hmem D T (Sum.inl b) hT hb).1 h2)
    · simp only [keep_moveHom_congr (P := inSet T) (m := Sum.inl a) (m' := Sum.inl b)
          (by simp [h1, h2]),
        keep_moveHom_of_not (P := outSet T) (m := Sum.inl a) (by simp [h1])]
    · simp only [keep_moveHom_congr (P := outSet T) (m := Sum.inl a) (m' := Sum.inl b)
          (by simp [h1, h2]),
        keep_moveHom_of_not (P := inSet T) (m := Sum.inl a) (by simp [h1])]
    · simp only [keep_moveHom_of_not (P := inSet T) (m := Sum.inl a) (by simp [h1]),
        keep_moveHom (P := outSet T) (m := Sum.inl a) (m' := Sum.inl b) (by simp [h1])
          (by simp [h2])]
      congr 1
      exact wordClass_tc K (hc D T hT).2 hab ((hmem D T (Sum.inl a) hT ha).2 h1)
        ((hmem D T (Sum.inl b) hT hb).2 h2)
  · simp only [ArrowAlgebra.sumTerms, StrandDiagram.fourTTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, one_smul, Int.cast_neg, neg_smul, add_zero]
    rw [comulDiagram_reattach (m := Sum.inr a) (m' := Sum.inl b) ha hb (by simp),
      comulDiagram_reattach (m := Sum.inr a) (m' := Sum.inl b) ha hb (by simp),
      comulDiagram_reattach (m := Sum.inr a) (m' := Sum.inr b) ha hb (by simpa using hab),
      comulDiagram_reattach (m := Sum.inr a) (m' := Sum.inr b) ha hb (by simpa using hab)]
    simp only [comulWord_single, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    by_cases h1 : a ∈ T <;> by_cases h2 : b ∈ T
    · simp only [keep_moveHom_of_not (P := outSet T) (m := Sum.inr a) (by simp [h1]),
        keep_moveHom (P := inSet T) (m := Sum.inr a) (m' := Sum.inl b) (by simp [h1])
          (by simp [h2]),
        keep_moveHom (P := inSet T) (m := Sum.inr a) (m' := Sum.inr b) (by simp [h1])
          (by simp [h2]), ← TensorProduct.neg_tmul, ← TensorProduct.add_tmul]
      have t := wordClass_fourT K (hc D T hT).1 hab ((hmem D T (Sum.inl a) hT ha).1 h1)
        ((hmem D T (Sum.inl b) hT hb).1 h2)
      convert TensorProduct.zero_tmul (ArrowAlgebra K n) _ using 2
      rw [← t]
      change _ = (wordClass K (moveHom _ _ _ _) - wordClass K (moveHom _ _ _ _)) +
        (wordClass K (moveHom _ _ _ _) - wordClass K (moveHom _ _ _ _))
      abel
    · simp only [keep_moveHom_congr (P := inSet T) (m := Sum.inr a) (m' := Sum.inl b)
          (by simp [h1, h2]),
        keep_moveHom_congr (P := inSet T) (m := Sum.inr a) (m' := Sum.inr b) (by simp [h1, h2]),
        keep_moveHom_of_not (P := outSet T) (m := Sum.inr a) (by simp [h1])]
      abel
    · simp only [keep_moveHom_congr (P := outSet T) (m := Sum.inr a) (m' := Sum.inl b)
          (by simp [h1, h2]),
        keep_moveHom_congr (P := outSet T) (m := Sum.inr a) (m' := Sum.inr b) (by simp [h1, h2]),
        keep_moveHom_of_not (P := inSet T) (m := Sum.inr a) (by simp [h1])]
      abel
    · simp only [keep_moveHom_of_not (P := inSet T) (m := Sum.inr a) (by simp [h1]),
        keep_moveHom (P := outSet T) (m := Sum.inr a) (m' := Sum.inl b) (by simp [h1])
          (by simp [h2]),
        keep_moveHom (P := outSet T) (m := Sum.inr a) (m' := Sum.inr b) (by simp [h1])
          (by simp [h2]), ← TensorProduct.tmul_neg, ← TensorProduct.tmul_add]
      have t := wordClass_fourT K (hc D T hT).2 hab ((hmem D T (Sum.inl a) hT ha).2 h1)
        ((hmem D T (Sum.inl b) hT hb).2 h2)
      convert TensorProduct.tmul_zero (ArrowAlgebra K n) _ using 2
      rw [← t]
      change _ = (wordClass K (moveHom _ _ _ _) - wordClass K (moveHom _ _ _ _)) +
        (wordClass K (moveHom _ _ _ _) - wordClass K (moveHom _ _ _ _))
      abel
  · simp only [ArrowAlgebra.sumTerms, StrandDiagram.riTerms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, one_smul, Int.cast_neg, neg_smul, add_zero,
      ← sub_eq_add_neg]
    rw [comulDiagram_reattach (m := Sum.inr a) (m' := Sum.inl a) ha ha (by simp),
      comulDiagram_reattach (m := Sum.inr a) (m' := Sum.inl a) ha ha (by simp),
      comulWord_single, comulWord_single, sub_eq_zero]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_powerset] at hT
    by_cases h1 : a ∈ T
    · simp only [keep_moveHom (P := inSet T) (m := Sum.inr a) (m' := Sum.inl a) (by simp [h1])
          (by simp [h1]),
        keep_moveHom_of_not (P := outSet T) (m := Sum.inr a) (by simp [h1])]
      congr 1
      exact wordClass_ri K (hc D T hT).1 ((hmem D T (Sum.inl a) hT ha).1 h1)
    · simp only [keep_moveHom_of_not (P := inSet T) (m := Sum.inr a) (by simp [h1]),
        keep_moveHom (P := outSet T) (m := Sum.inr a) (m' := Sum.inl a) (by simp [h1])
          (by simp [h1])]
      congr 1
      exact wordClass_ri K (hc D T hT).2 ((hmem D T (Sum.inl a) hT ha).2 h1)

/-- The coproduct, as a linear map. -/
noncomputable def comulLin (K : Type*) [Field K] (n : ℕ) :
    ArrowAlgebra K n →ₗ[K] ArrowAlgebra K n ⊗[K] ArrowAlgebra K n :=
  ArrowAlgebra.lift (comulDiagram K) respects_comulDiagram

theorem comulLin_cls {S : Finset ℕ} {x : WordAlg K n} (hx : x ∈ withLetters K (endsOf S)) :
    comulLin K n (cls K x) = comulWord K S x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ h => simp only [map_smul, h]
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hc := complete_of_letters_eq hw
    have hσ : Set.InjOn (number w) (S : Set ℕ) := fun a ha b _ e => by
      refine (List.idxOf_inj (mem_labels.2 ?_)).1 e
      rw [← Multiset.mem_coe, hw, mem_endsOf]
      exact ha
    rw [cls_single, one_smul, wordClass, if_pos hc, comulLin, ArrowAlgebra.lift_of, comulDiagram]
    have hw' : (fun i => FreeMonoid.ofList ((StrandDiagram.ofWord
        (ArrowWord.rename (number w) (toLists w))).1 i)) = relabelHom (number w) w := by
      funext i
      apply FreeMonoid.toList.injective
      change (StrandDiagram.ofWord _).1 i = toLists (relabelHom (number w) w) i
      rw [StrandDiagram.ofWord_val (isValid_number hc), toLists_relabelHom]
    have hd := letters_diagram (StrandDiagram.ofWord (ArrowWord.rename (number w) (toLists w)))
    rw [hw'] at hd
    rw [hw', ← endsOf_injective (hd.symm.trans (letters_relabelHom_endsOf hσ hw)).symm,
      comulWord_relabel hσ hw]

theorem comulWord_mul {S S' : Finset ℕ} (hd : Disjoint S S') {w w' : Words n}
    (hw : (letters w : Multiset Letter) = endsOf S)
    (hw' : (letters w' : Multiset Letter) = endsOf S') :
    comulWord K (S ∪ S') (MonoidAlgebra.single (w * w') 1) =
      comulWord K S (MonoidAlgebra.single w 1) * comulWord K S' (MonoidAlgebra.single w' 1) := by
  rw [comulWord_single, comulWord_single, comulWord_single, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hS : ∀ x ∈ letters w, Sum.elim id id x ∈ S := fun x hx => by
    rwa [← Multiset.mem_coe, hw, mem_endsOf] at hx
  have hS' : ∀ x ∈ letters w', Sum.elim id id x ∈ S' := fun x hx => by
    rwa [← Multiset.mem_coe, hw', mem_endsOf] at hx
  refine Finset.sum_bij' (fun T _ => (T ∩ S, T ∩ S')) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro T _
    simp
  · rintro ⟨T, T'⟩ h
    simp only [Finset.mem_product, Finset.mem_powerset] at h ⊢
    exact Finset.union_subset_union h.1 h.2
  · intro T hT
    rw [Finset.mem_powerset] at hT
    change T ∩ S ∪ T ∩ S' = T
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hT]
  · rintro ⟨T, T'⟩ h
    simp only [Finset.mem_product, Finset.mem_powerset] at h
    refine Prod.ext (Finset.ext fun a => ?_) (Finset.ext fun a => ?_) <;>
      simp only [Finset.mem_inter, Finset.mem_union]
    · exact ⟨fun ⟨h1, h2⟩ => h1.elim id fun h' =>
        absurd h2 (Finset.disjoint_right.1 hd (h.2 h')), fun h' => ⟨Or.inl h', h.1 h'⟩⟩
    · exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h' =>
        absurd (h.1 h') (Finset.disjoint_right.1 hd h2)) id, fun h' => ⟨Or.inr h', h.2 h'⟩⟩
  · intro T hT
    rw [Finset.mem_powerset] at hT
    rw [Algebra.TensorProduct.tmul_mul_tmul, map_mul, map_mul]
    have e1 : keep (inSet T) w = keep (inSet (T ∩ S)) w :=
      keep_congr fun x hx => decide_eq_decide.2 (by simp [hS x hx])
    have e2 : keep (inSet T) w' = keep (inSet (T ∩ S')) w' :=
      keep_congr fun x hx => decide_eq_decide.2 (by simp [hS' x hx])
    have e3 : keep (outSet T) w = keep (outSet (T ∩ S)) w :=
      keep_congr fun x hx => decide_eq_decide.2 (by simp [hS x hx])
    have e4 : keep (outSet T) w' = keep (outSet (T ∩ S')) w' :=
      keep_congr fun x hx => decide_eq_decide.2 (by simp [hS' x hx])
    have c1 := letters_keep_inSet hw (Finset.inter_subset_right : T ∩ S ⊆ S)
    have c2 := letters_keep_inSet hw' (Finset.inter_subset_right : T ∩ S' ⊆ S')
    have c3 := letters_keep_outSet hw (T ∩ S)
    have c4 := letters_keep_outSet hw' (T ∩ S')
    rw [e1, e2, e3, e4, wordClass_mul K (complete_of_letters_eq c1) (complete_of_letters_eq c2),
      wordClass_mul K (complete_of_letters_eq c3) (complete_of_letters_eq c4)]
    · intro a ha hb
      rw [← Multiset.mem_coe, c3, mem_endsOf] at ha
      rw [← Multiset.mem_coe, c4, mem_endsOf] at hb
      exact Finset.disjoint_left.1 hd (Finset.mem_sdiff.1 ha).1 (Finset.mem_sdiff.1 hb).1
    · intro a ha hb
      rw [← Multiset.mem_coe, c1, mem_endsOf] at ha
      rw [← Multiset.mem_coe, c2, mem_endsOf] at hb
      exact Finset.disjoint_left.1 hd (Finset.mem_inter.1 ha).2 (Finset.mem_inter.1 hb).2

theorem comulLin_one : comulLin K n 1 = 1 := by
  have h1 : MonoidAlgebra.single (1 : Words n) (1 : K) ∈ withLetters K (endsOf ∅) :=
    Submodule.subset_span ⟨1, by rw [letters_one]; rfl, rfl⟩
  rw [← wordClass_one (K := K) (n := n), ← one_smul K (wordClass K (1 : Words n)), ← cls_single,
    comulLin_cls h1, comulWord_single, Finset.powerset_empty, Finset.sum_singleton, map_one,
    map_one, wordClass_one, Algebra.TensorProduct.one_def]

theorem comulLin_mul (y z : ArrowAlgebra K n) :
    comulLin K n (y * z) = comulLin K n y * comulLin K n z := by
  induction y using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
  | hof c D =>
    induction z using ArrowAlgebra.induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hof e E =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul]
      congr 2
      have hD := letters_diagram D
      have hE : (letters (relabelHom (· + D.degree) fun i => FreeMonoid.ofList (E.1 i)) :
          Multiset Letter) = endsOf ((Finset.range E.degree).image (· + D.degree)) :=
        letters_relabelHom_endsOf (fun a _ b _ h => Nat.add_right_cancel h) (letters_diagram E)
      set wE := relabelHom (· + D.degree) fun i => FreeMonoid.ofList (E.1 i)
      have hd : Disjoint (Finset.range D.degree)
          ((Finset.range E.degree).image (· + D.degree)) :=
        Finset.disjoint_left.2 fun a ha hb => by
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hb
          rw [Finset.mem_range] at ha
          omega
      have eD : ArrowAlgebra.of K D =
          cls K (MonoidAlgebra.single (fun i => FreeMonoid.ofList (D.1 i)) 1) := by
        rw [cls_single, one_smul, wordClass_diagram]
      have eE : ArrowAlgebra.of K E = cls K (MonoidAlgebra.single wE 1) := by
        rw [cls_single, one_smul, wordClass_relabelHom fun a b h => Nat.add_right_cancel h,
          wordClass_diagram]
      have mD : MonoidAlgebra.single (fun i => FreeMonoid.ofList (D.1 i)) (1 : K) ∈
          withLetters K (endsOf (Finset.range D.degree)) := Submodule.subset_span ⟨_, hD, rfl⟩
      have mE : MonoidAlgebra.single wE (1 : K) ∈
          withLetters K (endsOf ((Finset.range E.degree).image (· + D.degree))) :=
        Submodule.subset_span ⟨_, hE, rfl⟩
      have hS : endsOf (Finset.range D.degree ∪ (Finset.range E.degree).image (· + D.degree)) =
          endsOf (Finset.range D.degree) +
            endsOf ((Finset.range E.degree).image (· + D.degree)) := by
        unfold endsOf
        rw [← Finset.disjUnion_eq_union _ _ hd, Finset.disjUnion_val, Multiset.map_add,
          Multiset.map_add]
        abel
      rw [eD, eE, ← cls_mul hd mD mE, comulLin_cls (hS ▸ mul_mem_withLetters mD mE),
        comulLin_cls mD, comulLin_cls mE, MonoidAlgebra.single_mul_single, mul_one,
        comulWord_mul hd hD hE]

/-- The coproduct of the algebra of arrow diagrams on `n` strands. -/
noncomputable def comul (K : Type*) [Field K] (n : ℕ) :
    ArrowAlgebra K n →ₐ[K] ArrowAlgebra K n ⊗[K] ArrowAlgebra K n :=
  AlgHom.ofLinearMap (comulLin K n) comulLin_one comulLin_mul

theorem comul_of (D : StrandDiagram n) :
    comul K n (ArrowAlgebra.of K D) = ∑ T ∈ (Finset.range D.degree).powerset,
      wordClass K (keep (inSet T) fun i => FreeMonoid.ofList (D.1 i)) ⊗ₜ[K]
        wordClass K (keep (outSet T) fun i => FreeMonoid.ofList (D.1 i)) := by
  rw [comul, AlgHom.ofLinearMap_apply, comulLin, ArrowAlgebra.lift_of, comulDiagram,
    comulWord_single]

/-- The coproduct of a class of words. -/
theorem comul_cls {S : Finset ℕ} {x : WordAlg K n} (hx : x ∈ withLetters K (endsOf S)) :
    comul K n (cls K x) = comulWord K S x :=
  comulLin_cls hx

/-! ### Trees and wheels are primitive -/

theorem LieOn.eq_zero_of_empty {X : HeadAlg K} {S : Finset ℕ} (hX : LieOn S X) (hS : S = ∅) :
    X = 0 := by
  induction hX with
  | gen a => exact absurd hS (Finset.singleton_ne_empty a)
  | br _ _ _ ihX ihY =>
    rw [Finset.union_eq_empty] at hS
    rw [StrandWords.br, ihX hS.1, zero_mul, mul_zero, sub_zero]
  | zero S => rfl
  | add _ _ hX hY => rw [hX hS, hY hS, add_zero]
  | smul c _ h => rw [h hS, smul_zero]

theorem splitHom_tail (T : Finset ℕ) (i : Fin n) (a : ℕ) :
    splitHom K T (tail K i a) =
      if a ∈ T then tail K i a ⊗ₜ[K] (1 : WordAlg K n) else 1 ⊗ₜ[K] tail K i a := by
  unfold tail
  rw [splitHom_single, MonoidAlgebra.one_def]
  split_ifs with h
  · rw [keep_eq_self (P := inSet T) (by simp [letters_point, h]),
      keep_eq_one (P := outSet T) (by simp [letters_point, h])]
  · rw [keep_eq_one (P := inSet T) (by simp [letters_point, h]),
      keep_eq_self (P := outSet T) (by simp [letters_point, h])]

theorem splitHom_head (T : Finset ℕ) (i : Fin n) (a : ℕ) :
    splitHom K T (head K i a) =
      if a ∈ T then head K i a ⊗ₜ[K] (1 : WordAlg K n) else 1 ⊗ₜ[K] head K i a := by
  unfold head
  rw [splitHom_single, MonoidAlgebra.one_def]
  split_ifs with h
  · rw [keep_eq_self (P := inSet T) (by simp [letters_point, h]),
      keep_eq_one (P := outSet T) (by simp [letters_point, h])]
  · rw [keep_eq_one (P := inSet T) (by simp [letters_point, h]),
      keep_eq_self (P := outSet T) (by simp [letters_point, h])]

/-- A bracket of heads is kept whole on one side, or it vanishes. -/
theorem splitHom_heads {S : Finset ℕ} {X : HeadAlg K} (hX : LieOn S X) (T : Finset ℕ)
    (i : Fin n) :
    (S ⊆ T → splitHom K T (heads K i X) = heads K i X ⊗ₜ[K] (1 : WordAlg K n)) ∧
    (Disjoint S T → splitHom K T (heads K i X) = (1 : WordAlg K n) ⊗ₜ[K] heads K i X) ∧
    (¬S ⊆ T → ¬Disjoint S T → splitHom K T (heads K i X) = 0) := by
  induction hX with
  | gen a =>
    rw [heads_gen, splitHom_head]
    refine ⟨fun h => if_pos (Finset.singleton_subset_iff.1 h),
      fun h => if_neg (Finset.disjoint_singleton_left.1 h), fun h h' => ?_⟩
    exact absurd (Finset.disjoint_singleton_left.2 fun ha => h (Finset.singleton_subset_iff.2 ha))
      h'
  | zero S => simp
  | add _ _ hX hY =>
    simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
    exact ⟨fun h => by rw [hX.1 h, hY.1 h], fun h => by rw [hX.2.1 h, hY.2.1 h],
      fun h h' => by rw [hX.2.2 h h', hY.2.2 h h', add_zero]⟩
  | smul c _ hX =>
    simp only [map_smul]
    exact ⟨fun h => by rw [hX.1 h, TensorProduct.smul_tmul'],
      fun h => by rw [hX.2.1 h, TensorProduct.tmul_smul],
      fun h h' => by rw [hX.2.2 h h', smul_zero]⟩
  | @br S S' X Y hd _ _ hX hY =>
    simp only [map_br]
    refine ⟨fun h => ?_, fun h => ?_, fun h h' => ?_⟩
    · rw [hX.1 (Finset.union_subset_left h), hY.1 (Finset.union_subset_right h)]
      simp only [br, TensorProduct.sub_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    · rw [Finset.disjoint_union_left] at h
      rw [hX.2.1 h.1, hY.2.1 h.2]
      simp only [br, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    · by_cases a1 : S ⊆ T
      · by_cases b2 : Disjoint S' T
        · rw [hX.1 a1, hY.2.1 b2]
          simp [br]
        · rw [hY.2.2 (fun a2 => h (Finset.union_subset a1 a2)) b2]
          simp [br]
      · by_cases b1 : Disjoint S T
        · by_cases a2 : S' ⊆ T
          · rw [hX.2.1 b1, hY.1 a2]
            simp [br]
          · rw [hY.2.2 a2 fun b2 => h' (Finset.disjoint_union_left.2 ⟨b1, b2⟩)]
            simp [br]
        · rw [hX.2.2 a1 b1]
          simp [br]

theorem splitHom_tailProd_of_mem (T : Finset ℕ) (c : ℕ → Fin n) {l : List ℕ}
    (h : ∀ a ∈ l, a ∈ T) :
    splitHom K T (tailProd K c l) = tailProd K c l ⊗ₜ[K] (1 : WordAlg K n) := by
  induction l with
  | nil => rw [tailProd_nil, map_one, Algebra.TensorProduct.one_def]
  | cons a l ih =>
    rw [tailProd_cons, map_mul, splitHom_tail, if_pos (h a (List.mem_cons_self ..)),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem splitHom_tailProd_of_notMem (T : Finset ℕ) (c : ℕ → Fin n) {l : List ℕ}
    (h : ∀ a ∈ l, a ∉ T) :
    splitHom K T (tailProd K c l) = (1 : WordAlg K n) ⊗ₜ[K] tailProd K c l := by
  induction l with
  | nil => rw [tailProd_nil, map_one, Algebra.TensorProduct.one_def]
  | cons a l ih =>
    rw [tailProd_cons, map_mul, splitHom_tail, if_neg (h a (List.mem_cons_self ..)),
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem splitHom_connectedReps {R : Finset (Fin n)} {μ : Fin n → ℕ} {S : Finset ℕ}
    {x : WordAlg K n} (hx : x ∈ connectedReps K R μ S) (T : Finset ℕ) (hT : T ⊆ S) :
    (T = S → splitHom K T x = x ⊗ₜ[K] (1 : WordAlg K n)) ∧
    (T = ∅ → splitHom K T x = (1 : WordAlg K n) ⊗ₜ[K] x) ∧
    (T ≠ S → T ≠ ∅ → splitHom K T x = 0) := by
  have hsub : T ≠ S → ¬S ⊆ T := fun h h' => h (Finset.Subset.antisymm hT h')
  have hdis : T ≠ ∅ → ¬Disjoint S T := fun h h' => h (disjoint_self.1 (h'.mono_left hT))
  rcases hx with ⟨c, j, X, ⟨hX, -⟩, rfl⟩ | ⟨c, a, X, ha, ⟨hX, -⟩, rfl⟩
  · refine ⟨?_, ?_, fun h h' => ?_⟩
    · rintro rfl
      rw [treeRep, map_mul, splitHom_tailProd_of_mem _ c fun a ha => Finset.mem_toList.1 ha,
        (splitHom_heads hX _ j).1 subset_rfl, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    · rintro rfl
      rw [treeRep, map_mul, splitHom_tailProd_of_notMem _ c fun a _ => Finset.notMem_empty a,
        (splitHom_heads hX _ j).2.1 (Finset.disjoint_empty_right _),
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    · rw [treeRep, map_mul, (splitHom_heads hX _ j).2.2 (hsub h) (hdis h'), mul_zero]
  · refine ⟨?_, ?_, fun h h' => ?_⟩
    · rintro rfl
      rw [wheelRep, map_mul, map_br, splitHom_tailProd_of_mem _ c
          fun b hb => Finset.mem_of_mem_erase (Finset.mem_toList.1 hb),
        (splitHom_heads hX _ (c a)).1 subset_rfl, splitHom_tail, if_pos ha]
      simp only [br, mul_sub, TensorProduct.sub_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
    · rintro rfl
      rw [wheelRep, map_mul, map_br,
        splitHom_tailProd_of_notMem _ c fun b _ => Finset.notMem_empty b,
        (splitHom_heads hX _ (c a)).2.1 (Finset.disjoint_empty_right _), splitHom_tail,
        if_neg (Finset.notMem_empty a)]
      simp only [br, mul_sub, TensorProduct.tmul_sub, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one]
    · rw [wheelRep, map_mul, map_br, (splitHom_heads hX _ (c a)).2.2 (hsub h) (hdis h'), br,
        zero_mul, mul_zero, sub_zero, mul_zero]

/-- The connected classes are primitive. -/
theorem comul_of_mem_connected {R : Finset (Fin n)} {μ : Fin n → ℕ} {d : ℕ}
    {y : ArrowAlgebra K n} (hy : y ∈ connected K R μ d) :
    comul K n y = y ⊗ₜ[K] 1 + 1 ⊗ₜ[K] y := by
  induction hy using Submodule.span_induction with
  | zero => simp
  | add y y' _ _ h h' =>
    rw [map_add, h, h', TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  | smul c y _ h => rw [map_smul, h, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  | mem y hy =>
    obtain ⟨S, x, -, hx, rfl⟩ := hy
    obtain rfl | hS := S.eq_empty_or_nonempty
    · rcases hx with ⟨c, j, X, ⟨hX, -⟩, rfl⟩ | ⟨c, a, X, ha, -, rfl⟩
      · simp [treeRep, hX.eq_zero_of_empty rfl]
      · exact absurd ha (Finset.notMem_empty a)
    have h1 : cls K (1 : WordAlg K n) = 1 := by
      rw [MonoidAlgebra.one_def, cls_single, one_smul, wordClass_one]
    rw [comul_cls (mem_withLetters_of_mem_connectedReps hx), comulWord_apply,
      Finset.sum_eq_add_of_mem S ∅ (by simp) (by simp) hS.ne_empty
        (fun T hT h => by
          rw [(splitHom_connectedReps hx T (Finset.mem_powerset.1 hT)).2.2 h.1 h.2, map_zero]),
      (splitHom_connectedReps hx S subset_rfl).1 rfl,
      (splitHom_connectedReps hx ∅ (Finset.empty_subset S)).2.1 rfl, TensorProduct.map_tmul,
      TensorProduct.map_tmul, h1]

end StrandWords

end WFoamB
