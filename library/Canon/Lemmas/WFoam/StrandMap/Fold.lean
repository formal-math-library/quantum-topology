import Canon.Lemmas.WFoam.StrandMap.Switch
import Canon.Lemmas.WFoam.Classify.CappedStrand
import Canon.Lemmas.WFoam.ShortArrowCentral
import Canon.Lemmas.WFoam.Structure.PlaceTrees
import Canon.Lemmas.WFoam.Translate.Vertex

/-!
# Two strands folded to one

An element of the algebra of one strand, drawn on one of several strands, commutes with
everything: its trees are short arrows and tangential derivations kill the wheels of one letter.
So the fold, which reverses the first of two strands and joins it to the second, is
multiplicative.

## Main results

* `WFoamB.StrandWords.commute_placeHom_one`: local diagrams on one strand are central.
* `WFoamB.ArrowAlgebra.fold`: the fold, an algebra homomorphism from two strands to one.
-/

namespace WFoamB

open Diagram

namespace StrandWords

attribute [local instance] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
/-- Lie polynomials in one letter are multiples of the letter. -/
theorem exists_eq_smul_ι_of_mem_liePolynomials_one {p : FreeAlgebra K (Fin 1)}
    (hp : p ∈ liePolynomials K 1) : ∃ c : K, p = c • FreeAlgebra.ι K 0 := by
  induction hp using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, by rw [one_smul, Subsingleton.elim i 0]⟩
  | zero => exact ⟨0, (zero_smul _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_smul _ _ _).symm⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r * a, smul_smul _ _ _⟩
  | lie x y _ _ _ _ =>
    refine ⟨0, ?_⟩
    rw [zero_smul, ← commute_iff_lie_eq.1 (commute_freeAlgebra_one x y)]

/-- A tangential derivation moves a wheel on one strand by a commutator. -/
theorem wheelMap_polyTupleDer_renameLetters (k : Fin n) (b : Fin n → FreeAlgebra K (Fin n))
    (q r : FreeAlgebra K (Fin 1)) :
    wheelMap K (KV.polyTupleDer b (renameLetters K ![k] q) * renameLetters K ![k] r) = 0 := by
  induction q using FreeAlgebra.induction generalizing r with
  | grade0 a =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
    have h : KV.polyTupleDer b (1 : FreeAlgebra K (Fin n)) = 0 := by
      simpa using KV.polyTupleDer_mul b (1 : FreeAlgebra K (Fin n)) 1
    simp [h]
  | grade1 i =>
    have e : renameLetters K ![k] (FreeAlgebra.ι K i) = FreeAlgebra.ι K k := by
      rw [renameLetters, FreeAlgebra.lift_ι_apply, Subsingleton.elim i 0]
      rfl
    rw [e, KV.polyTupleDer_ι, sub_mul, map_sub, mul_assoc, mul_assoc, wheelMap_mul_comm,
      mul_assoc, ← e, ← map_mul, ← map_mul, (commute_freeAlgebra_one r (FreeAlgebra.ι K i)).eq,
      sub_self]
  | mul p q hp hq =>
    rw [map_mul (renameLetters K ![k]), KV.polyTupleDer_mul, add_mul, map_add, mul_assoc,
      mul_assoc, ← map_mul (renameLetters K ![k]), hp,
      wheelMap_mul_comm (renameLetters K ![k] p), mul_assoc, ← map_mul (renameLetters K ![k]), hq,
      add_zero]
  | add p q hp hq => rw [map_add, map_add, add_mul, map_add, hp, hq, add_zero]

/-- The wheels on one strand commute with the connected classes. -/
theorem commute_wheelMap_renameLetters_connected (k : Fin n) (q : FreeAlgebra K (Fin 1))
    {R : Finset (Fin n)} {μ : Fin n → ℕ} {d : ℕ} {y : ArrowAlgebra K n}
    (hy : y ∈ connected K R μ d) : Commute (wheelMap K (renameLetters K ![k] q)) y := by
  obtain ⟨p, w, hp, -, rfl⟩ := exists_treeMap_add_wheelMap hy
  refine Commute.add_right (Commute.sum_right _ _ _ fun j _ => ?_)
    (commute_iff_lie_eq.2 (lie_wheelMap_wheelMap _ _))
  refine Commute.symm (commute_iff_lie_eq.2 ?_)
  have h := wheelMap_polyTupleDer_renameLetters k (Pi.single j (p j)) q 1
  rwa [map_one, mul_one, ← lie_treeMap_wheelMap (mem_lieColour (hp j).1 (hp j).2)] at h

/-- **Local diagrams are central**: an element of the algebra of one strand, drawn on any
strand, commutes with every element. -/
theorem commute_placeHom_one (k : Fin n) (x : ArrowAlgebra K 1) (y : ArrowAlgebra K n) :
    Commute (ArrowAlgebra.placeHom K ![k] (Function.injective_of_subsingleton _) x) y := by
  set φ := ArrowAlgebra.placeHom K ![k] (Function.injective_of_subsingleton _)
  -- a class whose factors commute with `b` commutes with `b`
  have hprod : ∀ {m d r : ℕ} {a : ArrowAlgebra K m}, a ∈ products K (∅ : Finset (Fin m)) 0 d r →
      ∀ {C : Submodule K (ArrowAlgebra K m)}, (1 : ArrowAlgebra K m) ∈ C →
        (∀ u v, u ∈ C → v ∈ C → u * v ∈ C) →
        (∀ f : Factor K m, f.2.2 ∈ connected K ∅ f.1 f.2.1 → f.2.2 ∈ C) → a ∈ C := by
    intro m d r a ha C h1 hm hf
    refine Submodule.span_le.2 ?_ ha
    rintro _ ⟨l, hl, -, rfl⟩
    refine List.prod_induction (fun z => z ∈ C) hm h1 fun z hz => ?_
    obtain ⟨f, hfl, rfl⟩ := List.mem_map.1 hz
    exact hf f (hl.1 f hfl)
  induction x using ArrowAlgebra.induction_of with
  | h0 => rw [map_zero]; exact Commute.zero_left y
  | hadd a b ha hb => rw [map_add]; exact ha.add_left hb
  | hof c D =>
    rw [map_smul]
    refine Commute.smul_left ?_ c
    let C : Submodule K (ArrowAlgebra K 1) :=
      { carrier := {a | Commute (φ a) y}
        add_mem' := fun {a b} ha hb => by
          change Commute _ y
          rw [map_add]
          exact Commute.add_left ha hb
        zero_mem' := by
          change Commute _ y
          rw [map_zero]
          exact Commute.zero_left y
        smul_mem' := fun r a ha => by
          change Commute _ y
          rw [map_smul]
          exact Commute.smul_left ha r }
    refine hprod (degreePart_le_products K _ (Submodule.subset_span ⟨D, rfl, rfl⟩)) (C := C)
      (by change Commute _ y; rw [map_one]; exact Commute.one_left y)
      (fun u v hu hv => by change Commute _ y; rw [map_mul]; exact Commute.mul_left hu hv)
      fun f hf => ?_
    obtain ⟨p, q, hp, -, e⟩ := exists_treeMap_add_wheelMap hf
    change Commute _ y
    rw [e, Fin.sum_univ_one, map_add]
    refine Commute.add_left ?_ ?_
    · obtain ⟨c, hc⟩ := exists_eq_smul_ι_of_mem_liePolynomials_one (hp 0).1
      rw [hc, map_smul, map_smul, placeHom_treeMap, renameLetters, FreeAlgebra.lift_ι_apply,
        treeMap_ι]
      exact (ArrowAlgebra.commute_of_arrow_self K k y).smul_left c
    · rw [placeHom_wheelMap]
      induction y using ArrowAlgebra.induction_of with
      | h0 => exact Commute.zero_right _
      | hadd a b ha hb => exact ha.add_right hb
      | hof r E =>
        refine Commute.smul_right ?_ r
        let C' : Submodule K (ArrowAlgebra K n) :=
          { carrier := {a | Commute (wheelMap K (renameLetters K ![k] q)) a}
            add_mem' := fun ha hb => Commute.add_right ha hb
            zero_mem' := Commute.zero_right _
            smul_mem' := fun r a ha => Commute.smul_right ha r }
        exact hprod (degreePart_le_products K _ (Submodule.subset_span ⟨E, rfl, rfl⟩)) (C := C')
          (Commute.one_right _) (fun u v hu hv => Commute.mul_right hu hv)
          fun g hg => commute_wheelMap_renameLetters_connected k q hg

end StrandWords

namespace ArrowAlgebra

variable {K : Type*} [Field K]

theorem isRewiring_foldRewire :
    IsRewiring (![[0, 1]] : Fin 1 → List (Fin 2)) := by unfold IsRewiring; decide

variable (K) in
/-- The fold as a linear map. -/
noncomputable def foldLin : ArrowAlgebra K 2 →ₗ[K] ArrowAlgebra K 1 :=
  reword K ![[0, 1]] isRewiring_foldRewire ∘ₗ switchStrands K ![true, false]

/-- Two pairs of strands side by side change places. -/
theorem placeHom_tensor_swap (x y : ArrowAlgebra K 2) :
    placeHom K ![2, 3, 0, 1] (by decide) (tensor K x y) = tensor K y x := by
  rw [tensor_apply, tensor_apply, map_mul, placeHom_placeHom, placeHom_placeHom,
    (commute_placeHom _ _ _ _ (by decide) x y).eq]
  rfl

theorem foldLin_one : foldLin K 1 = 1 := by
  have h : switchStrands K ![true, false] (1 : ArrowAlgebra K 2) = 1 := by
    rw [show (1 : ArrowAlgebra K 2) = of K (StrandDiagram.empty 2) from
      (map_one (ArrowAlgebra.mk K 2)).symm, switchStrands_of]
    have h0 : StrandDiagram.reverseOn ![true, false] (StrandDiagram.empty 2) =
        StrandDiagram.empty 2 :=
      Subtype.ext (by rw [StrandDiagram.reverseOn_val]; funext i; simp [StrandDiagram.empty])
    rw [h0, show StrandDiagram.endsOn ![true, false] (StrandDiagram.empty 2) = 0 by
      simp [StrandDiagram.endsOn, StrandDiagram.empty], pow_zero, one_smul]
  rw [foldLin, LinearMap.comp_apply, h, reword_one]

variable [CharZero K]

/-- **The fold is multiplicative.** -/
theorem foldLin_mul (x y : ArrowAlgebra K 2) :
    foldLin K (x * y) = foldLin K x * foldLin K y := by
  set x' := switchStrands K ![true, false] x
  set y' := switchStrands K ![true, false] y
  have h4 : IsRewiring (![[2, 0, 1, 3]] : Fin 1 → List (Fin (2 + 2))) := by
    unfold IsRewiring; decide
  have hl : foldLin K (x * y) = reword K ![[2, 0, 1, 3]] h4 (tensor K x' y') := by
    rw [foldLin, LinearMap.comp_apply, mul_eq_reword_tensor, switchStrands_reword
      (T := (![true, false, true, false] : Fin (2 + 2) → Bool)) _ (by decide), reword_reword',
      tensor_apply, switchStrands_mul_of_supported (P := fun i => i.1 < 2)
        (Q := fun i => 2 ≤ i.1) (fun i h h' => absurd h (not_lt.2 h')) _
        (placeHom_mem_supported _ (fun j => by simp [Fin.is_le]) _)
        (placeHom_mem_supported _ (fun j => by simp) _),
      switchStrands_placeHom, switchStrands_placeHom, ← tensor_apply]
    refine (reword_congr _ (g' := ![[2, 0, 1, 3]]) ?_ _).trans ?_
    · decide
    · rw [show (![true, false, true, false] : Fin (2 + 2) → Bool) ∘ Fin.castAdd 2 = ![true, false]
          by decide, show (![true, false, true, false] : Fin (2 + 2) → Bool) ∘ Fin.natAdd 2 =
          ![true, false] by decide]
  have hI : IsRewiring (![[0], [1]] : Fin 2 → List (Fin 2)) := by unfold IsRewiring; decide
  have hP : IsRewiring (![[0, 1], []] : Fin 2 → List (Fin 2)) := by unfold IsRewiring; decide
  have hy : reword K ![[0], [1]] hI y' = y' :=
    (reword_congr _ (by decide) y').trans (reword_id' y')
  have hx : placeHom K ![0] (Function.injective_of_subsingleton _) (foldLin K x) =
      reword K ![[0, 1], []] hP x' := by
    rw [foldLin, LinearMap.comp_apply, placeHom_apply, reword_reword']
    exact reword_congr _ (by decide) _
  -- the folded first factor slides to the start
  have e := congrArg (reword K ![[0, 1]] isRewiring_foldRewire)
    (StrandWords.commute_placeHom_one (0 : Fin 2) (foldLin K x) y').eq
  rw [hx, mul_eq_reword_tensor, mul_eq_reword_tensor] at e
  nth_rewrite 1 [← hy] at e
  nth_rewrite 2 [← hy] at e
  rw [← reword_tensor hP hI, ← reword_tensor hI hP, reword_reword', reword_reword',
    reword_reword', reword_reword', ← placeHom_tensor_swap x' y', placeHom_apply,
    reword_reword'] at e
  rw [hl, foldLin, LinearMap.comp_apply, LinearMap.comp_apply, mul_eq_reword_tensor,
    ← reword_tensor isRewiring_foldRewire isRewiring_foldRewire, reword_reword']
  refine ((reword_congr _ ?_ _).trans e.symm).trans (reword_congr _ ?_ _) <;> decide

variable (K) in
/-- **The fold**: reverse the first of two strands and join it to the second. -/
noncomputable def fold : ArrowAlgebra K 2 →ₐ[K] ArrowAlgebra K 1 :=
  AlgHom.ofLinearMap (foldLin K) foldLin_one foldLin_mul

end ArrowAlgebra

end WFoamB
