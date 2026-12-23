/-
Planar isotopy holds in the exterior algebra model.
-/
import Canon.Lemmas.WebCategory.CKM.Model
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Isotopy moves in the model

* `Skein.CKM.modelOp_isotopyMove`: the two sides of an elementary move of planar isotopy have the
  same operator on the states of their source.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

/-- The cup and the cap of dual colours compensate each other on one strand. -/
theorem cupWeight_mul_capWeight_dual (c : (signature n).Colour) (T : Finset (Fin n)) :
    cupWeight v c T * capWeight v ((signature n).dual c) T = 1 := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [cupWeight, capWeight, signature]

/-- The cap and the cup of dual colours compensate each other on one strand. -/
theorem cupWeight_dual_mul_capWeight (c : (signature n).Colour) (T : Finset (Fin n)) :
    cupWeight v ((signature n).dual c) T * capWeight v c T = 1 := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [cupWeight, capWeight, signature]

/-- Turning one leg is weighted by the pivot. -/
theorem cupWeight_dual_mul_capWeight_dual (c : Label n × ℤˣ) (T : Finset (Fin n))
    (rest : List (Finset (Fin n))) :
    cupWeight v ((signature n).dual c) T * capWeight v ((signature n).dual c) T =
      ((v ^ (-turnExp [c] (T :: rest)) : Kˣ) : K) := by
  obtain ⟨k, e⟩ := c
  rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [cupWeight, capWeight, signature, turnExp]

/-- The pivot collected by turning one more leg. -/
theorem turnExp_take_succ (i : ℕ) : ∀ (cs : List (Label n × ℤˣ)) (s : List (Finset (Fin n))),
    cs.length = s.length → i < cs.length →
      turnExp (cs.take (i + 1)) s =
        turnExp (cs.take i) s + turnExp ((cs.drop i).take 1) (s.drop i) := by
  induction i with
  | zero => intro cs s _ _; simp [turnExp]
  | succ i ih =>
    intro cs s hl hi
    cases cs with
    | nil => simp at hi
    | cons c cs =>
      cases s with
      | nil => simp at hl
      | cons T s =>
        have := ih cs s (by simpa using hl) (by simpa using hi)
        simp only [turnExp, List.take_succ_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
          List.drop_succ_cons] at this ⊢
        omega

/-- The vector of a vertex lies on states whose pivots balance. -/
theorem baseVal_mem_balanced (x : VertexKind n) :
    baseVal v x ∈ Finsupp.supported K K
      {s | List.Forall₂ stateOk x.baseLegs s ∧ turnExp x.baseLegs s = 0} := by
  have hs : baseVal v x ∈ Finsupp.supported K K {s | List.Forall₂ stateOk x.baseLegs s} :=
    baseVal_mem v x
  suffices h0 : baseVal v x ∈ Finsupp.supported K K {s | turnExp x.baseLegs s = 0} by
    rw [Finsupp.mem_supported] at hs h0 ⊢
    exact fun s h => ⟨hs h, h0 h⟩
  have hU : ∀ {T U : Finset (Fin n)}, U ⊆ Tᶜ → pivotExp (T ∪ U) = pivotExp T + pivotExp U :=
    fun {T U} h => pivotExp_union (disjoint_compl_right.mono_right h)
  have hc : ∀ T : Finset (Fin n), pivotExp T + pivotExp Tᶜ = 0 := fun T => by
    rw [← pivotExp_union disjoint_compl_right, union_compl, pivotExp_univ]
  cases x <;> simp only [baseVal]
  case merge k l h =>
    refine sum_mem fun T _ => sum_mem fun U hU' => Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported _ _ ?_
    simp [turnExp, VertexKind.baseLegs, hU (mem_powersetCard.1 hU').1]
  case split k l h =>
    refine sum_mem fun T _ => sum_mem fun U hU' => Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported _ _ ?_
    simp [turnExp, VertexKind.baseLegs, hU (mem_powersetCard.1 hU').1]
  all_goals
    refine sum_mem fun T _ => Submodule.smul_mem _ _ ?_
    refine Finsupp.single_mem_supported _ _ ?_
    have := hc T
    simp [turnExp, VertexKind.baseLegs]
    omega

/-- Turning the first leg of a turned vertex gives the vertex turned once more. -/
theorem turnVal_turnVal (x : VertexKind n) (i : Fin x.arity) {c : Label n × ℤˣ}
    {t : List (Label n × ℤˣ)} (h : x.baseLegs.rotate i = c :: t) :
    turnVal v [c] 1 (turnVal v x.baseLegs i (baseVal v x)) =
      turnVal v x.baseLegs ((i + 1 : Fin x.arity) : ℕ) (baseVal v x) := by
  refine map_eq_of_forall_single ((turnVal v [c] 1).comp (turnVal v x.baseLegs i))
    (turnVal v x.baseLegs ((i + 1 : Fin x.arity) : ℕ)) (fun s hs => ?_) (baseVal_mem_balanced v x)
  obtain ⟨hs, h0⟩ := hs
  have hl := hs.length_eq
  have hi : (i : ℕ) < x.baseLegs.length := x.length_baseLegs.symm ▸ i.2
  have hc : (x.baseLegs.drop i).take 1 = [c] := by
    rw [List.rotate_eq_drop_append_take hi.le] at h
    rw [List.drop_eq_getElem_cons hi] at h ⊢
    simp only [List.cons_append, List.cons.injEq] at h
    simp [h.1]
  have hd : turnExp [c] (s.rotate i) = turnExp [c] (s.drop i) := by
    rw [List.rotate_eq_drop_append_take (hl ▸ hi.le), List.drop_eq_getElem_cons (hl ▸ hi)]
    rfl
  have hstep := turnExp_take_succ (i : ℕ) x.baseLegs s hl hi
  rw [hc, ← hd] at hstep
  simp only [LinearMap.comp_apply, turnVal, Finsupp.linearCombination_single, map_smul,
    smul_smul, List.take_succ_cons, List.take_zero, List.rotate_rotate]
  simp only [one_mul]
  rw [← Units.val_mul, ← zpow_add, ← neg_add, ← hstep, Fin.val_add, Fin.val_one',
    Nat.add_mod_mod]
  rcases Nat.lt_or_ge ((i : ℕ) + 1) x.arity with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
  · have he : (i : ℕ) + 1 = x.arity := by omega
    rw [he, Nat.mod_self, List.rotate_zero, List.take_zero,
      List.take_of_length_le x.length_baseLegs.le, h0,
      show s.rotate x.arity = s by
        rw [← x.length_baseLegs]; exact hl ▸ List.rotate_length s]
    simp [turnExp]

/-- The two sides of an elementary move of planar isotopy have the same operator. -/
theorem modelOp_isotopyMove {x y : List (signature n).Colour}
    {a b : List (signature n).Layer} (h : (signature n).IsotopyMove x y a b)
    {s : List (Finset (Fin n))} (hs : s ∈ (model n v).states x) :
    modelOp v (PlanarWebSignature.layerProd K a) (Finsupp.single s 1) =
      modelOp v (PlanarWebSignature.layerProd K b) (Finsupp.single s 1) := by
  cases h with
  | exchange l p m p' r =>
    have h := (model n v).stateOp_exch (act := fun _ _ => ()) (reg := fun _ => ()) (a := ())
      (y := l ++ p.cod ++ m ++ p'.cod ++ r)
      (ρ := FreeAlgebra.ι K (l, p, m ++ p'.dom ++ r) * FreeAlgebra.ι K (l ++ p.cod ++ m, p', r) -
        FreeAlgebra.ι K (l ++ p.dom ++ m, p', r) * FreeAlgebra.ι K (l, p, m ++ p'.cod ++ r))
      ⟨l, p, m, p', r, by simp [isDiag_cons_iff, isDiag_nil_iff],
        by simp [isDiag_cons_iff, isDiag_nil_iff], rfl⟩ hs
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
    simpa [PlanarWebSignature.layerProd, modelOp, model] using h
  | zigzagLeft c =>
    obtain ⟨U, rfl⟩ : ∃ U, s = [U] := List.length_eq_one_iff.1 ((model n v).length_eq hs)
    have hU : U.card = c.1.1 := by
      cases hs with
      | cons h _ => exact h
    simp only [PlanarWebSignature.layerProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    change modelOp v (PlanarWebSignature.layer K [] (.cup c) [c] *
      PlanarWebSignature.layer K [c] (.cap ((signature n).dual c)) []) _ = _
    rw [modelOp_mul, show ([U] : List (Finset (Fin n))) = [] ++ [] ++ [U] by simp,
      modelOp_layer v (l := []) (r := [c]) _ rfl rfl]
    simp only [pieceOp, map_sum, map_smul, embed_single]
    rw [sum_eq_single U]
    · rw [show [] ++ [U, U] ++ [U] = [U] ++ [U, U] ++ [] by simp,
        modelOp_layer v (l := [c]) (r := []) _ rfl rfl]
      simp [pieceOp, modelOp, stateOp_one, cupWeight_mul_capWeight_dual]
    · intro T _ hT
      rw [show [] ++ [T, T] ++ [U] = [T] ++ [T, U] ++ [] by simp,
        modelOp_layer v (l := [c]) (r := []) _ rfl rfl]
      simp [pieceOp, hT]
    · intro h
      exact absurd (mem_powersetCard.2 ⟨subset_univ U, hU⟩) h
  | zigzagRight c =>
    obtain ⟨U, rfl⟩ : ∃ U, s = [U] := List.length_eq_one_iff.1 ((model n v).length_eq hs)
    have hU : U.card = c.1.1 := by
      cases hs with
      | cons h _ => exact h
    simp only [PlanarWebSignature.layerProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    change modelOp v (PlanarWebSignature.layer K [c] (.cup ((signature n).dual c)) [] *
      PlanarWebSignature.layer K [] (.cap c) [c]) _ = _
    rw [modelOp_mul, show ([U] : List (Finset (Fin n))) = [U] ++ [] ++ [] by simp,
      modelOp_layer v (l := [c]) (r := []) _ rfl rfl]
    simp only [pieceOp, map_sum, map_smul, embed_single]
    rw [sum_eq_single U]
    · rw [show [U] ++ [U, U] ++ [] = [] ++ [U, U] ++ [U] by simp,
        modelOp_layer v (l := []) (r := [c]) _ rfl rfl]
      simp [pieceOp, modelOp, stateOp_one, cupWeight_dual_mul_capWeight]
    · intro T _ hT
      rw [show [U] ++ [T, T] ++ [] = [] ++ [U, T] ++ [T] by simp,
        modelOp_layer v (l := []) (r := [c]) _ rfl rfl]
      simp [pieceOp, Ne.symm hT]
    · intro h
      exact absurd (mem_powersetCard.2 ⟨subset_univ U, hU⟩) h
  | turn w c t hw =>
    obtain rfl : s = [] := List.length_eq_zero_iff.1 ((model n v).length_eq hs)
    obtain ⟨x, i⟩ := w
    simp only [PlanarWebSignature.layerProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    change modelOp v (PlanarWebSignature.layer K [] (.cup ((signature n).dual c)) [] *
      (PlanarWebSignature.layer K [(signature n).dual c] (.vertex (⟨x, i⟩ : Vertex n)) [c] *
        PlanarWebSignature.layer K [] (.cap ((signature n).dual c)) (t ++ [c]))) _ =
      modelOp v (PlanarWebSignature.layer K [] (.vertex (⟨x, i + 1⟩ : Vertex n)) []) _
    have hR : ∀ j : Fin x.arity,
        modelOp v (PlanarWebSignature.layer K [] (.vertex (⟨x, j⟩ : Vertex n)) [])
          (Finsupp.single [] 1) = turnVal v x.baseLegs j (baseVal v x) := by
      intro j
      rw [show ([] : List (Finset (Fin n))) = [] ++ [] ++ [] from rfl,
        modelOp_layer v (l := []) (r := []) _ rfl rfl]
      simp [pieceOp, embed]
      exact Finsupp.mapDomain_id
    rw [modelOp_mul, hR, show ([] : List (Finset (Fin n))) = [] ++ [] ++ [] from rfl,
      modelOp_layer v (l := []) (r := []) _ rfl rfl]
    simp only [pieceOp, map_sum, map_smul, embed_single]
    rw [← turnVal_turnVal v x i hw]
    set L := modelOp v
      (PlanarWebSignature.layer K [] (.cap ((signature n).dual c)) (t ++ [c])) with hL
    have hstep : ∀ T : Finset (Fin n),
        modelOp v (PlanarWebSignature.layer K [(signature n).dual c]
            (.vertex (⟨x, i⟩ : Vertex n)) [c] *
          PlanarWebSignature.layer K [] (.cap ((signature n).dual c)) (t ++ [c]))
            (Finsupp.single ([] ++ [T, T] ++ []) 1) =
          (L ∘ₗ embed K [T] [T]) (turnVal v x.baseLegs i (baseVal v x)) := by
      intro T
      rw [modelOp_mul, show [] ++ [T, T] ++ [] = [T] ++ [] ++ ([T] : List (Finset (Fin n))) by simp,
        modelOp_layer v (l := [_]) (r := [c]) _ rfl rfl]
      rfl
    simp only [hstep, ← LinearMap.smul_apply, ← LinearMap.sum_apply]
    refine map_eq_of_forall_single _ _ (fun s hs' => ?_)
      ((model n v).loc_mem (.vertex (⟨x, i⟩ : Vertex n)) [] List.Forall₂.nil)
    have hs'' : List.Forall₂ stateOk (c :: t) s := hw ▸ hs'
    obtain ⟨S, rest, hS, hrest, rfl⟩ := List.forall₂_cons_left_iff.1 hs''
    rw [LinearMap.sum_apply, sum_eq_single S]
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, embed_single, hL,
        show [S] ++ S :: rest ++ [S] = [] ++ [S, S] ++ (rest ++ [S]) by simp,
        modelOp_layer v (l := []) (r := t ++ [c]) _ rfl
          (by simp [← hrest.length_eq])]
      simp only [pieceOp, smul_smul, turnVal, Finsupp.linearCombination_single,
        List.rotate_cons_succ, List.rotate_zero]
      simp only [one_mul, if_true, map_smul, embed_single]
      erw [← cupWeight_dual_mul_capWeight_dual v c S rest]
      simp
    · intro T _ hT
      rw [LinearMap.smul_apply, LinearMap.comp_apply, embed_single, hL,
        show [T] ++ S :: rest ++ [T] = [] ++ [T, S] ++ (rest ++ [T]) by simp,
        modelOp_layer v (l := []) (r := t ++ [c]) _ rfl
          (by simp [← hrest.length_eq])]
      simp [pieceOp, hT]
    · intro h
      exact absurd (mem_powersetCard.2 ⟨subset_univ S, hS⟩) h

end Skein.CKM
