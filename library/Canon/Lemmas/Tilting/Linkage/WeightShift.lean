/-
The weights of the root vectors of the product formula for the R-matrix of the restricted
quantum group.
-/
import Canon.Lemmas.QuantumGroup.RestrictedCommutingWord
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.RootSystem.LongestWordWeights
import Canon.Lemmas.Tilting.Linkage.BraidConjugateOne

/-!
# Weights of the root vectors

The root vectors of the product formula for the R-matrix are the conjugates
`T_{i₁} ⋯ T_{i_(r-1)} (E_{i_r}^(t))` of the divided powers of the generators by Lusztig's braid
elements along the initial segments of a word.  This file computes how they move the weight
spaces of a module of the restricted quantum group over a field.

* `QuantumGroup.RestrictedUq.weightMaps ρ φ`: the operators that send the vectors of every
  weight `x` to vectors of weight `φ x`.
* `braidElt_mem_weightMaps`, `braidElt_inv_mem_weightMaps`: the braid element of the index `i`
  and its inverse formula send the vectors of weight `x` to vectors of weight `s_i x`.
* `braidConjugate_mem_weightMaps`: conjugation along a word `w` turns an operator of weight `γ`
  into an operator of weight `w γ`.
* `braidConjugate_E_mem_weightMaps`, `braidConjugate_E_apply_mem_weightSpace`: the divided
  power `E_r^(t)` of the root vector of the `r`-th letter of a word raises the weights by
  `t β_r`, where `β_r` is the root `CartanDatum.wordRoot` of the letter.

No hypothesis is made on the module: the statements hold for every module over a field.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- A simple reflection of the weight lattice commutes with the multiples. -/
theorem simpleReflection_zsmul (i : I) (m : ℤ) (x : I → ℤ) :
    C.simpleReflection i (m • x) = m • C.simpleReflection i x := by
  funext j
  simp only [simpleReflection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The action of a word on the weight lattice commutes with the multiples. -/
theorem weightWord_zsmul (w : List I) (m : ℤ) (x : I → ℤ) :
    C.weightWord w (m • x) = m • C.weightWord w x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [weightWord_cons, weightWord_cons, ih, simpleReflection_zsmul]

/-- Reflecting, translating and reflecting again is the translation by the reflected weight. -/
theorem simpleReflection_simpleReflection_add (i : I) (y γ : I → ℤ) :
    C.simpleReflection i (C.simpleReflection i y + γ) = y + C.simpleReflection i γ := by
  funext j
  simp only [simpleReflection, simpleRoot, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, C.cartan_diag]
  ring

variable [Fintype I]

/-- The weight of the root of the `r`-th letter of a word: the simple root of the letter, moved
by the initial segment of the word. -/
theorem toWeight_wordRoot (w : List I) (r : Fin w.length) :
    C.toWeight (C.wordRoot w r) = C.weightWord (w.take r) (C.simpleRoot (w.get r)) := by
  classical
  rw [wordRoot, toWeight_wordProd, Finsupp.single_eq_pi_single, toWeight_single]

end CartanDatum

namespace RestrictedUq

section Field

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V)

/-- The operators of a module that send the vectors of every weight `x` to vectors of weight
`φ x`. -/
def weightMaps (φ : (I → ℤ) → I → ℤ) : Submodule k (Module.End k V) where
  carrier := {a | ∀ x, ∀ v ∈ weightSpace ρ x, a v ∈ weightSpace ρ (φ x)}
  add_mem' := fun ha hb x v hv => by
    rw [LinearMap.add_apply]
    exact Submodule.add_mem _ (ha x v hv) (hb x v hv)
  zero_mem' := fun x v _ => by
    rw [LinearMap.zero_apply]
    exact Submodule.zero_mem _
  smul_mem' := fun c a ha x v hv => by
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ c (ha x v hv)

variable {ρ}

/-- The product of two operators that move the weights by `φ` and by `ψ` moves them by the
composite. -/
theorem mul_mem_weightMaps {φ ψ χ : (I → ℤ) → I → ℤ} {a b : Module.End k V}
    (ha : a ∈ weightMaps ρ φ) (hb : b ∈ weightMaps ρ ψ) (h : ∀ x, φ (ψ x) = χ x) :
    a * b ∈ weightMaps ρ χ := fun x v hv => by
  rw [Module.End.mul_apply, ← h x]
  exact ha _ _ (hb x v hv)

/-- The divided power `E_i^(t)` raises the weights by `t α_i`. -/
theorem E_mem_weightMaps (i : I) (t : ℕ) :
    ρ (E (RootDatum.rootLattice C) k ζ i t) ∈
      weightMaps ρ fun x => x + (t : ℤ) • C.simpleRoot i := fun x v hv => by
  have h := E_apply_mem_weightSpace_add hv i t
  have hx : (x + (t : ℤ) • C.simpleRoot i) = fun l => x l + C.cartan l i * (t : ℤ) := by
    funext l
    simp only [CartanDatum.simpleRoot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change _ ∈ weightSpace ρ (x + (t : ℤ) • C.simpleRoot i)
  rw [hx]
  exact h

variable (ρ) in
/-- The sum of the weight projections with `i`-th coordinate `n` kills a vector of weight `x`,
or it fixes it and `x i = n`. -/
theorem coordProj_weightProj_apply_eq {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) (i : I)
    (n : ℤ) :
    coordProj (weightProj ρ) i n v = 0 ∨ x i = n ∧ coordProj (weightProj ρ) i n v = v := by
  classical
  by_cases hρ : IsTypeOne ρ
  · obtain ⟨p, hp⟩ := exists_coordProj_weightProj_apply ρ hρ i n
    rw [hp x v hv]
    split_ifs with h
    · exact Or.inr ⟨h.2, rfl⟩
    · exact Or.inl rfl
  · have h0 : ∀ μ, weightProj ρ μ = 0 := fun μ =>
      by_contra fun h => hρ (isTypeOne_of_weightProj_ne_zero ρ h)
    have hz : coordProj (weightProj ρ) i n = 0 := by
      simp [coordProj, h0]
    rw [hz]
    exact Or.inl rfl

/-- A term of the braid element of the index `i` sends the vectors of weight `x` to vectors of
weight `s_i x`. -/
theorem braidTerm_mem_weightMaps (i : I) (v : kˣ) (a b c : ℕ) :
    braidTerm v (fun n => ρ (E (RootDatum.rootLattice C) k ζ i n))
        (fun n => ρ (F (RootDatum.rootLattice C) k ζ i n)) (coordProj (weightProj ρ) i) a b c ∈
      weightMaps ρ (C.simpleReflection i) := fun x u hu => by
  rw [braidTerm, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply]
  refine Submodule.smul_mem _ _ ?_
  rcases coordProj_weightProj_apply_eq ρ hu i ((b : ℤ) - a - c) with h | ⟨hx, h⟩
  · rw [h, map_zero, map_zero, map_zero]
    exact Submodule.zero_mem _
  · rw [h]
    have h3 := E_apply_mem_weightSpace_add
      (F_apply_mem_weightSpace_sub (E_apply_mem_weightSpace_add hu i c) i b) i a
    have hw : C.simpleReflection i x = fun l =>
        x l + C.cartan l i * (c : ℤ) - C.cartan l i * (b : ℤ) + C.cartan l i * (a : ℤ) := by
      funext l
      simp only [CartanDatum.simpleReflection, CartanDatum.simpleRoot, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hx]
      ring
    rw [hw]
    exact h3

/-- A term of the inverse formula of the braid element of the index `i` sends the vectors of
weight `x` to vectors of weight `s_i x`. -/
theorem braidTerm_inv_mem_weightMaps (i : I) (v : kˣ) (a b c : ℕ) :
    braidTerm v (fun n => ρ (F (RootDatum.rootLattice C) k ζ i n))
        (fun n => ρ (E (RootDatum.rootLattice C) k ζ i n))
        (fun n => coordProj (weightProj ρ) i (-n)) a b c ∈
      weightMaps ρ (C.simpleReflection i) := fun x u hu => by
  rw [braidTerm, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
    Module.End.mul_apply]
  refine Submodule.smul_mem _ _ ?_
  rcases coordProj_weightProj_apply_eq ρ hu i (-((b : ℤ) - a - c)) with h | ⟨hx, h⟩
  · rw [h, map_zero, map_zero, map_zero]
    exact Submodule.zero_mem _
  · rw [h]
    have h3 := F_apply_mem_weightSpace_sub
      (E_apply_mem_weightSpace_add (F_apply_mem_weightSpace_sub hu i c) i b) i a
    have hw : C.simpleReflection i x = fun l =>
        x l - C.cartan l i * (c : ℤ) + C.cartan l i * (b : ℤ) - C.cartan l i * (a : ℤ) := by
      funext l
      simp only [CartanDatum.simpleReflection, CartanDatum.simpleRoot, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, hx]
      ring
    rw [hw]
    exact h3

/-- The braid element of the index `i` sends the vectors of weight `x` to vectors of weight
`s_i x`. -/
theorem braidElt_mem_weightMaps (i : I) (v : kˣ) :
    braidElt v (fun n => ρ (E (RootDatum.rootLattice C) k ζ i n))
        (fun n => ρ (F (RootDatum.rootLattice C) k ζ i n)) (coordProj (weightProj ρ) i) ∈
      weightMaps ρ (C.simpleReflection i) :=
  finsum_induction (fun a => a ∈ weightMaps ρ (C.simpleReflection i)) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) fun x => braidTerm_mem_weightMaps i v x.1 x.2.1 x.2.2

/-- The inverse formula of the braid element of the index `i` sends the vectors of weight `x`
to vectors of weight `s_i x`. -/
theorem braidElt_inv_mem_weightMaps (i : I) (v : kˣ) :
    braidElt v (fun n => ρ (F (RootDatum.rootLattice C) k ζ i n))
        (fun n => ρ (E (RootDatum.rootLattice C) k ζ i n))
        (fun n => coordProj (weightProj ρ) i (-n)) ∈
      weightMaps ρ (C.simpleReflection i) :=
  finsum_induction (fun a => a ∈ weightMaps ρ (C.simpleReflection i)) (Submodule.zero_mem _)
    (fun _ _ => Submodule.add_mem _) fun x => braidTerm_inv_mem_weightMaps i v x.1 x.2.1 x.2.2

end Field

section Word

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}

/-- Conjugation by the braid elements along a word `w` turns an operator that translates the
weights by `γ` into one that translates them by `w γ`. -/
theorem braidConjugate_mem_weightMaps (w : List I) {γ : I → ℤ} {x : Module.End k V}
    (hx : x ∈ weightMaps ρ fun y => y + γ) :
    braidConjugate C s ρ w x ∈ weightMaps ρ fun y => y + C.weightWord w γ := by
  induction w with
  | nil => exact hx
  | cons i w ih =>
    rw [braidConjugate_cons]
    refine mul_mem_weightMaps (mul_mem_weightMaps (braidElt_mem_weightMaps i _) ih fun _ => rfl)
      (braidElt_inv_mem_weightMaps i _) fun y => ?_
    rw [CartanDatum.weightWord_cons]
    exact C.simpleReflection_simpleReflection_add i y _

/-- The divided power `E_r^(t)` of the root vector of the `r`-th letter of a word raises the
weights by `t β_r`, where `β_r` is the root of the letter. -/
theorem braidConjugate_E_mem_weightMaps (w : List I) (r : Fin w.length) (t : ℕ) :
    braidConjugate C s ρ (w.take r)
        (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)) ∈
      weightMaps ρ fun y => y + (t : ℤ) • C.toWeight (C.wordRoot w r) := by
  have h := braidConjugate_mem_weightMaps (w.take r) (E_mem_weightMaps (ρ := ρ) (w.get r) t)
  rwa [CartanDatum.weightWord_zsmul, ← CartanDatum.toWeight_wordRoot] at h

/-- The divided power `E_r^(t)` of the root vector of the `r`-th letter of a word sends a vector
of weight `y` to a vector of weight `y + t β_r`. -/
theorem braidConjugate_E_apply_mem_weightSpace (w : List I) (r : Fin w.length) (t : ℕ)
    {y : I → ℤ} {u : V} (hu : u ∈ weightSpace ρ y) :
    braidConjugate C s ρ (w.take r)
        (ρ (E (RootDatum.rootLattice C) k (s ^ C.index) (w.get r) t)) u ∈
      weightSpace ρ (y + t • C.toWeight (C.wordRoot w r)) := by
  have h : _ ∈ weightSpace ρ (y + (t : ℤ) • C.toWeight (C.wordRoot w r)) :=
    braidConjugate_E_mem_weightMaps (ρ := ρ) w r t y u hu
  rwa [natCast_zsmul] at h

end Word

end RestrictedUq

end QuantumGroup
