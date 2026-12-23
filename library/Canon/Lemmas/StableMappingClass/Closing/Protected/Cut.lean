/-
The subgroup of the surface cut along protected handles.
-/
import Canon.Lemmas.StableMappingClass.Closing.Protected.Deriv
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Cutting along protected handles

In the free group of a surface of genus `k + h` with the first `k` handles protected, write
`Q j = a (j + 1) ⋯ a (k - 1)`, `c j = b j (a j)⁻¹ (b j)⁻¹`.  The handles from `k` on and the
conjugates `(Q j)⁻¹ c j (Q j)` generate the group of the cut surface; with the elements
`(Q j)⁻¹ b j (Q j)` they form a basis.  Automorphisms fixing the relator and the protected `a j`
preserve this subgroup, since it is the common kernel of the derivations of the protected handles.

## Main results

* `StableMappingClass.Closing.bijective_cutFullHom`: the basis.
* `StableMappingClass.Closing.mem_range_cutHom`: the subgroup as a common kernel.
* `StableMappingClass.Closing.map_cutHom_mem_range`: it is preserved.
* `StableMappingClass.Closing.surfaceRelator_eq_cutWord`: the relator in the new basis.
-/

open MonoidAlgebra Surface Surface.Johnson
open StableMappingClass.Boundaries
open StableMappingClass.FreeModel (handlePrefix)

noncomputable section

namespace StableMappingClass.Closing

variable (h k : ℕ)

/-- The free group of the cut surface: `h` handles and `k` holes besides the marked one. -/
abbrev CutGroup : Type := FreeGroup ((Fin h ⊕ Fin h) ⊕ Fin k)

/-- The free group of the surface of genus `k + h`. -/
abbrev WholeGroup : Type := FreeGroup (Fin (k + h) ⊕ Fin (k + h))

variable {k}

/-- The product of the protected `a j` with `m ≤ j`. -/
def sufA (m : ℕ) : WholeGroup h k :=
  ((List.ofFn fun j : Fin k =>
    (genA (Fin.castAdd h j) : WholeGroup h k)).drop m).prod

/-- Splitting off the first factor. -/
theorem sufA_eq_genA_mul (j : Fin k) :
    sufA h (k := k) j.1 = genA (Fin.castAdd h j) * sufA h (j.1 + 1) := by
  rw [sufA, List.drop_eq_getElem_cons (by simp), List.prod_cons, List.getElem_ofFn]
  rfl

/-- From `k` on the product is empty. -/
theorem sufA_of_le {m : ℕ} (hm : k ≤ m) : sufA h (k := k) m = 1 := by
  rw [sufA, List.drop_eq_nil_iff.2 (by simpa using hm), List.prod_nil]

/-- The loop round the hole `j` of the cut surface. -/
def holeLoop (j : Fin k) : WholeGroup h k :=
  (sufA h (j.1 + 1))⁻¹ *
    (genB (Fin.castAdd h j) * (genA (Fin.castAdd h j))⁻¹ * (genB (Fin.castAdd h j))⁻¹) *
      sufA h (j.1 + 1)

/-- The loop crossing the cut `j`. -/
def crossLoop (j : Fin k) : WholeGroup h k :=
  (sufA h (j.1 + 1))⁻¹ * genB (Fin.castAdd h j) * sufA h (j.1 + 1)

/-- The generators of the cut surface inside the whole one. -/
def cutGen : (Fin h ⊕ Fin h) ⊕ Fin k → WholeGroup h k :=
  Sum.elim (Sum.elim (fun i => genA (Fin.natAdd k i)) fun i => genB (Fin.natAdd k i)) (holeLoop h)

/-- The inclusion of the group of the cut surface. -/
def cutHom : CutGroup h k →* WholeGroup h k := FreeGroup.lift (cutGen h)

/-- The inclusion on generators. -/
@[simp]
theorem cutHom_of (x : (Fin h ⊕ Fin h) ⊕ Fin k) : cutHom h (FreeGroup.of x) = cutGen h x :=
  FreeGroup.lift_apply_of

variable (k) in
/-- The map of the basis made of the cut surface and the crossing loops. -/
def cutFullHom : FreeGroup (((Fin h ⊕ Fin h) ⊕ Fin k) ⊕ Fin k) →* WholeGroup h k :=
  FreeGroup.lift (Sum.elim (cutGen h) (crossLoop h))

/-- The map of the basis extends the inclusion. -/
theorem cutFullHom_map (x : CutGroup h k) :
    cutFullHom h k (FreeGroup.map Sum.inl x) = cutHom h x := by
  have e : (cutFullHom h k).comp (FreeGroup.map Sum.inl) = cutHom h :=
    FreeGroup.ext_hom _ _ fun y => by simp [cutFullHom]
  exact DFunLike.congr_fun e x

/-- The generators of the cut surface and the crossing loops generate the whole group. -/
theorem closure_cutGen_crossLoop :
    Subgroup.closure (Set.range (cutGen h) ∪ Set.range (crossLoop h (k := k))) = ⊤ := by
  set H := Subgroup.closure (Set.range (cutGen h) ∪ Set.range (crossLoop h (k := k)))
  have hg : ∀ x, cutGen h x ∈ H := fun x => Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)
  have hc : ∀ j, crossLoop h j ∈ H := fun j => Subgroup.subset_closure (Or.inr ⟨j, rfl⟩)
  have hstep : ∀ j : Fin k, sufA h (j.1 + 1) ∈ H →
      (genA (Fin.castAdd h j) : WholeGroup h k) ∈ H ∧
        (genB (Fin.castAdd h j) : WholeGroup h k) ∈ H := by
    intro j hQ
    have hb : (genB (Fin.castAdd h j) : WholeGroup h k) ∈ H := by
      have := H.mul_mem (H.mul_mem hQ (hc j)) (H.inv_mem hQ)
      simpa [crossLoop, mul_assoc] using this
    refine ⟨?_, hb⟩
    have := H.inv_mem (H.mul_mem (H.mul_mem (H.inv_mem hb)
      (H.mul_mem (H.mul_mem hQ (hg (Sum.inr j))) (H.inv_mem hQ))) hb)
    simpa [cutGen, holeLoop, mul_assoc] using this
  have hsuf : ∀ d m : ℕ, k ≤ m + d → sufA h (k := k) m ∈ H := by
    intro d
    induction d with
    | zero => intro m hm; rw [sufA_of_le h (by omega : k ≤ m)]; exact H.one_mem
    | succ d ih =>
      intro m hm
      by_cases hmk : k ≤ m
      · rw [sufA_of_le h hmk]; exact H.one_mem
      · have hQ := ih (m + 1) (by omega)
        rw [show m = (⟨m, by omega⟩ : Fin k).1 from rfl, sufA_eq_genA_mul]
        exact H.mul_mem (hstep ⟨m, by omega⟩ hQ).1 hQ
  rw [eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨x | x, rfl⟩
  · induction x using Fin.addCases with
    | left j => exact (hstep j (hsuf k _ (by omega))).1
    | right j => exact hg (Sum.inl (Sum.inl j))
  · induction x using Fin.addCases with
    | left j => exact (hstep j (hsuf k _ (by omega))).2
    | right j => exact hg (Sum.inl (Sum.inr j))

/-- The generators of the cut surface and the crossing loops are a basis. -/
theorem bijective_cutFullHom : Function.Bijective (cutFullHom h k) := by
  have hsurj : Function.Surjective (cutFullHom h k) := by
    rw [← MonoidHom.range_eq_top, cutFullHom, FreeGroup.range_lift_eq_closure,
      Set.Sum.elim_range, closure_cutGen_crossLoop]
  let e : ((((Fin h ⊕ Fin h) ⊕ Fin k) ⊕ Fin k)) ≃ Fin (k + h) ⊕ Fin (k + h) :=
    Fintype.equivOfCardEq (by simp; omega)
  let E := FreeGroup.freeGroupCongr e
  let f : WholeGroup h k →* WholeGroup h k := (cutFullHom h k).comp E.symm.toMonoidHom
  have hf : Function.Injective f :=
    FreeGroup.injective_of_surjective_endomorphism (hsurj.comp E.symm.surjective)
  exact ⟨fun x y hxy => E.injective (hf (by simpa [f] using hxy)), hsurj⟩

/-- The inclusion of the cut surface is injective. -/
theorem injective_cutHom : Function.Injective (cutHom h (k := k)) := by
  intro x y hxy
  rw [← cutFullHom_map, ← cutFullHom_map] at hxy
  let r : FreeGroup (((Fin h ⊕ Fin h) ⊕ Fin k) ⊕ Fin k) →* CutGroup h k :=
    FreeGroup.lift (Sum.elim FreeGroup.of fun _ => 1)
  have := congrArg r ((bijective_cutFullHom h).1 hxy)
  have e : ∀ z : CutGroup h k, r (FreeGroup.map Sum.inl z) = z := fun z => by
    have e' : r.comp (FreeGroup.map Sum.inl) = MonoidHom.id _ :=
      FreeGroup.ext_hom _ _ fun a => by simp [r]
    exact DFunLike.congr_fun e' z
  rwa [e, e] at this

section Deriv

variable {h} (i : Fin k)

/-- The derivation of the protected handle `i`. -/
abbrev protDeriv (y : WholeGroup h k) : MonoidAlgebra ℤ (WholeGroup h k) :=
  handleDeriv (Fin.castAdd h i) y

/-- On the products of protected `a j`. -/
theorem protDeriv_sufA (m : ℕ) :
    protDeriv i (sufA h (k := k) m) =
      if i.1 < m then 0 else single (genA (Fin.castAdd h i)) 1 - 1 := by
  suffices ∀ d m : ℕ, k ≤ m + d → protDeriv i (sufA h (k := k) m) =
      if i.1 < m then 0 else single (genA (Fin.castAdd h i)) 1 - 1 from this k m (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm
    rw [sufA_of_le h (by omega : k ≤ m), if_pos (i.2.trans_le (by omega))]
    exact handleDeriv_one _
  | succ d ih =>
    intro m hm
    by_cases hmk : k ≤ m
    · rw [sufA_of_le h hmk, if_pos (i.2.trans_le hmk)]
      exact handleDeriv_one _
    · obtain ⟨j, rfl⟩ : ∃ j : Fin k, j.1 = m := ⟨⟨m, by omega⟩, rfl⟩
      rw [sufA_eq_genA_mul, protDeriv, handleDeriv_mul, ← protDeriv, ← protDeriv,
        ih _ (by omega)]
      rcases lt_trichotomy j i with hj | rfl | hj
      · rw [protDeriv, handleDeriv_genA_of_lt (by exact hj),
          if_neg (by have := Fin.lt_def.1 hj; omega), if_neg (by have := Fin.lt_def.1 hj; omega)]
        simp [sub_mul]
      · simp
      · rw [protDeriv, handleDeriv_genA_of_gt (by exact hj),
          if_pos (by have := Fin.lt_def.1 hj; omega), if_pos (by have := Fin.lt_def.1 hj; omega)]
        simp

/-- On the crossing loops: `(Q i)⁻¹ b i` at `i`, zero at the others. -/
theorem protDeriv_crossLoop (j : Fin k) :
    protDeriv i (crossLoop h j) = if j = i then
      single ((sufA h (j.1 + 1))⁻¹ * genB (Fin.castAdd h j)) 1 else 0 := by
  simp only [crossLoop, protDeriv, handleDeriv_mul, handleDeriv_inv]
  rw [show handleDeriv (Fin.castAdd h i) (sufA h (j.1 + 1)) = protDeriv i (sufA h (j.1 + 1)) from
    rfl, protDeriv_sufA]
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [if_neg (by have := Fin.lt_def.1 hj; omega), if_neg hj.ne,
      handleDeriv_genB_of_lt (by exact hj)]
    simp [sub_mul, mul_sub, ← mul_assoc]
    abel
  · simp
  · rw [if_pos (by have := Fin.lt_def.1 hj; omega), if_neg hj.ne',
      handleDeriv_genB_of_gt (by exact hj)]
    simp

/-- On the loops round the holes. -/
theorem protDeriv_holeLoop (j : Fin k) : protDeriv i (holeLoop h j) = 0 := by
  simp only [holeLoop, protDeriv, handleDeriv_mul, handleDeriv_inv]
  rw [show handleDeriv (Fin.castAdd h i) (sufA h (j.1 + 1)) = protDeriv i (sufA h (j.1 + 1)) from
    rfl, protDeriv_sufA]
  rcases lt_trichotomy j i with hj | rfl | hj
  · rw [if_neg (by have := Fin.lt_def.1 hj; omega), handleDeriv_genB_of_lt (by exact hj),
      handleDeriv_genA_of_lt (by exact hj)]
    simp [sub_mul, mul_sub, mul_add, ← mul_assoc, ← MonoidAlgebra.one_def]
    abel
  · simp [mul_sub, ← MonoidAlgebra.one_def, mul_assoc]
  · rw [if_pos (by have := Fin.lt_def.1 hj; omega), handleDeriv_genB_of_gt (by exact hj),
      handleDeriv_genA_of_gt (by exact hj)]
    simp

/-- The derivation vanishes on the cut surface. -/
theorem protDeriv_cutHom (x : CutGroup h k) : protDeriv i (cutHom h x) = 0 := by
  induction x using FreeGroup.induction_on with
  | C1 => simp [protDeriv]
  | of x =>
    rcases x with (x | x) | x
    · simpa [cutGen] using handleDeriv_genA_of_gt (i := Fin.castAdd h i) (j := Fin.natAdd k x)
        (Fin.lt_def.2 (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
    · simpa [cutGen] using handleDeriv_genB_of_gt (i := Fin.castAdd h i) (j := Fin.natAdd k x)
        (Fin.lt_def.2 (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
    · simpa [cutGen] using protDeriv_holeLoop i x
  | inv_of x ih => rw [map_inv, protDeriv, handleDeriv_inv, ← protDeriv, ih]; simp
  | mul x y hx hy =>
      rw [map_mul, protDeriv, handleDeriv_mul, ← protDeriv, ← protDeriv, hx, hy]; simp

end Deriv

variable {h}

/-- An element killed by all derivations of protected handles lies in the cut surface. -/
theorem mem_range_cutHom {y : WholeGroup h k} (hy : ∀ i : Fin k, protDeriv i y = 0) :
    y ∈ (cutHom h (k := k)).range := by
  classical
  set H := (cutHom h (k := k)).range with hH
  let π : MonoidAlgebra ℤ (WholeGroup h k) →+ ((WholeGroup h k ⧸ H) →₀ ℤ) :=
    (Finsupp.mapDomain.addMonoidHom QuotientGroup.mk).comp
      MonoidAlgebra.coeffAddEquiv.toAddMonoidHom
  have hπs : ∀ u n, π (single u n) = Finsupp.single (QuotientGroup.mk u) n := fun u n => by
    simp [π]
  have hπ : ∀ x ∈ H, ∀ z, π (z * (single x 1 - 1)) = 0 := by
    intro x hx z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z z' hz hz' => rw [add_mul, map_add, hz, hz', add_zero]
    | single u n =>
      rw [mul_sub, mul_one, map_sub, single_mul_single, hπs, hπs, mul_one]
      rw [QuotientGroup.mk_mul_of_mem u hx, sub_self]
  let m : Fin k → MonoidAlgebra ℤ (WholeGroup h k) := fun i =>
    single ((sufA h (i.1 + 1))⁻¹ * genB (Fin.castAdd h i))⁻¹ 1 * (single (crossLoop h i) 1 - 1)
  let E : WholeGroup h k → MonoidAlgebra ℤ (WholeGroup h k) := fun u =>
    single u 1 - 1 - ∑ i, protDeriv i u * m i
  have hEmul : ∀ u v, E (u * v) = E u + single u 1 * E v := fun u v => by
    simp only [E, protDeriv, handleDeriv_mul, add_mul, Finset.sum_add_distrib, mul_sub,
      Finset.mul_sum, mul_assoc, single_mul_single, mul_one]
    abel
  have hE1 : E 1 = 0 := by simp [E, protDeriv, ← MonoidAlgebra.one_def]
  let S : Subgroup (WholeGroup h k) :=
    { carrier := {u | ∀ z, π (z * E u) = 0}
      one_mem' := fun z => by simp [hE1]
      mul_mem' := fun {u v} hu hv z => by
        rw [hEmul, mul_add, map_add, hu, ← mul_assoc, hv, add_zero]
      inv_mem' := fun {u} hu z => by
        have e := hEmul u⁻¹ u
        rw [inv_mul_cancel, hE1] at e
        rw [eq_neg_of_add_eq_zero_left e.symm, mul_neg, map_neg, ← mul_assoc, hu, neg_zero] }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← closure_cutGen_crossLoop (h := h) (k := k), Subgroup.closure_le]
    rintro _ (⟨x, rfl⟩ | ⟨j, rfl⟩) z
    · have hx : cutGen h x ∈ H := ⟨FreeGroup.of x, cutHom_of h x⟩
      have hD : ∀ i, protDeriv i (cutGen h x) = 0 := fun i => by
        rw [← cutHom_of]; exact protDeriv_cutHom i _
      simpa [E, hD] using hπ _ hx z
    · simp [E, protDeriv_crossLoop, m, ite_mul, ← mul_assoc, ← MonoidAlgebra.one_def]
  have hzero : π (E y) = 0 := by
    have := (hS ▸ Subgroup.mem_top y : y ∈ S) 1
    rwa [one_mul] at this
  simp only [E, hy, zero_mul, Finset.sum_const_zero, sub_zero, map_sub, MonoidAlgebra.one_def,
    hπs, sub_eq_zero] at hzero
  have := QuotientGroup.eq.1 (Finsupp.single_left_injective one_ne_zero hzero).symm
  simpa using this

/-- An automorphism of the relator fixing the protected `a j` fixes their products. -/
theorem map_sufA {θ : MulAut (WholeGroup h k)} (hθ : θ ∈ protectedStabilizer (k + h) k) (m : ℕ) :
    θ (sufA h m) = sufA h m := by
  rw [sufA, map_list_prod, List.map_drop, List.map_ofFn]
  congr 2
  refine congrArg List.ofFn (funext fun j => ?_)
  exact (mem_protectedStabilizer.1 hθ).2 (Fin.castAdd h j) j.2

/-- An automorphism of the relator fixing the protected `a j` preserves the cut surface. -/
theorem map_cutHom_mem_range {θ : MulAut (WholeGroup h k)}
    (hθ : θ ∈ protectedStabilizer (k + h) k) (x : CutGroup h k) :
    θ (cutHom h x) ∈ (cutHom h (k := k)).range :=
  mem_range_cutHom fun i => by
    rw [protDeriv, handleDeriv_map _ (mem_protectedStabilizer.1 hθ).1
      ((mem_protectedStabilizer.1 hθ).2 _ i.2), ← protDeriv, protDeriv_cutHom, map_zero]

/-- It moves a crossing loop by an element of the cut surface. -/
theorem crossLoop_mul_map_inv_mem_range {θ : MulAut (WholeGroup h k)}
    (hθ : θ ∈ protectedStabilizer (k + h) k) (j : Fin k) :
    crossLoop h j * (θ (crossLoop h j))⁻¹ ∈ (cutHom h (k := k)).range :=
  mem_range_cutHom fun i => by
    rw [protDeriv, handleDeriv_mul, handleDeriv_inv, handleDeriv_map _
      (mem_protectedStabilizer.1 hθ).1 ((mem_protectedStabilizer.1 hθ).2 _ i.2), ← protDeriv,
      protDeriv_crossLoop]
    split_ifs with hji
    · have e : MonoidAlgebra.mapDomainRingEquiv ℤ θ
          (single ((sufA h (j.1 + 1))⁻¹ * genB (Fin.castAdd h j)) (1 : ℤ)) =
          single (θ (crossLoop h j) * (sufA h (j.1 + 1))⁻¹) 1 := by
        simp [crossLoop, map_sufA hθ, mul_assoc]
      rw [e]
      simp [crossLoop, mul_assoc]
    · simp

variable (h k) in
/-- The boundary word of the cut surface: the holes in increasing order, then the handles. -/
def cutWord : CutGroup h k :=
  (List.ofFn fun j : Fin k => FreeGroup.of (Sum.inr j : (Fin h ⊕ Fin h) ⊕ Fin k)).prod *
    (List.ofFn fun i : Fin h =>
      (FreeGroup.of (Sum.inl (Sum.inl i)) : CutGroup h k) * FreeGroup.of (Sum.inl (Sum.inr i)) *
        (FreeGroup.of (Sum.inl (Sum.inl i)))⁻¹ * (FreeGroup.of (Sum.inl (Sum.inr i)))⁻¹).prod

variable (h k) in
/-- The relator is the product of the protected `a j` and the word of the cut surface. -/
theorem surfaceRelator_eq_cutWord :
    surfaceRelator (k + h) = sufA h 0 * cutHom h (cutWord h k) := by
  have key : ∀ m (hm : m ≤ k), (List.ofFn fun j : Fin m =>
      (genA (Fin.castAdd h (Fin.castLE hm j)) : WholeGroup h k) *
        genB (Fin.castAdd h (Fin.castLE hm j)) * (genA (Fin.castAdd h (Fin.castLE hm j)))⁻¹ *
          (genB (Fin.castAdd h (Fin.castLE hm j)))⁻¹).prod =
      sufA h 0 * (List.ofFn fun j : Fin m => holeLoop h (Fin.castLE hm j)).prod *
        (sufA h m)⁻¹ := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      simp only [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      have e : ∀ j : Fin m, Fin.castLE hm j.castSucc = Fin.castLE (by omega : m ≤ k) j :=
        fun j => rfl
      simp only [e]
      rw [ih (by omega), show Fin.castLE hm (Fin.last m) = (⟨m, hm⟩ : Fin k) from rfl]
      have hs := sufA_eq_genA_mul h (⟨m, hm⟩ : Fin k)
      simp only at hs
      rw [hs, holeLoop]
      simp [mul_assoc]
  have hk := key k le_rfl
  rw [sufA_of_le h le_rfl, inv_one, mul_one] at hk
  simp only [Fin.castLE_rfl, id] at hk
  rw [surfaceRelator, List.ofFn_add, List.prod_append]
  refine Eq.trans (congrArg (· * _) hk) ?_
  rw [cutWord, map_mul, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn, mul_assoc]
  congr 3
  refine congrArg List.ofFn (funext fun i => ?_)
  simp [cutGen]

end StableMappingClass.Closing
