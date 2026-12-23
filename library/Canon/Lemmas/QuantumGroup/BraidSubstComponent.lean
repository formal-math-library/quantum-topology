/-
Braid substitutions and sets of nodes closed under adjacency.
-/
import Canon.QuantumGroup.RootVector
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.RootVectorMap
import Canon.Lemmas.RootSystem.BraidRelation

/-!
# Braid substitutions and components of a Cartan datum

Let `P` be a property of the nodes of a Cartan datum `C` that is closed under adjacency: the
Cartan integer `a i j` vanishes when `P i` holds and `P j` does not.  The nodes with `P` and the
other nodes then form two Cartan data that do not interact, and the braid substitutions
`braidSubst k v C i` respect this decomposition:

* `braidSubst k v C i` for a node `i` without `P` fixes the symbols of the nodes with `P`;
* the endomorphism `componentKill k P` of the free algebra, which sends the symbols `E_j`, `F_j`
  of the nodes without `P` to `0` and their symbols `K_j`, `K_j⁻¹` to `1`, absorbs the
  substitutions of the nodes without `P` and commutes with those of the nodes with `P`.

Hence an algebra map that kills the generators outside `P` sends a root vector of a word to the
root vector of the same position when the letter at that position has `P`, and to `0`
otherwise (`map_rootVectorE_of_kill`, `map_rootVectorF_of_kill`).
-/

namespace QuantumGroup

variable {I : Type*}

section Kill

variable (k : Type*) [CommRing k] (P : I → Prop) [DecidablePred P]

/-- The endomorphism of the free algebra on the symbols `E_j`, `F_j`, `K_j`, `K_j⁻¹` that fixes
the symbols of the nodes with the property `P`, sends `E_j` and `F_j` to `0` and sends `K_j` and
`K_j⁻¹` to `1` for the nodes `j` without `P`. -/
noncomputable def componentKill :
    FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) →ₐ[k] FreeAlgebra k (I ⊕ I ⊕ I ⊕ I) :=
  FreeAlgebra.lift k (Sum.elim
    (fun j => if P j then FreeAlgebra.ι k (Sum.inl j) else 0)
    (Sum.elim (fun j => if P j then FreeAlgebra.ι k (Sum.inr (Sum.inl j)) else 0)
      (Sum.elim (fun j => if P j then FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) else 1)
        (fun j => if P j then FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) else 1))))

variable {k P}

@[simp]
theorem componentKill_ι_inl (j : I) :
    componentKill k P (FreeAlgebra.ι k (Sum.inl j)) =
      if P j then FreeAlgebra.ι k (Sum.inl j) else 0 := by
  simp [componentKill]

@[simp]
theorem componentKill_ι_inr_inl (j : I) :
    componentKill k P (FreeAlgebra.ι k (Sum.inr (Sum.inl j))) =
      if P j then FreeAlgebra.ι k (Sum.inr (Sum.inl j)) else 0 := by
  simp [componentKill]

@[simp]
theorem componentKill_ι_inr_inr_inl (j : I) :
    componentKill k P (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j)))) =
      if P j then FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inl j))) else 1 := by
  simp [componentKill]

@[simp]
theorem componentKill_ι_inr_inr_inr (j : I) :
    componentKill k P (FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j)))) =
      if P j then FreeAlgebra.ι k (Sum.inr (Sum.inr (Sum.inr j))) else 1 := by
  simp [componentKill]

variable [DecidableEq I] {C : CartanDatum I}

/-- The substitution of a node `i` without `P`, followed by the endomorphism that kills the
symbols outside `P`, is that endomorphism. -/
theorem componentKill_comp_braidSubst_of_not (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0)
    (v : kˣ) {i : I} (hi : ¬ P i) :
    (componentKill k P).comp (braidSubst k v C i) = componentKill k P := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j
  · by_cases hj : j = i
    · subst hj
      simp [braidSubst, hi]
    · by_cases hPj : P j
      · have h0 : C.cartan i j = 0 := C.cartan_eq_zero_symm (hP j i hPj hi)
        simp [braidSubst, hj, h0, hPj, dividedPower_zero]
      · simp [braidSubst, hj, hPj]
  · by_cases hj : j = i
    · subst hj
      simp [braidSubst, hi]
    · by_cases hPj : P j
      · have h0 : C.cartan i j = 0 := C.cartan_eq_zero_symm (hP j i hPj hi)
        simp [braidSubst, hj, h0, hPj, dividedPower_zero]
      · simp [braidSubst, hj, hPj]
  · simp [braidSubst, hi]
  · simp [braidSubst, hi]

/-- The endomorphism that kills the symbols outside `P`, followed by the substitution of a node
`i` without `P`, is that endomorphism: the substitution fixes the symbols of the nodes with
`P`. -/
theorem braidSubst_comp_componentKill_of_not (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0)
    (v : kˣ) {i : I} (hi : ¬ P i) :
    (braidSubst k v C i).comp (componentKill k P) = componentKill k P := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j
  · by_cases hPj : P j
    · have hj : j ≠ i := fun h => hi (h ▸ hPj)
      have h0 : C.cartan i j = 0 := C.cartan_eq_zero_symm (hP j i hPj hi)
      simp [braidSubst, hj, h0, hPj, dividedPower_zero]
    · simp [hPj]
  · by_cases hPj : P j
    · have hj : j ≠ i := fun h => hi (h ▸ hPj)
      have h0 : C.cartan i j = 0 := C.cartan_eq_zero_symm (hP j i hPj hi)
      simp [braidSubst, hj, h0, hPj, dividedPower_zero]
    · simp [hPj]
  · by_cases hPj : P j
    · have h0 : C.cartan i j = 0 := C.cartan_eq_zero_symm (hP j i hPj hi)
      simp [braidSubst, h0, hPj]
    · simp [hPj]
  · by_cases hPj : P j
    · have h0 : C.cartan i j = 0 := C.cartan_eq_zero_symm (hP j i hPj hi)
      simp [braidSubst, h0, hPj]
    · simp [hPj]

/-- The endomorphism that kills the symbols outside `P` commutes with the substitution of a
node `i` with `P`. -/
theorem componentKill_comp_braidSubst_of_mem (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0)
    (v : kˣ) {i : I} (hi : P i) :
    (componentKill k P).comp (braidSubst k v C i) =
      (braidSubst k v C i).comp (componentKill k P) := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j
  · by_cases hj : j = i
    · subst hj
      simp [braidSubst, hi]
    · by_cases hPj : P j
      · simp [braidSubst, hj, hPj, hi, map_dividedPower_of_commRing]
      · have h0 : C.cartan i j = 0 := hP i j hi hPj
        simp [braidSubst, hj, h0, hPj, dividedPower_zero]
  · by_cases hj : j = i
    · subst hj
      simp [braidSubst, hi]
    · by_cases hPj : P j
      · simp [braidSubst, hj, hPj, hi, map_dividedPower_of_commRing]
      · have h0 : C.cartan i j = 0 := hP i j hi hPj
        simp [braidSubst, hj, h0, hPj, dividedPower_zero]
  · by_cases hPj : P j
    · simp [braidSubst, hPj, hi]
    · have h0 : C.cartan i j = 0 := hP i j hi hPj
      simp [braidSubst, h0, hPj]
  · by_cases hPj : P j
    · simp [braidSubst, hPj, hi]
    · have h0 : C.cartan i j = 0 := hP i j hi hPj
      simp [braidSubst, h0, hPj]

end Kill

section Fold

variable {k : Type*} [CommRing k] {P : I → Prop} [DecidablePred P] [DecidableEq I]
  {C : CartanDatum I}

/-- Iterated substitutions send `0` to `0`. -/
theorem foldr_braidSubst_zero (v : I → kˣ) (l : List I) :
    l.foldr (fun i x => braidSubst k (v i) C i x) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, map_zero]

/-- The endomorphism that kills the symbols outside `P`, applied after the substitutions of the
letters of a word, is the substitutions of the letters with `P` applied after it.  The
parameter of a substitution may depend on its letter. -/
theorem componentKill_foldr_braidSubst (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0)
    (v : I → kˣ) (l : List I) (x : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)) :
    componentKill k P (l.foldr (fun i x => braidSubst k (v i) C i x) x) =
      (l.filter fun i => decide (P i)).foldr (fun i x => braidSubst k (v i) C i x)
        (componentKill k P x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons]
    by_cases hi : P i
    · rw [← AlgHom.comp_apply, componentKill_comp_braidSubst_of_mem hP (v i) hi,
        AlgHom.comp_apply, ih, List.filter_cons_of_pos (by simpa using hi), List.foldr_cons]
    · rw [← AlgHom.comp_apply, componentKill_comp_braidSubst_of_not hP (v i) hi, ih,
        List.filter_cons_of_neg (by simpa using hi)]

/-- On an element fixed by the endomorphism that kills the symbols outside `P`, the
substitutions of the letters of a word give an element fixed by that endomorphism, and only
the letters with `P` act. -/
theorem foldr_braidSubst_of_fixed (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0)
    (v : I → kˣ) (l : List I) {y : FreeAlgebra k (I ⊕ I ⊕ I ⊕ I)}
    (hy : componentKill k P y = y) :
    componentKill k P (l.foldr (fun i x => braidSubst k (v i) C i x) y) =
        l.foldr (fun i x => braidSubst k (v i) C i x) y ∧
      l.foldr (fun i x => braidSubst k (v i) C i x) y =
        (l.filter fun i => decide (P i)).foldr (fun i x => braidSubst k (v i) C i x) y := by
  induction l with
  | nil => exact ⟨hy, rfl⟩
  | cons i l ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.foldr_cons]
    by_cases hi : P i
    · rw [List.filter_cons_of_pos (by simpa using hi), List.foldr_cons, ← h2]
      refine ⟨?_, rfl⟩
      rw [← AlgHom.comp_apply, componentKill_comp_braidSubst_of_mem hP (v i) hi,
        AlgHom.comp_apply, h1]
    · have hz : braidSubst k (v i) C i (l.foldr (fun i x => braidSubst k (v i) C i x) y) =
          l.foldr (fun i x => braidSubst k (v i) C i x) y := by
        conv_lhs => rw [← h1]
        rw [← AlgHom.comp_apply, braidSubst_comp_componentKill_of_not hP (v i) hi, h1]
      rw [List.filter_cons_of_neg (by simpa using hi), hz]
      exact ⟨h1, h2⟩

end Fold

section RootVector

variable {k : Type*} [CommRing k] {P : I → Prop} [DecidablePred P] [DecidableEq I]
  {C : CartanDatum I} {B B' : Type*} [Ring B] [Algebra k B] [Ring B'] [Algebra k B']

omit [DecidableEq I] in
/-- An algebra map that sends the families `e`, `f` to `e'`, `f'` on the nodes with `P` and to
`0` elsewhere, and the families `g`, `ginv` to `g'`, `ginv'` on the nodes with `P` and to `1`
elsewhere, is, after the evaluation of the free algebra at `e`, `f`, `g`, `ginv`, the
evaluation at `e'`, `f'`, `g'`, `ginv'` after the endomorphism that kills the symbols outside
`P`. -/
theorem comp_lift_eq_lift_comp_componentKill (φ : B →ₐ[k] B') {e f g ginv : I → B}
    {e' f' g' ginv' : I → B'} (he : ∀ j, φ (e j) = if P j then e' j else 0)
    (hf : ∀ j, φ (f j) = if P j then f' j else 0) (hg : ∀ j, φ (g j) = if P j then g' j else 1)
    (hginv : ∀ j, φ (ginv j) = if P j then ginv' j else 1) :
    φ.comp (FreeAlgebra.lift k (Sum.elim e (Sum.elim f (Sum.elim g ginv)))) =
      (FreeAlgebra.lift k (Sum.elim e' (Sum.elim f' (Sum.elim g' ginv')))).comp
        (componentKill k P) := by
  refine FreeAlgebra.hom_ext (funext fun x => ?_)
  rcases x with j | j | j | j
  · by_cases hj : P j <;> simp [he, hj]
  · by_cases hj : P j <;> simp [hf, hj]
  · by_cases hj : P j <;> simp [hg, hj]
  · by_cases hj : P j <;> simp [hginv, hj]

/-- **Root vectors under a projection to a component.**  Let `P` be a property of the nodes
closed under adjacency and `φ` an algebra map that sends the generators `e j`, `f j`, `g j`,
`ginv j` to `e' j`, `f' j`, `g' j`, `ginv' j` for the nodes with `P`, and to `0`, `0`, `1`, `1`
for the other nodes.  Then `φ` sends the root vector `E_γ` of a position of a word to the root
vector of that position formed with the primed families when the letter at the position has
`P`, and to `0` otherwise. -/
theorem map_rootVectorE_of_kill (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0) (φ : B →ₐ[k] B')
    (v : kˣ) {e f g ginv : I → B} {e' f' g' ginv' : I → B'}
    (he : ∀ j, φ (e j) = if P j then e' j else 0) (hf : ∀ j, φ (f j) = if P j then f' j else 0)
    (hg : ∀ j, φ (g j) = if P j then g' j else 1)
    (hginv : ∀ j, φ (ginv j) = if P j then ginv' j else 1) (w : List I) (r : Fin w.length) :
    φ (rootVectorE v C e f g ginv w r) =
      if P (w.get r) then rootVectorE v C e' f' g' ginv' w r else 0 := by
  rw [rootVectorE, ← AlgHom.comp_apply, comp_lift_eq_lift_comp_componentKill φ he hf hg hginv,
    AlgHom.comp_apply, componentKill_foldr_braidSubst hP (fun _ => v)]
  by_cases hr : P (w.get r)
  · have hy : componentKill k P (FreeAlgebra.ι k (Sum.inl (w.get r))) =
        FreeAlgebra.ι k (Sum.inl (w.get r)) := by
      rw [componentKill_ι_inl, if_pos hr]
    rw [hy, if_pos hr, rootVectorE, ← (foldr_braidSubst_of_fixed hP (fun _ => v) _ hy).2]
  · rw [componentKill_ι_inl, if_neg hr, if_neg hr, foldr_braidSubst_zero, map_zero]

/-- **Root vectors under a projection to a component.**  Let `P` be a property of the nodes
closed under adjacency and `φ` an algebra map that sends the generators `e j`, `f j`, `g j`,
`ginv j` to `e' j`, `f' j`, `g' j`, `ginv' j` for the nodes with `P`, and to `0`, `0`, `1`, `1`
for the other nodes.  Then `φ` sends the root vector `F_γ` of a position of a word to the root
vector of that position formed with the primed families when the letter at the position has
`P`, and to `0` otherwise. -/
theorem map_rootVectorF_of_kill (hP : ∀ i j, P i → ¬ P j → C.cartan i j = 0) (φ : B →ₐ[k] B')
    (v : kˣ) {e f g ginv : I → B} {e' f' g' ginv' : I → B'}
    (he : ∀ j, φ (e j) = if P j then e' j else 0) (hf : ∀ j, φ (f j) = if P j then f' j else 0)
    (hg : ∀ j, φ (g j) = if P j then g' j else 1)
    (hginv : ∀ j, φ (ginv j) = if P j then ginv' j else 1) (w : List I) (r : Fin w.length) :
    φ (rootVectorF v C e f g ginv w r) =
      if P (w.get r) then rootVectorF v C e' f' g' ginv' w r else 0 := by
  rw [rootVectorF, ← AlgHom.comp_apply, comp_lift_eq_lift_comp_componentKill φ he hf hg hginv,
    AlgHom.comp_apply, componentKill_foldr_braidSubst hP (fun _ => v)]
  by_cases hr : P (w.get r)
  · have hy : componentKill k P (FreeAlgebra.ι k (Sum.inr (Sum.inl (w.get r)))) =
        FreeAlgebra.ι k (Sum.inr (Sum.inl (w.get r))) := by
      rw [componentKill_ι_inr_inl, if_pos hr]
    rw [hy, if_pos hr, rootVectorF, ← (foldr_braidSubst_of_fixed hP (fun _ => v) _ hy).2]
  · rw [componentKill_ι_inr_inl, if_neg hr, if_neg hr, foldr_braidSubst_zero, map_zero]

end RootVector

end QuantumGroup
