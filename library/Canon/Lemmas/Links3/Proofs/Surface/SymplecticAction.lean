import Canon.Lemmas.StableMappingClass.Johnson.WordTorelli
import Canon.Published3.Surface.SymplecticRep

/-!
# The symplectic representation on exponent vectors

The proofs about the Torelli group work with the automorphisms of the free group on `a i`, `b i`
that fix the product of the commutators `⁅a i, b i⁆`, and with their action on the exponent vectors.
After the generators are renamed these are the official group `Published3.BoundaryAut` and its
symplectic representation `Published3.BoundaryAut.toSp`.

## Main definitions and results

* `Published3.Links.SymplecticAction.stabilizerEquiv`: the isomorphism of the two groups.
* `Published3.Links.SymplecticAction.toSp_mulVec`: the actions agree.
-/

open scoped commutatorElement
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer Homology expo)
open StableMappingClass.Torelli (wordAction)

noncomputable section

namespace Published3.Links.SymplecticAction

variable {g : ℕ}

variable (g) in
/-- The names of the generators in the two free groups. -/
def letterEquiv : Fin g ⊕ Fin g ≃ Fin g × Fin 2 :=
  .ofBijective BoundaryAut.letter ⟨BoundaryAut.letter_injective, fun ⟨i, j⟩ => by
    fin_cases j
    exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]⟩

variable (g) in
/-- The isomorphism of the free groups that renames the generators. -/
def relabel : FreeGroup (Fin g ⊕ Fin g) ≃* FreeGroup (Fin g × Fin 2) :=
  FreeGroup.freeGroupCongr (letterEquiv g)

/-- The isomorphism on the generators. -/
@[simp]
theorem relabel_of (x : Fin g ⊕ Fin g) :
    relabel g (.of x) = .of (BoundaryAut.letter x) := rfl

/-- The isomorphism takes the product of the commutators to the boundary word. -/
theorem relabel_surfaceRelator :
    relabel g (surfaceRelator g) = .mk (FlatConnection.surfaceWord g) := by
  rw [mk_surfaceWord, surfaceRelator, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [commutatorElement_def, BoundaryAut.letter]

/-- An automorphism fixes the product of the commutators exactly when it fixes the boundary word
after the generators are renamed. -/
theorem congr_mem_boundaryAut_iff (φ : MulAut (FreeGroup (Fin g ⊕ Fin g))) :
    MulAut.congr (relabel g) φ ∈ BoundaryAut g ↔ φ ∈ wordStabilizer g := by
  rw [BoundaryAut, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff,
    ← relabel_surfaceRelator, ← (relabel g).injective.eq_iff]
  exact Eq.congr_left (congrArg (fun w => relabel g (φ w)) ((relabel g).symm_apply_apply _))

variable (g) in
/-- **The groups agree.** Renaming the generators takes the automorphisms that fix the product of
the commutators to the automorphisms that fix the boundary word. -/
def stabilizerEquiv : wordStabilizer g ≃* BoundaryAut g where
  toFun φ := ⟨MulAut.congr (relabel g) φ, (congr_mem_boundaryAut_iff _).2 φ.2⟩
  invFun ψ := ⟨(MulAut.congr (relabel g)).symm ψ, (congr_mem_boundaryAut_iff _).1 <| by
    rw [MulEquiv.apply_symm_apply]
    exact ψ.2⟩
  left_inv φ := Subtype.ext (MulEquiv.symm_apply_apply _ _)
  right_inv ψ := Subtype.ext (MulEquiv.apply_symm_apply _ _)
  map_mul' φ ψ := Subtype.ext (map_mul (MulAut.congr (relabel g)) _ _)

/-- The automorphisms correspond to each other under the isomorphism of the free groups. -/
theorem stabilizerEquiv_apply (φ : wordStabilizer g) (w : FreeGroup (Fin g ⊕ Fin g)) :
    (stabilizerEquiv g φ).1 (relabel g w) = relabel g (φ.1 w) :=
  congrArg (fun w => relabel g (φ.1 w)) ((relabel g).symm_apply_apply w)

/-- The exponents of an element agree. -/
theorem exponents_relabel (w : FreeGroup (Fin g ⊕ Fin g)) :
    (BoundaryAut.exponents (relabel g w)).toAdd = expo w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    ext p
    simp [BoundaryAut.exponents, BoundaryAut.letter_injective.eq_iff, Finsupp.single_apply, eq_comm]
  | inv_of x h =>
    rw [map_inv, map_inv, toAdd_inv, h, Surface.Johnson.expo_inv, Finsupp.coe_neg]
  | mul a b ha hb => simp [ha, hb]

/-- **The symplectic representations agree.** The matrix of an automorphism acts on exponent vectors
as the automorphism does. -/
theorem toSp_mulVec (φ : wordStabilizer g) (v : Homology g) :
    (BoundaryAut.toSp g (stabilizerEquiv g φ)).1.mulVec v = wordAction g φ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp [Matrix.mulVec_add, hv, hw]
  | single x n =>
    have h := BoundaryAut.matrix_mulVec (stabilizerEquiv g φ).1 (relabel g (.of x))
    rw [stabilizerEquiv_apply, exponents_relabel, exponents_relabel,
      ← StableMappingClass.Johnson.homAction_expo, Surface.Johnson.expo_of] at h
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.coe_smul, Finsupp.coe_smul,
      Matrix.mulVec_smul]
    exact congrArg (n • ·) h

end Published3.Links.SymplecticAction
