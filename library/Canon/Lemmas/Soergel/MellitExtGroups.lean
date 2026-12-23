import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.EnoughProjectives
import Canon.Lemmas.GradedModule.Linear
import Canon.Lemmas.GradedModule.TensorOverSubalgebra
import Canon.Lemmas.Links3.PDG.HomogeneousMaps
import Canon.Lemmas.Soergel.MellitCochains
import Canon.Lemmas.Soergel.PolynomialDegree
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Mellit's Hochschild cohomology as an `Ext` group

Let `R = k[x_1, …, x_n]`.  The tensor product of `R` with itself over `k[x_1 + … + x_n]` is a graded
ring, whose modules are the `R`-bimodules on which the sum of the variables acts in the same way
from both sides.  The elements of a term of a complex `M` of graded bimodules on which the symmetric
polynomials act alike from both sides are a graded module over it, and the groups `Ext` of `R` by
this module, for all the terms, are the terms of a complex.

## Main definitions

* `Soergel.mellitRingPiece k n`: the grading of the ring `R ⊗ R` over `k[x_1 + … + x_n]`.
* `Soergel.BimoduleComplex.mellitTerm M b`: the balanced part of the term of `M` in homological
  degree `b` as a graded module over this ring.
* `Soergel.BimoduleComplex.mellitExt M a j b`: the part of internal degree `a` of `Ext` of
  degree `j` of `R` by this term.
* `Soergel.BimoduleComplex.mellitExtMap M a j b b' h`: the map that the differential of `M` induces.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace Soergel

section Ring

variable (k : Type) [CommRing k] (n : ℕ)

variable {k n} in
/-- A property of the elements of `R ⊗ R` over `k[x_1 + … + x_n]` holds if it holds for the tensors
`f ⊗ g` and for the sum of any two elements that have it. -/
theorem MellitRing.induction_on {p : MellitRing k n → Prop} (t : MellitRing k n)
    (tmul : ∀ f g : MvPolynomial (Fin n) k, p (.tmul f g))
    (add : ∀ s t, p s → p t → p (s + t)) : p t :=
  TensorProduct.induction_on t (Eq.subst (TensorProduct.zero_tmul _ _) (tmul 0 0)) tmul add

variable {k n} in
/-- The polynomials in `x_1 + … + x_n` are symmetric. -/
theorem isSymmetric_of_mem_adjoin {f : MvPolynomial (Fin n) k}
    (hf : f ∈ Algebra.adjoin k {∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) k)}) :
    f.IsSymmetric :=
  Algebra.adjoin_le (S := MvPolynomial.symmetricSubalgebra (Fin n) k)
    (Set.singleton_subset_iff.2
      (MvPolynomial.psum_one (Fin n) k ▸ MvPolynomial.psum_isSymmetric (Fin n) k 1)) hf

/-- The elements of degree `a` of `R ⊗ R` over `k[x_1 + … + x_n]`: the sums of tensors `f ⊗ g` of
homogeneous polynomials whose degrees add up to `a`, every variable having degree two. -/
def mellitRingPiece (a : ℤ) : Submodule k (MellitRing k n) :=
  Submodule.tensorGradingOver (polyPiece k n) _ a

instance : GradedAlgebra (mellitRingPiece k n) :=
  letI : GradedAlgebra (polyPiece k n) := MvPolynomial.weightedGradedAlgebra k fun _ => (2 : ℤ)
  Submodule.gradedAlgebraTensorGradingOver (polyPiece k n) fun _ hs =>
    ⟨2, hs ▸ sum_mem fun i _ => X_mem_polyPiece k n i⟩

end Ring

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

variable (M : BimoduleComplex k n)

/-- The balanced elements of homological degree `b`, of all internal degrees, and their sums. -/
def balancedTerm (b : ℤ) : Submodule k M.carrier :=
  ⨆ a, M.piece a b ⊓ M.balancedPart

/-- The elements of a balanced term are balanced. -/
theorem balancedTerm_le (b : ℤ) : M.balancedTerm b ≤ M.balancedPart :=
  iSup_le fun _ => inf_le_right

/-- A homogeneous linear endomorphism that commutes with the variables on both sides maps a balanced
term to a balanced term. -/
theorem map_mem_balancedTerm (g : M.carrier →ₗ[k] M.carrier)
    (hl : ∀ i m, g (M.xl i m) = M.xl i (g m)) (hr : ∀ i m, g (M.xr i m) = M.xr i (g m))
    {b b' p : ℤ} (hg : ∀ a m, m ∈ M.piece a b → g m ∈ M.piece (a + p) b') {m : M.carrier}
    (hm : m ∈ M.balancedTerm b) : g m ∈ M.balancedTerm b' :=
  (iSup_le fun a m hm => Submodule.mem_iSup_of_mem (a + p)
    ⟨hg a m hm.1, M.map_mem_balancedPart g hl hr hm.2⟩ :
      M.balancedTerm b ≤ (M.balancedTerm b').comap g) hm

/-- The left multiplication by a polynomial preserves a balanced term. -/
theorem lact_mem_balancedTerm (b : ℤ) (f : MvPolynomial (Fin n) k) {m : M.carrier}
    (hm : m ∈ M.balancedTerm b) : lact M f m ∈ M.balancedTerm b := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c => exact lact_C M c m ▸ Submodule.smul_mem _ c hm
  | add f g hf hg => exact (map_add (lact M) f g) ▸ add_mem (hf hm) (hg hm)
  | mul_X f i hf =>
    rw [lact_mul_X]
    exact hf (M.map_mem_balancedTerm (M.xl i) (fun j => M.xl_comm_apply i j)
      (fun j => M.xl_xr_comm_apply i j) (fun a => M.xl_mem i a b) hm)

/-- The right multiplication by a polynomial preserves a balanced term. -/
theorem ract_mem_balancedTerm (b : ℤ) (f : MvPolynomial (Fin n) k) {m : M.carrier}
    (hm : m ∈ M.balancedTerm b) : ract M f m ∈ M.balancedTerm b := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C c => exact ract_C M c m ▸ Submodule.smul_mem _ c hm
  | add f g hf hg => exact (map_add (ract M) f g) ▸ add_mem (hf hm) (hg hm)
  | mul_X f i hf =>
    rw [ract_mul_X]
    exact hf (M.map_mem_balancedTerm (M.xr i) (fun j m => (M.xl_xr_comm_apply j i m).symm)
      (fun j => M.xr_comm_apply i j) (fun a => M.xr_mem i a b) hm)

/-- The action of `R ⊗ R` over `k[x_1 + … + x_n]` on a balanced term: the tensor `f ⊗ g` acts by
`m ↦ f m g`. -/
def balancedAction (b : ℤ) : MellitRing k n →+* Module.End k (M.balancedTerm b) :=
  Subalgebra.tensorLift _
    { toFun f := (lact M f).restrict fun _ => M.lact_mem_balancedTerm b f
      map_one' := by ext; simp
      map_mul' f g := by ext; simp
      map_zero' := by ext; simp
      map_add' f g := by ext; simp }
    { toFun f := (ract M f).restrict fun _ => M.ract_mem_balancedTerm b f
      map_one' := by ext; simp
      map_mul' f g := by ext; simp
      map_zero' := by ext; simp
      map_add' f g := by ext; simp }
    (fun f g => LinearMap.ext fun m => Subtype.ext (comp_lact M M (ract M g)
      (fun i m => (comp_ract M M (M.xl i) (M.xl_xr_comm_apply i) g m).symm) f m).symm)
    (fun _ hf => LinearMap.ext fun m =>
      Subtype.ext (M.balancedTerm_le b m.2 _ (isSymmetric_of_mem_adjoin hf)))

/-- An element of degree `i` of `R ⊗ R` over `k[x_1 + … + x_n]` raises the internal degree
by `i`. -/
theorem balancedAction_mem_piece {b i j : ℤ} {t : MellitRing k n} (ht : t ∈ mellitRingPiece k n i)
    {m : M.balancedTerm b} (hm : (m : M.carrier) ∈ M.piece j b) :
    (M.balancedAction b t m : M.carrier) ∈ M.piece (i + j) b := by
  induction ht using Submodule.closure_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add t t' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul_mem c t ht =>
    obtain ⟨p, q, rfl, f, hf, g, hg, rfl⟩ := ht
    have h := polyAct_mem M.xl M.xl_comm (M.piece · b) (fun i a => M.xl_mem i a b)
      (Submodule.smul_mem _ c hf)
      (polyAct_mem M.xr M.xr_comm (M.piece · b) (fun i a => M.xr_mem i a b) hg hm)
    rwa [add_assoc, add_comm j, add_comm q] at h

/-- The balanced term of `M` in homological degree `b`, as a graded module over `R ⊗ R` over
`k[x_1 + … + x_n]`. -/
def mellitTerm (b : ℤ) : GradedModuleCatB (mellitRingPiece k n) where
  carrier := M.balancedTerm b
  isModule := Module.compHom _ (M.balancedAction b)
  deg a := ((M.piece a b ⊓ M.balancedPart).submoduleOf (M.balancedTerm b)).toAddSubgroup
  isInternal := GradedModule.isInternal_of_coe_eq (fun _ => rfl) <|
    Submodule.isInternal_comap_iSup <|
      (M.isInternal.submodule_iSupIndep.comp (f := fun a => (a, b)) fun _ _ h =>
        congrArg Prod.fst h).mono fun _ => inf_le_left
  smul_mem {_ _ t m} ht hm :=
    ⟨M.balancedAction_mem_piece ht hm.1, M.balancedTerm_le b (M.balancedAction b t m).2⟩

/-- The differential of `M` maps a balanced term to the next one. -/
theorem d_mem_balancedTerm {b b' : ℤ} (h : b + 1 = b') {m : M.carrier}
    (hm : m ∈ M.balancedTerm b) : M.d m ∈ M.balancedTerm b' :=
  M.map_mem_balancedTerm M.d M.d_xl_apply M.d_xr_apply (p := 0)
    (fun a m hm => by rw [add_zero]; exact h ▸ M.d_mem a b m hm) hm

/-- The differential of `M` commutes with the action of `R ⊗ R` over `k[x_1 + … + x_n]`. -/
theorem d_balancedAction {b b' : ℤ} (h : b + 1 = b') (t : MellitRing k n) (m : M.balancedTerm b) :
    M.d (M.balancedAction b t m) =
      M.balancedAction b' t ⟨M.d m, M.d_mem_balancedTerm h m.2⟩ := by
  induction t using MellitRing.induction_on with
  | tmul f g =>
    change M.d (lact M f (ract M g m)) = lact M f (ract M g (M.d m))
    rw [comp_lact M M M.d M.d_xl_apply, comp_ract M M M.d M.d_xr_apply]
  | add t t' h h' => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, h, h']

/-- The differential of `M` as a map of graded modules, from the balanced term in homological
degree `b` to the one in homological degree `b' = b + 1`. -/
def mellitTermD (b b' : ℤ) (h : b + 1 = b') : M.mellitTerm b ⟶ M.mellitTerm b' :=
  ⟨{ toFun m := ⟨M.d m.1, M.d_mem_balancedTerm h m.2⟩
     map_add' m m' := Subtype.ext (map_add M.d m.1 m'.1)
     map_smul' t m := Subtype.ext (M.d_balancedAction h t m) },
    fun a m hm => ⟨h ▸ M.d_mem a b m.1 hm.1, M.balancedTerm_le b' (M.d_mem_balancedTerm h m.2)⟩⟩

attribute [local instance] GradedModuleCatB.hasExt

open Abelian

/-- The part of internal degree `a` of the group `Ext` of degree `j` of `R` by the balanced term of
`M` in homological degree `b`, in the category of graded modules over `R ⊗ R` over
`k[x_1 + … + x_n]`: the term is shifted to bring its elements of degree `a` to degree zero. It is
zero for negative `j`. -/
def mellitExt (a j b : ℤ) : Type :=
  ↥(if 0 ≤ j then ⊤ else ⊥ : Submodule k
    (Ext.{0} ((regular k n).mellitTerm 0) ((M.mellitTerm b)⟦-a⟧) j.toNat))
deriving AddCommGroup, Module k

/-- The map induced on the groups `Ext` by the differential of `M`, from homological degree `b` to
homological degree `b' = b + 1`. -/
def mellitExtMap (a j b b' : ℤ) (h : b + 1 = b') : M.mellitExt a j b →ₗ[k] M.mellitExt a j b' :=
  (Ext.postcompOfLinear (Ext.mk₀ ((shiftFunctor _ (-a)).map (M.mellitTermD b b' h))) k _
    (add_zero _)).restrict (by
    split_ifs
    · exact fun _ _ => Submodule.mem_top
    · rintro _ rfl
      exact map_zero _)

/-- The induced maps compose to zero. -/
theorem mellitExtMap_comp (a j b b' b'' : ℤ) (h : b + 1 = b') (h' : b' + 1 = b'') :
    M.mellitExtMap a j b' b'' h' ∘ₗ M.mellitExtMap a j b b' h = 0 := by
  have h0 : M.mellitTermD b b' h ≫ M.mellitTermD b' b'' h' = 0 :=
    GradedModuleCatB.hom_ext_apply fun m => Subtype.ext (M.d_d_apply m.1)
  refine LinearMap.ext fun x => Subtype.ext ?_
  change (x.1.comp (Ext.mk₀ ((shiftFunctor _ (-a)).map (M.mellitTermD b b' h))) (add_zero _)).comp
    (Ext.mk₀ ((shiftFunctor _ (-a)).map (M.mellitTermD b' b'' h'))) (add_zero _) = 0
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← Functor.map_comp, h0,
    Functor.map_zero, Ext.mk₀_zero, Ext.comp_zero]

end BimoduleComplex

end Soergel
