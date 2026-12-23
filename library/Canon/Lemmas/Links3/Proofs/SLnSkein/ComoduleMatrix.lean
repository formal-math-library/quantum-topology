import Canon.Lemmas.Links3.Proofs.SLnSkein.VectorBraiding
import Canon.Lemmas.Links3.SLnSkein.VectorRibbon
import Canon.Lemmas.SLnSkein.VectorCategory
import Canon.Lemmas.TensorCat.ReverseRibbon

/-!
# Matrices of maps of comodules of quantum `sl_n`

A word in the two directions of a strand has a comodule of `O_q(SL_n)`, a tensor product of copies
of the vector comodule and of its dual, with a basis. In these bases the reverse of the braiding of
the comodules and the inverse of their twist are the braidings and the twists of words by which some
proofs define the category of strands coloured by the vector representation.

## Main results

* `comodule`, `wordBasis`: the comodule of a word and its basis.
* `wordMat`: the matrix of a map of such comodules.
* `braid_eq`, `twist_eq`: the braidings and the twists.
* `isNatural_wordMat`: the matrices of maps of comodules are natural.
-/

open scoped TensorProduct
open CategoryTheory MonoidalCategory SLnSkein

namespace Published3.Links.SLnVector

section Matrix

variable {X Y Z W : RMat ℂ} {M N P Q : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
  [Module ℂ N] [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  (b : Module.Basis X.ι ℂ M) (c : Module.Basis Y.ι ℂ N) (d : Module.Basis Z.ι ℂ P)
  (e : Module.Basis W.ι ℂ Q)

/-- The matrix of a linear map in two bases. The row of a basis vector holds the coordinates of
its image. -/
noncomputable def mat (f : M →ₗ[ℂ] N) : X ⟶ Y :=
  fun i j => c.repr (f (b i)) j

/-- The matrix of the identity. -/
theorem mat_id : mat b b LinearMap.id = 𝟙 X := by
  ext i j
  simp [mat, RMat.id_apply, Finsupp.single_apply]

/-- The matrix of a composite. -/
theorem mat_comp (f : M →ₗ[ℂ] N) (g : N →ₗ[ℂ] P) :
    mat b d (g ∘ₗ f) = mat b c f ≫ mat c d g := by
  ext i k
  rw [RMat.comp_apply]
  simp only [mat, LinearMap.comp_apply]
  conv_lhs => rw [← c.sum_repr (f (b i)), map_sum, map_sum, Finsupp.finsetSum_apply]
  simp

/-- Linear maps with the same matrix are equal. -/
theorem mat_injective : Function.Injective (mat b c) := fun _ _ h =>
  b.ext fun i => c.repr.injective (Finsupp.ext fun j => congrFun (congrFun h i) j)

/-- The basis of a tensor product. -/
noncomputable def tensorBasis : Module.Basis (X ⊗ Z).ι ℂ (M ⊗[ℂ] P) := b.tensorProduct d

/-- A vector of the basis of a tensor product. -/
theorem tensorBasis_apply (p : (X ⊗ Z).ι) : tensorBasis b d p = b p.1 ⊗ₜ[ℂ] d p.2 :=
  b.tensorProduct_apply' d p

/-- The coordinates of a pure tensor. -/
theorem tensorBasis_repr (x : M) (y : P) (p : (X ⊗ Z).ι) :
    (tensorBasis b d).repr (x ⊗ₜ[ℂ] y) p = b.repr x p.1 * d.repr y p.2 :=
  (b.tensorProduct_repr_tmul_apply d x y p.1 p.2).trans (by rw [smul_eq_mul, mul_comm])

/-- The matrix of a tensor product of linear maps. -/
theorem mat_map (f : M →ₗ[ℂ] N) (g : P →ₗ[ℂ] Q) :
    mat (tensorBasis b d) (tensorBasis c e) (TensorProduct.map f g) = mat b c f ⊗ₘ mat d e g := by
  ext p q
  rw [mat, tensorBasis_apply, TensorProduct.map_tmul, tensorBasis_repr]
  rfl

/-- The matrix of a linear map that sends basis vectors to basis vectors. -/
theorem mat_eq_perm (g : X.ι → Y.ι) (f : M →ₗ[ℂ] N) (h : ∀ i, f (b i) = c (g i)) :
    mat b c f = RMat.perm g := by
  ext i j
  rw [mat, h, c.repr_self, Finsupp.single_apply, RMat.perm]

/-- The matrix of the associativity of tensor products. -/
theorem mat_assoc : mat (tensorBasis (tensorBasis b c) d) (tensorBasis b (tensorBasis c d))
    (TensorProduct.assoc ℂ M N P).toLinearMap = (α_ X Y Z).hom :=
  mat_eq_perm _ _ _ _ fun p => by
    rw [tensorBasis_apply, tensorBasis_apply, tensorBasis_apply, tensorBasis_apply]
    rfl

/-- The basis `1` of the complex numbers. -/
noncomputable def unitBasis : Module.Basis (𝟙_ (RMat ℂ)).ι ℂ ℂ := .singleton PUnit ℂ

/-- The vector of the basis `1`. -/
theorem unitBasis_apply (i : (𝟙_ (RMat ℂ)).ι) : unitBasis i = 1 :=
  Module.Basis.singleton_apply PUnit ℂ i

/-- The matrix of the left unit law of tensor products. -/
theorem mat_lid : mat (tensorBasis unitBasis b) b (TensorProduct.lid ℂ M).toLinearMap =
    (λ_ X).hom :=
  mat_eq_perm _ _ _ _ fun p => by
    rw [tensorBasis_apply, unitBasis_apply]
    exact (TensorProduct.lid_tmul _ _).trans (one_smul ℂ _)

/-- The matrix of the right unit law of tensor products. -/
theorem mat_rid : mat (tensorBasis b unitBasis) b (TensorProduct.rid ℂ M).toLinearMap =
    (ρ_ X).hom :=
  mat_eq_perm _ _ _ _ fun p => by
    rw [tensorBasis_apply, unitBasis_apply]
    exact (TensorProduct.rid_tmul _ _).trans (one_smul ℂ _)

end Matrix

section Words

open QuantumGroup FDComod

variable (v : ℂˣ) (n : ℕ)

/-- The braiding by the r-form itself, the reverse of the braiding of the category of the vector
representation. -/
noncomputable abbrev formBraiding : BraidedCategory (SLnVector.VectorCat v n) :=
  reverseBraiding (SLnVector.VectorCat v n)

/-- The inverse of the twist is a ribbon structure for the braiding by the r-form. -/
theorem isRibbon_symm : @TensorCat.IsRibbon (SLnVector.VectorCat v n) _ _ (formBraiding v n) _
    (SLnVector.VectorCat.twist v n).symm :=
  SLnVector.VectorCat.isRibbon_twist.symm_reverseBraiding

attribute [local instance] formBraiding

/-- The duality of the vector comodule and the comodule with the coefficients `S(x_ji)`. -/
@[instance_reducible]
noncomputable def dualPairing : ExactPairing (OqSL.vectorComodule (v ^ (2 * n)) n)
    (ofMatrix (fun i j => HopfAlgebra.antipode ℂ (OqSL.x (q := v ^ (2 * n)) j i))
      (VerlindeSL.isComatrix_x (n := n)).transpose_antipode) :=
  have hx := VerlindeSL.isComatrix_x (q := v ^ (2 * n)) (n := n)
  exactPairingOfMatrix _ _ hx hx.transpose_antipode hx.sum_mul_antipode hx.sum_antipode_mul

/-- The dual of the vector comodule. -/
noncomputable abbrev dualStrand : SLnVector.VectorCat v n := ⟨_, .dual (dualPairing v n)⟩

/-- The comodule of a word in the two directions of a strand. -/
@[reducible] noncomputable def comodule : Word Bool → SLnVector.VectorCat v n
  | .unit => 𝟙_ _
  | .gen true => SLnVector.VectorCat.strand v n
  | .gen false => dualStrand v n
  | .tensor l r => comodule l ⊗ comodule r

/-- The basis of the dual of the vector comodule. -/
noncomputable def dualBasis : Module.Basis (Fin n) ℂ (Fin n → ℂ) :=
  ((Pi.basisFun ℂ (Fin n)).reindex Fin.revPerm).unitsSMul fun a => (wallConst v a.rev)⁻¹

/-- The basis of the comodule of a word. -/
noncomputable def wordBasis : ∀ w : Word Bool,
    Module.Basis ((vectorBraiding (R := ℂ) n v).val w).ι ℂ (comodule v n w).obj
  | .unit => unitBasis
  | .gen true => Pi.basisFun ℂ (Fin n)
  | .gen false => dualBasis v n
  | .tensor l r => tensorBasis (wordBasis l) (wordBasis r)

variable {v n}

/-- The matrix of a map of comodules of words. -/
noncomputable def wordMat {u w : Word Bool} (f : comodule v n u ⟶ comodule v n w) :
    (vectorBraiding (R := ℂ) n v).val u ⟶ (vectorBraiding n v).val w :=
  mat (wordBasis v n u) (wordBasis v n w) (Hom.toLinearMap f.hom)

/-- The matrix of an identity. -/
theorem wordMat_id (u : Word Bool) : wordMat (𝟙 (comodule v n u)) = 𝟙 _ := mat_id _

/-- The matrix of a composite. -/
theorem wordMat_comp {u w z : Word Bool} (f : comodule v n u ⟶ comodule v n w)
    (g : comodule v n w ⟶ comodule v n z) : wordMat (f ≫ g) = wordMat f ≫ wordMat g :=
  mat_comp _ _ _ _ _

/-- The matrix of a tensor product. -/
theorem wordMat_tensorHom {u w u' w' : Word Bool} (f : comodule v n u ⟶ comodule v n w)
    (g : comodule v n u' ⟶ comodule v n w') :
    wordMat (u := .tensor u u') (w := .tensor w w') (f ⊗ₘ g) = wordMat f ⊗ₘ wordMat g :=
  mat_map _ _ _ _ _ _

/-- The matrix of a tensor product with a comodule on the right. -/
theorem wordMat_whiskerRight {u w : Word Bool} (f : comodule v n u ⟶ comodule v n w)
    (z : Word Bool) : wordMat (u := .tensor u z) (w := .tensor w z) (f ▷ comodule v n z) =
      wordMat f ▷ _ := by
  refine (mat_map _ _ _ _ _ _).trans ?_
  rw [← tensorHom_id]
  exact congrArg _ (mat_id _)

/-- The matrix of a tensor product with a comodule on the left. -/
theorem wordMat_whiskerLeft (z : Word Bool) {u w : Word Bool}
    (f : comodule v n u ⟶ comodule v n w) :
    wordMat (u := .tensor z u) (w := .tensor z w) (comodule v n z ◁ f) = _ ◁ wordMat f := by
  refine (mat_map _ _ _ _ _ _).trans ?_
  rw [← id_tensorHom]
  exact congrArg (· ⊗ₘ _) (mat_id _)

/-- The matrix of an associator. -/
theorem wordMat_associator (u w z : Word Bool) :
    wordMat (u := .tensor (.tensor u w) z) (w := .tensor u (.tensor w z))
      (α_ (comodule v n u) (comodule v n w) (comodule v n z)).hom = (α_ _ _ _).hom :=
  mat_assoc _ _ _

/-- The matrix of a left unitor. -/
theorem wordMat_leftUnitor (u : Word Bool) :
    wordMat (u := .tensor .unit u) (w := u) (λ_ (comodule v n u)).hom = (λ_ _).hom :=
  mat_lid _

/-- The matrix of a right unitor. -/
theorem wordMat_rightUnitor (u : Word Bool) :
    wordMat (u := .tensor u .unit) (w := u) (ρ_ (comodule v n u)).hom = (ρ_ _).hom :=
  mat_rid _

/-- The braiding of two strands is a crossing. -/
theorem wordMat_braiding_strand :
    wordMat (u := .tensor (.gen true) (.gen true)) (w := .tensor (.gen true) (.gen true))
      (β_ (comodule v n (.gen true)) (comodule v n (.gen true))).hom =
      (SLnSkein.crossing v true true).hom := by
  ext p q
  let b : Module.Basis (Fin n) ℂ (Fin n → ℂ) := Pi.basisFun ℂ (Fin n)
  have hp : (tensorBasis (X := strandObj ℂ n) (Z := strandObj ℂ n) b b) p =
      (Pi.single p.1 1 : Fin n → ℂ) ⊗ₜ[ℂ] (Pi.single p.2 1 : Fin n → ℂ) := by
    rw [tensorBasis_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  have h := congrArg (fun t => (tensorBasis (X := strandObj ℂ n) (Z := strandObj ℂ n) b b).repr t q)
    (SLnVector.VectorCat.braiding_inv_strand v n true p.1 p.2)
  rw [← hp] at h
  refine h.trans ?_
  have hc : (SLnVector.crossing v n true true).val q.swap p.swap =
      (SLnSkein.crossing v true true).hom p q :=
    (crossing_hom_apply v true true q p).symm.trans (crossWeight_comm v true true _ _ _ _)
  refine Eq.trans ?_ hc
  rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single q.swap]
  · rw [map_smul, Finsupp.smul_apply, tensorBasis_repr]
    simp [b]
    rfl
  · intro x _ hx
    rw [map_smul, Finsupp.smul_apply, tensorBasis_repr]
    simp only [b, Pi.basisFun_repr, Pi.single_apply]
    by_cases h1 : q.1 = x.2
    · by_cases h2 : q.2 = x.1
      · exact absurd (Prod.ext h2.symm h1.symm) hx
      · simp [h2]
    · simp [h1]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coordinates in the basis of the dual of the vector comodule. -/
theorem dualBasis_repr (f : Fin n → ℂ) (a : Fin n) :
    (dualBasis v n).repr f a = wallConst v a.rev * f a.rev := by
  rw [dualBasis, Module.Basis.repr_unitsSMul]
  simp [Units.smul_def]

/-- The unit of the duality of the vector comodule. -/
noncomputable def coev : comodule v n .unit ⟶ comodule v n (.tensor (.gen true) (.gen false)) :=
  ObjectProperty.homMk (dualPairing v n).coevaluation'

/-- The matrix of the unit of the duality is a turn. -/
theorem wordMat_coev : wordMat (coev (v := v) (n := n)) = SLnSkein.cupMat v := by
  ext p q
  change (tensorBasis (X := strandObj ℂ n) (Z := strandObj ℂ n) (Pi.basisFun ℂ (Fin n))
    (dualBasis v n)).repr (LinearMap.toSpanSingleton ℂ _ (coevVec ℂ n) (unitBasis p)) q = _
  rw [unitBasis_apply, LinearMap.toSpanSingleton_apply, one_smul, coevVec, map_sum,
    Finsupp.finsetSum_apply]
  simp only [tensorBasis_repr, dualBasis_repr, Pi.basisFun_repr, Pi.single_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  change _ = if q.2 = q.1.rev then (wallConst v q.1 : ℂ) else 0
  obtain ⟨a, c⟩ := q
  change (if a = Fin.rev c then (wallConst v (Fin.rev c) : ℂ) else 0) =
    if c = Fin.rev a then (wallConst v a : ℂ) else 0
  by_cases h : c = Fin.rev a
  · simp [h]
  · rw [if_neg h, if_neg fun h' => h (by rw [h', Fin.rev_rev])]

/-- The matrix of an inverse. -/
theorem wordMat_inv {u w : Word Bool} (e : comodule v n u ≅ comodule v n w)
    (E : (vectorBraiding (R := ℂ) n v).val u ≅ (vectorBraiding n v).val w)
    (h : wordMat e.hom = E.hom) : wordMat e.inv = E.inv := by
  rw [← cancel_mono E.hom, E.inv_hom_id, ← h, ← wordMat_comp, e.inv_hom_id, wordMat_id]

/-- The matrix of an inverse associator. -/
theorem wordMat_associator_inv (u w z : Word Bool) :
    wordMat (u := .tensor u (.tensor w z)) (w := .tensor (.tensor u w) z)
      (α_ (comodule v n u) (comodule v n w) (comodule v n z)).inv = (α_ _ _ _).inv :=
  wordMat_inv (u := .tensor (.tensor u w) z) (w := .tensor u (.tensor w z)) (α_ _ _ _) (α_ _ _ _)
    (wordMat_associator u w z)

/-- The matrix of an inverse left unitor. -/
theorem wordMat_leftUnitor_inv (u : Word Bool) :
    wordMat (u := u) (w := .tensor .unit u) (λ_ (comodule v n u)).inv = (λ_ _).inv :=
  wordMat_inv (u := .tensor .unit u) (w := u) (λ_ _) (λ_ _) (wordMat_leftUnitor u)

/-- The matrix of an inverse right unitor. -/
theorem wordMat_rightUnitor_inv (u : Word Bool) :
    wordMat (u := u) (w := .tensor u .unit) (ρ_ (comodule v n u)).inv = (ρ_ _).inv :=
  wordMat_inv (u := .tensor u .unit) (w := u) (ρ_ _) (ρ_ _) (wordMat_rightUnitor u)

/-- The matrix of the braiding of the comodules of two words. -/
noncomputable def braidMat (u w : Word Bool) :
    (vectorBraiding (R := ℂ) n v).val u ⊗ (vectorBraiding n v).val w ≅
      (vectorBraiding n v).val w ⊗ (vectorBraiding n v).val u where
  hom := wordMat (u := .tensor u w) (w := .tensor w u) (β_ (comodule v n u) (comodule v n w)).hom
  inv := wordMat (u := .tensor w u) (w := .tensor u w) (β_ (comodule v n u) (comodule v n w)).inv
  hom_inv_id := by rw [← wordMat_comp, Iso.hom_inv_id, wordMat_id]
  inv_hom_id := by rw [← wordMat_comp, Iso.inv_hom_id, wordMat_id]

/-- The braiding past a tensor product on the left. -/
theorem braidMat_tensor_left (u w z : Word Bool) :
    (braidMat (v := v) (n := n) (.tensor u w) z).hom = (α_ _ _ _).hom ≫
      _ ◁ (braidMat w z).hom ≫ (α_ _ _ _).inv ≫ (braidMat u z).hom ▷ _ ≫ (α_ _ _ _).hom := by
  refine (congrArg (wordMat (u := .tensor (.tensor u w) z) (w := .tensor z (.tensor u w)))
    (BraidedCategory.braiding_tensor_left_hom (comodule v n u) (comodule v n w)
      (comodule v n z))).trans ?_
  rw [wordMat_comp (w := .tensor u (.tensor w z)), wordMat_comp (w := .tensor u (.tensor z w)),
    wordMat_comp (w := .tensor (.tensor u z) w), wordMat_comp (w := .tensor (.tensor z u) w),
    wordMat_associator, wordMat_associator, wordMat_associator_inv,
    wordMat_whiskerLeft (v := v) (n := n) u (u := .tensor w z) (w := .tensor z w),
    wordMat_whiskerRight (v := v) (n := n) (u := .tensor u z) (w := .tensor z u)]
  rfl

/-- The braiding past a tensor product on the right. -/
theorem braidMat_tensor_right (u w z : Word Bool) :
    (braidMat (v := v) (n := n) u (.tensor w z)).hom = (α_ _ _ _).inv ≫
      (braidMat u w).hom ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ (braidMat u z).hom ≫ (α_ _ _ _).inv := by
  refine (congrArg (wordMat (u := .tensor u (.tensor w z)) (w := .tensor (.tensor w z) u))
    (BraidedCategory.braiding_tensor_right_hom (comodule v n u) (comodule v n w)
      (comodule v n z))).trans ?_
  rw [wordMat_comp (w := .tensor (.tensor u w) z), wordMat_comp (w := .tensor (.tensor w u) z),
    wordMat_comp (w := .tensor w (.tensor u z)), wordMat_comp (w := .tensor w (.tensor z u)),
    wordMat_associator, wordMat_associator_inv, wordMat_associator_inv,
    wordMat_whiskerLeft (v := v) (n := n) w (u := .tensor u z) (w := .tensor z u),
    wordMat_whiskerRight (v := v) (n := n) (u := .tensor u w) (w := .tensor w u)]
  rfl

/-- The braiding past the unit on the left. -/
theorem braidMat_unit_left (u : Word Bool) :
    (braidMat (v := v) (n := n) .unit u).hom = (λ_ _).hom ≫ (ρ_ _).inv := by
  refine (congrArg (wordMat (u := .tensor .unit u) (w := .tensor u .unit))
    (braiding_tensorUnit_left (comodule v n u))).trans ?_
  rw [wordMat_comp (w := u), wordMat_leftUnitor, wordMat_rightUnitor_inv]

/-- The braiding past the unit on the right. -/
theorem braidMat_unit_right (u : Word Bool) :
    (braidMat (v := v) (n := n) u .unit).hom = (ρ_ _).hom ≫ (λ_ _).inv := by
  refine (congrArg (wordMat (u := .tensor u .unit) (w := .tensor .unit u))
    (braiding_tensorUnit_right (comodule v n u))).trans ?_
  rw [wordMat_comp (w := u), wordMat_rightUnitor, wordMat_leftUnitor_inv]

/-- The braiding is natural on the left. -/
theorem braidMat_naturality_left {u w : Word Bool} (f : comodule v n u ⟶ comodule v n w)
    (z : Word Bool) : wordMat f ▷ _ ≫ (braidMat w z).hom = (braidMat u z).hom ≫ _ ◁ wordMat f := by
  have h := congrArg (wordMat (u := .tensor u z) (w := .tensor z w))
    (BraidedCategory.braiding_naturality_left f (comodule v n z))
  rw [wordMat_comp (w := .tensor w z), wordMat_comp (w := .tensor z u), wordMat_whiskerLeft,
    wordMat_whiskerRight] at h
  exact h

/-- The braiding is natural on the right. -/
theorem braidMat_naturality_right (z : Word Bool) {u w : Word Bool}
    (f : comodule v n u ⟶ comodule v n w) :
    _ ◁ wordMat f ≫ (braidMat z w).hom = (braidMat z u).hom ≫ wordMat f ▷ _ := by
  have h := congrArg (wordMat (u := .tensor z u) (w := .tensor w z))
    (BraidedCategory.braiding_naturality_right (comodule v n z) f)
  rw [wordMat_comp (w := .tensor z w), wordMat_comp (w := .tensor u z), wordMat_whiskerLeft,
    wordMat_whiskerRight] at h
  exact h

/-- A map of two strands is determined by its composite with a turn. -/
theorem eq_of_cup {g g' : strandObj ℂ n ⊗ strandObj ℂ n ⟶ strandObj ℂ n ⊗ strandObj ℂ n}
    (h : SLnSkein.cupMat v ▷ strandObj ℂ n ≫ (α_ _ _ _).hom ≫ strandObj ℂ n ◁ g =
      SLnSkein.cupMat v ▷ strandObj ℂ n ≫ (α_ _ _ _).hom ≫ strandObj ℂ n ◁ g') : g = g' := by
  have key (f : strandObj ℂ n ⊗ strandObj ℂ n ⟶ strandObj ℂ n ⊗ strandObj ℂ n)
      (p q : Fin n × Fin n) : (SLnSkein.cupMat v ▷ strandObj ℂ n ≫ (α_ _ _ _).hom ≫
        strandObj ℂ n ◁ f) (PUnit.unit, p.2) (p.1.rev, q) = wallConst v p.1.rev * f p q := by
    rw [RMat.whiskerRight_comp_apply, RMat.sum_tensorObj]
    simp only [RMat.associator_comp_apply, RMat.whiskerLeft_apply]
    simp only [mul_ite, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e (x : Fin n) : SLnSkein.cupMat v PUnit.unit (p.1.rev, x) * f (x, p.2) q =
        if x = p.1 then (wallConst v p.1.rev : ℂ) * f p q else 0 := by
      rw [SLnSkein.cupMat]
      simp only [Fin.rev_rev]
      split_ifs with hx
      · rw [hx]
      · rw [zero_mul]
    exact (Finset.sum_congr rfl fun x _ => e x).trans (by simp)
  ext p q
  have h' := congrFun (congrFun h (PUnit.unit, p.2)) (Fin.rev p.1, q)
  rw [key g p q, key g' p q] at h'
  exact (wallConst v (Fin.rev p.1)).isUnit.mul_left_cancel h'

/-- The crossings of a strand with the two ends of a turn determine each other. -/
theorem braidMat_gen_left (z : Bool)
    (h : (braidMat (v := v) (n := n) (.gen true) (.gen z)).hom = (SLnSkein.crossing v true z).hom) :
    (braidMat (v := v) (n := n) (.gen false) (.gen z)).hom = (SLnSkein.crossing v false z).hom := by
  have h1 := braidMat_naturality_left (coev (v := v) (n := n)) (.gen z)
  have h2 := (isNatural_cupMat (n := n) v true).right z
  rw [wordMat_coev, braidMat_tensor_left, braidMat_unit_left, h] at h1
  simp only [GenBraiding.braidR, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h2
  refine eq_of_cup (v := v) ?_
  have h3 := h1.trans h2.symm
  refine (cancel_mono ((α_ (strandObj ℂ n) (strandObj ℂ n) (strandObj ℂ n)).inv ≫
    (SLnSkein.crossing v true z).hom ▷ strandObj ℂ n ≫ (α_ _ _ _).hom)).1 ?_
  simp only [Category.assoc]
  exact h3

/-- The crossings of a strand with the two ends of a turn determine each other. -/
theorem braidMat_gen_right (z : Bool)
    (h : (braidMat (v := v) (n := n) (.gen z) (.gen true)).hom = (SLnSkein.crossing v z true).hom) :
    (braidMat (v := v) (n := n) (.gen z) (.gen false)).hom = (SLnSkein.crossing v z false).hom := by
  have h1 := braidMat_naturality_right (.gen z) (coev (v := v) (n := n))
  have h2 := (isNatural_cupMat (n := n) v true).left z
  rw [wordMat_coev, braidMat_tensor_right, braidMat_unit_right, h] at h1
  simp only [GenBraiding.braidL, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at h2
  have key (g : strandObj ℂ n ⊗ strandObj ℂ n ≅ strandObj ℂ n ⊗ strandObj ℂ n)
      (hg : strandObj ℂ n ◁ SLnSkein.cupMat v ≫ (α_ _ _ _).inv ≫
        (SLnSkein.crossing v z true).hom ▷ strandObj ℂ n ≫ (α_ _ _ _).hom ≫
          strandObj ℂ n ◁ g.hom ≫ (α_ _ _ _).inv =
            ((ρ_ _).hom ≫ (λ_ _).inv) ≫ SLnSkein.cupMat v ▷ strandObj ℂ n) :
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ SLnSkein.cupMat v ▷ strandObj ℂ n ≫ (α_ _ _ _).hom ≫
        strandObj ℂ n ◁ g.inv = strandObj ℂ n ◁ SLnSkein.cupMat v ≫ (α_ _ _ _).inv ≫
          (SLnSkein.crossing v z true).hom ▷ strandObj ℂ n ≫ (α_ _ _ _).hom := by
    rw [← Category.assoc, ← hg]
    simp
  have h3 : (braidMat (v := v) (n := n) (.gen z) (.gen false)) = SLnSkein.crossing v z false := by
    refine Iso.ext_inv (eq_of_cup (v := v) ?_)
    refine (cancel_epi ((ρ_ (strandObj ℂ n)).hom ≫ (λ_ (strandObj ℂ n)).inv)).1 ?_
    exact (key _ h1).trans (key _ h2).symm
  rw [h3]

/-- The braiding of two strands of any directions is their crossing. -/
theorem braidMat_gen (x y : Bool) :
    (braidMat (v := v) (n := n) (.gen x) (.gen y)).hom = (SLnSkein.crossing v x y).hom := by
  have h : ∀ y, (braidMat (v := v) (n := n) (.gen true) (.gen y)).hom =
      (SLnSkein.crossing v true y).hom
    | true => wordMat_braiding_strand
    | false => braidMat_gen_right true wordMat_braiding_strand
  cases x
  · exact braidMat_gen_left y (h y)
  · exact h y

/-- The braiding past a strand in the category of words. -/
theorem braidR_eq : ∀ (u : Word Bool) (a : Bool),
    ((vectorBraiding (R := ℂ) n v).braidR u a).hom = (braidMat u (.gen a)).hom
  | .unit, a => (braidMat_unit_left (.gen a)).symm
  | .gen c, a => (braidMat_gen c a).symm
  | .tensor l r, a => by
    rw [braidMat_tensor_left, ← braidR_eq l, ← braidR_eq r]
    rfl

/-- The braiding in the category of words. -/
theorem braid_eq (u : Word Bool) : ∀ w : Word Bool,
    ((vectorBraiding (R := ℂ) n v).braid u w).hom = (braidMat u w).hom
  | .unit => (braidMat_unit_right u).symm
  | .gen a => braidR_eq u a
  | .tensor l r => by
    rw [braidMat_tensor_right, ← braid_eq u l, ← braid_eq u r]
    rfl

/-- The matrix of a map of comodules is natural. -/
theorem isNatural_wordMat {u w : Word Bool} (f : comodule v n u ⟶ comodule v n w) :
    (vectorBraiding (R := ℂ) n v).IsNatural (wordMat f) where
  right a := by
    rw [braidR_eq, braidR_eq]
    exact braidMat_naturality_left f (.gen a)
  left a := by
    rw [← GenBraiding.braid_gen_left, ← GenBraiding.braid_gen_left, braid_eq, braid_eq]
    exact braidMat_naturality_right (.gen a) f

/-- The matrix of a multiple. -/
theorem wordMat_smul {u w : Word Bool} (a : ℂ) (f : comodule v n u ⟶ comodule v n w) :
    wordMat (a • f) = a • wordMat f := by
  ext i j
  rw [RMat.smul_apply]
  change (wordBasis v n w).repr (a • Hom.toLinearMap f.hom (wordBasis v n u i)) j = _
  rw [map_smul]
  rfl

/-- The twist of a strand in the category of words, from its value. -/
theorem twist_gen_eq (x : Bool) (h : ∀ [NeZero n],
    (SLnVector.VectorCat.twist v n).inv.app (comodule v n (.gen x)) =
      (SLnVector.twist v n : ℂ) • 𝟙 _) :
    ((vectorBraiding (R := ℂ) n v).twist (.gen x)).hom =
      wordMat ((SLnVector.VectorCat.twist v n).inv.app (comodule v n (.gen x))) := by
  rcases n with _ | n
  · exact RMat.hom_ext fun p => Fin.elim0 p
  · rw [h, wordMat_smul]
    refine (vectorBraiding_t v x).trans ?_
    exact congrArg _ (wordMat_id (v := v) (n := n + 1) (.gen x)).symm

/-- The twist in the category of words is the inverse of the twist of the comodules. -/
theorem twist_eq : ∀ u : Word Bool, ((vectorBraiding (R := ℂ) n v).twist u).hom =
    wordMat ((SLnVector.VectorCat.twist v n).inv.app (comodule v n u))
  | .unit => by
    have h : (SLnVector.VectorCat.twist v n).inv.app (𝟙_ _) = 𝟙 _ :=
      ObjectProperty.hom_ext _ (SLnVector.signedKink_unit _)
    exact (wordMat_id (v := v) (n := n) .unit).symm.trans
      (congrArg (wordMat (u := .unit) (w := .unit)) h.symm)
  | .gen true => twist_gen_eq true SLnVector.VectorCat.twist_inv_strand
  | .gen false => twist_gen_eq false (SLnVector.VectorCat.twist_inv_dual (dualPairing v n))
  | .tensor l r => by
    have h := (isRibbon_symm v n).1 (comodule v n l) (comodule v n r)
    refine Eq.trans ?_ (congrArg (wordMat (u := .tensor l r) (w := .tensor l r)) h.symm)
    rw [wordMat_comp (w := .tensor r l), wordMat_comp (w := .tensor l r), wordMat_tensorHom]
    change (GenBraiding.braid _ l r).hom ≫ (GenBraiding.braid _ r l).hom ≫
      ((GenBraiding.twist _ l).hom ⊗ₘ (GenBraiding.twist _ r).hom) = _
    rw [braid_eq, braid_eq, twist_eq l, twist_eq r]
    rfl

end Words

end Published3.Links.SLnVector
