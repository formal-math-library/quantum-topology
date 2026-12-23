import Canon.Bridge.Proofs.QuantumLie.Antipode
import Canon.Lemmas.QuantumGroup.UqAtEquiv
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic

/-!
# Drinfeld–Jimbo quantum groups by matrices and by root data

`QuantumGroup.DrinfeldJimbo k A P C` is given by integer matrices: the Gram matrix `A` of the
simple roots, the pairings `P` of a basis of a lattice with the simple roots and the coordinates
`C` of the simple roots in that basis; its parameter is the variable `v` of `k(v)`.
`Canon.QuantumGroup R q` is given by a root datum `R` with any lattice and has any unit `q` of any
field as parameter.  The first is the second for the lattices with a finite basis and `q = v`.

## Main results

* `SharedLemmasB.DrinfeldJimbo.equiv`: the isomorphism, with its values `equiv_E`, `equiv_F` and
  `equiv_K` on the generators.
* `SharedLemmasB.DrinfeldJimbo.map_positivePart`, `SharedLemmasB.DrinfeldJimbo.map_negativePart`: it
  matches the positive and the negative parts.
* `SharedLemmasB.DrinfeldJimbo.forall_rel_iff_quantumGroupRel`: the two lists of relations agree.
* `SharedLemmasB.DrinfeldJimbo.exists_equiv_uqRoot`,
  `SharedLemmasB.DrinfeldJimbo.exists_equiv_uqSimplyConnected`: the cases of the root lattice and of
  the weight lattice.
-/

noncomputable section

open QuantumGroup (ratParam)
open scoped Matrix

namespace SharedLemmasB.DrinfeldJimbo

variable {I κ X : Type*} {D : Canon.CartanDatum I} [AddCommGroup X] (R : Canon.RootDatum D X)
  (b : Module.Basis κ ℤ X) (k : Type*) [Field k]

/-- The Gram matrix `(αᵢ, αⱼ) = dᵢ aᵢⱼ` of the simple roots of a Cartan datum. -/
def gram (D : Canon.CartanDatum I) : Matrix I I ℤ := Matrix.of D.dot

/-- The pairings of the members of a basis of the lattice with the simple roots. -/
def pairing : Matrix κ I ℤ := Matrix.of fun m i => D.d i * R.coroot i (b m)

/-- Half the square length of a simple root is its symmetriser. -/
theorem gram_self_div_two (i : I) : gram D i i / 2 = D.d i := by
  simp [gram]

/-- The Cartan integers, computed from the Gram matrix. -/
theorem two_mul_gram_div (i j : I) : 2 * gram D i j / gram D i i = D.a i j := by
  have h : (2 * (D.d i : ℤ)) ≠ 0 := by have := D.d_pos i; omega
  rw [gram, Matrix.of_apply, Matrix.of_apply, Canon.CartanDatum.dot_self, Canon.CartanDatum.dot,
    ← mul_assoc, Int.mul_ediv_cancel_left _ h]

/-- The quantum Serre elements agree. -/
theorem serre_eq_quantumSerre {B : Type*} [Ring B] [Algebra (RatFunc k) B] (x : I → B) (i j : I) :
    QuantumGroup.DrinfeldJimbo.serre k (gram D) x i j = D.quantumSerre (ratParam k) x i j := by
  simp only [QuantumGroup.DrinfeldJimbo.serre, Canon.CartanDatum.quantumSerre, two_mul_gram_div,
    gram_self_div_two, zpow_natCast, QuantumGroup.Uq.balancedBinomial_natCast,
    QuantumGroup.qBinom_eq_qBinomial]

variable [Fintype κ]

/-- The coordinates of the simple roots in a basis of the lattice. -/
def rootCoords : Matrix I κ ℤ := Matrix.of fun i => b.equivFun (R.root i)

/-- A row of the matrix of coordinates. -/
theorem rootCoords_apply (i : I) : rootCoords R b i = b.equivFun (R.root i) := rfl

/-- The pairing of an element of the lattice with a simple root, computed from its coordinates. -/
theorem vecMul_pairing (μ : κ → ℤ) (i : I) :
    (μ ᵥ* pairing R b) i = D.d i * R.coroot i (b.equivFun.symm μ) := by
  simp only [Matrix.vecMul, dotProduct, pairing, Matrix.of_apply, Module.Basis.equivFun_symm_apply,
    map_sum, map_zsmul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

variable [DecidableEq I]

/-- The map of the quantum group of the matrices to that of the root datum that matches the
generators. -/
def toRootDatum :
    QuantumGroup.DrinfeldJimbo k (gram D) (pairing R b) (rootCoords R b) →ₐ[RatFunc k]
      Canon.QuantumGroup R (ratParam k) :=
  RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) fun
    | .E i => Canon.QuantumGroup.E i
    | .F i => Canon.QuantumGroup.F i
    | .K μ => Canon.QuantumGroup.K (b.equivFun.symm μ), by
    intro x y h
    cases h with
    | K_zero => simp
    | K_add μ ν =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, Canon.QuantumGroup.K_mul_K, map_add]
    | K_E μ i => simp [vecMul_pairing, Canon.QuantumGroup.K_mul_E]
    | K_F μ i => simp [vecMul_pairing, Canon.QuantumGroup.K_mul_F]
    | E_F i j =>
      split_ifs with h
      · subst h
        simp [gram_self_div_two, Canon.QuantumGroup.E_mul_F_self, rootCoords_apply,
          Canon.QuantumGroup.Ki_eq]
      · simp [Canon.QuantumGroup.E_mul_F_of_ne h]
    | serre_E i j h =>
      rw [serre_eq_quantumSerre, Canon.CartanDatum.map_quantumSerre]
      simpa using Canon.QuantumGroup.quantumSerre_E (R := R) (q := ratParam k) h
    | serre_F i j h =>
      rw [serre_eq_quantumSerre, Canon.CartanDatum.map_quantumSerre]
      simpa using Canon.QuantumGroup.quantumSerre_F (R := R) (q := ratParam k) h⟩

/-- Elements of the free algebra that are related are equal in the quantum group of the
matrices. -/
theorem mk_eq_of_rel {x y : FreeAlgebra (RatFunc k) (QuantumGroup.DrinfeldJimbo.Generator I κ)}
    (h : QuantumGroup.DrinfeldJimbo.Rel k (gram D) (pairing R b) (rootCoords R b) x y) :
    (RingQuot.mkAlgHom (RatFunc k) _ x :
      QuantumGroup.DrinfeldJimbo k (gram D) (pairing R b) (rootCoords R b)) =
    RingQuot.mkAlgHom (RatFunc k) _ y :=
  RingQuot.mkAlgHom_rel (RatFunc k) h

/-- The map of the quantum group of a root datum to that of the matrices that matches the
generators. -/
def ofRootDatum : Canon.QuantumGroup R (ratParam k) →ₐ[RatFunc k]
    QuantumGroup.DrinfeldJimbo k (gram D) (pairing R b) (rootCoords R b) :=
  Canon.QuantumGroup.lift QuantumGroup.DrinfeldJimbo.E QuantumGroup.DrinfeldJimbo.F
    (fun γ => QuantumGroup.DrinfeldJimbo.K (b.equivFun γ)) fun x y h => by
    cases h with
    | K_zero => simpa using mk_eq_of_rel R b k .K_zero
    | K_add γ δ => simpa using mk_eq_of_rel R b k (.K_add (b.equivFun γ) (b.equivFun δ))
    | K_mul_E γ i =>
      simpa [vecMul_pairing] using mk_eq_of_rel R b k (.K_E (b.equivFun γ) i)
    | K_mul_F γ i =>
      simpa [vecMul_pairing] using mk_eq_of_rel R b k (.K_F (b.equivFun γ) i)
    | E_mul_F_self i =>
      simpa [gram_self_div_two, rootCoords_apply] using mk_eq_of_rel R b k (.E_F i i)
    | E_mul_F_ne i j h => simpa [h, sub_eq_zero] using mk_eq_of_rel R b k (.E_F i j)
    | serre_E i j h =>
      have := mk_eq_of_rel R b k (.serre_E i j h)
      rwa [serre_eq_quantumSerre, Canon.CartanDatum.map_quantumSerre, map_zero] at this
    | serre_F i j h =>
      have := mk_eq_of_rel R b k (.serre_F i j h)
      rwa [serre_eq_quantumSerre, Canon.CartanDatum.map_quantumSerre, map_zero] at this

/-- The value of `toRootDatum` on the torus. -/
theorem toRootDatum_K (μ : κ → ℤ) : toRootDatum R b k (QuantumGroup.DrinfeldJimbo.K μ) =
    Canon.QuantumGroup.K (b.equivFun.symm μ) := by
  simp [toRootDatum]

/-- **The two quantum groups agree.**  For a root datum with a finite basis of its lattice, the
quantum group of the matrices of the datum is that of the datum at the variable `v` of `k(v)`. -/
def equiv :
    QuantumGroup.DrinfeldJimbo k (gram D) (pairing R b) (rootCoords R b) ≃ₐ[RatFunc k]
      Canon.QuantumGroup R (ratParam k) :=
  AlgEquiv.ofAlgHom (toRootDatum R b k) (ofRootDatum R b k)
    (Canon.QuantumGroup.algHom_ext (fun i => by simp [toRootDatum, ofRootDatum])
      (fun i => by simp [toRootDatum, ofRootDatum]) fun γ => by
        rw [AlgHom.comp_apply, ofRootDatum, Canon.QuantumGroup.lift_K, toRootDatum_K,
          LinearEquiv.symm_apply_apply, AlgHom.id_apply])
    (RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a => by
      cases a with
      | E i => simp [toRootDatum, ofRootDatum]
      | F i => simp [toRootDatum, ofRootDatum]
      | K μ =>
        exact (congrArg (ofRootDatum R b k) (toRootDatum_K R b k μ)).trans
          ((Canon.QuantumGroup.lift_K ..).trans
            (congrArg QuantumGroup.DrinfeldJimbo.K (b.equivFun.apply_symm_apply μ))))))

/-- The isomorphism matches the generators `E i`. -/
theorem equiv_E (i : I) :
    equiv R b k (QuantumGroup.DrinfeldJimbo.E i) = Canon.QuantumGroup.E i := by
  simp [equiv, toRootDatum]

/-- The isomorphism matches the generators `F i`. -/
theorem equiv_F (i : I) :
    equiv R b k (QuantumGroup.DrinfeldJimbo.F i) = Canon.QuantumGroup.F i := by
  simp [equiv, toRootDatum]

/-- The isomorphism sends `K μ` to the `K` of the element of the lattice with coordinates `μ`. -/
theorem equiv_K (μ : κ → ℤ) :
    equiv R b k (QuantumGroup.DrinfeldJimbo.K μ) = Canon.QuantumGroup.K (∑ m, μ m • b m) :=
  (toRootDatum_K R b k μ).trans (congrArg _ (b.equivFun_symm_apply μ))

/-- The isomorphism matches the positive parts. -/
theorem map_positivePart :
    (QuantumGroup.DrinfeldJimbo.positivePart k (gram D) (pairing R b) (rootCoords R b)).map
      (equiv R b k).toAlgHom = Canon.QuantumGroup.positivePart R (ratParam k) := by
  rw [QuantumGroup.DrinfeldJimbo.positivePart, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg (fun f : I → Canon.QuantumGroup R (ratParam k) =>
    Algebra.adjoin (RatFunc k) (Set.range f)) (funext (equiv_E R b k))

/-- The isomorphism matches the negative parts. -/
theorem map_negativePart :
    (QuantumGroup.DrinfeldJimbo.negativePart k (gram D) (pairing R b) (rootCoords R b)).map
      (equiv R b k).toAlgHom = Canon.QuantumGroup.negativePart R (ratParam k) := by
  rw [QuantumGroup.DrinfeldJimbo.negativePart, AlgHom.map_adjoin, ← Set.range_comp]
  exact congrArg (fun f : I → Canon.QuantumGroup R (ratParam k) =>
    Algebra.adjoin (RatFunc k) (Set.range f)) (funext (equiv_F R b k))

/-- **One list of relations.**  Elements of an algebra satisfy the relations of the matrices of a
root datum exactly when they satisfy the relations of the datum. -/
theorem forall_rel_iff_quantumGroupRel {B : Type*} [Ring B] [Algebra (RatFunc k) B]
    (x : QuantumGroup.DrinfeldJimbo.Generator I κ → B) :
    (∀ ⦃u v⦄, QuantumGroup.DrinfeldJimbo.Rel k (gram D) (pairing R b) (rootCoords R b) u v →
        FreeAlgebra.lift (RatFunc k) x u = FreeAlgebra.lift (RatFunc k) x v) ↔
      ∀ ⦃u v⦄, R.QuantumGroupRel (ratParam k) (fun i => x (.E i)) (fun i => x (.F i))
        (fun γ => x (.K (b.equivFun γ))) u v → u = v := by
  constructor
  · intro h u v r
    let ψ := (RingQuot.liftAlgHom (RatFunc k) ⟨FreeAlgebra.lift (RatFunc k) x, h⟩).comp
      (ofRootDatum R b k)
    have ψE : ∀ i, x (.E i) = ψ (Canon.QuantumGroup.E i) := fun i => by simp [ψ, ofRootDatum]
    have ψF : ∀ i, x (.F i) = ψ (Canon.QuantumGroup.F i) := fun i => by simp [ψ, ofRootDatum]
    have ψK : ∀ γ, x (.K (b.equivFun γ)) = ψ (Canon.QuantumGroup.K γ) := fun γ => by
      simp [ψ, ofRootDatum]
    simp only [ψE, ψF, ψK] at r
    have rel := fun {u v} r => congrArg ψ (Canon.QuantumGroup.eq_of_rel
      (R := R) (q := ratParam k) (a := u) (b := v) r)
    cases r with
    | K_zero => simp
    | K_add γ δ => simpa using rel (.K_add γ δ)
    | K_mul_E γ i => simpa using rel (.K_mul_E γ i)
    | K_mul_F γ i => simpa using rel (.K_mul_F γ i)
    | E_mul_F_self i => simpa using rel (.E_mul_F_self i)
    | E_mul_F_ne i j h => simpa using rel (.E_mul_F_ne i j h)
    | serre_E i j h =>
      simpa [Canon.CartanDatum.map_quantumSerre] using rel (.serre_E i j h)
    | serre_F i j h =>
      simpa [Canon.CartanDatum.map_quantumSerre] using rel (.serre_F i j h)
  · intro h u v r
    let φ := (Canon.QuantumGroup.lift _ _ _ h).comp (toRootDatum R b k)
    have key : FreeAlgebra.lift (RatFunc k) x = φ.comp (RingQuot.mkAlgHom (RatFunc k) _) := by
      refine FreeAlgebra.hom_ext (funext fun g => ?_)
      cases g with
      | E i => simp [φ, toRootDatum]
      | F i => simp [φ, toRootDatum]
      | K μ =>
        exact (FreeAlgebra.lift_ι_apply ..).trans
          (((congrArg (Canon.QuantumGroup.lift _ _ _ h) (toRootDatum_K R b k μ)).trans
            (Canon.QuantumGroup.lift_K ..)).trans
              (congrArg (fun ν => x (.K ν)) (b.equivFun.apply_symm_apply μ))).symm
    rw [key]
    exact congrArg φ (mk_eq_of_rel R b k r)

/-- The isomorphism for matrices that are equal to those of a root datum. -/
theorem exists_equiv_of_eq {P : Matrix κ I ℤ} {C : Matrix I κ ℤ} (hP : pairing R b = P)
    (hC : rootCoords R b = C) :
    ∃ e : QuantumGroup.DrinfeldJimbo k (gram D) P C ≃ₐ[RatFunc k]
        Canon.QuantumGroup R (ratParam k),
      (∀ i, e (QuantumGroup.DrinfeldJimbo.E i) = Canon.QuantumGroup.E i) ∧
      (∀ i, e (QuantumGroup.DrinfeldJimbo.F i) = Canon.QuantumGroup.F i) ∧
      ∀ μ, e (QuantumGroup.DrinfeldJimbo.K μ) = Canon.QuantumGroup.K (∑ m, μ m • b m) := by
  subst hP hC
  exact ⟨equiv R b k, equiv_E R b k, equiv_F R b k, equiv_K R b k⟩

variable (D) [Fintype I]

/-- **The torus on the root lattice.**  `QuantumGroup.UqRoot` of the Gram matrix is the quantum
group of the root datum on the root lattice. -/
theorem exists_equiv_uqRoot :
    ∃ e : QuantumGroup.UqRoot k (gram D) ≃ₐ[RatFunc k]
        Canon.QuantumGroup D.rootLattice (ratParam k),
      (∀ i, e (QuantumGroup.DrinfeldJimbo.E i) = Canon.QuantumGroup.E i) ∧
      (∀ i, e (QuantumGroup.DrinfeldJimbo.F i) = Canon.QuantumGroup.F i) ∧
      ∀ μ, e (QuantumGroup.DrinfeldJimbo.K μ) =
        Canon.QuantumGroup.K (∑ i, μ i • Finsupp.single i 1) := by
  simpa using exists_equiv_of_eq D.rootLattice Finsupp.basisSingleOne k
    (P := gram D) (C := 1) (by
      ext m i
      simp [pairing, gram, Canon.CartanDatum.rootLattice, Finsupp.linearCombination_single,
        Canon.CartanDatum.dot, D.symmetrizable m i])
    (by
      ext i m
      simp [rootCoords_apply, Canon.CartanDatum.rootLattice, Matrix.one_apply,
        Finsupp.single_apply])

/-- **The torus on the weight lattice.**  `QuantumGroup.UqSimplyConnected` of the Gram matrix is the
quantum group of the root datum on the weight lattice, in the basis of fundamental weights. -/
theorem exists_equiv_uqSimplyConnected :
    ∃ e : QuantumGroup.UqSimplyConnected k (gram D) ≃ₐ[RatFunc k]
        Canon.QuantumGroup D.weightLattice (ratParam k),
      (∀ i, e (QuantumGroup.DrinfeldJimbo.E i) = Canon.QuantumGroup.E i) ∧
      (∀ i, e (QuantumGroup.DrinfeldJimbo.F i) = Canon.QuantumGroup.F i) ∧
      ∀ μ, e (QuantumGroup.DrinfeldJimbo.K μ) = Canon.QuantumGroup.K μ := by
  have h (μ : I → ℤ) : ∑ i, μ i • (Pi.basisFun ℤ I) i = μ := by
    simpa using (Pi.basisFun ℤ I).sum_equivFun μ
  simpa only [h] using exists_equiv_of_eq D.weightLattice (Pi.basisFun ℤ I) k
    (P := QuantumGroup.fundamentalPairing (gram D)) (C := QuantumGroup.cartanOfGram (gram D)) (by
      ext m i
      rcases eq_or_ne m i with rfl | hmi
      · simp [pairing, gram_self_div_two, Canon.CartanDatum.weightLattice]
      · simp [pairing, Canon.CartanDatum.weightLattice, hmi, hmi.symm])
    (by
      ext i j
      have hs : 2 * gram D i j / gram D j j = D.a j i := by
        rw [show gram D i j = gram D j i from D.dot_comm i j, two_mul_gram_div]
      simp [rootCoords_apply, Canon.CartanDatum.weightLattice, QuantumGroup.cartanOfGram, hs])

end SharedLemmasB.DrinfeldJimbo
