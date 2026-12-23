/-
The action of quantum `sl₂` with divided powers on weight modules given by matrices.
-/
import Canon.Lemmas.Links3.RestrictedSl2.NaturalInvariant
import Canon.Lemmas.Tilting.Character.Basic
import Canon.Lemmas.Tilting.HighestRootInvariants
import Canon.Lemmas.Tilting.Ribbon.HighestWeightTensor
import Canon.QuantumSl2.Lusztig

/-!
# Weight modules with divided powers as representations of the restricted quantum group

A weight module of quantum `sl₂` with divided powers, `QuantumSl2.LusztigModule`, is given by the
matrices of `E^(r)` and `F^(r)` in a weight basis.  It is a module of the restricted quantum group
when this acts on the column vectors by these matrices and the basis vectors have their weights.
There is at most one such action, and the homomorphisms of representations are the morphisms of
weight modules with divided powers.

## Main definitions

* `Published3.QuantumSl2.IsLusztigAction X ρ`: the representation `ρ` is the action on `X`.

## Main results

* `Published3.QuantumSl2.IsLusztigAction.isRepHom`: morphisms are homomorphisms.
* `Published3.QuantumSl2.IsLusztigAction.exists_hom`: homomorphisms are morphisms.
* `Published3.QuantumSl2.exists_isLusztigAction_of_isTypeOne`: a representation of type 1 is the
  action on such a module.
-/

noncomputable section

namespace Published3.QuantumSl2

open QuantumGroup _root_.QuantumSl2 CategoryTheory MonoidalCategory

open scoped Kronecker TensorProduct

universe u

variable {k : Type u} [Field k] {q : kˣ}

/-- The restricted quantum group of `sl₂` at `q`, which contains the divided powers. -/
abbrev Restricted (q : kˣ) : Type u :=
  RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k q

/-- A representation on the column vectors over the weight basis of `X`. -/
abbrev column (X : LusztigModule q) (ρ : Restricted q →ₐ[k] Module.End k (X.obj.ι → k)) :
    Hopf.FDRep k (Restricted q) where
  V := X.obj.ι → k
  ρ := ρ

/-- The representation `ρ` on the column vectors over the weight basis of `X` is the action on `X`:
the divided powers act by the matrices of `X`, those of order one being `E` and `F`, and the basis
vectors have their weights. -/
structure IsLusztigAction (X : LusztigModule q)
    (ρ : Restricted q →ₐ[k] Module.End k (X.obj.ι → k)) : Prop where
  /-- The first divided power of `E` is `E`. -/
  divE_one : X.divE 1 = X.obj.E
  /-- The first divided power of `F` is `F`. -/
  divF_one : X.divF 1 = X.obj.F
  /-- The divided powers of `E` act by their matrices. -/
  E (r : ℕ) : ρ (RestrictedUq.E _ k q 0 r) = (X.divE r).toLin'
  /-- The divided powers of `F` act by their matrices. -/
  F (r : ℕ) : ρ (RestrictedUq.F _ k q 0 r) = (X.divF r).toLin'
  /-- The basis vectors have their weights. -/
  single_mem (i : X.obj.ι) : Pi.single i 1 ∈ RestrictedUq.weightSpace ρ fun _ => X.obj.wt i

namespace IsLusztigAction

variable {X Y : LusztigModule q} {ρ : Restricted q →ₐ[k] Module.End k (X.obj.ι → k)}
  {σ : Restricted q →ₐ[k] Module.End k (Y.obj.ι → k)}

/-- The generator `K` acts by its matrix. -/
theorem K (h : IsLusztigAction X ρ) :
    ρ (RestrictedUq.K _ k q ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) =
      X.obj.K.toLin' := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ((h.single_mem i 0).1.trans ?_)
  have hd : q ^ (CartanDatum.typeA 1).d 0 = q := pow_one q
  ext j
  simp [WeightModuleB.K, hd, Pi.single_apply]

/-- The inverse of `K` acts by its matrix. -/
theorem K_neg (h : IsLusztigAction X ρ) :
    ρ (RestrictedUq.K _ k q (-(RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)) =
      X.obj.Kinv.toLin' := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring
    ((RestrictedUq.K_neg_root_apply_of_mem_weightSpace (h.single_mem i) 0).trans ?_)
  have hd : q ^ (CartanDatum.typeA 1).d 0 = q := pow_one q
  ext j
  simp [WeightModuleB.Kinv, hd, Pi.single_apply]

/-- A morphism of weight modules with divided powers is a homomorphism of representations. -/
theorem isRepHom (hX : IsLusztigAction X ρ) (hY : IsLusztigAction Y σ) (f : X ⟶ Y) :
    Hopf.IsRepHom ρ σ f.1.1.toLin' := by
  refine RestrictedSl2.isRepHom_of_generators (fun r v => ?_) (fun r v => ?_) (fun v => ?_)
  · rw [hX.E, hY.E, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, LusztigModule.hom_mul_divE]
  · rw [hX.F, hY.F, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, LusztigModule.hom_mul_divF]
  · rw [hX.K, hY.K, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, WeightModuleB.hom_mul_K]

/-- There is only one action. -/
theorem unique {ρ' : Restricted q →ₐ[k] Module.End k (X.obj.ι → k)} (h : IsLusztigAction X ρ)
    (h' : IsLusztigAction X ρ') : ρ = ρ' := by
  have h1 := h.isRepHom h' (𝟙 X)
  rw [show ((𝟙 X : X ⟶ X).1.1).toLin' = LinearMap.id from Matrix.toLin'_one] at h1
  exact AlgHom.ext h1

/-- The vectors of weight `n` are those without coordinates at basis vectors of other weights. -/
theorem mem_weightSpace_iff (h : IsLusztigAction X ρ) {n : ℤ} {v : X.obj.ι → k} :
    v ∈ RestrictedUq.weightSpace ρ (fun _ => n) ↔ ∀ i, v i ≠ 0 → X.obj.wt i = n := by
  constructor
  · intro hn i
    contrapose!
    exact fun hi => RestrictedUq.repr_eq_zero_of_mem_weightSpace ρ (Pi.basisFun k X.obj.ι)
      (fun i _ => X.obj.wt i) (fun i => by simpa using h.single_mem i) hn
        fun e => hi (congrFun e 0)
  · intro hi
    rw [pi_eq_sum_univ' v]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases h0 : v i = 0
    · rw [h0, zero_smul]
      exact Submodule.zero_mem _
    · exact hi i h0 ▸ Submodule.smul_mem _ _ (h.single_mem i)

/-- A homomorphism of representations is a morphism of weight modules with divided powers. -/
theorem exists_hom (hX : IsLusztigAction X ρ) (hY : IsLusztigAction Y σ)
    {g : (X.obj.ι → k) →ₗ[k] (Y.obj.ι → k)} (hg : Hopf.IsRepHom ρ σ g) :
    ∃ f : X ⟶ Y, f.1.1.toLin' = g := by
  obtain ⟨M, rfl⟩ := (Matrix.toLin' : Matrix Y.obj.ι X.obj.ι k ≃ₗ[k] _).surjective g
  have hE (r : ℕ) : M * X.divE r = Y.divE r * M := Matrix.toLin'.injective (by
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ← hX.E, ← hY.E]
    exact hg _)
  have hF (r : ℕ) : M * X.divF r = Y.divF r * M := Matrix.toLin'.injective (by
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul, ← hX.F, ← hY.F]
    exact hg _)
  refine ⟨⟨⟨M, hX.divE_one ▸ hY.divE_one ▸ hE 1, hX.divF_one ▸ hY.divF_one ▸ hF 1,
    fun i j hij => ?_⟩, fun r => ⟨hE r, hF r⟩⟩, rfl⟩
  exact (hY.mem_weightSpace_iff (v := M.toLin' (Pi.single j 1))).1
    (RestrictedUq.map_weightSpace_le hg _ ⟨_, hX.single_mem j, rfl⟩) i (by simpa using hij)

/-- A representation read in coordinates is isomorphic to it. -/
theorem isRepHom_conj {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {π : Restricted q →ₐ[k] Module.End k V} (e : V ≃ₗ[k] W) :
    Hopf.IsRepHom π ((e.conjAlgEquiv k).toAlgHom.comp π) e.toLinearMap := fun u =>
  LinearMap.ext fun v => (congrArg (fun w => e (π u w)) (e.symm_apply_apply v)).symm

/-- A representation on any space that reads as `X` in coordinates gives the action on `X`. -/
theorem of_equiv {V : Type*} [AddCommGroup V] [Module k V] {π : Restricted q →ₐ[k] Module.End k V}
    (e : V ≃ₗ[k] (X.obj.ι → k)) (hE1 : X.divE 1 = X.obj.E) (hF1 : X.divF 1 = X.obj.F)
    (hE : ∀ r v, e (π (RestrictedUq.E _ k q 0 r) v) = (X.divE r).mulVec (e v))
    (hF : ∀ r v, e (π (RestrictedUq.F _ k q 0 r) v) = (X.divF r).mulVec (e v))
    (hw : ∀ i, e.symm (Pi.single i 1) ∈ RestrictedUq.weightSpace π fun _ => X.obj.wt i) :
    IsLusztigAction X ((e.conjAlgEquiv k).toAlgHom.comp π) where
  divE_one := hE1
  divF_one := hF1
  E r := LinearMap.ext fun v => (hE r (e.symm v)).trans (by rw [e.apply_symm_apply]; rfl)
  F r := LinearMap.ext fun v => (hF r (e.symm v)).trans (by rw [e.apply_symm_apply]; rfl)
  single_mem i := by
    have h1 := RestrictedUq.map_weightSpace_le (isRepHom_conj e) _ ⟨_, hw i, rfl⟩
    rwa [LinearEquiv.coe_coe, e.apply_symm_apply] at h1

end IsLusztigAction

section Coordinates

variable {V : Type*} [AddCommGroup V] [Module k V] {π : Restricted q →ₐ[k] Module.End k V}

/-- The weight module with divided powers given by the matrices of a representation in a basis of
weight vectors. -/
def ofWeightBasis {n : ℕ} (b : Module.Basis (Fin n) k V) (y : Fin n → Fin 1 → ℤ)
    (hb : ∀ j, b j ∈ RestrictedUq.weightSpace π (y j)) : LusztigModule q :=
  LusztigModule.mk
    { ι := Fin n
      wt := fun j => y j 0
      E := LinearMap.toMatrix b b (π (RestrictedUq.E _ k q 0 1))
      F := LinearMap.toMatrix b b (π (RestrictedUq.F _ k q 0 1))
      E_wt := fun i j h => by
        by_contra hne
        refine h ((LinearMap.toMatrix_apply _ _ _ _ _).trans
          (RestrictedUq.repr_eq_zero_of_mem_weightSpace π b y hb
            (RestrictedUq.E_apply_mem_weightSpace (hb j) 1) fun e => hne ?_))
        simpa using congrFun e 0
      F_wt := fun i j h => by
        by_contra hne
        refine h ((LinearMap.toMatrix_apply _ _ _ _ _).trans
          (RestrictedUq.repr_eq_zero_of_mem_weightSpace π b y hb
            (RestrictedUq.F_apply_mem_weightSpace (hb j) 1) fun e => hne ?_))
        simpa using congrFun e 0
      comm := by
        ext i j
        have h := RestrictedUq.E_one_apply_F_one_apply (hb j) 0
        have hd : q ^ (CartanDatum.typeA 1).d 0 = q := pow_one q
        rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, ← map_sub, LinearMap.toMatrix_apply,
          LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h, add_sub_cancel_left,
          hd, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
          Matrix.diagonal_apply]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij, Ne.symm hij] }
    (fun r => LinearMap.toMatrix b b (π (RestrictedUq.E _ k q 0 r)))
    fun r => LinearMap.toMatrix b b (π (RestrictedUq.F _ k q 0 r))

/-- A finite-dimensional representation of type 1 is the action on a weight module with divided
powers. -/
theorem exists_isLusztigAction_of_isTypeOne [Module.Finite k V] (hπ : RestrictedUq.IsTypeOne π) :
    ∃ (X : LusztigModule q) (e : V ≃ₗ[k] (X.obj.ι → k)),
      IsLusztigAction X ((e.conjAlgEquiv k).toAlgHom.comp π) := by
  obtain ⟨n, b, y, hb⟩ := hπ.exists_basis_mem_weightSpace
  refine ⟨ofWeightBasis b y hb, b.equivFun, .of_equiv (X := ofWeightBasis b y hb) b.equivFun rfl rfl
    (fun r v => ?_) (fun r v => ?_) fun j : Fin n => ?_⟩
  · exact (LinearMap.toMatrix_mulVec_repr b b _ v).symm
  · exact (LinearMap.toMatrix_mulVec_repr b b _ v).symm
  · have h : (fun _ => y j 0) = y j := funext fun i => by rw [Subsingleton.elim i 0]
    have hj : b.equivFun.symm (Pi.single (M := fun _ : Fin n => k) j 1) = b j := by
      simp [b.equivFun_symm_apply, Pi.single_apply]
    have hb' := hb j
    rwa [← h, ← hj] at hb'

end Coordinates

end Published3.QuantumSl2
