import Canon.Published3.QuantumGroup.HalfMaps
import Canon.Published3.QuantumGroup.Symmetries
import Canon.Published3.QuantumGroup.VermaRep
import Canon.Lemmas.Links3.Proofs.QuantumGroup.CanonicalBasis
import Canon.Lemmas.Links3.Proofs.QuantumGroup.SkewDerivation
import Canon.Lemmas.Links3.Proofs.QuantumGroup.VermaModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.VermaModule

/-!
# The operators of a Verma module on the negative half

Over `ℚ(q)` the proofs of the library let the quantum group of the root lattice act on the algebra
`Canon.NegativeHalf` presented by the quantum Serre relations: `F i` multiplies by `θ_i`, `K γ`
rescales the generators and `E i` combines two skew derivations.  The algebra is the official
negative part, and the operators are those of the official Verma module.

## Main results

* `halfEquiv`, `coe_halfEquiv_theta`: the negative part, with `θ_i` for `F i`.
* `halfEquiv_action`, and its cases `halfEquiv_opE`, `halfEquiv_opF`, `halfEquiv_opK`: the
  operators.
* `coe_halfEquiv_rescale`, `rescale_eq_smul`: the maps that rescale the generators are those of the
  official quantum group; scalars that may be zero act on the elements of a weight.
* `ofOther_skewDerivationBar`: the second skew derivation.
-/

noncomputable section

open QuantumGroup

namespace Published3.Links.VermaOperators

variable {I : Type*} (C : CartanDatum I)

/-- The official quantum group over `ℚ(q)` with the root lattice. -/
abbrev U : Type _ := Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)

/-- The homomorphism `θ_i ↦ F i` from the half of the proofs to the official negative part. -/
def halfHom : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ]
    Uq.negPart (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) :=
  ((Uq.genericEquiv C).symm.toAlgHom.comp
    (Canon.NegativeHalf.toQuantumGroup C.toOther.rootLattice)).codRestrict _ fun x => by
      induction x using Canon.NegativeHalf.induction with
      | algebraMap r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
      | theta i =>
        refine Algebra.subset_adjoin ⟨i, ?_⟩
        rw [AlgHom.comp_apply, Canon.NegativeHalf.toQuantumGroup_theta, ← Uq.genericEquiv_F]
        exact ((Uq.genericEquiv C).symm_apply_apply _).symm
      | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
      | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The element `θ_i` goes to `F i`. -/
theorem coe_halfHom_theta (i : I) :
    (halfHom C (Canon.NegativeHalf.theta i) : U C) = Uq.F _ _ (RootDatum.rootLattice C) i := by
  change (Uq.genericEquiv C).symm (Canon.NegativeHalf.toQuantumGroup _ _) = _
  rw [Canon.NegativeHalf.toQuantumGroup_theta, ← Uq.genericEquiv_F, AlgEquiv.symm_apply_apply]

/-- The isomorphism of the quantum groups takes the image of `x` to its image. -/
theorem genericEquiv_halfHom (x : Canon.NegativeHalf C.toOther) :
    Uq.genericEquiv C (halfHom C x) =
      Canon.NegativeHalf.toQuantumGroup C.toOther.rootLattice x :=
  (Uq.genericEquiv C).apply_symm_apply _

/-- **The negative part.**  The half of the quantum group of the proofs is the official negative
part, with `θ_i` for `F i`. -/
def halfEquiv : Canon.NegativeHalf C.toOther ≃ₐ[RatFunc ℚ]
    Uq.negPart (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) :=
  AlgEquiv.ofBijective (halfHom C) ⟨fun x y h => by
    have key : ∀ x, Canon.VermaModule.action C.toOther 0
        (Uq.genericEquiv C (halfHom C x)) 1 = x := fun x => by
      rw [genericEquiv_halfHom, Canon.VermaModule.action_toQuantumGroup, mul_one]
    rw [← key x, h, key], fun y => by
    obtain ⟨y, hy⟩ := y
    have key : y ∈ (halfHom C).range.map
        (Uq.negPart (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)).val := by
      refine Algebra.adjoin_le ?_ hy
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨Canon.NegativeHalf.theta i, rfl⟩, coe_halfHom_theta C i⟩
    obtain ⟨_, ⟨x, rfl⟩, h⟩ := key
    exact ⟨x, Subtype.ext h⟩⟩

/-- The isomorphism takes `θ_i` to `F i`. -/
theorem coe_halfEquiv_theta (i : I) :
    (halfEquiv C (Canon.NegativeHalf.theta i) : U C) = Uq.F _ _ (RootDatum.rootLattice C) i :=
  coe_halfHom_theta C i

variable (n : I → ℤ)

/-- The exponent of `q` by which `K γ` acts on the highest weight vector. -/
theorem weight_eq (γ : I →₀ ℤ) : C.weight n γ = Canon.VermaModule.weightExp C.toOther n γ := by
  induction γ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single i m => simp [CartanDatum.weight, Canon.VermaModule.weightExp]

/-- **The action on the Verma module.**  The isomorphism of the halves carries the action of the
proofs with weight `n` to the official one of the Verma module with this weight. -/
theorem halfEquiv_action (u : U C) (x : Canon.NegativeHalf C.toOther) :
    halfEquiv C (Canon.VermaModule.action C.toOther n (Uq.genericEquiv C u) x) =
      QuantumGroup.vermaRep _ (RootDatum.rootLattice C) (C.weight n) u (halfEquiv C x) := by
  let ρ := (Canon.VermaModule.action C.toOther n).comp (Uq.genericEquiv C).toAlgHom
  let _ : Module (U C) (Canon.NegativeHalf C.toOther) := Module.compHom _ ρ.toRingHom
  have hρ : ∀ (u : U C) (x : Canon.NegativeHalf C.toOther), u • x = ρ u x := fun _ _ => rfl
  have : IsScalarTower (RatFunc ℚ) (U C) (Canon.NegativeHalf C.toOther) :=
    ⟨fun c u x => by rw [hρ, hρ, map_smul, LinearMap.smul_apply]⟩
  let f := VermaModuleB.lift (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight n)
    (1 : Canon.NegativeHalf C.toOther)
    (fun i => by
      rw [hρ]
      exact (congrArg (fun u => Canon.VermaModule.action C.toOther n u 1)
        (Uq.genericEquiv_E C i)).trans (by simp [Canon.VermaModule.opE_one]))
    fun γ => by
      rw [hρ, weight_eq]
      exact (congrArg (fun u => Canon.VermaModule.action C.toOther n u 1)
        (Uq.genericEquiv_K C γ)).trans (by simp [Canon.VermaModule.opK_one])
  let g := QuantumGroup.negPartEquiv (genericParameter ℚ) (RootDatum.rootLattice C) (C.weight n)
  have hf : ∀ x, f (g (halfEquiv C x)) = x := fun x => by
    have h : g (halfEquiv C x) = (halfHom C x : U C) • vermaVac _ _ _ := rfl
    rw [h, map_smul, VermaModuleB.lift_vermaVac, hρ]
    exact (congrArg (fun u => Canon.VermaModule.action C.toOther n u 1)
      (genericEquiv_halfHom C x)).trans
        (by rw [Canon.VermaModule.action_toQuantumGroup, mul_one])
  have h : g (QuantumGroup.vermaRep _ _ (C.weight n) u (halfEquiv C x)) =
      u • g (halfEquiv C x) := g.apply_symm_apply _
  obtain ⟨y, hy⟩ := (halfEquiv C).surjective
    (QuantumGroup.vermaRep _ (RootDatum.rootLattice C) (C.weight n) u (halfEquiv C x))
  rw [← hy] at h ⊢
  have := congrArg f h
  rw [hf, map_smul, hf, hρ] at this
  exact congrArg (halfEquiv C) this.symm

/-- The operator of `E i`. -/
theorem halfEquiv_opE (i : I) (x : Canon.NegativeHalf C.toOther) :
    halfEquiv C (Canon.VermaModule.opE C.toOther n i x) =
      QuantumGroup.vermaRep _ (RootDatum.rootLattice C) (C.weight n) (Uq.E _ _ _ i)
        (halfEquiv C x) := by
  rw [← halfEquiv_action, Uq.genericEquiv_E, Canon.VermaModule.action_E]

/-- The operator of `F i`. -/
theorem halfEquiv_opF (i : I) (x : Canon.NegativeHalf C.toOther) :
    halfEquiv C (Canon.VermaModule.opF C.toOther i x) =
      QuantumGroup.vermaRep _ (RootDatum.rootLattice C) (C.weight n) (Uq.F _ _ _ i)
        (halfEquiv C x) := by
  rw [← halfEquiv_action, Uq.genericEquiv_F, Canon.VermaModule.action_F]

/-- The operator of `K γ`. -/
theorem halfEquiv_opK (γ : I →₀ ℤ) (x : Canon.NegativeHalf C.toOther) :
    halfEquiv C (Canon.VermaModule.opK C.toOther n γ x) =
      QuantumGroup.vermaRep _ (RootDatum.rootLattice C) (C.weight n) (Uq.K _ _ _ γ)
        (halfEquiv C x) := by
  rw [← halfEquiv_action, Uq.genericEquiv_K, Canon.VermaModule.action_K]

/-- **Rescaling the generators** by units is the rescaling of the official quantum group on its
negative part. -/
theorem coe_halfEquiv_rescale (c : I → (RatFunc ℚ)ˣ) (x : Canon.NegativeHalf C.toOther) :
    (halfEquiv C (Canon.NegativeHalf.rescale (fun i => ((c i)⁻¹ : RatFunc ℚ)) x) : U C) =
      QuantumGroup.rescale _ _ (RootDatum.rootLattice C) c (halfEquiv C x) := by
  let f : Canon.NegativeHalf C.toOther →ₐ[RatFunc ℚ] U C :=
    (Subalgebra.val _).comp (halfEquiv C).toAlgHom
  refine DFunLike.congr_fun (f := f.comp (Canon.NegativeHalf.rescale _))
    (g := (QuantumGroup.rescale _ _ _ c).toAlgHom.comp f)
    (Canon.NegativeHalf.algHom_ext fun i => ?_) x
  have h : f (Canon.NegativeHalf.theta i) = Uq.F _ _ _ i := coe_halfEquiv_theta C i
  change f (Canon.NegativeHalf.rescale _ _) = QuantumGroup.rescale _ _ _ c (f _)
  rw [Canon.NegativeHalf.rescale_theta, map_smul, h]
  exact (QuantumGroup.rescaleHom_F c i).symm

/-- **Rescaling by any scalars**, zero or not, multiplies an element of weight `ν` by
`∏ c_i ^ ν_i`. -/
theorem rescale_eq_smul (c : I → RatFunc ℚ) {ν : I →₀ ℕ} {x : Canon.NegativeHalf C.toOther}
    (hx : LusztigAlgebraB.ofOther C x ∈ LusztigAlgebraB.weightSpace C ν) :
    Canon.NegativeHalf.rescale c x = (ν.prod fun i n => c i ^ n) • x := by
  let e := (LusztigAlgebraB.ofOther C).symm
  have hθ : ∀ i, e (LusztigAlgebraB.theta C i) = Canon.NegativeHalf.theta i := fun i => by
    rw [AlgEquiv.symm_apply_eq, LusztigAlgebraB.ofOther_theta]
  have key : ∀ w : List I, Canon.NegativeHalf.rescale c
      (e (LusztigAlgebraB.mk C (LusztigFree.word w))) =
        ((LusztigFree.weight w).prod fun i n => c i ^ n) •
          e (LusztigAlgebraB.mk C (LusztigFree.word w)) := fun w => by
    induction w with
    | nil =>
      rw [LusztigFree.word_nil, map_one, map_one, map_one, LusztigFree.weight_nil,
        Finsupp.prod_zero_index, one_smul]
    | cons j w ih =>
      have h1 : ((Finsupp.single j 1 : I →₀ ℕ).prod fun i n => c i ^ n) = c j :=
        (Finsupp.prod_single_index (h := fun i n => c i ^ n) (pow_zero _)).trans (pow_one _)
      rw [LusztigFree.weight_cons, LusztigFree.word_cons, map_mul, LusztigAlgebraB.mk_ι, map_mul,
        map_mul, ih, hθ, Canon.NegativeHalf.rescale_theta, smul_mul_smul_comm,
        Finsupp.prod_add_index' (fun i => pow_zero _) (fun i a b => pow_add _ _ _), h1]
  have h : ∀ y ∈ LusztigAlgebraB.weightSpace C ν,
      Canon.NegativeHalf.rescale c (e y) = (ν.prod fun i n => c i ^ n) • e y := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, rfl⟩ := hy
      exact key w
    | zero => rw [map_zero, map_zero, smul_zero]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
    | smul a b _ hb => rw [map_smul, map_smul, hb, smul_comm]
  simpa [e] using h _ hx

/-- **The second skew derivation** is the same map on both versions of the half. -/
theorem ofOther_skewDerivationBar (i : I) (x : Canon.NegativeHalf C.toOther) :
    LusztigAlgebraB.ofOther C (Canon.VermaModule.skewDerivationBar C.toOther i x) =
      LusztigAlgebra.companionDer C i (LusztigAlgebraB.ofOther C x) :=
  (CanonicalBasis.ofOther_bar C _).trans (congrArg _
    ((ofOther_skewDerivation C i _).trans (congrArg _ (CanonicalBasis.ofOther_bar C x))))

end Published3.Links.VermaOperators
