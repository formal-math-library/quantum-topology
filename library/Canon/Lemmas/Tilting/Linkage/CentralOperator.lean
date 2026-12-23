/-
The central operators of the restricted quantum group: partial traces of the double braiding.
-/
import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.Tilting.Ribbon.Braiding
import Canon.Lemmas.Tilting.Ribbon.WeylLattice

/-!
# Central operators from the double braiding

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero, `s` a unit of `k`
and `w` a list of indices (a reduced word of the longest element of the Weyl group, in the
applications).  For finite-dimensional representations `W` and `M` of the restricted quantum
group at `q = s ^ D` the double braiding `c_{W,M} ∘ c_{M,W}` of the R-matrix is an endomorphism
of the space `M ⊗ W`.  When it is a homomorphism of representations, its partial trace over `W`
for the pivotal structure of `K_{2ρ}` is an endomorphism `z_W(M)` of the representation `M`.
It plays the role of the action on `M` of the central element that the Drinfel'd map attaches
to the quantum trace of `W`.

* `Tilting.doubleBraiding C s w M W`: the linear map `c_{W,M} ∘ c_{M,W}` on `M ⊗ W`.
* `Tilting.centralOperator C s hC w W M`: the morphism `z_W(M) : M ⟶ M`; it is `0` when the
  double braiding is not a homomorphism of representations.
* `Tilting.centralOperator_val_apply`: in a basis `b` of `W`,
  `z_W(M) m = ∑ i, (id ⊗ bᵢ* ∘ K_{2ρ}) (c_{W,M} (c_{M,W} (m ⊗ bᵢ)))`.
* `Tilting.centralOperator_naturality`: `z_W` commutes with the homomorphisms between
  representations of type 1, for `W` of type 1 and `w` a reduced word of the longest element.
* `Tilting.weylObj C s hC hν`: the Weyl module of a dominant highest weight `ν` as an object
  of the category of finite-dimensional representations, with the comparison
  `Tilting.weylObjEquiv` of the underlying spaces.
-/

universe u

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ)

section Operator

variable [Algebra ℚ k]

/-- The double braiding of the R-matrix on the space `M ⊗ W`: the braiding `M ⊗ W → W ⊗ M`
followed by the braiding `W ⊗ M → M ⊗ W`, both along the list `w`. -/
noncomputable def doubleBraiding (w : List I)
    (M W : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) :
    M.V ⊗[k] W.V →ₗ[k] M.V ⊗[k] W.V :=
  RestrictedUq.braiding C s W.ρ M.ρ w ∘ₗ RestrictedUq.braiding C s M.ρ W.ρ w

variable {C s} in
/-- The double braiding is a homomorphism of representations when the two braidings are. -/
theorem isRepHom_doubleBraiding {w : List I}
    {M W : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (h₁ : Hopf.IsRepHom (Hopf.tensorRep M.ρ W.ρ) (Hopf.tensorRep W.ρ M.ρ)
      (RestrictedUq.braiding C s M.ρ W.ρ w))
    (h₂ : Hopf.IsRepHom (Hopf.tensorRep W.ρ M.ρ) (Hopf.tensorRep M.ρ W.ρ)
      (RestrictedUq.braiding C s W.ρ M.ρ w)) :
    Hopf.IsRepHom (M ⊗ W).ρ (M ⊗ W).ρ (doubleBraiding C s w M W) :=
  h₂.comp h₁

omit [Algebra ℚ k] in
/-- The double braiding commutes with a homomorphism in the first factor, between
representations of type 1. -/
theorem doubleBraiding_comp_map (w : List I)
    {M N W : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : RestrictedUq.IsTypeOne M.ρ) (hN : RestrictedUq.IsTypeOne N.ρ)
    (hW : RestrictedUq.IsTypeOne W.ρ) (f : M ⟶ N) :
    doubleBraiding C s w N W ∘ₗ TensorProduct.map f.1 LinearMap.id =
      TensorProduct.map f.1 LinearMap.id ∘ₗ doubleBraiding C s w M W := by
  have h₁ := RestrictedUq.braiding_naturality C s hM hW hN hW w f.2 (Hopf.IsRepHom.id W.ρ)
  have h₂ := RestrictedUq.braiding_naturality C s hW hM hW hN w (Hopf.IsRepHom.id W.ρ) f.2
  rw [doubleBraiding, doubleBraiding, LinearMap.comp_assoc, h₁, ← LinearMap.comp_assoc, h₂,
    LinearMap.comp_assoc]

open Classical in
/-- The central operator `z_W(M)` of a finite-dimensional representation `W` on a
finite-dimensional representation `M` of the restricted quantum group of a Cartan datum of
finite type: the partial trace over `W`, for the pivotal structure of `K_{2ρ}`, of the double
braiding `c_{W,M} ∘ c_{M,W}` along the list `w`.  It is `0` when the double braiding is not a
homomorphism of representations. -/
noncomputable def centralOperator (hC : C.IsFiniteType) (w : List I)
    (W M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) : M ⟶ M :=
  if h : Hopf.IsRepHom (M ⊗ W).ρ (M ⊗ W).ρ (doubleBraiding C s w M W) then
    Hopf.FDRep.partialTrace (RestrictedUq.isPivotalElem_K_twoRho C (s ^ C.index) hC)
      (⟨doubleBraiding C s w M W, h⟩ : M ⊗ W ⟶ M ⊗ W)
  else 0

/-- The central operator in a basis `b` of `W`: it sends `m` to
`∑ i, (id ⊗ bᵢ* ∘ K_{2ρ}) (c_{W,M} (c_{M,W} (m ⊗ bᵢ)))`, where `bᵢ*` is the coordinate
functional of `bᵢ` and `M ⊗ k` is identified with `M`. -/
theorem centralOperator_val_apply (hC : C.IsFiniteType) (w : List I)
    {W M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (h : Hopf.IsRepHom (M ⊗ W).ρ (M ⊗ W).ρ (doubleBraiding C s w M W))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W.V) (m : M.V) :
    (centralOperator C s hC w W M).1 m =
      ∑ i, TensorProduct.rid k M.V
        (LinearMap.lTensor M.V
          (b.coord i ∘ₗ W.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho))
          (RestrictedUq.braiding C s W.ρ M.ρ w
            (RestrictedUq.braiding C s M.ρ W.ρ w (m ⊗ₜ[k] b i)))) := by
  rw [centralOperator, dif_pos h]
  exact Hopf.FDRep.partialTrace_val_apply _ _ b m

/-- The central operator commutes with the homomorphisms between representations of type 1 on
which the double braidings are homomorphisms of representations. -/
theorem centralOperator_comp_eq (hC : C.IsFiniteType) (w : List I)
    {W M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hW : RestrictedUq.IsTypeOne W.ρ) (hM : RestrictedUq.IsTypeOne M.ρ)
    (hN : RestrictedUq.IsTypeOne N.ρ)
    (h : Hopf.IsRepHom (M ⊗ W).ρ (M ⊗ W).ρ (doubleBraiding C s w M W))
    (h' : Hopf.IsRepHom (N ⊗ W).ρ (N ⊗ W).ρ (doubleBraiding C s w N W)) (f : M ⟶ N) :
    centralOperator C s hC w W M ≫ f = f ≫ centralOperator C s hC w W N := by
  rw [centralOperator, centralOperator, dif_pos h, dif_pos h']
  exact Hopf.FDRep.partialTrace_comp_eq _ _ _ f
    (Hopf.FDRep.hom_ext (doubleBraiding_comp_map C s w hM hN hW f).symm)

variable {C s} in
/-- Along a reduced word of the longest element the double braiding of two representations of
type 1 is a homomorphism of representations. -/
theorem isRepHom_doubleBraiding_of_isTypeOne {w : List I} (hw : C.IsLongestWord w)
    {M W : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hM : RestrictedUq.IsTypeOne M.ρ) (hW : RestrictedUq.IsTypeOne W.ρ) :
    Hopf.IsRepHom (M ⊗ W).ρ (M ⊗ W).ρ (doubleBraiding C s w M W) :=
  isRepHom_doubleBraiding (RestrictedUq.isRepHom_braiding C s hM hW hw)
    (RestrictedUq.isRepHom_braiding C s hW hM hw)

/-- **The central operators are natural.**  Along a reduced word `w` of the longest element
and for a representation `W` of type 1, the central operator `z_W` commutes with every
homomorphism between representations of type 1. -/
theorem centralOperator_naturality (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    {W M N : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hW : RestrictedUq.IsTypeOne W.ρ) (hM : RestrictedUq.IsTypeOne M.ρ)
    (hN : RestrictedUq.IsTypeOne N.ρ) (f : M ⟶ N) :
    centralOperator C s hC w W M ≫ f = f ≫ centralOperator C s hC w W N :=
  centralOperator_comp_eq C s hC w hW hM hN (isRepHom_doubleBraiding_of_isTypeOne hw hM hW)
    (isRepHom_doubleBraiding_of_isTypeOne hw hN hW) f

/-- The central operator on a vector, along a reduced word of the longest element and for
representations of type 1, in a basis `b` of `W`:
`z_W(M) m = ∑ i, (id ⊗ bᵢ* ∘ K_{2ρ}) (c_{W,M} (c_{M,W} (m ⊗ bᵢ)))`. -/
theorem centralOperator_apply (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    {W M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))}
    (hW : RestrictedUq.IsTypeOne W.ρ) (hM : RestrictedUq.IsTypeOne M.ρ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W.V) (m : M.V) :
    (centralOperator C s hC w W M).1 m =
      ∑ i, TensorProduct.rid k M.V
        (LinearMap.lTensor M.V
          (b.coord i ∘ₗ W.ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho))
          (RestrictedUq.braiding C s W.ρ M.ρ w
            (RestrictedUq.braiding C s M.ρ W.ρ w (m ⊗ₜ[k] b i)))) :=
  centralOperator_val_apply C s hC w (isRepHom_doubleBraiding_of_isTypeOne hw hM hW) b m

end Operator

/-! ### The Weyl module as an object -/

/-- The Weyl module of a dominant highest weight `ν`, for a Cartan datum of finite type, as an
object of the category of finite-dimensional representations of the restricted quantum group
at `q = s ^ D`: its action in the coordinates of a basis. -/
noncomputable def weylObj (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν) :
    Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index)) :=
  haveI := finite_weylModule C hC (s ^ C.index) hν
  Hopf.FDRep.ofRep (WeylModule.action C k (s ^ C.index) ν)

/-- The coordinates that identify the Weyl module with the space of the object
`Tilting.weylObj`. -/
noncomputable def weylObjEquiv (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν) :
    WeylModule C k (s ^ C.index) ν ≃ₗ[k] (weylObj C s hC hν).V :=
  haveI := finite_weylModule C hC (s ^ C.index) hν
  Hopf.FDRep.ofRepEquiv (WeylModule.action C k (s ^ C.index) ν)

/-- The coordinates of the Weyl module commute with the actions. -/
theorem isRepHom_weylObjEquiv (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν) :
    Hopf.IsRepHom (WeylModule.action C k (s ^ C.index) ν) (weylObj C s hC hν).ρ
      (weylObjEquiv C s hC hν).toLinearMap := by
  have := finite_weylModule C hC (s ^ C.index) hν
  intro a
  refine LinearMap.ext fun x => ?_
  exact (Hopf.FDRep.ofRep_ρ_apply (WeylModule.action C k (s ^ C.index) ν) a x).symm

/-- The Weyl module, as an object, is of type 1. -/
theorem isTypeOne_weylObj (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν) :
    RestrictedUq.IsTypeOne (weylObj C s hC hν).ρ :=
  RestrictedUq.IsTypeOne.of_surjective (isRepHom_weylObjEquiv C s hC hν)
    (weylObjEquiv C s hC hν).surjective (WeylModule.isTypeOne C k (s ^ C.index) ν)

/-- The coordinates of the Weyl module carry each weight space onto the weight space of the
same weight. -/
theorem map_weightSpace_weylObjEquiv (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν)
    (μ : I → ℤ) :
    (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ).map
        (weylObjEquiv C s hC hν).toLinearMap =
      RestrictedUq.weightSpace (weylObj C s hC hν).ρ μ := by
  refine le_antisymm (RestrictedUq.map_weightSpace_le (isRepHom_weylObjEquiv C s hC hν) μ) ?_
  intro v hv
  refine ⟨(weylObjEquiv C s hC hν).symm v, ?_, LinearEquiv.apply_symm_apply _ v⟩
  refine RestrictedUq.mem_weightSpace_of_injective (isRepHom_weylObjEquiv C s hC hν)
    (weylObjEquiv C s hC hν).injective ?_
  rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact hv

/-- The weight spaces of the Weyl module and of its object have the same dimensions. -/
theorem finrank_weightSpace_weylObj (hC : C.IsFiniteType) {ν : I → ℤ} (hν : C.IsDominant ν)
    (μ : I → ℤ) :
    Module.finrank k (RestrictedUq.weightSpace (weylObj C s hC hν).ρ μ) =
      Module.finrank k (RestrictedUq.weightSpace (WeylModule.action C k (s ^ C.index) ν) μ) := by
  rw [← map_weightSpace_weylObjEquiv C s hC hν μ]
  exact (weylObjEquiv C s hC hν).finrank_map_eq _

end Tilting
