import Canon.LinearAlgebra.TateVectorSpace.Basic
import Canon.AlgebraicGeometry.IndScheme.Topological
import Canon.Algebra.Lie.Loop.Basic
import Canon.RepresentationTheory.GeometricLanglands.BunG.DeterminantLine
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.CoadjointDual
import Canon.RingTheory.FilteredRing.ClassicalLimit
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Cochain
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.Away.Basic

open TensorProduct
noncomputable section

variable (k : Type*) [Field k]

/-- A *Tate Lie algebra*: a Tate vector space with a (jointly) continuous Lie bracket.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §7.13.23, unnumbered (p. 351).
See more: Raskin, W-algebras and Whittaker categories, §A.35, unnumbered (p. 82).
Catalogue: rt-def-lie-algebra-tate-setting. -/
class IsTateLieAlgebra (g : Type*) [LieRing g] [LieAlgebra k g] [UniformSpace g]
    [IsUniformAddGroup g] : Prop extends IsTateVectorSpace k g where
  /-- The bracket `g × g → g` is continuous. -/
  continuous_bracket : Continuous fun p : g × g => ⁅p.1, p.2⁆

/-- `GL(V)(R)`, the value of the presheaf `GL(V)` at `R`: continuous `R`-automorphisms of `V ⊗̂ R`.
Defined for any topological `V` (the source's case is `IsTateVectorSpace k V`); the restriction
maps `GL(V)(R) → GL(V)(R')` are `TateVectorSpace.GeneralLinearGroup.map`.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §1.5,
prose (pp. 18–19).
Catalogue: rt-def-automorphism-group-presheaf-tate-vector-space. -/
abbrev TateVectorSpace.GeneralLinearGroup (V : Type*) [AddCommGroup V] [Module k V]
    [TopologicalSpace V] (R : Type*) [CommRing R] [Algebra k R] : Type _ :=
  TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R

section GeneralLinearMap
variable {k} {V : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V]
  {R : Type*} [CommRing R] [Algebra k R] {R' : Type*} [CommRing R'] [Algebra k R']

namespace TateVectorSpace.GeneralLinearGroup

local notation "𝓣" => {L : Submodule k V // Submodule.IsTateLattice L}

private theorem isTateLattice_inf {L L' : Submodule k V} (h : L.IsTateLattice)
    (h' : L'.IsTateLattice) : (L ⊓ L').IsTateLattice :=
  ⟨by rw [Submodule.coe_inf]; exact h.1.inter h'.1,
    fun U hU => (h.2 U hU).imp fun _ hS => inf_le_left.trans hS⟩

private theorem exists_le_forall (L : 𝓣) (I : Finset 𝓣) :
    ∃ M : 𝓣, M.1 ≤ L.1 ∧ ∀ a ∈ I, M.1 ≤ a.1 := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a I _ ih =>
    obtain ⟨M, h₁, h₂⟩ := ih
    refine ⟨⟨a.1 ⊓ M.1, isTateLattice_inf a.2 M.2⟩, inf_le_right.trans h₁, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact inf_le_left
    · exact inf_le_right.trans (h₂ b hb)

variable (k V R) in
private def can : R ⊗[k] V →ₗ[R] TensorProduct.completedTate k V R :=
  LinearMap.codRestrict _ (LinearMap.pi fun L : 𝓣 => L.1.mkQ.baseChange R) fun w L L' h => by
    simp only [LinearMap.pi_apply]
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    rfl

private theorem exists_good (φ : TensorProduct.completedTate k V R →L[R]
    TensorProduct.completedTate k V R) (L : 𝓣) :
    ∃ M : 𝓣, M.1 ≤ L.1 ∧ ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0 := by
  let _ : ∀ L : 𝓣, TopologicalSpace (R ⊗[k] (V ⧸ L.1)) := fun _ => ⊥
  have : ∀ L : 𝓣, DiscreteTopology (R ⊗[k] (V ⧸ L.1)) := fun _ => ⟨rfl⟩
  have hc : Continuous fun x : TensorProduct.completedTate k V R => (φ x).1 L :=
    ((continuous_apply L).comp continuous_induced_dom).comp φ.continuous
  obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.1 (hc.isOpen_preimage {0} (isOpen_discrete _))
  have h0 : (0 : TensorProduct.completedTate k V R).1 ∈ t := by
    change (0 : TensorProduct.completedTate k V R) ∈ Subtype.val ⁻¹' t
    rw [hpre]
    simp only [Set.mem_preimage, map_zero, Set.mem_singleton_iff]
    rfl
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 ht _ h0
  obtain ⟨M, hML, hMI⟩ := exists_le_forall L I
  refine ⟨M, hML, fun x hx => ?_⟩
  have hx' : x.1 ∈ t := hsub fun a ha => by
    have : x.1 a = 0 := by rw [← x.2 M a (hMI a ha), hx, map_zero]
    rw [this]; exact (hu a ha).2
  have : x ∈ Subtype.val ⁻¹' t := hx'
  rw [hpre] at this
  exact this

private def theta (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R)
    (L : 𝓣) : V →ₗ[k] R ⊗[k] (V ⧸ L.1) :=
  (((LinearMap.proj L).comp (TensorProduct.completedTate k V R).subtype ∘ₗ φ.toLinearMap ∘ₗ
    can k V R).restrictScalars k) ∘ₗ TensorProduct.mk k R V 1

private theorem theta_apply (φ : TensorProduct.completedTate k V R →L[R]
    TensorProduct.completedTate k V R) (L : 𝓣) (v : V) :
    theta φ L v = (φ (can k V R (1 ⊗ₜ v))).1 L := rfl

private def component (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) (L M : 𝓣)
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0) :
    R' ⊗[k] (V ⧸ M.1) →ₗ[R'] R' ⊗[k] (V ⧸ L.1) :=
  LinearMap.liftBaseChange R' (LinearMap.rTensor (V ⧸ L.1) f.toLinearMap ∘ₗ
    M.1.liftQ (theta φ L) fun v hv => by
      rw [LinearMap.mem_ker, theta_apply]
      refine hM _ ?_
      show (M.1.mkQ.baseChange R) (1 ⊗ₜ v) = 0
      rw [LinearMap.baseChange_tmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hv,
        tmul_zero])

private theorem component_tmul (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) (L M : 𝓣)
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0) (r : R') (v : V) :
    component f φ L M hM (r ⊗ₜ Submodule.Quotient.mk v) =
      r • LinearMap.rTensor (V ⧸ L.1) f.toLinearMap (theta φ L v) := rfl

private theorem component_factor (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) {L M N : 𝓣}
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0)
    (hN : ∀ x : TensorProduct.completedTate k V R, x.1 N = 0 → (φ x).1 L = 0) (h : N.1 ≤ M.1)
    (z : R' ⊗[k] (V ⧸ N.1)) :
    component f φ L M hM ((Submodule.factor h).baseChange R' z) = component f φ L N hN z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r q =>
    induction q using Submodule.Quotient.induction_on
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem factor_component (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) {L L' M : 𝓣}
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0)
    (hM' : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L' = 0) (h : L.1 ≤ L'.1)
    (z : R' ⊗[k] (V ⧸ M.1)) :
    (Submodule.factor h).baseChange R' (component f φ L M hM z) = component f φ L' M hM' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r q =>
    induction q using Submodule.Quotient.induction_on with | _ v
    rw [component_tmul, component_tmul, map_smul, theta_apply, theta_apply,
      ← (φ (can k V R (1 ⊗ₜ v))).2 L L' h]
    congr 1
    generalize (φ (can k V R (1 ⊗ₜ v))).1 L = w
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul a b => simp only [LinearMap.rTensor_tmul, LinearMap.baseChange_tmul]
    | add a b ha hb => simp only [map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

private def good (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R)
    (L : 𝓣) : 𝓣 := (exists_good φ L).choose

private theorem good_spec (φ : TensorProduct.completedTate k V R →L[R]
    TensorProduct.completedTate k V R) (L : 𝓣) :
    ∀ x : TensorProduct.completedTate k V R, x.1 (good φ L) = 0 → (φ x).1 L = 0 :=
  (exists_good φ L).choose_spec.2

private def mapFun (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R)
    (y : TensorProduct.completedTate k V R') : ∀ L : 𝓣, R' ⊗[k] (V ⧸ L.1) :=
  fun L => component f φ L (good φ L) (good_spec φ L) (y.1 (good φ L))

private theorem mapFun_eq (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R)
    (y : TensorProduct.completedTate k V R') {L M : 𝓣}
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0) :
    mapFun f φ y L = component f φ L M hM (y.1 M) := by
  let N : 𝓣 := ⟨M.1 ⊓ (good φ L).1, isTateLattice_inf M.2 (good φ L).2⟩
  have hN : ∀ x : TensorProduct.completedTate k V R, x.1 N = 0 → (φ x).1 L = 0 := fun x hx =>
    hM x (by rw [← x.2 N M inf_le_left, hx, map_zero])
  rw [mapFun, ← y.2 N M inf_le_left, ← y.2 N (good φ L) inf_le_right,
    component_factor f φ hM hN inf_le_left, component_factor f φ (good_spec φ L) hN inf_le_right]

variable (k V) in
/-- The restriction along `f : R → R'` of a continuous `R`-linear endomorphism `φ` of `V ⊗̂ R`: the
continuous `R'`-linear endomorphism of `V ⊗̂ R'` whose component at a lattice `L` is the base change
along `f` of the map `R ⊗ V/M → R ⊗ V/L` through which `φ` followed by the projection to
`R ⊗ V/L` factors (`M` a lattice with `φ(ker π_M) ⊆ ker π_L`, from the continuity of `φ`).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §1.5,
prose (pp. 18–19).
Catalogue: rt-def-automorphism-group-presheaf-tate-vector-space. -/
def mapCLM (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) :
    TensorProduct.completedTate k V R' →L[R'] TensorProduct.completedTate k V R' where
  toFun y := ⟨mapFun f φ y, fun L L' h => by
    have hM' : ∀ x : TensorProduct.completedTate k V R, x.1 (good φ L) = 0 → (φ x).1 L' = 0 :=
      fun x hx => by rw [← (φ x).2 L L' h, good_spec φ L x hx, map_zero]
    rw [mapFun, factor_component f φ _ hM' h, ← mapFun_eq]⟩
  map_add' y y' := Subtype.ext <| funext fun L => by
    simp only [mapFun, Submodule.coe_add, Pi.add_apply, map_add]
  map_smul' r y := Subtype.ext <| funext fun L => by
    simp only [mapFun, Submodule.coe_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
  cont := by
    let _ : ∀ L : 𝓣, TopologicalSpace (R' ⊗[k] (V ⧸ L.1)) := fun _ => ⊥
    have : ∀ L : 𝓣, DiscreteTopology (R' ⊗[k] (V ⧸ L.1)) := fun _ => ⟨rfl⟩
    refine continuous_induced_rng.2 (continuous_pi fun L => ?_)
    exact continuous_of_discreteTopology.comp ((continuous_apply _).comp continuous_induced_dom)

private theorem mapCLM_val (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R)
    (y : TensorProduct.completedTate k V R') {L M : 𝓣}
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0) :
    (mapCLM k V f φ y).1 L = component f φ L M hM (y.1 M) :=
  mapFun_eq f φ y hM

private theorem rTensor_smul (f : R →ₐ[k] R') {L : 𝓣} (r : R) (w : R ⊗[k] (V ⧸ L.1)) :
    LinearMap.rTensor (V ⧸ L.1) f.toLinearMap (r • w) =
      f r • LinearMap.rTensor (V ⧸ L.1) f.toLinearMap w := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul a b => simp only [smul_tmul', LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      smul_eq_mul, map_mul]
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]

private theorem can_tmul (r : R) (v : V) :
    can k V R (r ⊗ₜ v) = r • can k V R (1 ⊗ₜ v) := by
  rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]

private theorem component_id_can
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) {L M : 𝓣}
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0) (w : R ⊗[k] V) :
    component (AlgHom.id k R) φ L M hM ((can k V R w).1 M) = (φ (can k V R w)).1 L := by
  induction w using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.coe_zero, Pi.zero_apply]
  | tmul r v =>
    rw [can_tmul, map_smul φ, Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply,
      Pi.smul_apply, map_smul]
    congr 1
    show component (AlgHom.id k R) φ L M hM (1 ⊗ₜ Submodule.Quotient.mk v) = _
    rw [component_tmul, one_smul, theta_apply, AlgHom.toLinearMap_id, LinearMap.rTensor_id,
      LinearMap.id_apply]
  | add a b ha hb => simp only [map_add, Submodule.coe_add, Pi.add_apply, ha, hb]

private theorem component_id_val
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) {L M : 𝓣}
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0)
    (x : TensorProduct.completedTate k V R) :
    component (AlgHom.id k R) φ L M hM (x.1 M) = (φ x).1 L := by
  obtain ⟨w, hw⟩ := LinearMap.lTensor_surjective R (Submodule.mkQ_surjective M.1) (x.1 M)
  have hcan : (can k V R w).1 M = x.1 M := by
    rw [← hw, ← LinearMap.baseChange_eq_ltensor]; rfl
  have hd : (φ x).1 L = (φ (can k V R w)).1 L := by
    have := hM (x - can k V R w) (by rw [Submodule.coe_sub, Pi.sub_apply, hcan, sub_self])
    rwa [map_sub φ, Submodule.coe_sub, Pi.sub_apply, sub_eq_zero] at this
  rw [hd, ← hcan, component_id_can]

private theorem component_rTensor (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) {L M : 𝓣}
    (hM : ∀ x : TensorProduct.completedTate k V R, x.1 M = 0 → (φ x).1 L = 0)
    (z : R ⊗[k] (V ⧸ M.1)) :
    component f φ L M hM (LinearMap.rTensor (V ⧸ M.1) f.toLinearMap z) =
      LinearMap.rTensor (V ⧸ L.1) f.toLinearMap (component (AlgHom.id k R) φ L M hM z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r q =>
    induction q using Submodule.Quotient.induction_on with | _ v
    rw [LinearMap.rTensor_tmul, component_tmul, component_tmul, AlgHom.toLinearMap_id,
      LinearMap.rTensor_id, LinearMap.id_apply, rTensor_smul, AlgHom.toLinearMap_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem mapCLM_comp (f : R →ₐ[k] R')
    (φ χ : TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) :
    mapCLM k V f (φ.comp χ) = (mapCLM k V f φ).comp (mapCLM k V f χ) := by
  ext y : 1
  refine Subtype.ext (funext fun L => ?_)
  have h₂ : ∀ x : TensorProduct.completedTate k V R,
      x.1 (good χ (good φ L)) = 0 → (φ.comp χ x).1 L = 0 := fun x hx =>
    good_spec φ L _ (good_spec χ _ x hx)
  rw [ContinuousLinearMap.comp_apply, mapCLM_val f _ y h₂, mapCLM_val f φ _ (good_spec φ L),
    mapCLM_val f χ y (good_spec χ (good φ L))]
  generalize y.1 (good χ (good φ L)) = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r q =>
    induction q using Submodule.Quotient.induction_on with | _ v
    rw [component_tmul, component_tmul, map_smul, component_rTensor, theta_apply, theta_apply,
      component_id_val]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

private theorem mapCLM_id (f : R →ₐ[k] R') :
    mapCLM k V f (ContinuousLinearMap.id R (TensorProduct.completedTate k V R)) =
      ContinuousLinearMap.id R' _ := by
  ext y : 1
  refine Subtype.ext (funext fun L => ?_)
  rw [mapCLM_val f _ y (M := L) fun x hx => by rwa [ContinuousLinearMap.id_apply],
    ContinuousLinearMap.id_apply]
  generalize y.1 L = z
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul r q =>
    induction q using Submodule.Quotient.induction_on with | _ v
    rw [component_tmul, theta_apply, ContinuousLinearMap.id_apply]
    show r • LinearMap.rTensor (V ⧸ L.1) f.toLinearMap (1 ⊗ₜ Submodule.Quotient.mk v) = _
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one, smul_tmul', smul_eq_mul,
      mul_one]
  | add a b ha hb => simp only [map_add, ha, hb]

private def mapEquiv (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R) :
    TensorProduct.completedTate k V R' ≃L[R'] TensorProduct.completedTate k V R' :=
  ContinuousLinearEquiv.equivOfInverse (mapCLM k V f φ) (mapCLM k V f φ.symm)
    (fun y => by
      rw [← ContinuousLinearMap.comp_apply, ← mapCLM_comp, ContinuousLinearEquiv.coe_symm_comp_coe,
        mapCLM_id, ContinuousLinearMap.id_apply])
    (fun y => by
      rw [← ContinuousLinearMap.comp_apply, ← mapCLM_comp, ContinuousLinearEquiv.coe_comp_coe_symm,
        mapCLM_id, ContinuousLinearMap.id_apply])

private theorem mapEquiv_apply (f : R →ₐ[k] R')
    (φ : TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R)
    (y : TensorProduct.completedTate k V R') : mapEquiv f φ y = mapCLM k V f φ y := rfl

private theorem coe_one_eq :
    ((1 : TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R) :
      TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) =
      ContinuousLinearMap.id R _ :=
  ContinuousLinearMap.ext fun _ => rfl

private theorem coe_mul_eq
    (φ ψ : TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R) :
    ((φ * ψ : TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R) :
      TensorProduct.completedTate k V R →L[R] TensorProduct.completedTate k V R) =
      (φ : TensorProduct.completedTate k V R →L[R] _).comp (ψ : _ →L[R] _) :=
  ContinuousLinearMap.ext fun _ => rfl

private theorem mapEquiv_one (f : R →ₐ[k] R') :
    mapEquiv (V := V) f 1 = 1 :=
  ContinuousLinearEquiv.ext <| funext fun y => by
    rw [mapEquiv_apply, coe_one_eq, mapCLM_id]
    rfl

private theorem mapEquiv_mul (f : R →ₐ[k] R')
    (φ ψ : TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R) :
    mapEquiv f (φ * ψ) = mapEquiv f φ * mapEquiv f ψ :=
  ContinuousLinearEquiv.ext <| funext fun y => by
    rw [mapEquiv_apply, coe_mul_eq, mapCLM_comp]
    rfl

variable (k) in
/-- The restriction map `GL(V)(R) →* GL(V)(R')` of the presheaf `GL(V)` along a `k`-algebra map
`f : R → R'`: `φ ↦ mapCLM k V f φ`, with inverse `mapCLM k V f φ⁻¹` (the type is
`GeneralLinearGroup k V R →* GeneralLinearGroup k V R'`, written out).
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence, §1.5,
prose (pp. 18–19).
Catalogue: rt-def-automorphism-group-presheaf-tate-vector-space. -/
def map {V : Type*} [AddCommGroup V] [Module k V] [UniformSpace V] [IsUniformAddGroup V]
    [IsTateVectorSpace k V] (f : R →ₐ[k] R') :
    (TensorProduct.completedTate k V R ≃L[R] TensorProduct.completedTate k V R) →*
      (TensorProduct.completedTate k V R' ≃L[R'] TensorProduct.completedTate k V R') where
  toFun := mapEquiv f
  map_one' := mapEquiv_one f
  map_mul' := mapEquiv_mul f

end TateVectorSpace.GeneralLinearGroup

end GeneralLinearMap

namespace LieAlgebra
variable (g : Type*) [LieRing g] [LieAlgebra k g]

section Loop

local notation "𝓛" => formalLoopAlgebra k g

/-- The congruence subalgebra `𝔤 ⊗ tᴺ k[[t]] ⊆ 𝔤((t))`: the span of the `f ⊗ x`, `f ∈ tᴺ k[[t]]`.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.5, footnote 3 (p. 27).
Catalogue: rt-def-topology-loop-algebra-g. -/
def loopCongruence (N : ℕ) : Submodule k 𝓛 :=
  .span k {v | ∃ (f : LaurentSeries k) (x : g), (∀ n < (N : ℤ), f.coeff n = 0) ∧ v = f ⊗ₜ x}

/-- The topology of `𝔤((t))`: the `𝔤 ⊗ tᴺ k[[t]]`, `N ≥ 0`, are a basis of neighbourhoods of `0`.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.5, footnote 3 (p. 27).
Catalogue: rt-def-topology-loop-algebra-g. -/
@[instance_reducible] def loopTopology : TopologicalSpace 𝓛 :=
  Submodule.linearTopologyOf k fun L => ∃ N : ℕ, loopCongruence k g N ≤ L

/-- A continuous 2-cochain of `𝔤((t))` (trivial coefficients `k`, `k` discrete): a bilinear map
`𝔤((t)) × 𝔤((t)) → k` continuous on `𝔤((t))²`.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.5, footnote 3 (p. 27).
Catalogue: rt-def-topology-loop-algebra-g. -/
def IsLoopContinuous (c : 𝓛 →ₗ[k] 𝓛 →ₗ[k] k) : Prop :=
  letI := loopTopology k g; @Continuous (_ × _) k _ ⊥ fun p => c p.1 p.2

/-- The continuous 2-cocycles of `𝔤((t))` with trivial coefficients `k`: alternating, with
`c(x, [y, z]) = c([x, y], z) + c(y, [x, z])` (`LieModule.Cohomology.twoCocycle` for the trivial
module, `mem_twoCocycle_iff_of_trivial`), and continuous.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.5, footnote 3 (p. 27).
Catalogue: rt-def-topology-loop-algebra-g. -/
def loopContinuousTwoCocycle : Submodule k (𝓛 →ₗ[k] 𝓛 →ₗ[k] k) where
  carrier := {c | (∀ x, c x x = 0) ∧ (∀ x y z, c x ⁅y, z⁆ = c ⁅x, y⁆ z + c y ⁅x, z⁆) ∧
    IsLoopContinuous k g c}
  zero_mem' := ⟨fun _ => rfl, fun _ _ _ => (add_zero 0).symm,
    @continuous_const _ k (@instTopologicalSpaceProd _ _ (loopTopology k g) (loopTopology k g)) ⊥ 0⟩
  add_mem' := by
    rintro c c' ⟨a, b, h⟩ ⟨a', b', h'⟩
    let := loopTopology k g; let : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    refine ⟨fun x => by simp only [LinearMap.add_apply, a x, a' x, add_zero],
      fun x y z => by simp only [LinearMap.add_apply, b x y z, b' x y z]; abel,
      (continuous_of_discreteTopology (f := fun q : k × k => q.1 + q.2)).comp
        (Continuous.prodMk h h')⟩
  smul_mem' := by
    rintro r c ⟨a, b, h⟩
    let := loopTopology k g; let : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    exact ⟨fun x => by simp only [LinearMap.smul_apply, a x, smul_zero],
      fun x y z => by simp only [LinearMap.smul_apply, b x y z, smul_add],
      (continuous_of_discreteTopology (f := fun m : k => r • m)).comp h⟩

/-- The 2-coboundaries of continuous 1-cochains: `d₁₂ f = -f ∘ [·, ·]` for continuous
1-cochains `f : 𝔤((t)) → k` (`LieModule.Cohomology.d₁₂_apply_apply_ofTrivial`).
See more: Frenkel, Langlands correspondence for loop groups, §1.3.5, footnote 3 (p. 27).
Catalogue: rt-def-topology-loop-algebra-g. -/
def loopContinuousCoboundary : Submodule k (𝓛 →ₗ[k] 𝓛 →ₗ[k] k) where
  carrier := {c | ∃ f : 𝓛 →ₗ[k] k, @Continuous _ _ (loopTopology k g) ⊥ f ∧
    ∀ x y, c x y = -f ⁅x, y⁆}
  zero_mem' := ⟨0, @continuous_const _ k (loopTopology k g) ⊥ 0, fun _ _ => by
    simp only [LinearMap.zero_apply, neg_zero]⟩
  add_mem' := by
    rintro c c' ⟨f, hf, e⟩ ⟨f', hf', e'⟩
    let := loopTopology k g; let : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    exact ⟨f + f', ((continuous_of_discreteTopology (f := fun q : k × k => q.1 + q.2)).comp
      (Continuous.prodMk hf hf')).congr fun _ => rfl, fun x y => by
        simp only [LinearMap.add_apply, e x y, e' x y, neg_add]⟩
  smul_mem' := by
    rintro r c ⟨f, hf, e⟩
    let := loopTopology k g; let : TopologicalSpace k := ⊥
    have : DiscreteTopology k := ⟨rfl⟩
    exact ⟨r • f, ((continuous_of_discreteTopology (f := fun m : k => r • m)).comp hf).congr
      fun _ => rfl, fun x y => by simp only [LinearMap.smul_apply, e x y, smul_neg]⟩

/-- The additive group of the continuous 2-cocycles, the one of the ambient space of cochains
(supplied explicitly: instance search does not find it on the subtype).
See more: Frenkel, Langlands correspondence for loop groups, §1.3.5, footnote 3 (p. 27).
Catalogue: rt-def-topology-loop-algebra-g. -/
instance loopContinuousTwoCocycle.instAddCommGroup :
    AddCommGroup (loopContinuousTwoCocycle k g) :=
  @Submodule.addCommGroup k (𝓛 →ₗ[k] 𝓛 →ₗ[k] k) _
    (inferInstance : AddCommGroup (𝓛 →ₗ[k] 𝓛 →ₗ[k] k)) _ _

/-- `H²_cont(𝔤((t)), k) = Z²_cont/B²_cont`, the `k`-module of continuous 2-cocycles modulo the
coboundaries of continuous 1-cochains (the space classifying central extensions by `k`); the class
map is `Submodule.mkQ`.
See more: Frenkel, Langlands correspondence for loop groups, §1.3.5, footnote 3 (p. 27).
Catalogue: rt-def-topology-loop-algebra-g. -/
abbrev loopContinuousSecondCohomology : Type _ :=
  loopContinuousTwoCocycle k g ⧸
    (loopContinuousCoboundary k g).comap (loopContinuousTwoCocycle k g).subtype

end Loop

variable {k g} in
/-- `𝔤*[[t]]_{(m)} ⊆ 𝔤*((t))`: no coefficients below `tᵐ`, the `tᵐ`-coefficient in `𝔫* = 𝔟₊^⊥`.
`m = -1`: `(𝔫* ⊗ t⁻¹) ⊕ 𝔤*[[t]]`; `m = 0`: `(𝔫* ⊗ 1) ⊕ (𝔤* ⊗ t k[[t]])`.
See more: Frenkel, Langlands correspondence for loop groups, p. 223, prose.
Catalogue: rt-def-filtered-dual-spaces-g-t-g-t. -/
def dualLoopFiltration (b : Submodule k g) (m : ℤ) :
    Submodule k (HahnSeries ℤ (Module.Dual k g)) where
  carrier := {f | (∀ n < m, f.coeff n = 0) ∧ f.coeff m ∈ b.dualAnnihilator}
  zero_mem' := ⟨fun _ _ => rfl, zero_mem _⟩
  add_mem' hf hf' := ⟨fun n hn => by rw [HahnSeries.coeff_add, hf.1 n hn, hf'.1 n hn, add_zero],
    by rw [HahnSeries.coeff_add]; exact add_mem hf.2 hf'.2⟩
  smul_mem' c _ hf := ⟨fun n hn => by rw [HahnSeries.coeff_smul, hf.1 n hn, smul_zero],
    by rw [HahnSeries.coeff_smul]; exact Submodule.smul_mem _ c hf.2⟩

variable [TopologicalSpace g] {B : Type*} [Ring B] [Algebra k B] (ι : g →ₗ[k] B)

local notation "𝒪" => {a : LieSubalgebra k g // IsOpen (a : Set g)}

/-- The completion `B̄ = lim_a B/(B·a)` of `B = U𝔤, Sym 𝔤` (`ι : 𝔤 → B`),
`a ⊆ 𝔤` open subalgebras.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, §1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
def completedAlong : Submodule B (∀ a : 𝒪, B ⧸ Submodule.span B (ι '' a.1)) where
  carrier := {x | ∀ a a' : 𝒪, ∀ h : a'.1 ≤ a.1,
    Submodule.factor (Submodule.span_mono (Set.image_mono h)) (x a') = x a}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy a a' h := by simp only [Pi.add_apply, map_add, hx a a' h, hy a a' h]
  smul_mem' c x hx a a' h := by simp only [Pi.smul_apply, map_smul, hx a a' h]

/-- Right multiplication on `B` is continuous for the left ideals `B·ι(a)`: for `b ∈ B` and `a`
open there is an open `a'` with `B·ι(a')·b ⊆ B·ι(a)` (for `B = U𝔤, Sym 𝔤` and `ι` the inclusion,
from the continuity of the bracket). It makes `B̄ = completedAlong k g ι` an algebra.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
class IsRightContinuousAlong : Prop where
  /-- For `b` and `a` there is `a'` with `B·ι(a')·b ⊆ B·ι(a)`. -/
  exists_mul_mem (b : B) (a : 𝒪) :
    ∃ a' : 𝒪, ∀ j ∈ Submodule.span B (ι '' a'.1), j * b ∈ Submodule.span B (ι '' a.1)

/-- For `B` commutative (`B = Sym 𝔤`) the left ideals `B·ι(a)` are two-sided, and `a' = a` serves:
`Sym̄g = completedAlong k g (SymmetricAlgebra.ι k g)` is an algebra with no further hypothesis.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
instance IsRightContinuousAlong.instOfCommRing {B : Type*} [CommRing B] [Algebra k B]
    (ι : g →ₗ[k] B) : IsRightContinuousAlong k g ι :=
  ⟨fun b a => ⟨a, fun j hj => by rw [mul_comm]; exact Submodule.smul_mem _ b hj⟩⟩

namespace completedAlong
variable {k g ι}

/-- The inverse-limit topology on `B̄ = lim_a B/(B·a)`, each `B/(B·a)` discrete.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
instance instTopologicalSpace : TopologicalSpace (completedAlong k g ι) :=
  .induced Subtype.val (@Pi.topologicalSpace _ _ fun _ => ⊥)

variable [IsRightContinuousAlong k g ι]

/-- Auxiliary to the product of `B̄`: the component at `a` of `x · y` is `x_{a'} · b`, `b` a lift
of `y_a` and `a'` as in `IsRightContinuousAlong` for `b` and `a`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
def mulAux (x y : completedAlong k g ι) (a : 𝒪) : B ⧸ Submodule.span B (ι '' a.1) :=
  Submodule.Quotient.mk ((Submodule.Quotient.mk_surjective _ (x.1
    (IsRightContinuousAlong.exists_mul_mem (ι := ι)
      (Submodule.Quotient.mk_surjective _ (y.1 a)).choose a).choose)).choose *
    (Submodule.Quotient.mk_surjective _ (y.1 a)).choose)

section RingObligations

omit [IsRightContinuousAlong k g ι] in
private theorem mk_eq_of_le (x : completedAlong k g ι) {a a' : 𝒪} (h : a'.1 ≤ a.1) {c : B}
    (hc : Submodule.Quotient.mk c = x.1 a') : Submodule.Quotient.mk c = x.1 a := by
  rw [← x.2 a a' h, ← hc]
  exact (Submodule.factor_mk _ _).symm

omit [IsRightContinuousAlong k g ι] in
private theorem exists_le_le (a₁ a₂ : 𝒪) : ∃ a₃ : 𝒪, a₃.1 ≤ a₁.1 ∧ a₃.1 ≤ a₂.1 :=
  ⟨⟨a₁.1 ⊓ a₂.1, by rw [LieSubalgebra.coe_inf]; exact a₁.2.inter a₂.2⟩, inf_le_left, inf_le_right⟩

omit [IsRightContinuousAlong k g ι] in
private theorem mul_mem_of_le {a₁ a₂ a : 𝒪} (h : a₁.1 ≤ a₂.1) {b : B}
    (h₂ : ∀ j ∈ Submodule.span B (ι '' a₂.1), j * b ∈ Submodule.span B (ι '' a.1)) :
    ∀ j ∈ Submodule.span B (ι '' a₁.1), j * b ∈ Submodule.span B (ι '' a.1) :=
  fun j hj => h₂ j (Submodule.span_mono (Set.image_mono h) hj)

omit [IsRightContinuousAlong k g ι] in
private theorem mk_mul_eq (x : completedAlong k g ι) {a : 𝒪}
    {b b' : B} {y : B ⧸ Submodule.span B (ι '' a.1)} (hb : Submodule.Quotient.mk b = y)
    (hb' : Submodule.Quotient.mk b' = y) {a₁ a₂ : 𝒪}
    (h₁ : ∀ j ∈ Submodule.span B (ι '' a₁.1), j * b ∈ Submodule.span B (ι '' a.1))
    (h₂ : ∀ j ∈ Submodule.span B (ι '' a₂.1), j * b' ∈ Submodule.span B (ι '' a.1)) {c c' : B}
    (hc : Submodule.Quotient.mk c = x.1 a₁) (hc' : Submodule.Quotient.mk c' = x.1 a₂) :
    (Submodule.Quotient.mk (c * b) : B ⧸ Submodule.span B (ι '' a.1)) =
      Submodule.Quotient.mk (c' * b') := by
  obtain ⟨a₃, l₁, l₂⟩ := exists_le_le a₁ a₂
  obtain ⟨c₁, hc₁⟩ := Submodule.Quotient.mk_surjective _ (x.1 a₃)
  have e₁ := (Submodule.Quotient.eq _).1 (hc.trans (mk_eq_of_le x l₁ hc₁).symm)
  have e₂ := (Submodule.Quotient.eq _).1 ((mk_eq_of_le x l₂ hc₁).trans hc'.symm)
  have e₃ := (Submodule.Quotient.eq _).1 (hb.trans hb'.symm)
  rw [Submodule.Quotient.eq, show c * b - c' * b' = (c - c₁) * b + c₁ • (b - b') + (c₁ - c') * b'
    by simp only [smul_eq_mul, sub_mul, mul_sub]; abel]
  exact add_mem (add_mem (h₁ _ e₁) (Submodule.smul_mem _ _ e₃)) (h₂ _ e₂)

private theorem mulAux_eq (x y : completedAlong k g ι) {a : 𝒪} {b : B}
    (hb : Submodule.Quotient.mk b = y.1 a) {a' : 𝒪}
    (ha' : ∀ j ∈ Submodule.span B (ι '' a'.1), j * b ∈ Submodule.span B (ι '' a.1)) {c : B}
    (hc : Submodule.Quotient.mk c = x.1 a') : mulAux x y a = Submodule.Quotient.mk (c * b) :=
  mk_mul_eq x (Submodule.Quotient.mk_surjective _ (y.1 a)).choose_spec hb
    (IsRightContinuousAlong.exists_mul_mem (ι := ι) _ a).choose_spec ha'
    (Submodule.Quotient.mk_surjective _ (x.1 _)).choose_spec hc

private def mul' (x y : completedAlong k g ι) : completedAlong k g ι :=
  ⟨mulAux x y, fun a a' h => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 a')
    obtain ⟨a'', h''⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) b a'
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 a'')
    rw [mulAux_eq x y hb h'' hc, mulAux_eq x y (mk_eq_of_le y h hb)
      (fun j hj => Submodule.span_mono (Set.image_mono h) (h'' j hj)) hc]
    exact Submodule.factor_mk _ _⟩

omit [IsRightContinuousAlong k g ι] in
private def one' : completedAlong k g ι :=
  ⟨fun _ => Submodule.Quotient.mk 1, fun _ _ _ => Submodule.factor_mk _ _⟩

private theorem mul_val_eq (x y : completedAlong k g ι) {a : 𝒪} {b : B}
    (hb : Submodule.Quotient.mk b = y.1 a) {a' : 𝒪}
    (ha' : ∀ j ∈ Submodule.span B (ι '' a'.1), j * b ∈ Submodule.span B (ι '' a.1)) {c : B}
    (hc : Submodule.Quotient.mk c = x.1 a') : (mul' x y).1 a = Submodule.Quotient.mk (c * b) :=
  mulAux_eq x y hb ha' hc

private theorem mul_assoc' (x y z : completedAlong k g ι) :
    mul' (mul' x y) z = mul' x (mul' y z) :=
  Subtype.ext <| funext fun a => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 a)
    obtain ⟨a₁, h₁⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) c a
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 a₁)
    obtain ⟨a₂, h₂⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) b a₁
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (x.1 a₂)
    rw [mul_val_eq _ _ hc h₁ (mul_val_eq x y hb h₂ hd).symm,
      mul_val_eq x (mul' y z) (mul_val_eq y z hc h₁ hb).symm
        (fun j hj => by rw [← mul_assoc]; exact h₁ _ (h₂ j hj)) hd, mul_assoc]

private theorem one_mul' (x : completedAlong k g ι) : mul' one' x = x :=
  Subtype.ext <| funext fun a => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.1 a)
    obtain ⟨a₁, h₁⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) b a
    rw [mul_val_eq _ _ hb h₁ (c := 1) rfl, one_mul, hb]

private theorem mul_one' (x : completedAlong k g ι) : mul' x one' = x :=
  Subtype.ext <| funext fun a => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 a)
    rw [mul_val_eq _ _ (b := 1) rfl (fun j hj => by rwa [mul_one]) hc, mul_one, hc]

private theorem left_distrib' (x y z : completedAlong k g ι) :
    mul' x (y + z) = mul' x y + mul' x z :=
  Subtype.ext <| funext fun a => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 a)
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 a)
    obtain ⟨a₁, h₁⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) b a
    obtain ⟨a₂, h₂⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) c a
    obtain ⟨a₃, l₁, l₂⟩ := exists_le_le a₁ a₂
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (x.1 a₃)
    have k₁ := mul_mem_of_le l₁ h₁
    have k₂ := mul_mem_of_le l₂ h₂
    have hbc : Submodule.Quotient.mk (b + c) = (y + z).1 a := by
      rw [Submodule.coe_add, Pi.add_apply, ← hb, ← hc, Submodule.Quotient.mk_add]
    rw [Submodule.coe_add, Pi.add_apply,
      mul_val_eq x _ hbc (fun j hj => by rw [mul_add]; exact add_mem (k₁ j hj) (k₂ j hj)) hd,
      mul_val_eq x y hb k₁ hd, mul_val_eq x z hc k₂ hd, mul_add, Submodule.Quotient.mk_add]

private theorem right_distrib' (x y z : completedAlong k g ι) :
    mul' (x + y) z = mul' x z + mul' y z :=
  Subtype.ext <| funext fun a => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 a)
    obtain ⟨a₁, h₁⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) c a
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (x.1 a₁)
    obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective _ (y.1 a₁)
    have hde : Submodule.Quotient.mk (d + e) = (x + y).1 a₁ := by
      rw [Submodule.coe_add, Pi.add_apply, ← hd, ← he, Submodule.Quotient.mk_add]
    rw [Submodule.coe_add, Pi.add_apply, mul_val_eq _ z hc h₁ hde, mul_val_eq x z hc h₁ hd,
      mul_val_eq y z hc h₁ he, add_mul,
      Submodule.Quotient.mk_add]

private theorem zero_mul' (x : completedAlong k g ι) : mul' 0 x = 0 :=
  Subtype.ext <| funext fun a => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.1 a)
    obtain ⟨a₁, h₁⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) b a
    rw [mul_val_eq _ _ hb h₁ (c := 0) ((Submodule.Quotient.mk_zero _).trans rfl), zero_mul,
      Submodule.Quotient.mk_zero, Submodule.coe_zero, Pi.zero_apply]

private theorem mul_zero' (x : completedAlong k g ι) : mul' x 0 = 0 :=
  Subtype.ext <| funext fun a => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 a)
    rw [mul_val_eq _ _ (b := 0) ((Submodule.Quotient.mk_zero _).trans rfl)
      (fun j _ => by rw [mul_zero]; exact zero_mem _) hc, mul_zero, Submodule.Quotient.mk_zero,
      Submodule.coe_zero, Pi.zero_apply]

private theorem smul_mul' (r : k) (x y : completedAlong k g ι) :
    mul' (r • x) y = r • mul' x y :=
  Subtype.ext <| funext fun a => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 a)
    obtain ⟨a₁, h₁⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) b a
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 a₁)
    have hrc : Submodule.Quotient.mk (r • c) = (r • x).1 a₁ := by
      rw [Submodule.coe_smul_of_tower, Pi.smul_apply, ← hc, Submodule.Quotient.mk_smul]
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_val_eq _ y hb h₁ hrc,
      mul_val_eq x y hb h₁ hc,
      smul_mul_assoc,
      Submodule.Quotient.mk_smul]

private theorem mul_smul' (r : k) (x y : completedAlong k g ι) :
    mul' x (r • y) = r • mul' x y :=
  Subtype.ext <| funext fun a => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 a)
    obtain ⟨a₁, h₁⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) b a
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 a₁)
    have hrb : Submodule.Quotient.mk (r • b) = (r • y).1 a := by
      rw [Submodule.coe_smul_of_tower, Pi.smul_apply, ← hb, Submodule.Quotient.mk_smul]
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_val_eq x _ hrb (fun j hj => by
        rw [mul_smul_comm]; exact Submodule.smul_of_tower_mem _ r (h₁ j hj)) hc,
      mul_val_eq x y hb h₁ hc, mul_smul_comm, Submodule.Quotient.mk_smul]

end RingObligations

/-- The product of `B̄`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
instance instMul : Mul (completedAlong k g ι) :=
  ⟨mul'⟩

/-- The unit of `B̄`, the constant family `1`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
instance instOne : One (completedAlong k g ι) :=
  ⟨one'⟩

/-- The ring `B̄`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
instance instRing : Ring (completedAlong k g ι) where
  __ := (inferInstance : AddCommGroup (completedAlong k g ι))
  mul x y := x * y
  one := 1
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

/-- The `k`-algebra `B̄`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
instance instAlgebra : Algebra k (completedAlong k g ι) :=
  Algebra.ofModule smul_mul' mul_smul'

/-- The closure `I ⊆ B̄` of `B̄·𝔨` (`I^cl`, `I_(𝔤,K)`), a left ideal: components in the image of
`B·𝔨`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
def closedIdeal (𝔨 : LieSubalgebra k g) :
    Submodule (completedAlong k g ι) (completedAlong k g ι) where
  carrier := {x | ∀ a, x.1 a ∈ (Submodule.span B (ι '' 𝔨)).map (Submodule.mkQ _)}
  zero_mem' _ := zero_mem _
  add_mem' hx hy a := add_mem (hx a) (hy a)
  smul_mem' c x hx a := by
    obtain ⟨s, hs, e⟩ := hx a
    obtain ⟨a', h'⟩ := IsRightContinuousAlong.exists_mul_mem (ι := ι) s a
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (c.1 a')
    exact ⟨d * s, Submodule.smul_mem _ d hs, (mul_val_eq c x e h' hd).symm⟩

/-- `D̃_(𝔤,K) ⊆ B̄`: the normalizer `{x | I·x ⊆ I}` of `I`, a subalgebra.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
def normalizer (𝔨 : LieSubalgebra k g) : Subalgebra k (completedAlong k g ι) where
  carrier := {x | ∀ y ∈ closedIdeal (ι := ι) 𝔨, y * x ∈ closedIdeal (ι := ι) 𝔨}
  mul_mem' hx hx' y hy := by rw [← mul_assoc]; exact hx' _ (hx y hy)
  one_mem' y hy := by rw [mul_one]; exact hy
  add_mem' hx hx' y hy := by rw [mul_add]; exact add_mem (hx y hy) (hx' y hy)
  zero_mem' y _ := by rw [mul_zero]; exact zero_mem _
  algebraMap_mem' c y hy := by
    rw [← Algebra.commutes, ← Algebra.smul_def]; exact Submodule.smul_of_tower_mem _ c hy

/-- `D_(𝔤,K) = D̃_(𝔤,K)/I_(𝔤,K)`, the quotient algebra by the two-sided ideal `I ∩ D̃` of `D̃`
(for `K` connected, `(Ūg/I)^K`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
abbrev reduction (𝔨 : LieSubalgebra k g) : Type _ :=
  (TwoSidedIdeal.mk' {n : normalizer (ι := ι) 𝔨 | (n : completedAlong k g ι) ∈ closedIdeal 𝔨}
    (closedIdeal 𝔨).zero_mem
    (fun {x y} hx hy => (closedIdeal 𝔨).add_mem (x := (x : completedAlong k g ι))
      (y := (y : completedAlong k g ι)) hx hy)
    (fun {x} hx => (closedIdeal 𝔨).neg_mem (x := (x : completedAlong k g ι)) hx)
    (fun {x _} hy => (closedIdeal 𝔨).smul_mem (x : completedAlong k g ι) hy)
    (fun {_ y} hx => y.2 _ hx)).ringCon.Quotient

section Poisson

local notation "𝓢" => SymmetricAlgebra k g
local notation "ιₛ" => SymmetricAlgebra.ι k g
local notation "KK" => kirillovKostantBracket k g

omit [TopologicalSpace g] in
private theorem kk_ι_ι (u y : g) : KK (ιₛ u) (ιₛ y) = ιₛ ⁅u, y⁆ := by
  simp only [kirillovKostantBracket, SymmetricAlgebra.biderivation,
    SymmetricAlgebra.extendDerivation, Derivation.coe_mk'_linearMap, LinearMap.flip_apply,
    LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    LinearMap.compr₂_apply, LieHom.coe_toLinearMap, ad_apply, SymmetricAlgebra.lift_ι_apply,
    TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

omit [TopologicalSpace g] in
private theorem exists_derivation (z : 𝓢) : ∃ D : Derivation k 𝓢 𝓢, ∀ c, KK c z = D c := by
  simp only [kirillovKostantBracket, SymmetricAlgebra.biderivation, LinearMap.flip_apply,
    LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact ⟨_, fun _ => rfl⟩

omit [TopologicalSpace g] in
private theorem kk_mul (c b z : 𝓢) : KK (c * b) z = c * KK b z + b * KK c z := by
  obtain ⟨D, hD⟩ := exists_derivation z
  simp only [hD, Derivation.leibniz, smul_eq_mul]

omit [TopologicalSpace g] in
private theorem kk_algebraMap (r : k) (z : 𝓢) : KK (algebraMap k 𝓢 r) z = 0 := by
  obtain ⟨D, hD⟩ := exists_derivation z
  rw [hD, Derivation.map_algebraMap]

private theorem kk_mem_span {a a' : 𝒪} {y : g} (hle : a'.1 ≤ a.1)
    (had : ∀ u ∈ a'.1, ⁅u, y⁆ ∈ a.1) {b : 𝓢} (hb : b ∈ Submodule.span 𝓢 (ιₛ '' a'.1)) :
    KK b (ιₛ y) ∈ Submodule.span 𝓢 (ιₛ '' a.1) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨u, hu, rfl⟩ := hb
    rw [kk_ι_ι]
    exact Submodule.subset_span ⟨_, had u hu, rfl⟩
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add b c _ _ hb hc => rw [map_add, LinearMap.add_apply]; exact add_mem hb hc
  | smul s b hb' hb =>
    rw [smul_eq_mul, kk_mul]
    refine add_mem (Submodule.smul_mem _ s hb) ?_
    rw [mul_comm]
    exact Submodule.smul_mem _ _ (Submodule.span_mono (Set.image_mono hle) hb')

private theorem kk_mk_mem_of_lift {a a' : 𝒪} {y : g} (hle : a'.1 ≤ a.1)
    (had : ∀ u ∈ a'.1, ⁅u, y⁆ ∈ a.1) {S : Submodule 𝓢 (𝓢 ⧸ Submodule.span 𝓢 (ιₛ '' a.1))}
    {b₀ b : 𝓢} (hb : (Submodule.Quotient.mk b : 𝓢 ⧸ Submodule.span 𝓢 (ιₛ '' a'.1)) =
      Submodule.Quotient.mk b₀) (h₀ : Submodule.Quotient.mk (KK b₀ (ιₛ y)) ∈ S) :
    Submodule.Quotient.mk (KK b (ιₛ y)) ∈ S := by
  have e := kk_mem_span hle had ((Submodule.Quotient.eq _).1 hb)
  rw [map_sub, LinearMap.sub_apply] at e
  rwa [show KK b (ιₛ y) = KK b₀ (ιₛ y) + (KK b (ιₛ y) - KK b₀ (ιₛ y)) by abel,
    Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).2 e, add_zero]

private theorem mul_mem_closedIdeal_right (𝔨 : LieSubalgebra k g)
    {n : completedAlong k g ιₛ} (hn : n ∈ closedIdeal (ι := ιₛ) 𝔨) (p : completedAlong k g ιₛ) :
    n * p ∈ closedIdeal (ι := ιₛ) 𝔨 := fun a => by
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (p.1 a)
  obtain ⟨s, hs, e⟩ := hn a
  exact ⟨s * b, by rw [mul_comm]; exact Submodule.smul_mem _ b hs,
    (mul_val_eq n p hb (fun j hj => by rw [mul_comm]; exact Submodule.smul_mem _ b hj) e).symm⟩

variable (k g) in
/-- `P̃_(𝔤,K) ⊆ Sym̄g`: the Kirillov–Kostant normalizer `{x | {x, I^cl} ⊆ I^cl}` of `I^cl`, i.e.
`{x, ι y} ∈ I^cl` for `y ∈ 𝔨` (`{·, ·}` a biderivation, `I^cl` the closure of `Sym̄g·𝔨`), computed
componentwise: at `a`, `{b, ι y} mod Sym 𝔤·a ∈ Sym 𝔤·𝔨 mod Sym 𝔤·a` for every lift `b` of `x_{a'}`,
`a' ⊆ a` open with `[a', y] ⊆ a` (such `a'` exist when `ad y` is continuous; the class does not
depend on `a'` nor on `b`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
def poissonNormalizer (𝔨 : LieSubalgebra k g) : Subalgebra k (completedAlong k g ιₛ) where
  carrier := {x | ∀ y ∈ 𝔨, ∀ a a' : 𝒪, a'.1 ≤ a.1 → (∀ u ∈ a'.1, ⁅u, y⁆ ∈ a.1) → ∀ b : 𝓢,
    Submodule.Quotient.mk b = x.1 a' → (Submodule.Quotient.mk (KK b (ιₛ y)) :
      𝓢 ⧸ Submodule.span 𝓢 (ιₛ '' a.1)) ∈ (Submodule.span 𝓢 (ιₛ '' 𝔨)).map (Submodule.mkQ _)}
  mul_mem' {x x'} hx hx' y hy a a' hle had d hd := by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x'.1 a')
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 a')
    have e : (x * x').1 a' = Submodule.Quotient.mk (c * b) :=
      mul_val_eq x x' hb (fun j hj => by rw [mul_comm]; exact Submodule.smul_mem _ b hj) hc
    refine kk_mk_mem_of_lift hle had (hd.trans e) ?_
    rw [kk_mul, Submodule.Quotient.mk_add, ← smul_eq_mul, ← smul_eq_mul,
      Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul]
    exact add_mem (Submodule.smul_mem _ c (hx' y hy a a' hle had b hb))
      (Submodule.smul_mem _ b (hx y hy a a' hle had c hc))
  one_mem' y _ a a' hle had b hb := by
    refine kk_mk_mem_of_lift hle had (b₀ := algebraMap k 𝓢 1) (hb.trans ?_) ?_
    · rw [map_one]; rfl
    · rw [kk_algebraMap, Submodule.Quotient.mk_zero]; exact zero_mem _
  add_mem' {x x'} hx hx' y hy a a' hle had d hd := by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.1 a')
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x'.1 a')
    refine kk_mk_mem_of_lift hle had (b₀ := b + c) (hd.trans ?_) ?_
    · rw [Submodule.Quotient.mk_add, hb, hc]; rfl
    · rw [map_add, LinearMap.add_apply, Submodule.Quotient.mk_add]
      exact add_mem (hx y hy a a' hle had b hb) (hx' y hy a a' hle had c hc)
  zero_mem' y _ a a' hle had b hb := by
    refine kk_mk_mem_of_lift hle had (b₀ := 0) (hb.trans ?_) ?_
    · rw [Submodule.Quotient.mk_zero]; rfl
    · rw [map_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero]; exact zero_mem _
  algebraMap_mem' r y _ a a' hle had b hb := by
    refine kk_mk_mem_of_lift hle had (b₀ := algebraMap k 𝓢 r) (hb.trans ?_) ?_
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Submodule.Quotient.mk_smul]; rfl
    · rw [kk_algebraMap, Submodule.Quotient.mk_zero]; exact zero_mem _

variable (k g) in
/-- `P_(𝔤,K) = P̃_(𝔤,K)/I^cl_(𝔤,K)` (formula (10) on `Sym̄g`): the quotient algebra of
`P̃ = poissonNormalizer k g 𝔨` by the ideal `I^cl ∩ P̃` (an ideal: `Sym̄g` is commutative).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§1.2.6, unnumbered (p. 14).
Catalogue: rt-con-completed-algebras-sym-g-g-topological-p-d. -/
abbrev poissonReduction (𝔨 : LieSubalgebra k g) : Type _ :=
  (TwoSidedIdeal.mk' {n : poissonNormalizer k g 𝔨 | (n : completedAlong k g ιₛ) ∈ closedIdeal 𝔨}
    (closedIdeal 𝔨).zero_mem
    (fun {x y} hx hy => (closedIdeal 𝔨).add_mem (x := (x : completedAlong k g ιₛ))
      (y := (y : completedAlong k g ιₛ)) hx hy)
    (fun {x} hx => (closedIdeal 𝔨).neg_mem (x := (x : completedAlong k g ιₛ)) hx)
    (fun {x _} hy => (closedIdeal 𝔨).smul_mem (x : completedAlong k g ιₛ) hy)
    (fun {_ y} hx => mul_mem_closedIdeal_right 𝔨 hx y)).ringCon.Quotient

end Poisson

end completedAlong
end LieAlgebra

namespace BetaGamma
variable (R : Type*) [CommRing R] {A Δ : Type*} [Ring A] [Algebra R A] (a aStar : Δ → ℤ → A)

/-- `A_g⁰ ⊆ A_g`: the (commutative) subalgebra generated by the `a*_{α,n}`.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.3, pp. 139–140, prose.
Catalogue: rt-con-subspaces-g-0-g-1-g-their-completions. -/
def weylZero : Subalgebra R A := Algebra.adjoin R (Set.range (Function.uncurry aStar))

/-- `A_g¹ ⊆ A_g`: the span of the products `P · a_{α,n}`, `P ∈ A_g⁰`.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.3, pp. 139–140, prose.
Catalogue: rt-con-subspaces-g-0-g-1-g-their-completions. -/
def weylOne : Submodule R A :=
  Submodule.span R {x | ∃ P ∈ weylZero R aStar, ∃ α n, x = P * a α n}

variable {a aStar} in
/-- The completion `S̃ ⊆ Ã_g` of `S ⊆ A_g` (`Ã_g⁰`, `Ã_g¹`): `P mod I_{N,M} ∈ S mod I_{N,M}`.
See more: Frenkel, Langlands correspondence for loop groups, §5.3.3, pp. 139–140, prose.
Catalogue: rt-con-subspaces-g-0-g-1-g-their-completions. -/
def completedWeylAlgebra.completionOf (S : Set A) : Set (completedWeylAlgebra a aStar) :=
  {P | ∀ p : ℤ × ℤ, ∃ y ∈ S, Submodule.Quotient.mk y = P.1 p}

end BetaGamma

/-- `U₁^♮ ⊆ U^♮ = A^♮/hA^♮`: the image of `h⁻¹S`, `A^♮ ⊆ A ⊗_R R[h⁻¹]` a subalgebra containing the
`a/h`, `a ∈ S` (the source: `A^♮` generated by `A` and `h⁻¹J_I`, `S = J_I`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
5.6.4 (p. 227).
Catalogue: rt-con-u-1-topological-generation-u. -/
def Algebra.renormalizedDegreeOne {R : Type*} [CommRing R] (h : R) {A : Type*} [Ring A]
    [Algebra R A] (D : Subalgebra R (A ⊗[R] Localization.Away h)) (S : Set A)
    (hS : ∀ a ∈ S, a ⊗ₜ (IsLocalization.Away.invSelf h : Localization.Away h) ∈ D) :
    Set (TwoSidedIdeal.span {algebraMap R D h}).ringCon.Quotient :=
  {u | ∃ a, ∃ ha : a ∈ S, u = RingCon.mk' _ ⟨_, hS a ha⟩}

/-- The closed left ideal generated by `S` (`Ĩ_a`, `I_a` for `S` the image of `a ⊆ 𝔤 ⊗ O`).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.6.3, unnumbered (p. 91).
Catalogue: rt-con-ideals-i-topology-z. -/
def Submodule.closedIdealSpan {A : Type*} [Ring A] [TopologicalSpace A] (S : Set A) :
    Submodule A A :=
  sInf {W | IsClosed (W : Set A) ∧ S ⊆ W}

/-- `𝓘 = I ∩ Z` for a left ideal `I`, an ideal of the centre `Z`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.6.3, unnumbered (p. 91).
Catalogue: rt-con-ideals-i-topology-z. -/
def Submodule.centerIdeal {A : Type*} [Ring A] (I : Submodule A A) : Ideal (Subring.center A) :=
  Ideal.comap (Subring.center A).subtype I

/-- A Harish-Chandra pair `(𝔥, K = Spec H)` with `𝔥` finite-dimensional and `K` an algebraic group, in
the sense of `HopfAlgebra.HarishChandraPair`: `K` acts on `𝔥` by automorphisms of the Lie algebra, and
the map `ι : Lie K → 𝔥` of Lie algebras is `K`-equivariant, with the derivative of the action of `K` as
the bracket with its image.
See more: Raskin, W-algebras and Whittaker categories, §A.11, unnumbered (p. 66).
Catalogue: rt-def-harish-chandra-pair-5. -/
abbrev LieAlgebra.AlgebraicHarishChandraPair (H : Type _) [CommRing H] [HopfAlgebra k H]
    (h : Type*) [LieRing h] [LieAlgebra k h] [FiniteDimensional k h] [Algebra.FiniteType k H] :
    Type _ :=
  HopfAlgebra.HarishChandraPair k H h
