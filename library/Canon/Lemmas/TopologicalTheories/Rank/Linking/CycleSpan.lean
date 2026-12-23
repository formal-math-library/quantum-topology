/-
Twisted cycles of degree one are multiples of the loop of a cyclic module.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Linking.CrossedCochain
import Canon.Lemmas.TopologicalTheories.Rank.Survival.LoopBoundary
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Adjoint
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Twisted cycles of degree one

The functionals of twisted chains of degree one, modulo those of boundaries, receive a crossed
homomorphism of the fundamental group, the class of a loop. So if the crossed homomorphisms that
vanish at a loop of degree zero vanish on the kernel of the degree, every twisted cycle is a
multiple of that loop up to boundaries.

## Main results

* `FarTopology.Rank.Linking.exists_chainValue_sub_mem`: the cycle is a multiple of the loop.
* `FarTopology.Rank.Linking.smul_loopFunctional_mem`: what kills the loop in the module does so
  among chains.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open TopManifold TopManifold.IsEquivariantL2Signature GroupRing
open MonoidAlgebra Multiplicative LaurentPolynomial
open TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rank.Linking

variable {X : Type} [TopologicalSpace X] {a : singularCochain X (Multiplicative ℤ) 1}

/-- The inversion of the variable. -/
def flipHom : LaurentAlgebra →+* LaurentAlgebra :=
  MonoidAlgebra.mapDomainRingHom ℂ (invMonoidHom : Multiplicative ℤ →* Multiplicative ℤ)

/-- The inversion on a monomial. -/
@[simp] theorem flipHom_single (g : Multiplicative ℤ) (c : ℂ) :
    flipHom (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := by
  simp [flipHom]

/-- The inversion is an involution. -/
@[simp] theorem flipHom_flipHom (r : LaurentAlgebra) : flipHom (flipHom r) = r := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single g c => simp

/-- The functionals whose flips are values of boundaries. -/
def flippedBoundaries (a : singularCochain X (Multiplicative ℤ) 1) :
    Submodule LaurentAlgebra (singularCochain X LaurentAlgebra 1 → LaurentAlgebra) where
  carrier := {F | (fun φ => flipHom (F φ)) ∈ boundaryFunctionals a 1}
  zero_mem' := by
    show (fun φ => flipHom 0) ∈ boundaryFunctionals a 1
    simp only [map_zero]
    exact zero_mem (boundaryFunctionals a 1)
  add_mem' {F G} hF hG := by
    show (fun φ => flipHom (F φ + G φ)) ∈ boundaryFunctionals a 1
    simp only [map_add]
    exact add_mem hF hG
  smul_mem' r F hF := by
    obtain ⟨c, hc⟩ := mem_boundaryFunctionals.1 hF
    refine mem_boundaryFunctionals.2
      ⟨Finsupp.mapRange.addMonoidHom (AddMonoidHom.mulLeft (flipHom r)) c, fun φ => ?_⟩
    show flipHom (r * F φ) = _
    rw [map_mul, show flipHom (F φ) = _ from hc φ]
    clear hc
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' h h' => simp only [map_add, Pi.add_apply, mul_add, h, h']
    | single σ b =>
      rw [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, chainValue_single,
        chainValue_single, AddMonoidHom.coe_mulLeft]
      ring

/-- The functionals modulo the flipped boundaries. -/
abbrev Cycles (a : singularCochain X (Multiplicative ℤ) 1) : Type :=
  (singularCochain X LaurentAlgebra 1 → LaurentAlgebra) ⧸ flippedBoundaries a

/-- The class of an edge. -/
def edgeClass (a : singularCochain X (Multiplicative ℤ) 1)
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : Cycles a :=
  Submodule.Quotient.mk fun φ => flipHom (adjointElement (φ e))

/-- The relation of a triangle. -/
theorem edgeClass_triangle (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    edgeClass a ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) =
      edgeClass a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) +
        monomial (a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ)) •
          edgeClass a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) := by
  rw [edgeClass, edgeClass, edgeClass, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    eq_comm, Submodule.Quotient.eq]
  refine mem_boundaryFunctionals.2 ⟨Finsupp.single σ 1, fun φ => ?_⟩
  rw [chainValue_single, equivariantCoboundary_one, mul_one]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub, map_mul,
    flipHom_flipHom, adjointElement_add, adjointElement_sub, adjointElement_mul, monomial,
    flipHom_single, adjointElement_single, map_one]
  ring

variable (ha : IsGroupCocycle a)

/-- The class of an edge over its degree, in the semidirect product. -/
def classCochain (a : singularCochain X (Multiplicative ℤ) 1) :
    letI := laurentModule (Cycles a); singularCochain X (Model.Values (Cycles a)) 1 :=
  letI := laurentModule (Cycles a)
  fun e => ⟨ofAdd (edgeClass a e), a e⟩

include ha in
/-- It is a cocycle. -/
theorem isGroupCocycle_classCochain :
    letI := laurentModule (Cycles a); IsGroupCocycle (classCochain a) := by
  let := laurentModule (Cycles a)
  refine Rho.isGroupCocycle_of_isCocycle fun σ =>
    SemidirectProduct.ext ?_ (isCocycle_of_isGroupCocycle ha σ)
  refine toAdd.injective ?_
  simp only [classCochain, SemidirectProduct.mul_left, Alexander.tAut_apply, toAdd_mul,
    toAdd_ofAdd]
  rw [edgeClass_triangle σ]
  congr 1
  show laurentMap (T _) • (_ : Cycles a) = _
  rw [laurentMap_T, ofAdd_toAdd]

/-- The class of a loop, as a function on the fundamental group. -/
def loopCrossed (x : X) (g : FundamentalGroup X x) : Cycles a :=
  letI := laurentModule (Cycles a)
  (cocycleHom (isGroupCocycle_classCochain ha) x g).left.toAdd

/-- The degree of the lifted loop. -/
theorem cocycleHom_classCochain_right (x : X) (g : FundamentalGroup X x) :
    letI := laurentModule (Cycles a)
    (cocycleHom (isGroupCocycle_classCochain ha) x g).right = cocycleHom ha x g := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  rfl

/-- The class of a loop is crossed over the degree. -/
theorem loopCrossed_mul (x : X) (g h : FundamentalGroup X x) :
    loopCrossed ha x (g * h) =
      loopCrossed ha x g + monomial (cocycleHom ha x g) • loopCrossed ha x h := by
  let := laurentModule (Cycles a)
  simp only [loopCrossed, map_mul, SemidirectProduct.mul_left, toAdd_mul, Alexander.tAut_apply,
    toAdd_ofAdd]
  congr 1
  show laurentMap (T _) • (_ : Cycles a) = _
  rw [laurentMap_T, ofAdd_toAdd, cocycleHom_classCochain_right]

/-- The value of the class on the class of a loop. -/
theorem loopCrossed_mk {x : X} (γ : Path x x) :
    loopCrossed ha x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      -(monomial (a (ofPath γ))⁻¹ • edgeClass a (ofPath γ)) := by
  let := laurentModule (Cycles a)
  simp only [loopCrossed, cocycleHom_mk, SemidirectProduct.inv_left, classCochain,
    Alexander.tAut_apply, toAdd_ofAdd, toAdd_inv, smul_neg]
  congr 1
  show laurentMap (T _) • (_ : Cycles a) = _
  rw [laurentMap_T]
  rfl

/-- **Annihilators.** A polynomial that kills every crossed value on a loop of degree zero kills
the loop among chains. -/
theorem smul_loopFunctional_mem {x : X} (γ : Path x x) (hγ : a (ofPath γ) = 1) {r : LaurentAlgebra}
    (hr : r • loopCrossed ha x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 0) :
    (fun φ => adjointElement (φ (ofPath γ)) * flipHom r) ∈ boundaryFunctionals a 1 := by
  rw [loopCrossed_mk, hγ, inv_one, monomial, ← one_def, one_smul, smul_neg, neg_eq_zero, edgeClass,
    ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hr
  have h : (fun φ => flipHom (r * flipHom (adjointElement (φ (ofPath γ))))) ∈
      boundaryFunctionals a 1 := hr
  simpa only [map_mul, flipHom_flipHom, mul_comm] using h

/-- The starting point of an edge. -/
abbrev src (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : X := toMap e (stdSimplex.vertex 0)

/-- The end point of an edge. -/
abbrev tgt (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : X := toMap e (stdSimplex.vertex 1)

/-- A twisted cycle sums every function of the end points to zero. -/
theorem sum_endpoints_eq_zero {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ LaurentAlgebra}
    (hc : ∀ b, chainValue 1 c (equivariantCoboundary a b) = 0) {A : Type} [AddCommGroup A]
    [Module LaurentAlgebra A] (Q : X → A) :
    ∑ e ∈ c.support, flipHom (c e) • (monomial (a e) • Q (tgt e) - Q (src e)) = 0 := by
  classical
  have hy : ∀ y, ∑ e ∈ c.support, ((if tgt e = y then flipHom (c e) * monomial (a e) else 0) -
      if src e = y then flipHom (c e) else 0) = 0 := fun y => by
    have h := congrArg flipHom (hc fun τ => if toMap τ (stdSimplex.vertex 0) = y then 1 else 0)
    rw [map_zero, ← c.sum_single, map_finsuppSum, Finsupp.sum, Finset.sum_apply, map_sum] at h
    refine (Finset.sum_congr rfl fun e _ => ?_).trans h
    rw [chainValue_single, equivariantCoboundary_zero]
    have hv0 : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 0 e) (stdSimplex.vertex 0) = tgt e := by
      rw [δ_eq_reindex, Knot.CassonGordon.toMap_reindex_vertex]; rfl
    have hv1 : toMap ((TopCat.toSSet.obj (TopCat.of X)).δ 1 e) (stdSimplex.vertex 0) = src e := by
      rw [δ_eq_reindex, Knot.CassonGordon.toMap_reindex_vertex]; rfl
    simp only [hv0, hv1]
    rw [adjointElement_sub, adjointElement_mul, map_mul, map_sub, map_mul]
    split_ifs <;> simp [monomial] <;> ring
  simp only [smul_sub, smul_smul]
  let S := c.support.image tgt ∪ c.support.image src
  have hexp : ∀ (f : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → X), c.support.image f ⊆ S →
      ∀ w : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → LaurentAlgebra,
      ∑ e ∈ c.support, w e • Q (f e) =
        ∑ y ∈ S, (∑ e ∈ c.support, if f e = y then w e else 0) • Q y := fun f hf w => by
    simp only [Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.sum_ite_eq S, if_pos (hf (Finset.mem_image_of_mem f he))]
  rw [Finset.sum_sub_distrib, hexp tgt Finset.subset_union_left _,
    hexp src Finset.subset_union_right fun e => flipHom (c e), ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [← sub_smul, ← Finset.sum_sub_distrib, hy, zero_smul]

/-- Geometric sums: `1 - t` divides `1 - tⁿ`. -/
theorem exists_mul_eq_one_sub (g : Multiplicative ℤ) :
    ∃ D : LaurentAlgebra, (1 - monomial (ofAdd 1)) * D = 1 - monomial g := by
  obtain ⟨n, rfl⟩ := ofAdd.surjective g
  have h : ∀ k : ℤ, monomial (ofAdd k) * monomial (ofAdd 1) = monomial (ofAdd (k + 1)) :=
    fun k => by
    rw [monomial, monomial, monomial, single_mul_single, mul_one, ofAdd_add]
  induction n using Int.induction_on with
  | zero => exact ⟨0, by rw [ofAdd_zero, monomial, monomial, ← one_def, mul_zero, sub_self]⟩
  | succ k hk =>
    obtain ⟨D, hD⟩ := hk
    exact ⟨D + monomial (ofAdd (k : ℤ)), by linear_combination hD - h k⟩
  | pred k hk =>
    obtain ⟨D, hD⟩ := hk
    refine ⟨D - monomial (ofAdd (-(k : ℤ) - 1)), ?_⟩
    have h' := h (-(k : ℤ) - 1)
    rw [sub_add_cancel] at h'
    linear_combination hD + h'

/-- The element `1 - t` is not zero. -/
theorem one_sub_monomial_ne_zero : (1 - monomial (ofAdd 1) : LaurentAlgebra) ≠ 0 := fun h => by
  have h1 := congrArg (fun r : LaurentAlgebra => r.coeff (ofAdd 1)) (sub_eq_zero.1 h)
  simp [monomial, one_def] at h1

/-- Monomials multiply by adding degrees. -/
theorem monomial_mul (g h : Multiplicative ℤ) : monomial g * monomial h = monomial (g * h) := by
  rw [monomial, monomial, monomial, single_mul_single, mul_one]

/-- The monomial of degree zero. -/
theorem monomial_one : monomial (1 : Multiplicative ℤ) = 1 := (one_def).symm

include ha in
/-- The class of a composed path. -/
theorem edgeClass_trans {y z u : X} (γ : Path y z) (δ : Path z u) :
    edgeClass a (ofPath (γ.trans δ)) =
      edgeClass a (ofPath γ) + monomial (a (ofPath γ)) • edgeClass a (ofPath δ) := by
  let := laurentModule (Cycles a)
  have h := congrArg (fun v : Model.Values (Cycles a) => v.left.toAdd)
    ((isCocycle_of_isGroupCocycle (isGroupCocycle_classCochain ha)).ofPath_trans γ δ)
  simp only [classCochain, SemidirectProduct.mul_left, toAdd_mul, Alexander.tAut_apply,
    toAdd_ofAdd] at h
  rw [h]
  congr 1
  show laurentMap (T _) • (_ : Cycles a) = _
  rw [laurentMap_T, ofAdd_toAdd]

include ha in
/-- The class of a reversed path. -/
theorem edgeClass_symm {y z : X} (γ : Path y z) :
    edgeClass a (ofPath γ.symm) = -(monomial (a (ofPath γ))⁻¹ • edgeClass a (ofPath γ)) := by
  let := laurentModule (Cycles a)
  have h := congrArg (fun v : Model.Values (Cycles a) => v.left.toAdd)
    ((isCocycle_of_isGroupCocycle (isGroupCocycle_classCochain ha)).ofPath_symm γ)
  simp only [classCochain, SemidirectProduct.inv_left, Alexander.tAut_apply, toAdd_ofAdd,
    toAdd_inv, smul_neg] at h
  rw [h]
  congr 1
  show laurentMap (T _) • (_ : Cycles a) = _
  rw [laurentMap_T]
  rfl

include ha in
/-- An edge is a loop at the base point and two connecting paths. -/
theorem edgeClass_eq_loop {x : X} (p : ∀ y, Path x y)
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    edgeClass a e =
      -(monomial ((a (ofPath (p (src e))))⁻¹ *
          a (ofPath (((p (src e)).trans (edgePath e)).trans (p (tgt e)).symm))) •
        loopCrossed ha x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (((p (src e)).trans (edgePath e)).trans (p (tgt e)).symm)))) +
      (monomial (a e) • monomial (a (ofPath (p (tgt e))))⁻¹ • edgeClass a (ofPath (p (tgt e))) -
        monomial (a (ofPath (p (src e))))⁻¹ • edgeClass a (ofPath (p (src e)))) := by
  rw [loopCrossed_mk, smul_neg, neg_neg, smul_smul, monomial_mul, mul_inv_cancel_right,
    edgeClass_trans ha, edgeClass_trans ha, edgeClass_symm ha,
    (isCocycle_of_isGroupCocycle ha).ofPath_trans,
    ofPath_edgePath]
  simp only [smul_add, smul_neg, smul_smul, monomial_mul, inv_mul_cancel, monomial_one, one_smul,
    mul_assoc, inv_mul_cancel_left]
  abel

variable [PathConnectedSpace X] {x : X} {γ : Path x x}
  (hγ : a (ofPath γ) = 1) (hd : Function.Surjective (cocycleHom ha x))
  (hker : ∀ (A : Type) [AddCommGroup A] [Module LaurentAlgebra A] (c : FundamentalGroup X x → A),
    (∀ g g', c (g * g') = c g + monomial (cocycleHom ha x g) • c g') →
      c (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = 0 →
        ∀ g, cocycleHom ha x g = 1 → c g = 0)
include hγ hd hker

omit [PathConnectedSpace X] in
/-- Modulo the loop the class of a loop is a multiple of that of a loop of degree one. -/
theorem exists_smul_eq_modulo_loop :
    ∃ (D : Multiplicative ℤ → LaurentAlgebra)
      (m : Cycles a ⧸ Submodule.span LaurentAlgebra
        {loopCrossed ha x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))}),
      (∀ n, (1 - monomial (ofAdd 1)) * D n = 1 - monomial n) ∧
        ∀ g, Submodule.Quotient.mk (loopCrossed ha x g) = D (cocycleHom ha x g) • m := by
  set η := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  set N := Submodule.span LaurentAlgebra {loopCrossed ha x η}
  obtain ⟨g₁, hg₁⟩ := hd (ofAdd 1)
  choose D hD using exists_mul_eq_one_sub
  have hadd : ∀ n k, D (n * k) = D n + monomial n * D k := fun n k =>
    mul_left_cancel₀ one_sub_monomial_ne_zero <| by
      rw [mul_add, hD, hD, mul_left_comm, hD, mul_sub, mul_one, monomial_mul]
      ring
  have h0 : D 1 = 0 := mul_left_cancel₀ one_sub_monomial_ne_zero <| by
    rw [hD, mul_zero, monomial_one, sub_self]
  have h1 : D (ofAdd 1) = 1 :=
    mul_left_cancel₀ one_sub_monomial_ne_zero (by rw [hD, mul_one])
  let q : FundamentalGroup X x → Cycles a ⧸ N := fun g => N.mkQ (loopCrossed ha x g)
  have hcross : ∀ g g', q (g * g') = q g + monomial (cocycleHom ha x g) • q g' := fun g g' => by
    simp only [q, loopCrossed_mul, map_add, map_smul]
  let E : FundamentalGroup X x → Cycles a ⧸ N := fun g => q g - D (cocycleHom ha x g) • q g₁
  have hE : ∀ g g', E (g * g') = E g + monomial (cocycleHom ha x g) • E g' := fun g g' => by
    simp only [E, hcross, map_mul, hadd, add_smul, smul_sub, smul_smul]
    abel
  have hη : E η = 0 := by
    have hη0 : cocycleHom ha x η = 1 := by rw [cocycleHom_mk, hγ, inv_one]
    simp only [E, hη0, h0, zero_smul, sub_zero]
    exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_span_singleton_self _)
  have hE₁ : E g₁ = 0 := by simp only [E, hg₁, h1, one_smul, sub_self]
  let S : Subgroup (FundamentalGroup X x) :=
    { carrier := {g | E g = 0}
      one_mem' := by
        have h := hE 1 1
        rw [one_mul, map_one, monomial_one, one_smul] at h
        exact left_eq_add.1 h
      mul_mem' := fun {g g'} (h : E g = 0) (h' : E g' = 0) => by
        show E (g * g') = 0
        rw [hE, h, h', smul_zero, add_zero]
      inv_mem' := fun {g} (h : E g = 0) => by
        show E g⁻¹ = 0
        have h' := hE g⁻¹ g
        rw [inv_mul_cancel, h, smul_zero, add_zero] at h'
        have h'' := hE 1 1
        rw [one_mul, map_one, monomial_one, one_smul] at h''
        rw [← h', left_eq_add.1 h''] }
  refine ⟨D, q g₁, hD, fun g => sub_eq_zero.1 ?_⟩
  have hk : g * (g₁ ^ (cocycleHom ha x g).toAdd)⁻¹ ∈ S := hker _ E hE hη _ <| by
    rw [map_mul, map_inv, map_zpow, hg₁, ← ofAdd_zsmul, zsmul_one, Int.cast_id, ofAdd_toAdd,
      mul_inv_cancel]
  have := S.mul_mem hk (S.zpow_mem (show g₁ ∈ S from hE₁) (cocycleHom ha x g).toAdd)
  rw [inv_mul_cancel_right] at this
  exact this

/-- **Twisted cycles are multiples of the loop.** -/
theorem exists_chainValue_sub_mem
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ LaurentAlgebra}
    (hc : ∀ b, chainValue 1 c (equivariantCoboundary a b) = 0) :
    ∃ r : LaurentAlgebra, (fun φ => chainValue 1 c φ) -
      (fun φ => adjointElement (φ (ofPath γ)) * r) ∈ boundaryFunctionals a 1 := by
  classical
  set N := Submodule.span LaurentAlgebra
    {loopCrossed ha x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))} with hN
  obtain ⟨D, m, hD, hloop⟩ : ∃ (D : Multiplicative ℤ → LaurentAlgebra) (m : Cycles a ⧸ N),
      (∀ n, (1 - monomial (ofAdd 1)) * D n = 1 - monomial n) ∧
        ∀ g, Submodule.Quotient.mk (loopCrossed ha x g) = D (cocycleHom ha x g) • m :=
    exists_smul_eq_modulo_loop ha hγ hd hker
  let p : ∀ y : X, Path x y := fun y => PathConnectedSpace.somePath x y
  let L : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, Path x x := fun e =>
    ((p (src e)).trans (edgePath e)).trans (p (tgt e)).symm
  let w : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → LaurentAlgebra := fun e =>
    monomial ((a (ofPath (p (src e))))⁻¹ * a (ofPath (L e)))
  -- the value of the cycle
  have hval : (Submodule.Quotient.mk fun φ => flipHom (chainValue 1 c φ) : Cycles a) =
      ∑ e ∈ c.support, flipHom (c e) • edgeClass a e := by
    simp only [edgeClass, ← Submodule.Quotient.mk_smul]
    refine Eq.trans ?_ (map_sum (flippedBoundaries a).mkQ _ _)
    refine congrArg Submodule.Quotient.mk (funext fun φ => ?_)
    conv_lhs => rw [← c.sum_single, map_finsuppSum, Finsupp.sum, Finset.sum_apply, map_sum]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [chainValue_single, map_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- the degrees of the loops cancel
  have hs : ∑ e ∈ c.support,
      flipHom (c e) * w e * (1 - monomial (a (ofPath (L e)))⁻¹) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_)
      (sum_endpoints_eq_zero hc fun y => monomial (a (ofPath (p y)))⁻¹)
    have haL : a (ofPath (L e)) =
        a (ofPath (p (src e))) * a e * (a (ofPath (p (tgt e))))⁻¹ := by
      rw [(isCocycle_of_isGroupCocycle ha).ofPath_trans,
        (isCocycle_of_isGroupCocycle ha).ofPath_trans, (isCocycle_of_isGroupCocycle ha).ofPath_symm,
        ofPath_edgePath]
    simp only [w]
    rw [smul_eq_mul, mul_assoc, mul_sub, mul_one, smul_eq_mul, monomial_mul, monomial_mul,
      mul_inv_cancel_right, haL, mul_assoc (a (ofPath (p (src e)))), inv_mul_cancel_left]
  have hmem : N.mkQ (Submodule.Quotient.mk fun φ => flipHom (chainValue 1 c φ)) = 0 := by
    rw [hval, Finset.sum_congr rfl fun e _ => by
      rw [edgeClass_eq_loop ha p e, smul_add, smul_neg, smul_smul], Finset.sum_add_distrib,
      sum_endpoints_eq_zero hc fun y => monomial (a (ofPath (p y)))⁻¹ • edgeClass a (ofPath (p y)),
      add_zero, Finset.sum_neg_distrib, map_neg, neg_eq_zero, map_sum]
    simp only [map_smul, Submodule.mkQ_apply, hloop, cocycleHom_mk, smul_smul]
    rw [← Finset.sum_smul]
    refine (congrArg (· • m) ?_).trans (zero_smul _ _)
    refine mul_left_cancel₀ one_sub_monomial_ne_zero ?_
    rw [mul_zero, Finset.mul_sum, ← hs]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_left_comm, hD]
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero N).1 hmem)
  refine ⟨-flipHom r, ?_⟩
  rw [loopCrossed_mk, hγ, inv_one, monomial_one, one_smul, smul_neg, ← neg_smul, edgeClass,
    ← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq] at hr
  have h : (fun φ => flipHom (flipHom (chainValue 1 c φ) -
      -r * flipHom (adjointElement (φ (ofPath γ))))) ∈ boundaryFunctionals a 1 := hr
  simp only [map_sub, map_mul, map_neg, flipHom_flipHom] at h
  refine (congrArg (· ∈ boundaryFunctionals a 1) (funext fun φ => ?_)).mpr h
  simp only [Pi.sub_apply]
  ring

end FarTopology.Rank.Linking

end
