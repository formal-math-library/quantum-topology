import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Surface.EdgeForm
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.QuantumTrace.Gluing
import Canon.Surface.IdealTriangulation.Balanced
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Lemmas.Skein.QuantumTorusLattice
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Maps of quantum tori into tensor products, and gluings of triangulated surfaces

A pair of homomorphisms of a lattice into two lattices whose forms add up to the given one
induces an algebra map from the quantum torus into the tensor product of the two quantum tori.
This is the algebra map behind the gluing of Chekhov–Fock algebras along an edge: for a gluing
of two triangulated surfaces, the edge form of the glued triangulation is the sum of the edge
forms of the two pieces, and balanced weights pull back to balanced weights.

## Main definitions and results

* `Skein.QuantumTorus.mapTensor`: the algebra map `e a ↦ e (φ₁ a) ⊗ e (φ₂ a)`; it is injective
  when `(φ₁, φ₂)` is jointly injective (`Skein.QuantumTorus.mapTensor_injective`), and
  `Skein.QuantumTorus.e_tmul_e_notMem_range_mapTensor` gives tensor products of generators
  outside its image.
* `Surface.IdealTriangulation.Gluing.edgeForm_eq`,
  `Surface.IdealTriangulation.SelfGluing.edgeForm_eq`: the edge form of a glued triangulation
  in terms of the pieces.
* `Surface.IdealTriangulation.SelfGluing.balancedPullback`: the pull-back of balanced weights
  along the map of edges of a self-gluing; `Gluing.mem_balancedExponents_iff`: a weight on a
  triangulation glued from two pieces is balanced exactly when its two pull-backs are; the
  pull-backs of the weights supported at one edge.
* `Surface.IdealTriangulation.map_val_val_injective`: the tensor product of two balanced
  Chekhov–Fock algebras is contained in the tensor product of the two Chekhov–Fock algebras.
* `Surface.IdealTriangulation.SelfGluing.chekhovFockHom`: the embedding of the full
  Chekhov–Fock algebras induced by a self-gluing, with its values on the generators, its
  injectivity and its uniqueness (`SelfGluing.eq_chekhovFockHom`).
* The faces, the boundary edges and the topology of a gluing: `Gluing.card_face`,
  `Gluing.card_edge`, `Gluing.isBoundaryEdge_edgeMap₁_iff`, `Gluing.map₁_injective`,
  `Gluing.map₁_eq_map₂_iff`, `Gluing.range_map₁_inter_range_map₂`, `Gluing.image_edgeSet₁`,
  `Gluing.isQuotientMap_sumElim`, `Gluing.exists_homeomorph_of_edge_eq`, and for a self-gluing
  `SelfGluing.map_eq_map_iff`, `SelfGluing.isQuotientMap_map`, `SelfGluing.image_edgeSet`,
  `SelfGluing.exists_homeomorph_of_edge_eq`.
-/

open scoped TensorProduct

namespace Skein.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ}
  {Λ Λ₁ Λ₂ : Type*} [AddCommGroup Λ] [AddCommGroup Λ₁] [AddCommGroup Λ₂]
  {ω : Λ →+ Λ →+ ℤ} {ω₁ : Λ₁ →+ Λ₁ →+ ℤ} {ω₂ : Λ₂ →+ Λ₂ →+ ℤ}

/-- Two homomorphisms of lattices `φ₁`, `φ₂` such that the form `ω` is the sum of the pull-backs
of `ω₁` and `ω₂` induce an algebra map from the quantum torus of `ω` to the tensor product of the
quantum tori of `ω₁` and `ω₂`, sending `e a` to `e (φ₁ a) ⊗ e (φ₂ a)`. -/
noncomputable def mapTensor (φ₁ : Λ →+ Λ₁) (φ₂ : Λ →+ Λ₂)
    (h : ∀ a b, ω₁ (φ₁ a) (φ₁ b) + ω₂ (φ₂ a) (φ₂ b) = ω a b) :
    QuantumTorus R q ω →ₐ[R] QuantumTorus R q ω₁ ⊗[R] QuantumTorus R q ω₂ :=
  lift (fun a => e q ω₁ (φ₁ a) ⊗ₜ[R] e q ω₂ (φ₂ a))
    (fun a b => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, e_mul_e, e_mul_e, ← h, map_add, map_add,
        TensorProduct.smul_tmul_smul, zpow_add, Units.val_mul])
    (by rw [map_zero, map_zero, e_zero, e_zero, Algebra.TensorProduct.one_def])

/-- `mapTensor φ₁ φ₂ h` sends the generator `e a` to `e (φ₁ a) ⊗ e (φ₂ a)`. -/
theorem mapTensor_e (φ₁ : Λ →+ Λ₁) (φ₂ : Λ →+ Λ₂)
    (h : ∀ a b, ω₁ (φ₁ a) (φ₁ b) + ω₂ (φ₂ a) (φ₂ b) = ω a b) (a : Λ) :
    mapTensor (R := R) (q := q) φ₁ φ₂ h (e q ω a) = e q ω₁ (φ₁ a) ⊗ₜ[R] e q ω₂ (φ₂ a) :=
  lift_e _ _ _ a

/-- The tensor products `e a ⊗ e b` of the generators of two quantum tori are the vectors of a
basis of the tensor product. -/
theorem tensorProduct_basis_apply (a : Λ₁) (b : Λ₂) :
    ((basis (R := R) q ω₁).tensorProduct (basis (R := R) q ω₂)) (a, b) =
      e q ω₁ a ⊗ₜ[R] e q ω₂ b := by
  rw [Module.Basis.tensorProduct_apply, basis_apply, basis_apply]

/-- Over a nontrivial ring, the tensor products `e a ⊗ e b` of the generators of two quantum
tori are pairwise different. -/
theorem e_tmul_e_injective [Nontrivial R] :
    Function.Injective fun p : Λ₁ × Λ₂ => e (R := R) q ω₁ p.1 ⊗ₜ[R] e (R := R) q ω₂ p.2 := by
  intro p p' h
  apply ((basis (R := R) q ω₁).tensorProduct (basis (R := R) q ω₂)).injective
  rw [← Prod.mk.eta (p := p), ← Prod.mk.eta (p := p'), tensorProduct_basis_apply,
    tensorProduct_basis_apply]
  exact h

/-- The coordinates of the image under `mapTensor φ₁ φ₂ h`, in the basis of the tensor products
of generators, are the coefficients pushed forward along `a ↦ (φ₁ a, φ₂ a)`. -/
theorem repr_mapTensor (φ₁ : Λ →+ Λ₁) (φ₂ : Λ →+ Λ₂)
    (h : ∀ a b, ω₁ (φ₁ a) (φ₁ b) + ω₂ (φ₂ a) (φ₂ b) = ω a b) (x : QuantumTorus R q ω) :
    ((basis (R := R) q ω₁).tensorProduct (basis (R := R) q ω₂)).repr
        (mapTensor (R := R) (q := q) φ₁ φ₂ h x) =
      Finsupp.mapDomain (fun a => (φ₁ a, φ₂ a)) (coeff q ω x) := by
  set B := (basis (R := R) q ω₁).tensorProduct (basis (R := R) q ω₂) with hB
  have hlin : (B.repr : _ →ₗ[R] _).comp (mapTensor (R := R) (q := q) φ₁ φ₂ h).toLinearMap =
      (Finsupp.lmapDomain R R fun a => (φ₁ a, φ₂ a)).comp (coeff q ω) := by
    apply linearMap_ext
    intro a
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, mapTensor_e, coeff_e, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [← tensorProduct_basis_apply, hB, Module.Basis.repr_self]
  exact LinearMap.congr_fun hlin x

/-- The map `mapTensor φ₁ φ₂ h` is injective when the pair `(φ₁, φ₂)` is jointly injective. -/
theorem mapTensor_injective (φ₁ : Λ →+ Λ₁) (φ₂ : Λ →+ Λ₂)
    (h : ∀ a b, ω₁ (φ₁ a) (φ₁ b) + ω₂ (φ₂ a) (φ₂ b) = ω a b)
    (hφ : Function.Injective fun a => (φ₁ a, φ₂ a)) :
    Function.Injective (mapTensor (R := R) (q := q) φ₁ φ₂ h) := by
  intro x y hxy
  apply coeff_injective
  apply Finsupp.mapDomain_injective hφ
  rw [← repr_mapTensor φ₁ φ₂ h, ← repr_mapTensor φ₁ φ₂ h, hxy]

/-- Over a nontrivial ring, a tensor product `e a ⊗ e b` of generators does not lie in the image
of `mapTensor φ₁ φ₂ h` unless `(a, b)` is of the form `(φ₁ c, φ₂ c)`. -/
theorem e_tmul_e_notMem_range_mapTensor [Nontrivial R] (φ₁ : Λ →+ Λ₁) (φ₂ : Λ →+ Λ₂)
    (h : ∀ a b, ω₁ (φ₁ a) (φ₁ b) + ω₂ (φ₂ a) (φ₂ b) = ω a b) {a : Λ₁} {b : Λ₂}
    (hab : ∀ c, (φ₁ c, φ₂ c) ≠ (a, b)) :
    e q ω₁ a ⊗ₜ[R] e q ω₂ b ∉ Set.range (mapTensor (R := R) (q := q) φ₁ φ₂ h) := by
  rintro ⟨x, hx⟩
  have h1 := congrArg (fun y => ((basis (R := R) q ω₁).tensorProduct
    (basis (R := R) q ω₂)).repr y (a, b)) hx
  simp only [repr_mapTensor] at h1
  rw [← tensorProduct_basis_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨c, hc⟩ => hab c hc)] at h1
  exact zero_ne_one h1

variable {Λ' : Type*} [AddCommGroup Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

/-- Over a nontrivial ring, a generator `e a` does not lie in the image of `map φ h` unless `a`
is of the form `φ c`. -/
theorem e_notMem_range_map [Nontrivial R] (φ : Λ →+ Λ') (h : ∀ a b, ω' (φ a) (φ b) = ω a b)
    {a : Λ'} (ha : ∀ c, φ c ≠ a) :
    e q ω' a ∉ Set.range (map (R := R) (q := q) φ h) := by
  intro hx
  have h1 : e q ω' a ∈ (map (R := R) (q := q) φ h).range := hx
  rw [range_map, e_mem_latticeSubalgebra_iff] at h1
  obtain ⟨c, hc⟩ := h1
  exact ha c hc

end Skein.QuantumTorus

namespace Surface.IdealTriangulation

universe u v w

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-- The edge form of a triangulation glued from two pieces is the sum of the edge forms of the
pieces, the weights being pulled back along the maps of edges. -/
theorem Gluing.edgeForm_eq [Fintype F₁] [Fintype F₂] [Fintype F] (G : Gluing T₁ T₂ T)
    (a b : E → ℤ) :
    edgeForm T.side a b = edgeForm T₁.side (a ∘ G.edgeMap₁) (b ∘ G.edgeMap₁) +
      edgeForm T₂.side (a ∘ G.edgeMap₂) (b ∘ G.edgeMap₂) := by
  rw [← edgeForm_equiv T.side (Equiv.ofBijective _ G.faceMap_bijective) a b, edgeForm_sum]
  have h₁ : (fun (f : F₁) (k : Fin 3) =>
      T.side (Equiv.ofBijective _ G.faceMap_bijective (Sum.inl f)) k) =
      fun f k => G.edgeMap₁ (T₁.side f k) := by
    funext f k; exact G.side_faceMap₁ f k
  have h₂ : (fun (f : F₂) (k : Fin 3) =>
      T.side (Equiv.ofBijective _ G.faceMap_bijective (Sum.inr f)) k) =
      fun f k => G.edgeMap₂ (T₂.side f k) := by
    funext f k; exact G.side_faceMap₂ f k
  rw [h₁, h₂, edgeForm_comp, edgeForm_comp]

variable {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}

/-- The edge form of a triangulation obtained by a self-gluing is the edge form of the original
triangulation, the weights being pulled back along the map of edges. -/
theorem SelfGluing.edgeForm_eq [Fintype F₁] [Fintype F] (G : SelfGluing T₁ T) (a b : E → ℤ) :
    edgeForm T.side a b = edgeForm T₁.side (a ∘ G.edgeMap) (b ∘ G.edgeMap) := by
  rw [← edgeForm_equiv T.side (Equiv.ofBijective _ G.faceMap_bijective) a b]
  have h : (fun (f : F₁) (k : Fin 3) =>
      T.side (Equiv.ofBijective _ G.faceMap_bijective f) k) =
      fun f k => G.edgeMap (T₁.side f k) := by
    funext f k; exact G.side_faceMap f k
  rw [h, edgeForm_comp]

/-- The pull-back of balanced weights along a self-gluing, as a homomorphism of the groups of
balanced weights: `k ↦ k ∘ G.edgeMap`. -/
def SelfGluing.balancedPullback (G : SelfGluing T₁ T) :
    balancedExponents T.side →+ balancedExponents T₁.side where
  toFun k := ⟨(k : E → ℤ) ∘ G.edgeMap, fun f => by
    have h := k.2 (G.faceMap f)
    simp only [G.side_faceMap] at h
    exact h⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The edge form of a self-glued triangulation, restricted to the balanced weights, is the
restricted edge form of the original triangulation at the pulled back weights. -/
theorem SelfGluing.restrict_edgeForm_eq [Fintype F₁] [Fintype F] (G : SelfGluing T₁ T)
    (a b : balancedExponents T.side) :
    (((edgeForm T₁.side).compl₂ (balancedExponents T₁.side).subtype).comp
        (balancedExponents T₁.side).subtype) (G.balancedPullback a) (G.balancedPullback b) =
      (((edgeForm T.side).compl₂ (balancedExponents T.side).subtype).comp
        (balancedExponents T.side).subtype) a b :=
  (G.edgeForm_eq (a : E → ℤ) (b : E → ℤ)).symm

/-! ### Monomials of the balanced Chekhov–Fock algebra -/

section Monomials

open Skein

variable {F E : Type*} [Fintype F] {R : Type*} [CommRing R]

/-- `latticeEquiv` sends the generator of a balanced weight to the monomial of that weight. -/
theorem latticeEquiv_e (w : Rˣ) (side : F → Fin 3 → E) (k : balancedExponents side) :
    QuantumTorus.latticeEquiv (R := R) w (edgeForm side) (balancedExponents side)
        (QuantumTorus.e w _ k) =
      ⟨ChekhovFock.monomial w side k, ChekhovFock.monomial_mem_balanced w side k.2⟩ :=
  Subtype.ext ((QuantumTorus.coe_latticeEquiv_e _ k).trans
    (ChekhovFock.monomial_eq_e w side k).symm)

omit [Fintype F] in
/-- The exponent `2` at an edge is balanced. -/
theorem single_two_mem_balancedExponents [DecidableEq E] (side : F → Fin 3 → E) (i : E) :
    (Pi.single i 2 : E → ℤ) ∈ balancedExponents side := by
  intro f
  have h : ∀ e : E, Even ((Pi.single i 2 : E → ℤ) e) := by
    intro e
    rw [Pi.single_apply]
    split_ifs
    · exact even_two
    · exact Even.zero
  exact ((h _).add (h _)).add (h _)

/-- The square of the generator of an edge is the monomial with exponent `2` at that edge. -/
theorem gen_sq_eq_monomial [DecidableEq E] (w : Rˣ) (side : F → Fin 3 → E) (i : E) :
    (ChekhovFock.gen w side i : ChekhovFock R w side) ^ 2 =
      ChekhovFock.monomial w side (Pi.single i 2) := by
  rw [← ChekhovFock.coe_gen_zpow w side i 2, zpow_ofNat, Units.val_pow_eq_pow_val]

/-- The square of the generator of an edge, as an element of the balanced algebra, is the
monomial with exponent `2` at that edge. -/
theorem gen_sq_eq_monomial_subtype [DecidableEq E] (w : Rˣ) (side : F → Fin 3 → E) (i : E) :
    (⟨(ChekhovFock.gen w side i : ChekhovFock R w side) ^ 2,
        ChekhovFock.gen_sq_mem_balanced w side i⟩ : ChekhovFock.balanced (R := R) w side) =
      ⟨ChekhovFock.monomial w side (Pi.single i 2),
        ChekhovFock.monomial_mem_balanced w side (single_two_mem_balancedExponents side i)⟩ :=
  Subtype.ext (gen_sq_eq_monomial w side i)

/-- The tensor product of two balanced Chekhov–Fock algebras is contained in the tensor product
of the two Chekhov–Fock algebras: the tensor product of the two inclusions is injective. -/
theorem map_val_val_injective {F' E' : Type*} [Fintype F'] (w : Rˣ) (side : F → Fin 3 → E)
    (side' : F' → Fin 3 → E') :
    Function.Injective (Algebra.TensorProduct.map (ChekhovFock.balanced (R := R) w side).val
      (ChekhovFock.balanced (R := R) w side').val) := by
  have : Module.Free R (ChekhovFock.balanced (R := R) w side) :=
    Module.Free.of_basis ((QuantumTorus.basis w _).map
      (QuantumTorus.latticeEquiv w (edgeForm side) (balancedExponents side)).toLinearEquiv)
  have : Module.Free R (ChekhovFock R w side') := Module.Free.of_basis (QuantumTorus.basis _ _)
  exact TensorProduct.map_injective_of_flat_flat' _ _ Subtype.val_injective Subtype.val_injective

end Monomials

/-! ### Edges and weights under a gluing -/

section Edges

variable {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-- The two glued edges of a gluing become the same edge. -/
theorem Gluing.edgeMap₁_edge₁ (G : Gluing T₁ T₂ T) : G.edgeMap₁ G.edge₁ = G.edgeMap₂ G.edge₂ :=
  (G.edgeMap_eq_iff _ _).2 ⟨rfl, rfl⟩

/-- Every edge of a glued triangulation comes from one of the two pieces. -/
theorem Gluing.exists_edgeMap (G : Gluing T₁ T₂ T) (e : E) :
    (∃ a, G.edgeMap₁ a = e) ∨ ∃ b, G.edgeMap₂ b = e := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨x | x, rfl⟩ := G.faceMap_bijective.2 f
  · exact Or.inl ⟨_, (G.side_faceMap₁ x k).symm⟩
  · exact Or.inr ⟨_, (G.side_faceMap₂ x k).symm⟩

/-- The weight pulled back to the first piece of a gluing from a balanced weight is balanced. -/
theorem Gluing.comp_edgeMap₁_mem (G : Gluing T₁ T₂ T) {k : E → ℤ}
    (hk : k ∈ balancedExponents T.side) : k ∘ G.edgeMap₁ ∈ balancedExponents T₁.side :=
  fun f => by
    have h := hk (G.faceMap₁ f)
    simp only [G.side_faceMap₁] at h
    exact h

/-- The weight pulled back to the second piece of a gluing from a balanced weight is
balanced. -/
theorem Gluing.comp_edgeMap₂_mem (G : Gluing T₁ T₂ T) {k : E → ℤ}
    (hk : k ∈ balancedExponents T.side) : k ∘ G.edgeMap₂ ∈ balancedExponents T₂.side :=
  fun f => by
    have h := hk (G.faceMap₂ f)
    simp only [G.side_faceMap₂] at h
    exact h

/-- The weight `n` at the image of an edge of the first piece pulls back to the weight `n` at
that edge. -/
theorem Gluing.single_comp_edgeMap₁ [DecidableEq E₁] [DecidableEq E] (G : Gluing T₁ T₂ T)
    (a : E₁) (n : ℤ) : (Pi.single (G.edgeMap₁ a) n : E → ℤ) ∘ G.edgeMap₁ = Pi.single a n := by
  funext x
  simp only [Function.comp_apply, Pi.single_apply, G.edgeMap₁_injective.eq_iff]

/-- The weight `n` at the image of an edge of the second piece pulls back to the weight `n` at
that edge. -/
theorem Gluing.single_comp_edgeMap₂ [DecidableEq E₂] [DecidableEq E] (G : Gluing T₁ T₂ T)
    (b : E₂) (n : ℤ) : (Pi.single (G.edgeMap₂ b) n : E → ℤ) ∘ G.edgeMap₂ = Pi.single b n := by
  funext x
  simp only [Function.comp_apply, Pi.single_apply, G.edgeMap₂_injective.eq_iff]

/-- A weight at the image of an edge of the first piece other than the glued one pulls back to
zero on the second piece. -/
theorem Gluing.single_edgeMap₁_comp_edgeMap₂ [DecidableEq E] (G : Gluing T₁ T₂ T) {a : E₁}
    (ha : a ≠ G.edge₁) (n : ℤ) : (Pi.single (G.edgeMap₁ a) n : E → ℤ) ∘ G.edgeMap₂ = 0 := by
  funext x
  simp only [Function.comp_apply, Pi.single_apply, Pi.zero_apply]
  rw [if_neg]
  intro h
  exact ha ((G.edgeMap_eq_iff _ _).1 h.symm).1

/-- A weight at the image of an edge of the second piece other than the glued one pulls back
to zero on the first piece. -/
theorem Gluing.single_edgeMap₂_comp_edgeMap₁ [DecidableEq E] (G : Gluing T₁ T₂ T) {b : E₂}
    (hb : b ≠ G.edge₂) (n : ℤ) : (Pi.single (G.edgeMap₂ b) n : E → ℤ) ∘ G.edgeMap₁ = 0 := by
  funext x
  simp only [Function.comp_apply, Pi.single_apply, Pi.zero_apply]
  rw [if_neg]
  intro h
  exact hb ((G.edgeMap_eq_iff _ _).1 h).2

/-- The weight `n` at the glued edge pulls back to the weight `n` at the glued edge of the
second piece. -/
theorem Gluing.single_edgeMap₁_edge₁_comp_edgeMap₂ [DecidableEq E₂] [DecidableEq E]
    (G : Gluing T₁ T₂ T) (n : ℤ) :
    (Pi.single (G.edgeMap₁ G.edge₁) n : E → ℤ) ∘ G.edgeMap₂ = Pi.single G.edge₂ n := by
  rw [G.edgeMap₁_edge₁, G.single_comp_edgeMap₂]

/-- Two weights on the pieces of a gluing that agree at the two glued edges are the pull-backs
of one weight on the glued triangulation. -/
theorem Gluing.exists_comp_edgeMap_eq (G : Gluing T₁ T₂ T) {a : E₁ → ℤ} {b : E₂ → ℤ}
    (hab : a G.edge₁ = b G.edge₂) : ∃ k : E → ℤ, k ∘ G.edgeMap₁ = a ∧ k ∘ G.edgeMap₂ = b := by
  classical
  have h₁ : ∀ x, (Function.extend G.edgeMap₁ a (Function.extend G.edgeMap₂ b 0)) (G.edgeMap₁ x) =
      a x := fun x => G.edgeMap₁_injective.extend_apply _ _ x
  have h₂ : ∀ y, (Function.extend G.edgeMap₁ a (Function.extend G.edgeMap₂ b 0)) (G.edgeMap₂ y) =
      b y := fun y => by
    by_cases h : ∃ x, G.edgeMap₁ x = G.edgeMap₂ y
    · obtain ⟨x, hx⟩ := h
      obtain ⟨rfl, rfl⟩ := (G.edgeMap_eq_iff x y).1 hx
      rw [← hx, h₁, hab]
    · rw [Function.extend_apply' _ _ _ h, G.edgeMap₂_injective.extend_apply]
  exact ⟨Function.extend G.edgeMap₁ a (Function.extend G.edgeMap₂ b 0), funext h₁, funext h₂⟩

/-- A weight on the edges of a glued triangulation is balanced exactly when its pull-backs to
the two pieces are balanced. -/
theorem Gluing.mem_balancedExponents_iff (G : Gluing T₁ T₂ T) {k : E → ℤ} :
    k ∈ balancedExponents T.side ↔
      k ∘ G.edgeMap₁ ∈ balancedExponents T₁.side ∧ k ∘ G.edgeMap₂ ∈ balancedExponents T₂.side := by
  refine ⟨fun hk => ⟨G.comp_edgeMap₁_mem hk, G.comp_edgeMap₂_mem hk⟩, fun h f => ?_⟩
  obtain ⟨g, rfl⟩ := G.faceMap_bijective.2 f
  rcases g with f₁ | f₂
  · simp only [Sum.elim_inl, G.side_faceMap₁]
    exact h.1 f₁
  · simp only [Sum.elim_inr, G.side_faceMap₂]
    exact h.2 f₂

variable {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}

/-- The two glued edges of a self-gluing become the same edge. -/
theorem SelfGluing.edgeMap_edge₁ (G : SelfGluing T₁ T) : G.edgeMap G.edge₁ = G.edgeMap G.edge₂ :=
  (G.edgeMap_eq_iff _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Every edge of a self-glued triangulation comes from an edge of the original one. -/
theorem SelfGluing.edgeMap_surjective (G : SelfGluing T₁ T) : Function.Surjective G.edgeMap := by
  intro e
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
  exact ⟨_, (G.side_faceMap f₁ k).symm⟩

/-- The weight pulled back along a self-gluing from a balanced weight is balanced. -/
theorem SelfGluing.comp_edgeMap_mem (G : SelfGluing T₁ T) {k : E → ℤ}
    (hk : k ∈ balancedExponents T.side) : k ∘ G.edgeMap ∈ balancedExponents T₁.side :=
  (G.balancedPullback ⟨k, hk⟩).2

/-- The pull-back of balanced weights along a self-gluing is injective. -/
theorem SelfGluing.balancedPullback_injective (G : SelfGluing T₁ T) :
    Function.Injective G.balancedPullback := by
  intro a b h
  apply Subtype.ext
  funext e
  obtain ⟨x, rfl⟩ := G.edgeMap_surjective e
  exact congrFun (congrArg Subtype.val h) x

/-- The weight `n` at the image of an edge that is not glued pulls back to the weight `n` at
that edge. -/
theorem SelfGluing.single_comp_edgeMap [DecidableEq E₁] [DecidableEq E] (G : SelfGluing T₁ T)
    {a : E₁} (ha₁ : a ≠ G.edge₁) (ha₂ : a ≠ G.edge₂) (n : ℤ) :
    (Pi.single (G.edgeMap a) n : E → ℤ) ∘ G.edgeMap = Pi.single a n := by
  funext x
  simp only [Function.comp_apply, Pi.single_apply]
  have h : G.edgeMap x = G.edgeMap a ↔ x = a := by
    rw [G.edgeMap_eq_iff]
    constructor
    · rintro (h | ⟨-, h⟩ | ⟨-, h⟩)
      · exact h
      · exact absurd h ha₂
      · exact absurd h ha₁
    · exact Or.inl
  simp only [h]

/-- The weight `n` at the glued edge pulls back to the weight `n` at each of the two glued
edges. -/
theorem SelfGluing.single_edgeMap_edge₁_comp_edgeMap [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (n : ℤ) :
    (Pi.single (G.edgeMap G.edge₁) n : E → ℤ) ∘ G.edgeMap =
      Pi.single G.edge₁ n + Pi.single G.edge₂ n := by
  funext x
  simp only [Function.comp_apply, Pi.single_apply, Pi.add_apply]
  have h : G.edgeMap x = G.edgeMap G.edge₁ ↔ x = G.edge₁ ∨ x = G.edge₂ := by
    rw [G.edgeMap_eq_iff]
    constructor
    · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, rfl⟩)
  by_cases h₁ : x = G.edge₁
  · have h₂ : x ≠ G.edge₂ := fun h₂ => G.edge_ne (h₁.symm.trans h₂)
    rw [if_pos (h.2 (Or.inl h₁)), if_pos h₁, if_neg h₂, add_zero]
  · by_cases h₂ : x = G.edge₂
    · rw [if_pos (h.2 (Or.inr h₂)), if_neg h₁, if_pos h₂, zero_add]
    · rw [if_neg (fun hx => (h.1 hx).elim h₁ h₂), if_neg h₁, if_neg h₂, add_zero]

/-- A balanced weight on a triangulation that agrees at the two glued edges of a self-gluing is
the pull-back of a balanced weight on the glued triangulation. -/
theorem SelfGluing.exists_comp_edgeMap_eq (G : SelfGluing T₁ T) {a : E₁ → ℤ}
    (ha : a ∈ balancedExponents T₁.side) (hab : a G.edge₁ = a G.edge₂) :
    ∃ k ∈ balancedExponents T.side, k ∘ G.edgeMap = a := by
  classical
  have hfac : ∀ x y, G.edgeMap x = G.edgeMap y → a x = a y := fun x y h => by
    rcases (G.edgeMap_eq_iff x y).1 h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hab
    · exact hab.symm
  have h₁ : ∀ x, (Function.extend G.edgeMap a 0) (G.edgeMap x) = a x := fun x => by
    have hx : ∃ y, G.edgeMap y = G.edgeMap x := ⟨x, rfl⟩
    rw [Function.extend_def, dif_pos hx]
    exact hfac _ _ (Classical.choose_spec hx)
  refine ⟨Function.extend G.edgeMap a 0, fun f => ?_, funext h₁⟩
  obtain ⟨g, rfl⟩ := G.faceMap_bijective.2 f
  simp only [G.side_faceMap, h₁]
  exact ha g

end Edges

/-! ### The embeddings of the full Chekhov–Fock algebras -/

section ChekhovFockHom

open Skein

variable [Fintype F₁] [Fintype F] {R : Type*} [CommRing R]
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}

/-- The embedding of the Chekhov–Fock algebra of a self-glued triangulation into the
Chekhov–Fock algebra of the original one: the algebra map that sends the Weyl ordered monomial
with exponent `k` to the Weyl ordered monomial with exponent `k ∘ G.edgeMap`. It sends the
generator of the glued edge to the Weyl ordered product of the generators of the two glued
edges, and the generator of any other edge to the generator of the edge it comes from. -/
noncomputable def SelfGluing.chekhovFockHom (G : SelfGluing T₁ T) (w : Rˣ) :
    ChekhovFock R w T.side →ₐ[R] ChekhovFock R w T₁.side :=
  QuantumTorus.map (LinearMap.funLeft ℤ ℤ G.edgeMap).toAddMonoidHom
    fun a b => (G.edgeForm_eq a b).symm

/-- The embedding of Chekhov–Fock algebras induced by a self-gluing, on a monomial. -/
theorem SelfGluing.chekhovFockHom_monomial (G : SelfGluing T₁ T) (w : Rˣ) (k : E → ℤ) :
    G.chekhovFockHom w (ChekhovFock.monomial (R := R) w T.side k) =
      ChekhovFock.monomial w T₁.side (k ∘ G.edgeMap) := by
  rw [ChekhovFock.monomial_eq_e, ChekhovFock.monomial_eq_e]
  exact QuantumTorus.map_e _ _ k

/-- The embedding of Chekhov–Fock algebras induced by a self-gluing sends the generator of an
edge that is not glued to the generator of the edge it comes from. -/
theorem SelfGluing.chekhovFockHom_gen [DecidableEq E₁] [DecidableEq E] (G : SelfGluing T₁ T)
    (w : Rˣ) {a : E₁} (ha₁ : a ≠ G.edge₁) (ha₂ : a ≠ G.edge₂) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap a) : ChekhovFock R w T.side) =
      (ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side) := by
  rw [ChekhovFock.coe_gen, G.chekhovFockHom_monomial, G.single_comp_edgeMap ha₁ ha₂,
    ChekhovFock.coe_gen]

/-- The embedding of Chekhov–Fock algebras induced by a self-gluing sends the generator of the
glued edge to the Weyl ordered product of the generators of the two glued edges. -/
theorem SelfGluing.chekhovFockHom_gen_glued [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (w : Rˣ) :
    G.chekhovFockHom w (ChekhovFock.gen w T.side (G.edgeMap G.edge₁) : ChekhovFock R w T.side) =
      ((w ^ (-edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1)) : Rˣ) : R) •
        ((ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) *
          (ChekhovFock.gen w T₁.side G.edge₂ : ChekhovFock R w T₁.side)) := by
  rw [ChekhovFock.coe_gen, G.chekhovFockHom_monomial, G.single_edgeMap_edge₁_comp_edgeMap,
    ChekhovFock.monomial_single_add_single, zpow_one, zpow_one, one_mul, one_mul]

/-- The embedding of Chekhov–Fock algebras induced by a self-gluing is injective. -/
theorem SelfGluing.chekhovFockHom_injective (G : SelfGluing T₁ T) (w : Rˣ) :
    Function.Injective (G.chekhovFockHom (R := R) w) := by
  refine QuantumTorus.map_injective _ _ fun a b h => ?_
  funext e
  obtain ⟨x, rfl⟩ := G.edgeMap_surjective e
  exact congrFun h x

/-- With finitely many edges, an algebra map that takes the values of the embedding induced by
a self-gluing on the generators is that embedding. -/
theorem SelfGluing.eq_chekhovFockHom [Finite E] [DecidableEq E₁] [DecidableEq E]
    (G : SelfGluing T₁ T) (w : Rˣ) (Φ : ChekhovFock R w T.side →ₐ[R] ChekhovFock R w T₁.side)
    (h₀ : Φ (ChekhovFock.gen w T.side (G.edgeMap G.edge₁) : ChekhovFock R w T.side) =
      ((w ^ (-edgeForm T₁.side (Pi.single G.edge₁ 1) (Pi.single G.edge₂ 1)) : Rˣ) : R) •
        ((ChekhovFock.gen w T₁.side G.edge₁ : ChekhovFock R w T₁.side) *
          (ChekhovFock.gen w T₁.side G.edge₂ : ChekhovFock R w T₁.side)))
    (h₁ : ∀ a, a ≠ G.edge₁ → a ≠ G.edge₂ →
      Φ (ChekhovFock.gen w T.side (G.edgeMap a) : ChekhovFock R w T.side) =
        (ChekhovFock.gen w T₁.side a : ChekhovFock R w T₁.side)) :
    Φ = G.chekhovFockHom w := by
  refine ChekhovFock.algHom_ext_gen w T.side fun e => ?_
  obtain ⟨a, rfl⟩ := G.edgeMap_surjective e
  by_cases ha₁ : a = G.edge₁
  · subst ha₁
    rw [h₀, G.chekhovFockHom_gen_glued]
  · by_cases ha₂ : a = G.edge₂
    · subst ha₂
      rw [← G.edgeMap_edge₁, h₀, G.chekhovFockHom_gen_glued]
    · rw [h₁ a ha₁ ha₂, G.chekhovFockHom_gen w ha₁ ha₂]

end ChekhovFockHom

/-! ### Faces, boundary edges and topology of a gluing

For a gluing of two triangulated surfaces: the faces and the edges of the glued triangulation,
its boundary edges, and the two inclusions, which are continuous and injective, cover the glued
surface, meet exactly along the glued edge and make the glued surface a quotient of the disjoint
union of the two pieces.  For a self-gluing: the same for the quotient map.  A glued surface is
unique up to a homeomorphism that commutes with these maps. -/

section Topology

open Topology

/-- The point of the side `l` of the ideal triangle that is glued to a given point of the
side `k`, the two sides being identified with opposite directions. -/
theorem _root_.Surface.exists_glued_point (x : idealTriangle) (k l : Fin 3)
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) :
    ∃ y : idealTriangle, (y : Fin 3 → ℝ) (l + 2) = 0 ∧
      (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (k + 1) ∧ (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) k := by
  obtain ⟨h0, h1⟩ := idealTriangle_pos_of_side x.2 hx
  have hs := idealTriangle_sum x.2 k
  rw [hx, add_zero] at hs
  have hmem : (fun i : Fin 3 => if i = l then (x : Fin 3 → ℝ) (k + 1)
      else if i = l + 1 then (x : Fin 3 → ℝ) k else 0) ∈ idealTriangle := by
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · split_ifs <;> linarith
    · fin_cases l <;> simp <;> linarith
    · split_ifs <;> linarith
  refine ⟨⟨_, hmem⟩, ?_, ?_, ?_⟩
  · fin_cases l <;> simp
  · simp
  · fin_cases l <;> simp

namespace Gluing

variable {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E}

/-- Different faces of the first surface stay different. -/
theorem faceMap₁_injective (G : Gluing T₁ T₂ T) : Function.Injective G.faceMap₁ :=
  fun a b h => Sum.inl_injective (G.faceMap_bijective.1 (a₁ := Sum.inl a) (a₂ := Sum.inl b) h)

/-- Different faces of the second surface stay different. -/
theorem faceMap₂_injective (G : Gluing T₁ T₂ T) : Function.Injective G.faceMap₂ :=
  fun a b h => Sum.inr_injective (G.faceMap_bijective.1 (a₁ := Sum.inr a) (a₂ := Sum.inr b) h)

/-- A face of the first surface and a face of the second one are different faces of the glued
surface. -/
theorem faceMap₁_ne_faceMap₂ (G : Gluing T₁ T₂ T) (f₁ : F₁) (f₂ : F₂) :
    G.faceMap₁ f₁ ≠ G.faceMap₂ f₂ :=
  fun h => Sum.inl_ne_inr (G.faceMap_bijective.1 (a₁ := Sum.inl f₁) (a₂ := Sum.inr f₂) h)

/-- Every face of the glued surface comes from one of the two surfaces. -/
theorem exists_faceMap (G : Gluing T₁ T₂ T) (f : F) :
    (∃ f₁, G.faceMap₁ f₁ = f) ∨ ∃ f₂, G.faceMap₂ f₂ = f := by
  obtain ⟨x | x, hx⟩ := G.faceMap_bijective.2 f
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨x, hx⟩

/-- The glued surface has as many faces as the two surfaces together. -/
theorem card_face (G : Gluing T₁ T₂ T) : Nat.card F = Nat.card F₁ + Nat.card F₂ := by
  have := T₁.finite_faces
  have := T₂.finite_faces
  rw [← Nat.card_sum, Nat.card_congr (Equiv.ofBijective _ G.faceMap_bijective)]

/-- The glued surface has one edge less than the two surfaces together: the two glued edges have
become one. -/
theorem card_edge (G : Gluing T₁ T₂ T) : Nat.card E + 1 = Nat.card E₁ + Nat.card E₂ := by
  classical
  have := T₁.finite_edges
  have := T₂.finite_edges
  have hg : Function.Bijective
      (Sum.elim G.edgeMap₁ fun b : {b : E₂ // b ≠ G.edge₂} => G.edgeMap₂ b) := by
    constructor
    · rintro (a | b) (a' | b') h
      · exact congrArg _ (G.edgeMap₁_injective h)
      · exact absurd ((G.edgeMap_eq_iff _ _).1 h).2 b'.2
      · exact absurd ((G.edgeMap_eq_iff _ _).1 h.symm).2 b.2
      · exact congrArg _ (Subtype.ext (G.edgeMap₂_injective h))
    · intro e
      rcases exists_edgeMap G e with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
      · by_cases hb : b = G.edge₂
        · exact ⟨Sum.inl G.edge₁, by rw [hb]; exact edgeMap₁_edge₁ G⟩
        · exact ⟨Sum.inr ⟨b, hb⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hg), Nat.card_sum, add_assoc,
    ← Finite.card_option, Nat.card_congr (Equiv.optionSubtypeNe G.edge₂)]

/-- The glued edge is an interior edge of the glued triangulation. -/
theorem not_isBoundaryEdge_glued (G : Gluing T₁ T₂ T) :
    ¬ T.IsBoundaryEdge (G.edgeMap₁ G.edge₁) := by
  intro h
  obtain ⟨⟨f₁, k₁⟩, h₁⟩ := G.isBoundaryEdge₁.exists
  obtain ⟨⟨f₂, k₂⟩, h₂⟩ := G.isBoundaryEdge₂.exists
  have e₁ : T.side (G.faceMap₁ f₁) k₁ = G.edgeMap₁ G.edge₁ := by
    rw [G.side_faceMap₁]; exact congrArg _ h₁
  have e₂ : T.side (G.faceMap₂ f₂) k₂ = G.edgeMap₁ G.edge₁ := by
    rw [G.side_faceMap₂, edgeMap₁_edge₁]; exact congrArg _ h₂
  have := h.unique (y₁ := (G.faceMap₁ f₁, k₁)) (y₂ := (G.faceMap₂ f₂, k₂)) e₁ e₂
  exact faceMap₁_ne_faceMap₂ G f₁ f₂ (congrArg Prod.fst this)

/-- An edge of the first surface is a boundary edge of the glued surface exactly when it is a
boundary edge of the first surface other than the glued one. -/
theorem isBoundaryEdge_edgeMap₁_iff (G : Gluing T₁ T₂ T) (a : E₁) :
    T.IsBoundaryEdge (G.edgeMap₁ a) ↔ T₁.IsBoundaryEdge a ∧ a ≠ G.edge₁ := by
  constructor
  · intro h
    refine ⟨?_, fun ha => not_isBoundaryEdge_glued G (ha ▸ h)⟩
    obtain ⟨f, k, hfk⟩ := T₁.side_surjective a
    refine ⟨(f, k), hfk, fun q hq => ?_⟩
    have e₁ : T.side (G.faceMap₁ f) k = G.edgeMap₁ a := by
      rw [G.side_faceMap₁]; exact congrArg _ hfk
    have e₂ : T.side (G.faceMap₁ q.1) q.2 = G.edgeMap₁ a := by
      rw [G.side_faceMap₁]; exact congrArg _ hq
    have := h.unique (y₁ := (G.faceMap₁ q.1, q.2)) (y₂ := (G.faceMap₁ f, k)) e₂ e₁
    exact Prod.ext (faceMap₁_injective G (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · rintro ⟨⟨p, hp, hu⟩, ha⟩
    refine ⟨(G.faceMap₁ p.1, p.2), ?_, ?_⟩
    · change T.side (G.faceMap₁ p.1) p.2 = G.edgeMap₁ a
      rw [G.side_faceMap₁]; exact congrArg _ hp
    · rintro ⟨g, l⟩ hq
      change T.side g l = G.edgeMap₁ a at hq
      rcases exists_faceMap G g with ⟨g₁, rfl⟩ | ⟨g₂, rfl⟩
      · rw [G.side_faceMap₁] at hq
        have := hu (g₁, l) (G.edgeMap₁_injective hq)
        rw [← this]
      · rw [G.side_faceMap₂] at hq
        exact absurd ((G.edgeMap_eq_iff _ _).1 hq.symm).1 ha

/-- An edge of the second surface is a boundary edge of the glued surface exactly when it is a
boundary edge of the second surface other than the glued one. -/
theorem isBoundaryEdge_edgeMap₂_iff (G : Gluing T₁ T₂ T) (b : E₂) :
    T.IsBoundaryEdge (G.edgeMap₂ b) ↔ T₂.IsBoundaryEdge b ∧ b ≠ G.edge₂ := by
  constructor
  · intro h
    refine ⟨?_, fun hb => not_isBoundaryEdge_glued G (by rw [edgeMap₁_edge₁, ← hb]; exact h)⟩
    obtain ⟨f, k, hfk⟩ := T₂.side_surjective b
    refine ⟨(f, k), hfk, fun q hq => ?_⟩
    have e₁ : T.side (G.faceMap₂ f) k = G.edgeMap₂ b := by
      rw [G.side_faceMap₂]; exact congrArg _ hfk
    have e₂ : T.side (G.faceMap₂ q.1) q.2 = G.edgeMap₂ b := by
      rw [G.side_faceMap₂]; exact congrArg _ hq
    have := h.unique (y₁ := (G.faceMap₂ q.1, q.2)) (y₂ := (G.faceMap₂ f, k)) e₂ e₁
    exact Prod.ext (faceMap₂_injective G (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · rintro ⟨⟨p, hp, hu⟩, hb⟩
    refine ⟨(G.faceMap₂ p.1, p.2), ?_, ?_⟩
    · change T.side (G.faceMap₂ p.1) p.2 = G.edgeMap₂ b
      rw [G.side_faceMap₂]; exact congrArg _ hp
    · rintro ⟨g, l⟩ hq
      change T.side g l = G.edgeMap₂ b at hq
      rcases exists_faceMap G g with ⟨g₁, rfl⟩ | ⟨g₂, rfl⟩
      · rw [G.side_faceMap₁] at hq
        exact absurd ((G.edgeMap_eq_iff _ _).1 hq).2 hb
      · rw [G.side_faceMap₂] at hq
        have := hu (g₂, l) (G.edgeMap₂_injective hq)
        rw [← this]

/-- The first inclusion is continuous. -/
theorem continuous_map₁ (G : Gluing T₁ T₂ T) : Continuous G.map₁ := by
  have hq : IsQuotientMap fun p : (_ : F₁) × idealTriangle => T₁.faceMap p.1 p.2 :=
    T₁.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk
  refine hq.continuous_iff.2 (continuous_sigma fun f => ?_)
  exact (T.continuous_faceMap (G.faceMap₁ f)).congr fun x => (G.map₁_faceMap f x).symm

/-- The second inclusion is continuous. -/
theorem continuous_map₂ (G : Gluing T₁ T₂ T) : Continuous G.map₂ := by
  have hq : IsQuotientMap fun p : (_ : F₂) × idealTriangle => T₂.faceMap p.1 p.2 :=
    T₂.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk
  refine hq.continuous_iff.2 (continuous_sigma fun f => ?_)
  exact (T.continuous_faceMap (G.faceMap₂ f)).congr fun x => (G.map₂_faceMap f x).symm

/-- The first inclusion is injective: no two points of the first surface are identified. -/
theorem map₁_injective (G : Gluing T₁ T₂ T) : Function.Injective G.map₁ := by
  intro x y h
  obtain ⟨f, a, rfl⟩ := T₁.exists_faceMap_eq x
  obtain ⟨g, b, rfl⟩ := T₁.exists_faceMap_eq y
  rw [G.map₁_faceMap, G.map₁_faceMap, faceMap_eq_faceMap_iff] at h
  rw [faceMap_eq_faceMap_iff]
  rcases h with ⟨hf, hx⟩ | ⟨k, l, hne, hs, rest⟩
  · exact Or.inl ⟨faceMap₁_injective G hf, hx⟩
  · refine Or.inr ⟨k, l, fun e => hne ?_, ?_, rest⟩
    · exact Prod.ext (congrArg G.faceMap₁ (Prod.mk.inj e).1) (Prod.mk.inj e).2
    · exact G.edgeMap₁_injective (by rw [← G.side_faceMap₁, ← G.side_faceMap₁]; exact hs)

/-- The second inclusion is injective: no two points of the second surface are identified. -/
theorem map₂_injective (G : Gluing T₁ T₂ T) : Function.Injective G.map₂ := by
  intro x y h
  obtain ⟨f, a, rfl⟩ := T₂.exists_faceMap_eq x
  obtain ⟨g, b, rfl⟩ := T₂.exists_faceMap_eq y
  rw [G.map₂_faceMap, G.map₂_faceMap, faceMap_eq_faceMap_iff] at h
  rw [faceMap_eq_faceMap_iff]
  rcases h with ⟨hf, hx⟩ | ⟨k, l, hne, hs, rest⟩
  · exact Or.inl ⟨faceMap₂_injective G hf, hx⟩
  · refine Or.inr ⟨k, l, fun e => hne ?_, ?_, rest⟩
    · exact Prod.ext (congrArg G.faceMap₂ (Prod.mk.inj e).1) (Prod.mk.inj e).2
    · exact G.edgeMap₂_injective (by rw [← G.side_faceMap₂, ← G.side_faceMap₂]; exact hs)

/-- The two surfaces cover the glued surface. -/
theorem range_map₁_union_range_map₂ (G : Gluing T₁ T₂ T) :
    Set.range G.map₁ ∪ Set.range G.map₂ = Set.univ := by
  refine Set.eq_univ_of_forall fun s => ?_
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
  · exact Or.inl ⟨T₁.faceMap f₁ x, G.map₁_faceMap f₁ x⟩
  · exact Or.inr ⟨T₂.faceMap f₂ x, G.map₂_faceMap f₂ x⟩

/-- A point of the first surface and a point of the second one become the same point of the
glued surface exactly when they lie on the two glued edges and correspond under the affine
bijection of these two sides that reverses their directions. -/
theorem map₁_eq_map₂_iff (G : Gluing T₁ T₂ T) (x : S₁) (y : S₂) :
    G.map₁ x = G.map₂ y ↔ ∃ (f : F₁) (k : Fin 3) (g : F₂) (l : Fin 3) (a b : idealTriangle),
      T₁.side f k = G.edge₁ ∧ T₂.side g l = G.edge₂ ∧ T₁.faceMap f a = x ∧ T₂.faceMap g b = y ∧
      (a : Fin 3 → ℝ) (k + 2) = 0 ∧ (b : Fin 3 → ℝ) (l + 2) = 0 ∧
      (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) ∧ (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k := by
  constructor
  · intro h
    obtain ⟨f, a, rfl⟩ := T₁.exists_faceMap_eq x
    obtain ⟨g, b, rfl⟩ := T₂.exists_faceMap_eq y
    rw [G.map₁_faceMap, G.map₂_faceMap, faceMap_eq_faceMap_iff] at h
    rcases h with ⟨hf, -⟩ | ⟨k, l, -, hs, ha, hb, h1, h2⟩
    · exact absurd hf (faceMap₁_ne_faceMap₂ G f g)
    · have hs' : G.edgeMap₁ (T₁.side f k) = G.edgeMap₂ (T₂.side g l) := by
        rw [← G.side_faceMap₁, ← G.side_faceMap₂]; exact hs
      obtain ⟨e₁, e₂⟩ := (G.edgeMap_eq_iff _ _).1 hs'
      exact ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩
  · rintro ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩
    rw [G.map₁_faceMap, G.map₂_faceMap, faceMap_eq_faceMap_iff]
    refine Or.inr ⟨k, l, fun e => faceMap₁_ne_faceMap₂ G f g (Prod.mk.inj e).1, ?_, ha, hb, h1, h2⟩
    change T.side (G.faceMap₁ f) k = T.side (G.faceMap₂ g) l
    rw [G.side_faceMap₁, G.side_faceMap₂, e₁, e₂, edgeMap₁_edge₁]

/-- The two surfaces meet exactly along the glued edge. -/
theorem range_map₁_inter_range_map₂ (G : Gluing T₁ T₂ T) :
    Set.range G.map₁ ∩ Set.range G.map₂ = T.edgeSet (G.edgeMap₁ G.edge₁) := by
  ext s
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨f, k, g, l, a, b, e₁, -, rfl, -, ha, -⟩ := (map₁_eq_map₂_iff G x y).1 hy.symm
    rw [G.map₁_faceMap, ← e₁, ← G.side_faceMap₁]
    exact T.faceMap_mem_edgeSet ha
  · rintro ⟨f, k, x, hs, hx, rfl⟩
    rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
    · rw [G.side_faceMap₁] at hs
      have e₁ := G.edgeMap₁_injective hs
      obtain ⟨g, l, e₂⟩ := T₂.side_surjective G.edge₂
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      have h := (map₁_eq_map₂_iff G (T₁.faceMap f₁ x) (T₂.faceMap g y)).2
        ⟨f₁, k, g, l, x, y, e₁, e₂, rfl, rfl, hx, hy, h1, h2⟩
      rw [← G.map₁_faceMap]
      exact ⟨⟨_, rfl⟩, _, h.symm⟩
    · rw [G.side_faceMap₂] at hs
      have e₂ := ((G.edgeMap_eq_iff _ _).1 hs.symm).2
      obtain ⟨g, l, e₁⟩ := T₁.side_surjective G.edge₁
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      have h := (map₁_eq_map₂_iff G (T₁.faceMap g y) (T₂.faceMap f₂ x)).2
        ⟨g, l, f₂, k, y, x, e₁, e₂, rfl, rfl, hy, hx, h2.symm, h1.symm⟩
      rw [← G.map₂_faceMap]
      exact ⟨⟨_, h⟩, _, rfl⟩

/-- The first inclusion carries every edge of the first surface onto the corresponding edge of
the glued surface. -/
theorem image_edgeSet₁ (G : Gluing T₁ T₂ T) (a : E₁) :
    G.map₁ '' T₁.edgeSet a = T.edgeSet (G.edgeMap₁ a) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    rw [G.map₁_faceMap, ← G.side_faceMap₁]
    exact T.faceMap_mem_edgeSet hx
  · intro hs
    by_cases ha : a = G.edge₁
    · subst ha
      have hs' : s ∈ Set.range G.map₁ ∩ Set.range G.map₂ := by
        rw [range_map₁_inter_range_map₂]; exact hs
      obtain ⟨⟨x, rfl⟩, y, hy⟩ := hs'
      obtain ⟨f, k, g, l, a, b, e₁, -, rfl, -, ha, -⟩ := (map₁_eq_map₂_iff G x y).1 hy.symm
      exact ⟨_, ⟨f, k, a, e₁, ha, rfl⟩, rfl⟩
    · obtain ⟨f, k, x, hside, hx, rfl⟩ := hs
      rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · rw [G.side_faceMap₁] at hside
        exact ⟨_, ⟨f₁, k, x, G.edgeMap₁_injective hside, hx, rfl⟩, G.map₁_faceMap f₁ x⟩
      · rw [G.side_faceMap₂] at hside
        exact absurd ((G.edgeMap_eq_iff _ _).1 hside.symm).1 ha

/-- The second inclusion carries every edge of the second surface onto the corresponding edge
of the glued surface. -/
theorem image_edgeSet₂ (G : Gluing T₁ T₂ T) (b : E₂) :
    G.map₂ '' T₂.edgeSet b = T.edgeSet (G.edgeMap₂ b) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    rw [G.map₂_faceMap, ← G.side_faceMap₂]
    exact T.faceMap_mem_edgeSet hx
  · intro hs
    by_cases hb : b = G.edge₂
    · subst hb
      have hs' : s ∈ Set.range G.map₁ ∩ Set.range G.map₂ := by
        rw [range_map₁_inter_range_map₂, edgeMap₁_edge₁]; exact hs
      obtain ⟨⟨x, hx⟩, y, rfl⟩ := hs'
      obtain ⟨f, k, g, l, a, b, -, e₂, -, rfl, -, hb, -⟩ := (map₁_eq_map₂_iff G x y).1 hx
      exact ⟨_, ⟨g, l, b, e₂, hb, rfl⟩, rfl⟩
    · obtain ⟨f, k, x, hside, hx, rfl⟩ := hs
      rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · rw [G.side_faceMap₁] at hside
        exact absurd ((G.edgeMap_eq_iff _ _).1 hside).2 hb
      · rw [G.side_faceMap₂] at hside
        exact ⟨_, ⟨f₂, k, x, G.edgeMap₂_injective hside, hx, rfl⟩, G.map₂_faceMap f₂ x⟩

/-- The glued surface carries the quotient topology of the disjoint union of the two surfaces:
it is obtained from them by identifying the points of the two glued edges. -/
theorem isQuotientMap_sumElim (G : Gluing T₁ T₂ T) :
    IsQuotientMap (Sum.elim G.map₁ G.map₂) := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ?_, fun s => ?_⟩
  · have e₁ : ∀ f, {x : idealTriangle |
        T₁.faceMap f x ∈ Sum.inl ⁻¹' (Sum.elim G.map₁ G.map₂ ⁻¹' s)} =
        {x | T.faceMap (G.faceMap₁ f) x ∈ s} := fun f => by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Sum.elim_inl, G.map₁_faceMap]
    have e₂ : ∀ f, {x : idealTriangle |
        T₂.faceMap f x ∈ Sum.inr ⁻¹' (Sum.elim G.map₁ G.map₂ ⁻¹' s)} =
        {x | T.faceMap (G.faceMap₂ f) x ∈ s} := fun f => by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Sum.elim_inr, G.map₂_faceMap]
    rw [isOpen_sum_iff, isOpen_iff_faceMap T, isOpen_iff_faceMap T₁, isOpen_iff_faceMap T₂]
    simp only [e₁, e₂]
    constructor
    · rintro ⟨h₁, h₂⟩ f
      rcases exists_faceMap G f with ⟨f₁, rfl⟩ | ⟨f₂, rfl⟩
      · exact h₁ f₁
      · exact h₂ f₂
    · intro h
      exact ⟨fun f => h _, fun f => h _⟩
  · have hs : s ∈ Set.range G.map₁ ∪ Set.range G.map₂ := by
      rw [range_map₁_union_range_map₂]; trivial
    rcases hs with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨Sum.inl x, rfl⟩
    · exact ⟨Sum.inr y, rfl⟩

/-- The first inclusion is determined by the map of faces. -/
theorem map₁_eq_of_faceMap₁_eq (G G' : Gluing T₁ T₂ T) (h : G.faceMap₁ = G'.faceMap₁) :
    G.map₁ = G'.map₁ := by
  funext s
  obtain ⟨f, x, rfl⟩ := T₁.exists_faceMap_eq s
  rw [G.map₁_faceMap, G'.map₁_faceMap, h]

/-- The second inclusion is determined by the map of faces. -/
theorem map₂_eq_of_faceMap₂_eq (G G' : Gluing T₁ T₂ T) (h : G.faceMap₂ = G'.faceMap₂) :
    G.map₂ = G'.map₂ := by
  funext s
  obtain ⟨f, x, rfl⟩ := T₂.exists_faceMap_eq s
  rw [G.map₂_faceMap, G'.map₂_faceMap, h]

/-- The map of the edges of the first surface is determined by the map of faces. -/
theorem edgeMap₁_eq_of_faceMap₁_eq (G G' : Gluing T₁ T₂ T) (h : G.faceMap₁ = G'.faceMap₁) :
    G.edgeMap₁ = G'.edgeMap₁ := by
  funext e
  obtain ⟨f, k, rfl⟩ := T₁.side_surjective e
  rw [← G.side_faceMap₁, ← G'.side_faceMap₁, h]

/-- The gluing is unique: two triangulated surfaces obtained by gluing the same two triangulated
surfaces along the same boundary edges are homeomorphic, by a homeomorphism that commutes with
the inclusions of the two pieces. -/
theorem exists_homeomorph_of_edge_eq {S' : Type u} [TopologicalSpace S'] {F' : Type v}
    {E' : Type w} {T' : IdealTriangulation S' F' E'} (G : Gluing T₁ T₂ T) (G' : Gluing T₁ T₂ T')
    (h₁ : G'.edge₁ = G.edge₁) (h₂ : G'.edge₂ = G.edge₂) :
    ∃ φ : S ≃ₜ S', (∀ x, φ (G.map₁ x) = G'.map₁ x) ∧ ∀ y, φ (G.map₂ y) = G'.map₂ y := by
  have key : ∀ (x : S₁) (y : S₂), G.map₁ x = G.map₂ y ↔ G'.map₁ x = G'.map₂ y := fun x y => by
    rw [map₁_eq_map₂_iff, map₁_eq_map₂_iff, h₁, h₂]
  have hp := isQuotientMap_sumElim G
  have hq := isQuotientMap_sumElim G'
  let p : C(S₁ ⊕ S₂, S) := ⟨Sum.elim G.map₁ G.map₂, hp.continuous⟩
  let q : C(S₁ ⊕ S₂, S') := ⟨Sum.elim G'.map₁ G'.map₂, hq.continuous⟩
  have h : ∀ a b, p a = p b ↔ q a = q b := fun a b => by
    rcases a with x | y <;> rcases b with x' | y'
    · exact (map₁_injective G).eq_iff.trans (map₁_injective G').eq_iff.symm
    · exact key x y'
    · exact eq_comm.trans ((key x' y).trans eq_comm)
    · exact (map₂_injective G).eq_iff.trans (map₂_injective G').eq_iff.symm
  have hpq : Function.FactorsThrough q p := fun a b e => (h a b).1 e
  have hqp : Function.FactorsThrough p q := fun a b e => (h a b).2 e
  have hφ : ∀ a, IsQuotientMap.lift (f := p) hp q hpq (p a) = q a := fun a =>
    congrArg (fun g : C(S₁ ⊕ S₂, S') => g a) (IsQuotientMap.lift_comp (f := p) hp q hpq)
  have hψ : ∀ a, IsQuotientMap.lift (f := q) hq p hqp (q a) = p a := fun a =>
    congrArg (fun g : C(S₁ ⊕ S₂, S) => g a) (IsQuotientMap.lift_comp (f := q) hq p hqp)
  refine ⟨⟨⟨IsQuotientMap.lift (f := p) hp q hpq, IsQuotientMap.lift (f := q) hq p hqp,
    fun s => ?_, fun s => ?_⟩, map_continuous _, map_continuous _⟩,
    fun x => hφ (Sum.inl x), fun y => hφ (Sum.inr y)⟩
  · obtain ⟨a, rfl⟩ := hp.surjective s
    exact (congrArg _ (hφ a)).trans (hψ a)
  · obtain ⟨a, rfl⟩ := hq.surjective s
    exact (congrArg _ (hψ a)).trans (hφ a)

end Gluing

namespace SelfGluing

variable {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E}

/-- The glued surface has as many faces as the surface. -/
theorem card_face (G : SelfGluing T₁ T) : Nat.card F = Nat.card F₁ :=
  (Nat.card_congr (Equiv.ofBijective _ G.faceMap_bijective)).symm

/-- The glued surface has one edge less than the surface: the two glued edges have become
one. -/
theorem card_edge (G : SelfGluing T₁ T) : Nat.card E + 1 = Nat.card E₁ := by
  classical
  have := T₁.finite_edges
  have hg : Function.Bijective fun a : {a : E₁ // a ≠ G.edge₂} => G.edgeMap a := by
    constructor
    · intro a b h
      rcases (G.edgeMap_eq_iff _ _).1 h with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact Subtype.ext h
      · exact absurd h b.2
      · exact absurd h a.2
    · intro e
      obtain ⟨a, rfl⟩ := edgeMap_surjective G e
      by_cases ha : a = G.edge₂
      · exact ⟨⟨G.edge₁, G.edge_ne⟩, by rw [ha]; exact edgeMap_edge₁ G⟩
      · exact ⟨⟨a, ha⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hg), ← Finite.card_option,
    Nat.card_congr (Equiv.optionSubtypeNe G.edge₂)]

/-- The glued edge is an interior edge of the glued triangulation. -/
theorem not_isBoundaryEdge_glued (G : SelfGluing T₁ T) :
    ¬ T.IsBoundaryEdge (G.edgeMap G.edge₁) := by
  intro h
  obtain ⟨⟨f₁, k₁⟩, h₁⟩ := G.isBoundaryEdge₁.exists
  obtain ⟨⟨f₂, k₂⟩, h₂⟩ := G.isBoundaryEdge₂.exists
  have e₁ : T.side (G.faceMap f₁) k₁ = G.edgeMap G.edge₁ := by
    rw [G.side_faceMap]; exact congrArg _ h₁
  have e₂ : T.side (G.faceMap f₂) k₂ = G.edgeMap G.edge₁ := by
    rw [G.side_faceMap, edgeMap_edge₁]; exact congrArg _ h₂
  have := h.unique (y₁ := (G.faceMap f₁, k₁)) (y₂ := (G.faceMap f₂, k₂)) e₁ e₂
  have hf : f₁ = f₂ := G.faceMap_bijective.1 (Prod.mk.inj this).1
  have hk : k₁ = k₂ := (Prod.mk.inj this).2
  subst hf hk
  exact G.edge_ne (h₁.symm.trans h₂)

/-- An edge of the surface is a boundary edge of the glued surface exactly when it is a boundary
edge other than the two glued ones. -/
theorem isBoundaryEdge_edgeMap_iff (G : SelfGluing T₁ T) (a : E₁) :
    T.IsBoundaryEdge (G.edgeMap a) ↔ T₁.IsBoundaryEdge a ∧ a ≠ G.edge₁ ∧ a ≠ G.edge₂ := by
  constructor
  · intro h
    refine ⟨?_, fun ha => not_isBoundaryEdge_glued G (ha ▸ h),
      fun ha => not_isBoundaryEdge_glued G (by rw [edgeMap_edge₁, ← ha]; exact h)⟩
    obtain ⟨f, k, hfk⟩ := T₁.side_surjective a
    refine ⟨(f, k), hfk, fun q hq => ?_⟩
    have e₁ : T.side (G.faceMap f) k = G.edgeMap a := by
      rw [G.side_faceMap]; exact congrArg _ hfk
    have e₂ : T.side (G.faceMap q.1) q.2 = G.edgeMap a := by
      rw [G.side_faceMap]; exact congrArg _ hq
    have := h.unique (y₁ := (G.faceMap q.1, q.2)) (y₂ := (G.faceMap f, k)) e₂ e₁
    exact Prod.ext (G.faceMap_bijective.1 (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · rintro ⟨⟨p, hp, hu⟩, ha₁, ha₂⟩
    refine ⟨(G.faceMap p.1, p.2), ?_, ?_⟩
    · change T.side (G.faceMap p.1) p.2 = G.edgeMap a
      rw [G.side_faceMap]; exact congrArg _ hp
    · rintro ⟨g, l⟩ hq
      change T.side g l = G.edgeMap a at hq
      obtain ⟨g₁, rfl⟩ := G.faceMap_bijective.2 g
      rw [G.side_faceMap] at hq
      rcases (G.edgeMap_eq_iff _ _).1 hq with h | ⟨-, h⟩ | ⟨-, h⟩
      · have := hu (g₁, l) h
        rw [← this]
      · exact absurd h ha₂
      · exact absurd h ha₁

/-- The quotient map is continuous. -/
theorem continuous_map (G : SelfGluing T₁ T) : Continuous G.map := by
  have hq : IsQuotientMap fun p : (_ : F₁) × idealTriangle => T₁.faceMap p.1 p.2 :=
    T₁.toHomeomorph.isQuotientMap.comp IdealRealization.isQuotientMap_mk
  refine hq.continuous_iff.2 (continuous_sigma fun f => ?_)
  exact (T.continuous_faceMap (G.faceMap f)).congr fun x => (G.map_faceMap f x).symm

/-- The quotient map is onto. -/
theorem map_surjective (G : SelfGluing T₁ T) : Function.Surjective G.map := by
  intro s
  obtain ⟨f, x, rfl⟩ := T.exists_faceMap_eq s
  obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
  exact ⟨T₁.faceMap f₁ x, G.map_faceMap f₁ x⟩

/-- Two points of the surface become the same point of the glued surface exactly when they are
equal, or lie on the two glued edges and correspond under the affine bijection of these two
sides that reverses their directions. -/
theorem map_eq_map_iff (G : SelfGluing T₁ T) (x y : S₁) :
    G.map x = G.map y ↔ x = y ∨
      (∃ (f : F₁) (k : Fin 3) (g : F₁) (l : Fin 3) (a b : idealTriangle),
        T₁.side f k = G.edge₁ ∧ T₁.side g l = G.edge₂ ∧ T₁.faceMap f a = x ∧
        T₁.faceMap g b = y ∧ (a : Fin 3 → ℝ) (k + 2) = 0 ∧ (b : Fin 3 → ℝ) (l + 2) = 0 ∧
        (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) ∧
        (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k) ∨
      ∃ (f : F₁) (k : Fin 3) (g : F₁) (l : Fin 3) (a b : idealTriangle),
        T₁.side f k = G.edge₁ ∧ T₁.side g l = G.edge₂ ∧ T₁.faceMap f a = y ∧
        T₁.faceMap g b = x ∧ (a : Fin 3 → ℝ) (k + 2) = 0 ∧ (b : Fin 3 → ℝ) (l + 2) = 0 ∧
        (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) ∧
        (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k := by
  have key : ∀ (f : F₁) (k : Fin 3) (g : F₁) (l : Fin 3) (a b : idealTriangle),
      T₁.side f k = G.edge₁ → T₁.side g l = G.edge₂ → (a : Fin 3 → ℝ) (k + 2) = 0 →
      (b : Fin 3 → ℝ) (l + 2) = 0 → (b : Fin 3 → ℝ) l = (a : Fin 3 → ℝ) (k + 1) →
      (b : Fin 3 → ℝ) (l + 1) = (a : Fin 3 → ℝ) k →
      G.map (T₁.faceMap f a) = G.map (T₁.faceMap g b) := by
    intro f k g l a b e₁ e₂ ha hb h1 h2
    rw [G.map_faceMap, G.map_faceMap, faceMap_eq_faceMap_iff]
    refine Or.inr ⟨k, l, fun e => ?_, ?_, ha, hb, h1, h2⟩
    · have hf : f = g := G.faceMap_bijective.1 (Prod.mk.inj e).1
      have hk : k = l := (Prod.mk.inj e).2
      subst hf hk
      exact G.edge_ne (e₁.symm.trans e₂)
    · change T.side (G.faceMap f) k = T.side (G.faceMap g) l
      rw [G.side_faceMap, G.side_faceMap, e₁, e₂, edgeMap_edge₁]
  constructor
  · intro h
    obtain ⟨f, a, rfl⟩ := T₁.exists_faceMap_eq x
    obtain ⟨g, b, rfl⟩ := T₁.exists_faceMap_eq y
    rw [G.map_faceMap, G.map_faceMap, faceMap_eq_faceMap_iff] at h
    rcases h with ⟨hf, hx⟩ | ⟨k, l, hne, hs, ha, hb, h1, h2⟩
    · left
      rw [G.faceMap_bijective.1 hf, hx]
    · have hs' : G.edgeMap (T₁.side f k) = G.edgeMap (T₁.side g l) := by
        rw [← G.side_faceMap, ← G.side_faceMap]; exact hs
      rcases (G.edgeMap_eq_iff _ _).1 hs' with h | ⟨e₁, e₂⟩ | ⟨e₂, e₁⟩
      · left
        rw [faceMap_eq_faceMap_iff]
        refine Or.inr ⟨k, l, fun e => hne ?_, h, ha, hb, h1, h2⟩
        exact Prod.ext (congrArg G.faceMap (Prod.mk.inj e).1) (Prod.mk.inj e).2
      · exact Or.inr (Or.inl ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨g, l, f, k, b, a, e₁, e₂, rfl, rfl, hb, ha, h2.symm, h1.symm⟩)
  · rintro (rfl | ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩ |
      ⟨f, k, g, l, a, b, e₁, e₂, rfl, rfl, ha, hb, h1, h2⟩)
    · rfl
    · exact key f k g l a b e₁ e₂ ha hb h1 h2
    · exact (key f k g l a b e₁ e₂ ha hb h1 h2).symm

/-- The glued surface carries the quotient topology of the surface: it is obtained from it by
identifying the points of the two glued edges. -/
theorem isQuotientMap_map (G : SelfGluing T₁ T) : IsQuotientMap G.map := by
  refine ⟨.of_isOpen_preimage_iff_isOpen fun s => ?_, map_surjective G⟩
  have e : ∀ f, {x : idealTriangle | T₁.faceMap f x ∈ G.map ⁻¹' s} =
      {x | T.faceMap (G.faceMap f) x ∈ s} := fun f => by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, G.map_faceMap]
  rw [isOpen_iff_faceMap T, isOpen_iff_faceMap T₁]
  simp only [e]
  constructor
  · intro h f
    obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
    exact h f₁
  · intro h f
    exact h _

/-- The quotient map is determined by the map of faces. -/
theorem map_eq_of_faceMap_eq (G G' : SelfGluing T₁ T) (h : G.faceMap = G'.faceMap) :
    G.map = G'.map := by
  funext s
  obtain ⟨f, x, rfl⟩ := T₁.exists_faceMap_eq s
  rw [G.map_faceMap, G'.map_faceMap, h]

/-- The map of edges is determined by the map of faces. -/
theorem edgeMap_eq_of_faceMap_eq (G G' : SelfGluing T₁ T) (h : G.faceMap = G'.faceMap) :
    G.edgeMap = G'.edgeMap := by
  funext e
  obtain ⟨f, k, rfl⟩ := T₁.side_surjective e
  rw [← G.side_faceMap, ← G'.side_faceMap, h]

/-- The self-gluing is unique: two triangulated surfaces obtained by gluing the same two boundary
edges of a triangulated surface are homeomorphic, by a homeomorphism that commutes with the two
quotient maps. -/
theorem exists_homeomorph_of_edge_eq {S' : Type u} [TopologicalSpace S'] {F' : Type v}
    {E' : Type w} {T' : IdealTriangulation S' F' E'} (G : SelfGluing T₁ T) (G' : SelfGluing T₁ T')
    (h₁ : G'.edge₁ = G.edge₁) (h₂ : G'.edge₂ = G.edge₂) :
    ∃ φ : S ≃ₜ S', ∀ x, φ (G.map x) = G'.map x := by
  have hp := isQuotientMap_map G
  have hq := isQuotientMap_map G'
  let p : C(S₁, S) := ⟨G.map, hp.continuous⟩
  let q : C(S₁, S') := ⟨G'.map, hq.continuous⟩
  have h : ∀ a b, p a = p b ↔ q a = q b := fun a b => by
    change G.map a = G.map b ↔ G'.map a = G'.map b
    rw [map_eq_map_iff, map_eq_map_iff, h₁, h₂]
  have hpq : Function.FactorsThrough q p := fun a b e => (h a b).1 e
  have hqp : Function.FactorsThrough p q := fun a b e => (h a b).2 e
  have hφ : ∀ a, IsQuotientMap.lift (f := p) hp q hpq (p a) = q a := fun a =>
    congrArg (fun g : C(S₁, S') => g a) (IsQuotientMap.lift_comp (f := p) hp q hpq)
  have hψ : ∀ a, IsQuotientMap.lift (f := q) hq p hqp (q a) = p a := fun a =>
    congrArg (fun g : C(S₁, S) => g a) (IsQuotientMap.lift_comp (f := q) hq p hqp)
  refine ⟨⟨⟨IsQuotientMap.lift (f := p) hp q hpq, IsQuotientMap.lift (f := q) hq p hqp,
    fun s => ?_, fun s => ?_⟩, map_continuous _, map_continuous _⟩, hφ⟩
  · obtain ⟨a, rfl⟩ := hp.surjective s
    exact (congrArg _ (hφ a)).trans (hψ a)
  · obtain ⟨a, rfl⟩ := hq.surjective s
    exact (congrArg _ (hψ a)).trans (hφ a)

/-- The quotient map carries every edge of the surface onto the corresponding edge of the glued
surface; the two glued edges have the same image. -/
theorem image_edgeSet (G : SelfGluing T₁ T) (a : E₁) :
    G.map '' T₁.edgeSet a = T.edgeSet (G.edgeMap a) := by
  ext s
  constructor
  · rintro ⟨_, ⟨f, k, x, rfl, hx, rfl⟩, rfl⟩
    rw [G.map_faceMap, ← G.side_faceMap]
    exact T.faceMap_mem_edgeSet hx
  · rintro ⟨f, k, x, hside, hx, rfl⟩
    obtain ⟨f₁, rfl⟩ := G.faceMap_bijective.2 f
    rw [G.side_faceMap] at hside
    rcases (G.edgeMap_eq_iff _ _).1 hside with h | ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
    · exact ⟨_, ⟨f₁, k, x, h, hx, rfl⟩, G.map_faceMap f₁ x⟩
    · obtain ⟨g, l, e₂⟩ := T₁.side_surjective G.edge₂
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      refine ⟨_, ⟨g, l, y, e₂, hy, rfl⟩, ?_⟩
      rw [← G.map_faceMap]
      exact (map_eq_map_iff G _ _).2
        (Or.inr (Or.inr ⟨f₁, k, g, l, x, y, e₁, e₂, rfl, rfl, hx, hy, h1, h2⟩))
    · obtain ⟨g, l, e₁⟩ := T₁.side_surjective G.edge₁
      obtain ⟨y, hy, h1, h2⟩ := exists_glued_point x k l hx
      refine ⟨_, ⟨g, l, y, e₁, hy, rfl⟩, ?_⟩
      rw [← G.map_faceMap]
      exact (map_eq_map_iff G _ _).2
        (Or.inr (Or.inl ⟨g, l, f₁, k, y, x, e₁, e₂, rfl, rfl, hy, hx, h2.symm, h1.symm⟩))

end SelfGluing

end Topology

end Surface.IdealTriangulation
