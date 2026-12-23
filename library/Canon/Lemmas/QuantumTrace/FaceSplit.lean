/-
The Chekhov–Fock algebra of a triangulation inside the tensor power, over the faces, of the
Chekhov–Fock algebra of one triangle.
-/
import Canon.QuantumTrace.Trace
import Canon.Lemmas.QuantumTrace.GluingHom
import Canon.Lemmas.QuantumTrace.FaceTensor
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.PiTensorProduct

/-!
# Splitting a Chekhov–Fock algebra along all the edges

Cutting a triangulated surface along all its edges leaves one ideal triangle for every face.
On the side of the Chekhov–Fock algebras this is an injective algebra map
`Skein.ChekhovFock.faceSplit` from the Chekhov–Fock algebra of the triangulation to the tensor
power, over the faces, of the Chekhov–Fock algebra of one triangle: the monomial with exponent
`k` goes to the tensor product, over the faces `f`, of the monomials whose exponent on the side
`j` of the triangle is the value of `k` at the edge carrying the side `j` of `f`.  A tensor
product of balanced monomials in which the exponents of any two sides on the same edge agree
lies in the image of the balanced subalgebra.  The map is compatible with the maps induced by
gluings: splitting the glued triangulation is the same as mapping to the pieces and splitting
them.

## Main definitions

* `Skein.QuantumTorus.mapPiTensor φ h`: the algebra map from a quantum torus to a tensor power
  of a quantum torus induced by a finite family of maps of lattices.
* `Surface.facePullback side side' f`: the weight induced on the edges of one triangle by the
  face `f`.
* `Skein.ChekhovFock.faceSplit w side hs`: the splitting map.
* `Surface.IdealTriangulation.Gluing.faceTensorEquiv`,
  `Surface.IdealTriangulation.SelfGluing.faceTensorEquiv`: the reindexing of a tensor power over
  the faces of a glued triangulation by the faces of the pieces.

## Main results

* `Skein.ChekhovFock.faceSplit_monomial`, `Skein.ChekhovFock.faceSplit_injective`,
  `Skein.ChekhovFock.map_faceSplit_balanced`,
  `Skein.ChekhovFock.tprod_monomial_mem_map_faceSplit_balanced`,
  `Skein.ChekhovFock.existsUnique_algHom_faceSplit`, `Skein.ChekhovFock.faceSplit_cornerValue`.
* `Surface.IdealTriangulation.Gluing.map_faceSplit_chekhovFockHom`,
  `Surface.IdealTriangulation.Gluing.map_faceSplit_injective`,
  `Surface.IdealTriangulation.SelfGluing.faceSplit_chekhovFockHom`,
  `Surface.IdealTriangulation.SelfGluing.faceSplit_balancedHom`.
-/

open scoped TensorProduct

namespace Skein.QuantumTorus

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ Λ' : Type*} [AddCommGroup Λ] [AddCommGroup Λ']
  {ω : Λ →+ Λ →+ ℤ} {ω' : Λ' →+ Λ' →+ ℤ} {ι : Type*} [Fintype ι]

/-- A finite family of homomorphisms of lattices `φ i` such that the form `ω` is the sum of the
pull-backs of the form `ω'` induces an algebra map from the quantum torus of `ω` to the tensor
power of the quantum torus of `ω'`, sending `e a` to the tensor product of the `e (φ i a)`. -/
noncomputable def mapPiTensor (φ : ι → Λ →+ Λ') (h : ∀ a b, ∑ i, ω' (φ i a) (φ i b) = ω a b) :
    QuantumTorus R q ω →ₐ[R] ⨂[R] _ : ι, QuantumTorus R q ω' :=
  lift (fun a => PiTensorProduct.tprod R fun i => e q ω' (φ i a))
    (fun a b => by
      rw [PiTensorProduct.tprod_mul_tprod]
      have h1 : ((fun i => e (R := R) q ω' (φ i a)) * fun i => e (R := R) q ω' (φ i b)) =
          fun i => ((q ^ ω' (φ i a) (φ i b) : Rˣ) : R) • e (R := R) q ω' (φ i (a + b)) := by
        funext i
        change e q ω' (φ i a) * e q ω' (φ i b) = _
        rw [e_mul_e, map_add]
      rw [h1, MultilinearMap.map_smul_univ, ← h a b,
        ← Skein.ChekhovFock.prod_zpow_eq_zpow_sum, Units.coe_prod])
    (by
      have h1 : (fun i => e (R := R) q ω' (φ i 0)) = 1 := by
        funext i
        rw [map_zero, e_zero]
        rfl
      rw [h1, PiTensorProduct.one_def])

/-- `mapPiTensor φ h` sends the generator `e a` to the tensor product of the `e (φ i a)`. -/
theorem mapPiTensor_e (φ : ι → Λ →+ Λ') (h : ∀ a b, ∑ i, ω' (φ i a) (φ i b) = ω a b) (a : Λ) :
    mapPiTensor (R := R) (q := q) φ h (e q ω a) =
      PiTensorProduct.tprod R fun i => e q ω' (φ i a) :=
  lift_e _ _ _ a

omit [Fintype ι] in
/-- The tensor products of generators are the vectors of a basis of a tensor power of a quantum
torus. -/
theorem piTensorProduct_basis_apply [Finite ι] (p : ι → Λ') :
    Basis.piTensorProduct (fun _ : ι => basis (R := R) q ω') p =
      PiTensorProduct.tprod R fun i => e q ω' (p i) := by
  rw [Basis.piTensorProduct_apply]
  simp only [basis_apply]

/-- The coordinates of the image under `mapPiTensor φ h`, in the basis of the tensor products of
generators, are the coefficients pushed forward along `a ↦ (φ i a)_i`. -/
theorem repr_mapPiTensor (φ : ι → Λ →+ Λ') (h : ∀ a b, ∑ i, ω' (φ i a) (φ i b) = ω a b)
    (x : QuantumTorus R q ω) :
    (Basis.piTensorProduct (fun _ : ι => basis (R := R) q ω')).repr
        (mapPiTensor (R := R) (q := q) φ h x) =
      Finsupp.mapDomain (fun a i => φ i a) (coeff q ω x) := by
  set B := Basis.piTensorProduct (fun _ : ι => basis (R := R) q ω') with hB
  have hlin : (B.repr : _ →ₗ[R] _).comp (mapPiTensor (R := R) (q := q) φ h).toLinearMap =
      (Finsupp.lmapDomain R R fun a i => φ i a).comp (coeff q ω) := by
    apply linearMap_ext
    intro a
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, mapPiTensor_e, coeff_e, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rw [← piTensorProduct_basis_apply, hB, Module.Basis.repr_self]
  exact LinearMap.congr_fun hlin x

/-- The map `mapPiTensor φ h` is injective when the family `φ` is jointly injective. -/
theorem mapPiTensor_injective (φ : ι → Λ →+ Λ') (h : ∀ a b, ∑ i, ω' (φ i a) (φ i b) = ω a b)
    (hφ : Function.Injective fun a i => φ i a) :
    Function.Injective (mapPiTensor (R := R) (q := q) φ h) := by
  intro x y hxy
  apply coeff_injective
  apply Finsupp.mapDomain_injective hφ
  rw [← repr_mapPiTensor φ h, ← repr_mapPiTensor φ h, hxy]

/-- The image under `mapPiTensor φ h` of the subalgebra spanned by the generators of a
submonoid `L` of the lattice is spanned by the tensor products of the `e (φ i a)`, `a ∈ L`. -/
theorem map_latticeSubalgebra_mapPiTensor (φ : ι → Λ →+ Λ')
    (h : ∀ a b, ∑ i, ω' (φ i a) (φ i b) = ω a b) (L : AddSubmonoid Λ) :
    Submodule.map (mapPiTensor (R := R) (q := q) φ h).toLinearMap
        (Subalgebra.toSubmodule (latticeSubalgebra q ω L)) =
      Submodule.span R
        ((fun a => PiTensorProduct.tprod R fun i => e (R := R) q ω' (φ i a)) '' (L : Set Λ)) := by
  have h1 : Subalgebra.toSubmodule (latticeSubalgebra (R := R) q ω L) =
      Submodule.span R (e q ω '' (L : Set Λ)) := rfl
  rw [h1, Submodule.map_span, Set.image_image]
  refine congrArg (Submodule.span R) (Set.image_congr fun a _ => ?_)
  exact mapPiTensor_e φ h a

end Skein.QuantumTorus

namespace Surface

variable {F E E' : Type*}

/-- The weight that an integer weight `k` on the edges of a labelling `side` of triangles
induces, through the face `f`, on the edges of one triangle labelled by `side'`: the edge of the
side `j` of the triangle gets the value of `k` at the edge of the side `j` of the face `f`.
An edge of `side'` that is not a side gets the value at some side of `f`; there is none when
`side' ()` is bijective. -/
noncomputable def facePullback (side : F → Fin 3 → E) (side' : Unit → Fin 3 → E') (f : F) :
    (E → ℤ) →+ (E' → ℤ) where
  toFun k e := k (side f (Function.invFun (side' ()) e))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The weight induced through the face `f`, at the side `j` of the triangle. -/
theorem facePullback_side (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'}
    (hs : Function.Injective (side' ())) (f : F) (k : E → ℤ) (j : Fin 3) :
    facePullback side side' f k (side' () j) = k (side f j) := by
  change k (side f (Function.invFun (side' ()) (side' () j))) = _
  rw [Function.leftInverse_invFun hs j]

/-- The edge form of a labelling of triangles is the sum, over the faces, of the edge form of
one triangle at the induced weights. -/
theorem sum_edgeForm_facePullback [Fintype F] (side : F → Fin 3 → E)
    {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ())) (a b : E → ℤ) :
    ∑ f, edgeForm side' (facePullback side side' f a) (facePullback side side' f b) =
      edgeForm side a b :=
  sum_edgeForm_unit side side' hs a b

/-- A weight is balanced exactly when the weights it induces through all the faces are. -/
theorem facePullback_mem_balancedExponents_iff (side : F → Fin 3 → E)
    {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ())) {k : E → ℤ} :
    (∀ f, facePullback side side' f k ∈ balancedExponents side') ↔ k ∈ balancedExponents side := by
  constructor
  · intro h f
    have h1 := h f ()
    rwa [facePullback_side side hs, facePullback_side side hs, facePullback_side side hs] at h1
  · intro h f u
    rw [facePullback_side side hs, facePullback_side side hs, facePullback_side side hs]
    exact h f

/-- When every edge is a side, a weight is determined by the weights it induces through the
faces. -/
theorem facePullback_injective (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'}
    (hs : Function.Injective (side' ())) (hside : ∀ e : E, ∃ f k, side f k = e) :
    Function.Injective fun (k : E → ℤ) (f : F) => facePullback side side' f k := by
  intro a b hab
  funext e
  obtain ⟨f, j, rfl⟩ := hside e
  have h1 : facePullback side side' f a (side' () j) = facePullback side side' f b (side' () j) :=
    congrFun (congrFun hab f) (side' () j)
  rwa [facePullback_side side hs, facePullback_side side hs] at h1

/-- A family of weights on one triangle, one for every face, is induced by a weight on the
edges as soon as any two sides lying on the same edge carry the same value. -/
theorem exists_facePullback_eq (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'}
    (hs : Function.Bijective (side' ())) (a : F → E' → ℤ)
    (h : ∀ f g i j, side f i = side g j → a f (side' () i) = a g (side' () j)) :
    ∃ k : E → ℤ, ∀ f, facePullback side side' f k = a f := by
  classical
  refine ⟨fun e => if he : ∃ p : F × Fin 3, side p.1 p.2 = e then
    a he.choose.1 (side' () he.choose.2) else 0, fun f => ?_⟩
  funext e'
  obtain ⟨j, rfl⟩ := hs.2 e'
  rw [facePullback_side side hs.1]
  have he : ∃ p : F × Fin 3, side p.1 p.2 = side f j := ⟨(f, j), rfl⟩
  rw [dif_pos he]
  exact h _ _ _ _ he.choose_spec

/-- Through a face with three different sides, the basis weight of the side `i` of the face
induces the basis weight of the side `i` of the triangle. -/
theorem facePullback_single [DecidableEq E] [DecidableEq E'] (side : F → Fin 3 → E)
    {side' : Unit → Fin 3 → E'} (hs : Function.Bijective (side' ())) {f : F}
    (hf : Function.Injective (side f)) (i : Fin 3) (n : ℤ) :
    facePullback side side' f (Pi.single (side f i) n) = Pi.single (side' () i) n := by
  funext e'
  obtain ⟨j, rfl⟩ := hs.2 e'
  rw [facePullback_side side hs.1]
  by_cases hij : j = i
  · subst hij
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (fun h => hij (hf h)), Pi.single_eq_of_ne (fun h => hij (hs.1 h))]

end Surface

namespace Skein.ChekhovFock

variable {R : Type*} [CommRing R] {F E E' : Type*} [Fintype F]

/-- The splitting of the Chekhov–Fock algebra of a labelling `side` of triangles along all the
edges: the algebra map to the tensor power, over the faces, of the Chekhov–Fock algebra of one
triangle with three different sides labelled by `side'`, that sends the monomial with exponent
`k` to the tensor product over the faces `f` of the monomials with the exponents induced by `k`
through `f`. -/
noncomputable def faceSplit (w : Rˣ) (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'}
    (hs : Function.Injective (side' ())) :
    ChekhovFock R w side →ₐ[R] ⨂[R] _ : F, ChekhovFock R w side' :=
  QuantumTorus.mapPiTensor (Surface.facePullback side side')
    (Surface.sum_edgeForm_facePullback side hs)

/-- The splitting map on a monomial. -/
theorem faceSplit_monomial (w : Rˣ) (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'}
    (hs : Function.Injective (side' ())) (k : E → ℤ) :
    faceSplit w side hs (monomial (R := R) w side k) =
      PiTensorProduct.tprod R fun f => monomial w side' (Surface.facePullback side side' f k) := by
  simp only [monomial_eq_e]
  exact QuantumTorus.mapPiTensor_e _ _ k

/-- When every edge is a side, as for an ideal triangulation, the splitting map is injective. -/
theorem faceSplit_injective (w : Rˣ) (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'}
    (hs : Function.Injective (side' ())) (hside : ∀ e : E, ∃ f k, side f k = e) :
    Function.Injective (faceSplit w side hs) :=
  QuantumTorus.mapPiTensor_injective _ _ (Surface.facePullback_injective side hs hside)

/-- The image of the balanced subalgebra under the splitting map is spanned by the tensor
products of the monomials with the exponents induced by one balanced weight on the edges. -/
theorem map_faceSplit_balanced (w : Rˣ) (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'}
    (hs : Function.Injective (side' ())) :
    Submodule.map (faceSplit (R := R) w side hs).toLinearMap
        (Subalgebra.toSubmodule (balanced w side)) =
      Submodule.span R ((fun k : E → ℤ => PiTensorProduct.tprod R fun f =>
        monomial (R := R) w side' (Surface.facePullback side side' f k)) ''
          (Surface.balancedExponents side : Set (E → ℤ))) := by
  simp only [monomial_eq_e]
  exact QuantumTorus.map_latticeSubalgebra_mapPiTensor _ _ _

/-- A tensor product over the faces of balanced monomials of the triangle, such that any two
sides lying on the same edge carry the same exponent, is the image under the splitting map of
an element of the balanced subalgebra. -/
theorem tprod_monomial_mem_map_faceSplit_balanced (w : Rˣ) (side : F → Fin 3 → E)
    {side' : Unit → Fin 3 → E'} (hs : Function.Bijective (side' ())) (a : F → E' → ℤ)
    (hmatch : ∀ f g i j, side f i = side g j → a f (side' () i) = a g (side' () j))
    (hbal : ∀ f, a f ∈ Surface.balancedExponents side') :
    (PiTensorProduct.tprod R fun f => monomial (R := R) w side' (a f)) ∈
      Submodule.map (faceSplit (R := R) w side hs.1).toLinearMap
        (Subalgebra.toSubmodule (balanced w side)) := by
  obtain ⟨k, hk⟩ := Surface.exists_facePullback_eq side hs a hmatch
  have hkb : k ∈ Surface.balancedExponents side :=
    (Surface.facePullback_mem_balancedExponents_iff side hs.1).1 fun f => by
      rw [hk f]
      exact hbal f
  rw [map_faceSplit_balanced]
  refine Submodule.subset_span ⟨k, hkb, ?_⟩
  simp only [hk]

open Skein.IsQuantumTrace in
/-- For one face with three different sides, the splitting map sends the value of a corner arc
of the face to the value of the same corner arc of the triangle. -/
theorem faceSplit_cornerValue [Subsingleton F] (w : Rˣ) (side : F → Fin 3 → E)
    {side' : Unit → Fin 3 → E'} (hs : Function.Bijective (side' ())) (f : F)
    (hf : Function.Injective (side f)) (k : Fin 3) (ε₁ ε₂ : ℤˣ) :
    faceSplit w side hs.1 (cornerValue (R := R) w side f k ε₁ ε₂) =
      PiTensorProduct.tprod R fun _ : F => cornerValue (R := R) w side' () k ε₁ ε₂ := by
  classical
  unfold cornerValue
  by_cases h : ε₁ = -1 ∧ ε₂ = 1
  · rw [if_pos h, map_zero]
    simp only [if_pos h]
    exact ((PiTensorProduct.tprod R).map_coord_zero f rfl).symm
  · rw [if_neg h, faceSplit_monomial]
    simp only [if_neg h]
    refine congrArg _ (funext fun g => ?_)
    rw [Subsingleton.elim g f, map_add, Surface.facePullback_single side hs hf,
      Surface.facePullback_single side hs hf]

/-- When every edge is a side, an algebra map into the tensor power over the faces, all of whose
values are images under the splitting map of elements of the balanced subalgebra, factors in
exactly one way through the balanced subalgebra. -/
theorem existsUnique_algHom_faceSplit {A : Type*} [Semiring A] [Algebra R A] (w : Rˣ)
    (side : F → Fin 3 → E) {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ()))
    (hside : ∀ e : E, ∃ f k, side f k = e) (g : A →ₐ[R] ⨂[R] _ : F, ChekhovFock R w side')
    (hg : ∀ a, g a ∈ Submodule.map (faceSplit (R := R) w side hs).toLinearMap
      (Subalgebra.toSubmodule (balanced w side))) :
    ∃! t : A →ₐ[R] balanced (R := R) w side,
      ∀ a, faceSplit w side hs (t a : ChekhovFock R w side) = g a := by
  set ψ : balanced (R := R) w side →ₐ[R] ⨂[R] _ : F, ChekhovFock R w side' :=
    (faceSplit w side hs).comp (balanced (R := R) w side).val with hψ
  have hinj : Function.Injective ψ :=
    (faceSplit_injective w side hs hside).comp Subtype.val_injective
  have hmem : ∀ a, g a ∈ ψ.range := by
    intro a
    obtain ⟨x, hx, hxa⟩ := hg a
    exact ⟨⟨x, hx⟩, hxa⟩
  refine ⟨(AlgEquiv.ofInjective ψ hinj).symm.toAlgHom.comp (g.codRestrict ψ.range hmem),
    fun a => ?_, fun t ht => ?_⟩
  · have h1 := (AlgEquiv.ofInjective ψ hinj).apply_symm_apply (g.codRestrict ψ.range hmem a)
    exact congrArg Subtype.val h1
  · refine AlgHom.ext fun a => hinj ?_
    have h1 := (AlgEquiv.ofInjective ψ hinj).apply_symm_apply (g.codRestrict ψ.range hmem a)
    exact (ht a).trans (congrArg Subtype.val h1).symm

/-- For one face, the tensor product over the faces of a scalar of the Chekhov–Fock algebra of
the triangle is that scalar of the tensor power. -/
theorem tprod_algebraMap_of_subsingleton [Subsingleton F] (w : Rˣ)
    (side' : Unit → Fin 3 → E') (f : F) (r : R) :
    (PiTensorProduct.tprod R fun _ : F => algebraMap R (ChekhovFock R w side') r) =
      algebraMap R (⨂[R] _ : F, ChekhovFock R w side') r := by
  have h1 : (fun _ : F => algebraMap R (ChekhovFock R w side') r) =
      fun _ : F => r • (1 : ChekhovFock R w side') := by
    funext g
    rw [Algebra.algebraMap_eq_smul_one]
  have h2 : (Finset.univ : Finset F) = {f} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ f, fun g _ => Subsingleton.elim g f⟩
  rw [h1, MultilinearMap.map_smul_univ, h2, Finset.prod_singleton,
    Algebra.algebraMap_eq_smul_one]
  rfl

end Skein.ChekhovFock

namespace Surface.IdealTriangulation

open Skein

universe u v t

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type t}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R] {E' : Type*}

omit [Fintype F₁] [Fintype F₂] [Fintype F] in
/-- Through a face of the first piece of a gluing, a weight on the edges of the glued
triangulation induces what its pull-back to the first piece does. -/
theorem Gluing.facePullback_faceMap₁ (G : Gluing T₁ T₂ T) (side' : Unit → Fin 3 → E') (f : F₁)
    (k : E → ℤ) :
    facePullback T.side side' (G.faceMap₁ f) k = facePullback T₁.side side' f (k ∘ G.edgeMap₁) := by
  funext e'
  change k (T.side (G.faceMap₁ f) _) = k (G.edgeMap₁ (T₁.side f _))
  rw [G.side_faceMap₁]

omit [Fintype F₁] [Fintype F₂] [Fintype F] in
/-- Through a face of the second piece of a gluing, a weight on the edges of the glued
triangulation induces what its pull-back to the second piece does. -/
theorem Gluing.facePullback_faceMap₂ (G : Gluing T₁ T₂ T) (side' : Unit → Fin 3 → E') (f : F₂)
    (k : E → ℤ) :
    facePullback T.side side' (G.faceMap₂ f) k = facePullback T₂.side side' f (k ∘ G.edgeMap₂) := by
  funext e'
  change k (T.side (G.faceMap₂ f) _) = k (G.edgeMap₂ (T₂.side f _))
  rw [G.side_faceMap₂]

omit [Fintype F₁] [Fintype F] in
/-- Through a face, a weight on the edges of a self-glued triangulation induces what its
pull-back to the triangulation before gluing does. -/
theorem SelfGluing.facePullback_faceMap (G : SelfGluing T₁ T) (side' : Unit → Fin 3 → E') (f : F₁)
    (k : E → ℤ) :
    facePullback T.side side' (G.faceMap f) k = facePullback T₁.side side' f (k ∘ G.edgeMap) := by
  funext e'
  change k (T.side (G.faceMap f) _) = k (G.edgeMap (T₁.side f _))
  rw [G.side_faceMap]

/-- The tensor power of a module over the faces of a glued triangulation is the tensor product
of its tensor powers over the faces of the two pieces. -/
noncomputable def Gluing.faceTensorEquiv (G : Gluing T₁ T₂ T) (R : Type*) [CommSemiring R]
    (M : Type*) [AddCommMonoid M] [Module R M] :
    (⨂[R] _ : F, M) ≃ₗ[R] (⨂[R] _ : F₁, M) ⊗[R] (⨂[R] _ : F₂, M) :=
  (PiTensorProduct.reindex R (fun _ : F => M)
    (Equiv.ofBijective _ G.faceMap_bijective).symm).trans (PiTensorProduct.tmulEquiv R M).symm

omit [Fintype F₁] [Fintype F₂] [Fintype F] in
/-- `Gluing.faceTensorEquiv` on a pure tensor: the factors of the faces of the first piece,
tensor the factors of the faces of the second piece. -/
theorem Gluing.faceTensorEquiv_tprod (G : Gluing T₁ T₂ T) {R : Type*} [CommSemiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] (x : F → M) :
    G.faceTensorEquiv R M (PiTensorProduct.tprod R x) =
      (PiTensorProduct.tprod R fun f => x (G.faceMap₁ f)) ⊗ₜ[R]
        (PiTensorProduct.tprod R fun f => x (G.faceMap₂ f)) := by
  change (PiTensorProduct.tmulEquiv R M).symm (PiTensorProduct.reindex R (fun _ : F => M)
    (Equiv.ofBijective _ G.faceMap_bijective).symm (PiTensorProduct.tprod R x)) = _
  rw [PiTensorProduct.reindex_tprod]
  exact PiTensorProduct.tmulEquiv_symm_apply R M _

/-- The tensor power of a module over the faces of a self-glued triangulation is its tensor
power over the faces of the triangulation before gluing. -/
noncomputable def SelfGluing.faceTensorEquiv (G : SelfGluing T₁ T) (R : Type*) [CommSemiring R]
    (M : Type*) [AddCommMonoid M] [Module R M] :
    (⨂[R] _ : F, M) ≃ₗ[R] ⨂[R] _ : F₁, M :=
  PiTensorProduct.reindex R (fun _ : F => M) (Equiv.ofBijective _ G.faceMap_bijective).symm

omit [Fintype F₁] [Fintype F] in
/-- `SelfGluing.faceTensorEquiv` on a pure tensor. -/
theorem SelfGluing.faceTensorEquiv_tprod (G : SelfGluing T₁ T) {R : Type*} [CommSemiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] (x : F → M) :
    G.faceTensorEquiv R M (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R fun f => x (G.faceMap f) :=
  PiTensorProduct.reindex_tprod _ x

omit [Fintype F₁] [Fintype F₂] [Fintype F] in
/-- `Gluing.faceTensorEquiv` is natural in the module. -/
theorem Gluing.faceTensorEquiv_map (G : Gluing T₁ T₂ T) {R : Type*} [CommSemiring R]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (φ : M →ₗ[R] N)
    (x : ⨂[R] _ : F, M) :
    G.faceTensorEquiv R N (PiTensorProduct.map (fun _ => φ) x) =
      TensorProduct.map (PiTensorProduct.map fun _ => φ) (PiTensorProduct.map fun _ => φ)
        (G.faceTensorEquiv R M x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, PiTensorProduct.map_tprod, G.faceTensorEquiv_tprod,
      TensorProduct.map_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype F₁] [Fintype F] in
/-- `SelfGluing.faceTensorEquiv` is natural in the module. -/
theorem SelfGluing.faceTensorEquiv_map (G : SelfGluing T₁ T) {R : Type*} [CommSemiring R]
    {M N : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (φ : M →ₗ[R] N)
    (x : ⨂[R] _ : F, M) :
    G.faceTensorEquiv R N (PiTensorProduct.map (fun _ => φ) x) =
      PiTensorProduct.map (fun _ => φ) (G.faceTensorEquiv R M x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    simp only [map_smul, PiTensorProduct.map_tprod, G.faceTensorEquiv_tprod]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Splitting commutes with a gluing of two surfaces: mapping to the two pieces and splitting
each of them is splitting the glued triangulation and sorting the faces by piece. -/
theorem Gluing.map_faceSplit_chekhovFockHom (G : Gluing T₁ T₂ T) (w : Rˣ)
    {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ()))
    (x : ChekhovFock R w T.side) :
    TensorProduct.map (ChekhovFock.faceSplit w T₁.side hs).toLinearMap
        (ChekhovFock.faceSplit w T₂.side hs).toLinearMap (G.chekhovFockHom w x) =
      G.faceTensorEquiv R (ChekhovFock R w side') (ChekhovFock.faceSplit w T.side hs x) := by
  have hx : x ∈ Submodule.span R (Set.range (ChekhovFock.monomial (R := R) w T.side)) := by
    rw [ChekhovFock.span_monomial]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    rw [G.chekhovFockHom_monomial, TensorProduct.map_tmul, ChekhovFock.faceSplit_monomial,
      G.faceTensorEquiv_tprod]
    simp only [AlgHom.toLinearMap_apply, ChekhovFock.faceSplit_monomial, G.facePullback_faceMap₁,
      G.facePullback_faceMap₂]
  · simp only [map_zero]
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv]
  · intro r u _ hu
    simp only [map_smul, hu]

/-- The tensor product of the splitting maps of two ideal triangulations is injective. -/
theorem Gluing.map_faceSplit_injective (w : Rˣ) {side' : Unit → Fin 3 → E'}
    (hs : Function.Injective (side' ())) :
    Function.Injective (TensorProduct.map
      (ChekhovFock.faceSplit (R := R) w T₁.side hs).toLinearMap
      (ChekhovFock.faceSplit (R := R) w T₂.side hs).toLinearMap) := by
  have : Module.Free R (ChekhovFock R w T₁.side) := Module.Free.of_basis (QuantumTorus.basis _ _)
  have : Module.Free R (⨂[R] _ : F₂, ChekhovFock R w side') :=
    Module.Free.of_basis (Basis.piTensorProduct fun _ => QuantumTorus.basis _ _)
  exact TensorProduct.map_injective_of_flat_flat' _ _
    (ChekhovFock.faceSplit_injective w T₁.side hs T₁.side_surjective)
    (ChekhovFock.faceSplit_injective w T₂.side hs T₂.side_surjective)

/-- Splitting commutes with a self-gluing, on the full Chekhov–Fock algebras. -/
theorem SelfGluing.faceSplit_chekhovFockHom (G : SelfGluing T₁ T) (w : Rˣ)
    {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ()))
    (x : ChekhovFock R w T.side) :
    ChekhovFock.faceSplit w T₁.side hs (G.chekhovFockHom w x) =
      G.faceTensorEquiv R (ChekhovFock R w side') (ChekhovFock.faceSplit w T.side hs x) := by
  have hx : x ∈ Submodule.span R (Set.range (ChekhovFock.monomial (R := R) w T.side)) := by
    rw [ChekhovFock.span_monomial]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨k, rfl⟩
    rw [G.chekhovFockHom_monomial, ChekhovFock.faceSplit_monomial, ChekhovFock.faceSplit_monomial,
      G.faceTensorEquiv_tprod]
    simp only [G.facePullback_faceMap]
  · simp only [map_zero]
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv]
  · intro r u _ hu
    simp only [map_smul, hu]

/-- Splitting commutes with the map of balanced algebras induced by a self-gluing: splitting
the image of a balanced element is splitting the element and renaming the faces. -/
theorem SelfGluing.faceSplit_balancedHom (G : SelfGluing T₁ T) (w : Rˣ)
    {side' : Unit → Fin 3 → E'} (hs : Function.Injective (side' ()))
    (x : ChekhovFock.balanced (R := R) w T.side) :
    ChekhovFock.faceSplit w T₁.side hs (G.balancedHom w x : ChekhovFock R w T₁.side) =
      G.faceTensorEquiv R (ChekhovFock R w side')
        (ChekhovFock.faceSplit w T.side hs (x : ChekhovFock R w T.side)) := by
  rw [G.coe_balancedHom, G.faceSplit_chekhovFockHom]

end Surface.IdealTriangulation
