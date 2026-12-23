/-
The state sum over the faces of a triangulation has values in the image of the balanced
Chekhov–Fock algebra.
-/
import Canon.Lemmas.QuantumTrace.CornerArcExists
import Canon.Lemmas.QuantumTrace.FaceSplit
import Canon.Lemmas.QuantumTrace.TriangleStateDegree
import Canon.Lemmas.Skein.StateSum
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Surface.IdealRealization.Hausdorff
import Canon.Lemmas.Surface.ModelTriangle
import Canon.Skein.Splitting

/-!
# The state sum over the faces is balanced

Let a surface `S` carry an ideal triangulation `Δ` whose faces are read on one ideal triangle
`D` through their characteristic maps.  A stated tangle of `S` that is cut by the edges lifts
to families of stated tangles of `D`, one for each face.  This file shows that the state sums
of such a family on the sides of the faces match across every edge, and are balanced on every
face.  Hence, for a linear map from the stated skein algebra of the triangle to its
Chekhov–Fock algebra that sends the class of every stated tangle to a scalar multiple of the
monomial of its state sums, the tensor power over the faces, applied to the sum over the lifts,
is the image under the splitting map `Skein.ChekhovFock.faceSplit` of an element of the
balanced Chekhov–Fock algebra of `Δ` (Bonahon–Wong, *Quantum traces*, Lemma 25; Lê, *Triangular
decomposition of skein algebras*, Section 5.3).  When the cut map and the triangle map are
algebra maps, the second one on the opposite algebra, this gives the algebra map from the
opposite of the skein algebra of stated tangles of `S` to the balanced Chekhov–Fock algebra of
`Δ` whose splitting is the state sum.

## Main results

* `Surface.IdealTriangulation.IsFaceMapFamily.injOn_edgeSet`: a characteristic map is injective
  on every side of the triangle.
* `Skein.StatedTangle.IsFaceLift.stateSum_eq`: the state sums of a lift on two sides of faces
  that lie on the same edge are equal.
* `Skein.StatedTangle.stateSum_edgeSet_mem_balancedExponents`: the state sums of a stated tangle
  of a triangle on its three sides are balanced.
* `Skein.map_mem_map_faceSplit_balanced`: the state sum over the faces has values in the image
  of the balanced Chekhov–Fock algebra.
* `Skein.existsUnique_algHom_faceSplit_eq_map`: the algebra map into the balanced Chekhov–Fock
  algebra whose splitting is the state sum.
* `Skein.IsFaceTrace w o lam T`: the algebra map `T` is the face trace of the triangulation
  `lam`, the map whose splitting over the faces is the tensor power of the triangle trace applied
  to the triangular decomposition, the faces being read on the model triangle.
* `Skein.exists_isFaceTrace`, `Skein.IsFaceTrace.exists_faceSplit_eq`: the face trace exists,
  and it can be read through any presentation of the stated skein algebra of the model triangle
  by the corner arcs.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set

noncomputable section

universe u v t

namespace Surface.IdealTriangulation.IsFaceMapFamily

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {D : Type*} [TopologicalSpace D]
  {T : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)} {χ : F → D → S}

/-- The characteristic map of a face is injective on every side of the triangle. -/
theorem injOn_edgeSet (h : T.IsFaceMapFamily τ χ) (f : F) (k : Fin 3) :
    InjOn (χ f) (τ.edgeSet (τ.side () k)) := by
  rintro _ ⟨_, l, x, hl, hx, rfl⟩ _ ⟨_, l', x', hl', hx', rfl⟩ hxx
  obtain rfl := side_unit_injective τ hl
  obtain rfl := side_unit_injective τ hl'
  rw [h f x, h f x'] at hxx
  rcases T.faceMap_eq_faceMap_iff.1 hxx with ⟨-, rfl⟩ | ⟨i, i', hne, -, hi, hi', -, -⟩
  · rfl
  · have hii : i = i' := (side_unique x.2 hi hx).trans (side_unique x'.2 hi' hx').symm
    exact absurd (by rw [hii]) hne

end Surface.IdealTriangulation.IsFaceMapFamily

namespace Skein

section Lifts

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  {F : Type v} {E : Type t} {Δ : Surface.IdealTriangulation S F E}
  {τ : Surface.IdealTriangulation D Unit (Fin 3)} {χ : F → D → S}

/-- **The state sums of a lift match across the edges.**  Let the stated tangles `T₀ f` of the
triangle, one for each face of a triangulation, form a lift of a stated tangle of the surface
along the characteristic maps of the faces.  If the side `i` of the face `f` and the side `j` of
the face `g` lie on the same edge, then the state sum of `T₀ f` on the side `i` of the triangle
is the state sum of `T₀ g` on its side `j`: the ends of the two tangles there are the points
where the tangle of the surface crosses the edge, and glued ends have the same state. -/
theorem StatedTangle.IsFaceLift.stateSum_eq (hχ : Δ.IsFaceMapFamily τ χ)
    {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
    {T₀ : F → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ} (h : StatedTangle.IsFaceLift χ T T₀)
    {f g : F} {i j : Fin 3} (hij : Δ.side f i = Δ.side g j) :
    (T₀ f).stateSum (τ.edgeSet (τ.side () i)) = (T₀ g).stateSum (τ.edgeSet (τ.side () j)) := by
  have key : ∀ (f : F) (i : Fin 3), Prod.map (χ f) (id : ℝ → ℝ) ''
      {p | p ∈ (T₀ f).1.1 ∧ p.1 ∈ τ.edgeSet (τ.side () i)} =
        {y | y ∈ T.1.1 ∧ y.1 ∈ Δ.edgeSet (Δ.side f i)} := by
    intro f i
    ext y
    constructor
    · rintro ⟨p, ⟨hp, hpi⟩, rfl⟩
      rw [h.1 f] at hp
      exact ⟨hp, hχ.image_edgeSet f i ▸ mem_image_of_mem _ hpi⟩
    · rintro ⟨hy, hyi⟩
      rw [← hχ.image_edgeSet f i] at hyi
      obtain ⟨x, hx, hxy⟩ := hyi
      refine ⟨(x, y.2), ⟨?_, hx⟩, Prod.ext hxy rfl⟩
      rw [h.1 f]
      change (χ f x, y.2) ∈ T.1.1
      rw [hxy]
      exact hy
  refine StatedTangle.stateSum_eq_of_image_eq (T₀ f) (T₀ g)
    (Surface.IdealTriangulation.edgeSet_subset_boundary
      (Surface.IdealTriangulation.isBoundaryEdge_unit τ _))
    (Surface.IdealTriangulation.edgeSet_subset_boundary
      (Surface.IdealTriangulation.isBoundaryEdge_unit τ _))
    (hχ.injOn_edgeSet f i) (hχ.injOn_edgeSet g j) ?_ ?_
  · rw [key f i, key g j, hij]
  · intro l p q _ _ hpq h2 hp
    exact (h.2.2 f g l p q hpq h2).1 hp

omit [T2Space S] in
/-- **The state sums of a stated tangle of a triangle are balanced**: the sums of its states
on the three sides add up to an even number, the sum of the states of all its ends. -/
theorem StatedTangle.stateSum_edgeSet_mem_balancedExponents
    (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ) :
    (fun e => T.stateSum (τ.edgeSet e)) ∈ Surface.balancedExponents τ.side := by
  intro f
  have hinj := Surface.IdealTriangulation.side_unit_injective τ
  have h01 : Disjoint (τ.edgeSet (τ.side f 0)) (τ.edgeSet (τ.side f 1)) :=
    τ.edgeSet_disjoint fun h => absurd (hinj h) (by decide)
  have h02 : Disjoint (τ.edgeSet (τ.side f 0)) (τ.edgeSet (τ.side f 2)) :=
    τ.edgeSet_disjoint fun h => absurd (hinj h) (by decide)
  have h12 : Disjoint (τ.edgeSet (τ.side f 1)) (τ.edgeSet (τ.side f 2)) :=
    τ.edgeSet_disjoint fun h => absurd (hinj h) (by decide)
  change Even (T.stateSum (τ.edgeSet (τ.side f 0)) + T.stateSum (τ.edgeSet (τ.side f 1)) +
    T.stateSum (τ.edgeSet (τ.side f 2)))
  rw [← T.stateSum_union h01, ← T.stateSum_union (h02.union_left h12)]
  refine T.even_stateSum fun d hd => ?_
  obtain ⟨k, x, hx, rfl⟩ := (Surface.IdealTriangulation.mem_boundary_unit_iff τ).1 hd
  have hmem := τ.faceMap_mem_edgeSet (f := ()) hx
  fin_cases k
  · exact Or.inl (Or.inl hmem)
  · exact Or.inl (Or.inr hmem)
  · exact Or.inr hmem

end Lifts

/-! ### The state sum over the faces -/

section StateSum

variable {R : Type*} [CommRing R] {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  (o' : Manifold.Orientation (𝓡∂ 2) D) (τ : Surface.IdealTriangulation D Unit (Fin 3))
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] (o : Manifold.Orientation (𝓡∂ 2) S)
  {F : Type v} {E : Type t} [Fintype F] (Δ : Surface.IdealTriangulation S F E)
  {χ : F → D → S} (w r : Rˣ)

omit [IsManifold (𝓡∂ 2) ∞ S] in
variable {o' τ Δ} in
/-- **Every term of the state sum is balanced.**  Let a linear map `φ` from the stated skein
algebra of the triangle to its Chekhov–Fock algebra send the class of every stated tangle to a
scalar multiple of the monomial of its state sums on the three sides.  For a lift of a stated
tangle of the surface to the faces, the tensor product over the faces of the images under `φ`
of the classes of the pieces is the image under the splitting map of an element of the balanced
Chekhov–Fock algebra of the triangulation. -/
theorem map_tprod_mk_mem_map_faceSplit_balanced (hχ : Δ.IsFaceMapFamily τ χ)
    (φ : StatedSkein o' R r →ₗ[R] ChekhovFock R w τ.side)
    (hφ : ∀ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ, ∃ c : R,
      φ (StatedSkein.mk o' R r T) =
        c • ChekhovFock.monomial w τ.side fun e => T.stateSum (τ.edgeSet e))
    {T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ}
    {T₀ : F → StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ}
    (h : StatedTangle.IsFaceLift χ T T₀) :
    PiTensorProduct.map (fun _ : F => φ)
        (PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f)) ∈
      Submodule.map (ChekhovFock.faceSplit (R := R) w Δ.side
          (Surface.IdealTriangulation.side_unit_injective τ)).toLinearMap
        (Subalgebra.toSubmodule (ChekhovFock.balanced w Δ.side)) := by
  have hinj := Surface.IdealTriangulation.side_unit_injective τ
  have hbij : Function.Bijective (τ.side ()) := ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  choose c hc using hφ
  rw [PiTensorProduct.map_tprod]
  simp only [hc]
  rw [MultilinearMap.map_smul_univ]
  refine Submodule.smul_mem _ _ (ChekhovFock.tprod_monomial_mem_map_faceSplit_balanced w Δ.side
    hbij (fun f e => (T₀ f).stateSum (τ.edgeSet e)) (fun f g i j hij => h.stateSum_eq hχ hij)
    fun f => StatedTangle.stateSum_edgeSet_mem_balancedExponents τ (T₀ f))

variable {o' τ Δ} in
/-- **The state sum over the faces has values in the image of the balanced Chekhov–Fock
algebra** (Bonahon–Wong, Lemma 25).  Let a linear map `ρ` from the stated skein algebra of the
surface to the tensor power over the faces of that of the triangle be the sum over the lifts on
the classes of a set of stated tangles that spans, and let a linear map `φ` from the stated
skein algebra of the triangle to its Chekhov–Fock algebra send the class of every stated tangle
to a scalar multiple of the monomial of its state sums on the three sides.  Then the tensor
power of `φ` sends every value of `ρ` into the image under the splitting map of the balanced
Chekhov–Fock algebra of the triangulation. -/
theorem map_mem_map_faceSplit_balanced (hχ : Δ.IsFaceMapFamily τ χ)
    (ρ : StatedSkein o R r →ₗ[R] ⨂[R] _ : F, StatedSkein o' R r)
    (𝒯 : Set (StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ))
    (hspan : Submodule.span R (StatedSkein.mk o R r '' 𝒯) = ⊤)
    (hρ : ∀ T ∈ 𝒯, ρ (StatedSkein.mk o R r T) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
        PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f))
    (φ : StatedSkein o' R r →ₗ[R] ChekhovFock R w τ.side)
    (hφ : ∀ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ, ∃ c : R,
      φ (StatedSkein.mk o' R r T) =
        c • ChekhovFock.monomial w τ.side fun e => T.stateSum (τ.edgeSet e))
    (x : StatedSkein o R r) :
    PiTensorProduct.map (fun _ : F => φ) (ρ x) ∈
      Submodule.map (ChekhovFock.faceSplit (R := R) w Δ.side
          (Surface.IdealTriangulation.side_unit_injective τ)).toLinearMap
        (Subalgebra.toSubmodule (ChekhovFock.balanced w Δ.side)) := by
  set N : Submodule R (⨂[R] _ : F, StatedSkein o' R r) :=
    Submodule.comap (PiTensorProduct.map fun _ : F => φ)
      (Submodule.map (ChekhovFock.faceSplit (R := R) w Δ.side
          (Surface.IdealTriangulation.side_unit_injective τ)).toLinearMap
        (Subalgebra.toSubmodule (ChekhovFock.balanced w Δ.side))) with hN
  change ρ x ∈ N
  have hx : x ∈ Submodule.span R (StatedSkein.mk o R r '' 𝒯) := by
    rw [hspan]
    trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, hT, rfl⟩ := hy
    rw [hρ T hT]
    exact finsum_mem_induction (· ∈ N) N.zero_mem (fun _ _ => N.add_mem) fun T₀ hT₀ =>
      map_tprod_mk_mem_map_faceSplit_balanced w r hχ φ hφ hT₀
  | zero =>
    rw [map_zero]
    exact N.zero_mem
  | add y z _ _ hy hz =>
    rw [map_add]
    exact N.add_mem hy hz
  | smul a y _ hy =>
    rw [map_smul]
    exact N.smul_mem a hy

/-- The tensor power, over a family of indices, of a linear map of algebras that reverses
products reverses products. -/
theorem _root_.PiTensorProduct.map_mul_of_forall_map_mul_eq {ι : Type*} {A B : Type*}
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (φ : A →ₗ[R] B)
    (hφ : ∀ x y, φ (x * y) = φ y * φ x) (x y : ⨂[R] _ : ι, A) :
    PiTensorProduct.map (fun _ : ι => φ) (x * y) =
      PiTensorProduct.map (fun _ : ι => φ) y * PiTensorProduct.map (fun _ : ι => φ) x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod a f =>
    induction y using PiTensorProduct.induction_on with
    | smul_tprod b g =>
      rw [PiTensorProduct.smul_tprod_mul_smul_tprod, map_smul, map_smul, map_smul,
        PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
        PiTensorProduct.smul_tprod_mul_smul_tprod, mul_comm b a]
      congr 2
      funext i
      exact hφ (f i) (g i)
    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, add_mul]
  | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, mul_add]

variable {o' τ Δ} in
/-- **The algebra map whose splitting is the state sum over the faces.**  Let `ρ` be an algebra
map from the stated skein algebra of the surface to the tensor power over the faces of that of
the triangle which, on the classes of a set of stated tangles that spans, is the sum over the
lifts; and let `φ` be an algebra map from the opposite of the stated skein algebra of the
triangle to its balanced Chekhov–Fock algebra which sends the class of every stated tangle to a
scalar multiple of the monomial of its state sums on the three sides.  Then there is exactly
one algebra map `Tr` from the opposite of the skein algebra of stated tangles of the surface to
the balanced Chekhov–Fock algebra of the triangulation such that, for every stated tangle `K`,
the splitting of `Tr [K]` over the faces is the tensor power of `φ` applied to `ρ [K]`. -/
theorem existsUnique_algHom_faceSplit_eq_map (hχ : Δ.IsFaceMapFamily τ χ)
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r)
    (𝒯 : Set (StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ))
    (hspan : Submodule.span R (StatedSkein.mk o R r '' 𝒯) = ⊤)
    (hρ : ∀ T ∈ 𝒯, ρ (StatedSkein.mk o R r T) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
        PiTensorProduct.tprod R fun f => StatedSkein.mk o' R r (T₀ f))
    (φ : (StatedSkein o' R r)ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w τ.side)
    (hφ : ∀ T : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary D) ℤˣ, ∃ c : R,
      (φ (op (StatedSkein.mk o' R r T)) : ChekhovFock R w τ.side) =
        c • ChekhovFock.monomial w τ.side fun e => T.stateSum (τ.edgeSet e)) :
    ∃! Tr : (CoarseStatedSkein o R (r ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w Δ.side,
      ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
        ChekhovFock.faceSplit w Δ.side (Surface.IdealTriangulation.side_unit_injective τ)
            (Tr (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w Δ.side) =
          PiTensorProduct.map (fun _ : F => (Subalgebra.val _).toLinearMap ∘ₗ
            φ.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) (ρ (StatedSkein.mk o R r K)) := by
  set φ' : StatedSkein o' R r →ₗ[R] ChekhovFock R w τ.side :=
    (Subalgebra.val _).toLinearMap ∘ₗ φ.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap with hφ'
  have hφ'apply : ∀ x, φ' x = (φ (op x) : ChekhovFock R w τ.side) := fun _ => rfl
  have hφ'mul : ∀ x y, φ' (x * y) = φ' y * φ' x := fun x y => by
    rw [hφ'apply, hφ'apply, hφ'apply, op_mul, map_mul]
    rfl
  have hφ'one : φ' 1 = 1 := by
    rw [hφ'apply, op_one, map_one]
    rfl
  have hM1 : PiTensorProduct.map (fun _ : F => φ') (1 : ⨂[R] _ : F, StatedSkein o' R r) = 1 := by
    rw [PiTensorProduct.one_def, PiTensorProduct.map_tprod]
    simp only [Pi.one_apply, hφ'one]
    rfl
  -- the state sum as an algebra map on the opposite of the skein algebra of stated tangles
  let L : (CoarseStatedSkein o R (r ^ 2))ᵐᵒᵖ →ₗ[R] ⨂[R] _ : F, ChekhovFock R w τ.side :=
    PiTensorProduct.map (fun _ : F => φ') ∘ₗ ρ.toLinearMap ∘ₗ StatedSkein.ofTangleSkein o R r ∘ₗ
      (opLinearEquiv R).symm.toLinearMap
  have hL : ∀ a, L a = PiTensorProduct.map (fun _ : F => φ')
      (ρ (StatedSkein.ofTangleSkein o R r (unop a))) := fun _ => rfl
  have hL1 : L 1 = 1 := by
    have h1 : StatedSkein.ofTangleSkein o R r (unop (1 : (CoarseStatedSkein o R (r ^ 2))ᵐᵒᵖ)) =
        1 := rfl
    rw [hL, h1, map_one, hM1]
  have hLmul : ∀ a b, L (a * b) = L a * L b := fun a b => by
    rw [hL, hL, hL, unop_mul, StatedSkein.ofTangleSkein_mul, map_mul,
      PiTensorProduct.map_mul_of_forall_map_mul_eq φ' hφ'mul]
  obtain ⟨t, ht, huniq⟩ := ChekhovFock.existsUnique_algHom_faceSplit w Δ.side
    (Surface.IdealTriangulation.side_unit_injective τ) Δ.side_surjective
    (AlgHom.ofLinearMap L hL1 hLmul) fun a =>
      map_mem_map_faceSplit_balanced o w r hχ ρ.toLinearMap 𝒯 hspan hρ φ' hφ _
  refine ⟨t, fun K => ht (op (CoarseStatedSkein.mk o R _ K)), fun t' ht' => huniq t' fun a => ?_⟩
  have hext : ((ChekhovFock.faceSplit (R := R) w Δ.side
      (Surface.IdealTriangulation.side_unit_injective τ)).toLinearMap ∘ₗ
        (Subalgebra.val _).toLinearMap ∘ₗ t'.toLinearMap) ∘ₗ (opLinearEquiv R).toLinearMap =
      L ∘ₗ (opLinearEquiv R).toLinearMap :=
    TangleSkein.linearMap_ext o _ ℤˣ R (r ^ 2) fun K => ht' K
  exact LinearMap.congr_fun hext (unop a)

variable {o' τ Δ} in
/-- **The algebra map whose splitting is the state sum of the triangle traces.**  Let `ρ` be an
algebra map from the stated skein algebra of the surface to the tensor power over the faces of
that of the triangle which, on the classes of a set of stated tangles that spans, is the sum
over the lifts.  Let `ψ` be an isomorphism from Lê's presented algebra of the triangle onto its
stated skein algebra that sends the generator `(k, ε, ε')` to the class of every vertical arc
from the side `k + 1` to the side `k` with the states `ε`, `ε'`, such arcs being supposed to
exist.  Then there is exactly one algebra map `Tr` from the opposite of the skein algebra of
stated tangles of the surface to the balanced Chekhov–Fock algebra of the triangulation such
that, for every stated tangle `K`, the splitting of `Tr [K]` over the faces is the tensor power
of the triangle trace `Skein.TriangleAlgebra.cornerHom`, read through `ψ`, applied to
`ρ [K]`. -/
theorem existsUnique_algHom_faceSplit_eq_map_cornerHom [T2Space D]
    (hχ : Δ.IsFaceMapFamily τ χ)
    (ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹)
    (𝒯 : Set (StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ))
    (hspan : Submodule.span R (StatedSkein.mk o R w⁻¹ '' 𝒯) = ⊤)
    (hρ : ∀ T ∈ 𝒯, ρ (StatedSkein.mk o R w⁻¹ T) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ T,
        PiTensorProduct.tprod R fun f => StatedSkein.mk o' R w⁻¹ (T₀ f))
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o' R w⁻¹)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = StatedSkein.mk o' R w⁻¹ K)
    (hex : ∀ (k : Fin 3) (ε ε' : ℤˣ), ∃ (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' ∧ p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) ∧
        p₂.1 ∈ τ.edgeSet (τ.side () k)) :
    ∃! Tr : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w Δ.side,
      ∀ K : StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary S) ℤˣ,
        ChekhovFock.faceSplit w Δ.side (Surface.IdealTriangulation.side_unit_injective τ)
            (Tr (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w Δ.side) =
          PiTensorProduct.map (fun _ : F => (Subalgebra.val _).toLinearMap ∘ₗ
            ((TriangleAlgebra.cornerHom w τ.side ()
              (Surface.IdealTriangulation.side_unit_injective τ)).comp
                (AlgEquiv.op ψ.symm).toAlgHom).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
            (ρ (StatedSkein.mk o R w⁻¹ K)) :=
  existsUnique_algHom_faceSplit_eq_map o w w⁻¹ hχ ρ 𝒯 hspan hρ _ fun T =>
    StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc w
      (Surface.IdealTriangulation.side_unit_injective τ) ψ hψ hex T

end StateSum

/-! ## The face trace of a triangulated surface -/

section FaceTrace

open Surface

variable {R : Type*} [CommRing R] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {F : Type v} {E : Type t} [Fintype F]

/-- The isomorphism `ψ` from Lê's presented algebra of the triangle onto the stated skein
algebra of the model triangle is the *presentation by the corner arcs*: it sends the generator
`(k, ε, ε')` to the class of every stated tangle of the model triangle which is a vertical arc
from its side `k + 1`, with the state `ε`, to its side `k`, with the state `ε'`. -/
def IsCornerArcPresentation (r : Rˣ)
    (ψ : TriangleAlgebra R r ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r) : Prop :=
  ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) ModelTriangle.{u})
    (p₁ p₂ : ModelTriangle.{u} × ℝ), K.IsVerticalArc p₁ p₂ ε ε' →
    p₁.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (ModelTriangle.triangulation.{u}.side () (k + 1)) →
    p₂.1 ∈ ModelTriangle.triangulation.{u}.edgeSet (ModelTriangle.triangulation.{u}.side () k) →
    ψ (TriangleAlgebra.gen R r (k, ε, ε')) = StatedSkein.mk ModelTriangle.orientation R r K

/-- There is at most one presentation of the stated skein algebra of the model triangle by the
corner arcs: the corner arcs exist, so the images of the generators are prescribed. -/
theorem IsCornerArcPresentation.eq {r : Rˣ}
    {ψ ψ' : TriangleAlgebra R r ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R r}
    (h : IsCornerArcPresentation r ψ) (h' : IsCornerArcPresentation r ψ') : ψ = ψ' := by
  have hh : ψ.toAlgHom = ψ'.toAlgHom := TriangleAlgebra.algHom_ext fun g => by
    obtain ⟨k, ε, ε'⟩ := g
    obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ :=
      exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation.{u} k ε ε'
    exact (h k ε ε' K p₁ p₂ hK h₁ h₂).trans (h' k ε ε' K p₁ p₂ hK h₁ h₂).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hh x

variable (w : Rˣ)

/-- The *triangle trace* read through an isomorphism `ψ` from Lê's presented algebra of the
triangle onto the stated skein algebra of the model triangle: the linear map from that stated
skein algebra to the Chekhov–Fock algebra of the model triangle which is the inverse of `ψ`
followed by the triangle trace `Skein.TriangleAlgebra.cornerHom` of the presented algebra.  It
reverses products. -/
def triangleTrace (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹) :
    StatedSkein ModelTriangle.orientation.{u} R w⁻¹ →ₗ[R]
      ChekhovFock R w ModelTriangle.triangulation.{u}.side :=
  (Subalgebra.val _).toLinearMap ∘ₗ
    ((TriangleAlgebra.cornerHom w ModelTriangle.triangulation.{u}.side ()
      (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u})).comp
        (AlgEquiv.op ψ.symm).toAlgHom).toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap

variable (o : Manifold.Orientation (𝓡∂ 2) S) (lam : IdealTriangulation S F E)

/-- The algebra map `T`, from the opposite of the skein algebra of stated tangles of the surface
`S` to the balanced Chekhov–Fock algebra of the ideal triangulation `lam`, is the *face trace*
of `lam`: for every stated tangle `K` the splitting of `T [K]` over the faces
(`Skein.ChekhovFock.faceSplit`) is the tensor power of the triangle trace applied to the
triangular decomposition of the class of `K`.  Here the faces are read on the model triangle of
the universe of `S`; the triangular decomposition is an algebra map `ρ` from the stated skein
algebra of `S` to the tensor power over the faces of that of the model triangle
(`Skein.IsTriangularDecomposition`), and the triangle trace is read through the presentation
`ψ` of the stated skein algebra of the model triangle by the corner arcs
(`Skein.IsCornerArcPresentation`, `Skein.triangleTrace`). -/
def IsFaceTrace (T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R]
    ChekhovFock.balanced (R := R) w lam.side) : Prop :=
  ∃ (ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹)
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹),
    IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ ∧
    IsCornerArcPresentation w⁻¹ ψ ∧
    ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      ChekhovFock.faceSplit w lam.side
          (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u})
          (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        PiTensorProduct.map (fun _ : F => triangleTrace w ψ) (ρ (StatedSkein.mk o R w⁻¹ K))

variable {w o lam}

/-- **The face trace through a given presentation.**  A face trace of a triangulation is the
state sum of the triangle traces read through any presentation of the stated skein algebra of
the model triangle by the corner arcs, for some triangular decomposition. -/
theorem IsFaceTrace.exists_faceSplit_eq
    {T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side}
    (hT : IsFaceTrace w o lam T)
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ) :
    ∃ ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹,
      IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ ∧
      ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
        ChekhovFock.faceSplit w lam.side
            (IdealTriangulation.side_unit_injective ModelTriangle.triangulation.{u})
            (T (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
          PiTensorProduct.map (fun _ : F => triangleTrace w ψ) (ρ (StatedSkein.mk o R w⁻¹ K)) := by
  obtain ⟨ρ, ψ', hρ, hψ', h⟩ := hT
  obtain rfl := hψ.eq hψ'
  exact ⟨ρ, hρ, h⟩

/-- **The face trace exists.**  Let `ρ` be a triangular decomposition of the stated skein
algebra of the surface for the triangulation `lam`, with values in the tensor power of the
stated skein algebra of the model triangle, and let `χ` be the family of the characteristic maps
of the faces, read on the model triangle.  Suppose that every class of the stated skein algebra
of the surface is the class of a stated tangle at which `ρ` is the sum over the lifts along
`χ`, as it is for the tangles transverse to the edges, and that the stated skein algebra of the
model triangle has a presentation by the corner arcs.  Then `lam` has a face trace. -/
theorem exists_isFaceTrace {χ : F → ModelTriangle.{u} → S}
    (hχ : lam.IsFaceMapFamily ModelTriangle.triangulation.{u} χ)
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hρ : IsTriangularDecomposition lam ModelTriangle.triangulation.{u} ρ)
    (hrep : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S, ∃ K' : StatedSurfaceTangle (𝓡∂ 2) S,
      StatedSkein.mk o R w⁻¹ K' = StatedSkein.mk o R w⁻¹ K ∧
      ρ (StatedSkein.mk o R w⁻¹ K') = ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K',
        PiTensorProduct.tprod R fun f => StatedSkein.mk ModelTriangle.orientation R w⁻¹ (T₀ f))
    {ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein ModelTriangle.orientation.{u} R w⁻¹}
    (hψ : IsCornerArcPresentation w⁻¹ ψ) :
    ∃ T : (CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ChekhovFock.balanced (R := R) w lam.side,
      IsFaceTrace w o lam T := by
  have := lam.t2Space
  have := ModelTriangle.triangulation.{u}.t2Space
  have hspan : Submodule.span R (StatedSkein.mk o R w⁻¹ '' {K | ρ (StatedSkein.mk o R w⁻¹ K) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K, PiTensorProduct.tprod R fun f =>
        StatedSkein.mk ModelTriangle.orientation R w⁻¹ (T₀ f)}) = ⊤ := by
    rw [eq_top_iff, ← StatedSkein.span_range_mk]
    refine Submodule.span_mono ?_
    rintro _ ⟨K, rfl⟩
    obtain ⟨K', hK', hK'ρ⟩ := hrep K
    exact ⟨K', hK'ρ, hK'⟩
  obtain ⟨T, hT, -⟩ := existsUnique_algHom_faceSplit_eq_map_cornerHom o w hχ ρ _ hspan
    (fun K hK => hK) ψ hψ fun k ε ε' =>
      exists_isVerticalArc_mem_edgeSet ModelTriangle.isSmooth_triangulation k ε ε'
  exact ⟨T, ρ, ψ, hρ, hψ, hT⟩

end FaceTrace

end Skein
