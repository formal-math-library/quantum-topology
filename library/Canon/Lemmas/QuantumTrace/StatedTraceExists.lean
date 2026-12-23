/-
The quantum trace of the stated skein algebra of a triangulated surface exists and is unique.
-/
import Canon.QuantumTrace.ReducedTrace
import Canon.Lemmas.QuantumTrace.FaceCut
import Canon.Lemmas.QuantumTrace.GluingCut
import Canon.Lemmas.QuantumTrace.TriangleIso
import Canon.Lemmas.Skein.Cut.Theorem
import Canon.Lemmas.Surface.Cut.WallCut

/-!
# The quantum trace of the stated skein algebra exists and is unique

For a smooth ideal triangulation `lam` of an oriented surface `S`, with the faces read on a
smooth ideal triangle `(D, τ)`, the stated skein algebra of `S` has exactly one quantum trace
`Skein.IsStatedQuantumTrace`, a homomorphism from its opposite to the balanced Chekhov–Fock
algebra of `lam`.

* The triangular decomposition exists, by the cut theorem along the glued edges, and is unique,
  being prescribed on the stated tangles transverse to the edges, which represent every class.
* The quantum trace of the triangle exists and is unique: the stated skein algebra of the
  triangle is presented by its corner arcs (Lê), and the corner values satisfy the relations.
* The tensor power of the quantum trace of the triangle sends the image of the triangular
  decomposition into the image of the balanced Chekhov–Fock algebra of `lam` (Bonahon–Wong,
  Lemma 25), in which the balanced Chekhov–Fock algebra is embedded.

## Main statements

* `Skein.exists_isTriangularDecomposition_of_isSmooth`, `Skein.IsTriangularDecomposition.eq`:
  existence and uniqueness of the triangular decomposition.
* `Skein.IsStatedQuantumTrace.existsUnique_triangleValues`: the quantum trace of the triangle.
* `Skein.IsStatedQuantumTrace.map_val_faceHom`, `Skein.IsStatedQuantumTrace.faceHom_injective`:
  the embedding of the balanced Chekhov–Fock algebra in the tensor power over the faces, read in
  the tensor power of the Chekhov–Fock algebra of the triangle, is the splitting map.
* `Skein.existsUnique_isStatedQuantumTrace`: the quantum trace exists and is unique.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein

/-! ### The triangular decomposition -/

section Decomposition

variable {S D : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v} {E : Type t} [Fintype F]
  {lam : IdealTriangulation S F E} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The triangular decomposition exists.**  Every smooth ideal triangulation of an oriented
surface has a triangular decomposition of the stated skein algebra, with the faces read on any
smooth ideal triangle: the stated skein module is cut along the glued edge of every smooth
self-gluing by the cut theorem. -/
theorem exists_isTriangularDecomposition_of_isSmooth (R : Type*) [CommRing R] (r : Rˣ)
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsTriangularDecomposition lam τ ρ :=
  exists_isTriangularDecomposition
    (fun S₁ S _ _ _ _ _ _ o₁ o F₁ F E₁ E _ _ lam₁ lam _ h G hG hG' => by
      have := lam.t2Space
      have := lam.secondCountableTopology
      have := lam₁.t2Space
      obtain ⟨θ, hθ, -⟩ :=
        (G.isWallCut h hG hG').existsUnique_linearMap_finsum_lifts (R := R) (r := r)
      exact ⟨θ, fun K hK => G.apply_mk_eq_finsum_isSelfGluing hθ hK⟩) hτ h

omit [Fintype F] in
/-- **The triangular decomposition is unique.**  Two triangular decompositions of the stated
skein algebra for the same triangulation, read on the same triangle, are equal: every class is
the class of a stated tangle transverse to all the interior edges at once, on which both are
the sum over the lifts. -/
theorem IsTriangularDecomposition.eq {R : Type*} [CommRing R] {r : Rˣ}
    {ρ ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r}
    (hρ : IsTriangularDecomposition lam τ ρ) (hρ' : IsTriangularDecomposition lam τ ρ') :
    ρ = ρ' := by
  obtain ⟨h, -, χ, hχ, -, hsum⟩ := hρ
  obtain ⟨-, -, χ', hχ', -, hsum'⟩ := hρ'
  obtain rfl := hχ.eq hχ'
  refine StatedSkein.algHom_ext o R r fun K => ?_
  obtain ⟨K', hKK', hK'⟩ :=
    StatedTangle.exists_isotopicB_isJointlyVerticallyTransverse_interiorEdges h K
  have hK'' := (StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2 hK'
  rw [StatedSkein.mk_eq_of_isotopic hKK', hsum K' hK'', hsum' K' hK'']

end Decomposition

/-! ### The quantum trace of the triangle -/

section Triangle

variable {R : Type*} [CommRing R] (w : Rˣ) {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o' : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The triangle trace through a presentation has the corner values.**  Let `ψ` be an
isomorphism from Lê's presented algebra of the triangle onto the stated skein algebra of an
ideal triangle which sends the generator `(k, ε, ε')` to the class of every vertical arc from
the side `k + 1` to the side `k` with the states `ε`, `ε'`.  The triangle trace of the presented
algebra, read through `ψ`, takes the values of the quantum trace of the triangle on the arcs
around the corners. -/
theorem IsStatedQuantumTrace.triangleValues_cornerHom_comp
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o' R w⁻¹)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = StatedSkein.mk o' R w⁻¹ K) :
    IsStatedQuantumTrace.TriangleValues w τ fun K =>
      (((TriangleAlgebra.cornerHom w τ.side () (side_unit_injective τ)).comp
        (AlgEquiv.op ψ.symm).toAlgHom) (op (StatedSkein.mk o' R w⁻¹ K)) :
          ChekhovFock R w τ.side) := by
  intro K p₁ p₂ ε₁ ε₂ k hK h₁ h₂
  have h := hψ k ε₁ ε₂ K p₁ p₂ hK h₁ h₂
  change (TriangleAlgebra.cornerHom w τ.side () (side_unit_injective τ)
    (op (ψ.symm (StatedSkein.mk o' R w⁻¹ K))) : ChekhovFock R w τ.side) = _
  rw [← h, AlgEquiv.symm_apply_apply]
  exact TriangleAlgebra.cornerHom_op_gen w τ.side () (side_unit_injective τ) k ε₁ ε₂

variable {w} in
/-- **A homomorphism with the corner values is the triangle trace.**  For a smooth ideal
triangle, a homomorphism of algebras from the opposite of the stated skein algebra to the
balanced Chekhov–Fock algebra which takes the values of the quantum trace of the triangle on
the arcs around the corners is the triangle trace of Lê's presented algebra read through any
presentation by the corner arcs. -/
theorem IsStatedQuantumTrace.TriangleValues.eq_cornerHom_comp (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {trT : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (htrT : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (trT (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side))
    (ψ : TriangleAlgebra R w⁻¹ ≃ₐ[R] StatedSkein o' R w⁻¹)
    (hψ : ∀ (k : Fin 3) (ε ε' : ℤˣ) (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ ε ε' → p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) →
      p₂.1 ∈ τ.edgeSet (τ.side () k) →
      ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')) = StatedSkein.mk o' R w⁻¹ K) :
    trT = (TriangleAlgebra.cornerHom w τ.side () (side_unit_injective τ)).comp
      (AlgEquiv.op ψ.symm).toAlgHom := by
  have hinj := side_unit_injective τ
  have key : trT.comp (AlgEquiv.op ψ).toAlgHom = TriangleAlgebra.cornerHom w τ.side () hinj :=
    (TriangleAlgebra.existsUnique_algHom_cornerValue w τ.side () hinj).unique
      (fun k ε ε' => by
        obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ k ε ε'
        have h := hψ k ε ε' K p₁ p₂ hK h₁ h₂
        change (trT (op (ψ (TriangleAlgebra.gen R w⁻¹ (k, ε, ε')))) :
          ChekhovFock R w τ.side) = _
        rw [h]
        exact htrT K p₁ p₂ ε ε' k hK h₁ h₂)
      (TriangleAlgebra.cornerHom_op_gen w τ.side () hinj)
  rw [← key]
  refine AlgHom.ext fun x => ?_
  change trT x = trT (op (ψ (ψ.symm (unop x))))
  rw [AlgEquiv.apply_symm_apply, op_unop]

/-- **The quantum trace of the triangle exists and is unique.**  For a smooth ideal triangle
there is exactly one homomorphism of algebras from the opposite of its stated skein algebra at
`A^(1/2) = w⁻¹` to its balanced Chekhov–Fock algebra at `w` which takes the values of the
quantum trace of the triangle on the arcs around the corners: the stated skein algebra is
presented by these arcs, and the corner values satisfy the relations of the presentation. -/
theorem IsStatedQuantumTrace.existsUnique_triangleValues (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    ∃! trT : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side),
      IsStatedQuantumTrace.TriangleValues w τ
        fun K => (trT (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side) := by
  obtain ⟨ψ, hψ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o' τ hτ ()
    (side_unit_injective τ) R w⁻¹
  exact ⟨_, IsStatedQuantumTrace.triangleValues_cornerHom_comp w ψ hψ,
    fun trT' h' => h'.eq_cornerHom_comp hτ ψ hψ⟩

variable {w} in
/-- **The quantum trace of the triangle sends a stated tangle to a monomial** (Bonahon–Wong,
Lemma 25, for one triangle).  For a smooth ideal triangle, a homomorphism with the values of
the quantum trace of the triangle on the arcs around the corners sends the class of every
stated tangle to a scalar multiple of the Weyl ordered monomial whose exponent on every edge is
the sum of the states of the tangle on that edge. -/
theorem IsStatedQuantumTrace.TriangleValues.exists_smul_monomial (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {trT : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (htrT : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (trT (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side))
    (T : StatedSurfaceTangle (𝓡∂ 2) D) :
    ∃ c : R, (trT (op (StatedSkein.mk o' R w⁻¹ T)) : ChekhovFock R w τ.side) =
      c • ChekhovFock.monomial w τ.side fun e => T.stateSum (τ.edgeSet e) := by
  have := τ.t2Space
  obtain ⟨ψ, hψ⟩ := StatedSkein.exists_algEquiv_triangleAlgebra o' τ hτ ()
    (side_unit_injective τ) R w⁻¹
  rw [htrT.eq_cornerHom_comp hτ ψ hψ]
  exact StatedSkein.exists_cornerHom_op_symm_mk_of_isVerticalArc w (side_unit_injective τ) ψ hψ
    (fun k ε ε' => exists_isVerticalArc_mem_edgeSet hτ k ε ε') T

end Triangle

/-! ### The embedding of the balanced Chekhov–Fock algebra in the tensor power -/

section FaceHom

variable {R : Type*} [CommRing R] (w : Rˣ) {S D : Type*} [TopologicalSpace S]
  [TopologicalSpace D] {F E : Type*} [Fintype F] (lam : IdealTriangulation S F E)
  (τ : IdealTriangulation D Unit (Fin 3))

/-- `Skein.IsStatedQuantumTrace.faceHom` sends the Weyl ordered monomial with balanced exponent
`k` to the tensor product, over the faces, of the Weyl ordered monomials whose exponents are the
weights of `k` on the faces. -/
theorem IsStatedQuantumTrace.faceHom_monomial {k : E → ℤ} (hk : k ∈ balancedExponents lam.side) :
    IsStatedQuantumTrace.faceHom w lam τ
        ⟨ChekhovFock.monomial w lam.side k, ChekhovFock.monomial_mem_balanced w lam.side hk⟩ =
      PiTensorProduct.tprod R fun f =>
        (⟨ChekhovFock.monomial w τ.side (IsStatedQuantumTrace.faceWeight lam τ f ⟨k, hk⟩ :
            Fin 3 → ℤ),
          ChekhovFock.monomial_mem_balanced w τ.side
            (IsStatedQuantumTrace.faceWeight lam τ f ⟨k, hk⟩).2⟩ :
          ChekhovFock.balanced (R := R) w τ.side) := by
  have h : (⟨ChekhovFock.monomial w lam.side k,
      ChekhovFock.monomial_mem_balanced w lam.side hk⟩ :
        ChekhovFock.balanced (R := R) w lam.side) =
      QuantumTorus.latticeEquiv w (edgeForm lam.side) (balancedExponents lam.side)
        (QuantumTorus.e w _ ⟨k, hk⟩) := (latticeEquiv_e w lam.side ⟨k, hk⟩).symm
  rw [h]
  change QuantumTorus.lift _ _ _
    ((QuantumTorus.latticeEquiv w _ _).symm (QuantumTorus.latticeEquiv w _ _ _)) = _
  rw [AlgEquiv.symm_apply_apply, QuantumTorus.lift_e]

/-- **The embedding is the splitting map.**  Read in the tensor power of the Chekhov–Fock
algebra of the triangle, the image of an element of the balanced Chekhov–Fock algebra of the
triangulation under `Skein.IsStatedQuantumTrace.faceHom` is its image under the splitting map
`Skein.ChekhovFock.faceSplit`. -/
theorem IsStatedQuantumTrace.map_val_faceHom (x : ChekhovFock.balanced (R := R) w lam.side) :
    PiTensorProduct.map (fun _ : F => (ChekhovFock.balanced (R := R) w τ.side).val.toLinearMap)
        (IsStatedQuantumTrace.faceHom w lam τ x) =
      ChekhovFock.faceSplit w lam.side (side_unit_injective τ) (x : ChekhovFock R w lam.side) := by
  have key : ∀ y : ChekhovFock R w lam.side,
      y ∈ Submodule.span R (ChekhovFock.monomial (R := R) w lam.side ''
        (balancedExponents lam.side : Set (E → ℤ))) →
      ∀ hy : y ∈ ChekhovFock.balanced (R := R) w lam.side,
        PiTensorProduct.map
            (fun _ : F => (ChekhovFock.balanced (R := R) w τ.side).val.toLinearMap)
            (IsStatedQuantumTrace.faceHom w lam τ ⟨y, hy⟩) =
          ChekhovFock.faceSplit w lam.side (side_unit_injective τ) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      intro _
      rw [IsStatedQuantumTrace.faceHom_monomial w lam τ hk, PiTensorProduct.map_tprod,
        ChekhovFock.faceSplit_monomial]
      rfl
    | zero =>
      intro hy
      have h0 : (⟨0, hy⟩ : ChekhovFock.balanced (R := R) w lam.side) = 0 := rfl
      rw [h0, map_zero, map_zero, map_zero]
    | add y z hy hz ihy ihz =>
      intro hyz
      have hy' := (ChekhovFock.mem_balanced_iff w lam.side).2 hy
      have hz' := (ChekhovFock.mem_balanced_iff w lam.side).2 hz
      have hadd : (⟨y + z, hyz⟩ : ChekhovFock.balanced (R := R) w lam.side) =
          ⟨y, hy'⟩ + ⟨z, hz'⟩ := rfl
      rw [hadd, map_add, map_add, map_add, ihy hy', ihz hz']
    | smul c y hy ih =>
      intro hcy
      have hy' := (ChekhovFock.mem_balanced_iff w lam.side).2 hy
      have hsmul : (⟨c • y, hcy⟩ : ChekhovFock.balanced (R := R) w lam.side) =
          c • ⟨y, hy'⟩ := rfl
      rw [hsmul, map_smul, map_smul, map_smul, ih hy']
  exact key x ((ChekhovFock.mem_balanced_iff w lam.side).1 x.2) x.2

/-- **The embedding is injective**: the balanced Chekhov–Fock algebra of the triangulation is a
subalgebra of the tensor power, over the faces, of that of the triangle. -/
theorem IsStatedQuantumTrace.faceHom_injective :
    Function.Injective (IsStatedQuantumTrace.faceHom (R := R) w lam τ) := fun x y hxy =>
  Subtype.ext (ChekhovFock.faceSplit_injective w lam.side (side_unit_injective τ)
    lam.side_surjective (by
      rw [← IsStatedQuantumTrace.map_val_faceHom, ← IsStatedQuantumTrace.map_val_faceHom, hxy]))

end FaceHom

/-! ### The balanced Chekhov–Fock algebra is a direct summand -/

section Summand

variable {R : Type*} [CommRing R] {F E : Type*} [Fintype F]

/-- The balanced Chekhov–Fock algebra is a direct summand of the Chekhov–Fock algebra: there is
a linear map from the Chekhov–Fock algebra to its balanced subalgebra which is the identity on
the subalgebra, the projection that forgets the monomials with unbalanced exponents. -/
theorem ChekhovFock.exists_linearMap_balanced (w : Rˣ) (side : F → Fin 3 → E) :
    ∃ p : ChekhovFock R w side →ₗ[R] ChekhovFock.balanced (R := R) w side,
      ∀ x : ChekhovFock.balanced (R := R) w side, p x = x := by
  classical
  let b : Module.Basis (E → ℤ) R (ChekhovFock R w side) := QuantumTorus.basis w (edgeForm side)
  let g : (E → ℤ) → ChekhovFock.balanced (R := R) w side := fun k =>
    if hk : k ∈ balancedExponents side then
      ⟨ChekhovFock.monomial w side k, ChekhovFock.monomial_mem_balanced w side hk⟩
    else 0
  have hb : ∀ k, b k = ChekhovFock.monomial w side k := fun k =>
    (QuantumTorus.basis_apply k).trans (ChekhovFock.monomial_eq_e w side k).symm
  have key : ∀ y : ChekhovFock R w side,
      y ∈ Submodule.span R (ChekhovFock.monomial (R := R) w side ''
        (balancedExponents side : Set (E → ℤ))) →
      ∀ hy : y ∈ ChekhovFock.balanced (R := R) w side, b.constr R g y = ⟨y, hy⟩ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      intro _
      have hg : b.constr R g (ChekhovFock.monomial w side k) = g k := by
        rw [← hb k, Module.Basis.constr_basis]
      rw [hg]
      exact dif_pos hk
    | zero =>
      intro _
      rw [map_zero]
      rfl
    | add y z hy hz ihy ihz =>
      intro _
      rw [map_add, ihy ((ChekhovFock.mem_balanced_iff w side).2 hy),
        ihz ((ChekhovFock.mem_balanced_iff w side).2 hz)]
      rfl
    | smul c y hy ih =>
      intro _
      rw [map_smul, ih ((ChekhovFock.mem_balanced_iff w side).2 hy)]
      rfl
  exact ⟨b.constr R g, fun x => key x ((ChekhovFock.mem_balanced_iff w side).1 x.2) x.2⟩

/-- The tensor power of the inclusion of the balanced Chekhov–Fock algebra in the Chekhov–Fock
algebra is injective: the subalgebra is a direct summand. -/
theorem ChekhovFock.piTensorProduct_map_val_injective (w : Rˣ) (side : F → Fin 3 → E)
    (ι : Type*) :
    Function.Injective (PiTensorProduct.map
      fun _ : ι => (ChekhovFock.balanced (R := R) w side).val.toLinearMap) := by
  obtain ⟨p, hp⟩ := ChekhovFock.exists_linearMap_balanced (R := R) w side
  refine Function.LeftInverse.injective (g := PiTensorProduct.map fun _ : ι => p) fun y => ?_
  rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have h : (fun _ : ι => p ∘ₗ (ChekhovFock.balanced (R := R) w side).val.toLinearMap) =
      fun _ : ι => LinearMap.id := funext fun _ => LinearMap.ext hp
  rw [h, PiTensorProduct.map_id]
  rfl

end Summand

/-! ### The quantum trace -/

section Trace

variable {R : Type*} [CommRing R] (w : Rˣ) {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v}
  {E : Type t} [Fintype F] {lam : IdealTriangulation S F E}
  {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The quantum trace of the stated skein algebra exists and is unique.**  Let `lam` be a
smooth ideal triangulation of the oriented surface `S`, its faces being read on a smooth ideal
triangle `(D, τ)`.  There is exactly one quantum trace `Skein.IsStatedQuantumTrace` of
`(S, lam)`: a homomorphism from the opposite of the stated skein algebra of `S` at
`A^(1/2) = w⁻¹` to the balanced Chekhov–Fock algebra of `lam` at `w` which the triangular
decomposition and the embedding of the balanced Chekhov–Fock algebra in the tensor power over
the faces carry to the tensor power of the quantum trace of the triangle. -/
theorem existsUnique_isStatedQuantumTrace (hτ : τ.IsSmooth (𝓡∂ 2) o')
    (h : lam.IsSmooth (𝓡∂ 2) o) :
    ∃! TrS : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side),
      IsStatedQuantumTrace w o' lam τ TrS := by
  have := lam.t2Space
  have hinj := side_unit_injective τ
  obtain ⟨ρ, hρ⟩ := exists_isTriangularDecomposition_of_isSmooth (F := F) R w⁻¹ hτ h
  obtain ⟨trT, htrT, htrT'⟩ :=
    IsStatedQuantumTrace.existsUnique_triangleValues (R := R) w hτ
  obtain ⟨χ, hχ⟩ := exists_isFaceMapFamily lam τ
  set φ' : StatedSkein o' R w⁻¹ →ₗ[R] ChekhovFock R w τ.side :=
    (Subalgebra.val _).toLinearMap ∘ₗ trT.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap with hφ'
  have hφ'apply : ∀ x, φ' x = (trT (op x) : ChekhovFock R w τ.side) := fun _ => rfl
  have hφ'mul : ∀ x y, φ' (x * y) = φ' y * φ' x := fun x y => by
    rw [hφ'apply, hφ'apply, hφ'apply, op_mul, map_mul]
    rfl
  have hφ'one : φ' 1 = 1 := by
    rw [hφ'apply, op_one, map_one]
    rfl
  have hM1 : PiTensorProduct.map (fun _ : F => φ') (1 : ⨂[R] _ : F, StatedSkein o' R w⁻¹) = 1 := by
    rw [PiTensorProduct.one_def, PiTensorProduct.map_tprod]
    simp only [Pi.one_apply, hφ'one]
    rfl
  -- the tensor power of the triangle trace after the triangular decomposition
  let L : (StatedSkein o R w⁻¹)ᵐᵒᵖ →ₗ[R] ⨂[R] _ : F, ChekhovFock R w τ.side :=
    PiTensorProduct.map (fun _ : F => φ') ∘ₗ ρ.toLinearMap ∘ₗ (opLinearEquiv R).symm.toLinearMap
  have hL : ∀ a, L a = PiTensorProduct.map (fun _ : F => φ') (ρ (unop a)) := fun _ => rfl
  have hL1 : L 1 = 1 := by rw [hL, unop_one, map_one, hM1]
  have hLmul : ∀ a b, L (a * b) = L a * L b := fun a b => by
    rw [hL, hL, hL, unop_mul, map_mul, PiTensorProduct.map_mul_of_forall_map_mul_eq φ' hφ'mul]
  have hspan : Submodule.span R (StatedSkein.mk o R w⁻¹ '' {K | ρ (StatedSkein.mk o R w⁻¹ K) =
      ∑ᶠ T₀ ∈ IsTriangularDecomposition.lifts χ K, PiTensorProduct.tprod R fun f =>
        StatedSkein.mk o' R w⁻¹ (T₀ f)}) = ⊤ := by
    rw [eq_top_iff, ← StatedSkein.span_range_mk]
    refine Submodule.span_mono ?_
    rintro _ ⟨K, rfl⟩
    obtain ⟨K', hK', hK'ρ⟩ := hρ.exists_mk_eq_finsum_lifts hχ K
    exact ⟨K', hK'ρ, hK'⟩
  obtain ⟨t, ht, -⟩ := ChekhovFock.existsUnique_algHom_faceSplit w lam.side hinj
    lam.side_surjective (AlgHom.ofLinearMap L hL1 hLmul) fun a =>
      map_mem_map_faceSplit_balanced o w w⁻¹ hχ ρ.toLinearMap _ hspan (fun K hK => hK) φ'
        (fun T => htrT.exists_smul_monomial hτ T) _
  have hsq : ∀ x : StatedSkein o R w⁻¹, IsStatedQuantumTrace.faceHom w lam τ (t (op x)) =
      PiTensorProduct.map (fun _ => trT.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) (ρ x) := by
    intro x
    apply ChekhovFock.piTensorProduct_map_val_injective (R := R) w τ.side F
    rw [IsStatedQuantumTrace.map_val_faceHom, ht (op x), ← LinearMap.comp_apply,
      ← PiTensorProduct.map_comp]
    rfl
  refine ⟨t, ⟨ρ, trT, hρ, htrT, hsq⟩, fun TrS' hTrS' => ?_⟩
  obtain ⟨ρ', trT', hρ', hval', hsq'⟩ := hTrS'
  obtain rfl := hρ.eq hρ'
  obtain rfl := htrT' trT' hval'
  refine AlgHom.ext fun a => IsStatedQuantumTrace.faceHom_injective w lam τ ?_
  exact (hsq' (unop a)).trans (hsq (unop a)).symm

end Trace

/-! ### One triangle read on itself -/

section Self

variable {R : Type*} [CommRing R]

/-- For a triangle read on itself, the weight on the face is the weight. -/
theorem IsStatedQuantumTrace.faceWeight_self {D : Type*} [TopologicalSpace D]
    (τ : IdealTriangulation D Unit (Fin 3)) (k : balancedExponents τ.side) :
    IsStatedQuantumTrace.faceWeight τ τ () k = k := by
  refine Subtype.ext (funext fun e => ?_)
  obtain ⟨_, i, rfl⟩ := τ.side_surjective e
  exact congrArg (fun j => (k : Fin 3 → ℤ) (τ.side () j))
    (Function.leftInverse_invFun (side_unit_injective τ) i)

/-- **One triangle.**  For a triangle read on itself nothing is cut, and
`Skein.IsStatedQuantumTrace.faceHom` is the identification of the balanced Chekhov–Fock algebra
with its one-fold tensor power. -/
theorem IsStatedQuantumTrace.faceHom_self (w : Rˣ) {D : Type*} [TopologicalSpace D]
    (τ : IdealTriangulation D Unit (Fin 3)) (x : ChekhovFock.balanced (R := R) w τ.side) :
    IsStatedQuantumTrace.faceHom w τ τ x = PiTensorProduct.tprod R fun _ => x := by
  let L : ChekhovFock.balanced (R := R) w τ.side ≃ₗ[R]
      ⨂[R] _ : Unit, ChekhovFock.balanced (R := R) w τ.side :=
    (PiTensorProduct.subsingletonEquiv (R := R)
      (s := fun _ : Unit => ↥(ChekhovFock.balanced (R := R) w τ.side)) ()).symm
  have hL : ∀ x, L x = PiTensorProduct.tprod R fun _ : Unit => x :=
    fun x => PiTensorProduct.subsingletonEquiv_symm_apply' () x
  have key : ∀ y : ChekhovFock R w τ.side,
      y ∈ Submodule.span R (ChekhovFock.monomial (R := R) w τ.side ''
        (balancedExponents τ.side : Set (Fin 3 → ℤ))) →
      ∀ hy : y ∈ ChekhovFock.balanced (R := R) w τ.side,
        IsStatedQuantumTrace.faceHom w τ τ ⟨y, hy⟩ = L ⟨y, hy⟩ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      intro _
      rw [IsStatedQuantumTrace.faceHom_monomial w τ τ hk, hL]
      refine congrArg _ (funext fun f => Subtype.ext ?_)
      rw [IsStatedQuantumTrace.faceWeight_self]
    | zero =>
      intro hy
      have h0 : (⟨0, hy⟩ : ChekhovFock.balanced (R := R) w τ.side) = 0 := rfl
      rw [h0, map_zero, L.map_zero]
    | add y z hy hz ihy ihz =>
      intro hyz
      have hy' := (ChekhovFock.mem_balanced_iff w τ.side).2 hy
      have hz' := (ChekhovFock.mem_balanced_iff w τ.side).2 hz
      have hadd : (⟨y + z, hyz⟩ : ChekhovFock.balanced (R := R) w τ.side) =
          ⟨y, hy'⟩ + ⟨z, hz'⟩ := rfl
      rw [hadd, map_add, L.map_add, ihy hy', ihz hz']
    | smul c y hy ih =>
      intro hcy
      have hy' := (ChekhovFock.mem_balanced_iff w τ.side).2 hy
      have hsmul : (⟨c • y, hcy⟩ : ChekhovFock.balanced (R := R) w τ.side) =
          c • ⟨y, hy'⟩ := rfl
      rw [hsmul, map_smul, L.map_smul, ih hy']
  rw [← hL]
  exact key x ((ChekhovFock.mem_balanced_iff w τ.side).1 x.2) x.2

variable {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)}

/-- **The triangular decomposition of a triangle read on itself** is the identification of the
stated skein algebra with its one-fold tensor power. -/
theorem IsTriangularDecomposition.apply_self {r : Rˣ}
    {ρ : StatedSkein o' R r →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R r}
    (hρ : IsTriangularDecomposition τ τ ρ) (x : StatedSkein o' R r) :
    ρ x = PiTensorProduct.tprod R fun _ => x := by
  obtain ⟨ρ₀, hρ₀, -, hK⟩ := exists_isTriangularDecomposition_of_subsingleton hρ.1 hρ.1 ()
    (side_unit_injective τ) (IsFaceMapFamily.self τ) R r
  obtain rfl := hρ.eq hρ₀
  let L : StatedSkein o' R r ≃ₗ[R] ⨂[R] _ : Unit, StatedSkein o' R r :=
    (PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Unit => StatedSkein o' R r) ()).symm
  have hL : ∀ x, L x = PiTensorProduct.tprod R fun _ : Unit => x :=
    fun x => PiTensorProduct.subsingletonEquiv_symm_apply' () x
  have h : ρ.toLinearMap = L.toLinearMap := StatedSkein.linearMap_ext o' R r fun K =>
    (hK K K rfl fun _ => rfl).trans (hL _).symm
  rw [← hL]
  exact LinearMap.congr_fun h x

/-- **The square of a triangle read on itself commutes for every map.**  For an ideal triangle
read on itself, the embedding of the balanced Chekhov–Fock algebra in its one-fold tensor power
carries every linear map from the stated skein algebra to the tensor power of that map after
the triangular decomposition. -/
theorem IsTriangularDecomposition.faceHom_apply_self (w : Rˣ)
    {ρ : StatedSkein o' R w⁻¹ →ₐ[R] ⨂[R] _ : Unit, StatedSkein o' R w⁻¹}
    (hρ : IsTriangularDecomposition τ τ ρ)
    (g : StatedSkein o' R w⁻¹ →ₗ[R] ↥(ChekhovFock.balanced w τ.side))
    (x : StatedSkein o' R w⁻¹) :
    IsStatedQuantumTrace.faceHom w τ τ (g x) = PiTensorProduct.map (fun _ => g) (ρ x) := by
  rw [hρ.apply_self, PiTensorProduct.map_tprod, IsStatedQuantumTrace.faceHom_self]

variable {w : Rˣ} in
/-- **A homomorphism with the corner values is the quantum trace of the triangle.**  For a
smooth ideal triangle read on itself, a homomorphism from the opposite of the stated skein
algebra to the balanced Chekhov–Fock algebra which takes the values of the quantum trace of the
triangle on the arcs around the corners is the quantum trace. -/
theorem IsStatedQuantumTrace.of_triangleValues (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {t : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (ht : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (t (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side)) :
    IsStatedQuantumTrace w o' τ τ t := by
  obtain ⟨ρ, hρ⟩ := exists_isTriangularDecomposition_of_isSmooth (F := Unit) R w⁻¹ hτ hτ
  exact ⟨ρ, t, hρ, ht, fun x =>
    hρ.faceHom_apply_self w (t.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap) x⟩

end Self

/-! ### A homomorphism which is not the quantum trace -/

section Inversion

variable {R : Type*} [CommRing R]

/-- **The inversion of the balanced Chekhov–Fock algebra.**  There is a homomorphism of algebras
from the balanced Chekhov–Fock algebra to itself which sends the Weyl ordered monomial with
balanced exponent `k` to the one with exponent `-k`: every generator goes to its inverse. -/
theorem ChekhovFock.exists_algHom_balanced_monomial_neg {F E : Type*} [Fintype F] (w : Rˣ)
    (side : F → Fin 3 → E) :
    ∃ σ : ChekhovFock.balanced (R := R) w side →ₐ[R] ChekhovFock.balanced (R := R) w side,
      ∀ (k : E → ℤ) (hk : k ∈ balancedExponents side),
        (σ ⟨ChekhovFock.monomial w side k, ChekhovFock.monomial_mem_balanced w side hk⟩ :
          ChekhovFock R w side) = ChekhovFock.monomial w side (-k) := by
  refine ⟨((ChekhovFock.balancedEquiv (R := R) w side).toAlgHom.comp
    (QuantumTorus.sigmaHom w _)).comp (ChekhovFock.balancedEquiv (R := R) w side).symm.toAlgHom,
    fun k hk => ?_⟩
  have h : (⟨ChekhovFock.monomial w side k, ChekhovFock.monomial_mem_balanced w side hk⟩ :
      ChekhovFock.balanced (R := R) w side) =
      ChekhovFock.balancedEquiv w side (QuantumTorus.e w _ ⟨k, hk⟩) :=
    Subtype.ext (ChekhovFock.coe_balancedEquiv_e w side ⟨k, hk⟩).symm
  rw [h]
  change (ChekhovFock.balancedEquiv w side (QuantumTorus.sigmaHom w _
    ((ChekhovFock.balancedEquiv w side).symm
      (ChekhovFock.balancedEquiv w side (QuantumTorus.e w _ ⟨k, hk⟩)))) :
        ChekhovFock R w side) = _
  rw [AlgEquiv.symm_apply_apply, QuantumTorus.sigmaHom_e, ChekhovFock.coe_balancedEquiv_e]
  rfl

variable (w : Rˣ) {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D}
  {τ : IdealTriangulation D Unit (Fin 3)}

/-- **A homomorphism without the corner values.**  Over a nontrivial ring, a smooth ideal
triangle has, for every `k`, a homomorphism of algebras from the opposite of its stated skein
algebra to its balanced Chekhov–Fock algebra and a vertical arc from the side `k + 1` to the
side `k` with the states `+`, `+` on which the homomorphism does not take the value of the
quantum trace of the triangle: the quantum trace followed by the inversion gives the arc the
monomial `[Z_{k+1}⁻¹ Z_k⁻¹]` in place of `[Z_{k+1} Z_k]`. -/
theorem IsStatedQuantumTrace.exists_apply_ne_cornerValue [Nontrivial R]
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (k : Fin 3) :
    ∃ (t : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side))
      (K : StatedSurfaceTangle (𝓡∂ 2) D) (p₁ p₂ : D × ℝ),
      K.IsVerticalArc p₁ p₂ 1 1 ∧ p₁.1 ∈ τ.edgeSet (τ.side () (k + 1)) ∧
        p₂.1 ∈ τ.edgeSet (τ.side () k) ∧
        (t (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side) ≠
          IsQuantumTrace.cornerValue w τ.side () k 1 1 := by
  classical
  obtain ⟨trT, htrT, -⟩ := IsStatedQuantumTrace.existsUnique_triangleValues (R := R) w hτ
  obtain ⟨σ, hσ⟩ := ChekhovFock.exists_algHom_balanced_monomial_neg (R := R) w τ.side
  obtain ⟨K, p₁, p₂, hK, h₁, h₂⟩ := exists_isVerticalArc_mem_edgeSet hτ k 1 1
  refine ⟨σ.comp trT, K, p₁, p₂, hK, h₁, h₂, fun hne => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℤ, a = Pi.single (τ.side () (k + 1)) ((1 : ℤˣ) : ℤ) +
    Pi.single (τ.side () k) ((1 : ℤˣ) : ℤ) := ⟨_, rfl⟩
  have hc : IsQuantumTrace.cornerValue (R := R) w τ.side () k 1 1 =
      ChekhovFock.monomial w τ.side a := by
    rw [IsQuantumTrace.cornerValue, if_neg (by decide), ha]
    congr!
  have hv : (trT (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side) =
      ChekhovFock.monomial w τ.side a := (htrT K p₁ p₂ 1 1 k hK h₁ h₂).trans hc
  have hab : a ∈ balancedExponents τ.side :=
    (ChekhovFock.monomial_mem_balanced_iff (R := R) w τ.side).1
      (hv ▸ (trT (op (StatedSkein.mk o' R w⁻¹ K))).2)
  have hv' : trT (op (StatedSkein.mk o' R w⁻¹ K)) =
      ⟨ChekhovFock.monomial w τ.side a, ChekhovFock.monomial_mem_balanced w τ.side hab⟩ :=
    Subtype.ext hv
  rw [AlgHom.comp_apply, hv', hσ a hab, hc] at hne
  have h0 := congrFun (ChekhovFock.monomial_injective (R := R) w τ.side hne) (τ.side () k)
  have hk1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have hk : τ.side () (k + 1) ≠ τ.side () k := fun h => hk1 k (side_unit_injective τ h)
  simp only [ha, Pi.neg_apply, Pi.add_apply, Pi.single_eq_of_ne hk.symm, Pi.single_eq_same,
    Units.val_one] at h0
  omega

end Inversion

end Skein
