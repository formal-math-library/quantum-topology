/-
The kernel of the quantum trace of the stated skein algebra under diffeomorphisms that carry
faces to faces.
-/
import Canon.Lemmas.QuantumTrace.Flip.RelabelCorner
import Canon.Lemmas.QuantumTrace.Naturality.Decomposition
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Lemmas.QuantumTrace.TriangleTraceExists

/-!
# The quantum trace of the stated skein algebra is natural

Let `j : S₁ → S₂` be an orientation-preserving diffeomorphism between two smoothly triangulated
surfaces which carries every face `f` of the first triangulation `lam₁` onto the face `σ f` of
the second one `lam₂`, every side of `f` going to the side of `σ f` with the same number.  The
two triangulations may be read on two different ideal triangles, and no correspondence of the
edges is asked for.  Then the quantum traces of the two stated skein algebras
(`Skein.IsStatedQuantumTrace`) have corresponding kernels: an element is killed by the first
one exactly when its image under the isomorphism of stated skein algebras induced by `j` is
killed by the second one.

The proof compares the two squares that define the quantum traces.  The triangular
decompositions are intertwined by isomorphisms of the stated skein algebras of the two
triangles, one for every face
(`Skein.IsTriangularDecomposition.exists_algEquiv_apply_mk_mapEmbedding`); the quantum traces of
the two triangles are intertwined by the relabelling of the edges of the triangle, since a
homomorphism with the corner values is unique; and the embeddings of the balanced Chekhov–Fock
algebras in the tensor powers over the faces are injective.

## Main results

* `Skein.IsStatedQuantumTrace.TriangleValues.coe_apply_mapEmbedding`: the quantum trace of the
  triangle under a diffeomorphism of triangles that keeps the numbers of the sides.
* `Skein.IsStatedQuantumTrace.apply_eq_zero_iff_of_faceMap`: the kernels of the quantum traces
  of two triangulated surfaces correspond under a diffeomorphism that carries faces to faces.
-/

open Set Function MulOpposite
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v t v' t'

namespace Skein

open Surface Surface.IdealTriangulation

variable {R : Type*} [CommRing R] {w : Rˣ}
  {S₁ S₂ D₁ D₂ : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
  [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace D₁] [ChartedSpace (EuclideanHalfSpace 2) D₁]
  [IsManifold (𝓡∂ 2) ∞ D₁] [TopologicalSpace D₂] [ChartedSpace (EuclideanHalfSpace 2) D₂]
  [IsManifold (𝓡∂ 2) ∞ D₂] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o₂ : Manifold.Orientation (𝓡∂ 2) S₂} {o₁' : Manifold.Orientation (𝓡∂ 2) D₁}
  {o₂' : Manifold.Orientation (𝓡∂ 2) D₂}
  {τ₁ : IdealTriangulation D₁ Unit (Fin 3)} {τ₂ : IdealTriangulation D₂ Unit (Fin 3)}

/-- **The quantum trace of the triangle is natural.**  Let `b` be an embedding of marked
surfaces from a smooth ideal triangle into another one which carries every side into the side
with the same number, and `B` a homomorphism of the stated skein algebras which sends the class
of every stated tangle to the class of its image under `b`.  Then the quantum trace of the
second triangle at `B x` is the image of the quantum trace of the first triangle at `x` under
the relabelling of the edges of the triangle, for every element `x`: both sides are
homomorphisms with the same values on the corner arcs. -/
theorem IsStatedQuantumTrace.TriangleValues.coe_apply_mapEmbedding
    (hτ₁ : τ₁.IsSmooth (𝓡∂ 2) o₁')
    {trT₁ : (StatedSkein o₁' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ₁.side)}
    {trT₂ : (StatedSkein o₂' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ₂.side)}
    (h₁ : IsStatedQuantumTrace.TriangleValues w τ₁
      fun K => (trT₁ (op (StatedSkein.mk o₁' R w⁻¹ K)) : ChekhovFock R w τ₁.side))
    (h₂ : IsStatedQuantumTrace.TriangleValues w τ₂
      fun K => (trT₂ (op (StatedSkein.mk o₂' R w⁻¹ K)) : ChekhovFock R w τ₂.side))
    {b : D₁ → D₂}
    (hb : IsMarkedEmbedding o₁' o₂' ((𝓡∂ 2).boundary D₁) ((𝓡∂ 2).boundary D₂) b)
    (hside : ∀ (i : Fin 3) (y : D₁), y ∈ τ₁.edgeSet (τ₁.side () i) →
      b y ∈ τ₂.edgeSet (τ₂.side () i))
    {B : StatedSkein o₁' R w⁻¹ →ₐ[R] StatedSkein o₂' R w⁻¹}
    (hB : ∀ T : StatedSurfaceTangle (𝓡∂ 2) D₁,
      B (StatedSkein.mk o₁' R w⁻¹ T) = StatedSkein.mk o₂' R w⁻¹ (T.mapEmbedding hb))
    (σ₀ : Fin 3 ≃ Fin 3)
    (hσ₀ : ∀ (u : Unit) (i : Fin 3), τ₂.side (Equiv.refl Unit u) (i + 0) = σ₀ (τ₁.side u i))
    (x : StatedSkein o₁' R w⁻¹) :
    (trT₂ (op (B x)) : ChekhovFock R w τ₂.side) =
      ChekhovFock.relabel w τ₁.side τ₂.side σ₀ (Equiv.refl Unit) (fun _ => 0) hσ₀
        (trT₁ (op x) : ChekhovFock R w τ₁.side) := by
  set G₂ : (StatedSkein o₁' R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ₂.side :=
    ((Subalgebra.val _).comp trT₂).comp (AlgHom.op B) with hG₂
  set G₁ : (StatedSkein o₁' R w⁻¹)ᵐᵒᵖ →ₐ[R] ChekhovFock R w τ₂.side :=
    (ChekhovFock.relabel w τ₁.side τ₂.side σ₀ (Equiv.refl Unit) (fun _ => 0) hσ₀).comp
      ((Subalgebra.val _).comp trT₁) with hG₁
  have hval : ∀ (i : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) D₁) (p₁ p₂ : D₁ × ℝ) (ε₁ ε₂ : ℤˣ),
      p₁.1 ∈ τ₁.edgeSet (τ₁.side () (i + 2)) → p₂.1 ∈ τ₁.edgeSet (τ₁.side () (i + 1)) →
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ →
      G₂ (op (StatedSkein.mk o₁' R w⁻¹ K)) = G₁ (op (StatedSkein.mk o₁' R w⁻¹ K)) := by
    intro i K p₁ p₂ ε₁ ε₂ hp₁ hp₂ hK
    have hp₁' : p₁.1 ∈ τ₁.edgeSet (τ₁.side () (i + 1 + 1)) := by rwa [add_assoc]
    have e₂ : G₂ (op (StatedSkein.mk o₁' R w⁻¹ K)) =
        IsQuantumTrace.cornerValue w τ₂.side () (i + 1) ε₁ ε₂ := by
      change (trT₂ (op (B (StatedSkein.mk o₁' R w⁻¹ K))) : ChekhovFock R w τ₂.side) = _
      rw [hB]
      exact h₂ _ _ _ ε₁ ε₂ (i + 1) (StatedTangle.IsVerticalArc.mapEmbedding hb hK)
        (hside _ p₁.1 hp₁') (hside _ p₂.1 hp₂)
    have e₁ : G₁ (op (StatedSkein.mk o₁' R w⁻¹ K)) =
        IsQuantumTrace.cornerValue w τ₂.side () (i + 1) ε₁ ε₂ := by
      change ChekhovFock.relabel w τ₁.side τ₂.side σ₀ (Equiv.refl Unit) (fun _ => 0) hσ₀
        (trT₁ (op (StatedSkein.mk o₁' R w⁻¹ K)) : ChekhovFock R w τ₁.side) = _
      have h3 : (trT₁ (op (StatedSkein.mk o₁' R w⁻¹ K)) : ChekhovFock R w τ₁.side) =
          IsQuantumTrace.cornerValue w τ₁.side () (i + 1) ε₁ ε₂ :=
        h₁ K p₁ p₂ ε₁ ε₂ (i + 1) hK hp₁' hp₂
      rw [h3]
      exact IsQuantumTrace.relabel_cornerValue w σ₀ (Equiv.refl Unit) hσ₀ () (i + 1) ε₁ ε₂
    rw [e₂, e₁]
  have key : AlgHom.opComm.symm G₂ = AlgHom.opComm.symm G₁ :=
    algHom_ext_of_cornerArcs hτ₁ fun i K p₁ p₂ ε hp₁ hp₂ =>
      ⟨fun hK => congrArg op (hval i K p₁ p₂ (-1) 1 hp₁ hp₂ hK),
        fun hK => congrArg op (hval i K p₁ p₂ ε ε hp₁ hp₂ hK)⟩
  exact DFunLike.congr_fun (AlgHom.opComm.symm.injective key) (op x)

variable {F₁ : Type v} {E₁ : Type t} {F₂ : Type v'} {E₂ : Type t'} [Fintype F₁] [Fintype F₂]
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam₂ : IdealTriangulation S₂ F₂ E₂}
  {T₁ : (StatedSkein o₁ R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam₁.side)}
  {T₂ : (StatedSkein o₂ R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam₂.side)}
  {j : S₁ → S₂} {k : S₂ → S₁}

/-- **The kernels of the quantum traces of two triangulated surfaces correspond under a
diffeomorphism that carries faces to faces.**  Let `j` be an orientation-preserving
diffeomorphism, with inverse `k`, between two surfaces with the ideal triangulations `lam₁` and
`lam₂`, which carries every face `f` of `lam₁` to the face `σ f` of `lam₂`, the two faces being
matched by a homeomorphism of the ideal triangle that maps every side into itself.  Let `T₁` and
`T₂` be the quantum traces of the two stated skein algebras, read on two ideal triangles, and
`J` a homomorphism of the stated skein algebras which sends the class of every stated tangle to
the class of its image under `j`.  Then `T₂` vanishes at `J x` exactly when `T₁` vanishes at
`x`. -/
theorem IsStatedQuantumTrace.apply_eq_zero_iff_of_faceMap
    (hT₁ : IsStatedQuantumTrace w o₁' lam₁ τ₁ T₁) (hT₂ : IsStatedQuantumTrace w o₂' lam₂ τ₂ T₂)
    (σ : F₁ ≃ F₂) (h1 : ∀ x, k (j x) = x) (h2 : ∀ y, j (k y) = y)
    (hj : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hk : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ k)
    (ho : o₁.Preserves o₂ j) (ho' : o₂.Preserves o₁ k)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, j (lam₁.faceMap f x) = lam₂.faceMap (σ f) (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle),
        (x : Fin 3 → ℝ) i = 0 → ((β x : idealTriangle) : Fin 3 → ℝ) i = 0)
    {J : StatedSkein o₁ R w⁻¹ →ₐ[R] StatedSkein o₂ R w⁻¹}
    (hJ : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S₁, J (StatedSkein.mk o₁ R w⁻¹ K) =
      StatedSkein.mk o₂ R w⁻¹
        (K.mapEmbedding (IsMarkedEmbedding.of_inverse h1 h2 hj hk ho ho')))
    (x : StatedSkein o₁ R w⁻¹) : T₂ (op (J x)) = 0 ↔ T₁ (op x) = 0 := by
  obtain ⟨ρ₁, trT₁, hρ₁, htr₁, hsq₁⟩ := hT₁
  obtain ⟨ρ₂, trT₂, hρ₂, htr₂, hsq₂⟩ := hT₂
  have hτ₁ : τ₁.IsSmooth (𝓡∂ 2) o₁' := hρ₁.2.1
  choose β hβ hβside using hface
  obtain ⟨b, hb, B, hbβ, hB, hL⟩ :=
    hρ₁.exists_algEquiv_apply_mk_mapEmbedding hρ₂ σ h1 h2 hj hk ho ho' β hβ
  -- the diffeomorphisms of the triangles keep the numbers of the sides
  have hs₁ : Function.Injective (τ₁.side ()) := side_unit_injective τ₁
  have hsideb : ∀ (f : F₁) (i : Fin 3) (y : D₁), y ∈ τ₁.edgeSet (τ₁.side () i) →
      b f y ∈ τ₂.edgeSet (τ₂.side () i) := by
    rintro f i _ ⟨u, i', x, hi', hx, rfl⟩
    obtain rfl : i' = i := hs₁ hi'
    rw [hbβ]
    exact faceMap_mem_edgeSet _ (hβside f (i' + 2) x hx)
  -- the relabelling of the edges of the triangle, and its inverse
  have hb₁ : Function.Bijective (τ₁.side ()) :=
    ⟨hs₁, Finite.injective_iff_surjective.1 hs₁⟩
  have hb₂ : Function.Bijective (τ₂.side ()) :=
    ⟨side_unit_injective τ₂, Finite.injective_iff_surjective.1 (side_unit_injective τ₂)⟩
  set σ₀ : Fin 3 ≃ Fin 3 :=
    (Equiv.ofBijective (τ₁.side ()) hb₁).symm.trans (Equiv.ofBijective (τ₂.side ()) hb₂)
    with hσ₀def
  have hσ₀ : ∀ (u : Unit) (i : Fin 3),
      τ₂.side (Equiv.refl Unit u) (i + 0) = σ₀ (τ₁.side u i) := fun u i => by
    have h3 : (Equiv.ofBijective (τ₁.side ()) hb₁).symm (τ₁.side () i) = i :=
      (Equiv.ofBijective (τ₁.side ()) hb₁).symm_apply_apply i
    change τ₂.side () (i + 0) = Equiv.ofBijective (τ₂.side ()) hb₂
      ((Equiv.ofBijective (τ₁.side ()) hb₁).symm (τ₁.side () i))
    rw [h3, add_zero]
    rfl
  have hσ₀' : ∀ (u : Unit) (i : Fin 3),
      τ₁.side (Equiv.refl Unit u) (i + 0) = σ₀.symm (τ₂.side u i) := fun u i => by
    have h3 := hσ₀ u i
    rw [add_zero] at h3 ⊢
    exact (Equiv.eq_symm_apply _).2 h3.symm
  set Rel : ChekhovFock R w τ₁.side →ₐ[R] ChekhovFock R w τ₂.side :=
    ChekhovFock.relabel w τ₁.side τ₂.side σ₀ (Equiv.refl Unit) (fun _ => 0) hσ₀ with hRel
  set Rel' : ChekhovFock R w τ₂.side →ₐ[R] ChekhovFock R w τ₁.side :=
    ChekhovFock.relabel w τ₂.side τ₁.side σ₀.symm (Equiv.refl Unit) (fun _ => 0) hσ₀' with hRel'
  have hRR : Rel'.toLinearMap ∘ₗ Rel.toLinearMap = LinearMap.id := by
    refine QuantumTorus.linearMap_ext fun a => ?_
    rw [← ChekhovFock.monomial_eq_e]
    change Rel' (Rel (ChekhovFock.monomial w τ₁.side a)) = ChekhovFock.monomial w τ₁.side a
    rw [hRel, hRel', ChekhovFock.relabel_monomial, ChekhovFock.relabel_monomial]
    refine congrArg _ (funext fun e => ?_)
    simp
  -- the quantum traces of the triangles, with values in the Chekhov–Fock algebras
  set φ₁ : StatedSkein o₁' R w⁻¹ →ₗ[R] ChekhovFock R w τ₁.side :=
    (Subalgebra.val _).toLinearMap ∘ₗ trT₁.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap with hφ₁
  set φ₂ : StatedSkein o₂' R w⁻¹ →ₗ[R] ChekhovFock R w τ₂.side :=
    (Subalgebra.val _).toLinearMap ∘ₗ trT₂.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap with hφ₂
  have htt : ∀ (f : F₁) (y : StatedSkein o₁' R w⁻¹), φ₂ (B f y) = Rel (φ₁ y) := fun f y =>
    htr₁.coe_apply_mapEmbedding hτ₁ htr₂ (hb f) (hsideb f) (B := (B f).toAlgHom) (hB f) σ₀ hσ₀ y
  -- the two triangular decompositions
  set L : (⨂[R] _ : F₁, StatedSkein o₁' R w⁻¹) ≃ₗ[R] ⨂[R] _ : F₂, StatedSkein o₂' R w⁻¹ :=
    (PiTensorProduct.congr fun f => (B f).toLinearEquiv).trans
      (PiTensorProduct.reindex R (fun _ : F₁ => StatedSkein o₂' R w⁻¹) σ) with hLdef
  have hLt : ∀ v : F₁ → StatedSkein o₁' R w⁻¹,
      L (PiTensorProduct.tprod R v) =
        PiTensorProduct.tprod R fun g => B (σ.symm g) (v (σ.symm g)) := fun v => by
    rw [hLdef, LinearEquiv.trans_apply, PiTensorProduct.congr_tprod,
      PiTensorProduct.reindex_tprod]
    rfl
  have hρ : ρ₂.toLinearMap ∘ₗ J.toLinearMap = L.toLinearMap ∘ₗ ρ₁.toLinearMap :=
    LinearMap.ext_on_range (StatedSkein.span_range_mk o₁ R w⁻¹) fun K => by
      change ρ₂ (J (StatedSkein.mk o₁ R w⁻¹ K)) = L (ρ₁ (StatedSkein.mk o₁ R w⁻¹ K))
      rw [hJ]
      exact hL K
  have hlin : PiTensorProduct.map (fun _ : F₂ => φ₂) ∘ₗ L.toLinearMap =
      (PiTensorProduct.reindex R (fun _ : F₁ => ChekhovFock R w τ₂.side) σ).toLinearMap ∘ₗ
        PiTensorProduct.map (fun _ : F₁ => Rel.toLinearMap) ∘ₗ
          PiTensorProduct.map (fun _ : F₁ => φ₁) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, comp_apply,
      LinearEquiv.coe_coe]
    rw [hLt, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
      PiTensorProduct.reindex_tprod]
    refine congrArg _ (funext fun g => ?_)
    exact htt _ _
  have hRelinj : Function.Injective
      (PiTensorProduct.map (R := R) fun _ : F₁ => Rel.toLinearMap) := by
    refine Function.LeftInverse.injective
      (g := PiTensorProduct.map fun _ : F₁ => Rel'.toLinearMap) fun y => ?_
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    have h3 : (fun _ : F₁ => Rel'.toLinearMap ∘ₗ Rel.toLinearMap) =
        fun _ : F₁ => LinearMap.id := funext fun _ => hRR
    rw [h3, PiTensorProduct.map_id]
    rfl
  -- the two squares
  have hker₁ : T₁ (op x) = 0 ↔ PiTensorProduct.map (fun _ : F₁ => φ₁) (ρ₁ x) = 0 := by
    rw [← (IsStatedQuantumTrace.faceHom_injective w lam₁ τ₁).eq_iff, map_zero, hsq₁,
      ← (ChekhovFock.piTensorProduct_map_val_injective (R := R) w τ₁.side F₁).eq_iff, map_zero,
      ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  have hker₂ : T₂ (op (J x)) = 0 ↔ PiTensorProduct.map (fun _ : F₂ => φ₂) (ρ₂ (J x)) = 0 := by
    rw [← (IsStatedQuantumTrace.faceHom_injective w lam₂ τ₂).eq_iff, map_zero, hsq₂,
      ← (ChekhovFock.piTensorProduct_map_val_injective (R := R) w τ₂.side F₂).eq_iff, map_zero,
      ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  rw [hker₁, hker₂]
  have h4 : PiTensorProduct.map (fun _ : F₂ => φ₂) (ρ₂ (J x)) =
      PiTensorProduct.reindex R (fun _ : F₁ => ChekhovFock R w τ₂.side) σ
        (PiTensorProduct.map (fun _ : F₁ => Rel.toLinearMap)
          (PiTensorProduct.map (fun _ : F₁ => φ₁) (ρ₁ x))) := by
    have h5 : ρ₂ (J x) = L (ρ₁ x) := LinearMap.congr_fun hρ x
    rw [h5]
    exact LinearMap.congr_fun hlin (ρ₁ x)
  rw [h4, LinearEquiv.map_eq_zero_iff, ← hRelinj.eq_iff, map_zero]

end Skein
