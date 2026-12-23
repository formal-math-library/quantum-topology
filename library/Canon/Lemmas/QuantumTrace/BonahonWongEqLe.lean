/-
The quantum trace of Bonahon and Wong is the cutting-based quantum trace of Lê.
-/
import Canon.Lemmas.QuantumTrace.Naturality.StatedTrace
import Canon.Lemmas.QuantumTrace.TraceExists

/-!
# The cutting-based trace of Lê is the trace of Bonahon and Wong

A quantum trace in the sense of Bonahon and Wong assigns to a triangulated surface the state sum
over its faces (`Skein.IsQuantumTrace.isFaceTrace`), the faces being read on the model triangle.
Here the faces are read on an arbitrary smooth ideal triangle: the trace of a stated skein,
split over the faces, is the tensor power of the trace of the triangle applied to the triangular
decomposition of its class in the stated skein algebra.

## Main statements

* `Skein.ChekhovFock.map_relabel_faceSplit`: changing the triangle on which the faces are read.
* `Skein.IsQuantumTrace.faceHom_apply_eq_map_triangularDecomposition`: the comparison.
-/

open Set Function MulOpposite
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v t

namespace Skein

open Surface Surface.IdealTriangulation

/-- Reading the splitting over the faces on another triangle, through the bijection of the edges
of the two triangles that keeps the numbers of the sides, gives the splitting on that
triangle. -/
theorem ChekhovFock.map_relabel_faceSplit {R : Type*} [CommRing R] {F E E₁ E₂ : Type*}
    [Fintype F] (w : Rˣ) (side : F → Fin 3 → E) {side₁ : Unit → Fin 3 → E₁}
    {side₂ : Unit → Fin 3 → E₂} (h₁ : Function.Injective (side₁ ()))
    (h₂ : Function.Bijective (side₂ ())) (σ : E₁ ≃ E₂)
    (hσ : ∀ (u : Unit) (i : Fin 3), side₂ (Equiv.refl Unit u) (i + 0) = σ (side₁ u i))
    (x : ChekhovFock R w side) :
    PiTensorProduct.map (fun _ : F =>
        (ChekhovFock.relabel (R := R) w side₁ side₂ σ (Equiv.refl Unit) (fun _ => 0) hσ).toLinearMap)
        (ChekhovFock.faceSplit w side h₁ x) =
      ChekhovFock.faceSplit w side h₂.1 x := by
  have hlin : PiTensorProduct.map (fun _ : F =>
        (ChekhovFock.relabel (R := R) w side₁ side₂ σ (Equiv.refl Unit) (fun _ => 0) hσ).toLinearMap)
        ∘ₗ (ChekhovFock.faceSplit (R := R) w side h₁).toLinearMap =
      (ChekhovFock.faceSplit (R := R) w side h₂.1).toLinearMap := by
    refine QuantumTorus.linearMap_ext fun k => ?_
    rw [← ChekhovFock.monomial_eq_e, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, ChekhovFock.faceSplit_monomial, ChekhovFock.faceSplit_monomial,
      PiTensorProduct.map_tprod]
    refine congrArg _ (funext fun f => ?_)
    rw [AlgHom.toLinearMap_apply, ChekhovFock.relabel_monomial]
    refine congrArg _ (funext fun e => ?_)
    obtain ⟨i, rfl⟩ := h₂.2 e
    have hi : σ (side₁ () i) = side₂ () i := by
      rw [← hσ () i, add_zero, Equiv.refl_apply]
    rw [Function.comp_apply, σ.symm_apply_eq.2 hi.symm, facePullback_side side h₁,
      facePullback_side side h₂.1]
  exact LinearMap.congr_fun hlin x

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ} {S D : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) D}
  {F : Type v} {E : Type t} [Fintype F] {lam : IdealTriangulation S F E}
  {τ : IdealTriangulation D Unit (Fin 3)}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}

/-- **Lê's cutting-based trace is the trace of Bonahon and Wong.**  For a quantum trace, a
triangular decomposition `ρ` read on any smooth ideal triangle and the trace of that triangle,
the trace of a stated skein, embedded in the tensor power over the faces, is the tensor power of
the trace of the triangle applied to `ρ` of the image of the skein in the stated skein
algebra. -/
theorem faceHom_apply_eq_map_triangularDecomposition (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o)
    {ρ : StatedSkein o R w⁻¹ →ₐ[R] ⨂[R] _ : F, StatedSkein o' R w⁻¹}
    (hρ : IsTriangularDecomposition lam τ ρ)
    {trT : (StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w τ.side)}
    (htr : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (trT (op (StatedSkein.mk o' R w⁻¹ K)) : ChekhovFock R w τ.side))
    (x : CoarseStatedSkein o R (w⁻¹ ^ 2)) :
    IsStatedQuantumTrace.faceHom w lam τ (Tr S o F E lam h (op x)) =
      PiTensorProduct.map (fun _ : F => trT.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
        (ρ (StatedSkein.ofTangleSkein o R w⁻¹ x)) := by
  set τ₀ := ModelTriangle.triangulation.{u} with hτ₀
  have hsm₀ : τ₀.IsSmooth (𝓡∂ 2) ModelTriangle.orientation.{u} :=
    ModelTriangle.isSmooth_triangulation
  obtain ⟨ψ, hψ⟩ := exists_isCornerArcPresentation.{u} R w⁻¹
  obtain ⟨ρ₀, hρ₀, hform⟩ := (hTr.isFaceTrace h).exists_faceSplit_eq hψ
  obtain ⟨b, hb, B, hbβ, hB, hL⟩ :=
    hρ₀.exists_algEquiv_apply_mk_mapEmbedding hρ (Equiv.refl F) (j := id) (k := id)
      (fun _ => rfl) (fun _ => rfl) contMDiff_id contMDiff_id
      (Manifold.Orientation.Preserves.id o) (Manifold.Orientation.Preserves.id o)
      (fun _ => Homeomorph.refl idealTriangle) (fun _ _ => rfl)
  have hb₀ : Function.Bijective (τ₀.side ()) :=
    ⟨side_unit_injective τ₀, Finite.injective_iff_surjective.1 (side_unit_injective τ₀)⟩
  have hb₁ : Function.Bijective (τ.side ()) :=
    ⟨side_unit_injective τ, Finite.injective_iff_surjective.1 (side_unit_injective τ)⟩
  set σ₀ : Fin 3 ≃ Fin 3 :=
    (Equiv.ofBijective (τ₀.side ()) hb₀).symm.trans (Equiv.ofBijective (τ.side ()) hb₁)
    with hσ₀def
  have hσ₀ : ∀ (u : Unit) (i : Fin 3),
      τ.side (Equiv.refl Unit u) (i + 0) = σ₀ (τ₀.side u i) := fun u i => by
    have h3 : (Equiv.ofBijective (τ₀.side ()) hb₀).symm (τ₀.side () i) = i :=
      (Equiv.ofBijective (τ₀.side ()) hb₀).symm_apply_apply i
    change τ.side () (i + 0) = Equiv.ofBijective (τ.side ()) hb₁
      ((Equiv.ofBijective (τ₀.side ()) hb₀).symm (τ₀.side () i))
    rw [h3, add_zero]
    rfl
  have hsideb : ∀ (f : F) (i : Fin 3) (y : ModelTriangle.{u}),
      y ∈ τ₀.edgeSet (τ₀.side () i) → b f y ∈ τ.edgeSet (τ.side () i) := by
    rintro f i _ ⟨u, i', y, hi', hy, rfl⟩
    obtain rfl : i' = i := hb₀.1 hi'
    rw [hbβ]
    exact faceMap_mem_edgeSet _ hy
  set φ : StatedSkein o' R w⁻¹ →ₗ[R] ChekhovFock R w τ.side :=
    (Subalgebra.val _).toLinearMap ∘ₗ trT.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap with hφ
  set Rel : ChekhovFock R w τ₀.side →ₐ[R] ChekhovFock R w τ.side :=
    ChekhovFock.relabel w τ₀.side τ.side σ₀ (Equiv.refl Unit) (fun _ => 0) hσ₀ with hRel
  have htt : ∀ (f : F) (y : StatedSkein ModelTriangle.orientation.{u} R w⁻¹),
      φ (B f y) = Rel (triangleTrace w ψ y) := fun f y =>
    (IsStatedQuantumTrace.triangleValues_cornerHom_comp w ψ hψ).coe_apply_mapEmbedding hsm₀ htr
      (hb f) (hsideb f) (B := (B f).toAlgHom) (hB f) σ₀ hσ₀ y
  have hlin : PiTensorProduct.map (fun _ : F => φ) ∘ₗ
      (PiTensorProduct.congr fun f => (B f).toLinearEquiv).toLinearMap =
      PiTensorProduct.map (fun _ : F => Rel.toLinearMap) ∘ₗ
        PiTensorProduct.map (fun _ : F => triangleTrace w ψ) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.coe_comp, comp_apply,
      LinearEquiv.coe_coe]
    rw [PiTensorProduct.congr_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod]
    exact congrArg _ (funext fun f => htt f _)
  refine TangleSkein.induction_on o _ ℤˣ R (w⁻¹ ^ 2)
    (p := fun x => IsStatedQuantumTrace.faceHom w lam τ (Tr S o F E lam h (op x)) =
      PiTensorProduct.map (fun _ : F => trT.toLinearMap ∘ₗ (opLinearEquiv R).toLinearMap)
        (ρ (StatedSkein.ofTangleSkein o R w⁻¹ x))) x ?_ ?_ ?_ ?_
  · intro K
    apply ChekhovFock.piTensorProduct_map_val_injective (R := R) w τ.side F
    rw [IsStatedQuantumTrace.map_val_faceHom, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    change _ = PiTensorProduct.map (fun _ : F => φ) (ρ (StatedSkein.mk o R w⁻¹ K))
    have hid : K.mapEmbedding (IsMarkedEmbedding.of_inverse (o₁ := o) (o₂ := o) (j := id) (k := id)
        (fun _ => rfl) (fun _ => rfl) contMDiff_id contMDiff_id
        (Manifold.Orientation.Preserves.id o) (Manifold.Orientation.Preserves.id o)) = K := by
      refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
      · rw [StatedTangle.mapEmbedding_fst]
        simp [Prod.map_id]
      · rw [StatedTangle.mapEmbedding_snd]
        simp [Prod.map_id]
    have hK := hL K
    rw [hid, PiTensorProduct.reindex_refl, LinearEquiv.refl_apply] at hK
    rw [hK]
    have h1 := LinearMap.congr_fun hlin (ρ₀ (StatedSkein.mk o R w⁻¹ K))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    refine Eq.trans ?_ h1.symm
    rw [← hform K, hRel]
    exact (ChekhovFock.map_relabel_faceSplit w lam.side _ hb₁ σ₀ hσ₀ _).symm
  · simp only [op_zero, map_zero]
  · intro x y hx hy
    simp only [op_add, map_add, hx, hy]
  · intro r x hx
    simp only [op_smul, map_smul, hx]

end IsQuantumTrace

end Skein
