/-
The two Chekhov–Fock algebras of a triangulation.
-/
import Canon.Bridge.Proofs.Export.Skein.EdgeFormGluing
import Canon.Lemmas.QuantumTrace.FaceSplit
import Canon.Lemmas.Skein.ChekhovFock
import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.Basis
import Canon.Other.Proofs.Skein.ChekhovFock.Algebra
import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding

/-!
# The two Chekhov–Fock algebras of a triangulation

The Chekhov–Fock algebra of gluing data of triangles is that of the labelling of their sides.  The
isomorphism takes monomials to monomials, and the embeddings in tensor products over the faces
correspond.

## Main results

* `Links5.exists_chekhovFockAlgEquiv`: the isomorphism.
* `Links5.faceSplit_eq_gluingMapPi`: the embeddings in the tensor products over the faces.
-/

noncomputable section

open scoped TensorProduct

namespace Links5

variable {E F E' F' : Type*} [Fintype E] [Fintype F] [Fintype F'] {R : Type*} [CommRing R]
  (G : Canon.TriangleGluing E F) {side : F' → Fin 3 → E'} (eE : E ≃ E') (eF : F ≃ F')

/-- The Chekhov–Fock algebra of gluing data is that of the labelling of the sides; monomials and
balanced elements correspond. -/
theorem exists_chekhovFockAlgEquiv (h : ∀ f k, eE (G.side f k) = side (eF f) k) (w : Rˣ) :
    ∃ Ψ : G.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w side,
      (∀ a, Ψ (Canon.BasedQuantumTorus.monomial w G.skewAdjacency a) =
        Skein.ChekhovFock.monomial w side (a ∘ eE.symm)) ∧
      ∀ x, x ∈ G.balancedAlgebra w ↔ Ψ x ∈ Skein.ChekhovFock.balanced w side := by
  let Ψ : G.ChekhovFockAlgebra w →ₐ[R] Skein.ChekhovFock R w side :=
    Canon.BasedQuantumTorus.lift (u := w) (L := G.skewAdjacency)
      (fun a => Skein.QuantumTorus.e w (Surface.edgeForm side) (a ∘ eE.symm))
      Skein.QuantumTorus.e_zero fun a b => by
        rw [Skein.QuantumTorus.e_mul_e, Export.edgeForm_eq_dotProduct_skewAdjacency G eE eF h]
        rfl
  have hΨ : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w G.skewAdjacency a) =
      Skein.QuantumTorus.e w (Surface.edgeForm side) (a ∘ eE.symm) :=
    fun a => Canon.BasedQuantumTorus.lift_monomial _ _ _ a
  let L := (Canon.BasedQuantumTorus.basis (R := R) w G.skewAdjacency).equiv
    (Skein.QuantumTorus.basis w (Surface.edgeForm side)) (eE.arrowCongr (.refl ℤ))
  have hL : Ψ.toLinearMap = L.toLinearMap := Module.Basis.ext
    (Canon.BasedQuantumTorus.basis w G.skewAdjacency) fun a => by
      refine Eq.trans ?_ (Module.Basis.equiv_apply _ a _ _).symm
      rw [Canon.BasedQuantumTorus.basis_apply, Skein.QuantumTorus.basis_apply]
      exact hΨ a
  have hb : Function.Bijective Ψ := by
    rw [show ⇑Ψ = ⇑L from funext (LinearMap.congr_fun hL)]
    exact L.bijective
  have hm : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w G.skewAdjacency a) =
      Skein.ChekhovFock.monomial w side (a ∘ eE.symm) :=
    fun a => (hΨ a).trans (Skein.ChekhovFock.monomial_eq_e ..).symm
  have hbal : ∀ a : E → ℤ, G.IsBalanced a ↔ a ∘ eE.symm ∈ Surface.balancedExponents side :=
    fun a => by
      refine ⟨fun ha f => ?_, fun ha f => ?_⟩
      · obtain ⟨g, rfl⟩ := eF.surjective f
        simpa only [Function.comp_apply, ← h, eE.symm_apply_apply] using ha g
      · simpa only [Function.comp_apply, ← h, eE.symm_apply_apply] using ha (eF f)
  have himg : Ψ.toLinearMap '' (Canon.BasedQuantumTorus.monomial w G.skewAdjacency ''
      {a | G.IsBalanced a}) =
        Skein.ChekhovFock.monomial w side '' (Surface.balancedExponents side : Set (E' → ℤ)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, (hbal a).1 ha, (hm a).symm⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : (b ∘ eE) ∘ eE.symm = b := funext fun i => by simp
      refine ⟨_, ⟨b ∘ eE, (hbal _).2 (by rwa [hb']), rfl⟩, (hm _).trans ?_⟩
      rw [hb']
  refine ⟨.ofBijective Ψ hb, hm, fun x => ?_⟩
  rw [Skein.ChekhovFock.mem_balanced_iff, ← himg, ← Submodule.map_span]
  exact (hb.1.mem_set_image (s := (Submodule.span R
    (Canon.BasedQuantumTorus.monomial w G.skewAdjacency '' {a | G.IsBalanced a}) : Set _))).symm

/-- The embedding in the tensor product over the faces, given by gluing data and by the labelling of
the sides. -/
theorem faceSplit_eq_gluingMapPi {EU FU : Type*} [Fintype EU] [Fintype FU]
    (GU : Canon.TriangleGluing EU FU) {side' : Unit → Fin 3 → Fin 3}
    (hs : Function.Bijective (side' ())) (eU : EU ≃ Fin 3) {w : Rˣ}
    {Ψ : G.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w side}
    (hΨ : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w G.skewAdjacency a) =
      Skein.ChekhovFock.monomial w side (a ∘ eE.symm))
    {ΨU : GU.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w side'}
    (hΨU : ∀ a, ΨU (Canon.BasedQuantumTorus.monomial w GU.skewAdjacency a) =
      Skein.ChekhovFock.monomial w side' (a ∘ eU.symm))
    {π : F → EU → E} (hπ : ∀ f k, eE (π f (eU.symm (side' () k))) = side (eF f) k)
    (x : G.ChekhovFockAlgebra w) :
    Skein.ChekhovFock.faceSplit w side hs.1 (Ψ x) =
      PiTensorProduct.reindex R (fun _ => Skein.ChekhovFock R w side') eF
        (PiTensorProduct.map (fun _ => ΨU.toLinearMap) (Canon.BasedQuantumTorus.gluingMapPi w
          G.skewAdjacency w (fun _ => GU.skewAdjacency) π x)) := by
  have key : (Skein.ChekhovFock.faceSplit w side hs.1).toLinearMap ∘ₗ Ψ.toLinearMap =
      (PiTensorProduct.reindex R (fun _ => Skein.ChekhovFock R w side') eF).toLinearMap ∘ₗ
        PiTensorProduct.map (fun _ => ΨU.toLinearMap) ∘ₗ Canon.BasedQuantumTorus.gluingMapPi w
          G.skewAdjacency w (fun _ => GU.skewAdjacency) π := by
    refine Module.Basis.ext (Canon.BasedQuantumTorus.basis w G.skewAdjacency) fun a => ?_
    rw [Canon.BasedQuantumTorus.basis_apply]
    refine (congrArg _ (hΨ a)).trans ((Skein.ChekhovFock.faceSplit_monomial ..).trans ?_)
    refine Eq.trans ?_ (congrArg
      (PiTensorProduct.reindex R (fun _ => Skein.ChekhovFock R w side') eF)
      ((congrArg (PiTensorProduct.map fun _ => ΨU.toLinearMap)
        (Canon.BasedQuantumTorus.gluingMapPi_monomial ..)).trans
          (PiTensorProduct.map_tprod ..))).symm
    refine Eq.trans ?_ (PiTensorProduct.reindex_tprod (R := R)
      (s := fun _ => Skein.ChekhovFock R w side') eF fun f => ΨU.toLinearMap
        (Canon.BasedQuantumTorus.monomial w GU.skewAdjacency (a ∘ π f))).symm
    refine congrArg _ (funext fun g => Eq.trans (congrArg _ (funext fun e => ?_)) (hΨU _).symm)
    obtain ⟨k, rfl⟩ := hs.2 e
    rw [Surface.facePullback_side side hs.1, Function.comp_apply, ← eF.apply_symm_apply g, ← hπ]
    simp
  exact LinearMap.congr_fun key x

end Links5
