/-
The quantum traces of the two stated skein algebras of a triangulated surface.
-/
import Canon.Lemmas.Links5.Proofs.QuantumTrace.Smoothing
import Canon.Lemmas.Links5.Proofs.StatedTrace.ChekhovFock
import Canon.Lemmas.Links5.Proofs.StatedTrace.CornerValues
import Canon.Lemmas.Links5.Proofs.StatedTrace.StateSum
import Canon.Lemmas.QuantumTrace.StatedTraceExists
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.GluingIndependence
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LeadingTerm.CornerGeneration
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.SurfaceTrace
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.QuantumTrace.TriangulationTrace

/-!
# The quantum traces of the two stated skein algebras

A triangulated marked surface has a quantum trace on the stated skein algebra of framed curves and
one on the stated skein algebra of bands.

## Main results

* `Links5.isQuantumTrace_iff`: the two quantum traces correspond.
* `Links5.exists_forall_isQuantumTrace_iff`: every triangulation of a marked surface has such a
  correspondence.
-/

open Set Canon Skein MulOpposite
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe v t

namespace Links5

variable {R : Type*} [CommRing R] {w : Rˣ}

/-- Algebra maps of an ideal triangle with the corner values are equal. -/
theorem eq_of_hasCornerValues {P : MarkedSurface} {U : IdealTriangulation P}
    (hP : P.IsIdealTriangle)
    {g₁ g₂ : Canon.Skein.StatedSkeinAlgebra P.puncturedOrientation w⁻¹ →ₐ[R]
      (U.gluing.ChekhovFockAlgebra w)ᵐᵒᵖ}
    (h₁ : U.HasCornerValues w fun α => unop (g₁ (Canon.Skein.StatedSkeinAlgebra.mk _ _ α)))
    (h₂ : U.HasCornerValues w fun α => unop (g₂ (Canon.Skein.StatedSkeinAlgebra.mk _ _ α))) :
    g₁ = g₂ := by
  refine AlgHom.ext_of_adjoin_eq_top (U.adjoin_verticalCornerArcs_eq_top hP) ?_
  rintro _ ⟨α, ⟨hα, p, q, f, n, hpq, hp, hq⟩, rfl⟩
  exact unop_injective ((h₁ α p q hα hpq f n hp hq).trans (h₂ α p q hα hpq f n hp hq).symm)

variable {D : Type} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D} {F : Type v} {E : Type t} [Fintype F]
  {τ : Surface.IdealTriangulation D Unit (Fin 3)}

/-- The quantum trace of a triangle read on itself has the corner values. -/
theorem triangleValues_of_isStatedQuantumTrace (hτ : τ.IsSmooth (𝓡∂ 2) o')
    {t : (Skein.StatedSkein o' R w⁻¹)ᵐᵒᵖ →ₐ[R] ↥(Skein.ChekhovFock.balanced w τ.side)}
    (ht : IsStatedQuantumTrace w o' τ τ t) : IsStatedQuantumTrace.TriangleValues w τ
      fun K => (t (op (.mk o' R w⁻¹ K)) : Skein.ChekhovFock R w τ.side) := by
  obtain ⟨t₀, ht₀, -⟩ := IsStatedQuantumTrace.existsUnique_triangleValues (R := R) w hτ
  obtain rfl := (existsUnique_isStatedQuantumTrace (R := R) w hτ hτ).unique ht
    (.of_triangleValues hτ ht₀)
  exact ht₀

/-- A smooth triangulation has a quantum trace. -/
theorem exists_isTriangulationQuantumTrace {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {lam : Surface.IdealTriangulation S F E}
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (hlam : lam.IsSmooth (𝓡∂ 2) o) :
    ∃ Tr : Skein.StatedSkein o R w⁻¹ →ₐ[R] (↥(Skein.ChekhovFock.balanced w lam.side))ᵐᵒᵖ,
      IsTriangulationQuantumTrace w o' lam τ Tr := by
  obtain ⟨TrS, ⟨ρ, trT, hρ, hval, hsq⟩, -⟩ := existsUnique_isStatedQuantumTrace (R := R) w hτ hlam
  refine ⟨AlgHom.opComm.symm TrS, ρ, AlgHom.opComm.symm trT, hρ, ?_, hsq⟩
  rw [Equiv.apply_symm_apply]
  exact .of_triangleValues hτ hval

variable {S : MarkedSurface} {T : IdealTriangulation S}
  {lam : Surface.IdealTriangulation S.punctured F E} {eF : Fin T.numFaces ≃ F}
  {eE : Fin T.numEdges ≃ E} {Ψ : T.gluing.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w lam.side}
  {f : Canon.Skein.StatedSkeinAlgebra S.puncturedOrientation w⁻¹ →ₐ[R]
    (T.gluing.balancedAlgebra w)ᵐᵒᵖ}
  {Tr : Skein.StatedSkein (puncturedOrientation S) R w⁻¹ →ₐ[R]
    (↥(Skein.ChekhovFock.balanced w lam.side))ᵐᵒᵖ}

section Cover

variable {P : MarkedSurface} {U : IdealTriangulation P} {χ : F → D → S.punctured}
  {φ : P.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ D}
  {g : Canon.Skein.StatedSkeinAlgebra P.puncturedOrientation w⁻¹ →ₐ[R]
    (U.gluing.ChekhovFockAlgebra w)ᵐᵒᵖ}

/-- Sums of pure tensors under a linear map of the factors and a bijection of the indices. -/
theorem reindex_map_sum_tprod {ι κ σ A B : Type*} [AddCommMonoid A] [AddCommMonoid B] [Module R A]
    [Module R B] (e : ι ≃ κ) (L : A →ₗ[R] B) (s : Finset σ) (y : σ → ι → A) :
    PiTensorProduct.reindex R (fun _ => B) e (PiTensorProduct.map (fun _ => L)
        (∑ x ∈ s, PiTensorProduct.tprod R (y x))) =
      ∑ x ∈ s, PiTensorProduct.tprod R fun i => L (y x (e.symm i)) := by
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [PiTensorProduct.map_tprod]
  exact PiTensorProduct.reindex_tprod (s := fun _ => B) e _

omit [IsManifold (𝓡∂ 2) ∞ D] in
/-- The state sum of a quantum trace over the faces of a triangulation, read in the tensor product
of the Chekhov–Fock algebras of the labelled triangle. -/
theorem faceSplit_apply_mk (hc : IsFaceCover T U fun f => χ (eF f) ∘ φ)
    (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (hΨ : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w T.gluing.skewAdjacency a) =
      Skein.ChekhovFock.monomial w lam.side (a ∘ eE.symm))
    {eU : Fin U.numEdges ≃ Fin 3} (heU : ∀ f k, eU (U.side f k) = τ.side () k)
    {ΨU : U.gluing.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w τ.side}
    (hΨU : ∀ a, ΨU (Canon.BasedQuantumTorus.monomial w U.gluing.skewAdjacency a) =
      Skein.ChekhovFock.monomial w τ.side (a ∘ eU.symm))
    (hg : U.HasCornerValues w fun α => unop (g (Canon.Skein.StatedSkeinAlgebra.mk _ _ α)))
    (hf : T.IsQuantumTrace w f) {α : Canon.Skein.StatedTangle S.punctured}
    {β : ∀ k, Canon.Skein.Tangle (hc.gluing.piece k).punctured}
    (hβ : hc.gluing.IsPreimage α.toTangle β) :
    Skein.ChekhovFock.faceSplit w lam.side τ.side_unit_injective
        (Ψ (unop (f (Canon.Skein.StatedSkeinAlgebra.mk _ _ α)) : T.gluing.balancedAlgebra w)) =
      ∑ s ∈ hc.gluing.compatibleStates α β, PiTensorProduct.tprod R fun i => ΨU (unop (g
        (Canon.Skein.StatedSkeinAlgebra.mk P.puncturedOrientation w⁻¹
          ⟨β (eF.symm i), s (eF.symm i)⟩))) := by
  have hb : Function.Bijective (τ.side ()) := Finite.injective_iff_bijective.1 τ.side_unit_injective
  obtain ⟨hF, hinj⟩ := hc.isIdealTriangle.numFaces_eq_one_and_side_injective U
  let j : Fin U.numFaces := ⟨0, by omega⟩
  have hπ : ∀ f k, eE (T.side f (sideIndex U (eU.symm (τ.side () k)))) = lam.side (eF f) k :=
    fun f k => by
      rw [← heU j k, eU.symm_apply_apply, ← hside]
      exact congrArg (fun l => eE (T.side f l)) (hinj j (side_sideIndex hc.isIdealTriangle j _))
  have h1 := Canon.QuantumTrace.gluingMapPi_eq_traceSum_of_unique hf
    (fun P U hP g₁ g₂ => eq_of_hasCornerValues hP) hc.gluing (fun _ => U) _ (fun _ => g)
    (fun _ => hc.isIdealTriangle) hc.isCompatible_gluing (fun _ => hg) α β hβ
  refine (faceSplit_eq_gluingMapPi T.gluing eE eF U.gluing hb eU hΨ hΨU
    (π := fun f e => T.side f (sideIndex U e)) hπ _).trans ?_
  exact (congrArg (fun z => PiTensorProduct.reindex R (fun _ => Skein.ChekhovFock R w τ.side) eF
    (PiTensorProduct.map (fun _ => ΨU.toLinearMap) z)) h1).trans
      (reindex_map_sum_tprod eF ΨU.toLinearMap (hc.gluing.compatibleStates α β) fun s k =>
        unop (g (Canon.Skein.StatedSkeinAlgebra.mk P.puncturedOrientation w⁻¹ ⟨β k, s k⟩)))

/-- The values of the two quantum traces on a stated tangle. -/
theorem chekhovFock_apply_mk_eq (hc : IsFaceCover T U fun f => χ (eF f) ∘ φ)
    (hχ : lam.IsFaceMapFamily τ χ) (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (hedge : ∀ i, (T.edge i).inner = Subtype.val '' lam.edgeSet (eE i))
    (hΨ : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w T.gluing.skewAdjacency a) =
      Skein.ChekhovFock.monomial w lam.side (a ∘ eE.symm))
    (hφ : IsMarkedEmbedding (puncturedOrientation P) o' ((𝓡∂ 2).boundary P.punctured)
      ((𝓡∂ 2).boundary D) φ)
    {θ : Skein.StatedSkein (puncturedOrientation S) R w⁻¹ →ₐ[R]
      ⨂[R] _ : F, Skein.StatedSkein o' R w⁻¹} (hθ : IsTriangularDecomposition.StateSum χ θ)
    {B : Skein.StatedSkein (puncturedOrientation P) R w⁻¹ →ₐ[R] Skein.StatedSkein o' R w⁻¹}
    (hB : ∀ K, B (.mk _ R w⁻¹ K) = .mk o' R w⁻¹ (K.mapEmbedding hφ))
    {eU : Fin U.numEdges ≃ Fin 3} (heU : ∀ f k, eU (U.side f k) = τ.side () k)
    {ΨU : U.gluing.ChekhovFockAlgebra w ≃ₐ[R] Skein.ChekhovFock R w τ.side}
    (hΨU : ∀ a, ΨU (Canon.BasedQuantumTorus.monomial w U.gluing.skewAdjacency a) =
      Skein.ChekhovFock.monomial w τ.side (a ∘ eU.symm))
    {trT : Skein.StatedSkein o' R w⁻¹ →ₐ[R] (↥(Skein.ChekhovFock.balanced w τ.side))ᵐᵒᵖ}
    (hcorner : U.HasCornerValues w fun α => unop (g (Canon.Skein.StatedSkeinAlgebra.mk _ _ α)))
    (hg : ∀ y, ΨU (unop (g (markedSkeinEquiv P w⁻¹ y))) =
      (unop (trT (B y)) : Skein.ChekhovFock.balanced w τ.side))
    (hf : T.IsQuantumTrace w f) {x : Skein.StatedSkein (puncturedOrientation S) R w⁻¹}
    (hTr : IsStatedQuantumTrace.faceHom w lam τ (Tr x).unop = PiTensorProduct.map
      (fun _ => (opLinearEquiv R).symm.toLinearMap ∘ₗ trT.toLinearMap) (θ x))
    {α : Canon.Skein.StatedTangle S.punctured}
    (hx : markedSkeinEquiv S w⁻¹ x = Canon.Skein.StatedSkeinAlgebra.mk _ _ α) :
    Ψ (unop (f (Canon.Skein.StatedSkeinAlgebra.mk _ _ α)) : T.gluing.balancedAlgebra w) =
      (unop (Tr x) : Skein.ChekhovFock.balanced w lam.side) := by
  refine Skein.ChekhovFock.faceSplit_injective w lam.side τ.side_unit_injective
    lam.side_surjective ?_
  obtain ⟨α', β, hα, hβ, hsum⟩ :=
    exists_isIsotopic_decomposition_eq hc hχ hside hedge hφ hθ hB α
  rw [Canon.Skein.StatedSkeinAlgebra.mk_eq_of_isIsotopic hα,
    faceSplit_apply_mk hc hside hΨ heU hΨU hcorner hf hβ,
    ← IsStatedQuantumTrace.map_val_faceHom, hTr, hsum x hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [PiTensorProduct.map_tprod, PiTensorProduct.map_tprod]
  refine congrArg _ (funext fun i => ?_)
  exact (congrArg (fun z => ΨU (unop (g z)))
    ((markedSkeinEquiv P w⁻¹).apply_symm_apply _).symm).trans (hg _)

end Cover

/-- The values of the two quantum traces of a triangulated surface correspond. -/
theorem chekhovFock_apply_eq (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (hedge : ∀ i, (T.edge i).inner = Subtype.val '' lam.edgeSet (eE i))
    (hΨ : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w T.gluing.skewAdjacency a) =
      Skein.ChekhovFock.monomial w lam.side (a ∘ eE.symm))
    (hf : T.IsQuantumTrace w f) (hTr : IsTriangulationQuantumTrace w o' lam τ Tr)
    (x : Skein.StatedSkein (puncturedOrientation S) R w⁻¹) :
    Ψ (unop (f (markedSkeinEquiv S w⁻¹ x)) : T.gluing.balancedAlgebra w) =
      (unop (Tr x) : Skein.ChekhovFock.balanced w lam.side) := by
  obtain ⟨θ, trT, ⟨hlam, hτ, χ, hχ, hsum⟩, htriv, hsq⟩ := hTr
  obtain ⟨P, hT, ⟨T₀⟩⟩ : ∃ P : MarkedSurface, P.IsIdealTriangle ∧ Nonempty (IdealTriangulation P) :=
    ⟨_, isIdealTriangle_trianglePoints, ⟨triangleTriangulation⟩⟩
  obtain ⟨φ, U, hφ, hU⟩ := exists_diffeomorph_triangle hT T₀ hτ
  have hφm := isMarkedEmbedding_diffeomorph hφ
  obtain ⟨B, hB, -⟩ := StatedSkein.exists_algEquiv_mapEmbedding hφm
    (isMarkedEmbedding_diffeomorph hφ.diffeomorph_symm) φ.symm_apply_apply φ.apply_symm_apply R w⁻¹
  obtain ⟨hF, hinj⟩ := hT.numFaces_eq_one_and_side_injective U
  let j : Fin U.numFaces := ⟨0, by omega⟩
  let eU : Fin U.numEdges ≃ Fin 3 := (Equiv.ofBijective (U.side j)
    ⟨hinj j, fun e => ⟨sideIndex U e, side_sideIndex hT j e⟩⟩).symm.trans
      (.ofBijective (τ.side ()) (Finite.injective_iff_bijective.1 τ.side_unit_injective))
  have heU : ∀ f k, eU (U.side f k) = τ.side () k := fun f k => by
    obtain rfl : f = j := Fin.ext (by omega)
    exact congrArg (τ.side ()) (Equiv.ofBijective_symm_apply_apply _ _ k)
  obtain ⟨ΨU, hΨU, -⟩ := exists_chekhovFockAlgEquiv (R := R) U.gluing eU
    ((finCongr hF).trans finOneEquiv) heU w
  let g : Canon.Skein.StatedSkeinAlgebra P.puncturedOrientation w⁻¹ →ₐ[R]
      (U.gluing.ChekhovFockAlgebra w)ᵐᵒᵖ :=
    (AlgHom.op (ΨU.symm.toAlgHom.comp (Skein.ChekhovFock.balanced w τ.side).val)).comp
      (trT.comp (B.toAlgHom.comp (markedSkeinEquiv P w⁻¹).symm.toAlgHom))
  have hg : ∀ y, ΨU (unop (g (markedSkeinEquiv P w⁻¹ y))) =
      (unop (trT (B y)) : Skein.ChekhovFock.balanced w τ.side) := fun y => by
    refine (ΨU.apply_symm_apply _).trans ?_
    exact congrArg (fun z => ((unop (trT (B z)) : Skein.ChekhovFock.balanced w τ.side) :
      Skein.ChekhovFock R w τ.side)) ((markedSkeinEquiv P w⁻¹).symm_apply_apply y)
  have hcorner : U.HasCornerValues w fun α => unop (g (Canon.Skein.StatedSkeinAlgebra.mk _ _ α)) :=
    hasCornerValues hU hφm (B := B.toAlgHom) hB (t := fun z =>
      ((unop (trT z) : Skein.ChekhovFock.balanced w τ.side) : Skein.ChekhovFock R w τ.side))
      (triangleValues_of_isStatedQuantumTrace hτ htriv) heU hΨU hg
  have key : (AlgHom.op (Ψ.toAlgHom.comp (T.gluing.balancedAlgebra w).val)).comp f =
      (AlgHom.op (Skein.ChekhovFock.balanced w lam.side).val).comp
        (Tr.comp (markedSkeinEquiv S w⁻¹).symm.toAlgHom) :=
    Canon.Skein.StatedSkeinAlgebra.algHom_ext fun α => unop_injective
      (chekhovFock_apply_mk_eq (isFaceCover hlam hτ hχ hside hedge hT hφ hU) hχ hside hedge hΨ hφm
        hsum (B := B.toAlgHom) hB heU hΨU hcorner hg hf (hsq _)
          ((markedSkeinEquiv S w⁻¹).apply_symm_apply _))
  refine (congrArg unop (DFunLike.congr_fun key (markedSkeinEquiv S w⁻¹ x))).trans ?_
  exact congrArg (fun z => ((unop (Tr z) : Skein.ChekhovFock.balanced w lam.side) :
    Skein.ChekhovFock R w lam.side)) ((markedSkeinEquiv S w⁻¹).symm_apply_apply x)

/-- **The quantum traces correspond.**  Let a triangulation of a marked surface and a smooth
triangulation of the surface without its marked points have the same sides and edges.  An algebra
map of the stated skein algebra of framed curves is the quantum trace of the first triangulation
exactly when the corresponding map of the algebra of bands is the quantum trace of the second. -/
theorem isQuantumTrace_iff (hlam : lam.IsSmooth (𝓡∂ 2) (puncturedOrientation S))
    (hτ : τ.IsSmooth (𝓡∂ 2) o') (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (hedge : ∀ i, (T.edge i).inner = Subtype.val '' lam.edgeSet (eE i))
    (hΨ : ∀ a, Ψ (Canon.BasedQuantumTorus.monomial w T.gluing.skewAdjacency a) =
      Skein.ChekhovFock.monomial w lam.side (a ∘ eE.symm))
    (h : ∀ x, Ψ (unop (f (markedSkeinEquiv S w⁻¹ x)) : T.gluing.balancedAlgebra w) =
      (unop (Tr x) : Skein.ChekhovFock.balanced w lam.side)) :
    T.IsQuantumTrace w f ↔ IsTriangulationQuantumTrace w o' lam τ Tr := by
  refine ⟨fun hf => ?_, fun hTr => ?_⟩
  · obtain ⟨Tr₀, hTr₀⟩ := exists_isTriangulationQuantumTrace (R := R) (w := w) hτ hlam
    obtain rfl : Tr = Tr₀ := AlgHom.ext fun x => unop_injective (Subtype.ext
      ((h x).symm.trans (chekhovFock_apply_eq hside hedge hΨ hf hTr₀ x)))
    exact hTr₀
  · obtain ⟨f₀, hf₀⟩ : ∃ f₀, T.IsQuantumTrace (R := R) w f₀ :=
      Canon.QuantumTrace.exists_isQuantumTrace T
    obtain rfl : f = f₀ := by
      refine AlgHom.ext fun y => unop_injective (Subtype.ext (Ψ.injective ?_))
      obtain ⟨x, rfl⟩ := (markedSkeinEquiv S w⁻¹).surjective y
      exact (h x).trans (chekhovFock_apply_eq hside hedge hΨ hf₀ hTr x).symm
    exact hf₀

/-- **The quantum traces of a triangulation.**  A triangulation of a marked surface and a smooth
triangulation of the surface without its marked points, with the same sides and edges, have
isomorphic balanced Chekhov–Fock algebras, and by this isomorphism and that of the stated skein
algebras the quantum traces correspond. -/
theorem exists_forall_isQuantumTrace_iff (T : IdealTriangulation S) (hτ : τ.IsSmooth (𝓡∂ 2) o') :
    ∃ (lam : Surface.IdealTriangulation S.punctured (Fin T.numFaces) (Fin T.numEdges))
      (Φ : T.gluing.balancedAlgebra w ≃ₐ[R] ↥(Skein.ChekhovFock.balanced w lam.side)),
      lam.side = T.side ∧ (∀ e, Subtype.val '' lam.edgeSet e = (T.edge e).inner) ∧
      (∀ (x : T.gluing.balancedAlgebra w) a,
        (x : T.gluing.ChekhovFockAlgebra w) = Canon.BasedQuantumTorus.monomial w _ a →
          (Φ x : Skein.ChekhovFock R w lam.side) = Skein.ChekhovFock.monomial w lam.side a) ∧
      ∀ f, T.IsQuantumTrace w f ↔ IsTriangulationQuantumTrace w o' lam τ
        ((AlgHom.op Φ.toAlgHom).comp (f.comp (markedSkeinEquiv S w⁻¹).toAlgHom)) := by
  obtain ⟨lam, hlam, hside, hedge⟩ := exists_isSmooth_idealTriangulation (T := T)
  have hs : ∀ f k, Equiv.refl _ (T.side f k) = lam.side (Equiv.refl _ f) k := fun f k =>
    (congrFun (congrFun hside f) k).symm
  obtain ⟨Ψ, hΨ, hbal⟩ := exists_chekhovFockAlgEquiv (R := R) T.gluing (.refl _) (.refl _) hs w
  let Φ : T.gluing.balancedAlgebra w ≃ₐ[R] ↥(Skein.ChekhovFock.balanced w lam.side) :=
    .ofBijective ((Ψ.toAlgHom.comp (T.gluing.balancedAlgebra w).val).codRestrict _
      fun x => (hbal x).1 x.2) ⟨fun x y h => Subtype.ext (Ψ.injective (congrArg Subtype.val h)),
        fun y => ⟨⟨Ψ.symm y, (hbal _).2 (by rw [Ψ.apply_symm_apply]; exact y.2)⟩,
          Subtype.ext (Ψ.apply_symm_apply y.1)⟩⟩
  refine ⟨lam, Φ, hside, hedge, fun x a hx => (congrArg Ψ hx).trans (hΨ a), fun f => ?_⟩
  exact isQuantumTrace_iff hlam hτ hs (fun i => (hedge i).symm) hΨ fun x => rfl

end Links5
