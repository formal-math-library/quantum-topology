/-
State sums over the faces of a smooth triangulation.
-/
import Canon.Lemmas.Links5.Proofs.StatedCut.Splitting
import Canon.Lemmas.Links5.Proofs.StatedTrace.Faces
import Canon.Lemmas.Links5.Proofs.StatedTangle.SkeinMap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.QuantumTrace.Naturality.Transport
import Canon.Lemmas.Skein.Wall.CutFamily

/-!
# State sums over the faces of a smooth triangulation

The triangular decomposition of the stated skein algebra of a marked surface, given by tangles of
bands, is a state sum of tangles of framed curves over copies of a triangle with marked points.

## Main results

* `Links5.exists_isIsotopic_decomposition_eq`: the triangular decomposition as such a state sum.
-/

open Set Canon Skein
open Canon.Skein (TangleClass)
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v

namespace Links5

variable {D : Type} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  {F : Type v} {E : Type*} {τ : Surface.IdealTriangulation D Unit (Fin 3)} {S P : MarkedSurface}
  {T : IdealTriangulation S} {U : IdealTriangulation P}
  {lam : Surface.IdealTriangulation S.punctured F E} {χ : F → D → S.punctured}
  {eF : Fin T.numFaces ≃ F} {eE : Fin T.numEdges ≃ E} {φ : P.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ D}

/-- The interior edges of corresponding triangulations correspond. -/
theorem isInterior_iff (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (i : Fin T.numEdges) : (T.edge i).IsInterior ↔ ¬ lam.IsBoundaryEdge (eE i) := by
  have h : lam.IsBoundaryEdge (eE i) ↔ (T.edge i).IsBoundary := by
    rw [← T.gluing_isBoundaryEdge_iff]
    refine Iff.trans (b := ∃! p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = i)
      ((eF.prodCongr (.refl (Fin 3))).existsUnique_congr fun {p} => ?_).symm
      (Set.ncard_eq_one.trans Set.singleton_iff_unique_mem).symm
    rw [← eE.injective.eq_iff, hside]
    rfl
  rw [h]
  refine ⟨fun hi hb => ?_, (T.edge i).isInterior_or_isBoundary.resolve_right⟩
  exact absurd ((T.ncard_interior i hi).symm.trans (T.ncard_boundary i hb)) (by norm_num)

/-- The curves along which the copies of the triangle are glued are the interior edges. -/
theorem offCut_compl_gluing (h : IsFaceCover T U fun f => χ (eF f) ∘ φ)
    (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (hedge : ∀ i, (T.edge i).inner = Subtype.val '' lam.edgeSet (eE i)) :
    h.gluing.offCutᶜ = ⋃ e : {e : E // ¬ lam.IsBoundaryEdge e}, lam.edgeSet e := by
  ext w
  have hw : ∀ i, (w : S.carrier) ∈ (T.edge i).inner ↔ w ∈ lam.edgeSet (eE i) := fun i => by
    rw [hedge, Subtype.val_injective.mem_set_image]
  refine not_forall_not.trans (Iff.trans ⟨?_, ?_⟩ mem_iUnion.symm)
  · rintro ⟨c, hc⟩
    exact ⟨⟨_, (isInterior_iff hside _).1 (T.interiorEdge c).2⟩, (hw _).1 hc⟩
  · rintro ⟨⟨e, he⟩, hwe⟩
    obtain ⟨i, rfl⟩ := eE.surjective e
    refine ⟨T.interiorEdge.symm ⟨i, (isInterior_iff hside i).2 he⟩, ?_⟩
    change (w : S.carrier) ∈ (T.edge (T.interiorEdge (T.interiorEdge.symm _))).inner
    rw [Equiv.apply_symm_apply]
    exact (hw i).2 hwe

variable [IsManifold (𝓡∂ 2) ∞ D] {o' : Manifold.Orientation (𝓡∂ 2) D} {R : Type u} [CommRing R]
  {r : Rˣ}

/-- **The triangular decomposition as a state sum.**  For every class of stated tangles there is a
tangle that is cut by the interior edges, and the value of the triangular decomposition is the sum
over its compatible states. -/
theorem exists_isIsotopic_decomposition_eq [Fintype F]
    (h : IsFaceCover T U fun f => χ (eF f) ∘ φ) (hχ : lam.IsFaceMapFamily τ χ)
    (hside : ∀ f k, eE (T.side f k) = lam.side (eF f) k)
    (hedge : ∀ i, (T.edge i).inner = Subtype.val '' lam.edgeSet (eE i))
    (hφ : IsMarkedEmbedding (puncturedOrientation P) o' ((𝓡∂ 2).boundary P.punctured)
      ((𝓡∂ 2).boundary D) φ)
    {ρ : Skein.StatedSkein (puncturedOrientation S) R r →ₐ[R] ⨂[R] _ : F, Skein.StatedSkein o' R r}
    (hρ : IsTriangularDecomposition.StateSum χ ρ)
    {B : Skein.StatedSkein (puncturedOrientation P) R r →ₐ[R] Skein.StatedSkein o' R r}
    (hB : ∀ K, B (.mk _ R r K) = .mk o' R r (K.mapEmbedding hφ))
    (α : Canon.Skein.StatedTangle S.punctured) :
    ∃ (α' : Canon.Skein.StatedTangle S.punctured)
      (β : ∀ k, Canon.Skein.Tangle (h.gluing.piece k).punctured), α.IsIsotopic α' ∧
      h.gluing.IsPreimage α'.toTangle β ∧ ∀ x, markedSkeinEquiv S r x =
          Canon.Skein.StatedSkeinAlgebra.mk S.puncturedOrientation r α →
        ρ x = ∑ s ∈ h.gluing.compatibleStates α' β, PiTensorProduct.tprod R fun g : F =>
          B ((markedSkeinEquiv P r).symm (Canon.Skein.StatedSkeinAlgebra.mk P.puncturedOrientation r
            ⟨β (eF.symm g), s (eF.symm g)⟩)) := by
  obtain ⟨α', β, K, hα, hβ, hK, hW, hsum⟩ :=
    exists_representative.{max u v} h.isCompatible_gluing α fun _ => puncturedOrientation P
  refine ⟨α', β, hα, hβ, fun x hx => ?_⟩
  obtain rfl : x = Skein.StatedSkein.mk _ R r K := (markedSkeinEquiv S r).injective
    (hx.trans ((Canon.Skein.StatedSkeinAlgebra.mk_eq_of_isIsotopic hα).trans
      (markedSkeinEquiv_mk hK).symm))
  have := lam.finite_edges
  rw [offCut_compl_gluing h hside hedge] at hW
  rw [hρ.2 K ((StatedTangle.isJointlyVerticallyTransverse_congr hχ.range_cut).2
    ((StatedTangle.isWallTransverse_iUnion_iff (fun e => lam.isClosed_edgeSet e.1)
      (fun e e' he => lam.edgeSet_disjoint fun h => he (Subtype.ext h))
      (fun e => (lam.isConnected_edgeSet e.1).isPreconnected) K).1 hW))]
  have hid : IsMarkedEmbedding (puncturedOrientation S) (puncturedOrientation S)
      ((𝓡∂ 2).boundary S.punctured) ((𝓡∂ 2).boundary S.punctured) id :=
    isMarkedEmbedding_diffeomorph (ψ := .refl _ _ _) (.id _)
  have hφ' : IsMarkedEmbedding o' (puncturedOrientation P) ((𝓡∂ 2).boundary D)
      ((𝓡∂ 2).boundary P.punctured) φ.symm :=
    isMarkedEmbedding_diffeomorph hφ.preserves.diffeomorph_symm
  have hKid : K.mapEmbedding hid = K :=
    Subtype.ext (Prod.ext (by simp [StatedTangle.mapEmbedding_fst])
      (funext fun l => by simp [StatedTangle.mapEmbedding_snd]))
  have hlift := IsTriangularDecomposition.finsum_lifts_mapEmbedding (τ := eF)
    (χ₁ := fun f => χ (eF f) ∘ φ) (χ₂ := χ) (fun _ => rfl) (fun _ => rfl) hid hid
    (fun _ => φ.symm_apply_apply) (fun _ => φ.apply_symm_apply) (fun _ => hφ) (fun _ => hφ')
    (fun _ _ => rfl) K fun T₀ => PiTensorProduct.tprod R fun f => Skein.StatedSkein.mk o' R r (T₀ f)
  rw [hKid] at hlift
  let Φ : (∀ k, TangleClass (h.gluing.piece k).punctured) → ⨂[R] _ : F, Skein.StatedSkein o' R r :=
    fun y => PiTensorProduct.tprod R fun g => B ((markedSkeinEquiv P r).symm
      (Ideal.Quotient.mk _ (MonoidAlgebra.single (y (eF.symm g)) 1)))
  refine hlift.trans (Eq.trans (finsum_congr fun K₁ => finsum_congr_Prop rfl fun _ => ?_) (hsum Φ))
  refine congrArg _ (funext fun g => (hB _).symm.trans (congrArg B ?_))
  exact ((markedSkeinEquiv P r).symm_apply_apply _).symm.trans
    (congrArg (markedSkeinEquiv P r).symm (markedSkeinEquiv_mk_eq (K₁ (eF.symm g))))

end Links5
