/-
The structure of the least generator of a book is that of the fields across its pages.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.AdmissibleVertex
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastContactClass
import Canon.Lemmas.FurtherProofs.ContactClass.Assembly.Proofs.ContactElement
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.ExplicitPage
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibredPlusGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.WoundClass

/-!
# The structure of the least generator

The least generator on the lower circles and the cores of a frame of an open book has the classes of
the generators of the contact diagrams.  So its `Spin^c` structure is that of the contact structure,
which is that of the fields across the pages.  Hence the plus group of a book of high genus is
infinite cyclic.

## Main results

* `RefinedNotions.OpenBookClass.isGeneratorSpinClass_least`: the structure.
* `RefinedNotions.OpenBookClass.exists_isSupportingOpenBook`: contact structures of open books.
* `RefinedNotions.OpenBookClass.hasCyclicPlusGroup`: the plus group.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame FurtherProofs.ContactClass
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- **The structure of the least generator** is that of the fields across the pages. -/
theorem isGeneratorSpinClass_least {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
    {ρ : X.carrier → ℂ} {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hK : IsSupportingOpenBook X.orientation α K ρ) {S : BindingSurgery X K ρ} {B : BookFrame S}
    [NeZero B.number] {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hA : IsFrameAngle F (Fin.last B.number) A)
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {k : ℕ} (hk : 2 ≤ k) {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x}
    (hb : IsBookField K ρ b) (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b) :
    IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint k 1))
      (fun j => B.inclusion (F.core j (c j))) (Manifold.VectorFieldClass.mk b hbr) := by
  have hα : IsContactForm X.orientation α := by
    obtain ⟨-, -, α', ⟨-, -, A, -, hA, hA0, -⟩, -⟩ := hK
    exact hA0 ▸ hA 0
  obtain ⟨u, hu, hαu⟩ := exists_field_pos hα
  rw [← mk_eq_mk_of_isSupportingOpenBook hK hu hbr hαu hb]
  obtain ⟨D, x, hD, -, hx, hxs⟩ := exists_isContactDiagram_basepoint hα X.basepoint
  obtain ⟨n', rfl⟩ := exists_vertex_eq hx hD (Manifold.VectorFieldClass.mk u hu)
  -- an isotopy carries the point of the surface to the basepoint
  obtain ⟨φ, hφ, -, hφo, hφi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected
    (I := 𝓡 3) isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ (B.inclusion (F.bumpPoint k 1))) (mem_univ X.basepoint)
  obtain ⟨G, hG, h0, h1⟩ := hφi.exists_family
  have hi : Manifold.IsCompactlySupportedIsotopy (𝓡 3) G :=
    ⟨hG, Diffeomorph.ext h0, univ, isCompact_univ, fun _ _ h => (h (mem_univ _)).elim⟩
  obtain rfl : G 1 = φ := Diffeomorph.ext h1
  -- a vertex over the moved circles
  have hM := F.bumpPoint_notMem (n := k) (j := 1) (by omega)
  simp only [mem_union, not_or] at hM
  have hd := (hF.isComplexHeegaardDiagram_core (w := F.bumpPoint k 1)
    (by simp [hM])).map_diffeomorph (G 1) (hφo (-X.orientation))
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  obtain ⟨ht, -⟩ := bumpPoint_height (n := k) (j := 1) hk
  obtain ⟨n, hl, hu', ha, hb'⟩ := exists_vertex_of_isComplexHeegaardDiagram
    (Y := reversedBased X.orientation X.basepoint) (Nat.succ_pos B.number)
    (ι := G 1 ∘ B.inclusion) (a := F.lower) (b := F.core) (w := F.bumpPoint k 1) hd
    (htip.isAdmissibleDiagram hN hA.range_inter_range ⟨by linarith [ht.1], by linarith [ht.2]⟩) hφ
    (Manifold.VectorFieldClass.mk u hu)
  obtain ⟨σ, hσ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq
    hd.isPointed.lower_disjoint n.diagram.isDiagram.isPointed.lower_disjoint
    (fun _ => range_nonempty _) (fun _ => range_nonempty _) ha
  obtain ⟨τ, hτ⟩ := IsConjugateDiagram.exists_equiv_of_range_eq
    hd.isPointed.upper_disjoint n.diagram.isDiagram.isPointed.upper_disjoint
    (fun _ => range_nonempty _) (fun _ => range_nonempty _) hb'
  -- its generator over the least one
  have hcore (k) : ∃ v, n.diagram.inclusion (n.diagram.upper k v) =
      G 1 (B.inclusion (F.core (τ k) (c (τ k)))) := (hτ k).symm.subset ⟨c (τ k), rfl⟩
  choose v hv using hcore
  have hι := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hcr : IsCrossingTuple (range ∘ n.diagram.lower) n.diagram.upper v := by
    obtain ⟨e, he⟩ := hc.isCrossingTuple
    refine ⟨(τ.trans e).trans σ.symm, fun k => ?_⟩
    have h : G 1 (B.inclusion (F.core (τ k) (c (τ k)))) ∈
        range (n.diagram.inclusion ∘ n.diagram.lower (σ.symm (e (τ k)))) := by
      rw [hσ, σ.apply_symm_apply]
      exact (he (τ k)).imp fun t ht => congrArg (fun p => G 1 (B.inclusion p)) ht
    exact h.imp fun t ht => hι (ht.trans (hv k).symm)
  obtain ⟨⟨q, hq, hqs⟩, -⟩ := keepsClasses_least hK hF hA hAρ hc hk hi hφ hl ha hb'
    (v := ⟨_, mk_mem_torus_iff.2 hcr, mk_mem_torus _ v⟩) (fun j => ⟨_,
      SymmetricProductSpace.mem_points_mk.2 ⟨τ.symm j, rfl⟩, by rw [hv, τ.apply_symm_apply]⟩) hx
    (hxs _ ⟨hα, u, hu, hαu, rfl⟩)
  refine (isGeneratorSpinClass_image_iff (G 1)
    (isCarriedBy_of_family hG (isCarriedBy_self_of_forall_eq h0 _))).1 ?_
  obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 hq
  have h := SpinClass.isGeneratorSpinClass_of_range_eq σ.symm τ.symm (τ.symm.trans π)
    (α' := fun i => G 1 ∘ B.inclusion ∘ F.lower i) (β' := fun i => G 1 ∘ B.inclusion ∘ F.core i)
    (x' := fun j => G 1 (B.inclusion (F.core j (c j))))
    (fun i => by rw [hσ, σ.apply_symm_apply]) (fun i => by rw [hτ, τ.apply_symm_apply])
    (fun j => ?_) hqs
  · rw [hl, hu', n.inclusion_basepoint] at h
    rw [hφ]
    exact h
  · have h := hv (τ.symm j)
    rw [τ.apply_symm_apply] at h
    exact h.symm.trans (congrArg n.diagram.inclusion (congrFun hπ (τ.symm j)))

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}

/-- **Every open book supports a contact structure.** -/
theorem exists_isSupportingOpenBook (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ) :
    ∃ α, IsContactForm X.orientation α ∧ IsSupportingOpenBook X.orientation α K ρ := by
  obtain ⟨α, hα, hαB⟩ := _root_.ContactClass.exists_isContactForm_isAdapted hB one_pos
  exact ⟨α, hα, one_pos, hB, α, ⟨inferInstance, inferInstance, fun _ => α,
    fun x => (hα.1 x).comp contDiffOn_snd fun _ hp => hp.2, fun _ => hα, rfl, rfl⟩, hαB⟩

/-- **The plus group of a book of high genus**, in the canonical structure of the fibred manifold of
a surgery on its binding, is infinite cyclic. -/
theorem hasCyclicPlusGroup (hB : IsSupportingOpenBook.IsOpenBook X.orientation K ρ)
    (S : BindingSurgery X K ρ) (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) :
    HasCyclicPlusGroup S := by
  obtain ⟨α, -, hK⟩ := exists_isSupportingOpenBook hB
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hB.1 x hx).1.contMDiffWithinAt
  obtain ⟨B⟩ := nonempty_bookFrame hB S
  obtain ⟨g, hg1, hgS⟩ := id hg
  obtain ⟨g', h, hgS'⟩ := B.exists_isOfType_fibration
  have : NeZero B.number := ⟨by rw [h, ← hgS.genus_eq_of_punctured hgS' rfl]; omega⟩
  obtain ⟨T₀, hT₀, hρT⟩ := hB.2.2
  obtain ⟨b, hbc, hb⟩ := exists_isBookField hB.1 hρT
  have hbr := hb.isRelativeVectorField hbc.continuous
  exact B.hasCyclicPlusGroup hρ hg fun F hF N hN htip A hAρ c hA hc x hx =>
    hF.isGeneratorSpinClass_tip hρ hA hAρ hc hx hb hbr
      (hF.isGeneratorSpinClass_band (n := 2) hA hc.isCrossingTuple (by omega)
        (isGeneratorSpinClass_least hK hF htip hN hA hAρ hc le_rfl hb hbr)
        (Ioo_subset_Ico_self hx) ⟨by norm_num, by norm_num⟩) (Or.inl rfl)

end RefinedNotions.OpenBookClass

end
