/-
Every attaching family of a closed surface is the boundary pattern of an open handlebody.
-/
import Canon.Bridge.Proofs.Export.Invariant.CutVertexOfCircles
import Canon.Bridge.Proofs.Export.Invariant.SplittingFlow
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel.Basic
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.SURG.AxesChart
import Canon.Lemmas.Manifold3.OpenHandlebody

/-!
# Existence of handlebodies

The attaching circles of a closed surface bound discs in a handlebody with a collar.  The handlebody
is the lower half of a flow in three dimensions whose two systems of circles are both the given one.

## Main results

* `Manifold3.exists_isOpenHandlebody`: every attaching family belongs to an open handlebody.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a : Fin d → Circle → S} {z : S}

/-- **Handlebodies in flows.**  Every family of attaching circles of a closed surface consists of the
circles of the saddles of index one on the middle surface of a flow, and the lower part of the flow
is an open handlebody. -/
theorem exists_isOpenHandlebody_lowPart (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) :
    ∃ (M : Canon.ClosedOrientedManifold 3) (H : Canon.HeegaardFlow M) (m : H.MiddleSurface)
      (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier) (q : Fin d ≃ H.zeros 1)
      (oV : Manifold.Orientation (𝓡 3) H.lowPart),
      IsOpenHandlebody oS oV a (fun x => m.collarLow (Φ x.1, x.2)) ∧
      ∀ i, Φ '' range (a i) = m.comingFrom (q i).1 := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.connectedSpace
  obtain ⟨T, d₀, hconn, -⟩ := MOV.exists_closedSurface_diffeomorph S hS
  have hT : Canon.IsSurfaceOfType d 0 T.carrier :=
    (hS.of_homeomorph d₀.toHomeomorph).isSurfaceOfType_other
  have himg : (⋃ i, range (d₀ ∘ a i)) = d₀ '' ⋃ i, range (a i) := by
    simp only [image_iUnion, range_comp]
  have hemb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (d₀ ∘ a i) := fun i =>
    Surgery.isSmoothEmbedding_symm_comp d₀ (ha.1 i)
  have hdis : Pairwise fun i k => Disjoint (range (d₀ ∘ a i)) (range (d₀ ∘ a k)) :=
    fun i k hik => by
      simp only [range_comp]
      exact disjoint_image_of_injective d₀.injective (ha.2.1 hik)
  have hcon : IsConnected (⋃ i, range (d₀ ∘ a i))ᶜ := by
    rw [himg, ← image_compl_eq (f := ⇑d₀) d₀.bijective]
    exact IsConnected.image ⟨⟨z, ha.2.2.2⟩, ha.2.2.1⟩ _ d₀.continuous.continuousOn
  obtain ⟨A, hA⟩ := _root_.Surface.exists_cutVertex_of_circles hT
    (Diffeomorph.refl (𝓡 2) T.carrier ∞) hemb hdis hcon
  obtain ⟨M, N, φ, -, hNg, ⟨eA, heA⟩, -⟩ := A.exists_splittingNode A
  subst hNg
  let m := N.middle
  let Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier := d₀.trans φ
  let k : S × ℝ → N.flow.lowPart := fun x => m.collarLow (Φ x.1, x.2)
  have hk : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ k :=
    (Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
      m.isLocalDiffeomorph_collarLow
  have hki : Injective k := fun x y h => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (m.injective_collarLow h)
    exact Prod.ext (Φ.injective e₁) e₂
  have himgk : ∀ s : Set ℝ, k '' (univ ×ˢ s) = m.collarLow '' (univ ×ˢ s) := fun s => by
    ext x
    constructor
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(Φ p, t), ⟨trivial, ht⟩, rfl⟩
    · rintro ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(Φ.symm p, t), ⟨trivial, ht⟩, by simp only [k, Φ.apply_symm_apply]⟩
  -- the orientation
  have hval := N.flow.lowPart.isLocalDiffeomorph_val (n := ∞) (I := 𝓡 3)
  have hbij : ∀ {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
      {I' : ModelWithCorners ℝ E' H'} {X X' : Type} [TopologicalSpace X] [ChartedSpace H X]
      [TopologicalSpace X'] [ChartedSpace H' X'] {f : X → X'},
      IsLocalDiffeomorph I I' ∞ f → ∀ x, Bijective (mfderiv I I' f x) := fun hf x =>
    (hf x).bijective_mfderiv (by simp)
  let o₀ := (Manifold.Orientation.ofOther M.orientation).comap
    (Subtype.val : N.flow.lowPart → M.carrier) (hval.contMDiff.of_le (by simp)) (hbij hval)
  obtain ⟨oV, hoV⟩ : ∃ oV : Manifold.Orientation (𝓡 3) N.flow.lowPart,
      (oS.prod Diag.lineOrientation).Preserves oV k := by
    have hp := Manifold.Orientation.preserves_comap o₀ k (hk.contMDiff.of_le (by simp)) (hbij hk)
    rcases Manifold.Orientation.eq_or_eq_neg (o₀.comap k (hk.contMDiff.of_le (by simp)) (hbij hk))
      (oS.prod Diag.lineOrientation) with h | h
    · exact ⟨o₀, h ▸ hp⟩
    · refine ⟨-o₀, ?_⟩
      have hn := Manifold.Orientation.preserves_comap (-o₀) k (hk.contMDiff.of_le (by simp))
        (hbij hk)
      rwa [Manifold.Orientation.comap_neg, h, Manifold.Orientation.neg_neg] at hn
  have hsplit : Manifold3.IsHeegaardSplitting N.genus (m.sideBelow 0) (m.reverse.sideBelow 0) := by
    refine Bridge.isHeegaardSplitting_ofOther ?_
    have h := m.isHeegaardSplitting 0
    rwa [neg_zero] at h
  have hlev : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
    simpa using m.sideBelow_inter_reverse 0
  have hside : ∀ x : N.flow.lowPart,
      x ∈ (k '' (univ ×ˢ Ioi 0))ᶜ ↔ (x : M.carrier) ∈ m.sideBelow 0 := fun x => by
    rw [himgk, mem_compl_iff]
    constructor
    · intro hx
      by_cases hr : (x : M.carrier) ∈ range m.collar
      · obtain ⟨⟨p, t⟩, hpt⟩ := hr
        rw [← hpt, m.collar_mem_sideBelow_iff]
        exact not_lt.1 fun ht => hx ⟨(p, t), ⟨trivial, ht⟩, Subtype.ext hpt⟩
      · rw [m.range_eq, mem_compl_iff, not_not] at hr
        exact .inl (hr.resolve_right (m.isTame.notMem_highGraph x))
    · rintro hx ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
      exact (m.collar_mem_sideBelow_iff.1 hx).not_gt ht
  have hzero : ∀ x : N.flow.lowPart, x ∈ k '' (univ ×ˢ {0}) ↔
      (x : M.carrier) ∈ m.sideBelow 0 ∩ m.reverse.sideBelow 0 := fun x => by
    rw [himgk, hlev]
    exact ⟨fun ⟨q, hq, e⟩ => ⟨q, hq, congrArg Subtype.val e⟩,
      fun ⟨q, hq, e⟩ => ⟨q, hq, Subtype.ext e⟩⟩
  have hlow : m.sideBelow 0 ⊆ N.flow.lowPart := fun x hx =>
    m.isTame.coe_lowPart ▸ m.notMem_highGraph_of_mem_sideBelow hx
  have hq : ∀ i, Φ '' range (a i) = m.comingFrom (eA i).1 := fun i => by
    rw [heA, hA, Diffeomorph.coe_refl, image_id, ← range_comp, ← range_comp]
    rfl
  refine ⟨M, N.flow, m, Φ, eA, oV, ⟨hk, hki, hoV, ?_, ?_, ?_, fun i => ?_⟩, hq⟩
  · rw [himgk]
    convert (m.reverse.isCompact_sideBelow (-0)).isClosed.preimage
      (continuous_subtype_val (p := (· ∈ N.flow.lowPart))) using 1
    rw [m.reverse_sideBelow]
    ext x
    refine ⟨fun ⟨q, hq, e⟩ => .inr ⟨q, hq, congrArg Subtype.val e⟩, ?_⟩
    rintro (h | ⟨q, hq, e⟩)
    · exact absurd h (m.isTame.notMem_highGraph x)
    · exact ⟨q, hq, Subtype.ext e⟩
  · rw [himgk]
    exact m.isCompact_lowerPart_collarLow
  · obtain ⟨e, he⟩ := hsplit.exists_homeomorph_fst
    let f : ↥(k '' (univ ×ˢ Ioi 0))ᶜ ≃ₜ m.sideBelow 0 :=
      { toFun := fun x => ⟨x.1.1, (hside x.1).1 x.2⟩
        invFun := fun y => ⟨⟨y.1, hlow y.2⟩, (hside _).2 y.2⟩
        left_inv := fun x => rfl
        right_inv := fun y => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨f.trans e, fun x => (hzero x.1).trans
      ⟨fun h => (he (f x)).1 h.2, fun h => ⟨(f x).2, (he (f x)).2 h⟩⟩⟩
  · have hγ : IsEmbedding fun u => m.collar (Φ (a i u), 0) := by
      refine (Continuous.isClosedEmbedding ?_ fun u v h => ?_).isEmbedding
      · exact m.isLocalDiffeomorph.contMDiff.continuous.comp
          ((Φ.continuous.comp (ha.1 i).isEmbedding.continuous).prodMk continuous_const)
      · exact (ha.1 i).isEmbedding.injective
          (Φ.injective (congrArg Prod.fst (m.injective h)))
    obtain ⟨F, hF, hFU, hFb, hFr⟩ := exists_disc_of_boundsDiscSystem
      (m.boundsDiscSystem_sideBelow eA) i hγ (by
        rw [← hq, ← range_comp, ← range_comp]
        rfl)
    refine ⟨fun w => ⟨F w, hlow (hFU (mem_range_self w))⟩, ?_, ?_, fun w => ?_, fun w u h => ?_⟩
    · exact hF.codRestrict _ _
    · rintro _ ⟨w, rfl⟩
      exact (hside _).2 (hFU (mem_range_self w))
    · exact (hzero _).trans (hFb w)
    · exact Subtype.ext (hFr w u h)

/-- **Handlebodies exist.**  Every family of attaching circles of a closed surface belongs to an
open handlebody. -/
theorem exists_isOpenHandlebody (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) :
    ∃ (V : Type) (_ : TopologicalSpace V) (_ : T2Space V) (_ : SecondCountableTopology V)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) V) (_ : IsManifold (𝓡 3) ∞ V)
      (oV : Manifold.Orientation (𝓡 3) V) (k : S × ℝ → V), IsOpenHandlebody oS oV a k := by
  obtain ⟨M, H, m, Φ, q, oV, h, -⟩ := exists_isOpenHandlebody_lowPart hS ha oS
  exact ⟨H.lowPart, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oV,
    _, h⟩

end Manifold3
