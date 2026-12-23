import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# Closed and open parts of marked surfaces

A closed and open part of a marked surface is a marked surface, with the orientation and the
marked points of the whole. Its punctured surface is the part of the punctured surface over it.

## Main definitions

* `Canon.MarkedSurface.restrictClopen`: the marked surface on a closed and open part;
* `Canon.MarkedSurface.puncturedPartDiffeomorph`: its punctured surface as an open part of the
  punctured surface;
* `Canon.MarkedSurface.partPoint`: a point of it as a point of the punctured surface.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable (S : MarkedSurface) (W : Opens S.carrier) (hW : IsClosed (W : Set S.carrier))

/-- The marked surface on a closed and open part. -/
@[reducible]
def restrictClopen : MarkedSurface :=
  haveI : CompactSpace W := isCompact_iff_compactSpace.1 hW.isCompact
  { carrier := W
    orientation := S.orientation.restrict W
    marked := S.marked.preimage Subtype.val Subtype.val_injective.injOn }

/-- The part of the punctured surface over an open part of the surface. -/
def puncturedPart : Opens S.punctured :=
  ⟨Subtype.val ⁻¹' (W : Set S.carrier), W.isOpen.preimage continuous_subtype_val⟩

variable {S W}

lemma isClosed_puncturedPart (hW : IsClosed (W : Set S.carrier)) :
    IsClosed (S.puncturedPart W : Set S.punctured) :=
  hW.preimage continuous_subtype_val

lemma mem_marked_restrictClopen {x : W} :
    x ∈ (S.restrictClopen W hW).marked ↔ (x : S.carrier) ∈ S.marked :=
  Finset.mem_preimage (hf := Subtype.val_injective.injOn)

variable (S W)

/-- A point of the punctured part as a point of the punctured surface over the part. -/
def toPuncturedPart (x : (S.restrictClopen W hW).punctured) : S.puncturedPart W :=
  ⟨⟨x.1.1, fun h => x.2 ((mem_marked_restrictClopen hW).2 h)⟩, x.1.2⟩

/-- A point of the punctured surface over the part as a point of the punctured part. -/
def ofPuncturedPart (y : S.puncturedPart W) : (S.restrictClopen W hW).punctured :=
  ⟨⟨y.1.1, y.2⟩, fun h => y.1.2 ((mem_marked_restrictClopen hW).1 h)⟩

lemma contMDiff_toPuncturedPart :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (S.toPuncturedPart W hW) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 <| (ContMDiff.subtypeVal_comp_iff _ _).1 <|
    show ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ((Subtype.val : W → S.carrier) ∘
      (Subtype.val : (S.restrictClopen W hW).punctured → W)) from
    (contMDiff_subtype_val (n := ∞)).comp (contMDiff_subtype_val (n := ∞))

lemma contMDiff_ofPuncturedPart :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (S.ofPuncturedPart W hW) :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 <| (ContMDiff.subtypeVal_comp_iff W _).1 <|
    show ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ((Subtype.val : S.punctured → S.carrier) ∘
      (Subtype.val : S.puncturedPart W → S.punctured)) from
    (contMDiff_subtype_val (n := ∞)).comp (contMDiff_subtype_val (n := ∞))

/-- The punctured surface of a closed and open part is the part of the punctured surface over
it. -/
def puncturedPartDiffeomorph :
    (S.restrictClopen W hW).punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.puncturedPart W where
  toFun := S.toPuncturedPart W hW
  invFun := S.ofPuncturedPart W hW
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := S.contMDiff_toPuncturedPart W hW
  contMDiff_invFun := S.contMDiff_ofPuncturedPart W hW

/-- In the preferred charts the identification has the identity as its differential. -/
lemma mfderiv_puncturedPartDiffeomorph (x : (S.restrictClopen W hW).punctured) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) (S.puncturedPartDiffeomorph W hW) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  set φ := S.puncturedPartDiffeomorph W hW
  have hd : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
      [IsManifold (𝓡∂ 2) ∞ M] (V : Opens M) (y : V),
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → M) y := fun V y =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  have hφ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ x := φ.contMDiff.mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp x (hd S.punctured _) ((hd (S.puncturedPart W) _).comp x hφ)
  have h₂ := mfderiv_comp x (hd (S.puncturedPart W) _) hφ
  have h₃ := mfderiv_comp x (hd W _) (hd (S.restrictClopen W hW).punctured x)
  rw [h₂, mfderiv_subtypeVal_opens, mfderiv_subtypeVal_opens] at h₁
  rw [mfderiv_subtypeVal_opens, mfderiv_subtypeVal_opens] at h₃
  exact h₁.symm.trans h₃

lemma isOrientationPreserving_puncturedPartDiffeomorph :
    IsOrientationPreserving (S.restrictClopen W hW).puncturedOrientation
      (S.puncturedOrientation.restrict (S.puncturedPart W))
      (S.puncturedPartDiffeomorph W hW) := fun x => by
  set φ := S.puncturedPartDiffeomorph W hW
  have hd : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
      [IsManifold (𝓡∂ 2) ∞ M] (V : Opens M) (y : V),
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (Subtype.val : V → M) y := fun V y =>
    (contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)
  refine PreservesOrientationAt.of_comp_left
    (g := (Subtype.val : S.puncturedPart W → S.punctured)) (o'' := S.puncturedOrientation)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) ?_ (hd _ _)
    (φ.contMDiff.mdifferentiableAt (by simp))
  refine PreservesOrientationAt.of_comp_left (g := (Subtype.val : S.punctured → S.carrier))
    (o'' := S.orientation)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) ?_ (hd _ _)
    ((hd _ _).comp x (φ.contMDiff.mdifferentiableAt (by simp)))
  exact PreservesOrientationAt.comp (g := (Subtype.val : W → S.carrier))
    (f := (Subtype.val : (S.restrictClopen W hW).punctured → W))
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _)
    (ManifoldOrientation.isOrientationPreserving_restrict _ _ _) (hd _ _) (hd _ _)

variable {S W}

variable (S W) in
/-- A point of the punctured surface of a part as a point of the punctured surface. -/
def partPoint (x : (S.restrictClopen W hW).punctured) : S.punctured :=
  (S.puncturedPartDiffeomorph W hW x).1

lemma partPoint_mem (x : (S.restrictClopen W hW).punctured) :
    (S.partPoint W hW x : S.carrier) ∈ W := x.1.2

lemma isEmbedding_partPoint : Topology.IsEmbedding (S.partPoint W hW) :=
  (S.puncturedPart W).isOpen.isOpenEmbedding_subtypeVal.isEmbedding.comp
    (S.puncturedPartDiffeomorph W hW).toHomeomorph.isEmbedding

lemma isClosedEmbedding_partPoint : Topology.IsClosedEmbedding (S.partPoint W hW) :=
  (isClosed_puncturedPart hW).isClosedEmbedding_subtypeVal.comp
    (S.puncturedPartDiffeomorph W hW).toHomeomorph.isClosedEmbedding

lemma contMDiff_partPoint : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (S.partPoint W hW) :=
  (contMDiff_subtype_val (n := ∞)).comp (S.puncturedPartDiffeomorph W hW).contMDiff

lemma isOrientationPreserving_partPoint :
    IsOrientationPreserving (S.restrictClopen W hW).puncturedOrientation S.puncturedOrientation
      (S.partPoint W hW) :=
  (ManifoldOrientation.isOrientationPreserving_restrict _ _).comp
    (S.isOrientationPreserving_puncturedPartDiffeomorph W hW)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
    ((S.puncturedPartDiffeomorph W hW).mdifferentiable (by simp))

lemma mem_boundary_restrictClopen {x : W} :
    x ∈ (S.restrictClopen W hW).boundary ↔ (x : S.carrier) ∈ S.boundary :=
  (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val

/-- The boundary component of a point of the part lies in the part. -/
lemma connectedComponentIn_boundary_subset (hW : IsClosed (W : Set S.carrier)) {x : S.carrier}
    (hx : x ∈ W) : connectedComponentIn S.boundary x ⊆ W := fun y hy =>
  isPreconnected_connectedComponentIn.subset_isClopen ⟨hW, W.isOpen⟩
    ⟨x, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩), hx⟩ hy

/-- A part of a punctured bordered or closed surface is punctured bordered or closed. -/
lemma isPuncturedBordered_or_boundary_eq_empty_restrictClopen
    (h : S.IsPuncturedBordered ∨ S.boundary = ∅) :
    (S.restrictClopen W hW).IsPuncturedBordered ∨ (S.restrictClopen W hW).boundary = ∅ := by
  rcases h with ⟨-, h⟩ | h
  · rcases (S.restrictClopen W hW).marked.eq_empty_or_nonempty with he | hne
    · refine .inr (eq_empty_iff_forall_notMem.2 fun x hx => ?_)
      obtain ⟨p, hp, hpx⟩ := h _ ((mem_boundary_restrictClopen hW).1 hx)
      have hm := (mem_marked_restrictClopen hW (x := ⟨p, connectedComponentIn_boundary_subset hW
        x.2 hpx⟩)).2 hp
      rw [he] at hm
      exact absurd hm (Finset.notMem_empty _)
    · refine .inl ⟨hne, fun x hx => ?_⟩
      have hx' := (mem_boundary_restrictClopen hW).1 hx
      obtain ⟨p, hp, hpx⟩ := h _ hx'
      have hpW := connectedComponentIn_boundary_subset hW x.2 hpx
      refine ⟨⟨p, hpW⟩, (mem_marked_restrictClopen hW).2 hp, ?_⟩
      have hpre : IsPreconnected
          ((Subtype.val : W → S.carrier) ⁻¹' connectedComponentIn S.boundary (x : S.carrier)) := by
        refine (Topology.IsInducing.subtypeVal.isPreconnected_image).1 ?_
        refine Eq.mpr (congrArg IsPreconnected (image_preimage_eq_of_subset fun z hz =>
          ⟨⟨z, connectedComponentIn_boundary_subset hW x.2 hz⟩, rfl⟩)) ?_
        exact isPreconnected_connectedComponentIn
      exact hpre.subset_connectedComponentIn (mem_connectedComponentIn hx')
        (fun z hz => (mem_boundary_restrictClopen hW).2 (connectedComponentIn_subset _ _ hz)) hpx
  · refine .inr (eq_empty_iff_forall_notMem.2 fun x hx => ?_)
    simpa [h] using (mem_boundary_restrictClopen hW).1 hx

/-- A point that follows a point of the part on a boundary edge lies in the part. -/
lemma BoundaryPrecedes.mem_iff (hW : IsClosed (W : Set S.carrier)) {x y : S.carrier}
    (h : S.BoundaryPrecedes x y) : x ∈ W ↔ y ∈ W := by
  obtain ⟨γ, s, t, hγ, h0, hst, h1, rfl, rfl, -⟩ := h
  have hc : IsPreconnected (γ '' Ioo 0 1) := isPreconnected_Ioo.image γ hγ.continuousOn
  exact ⟨fun hs => hc.subset_isClopen ⟨hW, W.isOpen⟩
      ⟨_, ⟨s, ⟨h0, hst.trans h1⟩, rfl⟩, hs⟩ ⟨t, ⟨h0.trans hst, h1⟩, rfl⟩,
    fun ht => hc.subset_isClopen ⟨hW, W.isOpen⟩
      ⟨_, ⟨t, ⟨h0.trans hst, h1⟩, rfl⟩, ht⟩ ⟨s, ⟨h0, hst.trans h1⟩, rfl⟩⟩

lemma isPositiveBoundaryVector_restrictClopen_iff {x : W} {v : EuclideanSpace ℝ (Fin 2)} :
    (S.restrictClopen W hW).IsPositiveBoundaryVector x v ↔
      S.IsPositiveBoundaryVector (x : S.carrier) v := by
  refine and_congr (mem_boundary_restrictClopen hW) (and_congr Iff.rfl ?_)
  obtain ⟨_, hiff⟩ := ManifoldOrientation.isOrientationPreserving_restrict S.orientation W x
  refine (hiff _).trans (Iff.of_eq ?_)
  refine congrArg (Canon.IsPositiveFrame (S.orientation.orient (x : S.carrier))) (funext fun i
      => ?_)
  exact DFunLike.congr_fun (mfderiv_subtypeVal_opens W x) _

/-- The orders along the boundary edges of a part are those of the surface. -/
lemma boundaryPrecedes_restrictClopen_iff {x y : W} :
    (S.restrictClopen W hW).BoundaryPrecedes x y ↔
      S.BoundaryPrecedes (x : S.carrier) (y : S.carrier) := by
  have hvel : ∀ {γ : ℝ → W} {u : ℝ}, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Ioo 0 1) → u ∈ Ioo (0 : ℝ) 1 →
      mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun r => (γ r : S.carrier)) u (1 : ℝ) =
        mfderiv 𝓘(ℝ) (𝓡∂ 2) γ u (1 : ℝ) := by
    intro γ u hγ hu
    rw [show (fun r => (γ r : S.carrier)) = Subtype.val ∘ γ from rfl,
      mfderiv_comp u ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (((hγ u hu).contMDiffAt (isOpen_Ioo.mem_nhds hu)).mdifferentiableAt (by simp))]
    exact DFunLike.congr_fun (mfderiv_subtypeVal_opens W (γ u)) _
  constructor
  · rintro ⟨γ, s, t, hγ, h0, hst, h1, rfl, rfl, hm⟩
    refine ⟨fun r => (γ r : S.carrier), s, t,
      (contMDiff_subtype_val (n := ∞)).comp_contMDiffOn hγ, h0, hst, h1, rfl, rfl, fun u hu => ?_⟩
    obtain ⟨hm₁, hm₂⟩ := hm u hu
    refine ⟨fun h => hm₁ ((mem_marked_restrictClopen hW).2 h), ?_⟩
    rw [hvel hγ hu]
    exact (isPositiveBoundaryVector_restrictClopen_iff hW).1 hm₂
  · rintro ⟨γ, s, t, hγ, h0, hst, h1, hs, ht, hm⟩
    classical
    have hin : ∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ W := fun u hu =>
      (isPreconnected_Ioo.image γ hγ.continuousOn).subset_isClopen (t := (W : Set S.carrier))
        ⟨hW, W.isOpen⟩ ⟨_, ⟨s, ⟨h0, hst.trans h1⟩, hs⟩, x.2⟩ ⟨u, hu, rfl⟩
    let δ : ℝ → W := fun r => if h : r ∈ Ioo (0 : ℝ) 1 then ⟨γ r, hin r h⟩ else x
    have hδ : ∀ r ∈ Ioo (0 : ℝ) 1, (δ r : S.carrier) = γ r := fun r hr => by simp only [δ,
        dif_pos hr]
    have hδs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ δ (Ioo 0 1) := fun u hu =>
      ((ContMDiffAt.subtypeVal_comp_iff W δ u).1
        (((hγ u hu).contMDiffAt (isOpen_Ioo.mem_nhds hu)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => hδ r
              hr))).contMDiffWithinAt
    refine ⟨δ, s, t, hδs, h0, hst, h1,
      Subtype.ext ((hδ s ⟨h0, hst.trans h1⟩).trans hs),
      Subtype.ext ((hδ t ⟨h0.trans hst, h1⟩).trans ht), fun u hu => ?_⟩
    obtain ⟨hm₁, hm₂⟩ := hm u hu
    refine ⟨fun h => hm₁ (hδ u hu ▸ (mem_marked_restrictClopen hW).1 h), ?_⟩
    refine (isPositiveBoundaryVector_restrictClopen_iff hW).2 ?_
    have hev : (fun r => (δ r : S.carrier)) =ᶠ[𝓝 u] γ :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hu) fun r hr => hδ r hr
    rw [← hvel hδs hu, hev.mfderiv_eq]
    show S.IsPositiveBoundaryVector (δ u : S.carrier) _
    rw [hδ u hu]
    exact hm₂

end Canon.MarkedSurface

end
