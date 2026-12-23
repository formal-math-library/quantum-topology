import Canon.Other.Proofs.Lemmas.Manifold.InverseWithin
import Canon.Other.Proofs.Lemmas.Skein.StateSumComposition
import Canon.Other.Proofs.Manifold.Surface.Cutting

/-!
# Away from the cuts of a cut surface

Away from the cuts a surface is the disjoint union of open parts of its pieces: the projections
have a smooth inverse there. So a chart whose range misses the cuts is the projection of a chart of
one piece, and a boundary point of a piece lies over the boundary or over a cut.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- An open ideal arc is closed in the punctured surface. -/
lemma IdealArc.isClosed_preimage_inner {S : MarkedSurface} (a : IdealArc S) :
    IsClosed ((Subtype.val : S.punctured → S.carrier) ⁻¹' a.inner) := by
  have h : (Subtype.val : S.punctured → S.carrier) ⁻¹' a.inner = Subtype.val ⁻¹' a.image := by
    ext x
    refine ⟨fun ⟨t, ht, e⟩ => ⟨t, Ioo_subset_Icc_self ht, e⟩, fun ⟨t, ht, e⟩ => ⟨t, ?_, e⟩⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact absurd (e ▸ a.zero_mem) x.2
    · exact absurd (e ▸ a.one_mem) x.2
    · exact h
  rw [h]
  exact (isCompact_Icc.image_of_continuousOn a.continuousOn).isClosed.preimage
    continuous_subtype_val

namespace SurfaceGluing

variable {S : MarkedSurface} (G : SurfaceGluing S)

/-- The points of the surface on no cut. -/
def offCut : Set S.punctured := {x | ∀ c, (x : S.carrier) ∉ (G.cutArc c).inner}

/-- An open cut is closed in the punctured surface. -/
lemma isClosed_preimage_inner (c : Fin G.numCuts) :
    IsClosed ((Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner) :=
  (G.cutArc c).isClosed_preimage_inner

/-- The complement of the cuts is open. -/
lemma isOpen_offCut : IsOpen G.offCut := by
  rw [show G.offCut =
    (⋃ c, (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner)ᶜ by
      ext; simp [offCut]]
  exact (isClosed_iUnion_of_finite G.isClosed_preimage_inner).isOpen_compl

variable {G}

/-- Over a point on no cut lies one point. -/
lemma eq_of_proj_eq {x y : Σ k, (G.piece k).punctured} (h : G.proj x.1 x.2 = G.proj y.1 y.2)
    (hx : G.proj x.1 x.2 ∈ G.offCut) : x = y :=
  G.injective_off_cut x y h hx

/-- Over a point on no cut lies one point of a piece. -/
lemma eq_of_proj_eq_same {k : Fin G.numPieces} {x y : (G.piece k).punctured}
    (h : G.proj k x = G.proj k y) (hx : G.proj k x ∈ G.offCut) : x = y :=
  eq_of_heq (Sigma.mk.inj (G.eq_of_proj_eq (x := ⟨k, x⟩) (y := ⟨k, y⟩) h hx)).2

variable (G)

/-- The point over a point on no cut, with a continuous choice. -/
lemma exists_section : ∃ σ : G.offCut → Σ k, (G.piece k).punctured,
    Continuous σ ∧ ∀ x, G.proj (σ x).1 (σ x).2 = x := by
  set q := G.offCut.restrictPreimage fun z : (Σ k, (G.piece k).punctured) => G.proj z.1 z.2
  have hq : IsQuotientMap q := G.isQuotientMap.restrictPreimage_isOpen G.isOpen_offCut
  have hinj : Injective q := fun x y h =>
    Subtype.ext (G.eq_of_proj_eq (congrArg Subtype.val h) x.2)
  let e := Equiv.ofBijective q ⟨hinj, hq.surjective⟩
  refine ⟨fun x => (e.symm x).1, continuous_subtype_val.comp (hq.continuous_iff.2 ?_),
    fun x => congrArg Subtype.val (e.apply_symm_apply x)⟩
  rw [show e.symm ∘ q = id from funext e.symm_apply_apply]
  exact continuous_id

/-- A connected space mapped off the cuts is mapped continuously into one piece. -/
theorem exists_lift {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    {f : X → S.punctured} (hf : Continuous f) (hoff : ∀ x, f x ∈ G.offCut) :
    ∃ k, ∃ f' : X → (G.piece k).punctured, Continuous f' ∧ ∀ x, G.proj k (f' x) = f x := by
  obtain ⟨σ, hσ, hproj⟩ := G.exists_section
  set g : X → Σ k, (G.piece k).punctured := fun x => σ ⟨f x, hoff x⟩
  have hg : Continuous g := hσ.comp (hf.subtype_mk hoff)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hk : ∀ x, (g x).1 = (g x₀).1 := fun x =>
    PreconnectedSpace.constant inferInstance
      ((continuous_sigma fun _ => continuous_const : Continuous
        (Sigma.fst : (Σ k, (G.piece k).punctured) → Fin G.numPieces)).comp hg)
  have hmem : ∀ x, ∃ y, g x = ⟨(g x₀).1, y⟩ := fun x => by
    rw [← hk x]; exact ⟨_, rfl⟩
  choose f' hf' using hmem
  refine ⟨_, f', ?_, fun x => ?_⟩
  · rw [(IsEmbedding.sigmaMk (σ := fun k => (G.piece k).punctured) (i := (g x₀).1)).continuous_iff,
      show Sigma.mk (g x₀).1 ∘ f' = g from funext fun x => (hf' x).symm]
    exact hg
  · have h := hproj ⟨f x, hoff x⟩
    rw [show σ ⟨f x, hoff x⟩ = ⟨(g x₀).1, f' x⟩ from hf' x] at h
    exact h

/-- The inverse of a projection away from the cuts, defined on an open part of the surface. -/
lemma exists_smooth_inverse (k : Fin G.numPieces) [Nonempty (G.piece k).punctured] :
    ∃ g : S.punctured → (G.piece k).punctured,
      IsOpen (G.proj k '' (G.proj k ⁻¹' G.offCut)) ∧
      ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ g (G.proj k '' (G.proj k ⁻¹' G.offCut)) ∧
      ∀ z, G.proj k z ∈ G.offCut → g (G.proj k z) = z := by
  obtain ⟨σ, hσ, hproj⟩ := G.exists_section
  set t := G.proj k '' (G.proj k ⁻¹' G.offCut) with ht
  have hsub : t ⊆ G.offCut := by rintro _ ⟨z, hz, rfl⟩; exact hz
  have hσk : ∀ z (hz : G.proj k z ∈ G.offCut), σ ⟨_, hz⟩ = ⟨k, z⟩ := fun z hz =>
    G.eq_of_proj_eq (hproj ⟨_, hz⟩) (by rw [hproj]; exact hz)
  have ht' : t = Subtype.val '' (σ ⁻¹' range (Sigma.mk k)) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨_, hz⟩, ⟨z, (hσk z hz).symm⟩, rfl⟩
    · rintro _ ⟨⟨y, hy⟩, ⟨z, hz⟩, rfl⟩
      have h := hproj ⟨y, hy⟩
      rw [← hz] at h
      exact ⟨z, show G.proj k z ∈ G.offCut from h ▸ hy, h⟩
  have hto : IsOpen t := ht' ▸
    G.isOpen_offCut.isOpenMap_subtype_val _ (isOpen_range_sigmaMk.preimage hσ)
  set g := invFunOn (G.proj k) (G.proj k ⁻¹' G.offCut) with hg
  have hinv : ∀ z, G.proj k z ∈ G.offCut → g (G.proj k z) = z := fun z hz =>
    eq_of_proj_eq_same (invFunOn_eq (f := G.proj k) (s := G.proj k ⁻¹' G.offCut) ⟨z, hz, rfl⟩)
      (by rw [invFunOn_eq (f := G.proj k) (s := G.proj k ⁻¹' G.offCut) ⟨z, hz, rfl⟩]; exact hz)
  have hgc : ContinuousOn g t := by
    rw [continuousOn_iff_continuous_domRestrict,
      (IsEmbedding.sigmaMk (σ := fun j => (G.piece j).punctured) (i := k)).continuous_iff]
    rw [show Sigma.mk k ∘ t.domRestrict g = fun y : t => σ ⟨y, hsub y.2⟩ from funext fun y => by
      obtain ⟨_, z, hz, rfl⟩ := y
      show (⟨k, g (G.proj k z)⟩ : Σ j, (G.piece j).punctured) = _
      rw [hinv z hz, hσk z hz]]
    exact hσ.comp (continuous_subtype_val.subtype_mk fun y => hsub y.2)
  refine ⟨g, hto, contMDiffOn_of_rightInvOn
    (G.isOpen_offCut.preimage (G.proj_contMDiff k).continuous)
    hto (G.proj_contMDiff k).contMDiffOn hgc ?_ ?_ fun y _ => (G.proj_orientation k _).bijective,
    hinv⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hinv z hz]
    exact hz
  · rintro _ ⟨z, hz, rfl⟩
    rw [hinv z hz]

variable {G}

/-- Away from the cuts a projection carries boundary points to boundary points. -/
lemma isBoundaryPoint_proj {k : Fin G.numPieces} {z : (G.piece k).punctured}
    (hz : (𝓡∂ 2).IsBoundaryPoint z) (hoff : G.proj k z ∈ G.offCut) :
    (𝓡∂ 2).IsBoundaryPoint (G.proj k z) := by
  have : Nonempty (G.piece k).punctured := ⟨z⟩
  obtain ⟨g, hto, hg, hgp⟩ := G.exists_smooth_inverse k
  by_contra hn
  have hgz := hgp z hoff
  have hd : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) g (G.proj k z) :=
    (hg.contMDiffAt (hto.mem_nhds (mem_image_of_mem _ hoff))).mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡∂ 2) (𝓡∂ 2) (g ∘ G.proj k) z = ContinuousLinearMap.id ℝ _ := by
    rw [Filter.EventuallyEq.mfderiv_eq (f := id)]
    · exact mfderiv_id
    · filter_upwards [(G.isOpen_offCut.preimage (G.proj_contMDiff k).continuous).mem_nhds hoff]
        with w hw using hgp w hw
  rw [mfderiv_comp z hd ((G.proj_contMDiff k).mdifferentiableAt (by simp))] at hcomp
  have hsurj : Surjective (mfderiv (𝓡∂ 2) (𝓡∂ 2) g (G.proj k z)) := fun v =>
    ⟨mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) z v, DFunLike.congr_fun hcomp v⟩
  have := hd.isInteriorPoint_of_surjective_mfderiv hsurj
    (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hn)
  rw [hgz] at this
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 this hz

/-- Off the cuts, points on one boundary edge of a piece lie over one boundary edge. -/
theorem sameBoundaryEdge_proj {k : Fin G.numPieces} {x y : (G.piece k).punctured}
    (h : Skein.SameBoundaryEdge x y) (hx : G.proj k x ∈ G.offCut) :
    Skein.SameBoundaryEdge (G.proj k x) (G.proj k y) := by
  set C := connectedComponentIn ((𝓡∂ 2).boundary (G.piece k).punctured) x with hC
  have hxB : x ∈ (𝓡∂ 2).boundary (G.piece k).punctured :=
    connectedComponentIn_nonempty_iff.1 ⟨y, h⟩
  have hCB : C ⊆ (𝓡∂ 2).boundary (G.piece k).punctured := connectedComponentIn_subset _ _
  have hpc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hcont := (G.proj_contMDiff k).continuous
  have hsub : ∀ w ∈ C, G.proj k w ∈ G.offCut := by
    intro w hw
    by_contra hwc
    obtain ⟨u, hu, hu₁, hu₂⟩ := isPreconnected_closed_iff.1 hpc
      (G.proj k ⁻¹' (𝓡∂ 2).boundary S.punctured) (G.proj k ⁻¹' G.offCutᶜ)
      (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).preimage hcont)
      (G.isOpen_offCut.isClosed_compl.preimage hcont)
      (fun v hv => (em (G.proj k v ∈ G.offCut)).imp
        (fun hvo => isBoundaryPoint_proj (hCB hv) hvo) id)
      ⟨x, mem_connectedComponentIn hxB, isBoundaryPoint_proj hxB hx⟩ ⟨w, hw, hwc⟩
    obtain ⟨c, hc⟩ : ∃ c, (G.proj k u : S.carrier) ∈ (G.cutArc c).inner := by
      simpa [offCut] using hu₂
    exact (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left (G.cutArc_isInterior c hc)
      ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hu₁)
  exact (hpc.image _ hcont.continuousOn).subset_connectedComponentIn
    (F := (𝓡∂ 2).boundary S.punctured) (mem_image_of_mem _ (mem_connectedComponentIn hxB))
    (image_subset_iff.2 fun w hw => isBoundaryPoint_proj (hCB hw) (hsub w hw))
    (mem_image_of_mem _ h)

end SurfaceGluing

end Canon

end
