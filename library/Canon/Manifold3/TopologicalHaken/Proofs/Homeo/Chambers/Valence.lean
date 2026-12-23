/-
In a least mirror surface the walls of a region lead to two labels.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorLeast

/-!
# Relabelling a region

When all regions beside one region of a mirror surface have one label, and this lies in the sets
at the boundary points of the region, the region takes that label and its walls are deleted.  So
in a surface of least measure this does not happen.

## Main results

* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.false_of_one_label`: there are two labels beside
  each region.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open Canon (Labelling Piece TwoSidedCut manifoldBoundary)
open Canon.TreeSplitting (NoInversion)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

namespace MirrorSurface

/-- **Beside a region there are two labels.**  In a least mirror surface no region with a wall
has all its neighbours of one label that lies in the sets at the boundary points of the
region. -/
theorem IsLeast.false_of_one_label [T2Space M] [CompactSpace M] {S : MirrorSurface T B}
    (hS : S.IsLeast) (hinv : NoInversion (FundamentalGroup M x₀) T) (C : TwoSidedCut M)
    (hC : C.surface = S.surface) (R : Piece x₀ C.surfaceᶜ) (w : V)
    (hR : ∃ e : Piece x₀ C.surface, C.minus e = R ∨ C.plus e = R)
    (hside : ∀ e : Piece x₀ C.surface,
      (C.minus e = R → S.regionLabel C hC (C.plus e) = w) ∧
        (C.plus e = R → S.regionLabel C hC (C.minus e) = w))
    (hB : ∀ x (hx : x ∈ C.surfaceᶜ) (hb : x ∈ manifoldBoundary 3 M) p,
      Piece.of hx p = R → w ∈ B.toFun x hb p) : False := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  have := C.locallyPathConnectedSpace_surface
  set reg := S.regionLabel C hC
  have hreg : ∀ (g : FundamentalGroup M x₀) P, reg (g • P) = g • reg P := S.regionLabel_smul C hC
  have hadj : ∀ e, T.Adj (reg (C.minus e)) (reg (C.plus e)) := fun e =>
    S.regionLabel_adj C hC (hS.regionLabel_ne C hC e)
  -- what fixes the region fixes the label beside it
  have hfix : ∀ k : FundamentalGroup M x₀, k • R = R → k • w = w := fun k hk => by
    obtain ⟨e, he | he⟩ := hR
    · rw [← (hside e).1 he, ← hreg, ← C.plus_smul]
      exact ((hside _).1 (by rw [C.minus_smul, he, hk])).trans ((hside e).1 he).symm
    · rw [← (hside e).2 he, ← hreg, ← C.minus_smul]
      exact ((hside _).2 (by rw [C.plus_smul, he, hk])).trans ((hside e).2 he).symm
  -- the new labels
  let f : Piece x₀ C.surfaceᶜ → V := fun P =>
    if h : ∃ g : FundamentalGroup M x₀, g • R = P then h.choose • w else reg P
  have hfR : ∀ {g : FundamentalGroup M x₀} {P}, g • R = P → f P = g • w := fun {g P} hg => by
    have h : ∃ g' : FundamentalGroup M x₀, g' • R = P := ⟨g, hg⟩
    simp only [f, dif_pos h]
    have hk := hfix (g⁻¹ * h.choose) (by rw [mul_smul, h.choose_spec, ← hg, inv_smul_smul])
    rwa [mul_smul, inv_smul_eq_iff] at hk
  have hf : ∀ (g : FundamentalGroup M x₀) P, f (g • P) = g • f P := fun g P => by
    by_cases h : ∃ k : FundamentalGroup M x₀, k • R = P
    · obtain ⟨k, hk⟩ := h
      rw [hfR (g := g * k) (by rw [mul_smul, hk]), hfR hk, mul_smul]
    · have h' : ¬ ∃ k : FundamentalGroup M x₀, k • R = g • P := fun ⟨k, hk⟩ =>
        h ⟨g⁻¹ * k, by rw [mul_smul, hk, inv_smul_smul]⟩
      simp only [f, dif_neg h, dif_neg h']
      exact hreg g P
  let orbit : Piece x₀ C.surfaceᶜ → Prop := fun P => ∃ g : FundamentalGroup M x₀, g • R = P
  -- a wall at the orbit has the label beside the region on both sides
  have hwall : ∀ e, (orbit (C.minus e) ∨ orbit (C.plus e)) →
      f (C.minus e) = f (C.plus e) ∧
        (f (C.plus e) = reg (C.minus e) ∨ f (C.plus e) = reg (C.plus e)) := fun e he => by
    have hboth : ¬ (orbit (C.minus e) ∧ orbit (C.plus e)) := by
      rintro ⟨⟨g, hg⟩, ⟨k, hk⟩⟩
      have h1 : reg (C.plus e) = g • w := by
        rw [← (hside (g⁻¹ • e)).1 (by rw [C.minus_smul, ← hg, inv_smul_smul]), C.plus_smul, hreg,
          smul_inv_smul]
      have h2 : reg (C.minus e) = k • w := by
        rw [← (hside (k⁻¹ • e)).2 (by rw [C.plus_smul, ← hk, inv_smul_smul]), C.minus_smul, hreg,
          smul_inv_smul]
      have ha : T.Adj (reg R) w := by
        have := hadj (g⁻¹ • e)
        rwa [C.minus_smul, C.plus_smul, hreg, hreg, h1, inv_smul_smul, ← hg, hreg,
          inv_smul_smul] at this
      rw [← hk, hreg] at h1
      rw [← hg, hreg] at h2
      exact hinv (g⁻¹ * k) ha (by rw [mul_smul, h1, inv_smul_smul])
        (by rw [mul_smul, ← h2, inv_smul_smul])
    rcases he with ⟨g, hg⟩ | ⟨g, hg⟩
    · have hn : ¬ ∃ k : FundamentalGroup M x₀, k • R = C.plus e := fun h =>
        hboth ⟨⟨g, hg⟩, h⟩
      have h1 : f (C.plus e) = reg (C.plus e) := by simp only [f, dif_neg hn]
      refine ⟨?_, .inr h1⟩
      rw [h1, hfR hg, ← (hside (g⁻¹ • e)).1 (by rw [C.minus_smul, ← hg, inv_smul_smul]),
        C.plus_smul, hreg, smul_inv_smul]
    · have hn : ¬ ∃ k : FundamentalGroup M x₀, k • R = C.minus e := fun h =>
        hboth ⟨h, ⟨g, hg⟩⟩
      have h1 : f (C.minus e) = reg (C.minus e) := by simp only [f, dif_neg hn]
      have h2 : f (C.minus e) = f (C.plus e) := by
        rw [h1, hfR hg, ← (hside (g⁻¹ • e)).2 (by rw [C.plus_smul, ← hg, inv_smul_smul]),
          C.minus_smul, hreg, smul_inv_smul]
      exact ⟨h2, .inl (h2.symm.trans h1)⟩
  -- the walls at the orbit
  set D₀ : Set C.surface := {s | ∃ p : Path.Homotopic.Quotient x₀ (s : M),
    orbit (C.minus (Piece.of s.2 p)) ∨ orbit (C.plus (Piece.of s.2 p))}
  have hall : ∀ s ∈ D₀, ∀ q : Path.Homotopic.Quotient x₀ ((s : C.surface) : M),
      orbit (C.minus (Piece.of s.2 q)) ∨ orbit (C.plus (Piece.of s.2 q)) := by
    rintro s ⟨q₀, hq₀⟩ q
    obtain ⟨k, rfl⟩ := Canon.exists_loop_trans_eq q₀ q
    rw [show Piece.of s.2 (k.toPath.trans q₀) = k⁻¹ • Piece.of s.2 q₀ by
      rw [Piece.smul_of, inv_inv], C.minus_smul, C.plus_smul]
    exact hq₀.imp (fun ⟨g, hg⟩ => ⟨k⁻¹ * g, by rw [mul_smul, hg]⟩)
      fun ⟨g, hg⟩ => ⟨k⁻¹ * g, by rw [mul_smul, hg]⟩
  have hjoin : ∀ s t : C.surface, Joined s t → s ∈ D₀ → t ∈ D₀ := fun s t ⟨η⟩ ⟨p, hp⟩ =>
    ⟨p.trans (qmk (η.map continuous_subtype_val)),
      by rwa [Piece.of_trans s.2 t.2 p _ fun u => (η u).2]⟩
  have hD₀ : IsClopen D₀ := by
    refine ⟨isOpen_compl_iff.1 ?_, ?_⟩ <;> refine isOpen_iff_mem_nhds.2 fun s hs =>
      Filter.mem_of_superset ((IsOpen.pathComponent s).mem_nhds (mem_pathComponent_self s))
        fun t ht => ?_
    · exact fun ht' => hs (hjoin t s (Joined.symm ht) ht')
    · exact hjoin s t ht hs
  set D : Set M := Subtype.val '' D₀
  have hpre : (Subtype.val ⁻¹' D : Set C.surface) = D₀ :=
    preimage_image_eq D₀ Subtype.val_injective
  have hsurf : IsClosed C.surface := C.isCompact.isClosed
  have hD : IsClosed D := hsurf.isClosedMap_subtype_val _ hD₀.1
  obtain ⟨L, hL⟩ := C.exists_labelling_compl_diff (hpre ▸ hD₀.2) f hf fun y hy hyD q =>
    (hwall _ (hall ⟨y, hy⟩ (hpre ▸ hyD) q)).1
  -- the closed set that changes
  set K : Set M := D ∪ {x | ∃ (hx : x ∈ C.surfaceᶜ) (p : Path.Homotopic.Quotient x₀ x),
    orbit (Piece.of hx p)}
  have hK : IsClosed K := by
    refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    by_cases hxS : x ∈ C.surface
    · have hxD : (⟨x, hxS⟩ : C.surface) ∉ D₀ := fun h => hx (.inl ⟨_, h, rfl⟩)
      refine Filter.mem_of_superset ((C.isOpenEmbedding.isOpenMap _
        (hD₀.1.isOpen_compl.preimage continuous_fst)).mem_nhds
          ⟨(⟨x, hxS⟩, 0), hxD, C.collar_zero _⟩) ?_
      rintro _ ⟨⟨s, t⟩, hs, rfl⟩ (⟨s', hs', hss⟩ | ⟨hout, p, hp⟩)
      · have ht : t = 0 := C.collar_mem_surface_iff.1 (hss ▸ s'.2)
        subst ht
        rw [C.collar_zero] at hss
        exact hs (Subtype.ext hss ▸ hs')
      · have ht : t ≠ 0 := fun h => hout (C.collar_mem_surface_iff.2 h)
        refine hs ⟨p.trans (C.out s t).symm, ?_⟩
        rcases lt_or_gt_of_ne ht with h | h
        · exact .inl (show orbit (C.side (neg_ne_zero.2 one_ne_zero) (C.edgeAt p)) by
            rwa [C.side_edgeAt _ ht (by linarith)])
        · exact .inr (show orbit (C.side one_ne_zero (C.edgeAt p)) by
            rwa [C.side_edgeAt _ ht (by linarith)])
    · refine Filter.mem_of_superset ((hsurf.isOpen_compl.pathComponentIn x).mem_nhds
        (mem_pathComponentIn_self hxS)) ?_
      rintro z hz (⟨s, -, rfl⟩ | ⟨hout, p, hp⟩)
      · exact JoinedIn.target_mem hz s.2
      · obtain ⟨η, hη⟩ := JoinedIn.symm hz
        refine hx (.inr ⟨hxS, p.trans (qmk η), ?_⟩)
        rwa [Piece.of_trans hout _ p η hη]
  have hKS : S.surface \ K = S.surface \ D := by
    ext y
    refine ⟨fun h => ⟨h.1, fun h' => h.2 (.inl h')⟩, fun h => ⟨h.1, ?_⟩⟩
    rintro (h' | ⟨hy, -⟩)
    exacts [h.2 h', hy (hC ▸ h.1)]
  obtain ⟨e, he⟩ := hR
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  have hxD : (⟨x, hx⟩ : C.surface) ∈ D₀ :=
    ⟨p, he.imp (fun h => ⟨1, by rw [one_smul, h]⟩) fun h => ⟨1, by rw [one_smul, h]⟩⟩
  have hrest : IsClosed (S.surface \ D) := by
    rw [← hC, show C.surface \ D = Subtype.val '' D₀ᶜ by
      rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]]
    exact hsurf.isClosedMap_subtype_val _ hD₀.2.isClosed_compl
  obtain ⟨hS', hlt⟩ := S.isSurface.surfaceMeasure_diff_lt_of_isClosed hD hrest
    ⟨x, hC ▸ hx, ⟨x, hx⟩, hxD, rfl⟩
  have hsub : (S.surface \ K)ᶜ ⊆ (C.surface \ D)ᶜ := by rw [hKS, hC]
  obtain ⟨S', hS'eq⟩ := S.exists_diff hK (hKS ▸ hS') (L.restrict hsub)
    (fun y hy' hy hyK q => by
      show L.toFun y _ q = _
      have hy2 : y ∈ C.surfaceᶜ := hC.symm ▸ hy
      rw [hL y hy2 q]
      have hn : ¬ ∃ g : FundamentalGroup M x₀, g • R = Piece.of hy2 q := fun h =>
        hyK (.inr ⟨hy2, q, h⟩)
      simp only [f, dif_neg hn]
      exact S.regionLabel_of C hC hy2 q)
    fun y hyK hb hy q => by
      show L.toFun y _ q ∈ _
      rcases hyK with ⟨s, hs, rfl⟩ | ⟨hout, p', g, hg⟩
      · have hwall' := hwall _ (hall s hs q)
        have hend : C.collar (s, 1) ∈ C.surfaceᶜ := fun h =>
          one_ne_zero (C.collar_mem_surface_iff.1 h)
        let η : Path (s : M) (C.collar (s, 1)) :=
          (C.fibrePath s 0 1).cast (C.collar_zero s).symm rfl
        have hηD : ∀ t, η t ∈ (C.surface \ D)ᶜ := fun t ht => by
          have ht' : C.fibrePath s 0 1 t ∈ C.surface := ht.1
          refine ht.2 ?_
          show C.fibrePath s 0 1 t ∈ D
          rw [C.fibrePath_apply] at ht' ⊢
          rw [C.collar_mem_surface_iff.1 ht', C.collar_zero]
          exact ⟨s, hs, rfl⟩
        rw [← L.map_path _ _ _ (fun h => hend h.1) q η hηD, hL _ hend]
        have hplus : Piece.of hend (q.trans (qmk η)) = C.plus (Piece.of s.2 q) := by
          show _ = C.side one_ne_zero (Piece.of s.2 q)
          rw [C.side_of]
          rfl
        rw [hplus]
        have hedge := S.edge_mem (s : M) (hC ▸ s.2) hb q
        rcases hwall'.2 with h | h <;> rw [h]
        · rcases S.regionLabel_side_mem C hC (neg_ne_zero.2 one_ne_zero) s.2 q with h1 | h1
          all_goals show S.regionLabel C hC (C.side _ _) ∈ _
          · rw [h1]; exact hedge.1
          · rw [h1]; exact hedge.2
        · rcases S.regionLabel_side_mem C hC one_ne_zero s.2 q with h1 | h1
          all_goals show S.regionLabel C hC (C.side _ _) ∈ _
          · rw [h1]; exact hedge.1
          · rw [h1]; exact hedge.2
      · obtain ⟨k, rfl⟩ := Canon.exists_loop_trans_eq p' q
        have hkg : (k⁻¹ * g) • R = Piece.of hout (k.toPath.trans p') := by
          rw [mul_smul, hg, Piece.smul_of, inv_inv]
        rw [hL y hout, hfR hkg]
        have hw := hB y hout hb ((k⁻¹ * g).toPath.trans (k.toPath.trans p')) (by
          rw [show Piece.of hout ((k⁻¹ * g).toPath.trans (k.toPath.trans p')) =
            (k⁻¹ * g)⁻¹ • Piece.of hout (k.toPath.trans p') by rw [Piece.smul_of, inv_inv],
            ← hkg, inv_smul_smul])
        rw [B.map_loop] at hw
        obtain ⟨v, hv, hvw⟩ := hw
        rw [← hvw, smul_inv_smul]
        exact hv
  exact hS.not_lt S' (by rw [hS'eq, hKS]; exact hlt)

end MirrorSurface

end LowDimensionalTopology.Chambers

end
