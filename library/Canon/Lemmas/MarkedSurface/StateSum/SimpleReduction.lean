/-
Invariance of a state sum under isotopies of one of two diagrams: reduction to simple diagrams.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.Basic
import Canon.Lemmas.MarkedSurface.StateSum.Ring
import Canon.Lemmas.MarkedSurface.StateSum.ResolutionUnion
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.Crossings

/-!
# Reduction to simple diagrams

Let `K` and `L` be curve diagrams in general position on a marked surface, and let `L'` be
ambient isotopic to `L` and in general position with `K` as well.  The equality
`N (K ∪ L) = N (K ∪ L')` for a state sum `N` follows from its special case for diagrams without
crossings (`MarkedSurface.IsStateSum.union_eq_of_forall_simple`), by induction on the number of
crossings of `K` and of `L`:

* a crossing of `K` does not lie on `L` or on `L'`; it is resolved in a chart whose domain
  misses both, and the two resolutions of `K` are in general position with `L` and with `L'`;
* a crossing of `L` is resolved in a chart whose domain, and its image under the final
  homeomorphism of the isotopy, miss `K`; the homeomorphism carries the two resolutions of `L`
  to resolutions of `L'`, to which they are ambient isotopic by the same isotopy.

The step of the induction is `MarkedSurface.IsCrossing.exists_resolution_forall_inGeneralPosition`:
a crossing of a diagram is resolved away from a given closed set, and then every diagram inside
that closed set which is in general position with the diagram is in general position with its
two resolutions, the unions being the two resolutions of the union.
-/

open Set Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- General position is symmetric. -/
theorem inGeneralPosition_comm {K L : Set S} :
    InGeneralPosition M K L ↔ InGeneralPosition M L K := by
  unfold InGeneralPosition
  rw [transverse_comm, union_comm]

/-- A homeomorphism that fixes the marked points carries sets in general position to sets in
general position. -/
theorem InGeneralPosition.image_of_forall_eq {K L : Set S} (h : InGeneralPosition M K L)
    (g : S ≃ₜ S) (hg : ∀ x ∈ M, g x = x) : InGeneralPosition M (g '' K) (g '' L) := by
  refine ⟨h.1.image_of_forall_eq g hg, ?_⟩
  have h1 := h.2.image g
  rwa [image_marked_eq_of_fixed g hg, image_union] at h1

/-- A homeomorphism that fixes the marked points carries the two resolutions of a diagram at a
crossing to the two resolutions of the image diagram at the image of the crossing. -/
theorem IsResolution.image_of_forall_eq {K K₁ K₂ : Set S} {p : S}
    (h : IsResolution M K p K₁ K₂) (g : S ≃ₜ S) (hg : ∀ x ∈ M, g x = x) :
    IsResolution M (g '' K) (g p) (g '' K₁) (g '' K₂) := by
  have h1 := IsResolution.image g h
  rwa [image_marked_eq_of_fixed g hg] at h1

/-- A homeomorphism that fixes the marked points carries a crossing of a set to a crossing of
the image. -/
theorem IsCrossing.image_of_forall_eq {K : Set S} {p : S} (h : IsCrossing M K p) (g : S ≃ₜ S)
    (hg : ∀ x ∈ M, g x = x) : IsCrossing M (g '' K) (g p) := by
  refine ⟨mem_image_of_mem g h.1, fun hgp => h.2.1 ?_, h.2.2.image g⟩
  have h1 : g (g p) = g p := hg _ hgp
  rwa [← g.injective h1]

/-- Transversality to a set `K` depends only on the other set near `K`: if `K` is transverse to
`L` and `N` agrees with `L` outside a closed set that does not meet `K`, then `K` is transverse
to `N`. -/
theorem Transverse.congr_of_isClosed {K L N B : Set S} (h : Transverse M K L) (hB : IsClosed B)
    (hKB : ∀ x ∈ K, x ∉ B) (hiff : ∀ x ∉ B, (x ∈ N ↔ x ∈ L)) : Transverse M K N := by
  refine ⟨fun q hq hqM => ?_, fun q hq hqM => ?_⟩
  · obtain ⟨e, hqe, hq0, hKe, hLe⟩ := h.1 q ⟨hq.1, (hiff q (hKB q hq.1)).1 hq.2⟩ hqM
    refine ⟨e.restrOpen _ hB.isOpen_compl, ⟨hqe, hKB q hq.1⟩, hq0, ?_, ?_⟩
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hx, -⟩
      exact (image_inter_source_eq_iff e).1 hKe x hx
    · rw [image_inter_source_eq_iff]
      rintro x ⟨hx, hxB⟩
      exact (hiff x hxB).trans ((image_inter_source_eq_iff e).1 hLe x hx)
  · obtain ⟨U, hU, hKLU⟩ := h.2 q ⟨hq.1, (hiff q (hKB q hq.1)).1 hq.2⟩ hqM
    refine ⟨U, hU, ?_⟩
    rw [← hKLU]
    ext x
    constructor
    · rintro ⟨⟨hxK, hxN⟩, hxU⟩
      exact ⟨⟨hxK, (hiff x (hKB x hxK)).1 hxN⟩, hxU⟩
    · rintro ⟨⟨hxK, hxL⟩, hxU⟩
      exact ⟨⟨hxK, (hiff x (hKB x hxK)).2 hxL⟩, hxU⟩

/-- A set whose crossings are the crossings of a curve diagram `K` other than its crossing `p`
has fewer crossings than `K`. -/
theorem ncard_setOf_isCrossing_lt {K K₁ : Set S} {p : S} (hK : IsCurveDiagram M K)
    (hp : IsCrossing M K p) (h : ∀ q, IsCrossing M K₁ q ↔ IsCrossing M K q ∧ q ≠ p) :
    {q | IsCrossing M K₁ q}.ncard < {q | IsCrossing M K q}.ncard :=
  ncard_lt_ncard ⟨fun q hq => ((h q).1 hq).1, fun hsub => ((h p).1 (hsub hp)).2 rfl⟩
    hK.finite_crossings

variable [T2Space S]

/-- **Resolving a crossing away from a closed set.**  Let the marked points form a closed set,
let `q` be a crossing of `L` and let `F` be a closed set that does not contain `q`.  Then `L`
has two resolutions `N₁`, `N₂` at `q` such that every set `K` inside `F` which is in general
position with `L` is in general position with `N₁` and with `N₂`, and `K ∪ N₁`, `K ∪ N₂` are
the two resolutions of `K ∪ L` at `q`. -/
theorem IsCrossing.exists_resolution_forall_inGeneralPosition (hM : IsClosed M) {L F : Set S}
    {q : S} (hq : IsCrossing M L q) (hF : IsClosed F) (hqF : q ∉ F) :
    ∃ N₁ N₂ : Set S, IsResolution M L q N₁ N₂ ∧ ∀ K ⊆ F, InGeneralPosition M K L →
      InGeneralPosition M K N₁ ∧ InGeneralPosition M K N₂ ∧
        IsResolution M (K ∪ L) q (K ∪ N₁) (K ∪ N₂) := by
  obtain ⟨L₁, L₂, hres⟩ := hq.exists_resolution hM
  obtain ⟨g, N₁, N₂, hgF, hqg, hq0, hD, hMg, hLg, hN₁, hN₂, hout₁, hout₂⟩ :=
    hres.exists_disjoint hF hqF
  refine ⟨N₁, N₂, ⟨g, hqg, hq0, hD, hMg, hLg, hN₁, hN₂, hout₁, hout₂⟩, fun K hKF hKL => ?_⟩
  have hgK : ∀ x ∈ g.source, x ∉ K := fun x hx hxK => disjoint_left.1 hgF hx (hKF hxK)
  have hunion : ∀ {A : Set S} {X : Set ℂ}, g '' (A ∩ g.source) = X ∩ g.target →
      g '' ((K ∪ A) ∩ g.source) = X ∩ g.target := by
    intro A X hA
    rw [image_inter_source_eq_iff] at hA ⊢
    intro x hx
    rw [← hA x hx]
    exact ⟨fun hxu => hxu.resolve_left (hgK x hx), Or.inr⟩
  have hNu : IsResolution M (K ∪ L) q (K ∪ N₁) (K ∪ N₂) :=
    ⟨g, hqg, hq0, hD, hMg, hunion hLg, hunion hN₁, hunion hN₂,
      by rw [union_sdiff_distrib, union_sdiff_distrib, hout₁],
      by rw [union_sdiff_distrib, union_sdiff_distrib, hout₂]⟩
  have hclosed : IsClosed (g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1}) :=
    (isCompact_square.image_of_continuousOn (g.continuousOn_symm.mono hD)).isClosed
  have hKB : ∀ x ∈ K, x ∉ g.symm '' {z : ℂ | |z.re| + |z.im| ≤ 1} := by
    rintro x hxK ⟨z, hz, rfl⟩
    exact hgK _ (g.map_target (hD hz)) hxK
  exact ⟨⟨hKL.1.congr_of_isClosed hclosed hKB fun x hx =>
      mem_resolution_iff_of_notMem g hLg hN₁ hout₁ hx, hNu.isCurveDiagram_left hKL.2⟩,
    ⟨hKL.1.congr_of_isClosed hclosed hKB fun x hx =>
      mem_resolution_iff_of_notMem g hLg hN₂ hout₂ hx, hNu.isCurveDiagram_right hKL.2⟩, hNu⟩

/-- **Reduction to simple diagrams.**  Let `N` be a state sum on a Hausdorff space with finitely
many marked points.  If `N (K ∪ L) = N (K ∪ L')` whenever `K` and `L` are diagrams without
crossings, `L'` is ambient isotopic to `L`, and `K` is in general position with `L` and with
`L'`, then the same holds for all curve diagrams `K` and `L`. -/
theorem IsStateSum.union_eq_of_forall_simple (hM : M.Finite)
    {N : Set S → StateModule M} (hN : IsStateSum M N)
    (h0 : ∀ K L L' : Set S, IsSimpleDiagram M K → IsSimpleDiagram M L →
      AmbientIsotopic M L L' → InGeneralPosition M K L → InGeneralPosition M K L' →
        N (K ∪ L) = N (K ∪ L'))
    {K L L' : Set S} (hK : IsCurveDiagram M K) (hL : IsCurveDiagram M L)
    (hLL' : AmbientIsotopic M L L') (hKL : InGeneralPosition M K L)
    (hKL' : InGeneralPosition M K L') : N (K ∪ L) = N (K ∪ L') := by
  have hMc : IsClosed M := hM.isClosed
  suffices key : ∀ n : ℕ, ∀ K L L' : Set S, IsCurveDiagram M K → IsCurveDiagram M L →
      AmbientIsotopic M L L' → InGeneralPosition M K L → InGeneralPosition M K L' →
      {p | IsCrossing M K p}.ncard + {p | IsCrossing M L p}.ncard = n →
        N (K ∪ L) = N (K ∪ L') from key _ K L L' hK hL hLL' hKL hKL' rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K L L' hK hL hLL' hKL hKL' hn
  by_cases hcK : ∃ p, IsCrossing M K p
  · -- a crossing of `K`, resolved away from `L` and `L'`
    obtain ⟨p, hp⟩ := hcK
    have hL' : IsCurveDiagram M L' := hLL'.isCurveDiagram hL
    have hpL : p ∉ L := (transverse_comm.1 hKL.1).notMem_of_planarAt_cross hp.2.1 hp.2.2
    have hpL' : p ∉ L' := (transverse_comm.1 hKL'.1).notMem_of_planarAt_cross hp.2.1 hp.2.2
    obtain ⟨N₁, N₂, hres, hall⟩ := hp.exists_resolution_forall_inGeneralPosition hMc
      (hL.isCompact.isClosed.union hL'.isCompact.isClosed) (fun h => h.elim hpL hpL')
    obtain ⟨hg₁, hg₂, hr⟩ := hall L subset_union_left (inGeneralPosition_comm.1 hKL)
    obtain ⟨hg₁', hg₂', hr'⟩ := hall L' subset_union_right (inGeneralPosition_comm.1 hKL')
    have e1 : N (L ∪ K) = N (L ∪ N₁) + N (L ∪ N₂) :=
      hN.resolution _ _ _ p (inGeneralPosition_comm.1 hKL).2 hg₁.2 hg₂.2 hr
    have e2 : N (L' ∪ K) = N (L' ∪ N₁) + N (L' ∪ N₂) :=
      hN.resolution _ _ _ p (inGeneralPosition_comm.1 hKL').2 hg₁'.2 hg₂'.2 hr'
    have hlt₁ : {x | IsCrossing M N₁ x}.ncard + {x | IsCrossing M L x}.ncard < n := by
      have := ncard_setOf_isCrossing_lt hK hp hres.isCrossing_left
      omega
    have hlt₂ : {x | IsCrossing M N₂ x}.ncard + {x | IsCrossing M L x}.ncard < n := by
      have := ncard_setOf_isCrossing_lt hK hp hres.isCrossing_right
      omega
    have i1 := ih _ hlt₁ N₁ L L' (hres.isCurveDiagram_left hK) hL hLL'
      (inGeneralPosition_comm.1 hg₁) (inGeneralPosition_comm.1 hg₁') rfl
    have i2 := ih _ hlt₂ N₂ L L' (hres.isCurveDiagram_right hK) hL hLL'
      (inGeneralPosition_comm.1 hg₂) (inGeneralPosition_comm.1 hg₂') rfl
    rw [union_comm K L, union_comm K L', e1, e2, union_comm L N₁, union_comm L N₂,
      union_comm L' N₁, union_comm L' N₂, i1, i2]
  · by_cases hcL : ∃ q, IsCrossing M L q
    · -- a crossing of `L`, resolved away from `K` and from the inverse image of `K`
      obtain ⟨q, hq⟩ := hcL
      obtain ⟨h, hcont, hzero, hfix, rfl⟩ := hLL'
      have hsymm : ∀ x ∈ M, (h 1).symm x = x := fun x hx => by
        rw [Homeomorph.symm_apply_eq, hfix 1 x hx]
      have hs : ∀ A : Set S, (h 1).symm '' (h 1 '' A) = A := fun A =>
        (h 1).toEquiv.symm_image_image A
      have hs' : ∀ A : Set S, h 1 '' ((h 1).symm '' A) = A := fun A =>
        (h 1).toEquiv.image_symm_image A
      have hqK : q ∉ K := hKL.1.notMem_of_planarAt_cross hq.2.1 hq.2.2
      have hq' : IsCrossing M (h 1 '' L) (h 1 q) := hq.image_of_forall_eq (h 1) (hfix 1)
      have hqK' : h 1 q ∉ K := hKL'.1.notMem_of_planarAt_cross hq'.2.1 hq'.2.2
      have hKc : IsClosed K := hK.isCompact.isClosed
      have hF : IsClosed (K ∪ (h 1).symm '' K) :=
        hKc.union ((h 1).symm.isClosed_image.2 hKc)
      have hqF : q ∉ K ∪ (h 1).symm '' K := by
        rintro (hqK'' | ⟨k, hk, hkq⟩)
        · exact hqK hqK''
        · rw [Homeomorph.symm_apply_eq] at hkq
          exact hqK' (hkq ▸ hk)
      obtain ⟨N₁, N₂, hres, hall⟩ := hq.exists_resolution_forall_inGeneralPosition hMc hF hqF
      obtain ⟨hg₁, hg₂, hr⟩ := hall K subset_union_left hKL
      have hKL'' : InGeneralPosition M ((h 1).symm '' K) L := by
        have h1 := hKL'.image_of_forall_eq (h 1).symm hsymm
        rwa [hs] at h1
      obtain ⟨hg₁', hg₂', hr'⟩ := hall ((h 1).symm '' K) subset_union_right hKL''
      have hg₁'' : InGeneralPosition M K (h 1 '' N₁) := by
        have h1 := hg₁'.image_of_forall_eq (h 1) (hfix 1)
        rwa [hs'] at h1
      have hg₂'' : InGeneralPosition M K (h 1 '' N₂) := by
        have h1 := hg₂'.image_of_forall_eq (h 1) (hfix 1)
        rwa [hs'] at h1
      have hr'' : IsResolution M (K ∪ h 1 '' L) (h 1 q) (K ∪ h 1 '' N₁) (K ∪ h 1 '' N₂) := by
        have h1 := hr'.image_of_forall_eq (h 1) (hfix 1)
        rwa [image_union, image_union, image_union, hs'] at h1
      have e1 : N (K ∪ L) = N (K ∪ N₁) + N (K ∪ N₂) :=
        hN.resolution _ _ _ q hKL.2 hg₁.2 hg₂.2 hr
      have e2 : N (K ∪ h 1 '' L) = N (K ∪ h 1 '' N₁) + N (K ∪ h 1 '' N₂) :=
        hN.resolution _ _ _ (h 1 q) hKL'.2 hg₁''.2 hg₂''.2 hr''
      have hlt₁ : {x | IsCrossing M K x}.ncard + {x | IsCrossing M N₁ x}.ncard < n := by
        have := ncard_setOf_isCrossing_lt hL hq hres.isCrossing_left
        omega
      have hlt₂ : {x | IsCrossing M K x}.ncard + {x | IsCrossing M N₂ x}.ncard < n := by
        have := ncard_setOf_isCrossing_lt hL hq hres.isCrossing_right
        omega
      rw [e1, e2, ih _ hlt₁ K N₁ (h 1 '' N₁) hK (hres.isCurveDiagram_left hL)
        ⟨h, hcont, hzero, hfix, rfl⟩ hg₁ hg₁'' rfl, ih _ hlt₂ K N₂ (h 1 '' N₂) hK
        (hres.isCurveDiagram_right hL) ⟨h, hcont, hzero, hfix, rfl⟩ hg₂ hg₂'' rfl]
    · -- no crossings: the hypothesis
      exact h0 K L L' ⟨hK, fun p hp => hcK ⟨p, hp⟩⟩ ⟨hL, fun q hq => hcL ⟨q, hq⟩⟩ hLL' hKL hKL'

end MarkedSurface
