import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedUnion
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Clopen

/-!
# The part of a ribbon graph in a clopen set, by what it covers

The pieces of a closed ribbon graph in a clopen set form a graph, which covers what the whole graph
covers in the set. A map that carries one closed graph onto another carries the part in a clopen
set onto the part in the corresponding one, whichever graphs cover these parts.

## Main results

* `Canon.ClosedEmbeddedRibbonGraph.exists_strandsAlong_eq`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.restrict_clopen`, `restrict_clopen_of_contMDiffOn`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

namespace EmbeddedRibbonGraph

variable {P L : EmbeddedRibbonGraph κ Coupon I M} {U : Set M}
  (fL : Fin P.numLoops ≃ {i // (L.loop i 0).proj ∈ U})
  (fE : Fin P.numEdges ≃ {i // (L.edge i 0).proj ∈ U})
  (fC : Fin P.numCoupons ≃ {c // L.coupon c 0 ∈ U})

omit [FiniteDimensional ℝ E] in
/-- Pieces of a graph that are those in a clopen set cover what the graph covers there. -/
theorem strandsAlong_of_pieces (hU : IsClopen U) (hl : ∀ i, P.loop i = L.loop (fL i))
    (he : ∀ i, P.edge i = L.edge (fE i)) (hlc : ∀ i, P.loopColour i = L.loopColour (fL i))
    (hec : ∀ i, P.edgeColour i = L.edgeColour (fE i)) :
    P.strandsAlong I id univ = L.strandsAlong I id U := by
  let σ : P.Strand → L.Strand := Sum.map (fun i ↦ (fL i).1) fun i ↦ (fE i).1
  have hb : ∀ e, P.band e = L.band (σ e) := by
    rintro (i | i)
    exacts [hl i, he i]
  have hd : ∀ e, P.domain e = L.domain (σ e) := by rintro (i | i) <;> rfl
  have hc : ∀ e, P.curve e = L.curve (σ e) := fun e ↦ funext fun t ↦ by simp only [curve, hb]
  have hcol : ∀ e, P.strandColour e = L.strandColour (σ e) := by
    rintro (i | i)
    exacts [hlc i, hec i]
  have hv : ∀ e, P.velocity e = L.velocity (σ e) := fun e ↦ funext fun t ↦ by
    rw [velocity, velocity, hd, hc]
  have hmem : ∀ e, ∀ t ∈ L.domain e, L.curve e t ∈ U ↔ L.curve e 0 ∈ U := by
    rintro (i | i) t ht
    exacts [L.loop_proj_mem_iff hU i t, L.edge_proj_mem_iff hU i ht]
  have key : ∀ e t, ((P.strandColour e,
      ⟨id (P.curve e t), differential I I id (P.curve e t) (P.band e t).2⟩,
      (fun a : ℝ ↦ a • differential I I id (P.curve e t) (P.velocity e t)) '' Ioi 0) :
        κ × TangentBundle I M × Set E) = (L.strandColour (σ e),
      ⟨id (L.curve (σ e) t), differential I I id (L.curve (σ e) t) (L.band (σ e) t).2⟩,
      (fun a : ℝ ↦ a • differential I I id (L.curve (σ e) t) (L.velocity (σ e) t)) '' Ioi 0) :=
    fun e t ↦ by
      rw [hcol e, hv e]
      exact congrArg (fun b : ℝ → TangentBundle I M ↦ ((L.strandColour (σ e),
        ⟨id (b t).proj, differential I I id (b t).proj (b t).2⟩,
        (fun a : ℝ ↦ a • differential I I id (b t).proj (L.velocity (σ e) t)) '' Ioi 0) :
          κ × TangentBundle I M × Set E)) (hb e)
  ext q
  constructor
  · rintro ⟨e, t, ht, -, rfl⟩
    rw [hd e] at ht
    refine ⟨σ e, t, ht, (hmem _ t ht).2 ?_, ?_⟩
    · rcases e with i | i
      exacts [(fL i).2, (fE i).2]
    · exact key e t
  · rintro ⟨e, t, ht, hU', rfl⟩
    obtain ⟨e', rfl⟩ : ∃ e', σ e' = e := by
      have h0 := (hmem e t ht).1 hU'
      rcases e with i | i
      · exact ⟨.inl (fL.symm ⟨i, h0⟩), by simp [σ]⟩
      · exact ⟨.inr (fE.symm ⟨i, h0⟩), by simp [σ]⟩
    exact ⟨e', t, (hd e').symm ▸ ht, trivial, (key e' t).symm⟩

omit [FiniteDimensional ℝ E] in
/-- Pieces of a graph that are those in a clopen set have the coupons that lie there. -/
theorem couponsAlong_of_pieces (hU : IsClopen U) (hc : ∀ c, P.coupon c = L.coupon (fC c))
    (hcl : ∀ c, P.label c = L.label (fC c)) :
    P.couponsAlong id = L.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ U} := by
  ext q
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨⟨fC c, Prod.ext (hcl c).symm (funext fun p ↦ ?_)⟩, fun p ↦ ?_⟩
    · exact (congrFun (hc c) p).symm
    · show P.coupon c p ∈ U
      rw [hc c]
      exact (L.coupon_apply_mem_iff hU _ p.2).2 (fC c).2
  · rintro ⟨⟨c, rfl⟩, h⟩
    obtain ⟨c', hc'⟩ := fC.surjective ⟨c, h ⟨0, left_mem_Icc.2 zero_le_one⟩⟩
    obtain rfl : (fC c').1 = c := congrArg Subtype.val hc'
    exact ⟨c', Prod.ext (hcl c') (funext fun p ↦ congrFun (hc c') p)⟩

end EmbeddedRibbonGraph

omit [FiniteDimensional ℝ E] in
/-- A closed graph in a clopen set covers what a given closed graph covers there. -/
theorem ClosedEmbeddedRibbonGraph.exists_strandsAlong_eq
    (L : ClosedEmbeddedRibbonGraph κ Coupon I M) {U : Set M} (hU : IsClopen U) :
    ∃ P : ClosedEmbeddedRibbonGraph κ Coupon I M, P.1.image = L.1.image ∩ U ∧
      P.1.strandsAlong I id univ = L.1.strandsAlong I id U ∧
      P.1.couponsAlong id = L.1.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ U} := by
  obtain ⟨P, fL, fE, fC, hPU, hl, he, hc, hlc, hec, hcl⟩ := L.exists_part hU
  refine ⟨P, Subset.antisymm (subset_inter ?_ hPU) ?_,
    EmbeddedRibbonGraph.strandsAlong_of_pieces fL fE hU hl he hlc hec,
    EmbeddedRibbonGraph.couponsAlong_of_pieces fC hU hc hcl⟩
  · rintro x (hx | hx)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      rcases e with i | i
      · show (P.1.loop i t).proj ∈ _
        rw [hl i]
        exact .inl (mem_iUnion.2 ⟨.inl (fL i), t, trivial, rfl⟩)
      · show (P.1.edge i t).proj ∈ _
        rw [he i]
        exact .inl (mem_iUnion.2 ⟨.inr (fE i), t, ht, rfl⟩)
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      rw [hc c]
      exact .inr (mem_iUnion.2 ⟨_, p, hp, rfl⟩)
  · rintro x ⟨hx | hx, hxU⟩
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      rcases e with i | i
      · obtain ⟨j, hj⟩ := fL.surjective ⟨i, (L.1.loop_proj_mem_iff hU i t).1 hxU⟩
        refine .inl (mem_iUnion.2 ⟨.inl j, t, trivial, ?_⟩)
        show (P.1.loop j t).proj = _
        rw [hl j, hj]
        rfl
      · obtain ⟨j, hj⟩ := fE.surjective ⟨i, (L.1.edge_proj_mem_iff hU i ht).1 hxU⟩
        refine .inl (mem_iUnion.2 ⟨.inr j, t, ht, ?_⟩)
        show (P.1.edge j t).proj = _
        rw [he j, hj]
        rfl
    · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := fC.surjective ⟨c, (L.1.coupon_apply_mem_iff hU c hp).1 hxU⟩
      refine .inr (mem_iUnion.2 ⟨j, p, hp, ?_⟩)
      rw [hc j, hj]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A map, smooth and immersive near a closed graph, that carries it onto another carries a graph
covering the part in a clopen set onto one covering the part in the corresponding set. -/
theorem EmbeddedRibbonGraph.IsCarriedBy.restrict_clopen_of_contMDiffOn [T2Space M] [T2Space N]
    {L : EmbeddedRibbonGraph κ Coupon I M} {L' : EmbeddedRibbonGraph κ Coupon J N}
    (hL : L.numEnds = 0) (hL' : L'.numEnds = 0) {f : M → N} {O : Set M} (hO : IsOpen O)
    (hLO : L.image ⊆ O) (hf : ContMDiffOn I J ∞ f O)
    (hfi : ∀ x ∈ L.image, Injective (differential I J f x))
    (h : IsCarriedBy f L L') {U : Set M} {U' : Set N} (hU : IsClopen U) (hU' : IsClopen U')
    (hfU : ∀ x ∈ L.image, f x ∈ U' ↔ x ∈ U)
    {P : EmbeddedRibbonGraph κ Coupon I M} {P' : EmbeddedRibbonGraph κ Coupon J N}
    (hs : P.strandsAlong I id univ = L.strandsAlong I id U)
    (hc : P.couponsAlong id = L.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ U})
    (hs' : P'.strandsAlong J id univ = L'.strandsAlong J id U')
    (hc' : P'.couponsAlong id = L'.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ U'}) :
    IsCarriedBy f P P' := by
  obtain ⟨Q, fL, fE, fC, -, hl, he, hq, hlc, hec, hcl⟩ :=
    ClosedEmbeddedRibbonGraph.exists_part ⟨L, hL⟩ hU
  obtain ⟨Q', gL, gE, gC, -, hl', he', hq', hlc', hec', hcl'⟩ :=
    ClosedEmbeddedRibbonGraph.exists_part ⟨L', hL'⟩ hU'
  have hPQ : IsCarriedBy id P Q.1 := isCarriedBy_id_of_strandsAlong_eq
    (hs.trans (strandsAlong_of_pieces fL fE hU hl he hlc hec).symm)
    (hc.trans (couponsAlong_of_pieces fC hU hq hcl).symm)
  have hQP : IsCarriedBy id Q'.1 P' := isCarriedBy_id_of_strandsAlong_eq
    ((strandsAlong_of_pieces gL gE hU' hl' he' hlc' hec').trans hs'.symm)
    ((couponsAlong_of_pieces gC hU' hq' hcl').trans hc'.symm)
  have hQL : Q.1.image ⊆ L.image := by
    rintro x (hx | hx) <;> obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    · rcases e with i | i
      · exact .inl (mem_iUnion.2 ⟨.inl (fL i), t, trivial,
          congrArg (fun b : ℝ → TangentBundle I M ↦ (b t).proj) (hl i).symm⟩)
      · exact .inl (mem_iUnion.2 ⟨.inr (fE i), t, ht,
          congrArg (fun b : ℝ → TangentBundle I M ↦ (b t).proj) (he i).symm⟩)
    · exact .inr (mem_iUnion.2 ⟨fC e, t, ht, (congrFun (hq e) t).symm⟩)
  suffices hQQ : IsCarriedBy f Q.1 Q'.1 by
    have hid : ∀ (y : N) (w : E'), (differential J J id y w : E') = w := fun y w ↦ by
      rw [differential, mfderiv_id]
      rfl
    have hPf : IsCarriedBy f P Q'.1 := hPQ.trans_of_contMDiffOn
      (fun _ _ ↦ mdifferentiableAt_id) hO (hQL.trans hLO) hf (fun y hy ↦ hfi y (hQL hy)) hQQ
    have hPL : P.image ⊆ L.image := by
      rw [← image_id P.image, hPQ.image_eq]
      exact hQL
    exact hPf.trans_of_contMDiffOn (g := id)
      (fun x hx ↦ ((hf.contMDiffAt (hO.mem_nhds (hLO (hPL hx)))).mdifferentiableAt (by simp)))
      isOpen_univ (subset_univ _) contMDiffOn_id
      (fun y _ a b e ↦ (hid y a).symm.trans (e.trans (hid y b))) hQP
  clear hPQ hQP hs hc hs' hc'
  obtain ⟨eL, eE, eC, hLc, hEc, hCl, hsq, hlp, heg⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hLU : ∀ i, (L.loop i 0).proj ∈ U ↔ (L'.loop (eL i) 0).proj ∈ U' := fun i ↦ by
    obtain ⟨ρ, F, H, -⟩ := hlp i
    rw [← hfU _ (L.loop_mem_image i 0),
      show f (L.loop i 0).proj = (L'.loop (eL i) (ρ.toFun 0)).proj from H.1 0 trivial,
      L'.loop_proj_mem_iff hU']
  have hEU : ∀ i, (L.edge i 0).proj ∈ U ↔ (L'.edge (eE i) 0).proj ∈ U' := fun i ↦ by
    obtain ⟨ρ, F, H⟩ := heg i
    rw [← hfU _ (L.edge_mem_image i h0),
      show f (L.edge i 0).proj = (L'.edge (eE i) (ρ.toFun 0)).proj from H.1 0 h0, ρ.map_zero]
  have hCU : ∀ c, L.coupon c 0 ∈ U ↔ L'.coupon (eC c) 0 ∈ U' := fun c ↦ by
    obtain ⟨ρ, -, hb, -, hp⟩ := hsq c
    have hz : (0 : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := left_mem_Icc.2 zero_le_one
    rw [← hfU _ (L.coupon_mem_image c hz), hp 0 hz, L'.coupon_apply_mem_iff hU' _ (hb.mapsTo hz)]
  let dL := fL.trans ((eL.subtypeEquiv hLU).trans gL.symm)
  let dE := fE.trans ((eE.subtypeEquiv hEU).trans gE.symm)
  let dC := fC.trans ((eC.subtypeEquiv hCU).trans gC.symm)
  have hdL : ∀ i, (gL (dL i)).1 = eL (fL i) := fun i ↦ by simp [dL]
  have hdE : ∀ i, (gE (dE i)).1 = eE (fE i) := fun i ↦ by simp [dE]
  have hdC : ∀ c, (gC (dC c)).1 = eC (fC c) := fun c ↦ by simp [dC]
  refine ⟨dL, dE, dC, fun i ↦ ?_, fun i ↦ ?_, fun c ↦ ?_, fun c ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hlc', hdL, hlc]
    exact hLc _
  · rw [hec', hdE, hec]
    exact hEc _
  · rw [hcl', hdC, hcl]
    exact hCl _
  · obtain ⟨ρ, hρ, hb, hfix, hp⟩ := hsq (fC c)
    refine ⟨ρ, hρ, hb, by rw [hcl]; exact hfix, fun p hpI ↦ ?_⟩
    rw [hq, hq', hdC]
    exact hp p hpI
  · obtain ⟨ρ, F, H, hper⟩ := hlp (fL i)
    exact ⟨ρ, F, CarriesStrand.congr (T := L) (T' := L') (e := .inl (fL i).1)
      (e' := .inl (eL (fL i).1)) (A := Q.1) (A' := Q'.1) (e₁ := .inl i) (e₁' := .inl (dL i))
      (hl i) rfl ((hl' (dL i)).trans (congrArg L'.loop (hdL i))) rfl H, hper⟩
  · obtain ⟨ρ, F, H⟩ := heg (fE i)
    exact ⟨ρ, F, CarriesStrand.congr (T := L) (T' := L') (e := .inr (fE i).1)
      (e' := .inr (eE (fE i).1)) (A := Q.1) (A' := Q'.1) (e₁ := .inr i) (e₁' := .inr (dE i))
      (he i) rfl ((he' (dE i)).trans (congrArg L'.edge (hdE i))) rfl H⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A map that carries one closed graph onto another carries a closed graph covering the part in a
clopen set onto one covering the part in the corresponding set. -/
theorem EmbeddedRibbonGraph.IsCarriedBy.restrict_clopen [T2Space M] [T2Space N]
    {L : EmbeddedRibbonGraph κ Coupon I M} {L' : EmbeddedRibbonGraph κ Coupon J N}
    (hL : L.numEnds = 0) (hL' : L'.numEnds = 0) {f : M → N} (hf : ContMDiff I J ∞ f)
    (hfi : ∀ x, Injective (differential I J f x))
    (h : IsCarriedBy f L L') {U : Set M} {U' : Set N} (hU : IsClopen U) (hU' : IsClopen U')
    (hfU : ∀ x, f x ∈ U' ↔ x ∈ U)
    {P : EmbeddedRibbonGraph κ Coupon I M} {P' : EmbeddedRibbonGraph κ Coupon J N}
    (hs : P.strandsAlong I id univ = L.strandsAlong I id U)
    (hc : P.couponsAlong id = L.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ U})
    (hs' : P'.strandsAlong J id univ = L'.strandsAlong J id U')
    (hc' : P'.couponsAlong id = L'.couponsAlong id ∩ {q | ∀ p, q.2 p ∈ U'}) :
    IsCarriedBy f P P' :=
  h.restrict_clopen_of_contMDiffOn hL hL' isOpen_univ (subset_univ _) hf.contMDiffOn
    (fun x _ ↦ hfi x) hU hU' (fun x _ ↦ hfU x) hs hc hs' hc'

end Canon

end
