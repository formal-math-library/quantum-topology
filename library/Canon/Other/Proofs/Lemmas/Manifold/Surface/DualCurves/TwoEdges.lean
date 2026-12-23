import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandCover
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CyclicBetween
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DualCurves.Cut
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCover
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Cover

/-!
# Two edges with one stabiliser

If two lifts of essential circles at one vertex of the tree of dual circles have one stabiliser,
there are no others at this vertex: in the covering of the stabiliser both lifts close up to
circles of one class, so what lies between them has compact closure, and the outer side of a
third circle in it would be compact too.

## Main results

* `Canon.DualCurves.exists_sideLift`: a lift of a band with the vertex on a given side.
* `Canon.DualCurves.eq_or_eq_of_stabilizer_eq`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon.DualCurves

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {E : Type} [TopologicalSpace E] {p : E → M} {V : Type*} {T : SimpleGraph V} {w₀ : E}
  [MulAction (FundamentalGroup M (p w₀)) V] (C : DualCurves T (p w₀)) (hp : IsUniversalCover p)

/-- A piece of the circles at a vertex is the middle line of a lift of a band, and the vertex is
on one side of it. -/
theorem exists_sideLift [LocallyPathConnectedSpace E] {v : Piece (p w₀) C.cut.surfaceᶜ}
    {e : Piece (p w₀) C.cut.surface} (h : C.cut.minus e = v ∨ C.cut.plus e = v) :
    ∃ (c : Fin C.card) (a : ℝ) (B : C(ℝ × ℝ, E)), (a = 1 ∨ a = -1) ∧
      (∀ q, p (B q) = C.band c q) ∧ (∀ x, B (x, 0) ∈ hp.pieceSet w₀ e) ∧
      ∀ x s, 0 < a * s → B (x, s) ∈ hp.pieceSet w₀ v := by
  have := hp.simplyConnectedSpace
  obtain ⟨w, hw, hwe⟩ := hp.exists_pieceAt_eq w₀ e
  obtain ⟨⟨c, x₁⟩, hcx : C.band c (x₁, 0) = p w⟩ := C.exists_apply_zero_eq hw
  obtain ⟨B, ⟨hB1, hB⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨C.band c, (C.isAnnularBand c).contMDiff.continuous⟩ (x₁, 0) w hcx.symm
  replace hB : ∀ q, p (B q) = C.band c q := congrFun hB
  have hcore : ∀ x, p (B (x, 0)) ∈ C.cut.surface := fun x => by
    rw [hB]; exact C.apply_zero_mem c x
  have he : ∀ x, B (x, 0) ∈ hp.pieceSet w₀ e := fun x => ⟨hcore x, by
    rw [← hwe]
    refine ((hp.pieceAt_eq_iff w₀ hw (hcore x)).2 ?_).symm
    refine ⟨((Path.segment x₁ x).map (f := fun t => B (t, 0))
      (B.continuous.comp (by fun_prop))).cast hB1.symm rfl, fun t => hcore _⟩⟩
  obtain ⟨a, ha, ha', hv⟩ : ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∃ ha' : a ≠ 0, C.cut.side ha' e = v := by
    rcases h with h | h
    exacts [⟨-1, .inr rfl, _, h⟩, ⟨1, .inl rfl, _, h⟩]
  refine ⟨c, a, B, ha, hB, he, fun x s hs => ?_⟩
  have hx : C.band c (x, 0) ∈ C.cut.surface := C.apply_zero_mem c x
  have hR : ∀ r, p (B (x, r)) ∈ range C.cut.collar := fun r =>
    ⟨(⟨C.band c (x, 0), hx⟩, r), (C.cut_collar_band c x r hx).trans (hB (x, r)).symm⟩
  have hS : p (B (x, s)) ∈ C.cut.surfaceᶜ := fun h0 => right_ne_zero_of_mul hs.ne'
    ((C.band_mem_iff c x s).1 (hB (x, s) ▸ h0))
  have hheight : C.cut.height (B (x, s)) (hR s) = s := by
    have h1 : C.cut.collar (C.cut.coord ⟨p (B (x, s)), hR s⟩) =
        C.cut.collar (⟨C.band c (x, 0), hx⟩, s) :=
      (C.cut.collar_coord _).trans ((hB (x, s)).trans (C.cut_collar_band c x s hx).symm)
    exact congrArg Prod.snd (C.cut.isOpenEmbedding.injective h1)
  have hedge : C.cut.edgeOver hp w₀ (B (x, s)) (hR s) = e := by
    obtain ⟨h0, hh0⟩ := he x
    rw [← hh0, ← C.cut.edgeOver_of_mem hp w₀ h0, TwoSidedCut.edgeOver, TwoSidedCut.edgeOver,
      ← hp.pathClass_trans w₀ (B (x, 0)) (B (x, s)),
      hp.pathClass_eq ((Path.segment (0 : ℝ) s).map (f := fun r => B (x, r))
        (B.continuous.comp (by fun_prop)))]
    exact C.cut.collarLabelling.map_path _ _ _ _ _ _ fun t => hR _
  refine ⟨hS, ?_⟩
  rw [C.cut.pieceAt_eq_side hp w₀ ha' (hR s) hS (by rwa [hheight]), hedge, hv]

variable [IsManifold (𝓡 2) ∞ M] [ConnectedSpace M]

/-- Two lifts of essential circles at one vertex with one stabiliser are all that lie there. -/
theorem eq_or_eq_of_stabilizer_eq (o : ManifoldOrientation (𝓡 2) M) (hp : IsUniversalCover p)
    (hess : ∀ c, ¬ (C.coreLoop c).Homotopic (Path.refl _))
    {v : Piece (p w₀) C.cut.surfaceᶜ} {e₁ e₂ e₃ : Piece (p w₀) C.cut.surface}
    (h₁ : C.cut.minus e₁ = v ∨ C.cut.plus e₁ = v) (h₂ : C.cut.minus e₂ = v ∨ C.cut.plus e₂ = v)
    (h₃ : C.cut.minus e₃ = v ∨ C.cut.plus e₃ = v) (hne : e₁ ≠ e₂)
    (hstab : MulAction.stabilizer (FundamentalGroup M (p w₀)) e₁ =
      MulAction.stabilizer (FundamentalGroup M (p w₀)) e₂) : e₃ = e₁ ∨ e₃ = e₂ := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hp.simplyConnectedSpace
  have hpc := hp.isCoveringMap
  have : LocallyPathConnectedSpace E :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hpc.isLocalHomeomorph
  have hq₀ := isQuotientCoveringMap_deckTransformations hpc hp.surjective
  obtain ⟨c₁, a₁, B₁, ha₁, hB₁, hl₁, hv₁⟩ := C.exists_sideLift hp h₁
  obtain ⟨c₂, a₂, B₂, ha₂, hB₂, hl₂, hv₂⟩ := C.exists_sideLift hp h₂
  obtain ⟨c₃, a₃, B₃, ha₃, hB₃, hl₃, hv₃⟩ := C.exists_sideLift hp h₃
  have hpos : ∀ {a : ℝ}, a = 1 ∨ a = -1 → 0 < a * a := by rintro a (rfl | rfl) <;> norm_num
  have hinj : ∀ (c : Fin C.card) (B : C(ℝ × ℝ, E)), (∀ q, p (B q) = C.band c q) → Injective B :=
    fun c B hB => (C.isAnnularBand c).injective_lift hpc hp.surjective
      (fun n hn => C.natAbs_eq_one_of_zpow_eq_coreLoop o c (hess c) hn) B hB
  -- pieces and the homeomorphisms over the base
  have hfix : ∀ {A : Set M} {u : Piece (p w₀) A} {δ : deckTransformations p} {z : E},
      z ∈ hp.pieceSet w₀ u → δ • z ∈ hp.pieceSet w₀ u → hp.deckLoop w₀ δ • u = u := by
    rintro A u δ z ⟨hz, rfl⟩ ⟨hz', he⟩
    rw [← hp.pieceAt_deck w₀ δ z hz hz', he]
  have hmove : ∀ {A : Set M} {u u' : Piece (p w₀) A} {δ : deckTransformations p} {z : E},
      z ∈ hp.pieceSet w₀ u → hp.deckLoop w₀ δ • u = u' → δ • z ∈ hp.pieceSet w₀ u' := by
    rintro A u u' δ z ⟨hz, rfl⟩ rfl
    exact ⟨(δ.2 z).symm ▸ hz, hp.pieceAt_deck w₀ δ z hz _⟩
  -- a line is a whole piece of what lies over the circles
  have hline : ∀ (c : Fin C.card) (B : C(ℝ × ℝ, E)), (∀ q, p (B q) = C.band c q) →
      ∀ {e : Piece (p w₀) C.cut.surface}, B (0, 0) ∈ hp.pieceSet w₀ e →
      ∀ z ∈ hp.pieceSet w₀ e, ∃ x, B (x, 0) = z := by
    rintro c B hB e ⟨h0, hB0⟩ z ⟨hz, hze⟩
    obtain ⟨Γ, hΓ⟩ := (hp.pieceAt_eq_iff w₀ h0 hz).1 (hB0.trans hze.symm)
    have hzero : ∀ (d : Fin C.card) (B' : C(ℝ × ℝ, E)), (∀ q, p (B' q) = C.band d q) →
        ∀ t q, B' q = Γ t → q.2 = 0 := fun d B' hB' t q hq => by
      have : C.band d q ∈ bandCores C.band := by
        have : p (Γ t) ∈ bandCores C.band := hΓ t
        rwa [← hq, hB'] at this
      exact (C.band_mem_iff d q.1 q.2).1 this
    have hclopen : IsClopen (Γ ⁻¹' range B) := by
      refine ⟨isClosed_iff_clusterPt.2 fun t ht => ?_,
        ((C.isAnnularBand c).isOpenMap_lift hpc B hB).isOpen_range.preimage Γ.continuous⟩
      obtain ⟨⟨d, y⟩, hdy : C.band d (y, 0) = p (Γ t)⟩ := C.exists_apply_zero_eq (hΓ t)
      obtain ⟨B', ⟨hB'y, hB'⟩, -⟩ := hpc.existsUnique_continuousMap_lifts
        ⟨C.band d, (C.isAnnularBand d).contMDiff.continuous⟩ (y, 0) (Γ t) hdy.symm
      replace hB' : ∀ q, p (B' q) = C.band d q := congrFun hB'
      have hnhds : Γ ⁻¹' range B' ∈ 𝓝 t :=
        (((C.isAnnularBand d).isOpenMap_lift hpc B' hB').isOpen_range.preimage
          Γ.continuous).mem_nhds ⟨(y, 0), hB'y⟩
      obtain ⟨t', ⟨q', hq'⟩, q, hq⟩ := (clusterPt_iff_nonempty.1 ht hnhds (mem_principal_self _))
      obtain rfl : d = c := by
        by_contra hne
        refine disjoint_left.1 (C.pairwise_disjoint hne) ⟨q', rfl⟩ ⟨q, ?_⟩
        rw [← hB' q', ← hB q, hq, hq']
      obtain ⟨n, -, hn⟩ := (C.isAnnularBand d).exists_int_of_lift_eq hpc B' B hB' hB
        (hq'.trans hq.symm)
      exact ⟨(y, 0) + ((n : ℝ), 0), (hn _).symm.trans hB'y⟩
    have huniv : Γ ⁻¹' range B = univ :=
      hclopen.eq_univ ⟨0, (0, 0), Γ.source.symm⟩
    obtain ⟨⟨x, s⟩, hq⟩ : Γ 1 ∈ range B := huniv.ge (mem_univ _)
    obtain rfl : s = 0 := hzero c B hB 1 (x, s) hq
    exact ⟨x, hq.trans Γ.target⟩
  obtain ⟨δ₁, hδ₁⟩ := (C.isAnnularBand c₁).exists_deck hpc B₁ hB₁
  obtain ⟨δ₂, hδ₂⟩ := (C.isAnnularBand c₂).exists_deck hpc B₂ hB₂
  obtain ⟨δ₃, hδ₃⟩ := (C.isAnnularBand c₃).exists_deck hpc B₃ hB₃
  have hd₁ : hp.deckLoop w₀ δ₁ • e₁ = e₁ :=
    hfix (hl₁ 0) (by rw [hδ₁]; simpa using hl₁ 1)
  have hd₂ : hp.deckLoop w₀ δ₂ • e₂ = e₂ :=
    hfix (hl₂ 0) (by rw [hδ₂]; simpa using hl₂ 1)
  have hd₁₂ : hp.deckLoop w₀ δ₁ • e₂ = e₂ :=
    MulAction.mem_stabilizer_iff.1 (hstab ▸ MulAction.mem_stabilizer_iff.2 hd₁)
  have hd₂₁ : hp.deckLoop w₀ δ₂ • e₁ = e₁ :=
    MulAction.mem_stabilizer_iff.1 (hstab.symm ▸ MulAction.mem_stabilizer_iff.2 hd₂)
  have hfree : ∀ {g g' : deckTransformations p} {z : E}, g • z = g' • z → g = g' :=
    fun h => hq₀.isCancelSMul.right_cancel _ _ _ h
  obtain ⟨n₁, hn₁⟩ : ∃ n : ℤ, δ₁ • B₂ (0, 0) = B₂ ((n : ℝ), 0) := by
    obtain ⟨x, hx⟩ := hline c₂ B₂ hB₂ (hl₂ 0) _ (hmove (hl₂ 0) hd₁₂)
    obtain ⟨n, -, hall⟩ := (C.isAnnularBand c₂).exists_int_of_smul_lift hpc B₂ hB₂ hx.symm
    exact ⟨n, by simpa using hall (0, 0)⟩
  have hδ₂H : δ₂ ∈ Subgroup.zpowers δ₁ := by
    obtain ⟨x, hx⟩ := hline c₁ B₁ hB₁ (hl₁ 0) _ (hmove (hl₁ 0) hd₂₁)
    obtain ⟨n, -, hall⟩ := (C.isAnnularBand c₁).exists_int_of_smul_lift hpc B₁ hB₁ hx.symm
    exact ⟨n, hfree (z := B₁ (0, 0)) (by
      rw [IsAnnularBand.zpow_deck_smul B₁ hδ₁, hall])⟩
  set H := Subgroup.zpowers δ₁ with hH
  have hHv : ∀ g ∈ H, hp.deckLoop w₀ g • e₁ = e₁ ∧ hp.deckLoop w₀ g • e₂ = e₂ := by
    rintro g ⟨n, rfl⟩
    have h := hfix (u := e₁) (δ := δ₁ ^ n) (hl₁ 0) (by
      rw [IsAnnularBand.zpow_deck_smul B₁ hδ₁]; simpa using hl₁ (n : ℝ))
    exact ⟨h, MulAction.mem_stabilizer_iff.1 (hstab ▸ MulAction.mem_stabilizer_iff.2 h)⟩
  -- the covering of the stabiliser
  obtain ⟨π, hq, hπ, _, hπq⟩ := hq₀.exists_subgroupCover H
  let Y := MulAction.orbitRel.Quotient H E
  let q : E → Y := _root_.Quotient.mk (MulAction.orbitRel H E)
  have hqiff : ∀ a b, q a = q b ↔ ∃ g ∈ H, g • a = b := fun a b => by
    rw [hq.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨(g : deckTransformations p)⁻¹, inv_mem g.2, inv_smul_smul _ _⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g⁻¹, inv_mem hg⟩, inv_smul_smul g a⟩
  have hqc : Continuous q := hq.toIsQuotientMap.continuous
  have : PathConnectedSpace Y := hq.surjective.pathConnectedSpace hqc
  obtain ⟨_, _, hπd⟩ : ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y)
      (_ : IsManifold (𝓡 2) ∞ Y), IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ π :=
    hπ.exists_isManifold_pullback
  let oY : ManifoldOrientation (𝓡 2) Y := o.comap π (hπd.contMDiff.of_le (by simp)) fun y =>
    ((hπd y).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hcyc : ∀ y : Y, IsCyclic (FundamentalGroup Y y) := fun y => by
    obtain ⟨z, rfl⟩ := hq.surjective y
    have : IsCyclic (↥H)ᵐᵒᵖ := by
      have : IsCyclic ↥H := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).2 ⟨δ₁, hH.symm⟩
      exact isCyclic_of_surjective (MulEquiv.inv' ↥H) (MulEquiv.inv' ↥H).surjective
    exact isCyclic_of_injective (hq.fundamentalGroupToMulOpposite (x := q z) ⟨z, rfl⟩)
      (hq.fundamentalGroupToMulOpposite_injective ⟨z, rfl⟩)
  -- the three lifts in it
  have hband : ∀ (c : Fin C.card) (a : ℝ) (B : C(ℝ × ℝ, E)) (δ : deckTransformations p),
      (a = 1 ∨ a = -1) → (∀ z, p (B z) = C.band c z) → (∀ z, δ • B z = B (z + (1, 0))) →
      (∃ n : ℤ, n ≠ 0 ∧ δ ^ n ∈ H) →
      ∃ (k : ℤ) (f : ℝ × ℝ → Y) (hf : IsAnnularBand (𝓡 2) f), 0 < k ∧ (∀ m, δ ^ m ∈ H → k ∣ m) ∧
        (∀ x s, f (x, s) = q (B ((k : ℝ) * x, a * s))) ∧
        FundamentalGroup.fromPath (qmk hf.coreLoop) ≠ 1 := by
    rintro c a B δ ha hB hδ ⟨n, hn, hnH⟩
    obtain ⟨k, hk, hkH, hkmin⟩ := IsAnnularBand.exists_int_periodic H hn hnH
    have hb := (C.isAnnularBand c).isAnnularBand_quotient hpc B hB hδ hqc hqiff hπd hπq hk hkH
      hkmin
    obtain ⟨f, hf, hfa⟩ : ∃ (f : ℝ × ℝ → Y) (_ : IsAnnularBand (𝓡 2) f),
        ∀ x s, f (x, s) = q (B ((k : ℝ) * x, a * s)) := by
      rcases ha with rfl | rfl
      exacts [⟨_, hb, fun x s => by rw [one_mul]⟩, ⟨_, hb.flip, fun x s => by rw [neg_one_mul]⟩]
    refine ⟨k, f, hf, hk, hkmin, hfa, fun h1 => ?_⟩
    let Γ : C(I, E) := B.comp ⟨fun t : I => ((k : ℝ) * t, a * 0), by fun_prop⟩
    have hΓ : q ∘ Γ = hf.coreLoop.toContinuousMap := funext fun t => (hfa (t : ℝ) 0).symm
    have h0 : hf.coreLoop.toContinuousMap 0 = q (Γ 0) := (congrFun hΓ 0).symm
    let R : C(I, E) := ContinuousMap.const I (Γ 0)
    have h0' : (Path.refl (f (0, 0))).toContinuousMap 0 = q (Γ 0) :=
      hf.coreLoop.source.symm.trans h0
    have hR : q ∘ R = (Path.refl (f (0, 0))).toContinuousMap := funext fun _ => h0'.symm
    have hend := hq.isCoveringMap.liftPath_apply_one_eq_of_homotopicRel
      (Path.Homotopic.Quotient.exact h1) (Γ 0) h0 h0'
    rw [← (hq.isCoveringMap.eq_liftPath_iff' h0).2 ⟨hΓ, rfl⟩,
      ← (hq.isCoveringMap.eq_liftPath_iff' h0').2 ⟨hR, rfl⟩] at hend
    have := congrArg Prod.fst (hinj c B hB hend)
    simp at this
    omega
  have hpow : ∀ {δ : deckTransformations p}, δ ∈ H → ∃ n : ℤ, n ≠ 0 ∧ δ ^ n ∈ H :=
    fun h => ⟨1, one_ne_zero, by rwa [zpow_one]⟩
  obtain ⟨k₁, f₁, hf₁, hk₁, hkm₁, hfa₁, hne₁⟩ :=
    hband c₁ a₁ B₁ δ₁ ha₁ hB₁ hδ₁ (hpow (Subgroup.mem_zpowers _))
  obtain ⟨k₂, f₂, hf₂, hk₂, hkm₂, hfa₂, -⟩ := hband c₂ a₂ B₂ δ₂ ha₂ hB₂ hδ₂ (hpow hδ₂H)
  obtain rfl : k₁ = 1 := Int.eq_one_of_dvd_one hk₁.le
    (hkm₁ 1 (by rw [zpow_one]; exact Subgroup.mem_zpowers _))
  obtain rfl : k₂ = 1 := Int.eq_one_of_dvd_one hk₂.le (hkm₂ 1 (by rwa [zpow_one]))
  -- distinct lifts give disjoint bands
  have hdisj : ∀ (c d : Fin C.card) (B B' : C(ℝ × ℝ, E)), (∀ z, p (B z) = C.band c z) →
      (∀ z, p (B' z) = C.band d z) → ∀ {e e' : Piece (p w₀) C.cut.surface},
      B (0, 0) ∈ hp.pieceSet w₀ e → (∀ x, B' (x, 0) ∈ hp.pieceSet w₀ e') →
      (∀ g ∈ H, hp.deckLoop w₀ g • e ≠ e') → ∀ z z', q (B z) ≠ q (B' z') := by
    intro c d B B' hB hB' e e' he he' hgne z z' h
    obtain ⟨g, hg, hgz⟩ := (hqiff _ _).1 h
    obtain rfl : c = d := by
      by_contra hne
      refine disjoint_left.1 (C.pairwise_disjoint hne) ⟨z, rfl⟩ ⟨z', ?_⟩
      rw [← hB z, ← hB' z', ← hgz]
      exact g.2 _
    obtain ⟨m, -, heq⟩ := (C.isAnnularBand c).exists_int_of_lift_eq hpc
      ⟨fun r => g • B r, g.1.continuous.comp B.continuous⟩ B'
      (fun r => (g.2 _).trans (hB r)) hB' hgz
    obtain ⟨hm, rfl⟩ := he
    obtain ⟨hm', he''⟩ := he' (0 + (m : ℝ))
    refine hgne g hg ?_
    have hgm : p (g • B (0, 0)) ∈ C.cut.surface := (g.2 (B (0, 0))).symm ▸ hm
    rw [← hp.pieceAt_deck w₀ g _ hm hgm, ← he'']
    congr 1
    simpa using heq (0, 0)
  -- what is over the vertex lies between the first two circles
  set Z := ((range fun t : ℝ => f₁ (t, 0)) ∪ range fun t : ℝ => f₂ (t, 0))ᶜ with hZ
  set O := connectedComponentIn Z (f₁ (0, 1))
  set P := q '' hp.pieceSet w₀ v
  have hPsub : ∀ y ∈ P, π y ∉ bandCores C.band := by
    rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
    rw [hπq]; exact hz
  have hPZ : P ⊆ Z := fun y hy h => by
    rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩ <;> refine hPsub _ hy ?_
    · show π (f₁ (t, 0)) ∈ _
      rw [hfa₁, hπq, hB₁, mul_zero]; exact C.apply_zero_mem c₁ _
    · show π (f₂ (t, 0)) ∈ _
      rw [hfa₂, hπq, hB₂, mul_zero]; exact C.apply_zero_mem c₂ _
  have hPc : IsPreconnected P :=
    (hp.isPathConnected_pieceSet w₀ v).isConnected.isPreconnected.image q hqc.continuousOn
  have hmemP : ∀ {a : ℝ} {B : C(ℝ × ℝ, E)}, (∀ x s, 0 < a * s → B (x, s) ∈ hp.pieceSet w₀ v) →
      (a = 1 ∨ a = -1) → ∀ x, q (B (x, a * 1)) ∈ P ∧ q (B (x, 0)) ∈ closure P := by
    intro a B hB ha x
    refine ⟨⟨_, hB x _ (by rw [mul_one]; exact hpos ha), rfl⟩, ?_⟩
    have hc : Continuous fun s : ℝ => q (B (x, a * s)) := by fun_prop
    have h0 : q (B (x, 0)) = (fun s : ℝ => q (B (x, a * s))) 0 := by simp
    rw [h0]
    have hsub : (fun s : ℝ => q (B (x, a * s))) '' Ioi 0 ⊆ P := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, hB x _ (by rw [← mul_assoc]; exact mul_pos (hpos ha) hs), rfl⟩
    exact closure_mono hsub (image_closure_subset_closure_image hc
      ⟨0, by rw [closure_Ioi]; exact mem_Ici.2 le_rfl, rfl⟩)
  have hPO : P ⊆ O := hPc.subset_connectedComponentIn
    (by rw [hfa₁, Int.cast_one, one_mul]; exact (hmemP hv₁ ha₁ 0).1) hPZ
  have hK : IsCompact (closure O) := by
    let ζ' := PathConnectedSpace.somePath (B₁ (0, 0)) (B₂ (0, 0))
    let γ' : Path (B₂ (0, 0)) (B₂ ((n₁ : ℝ), 0)) :=
      (Path.segment (0 : ℝ) n₁).map (f := fun x => B₂ (x, 0)) (B₂.continuous.comp (by fun_prop))
    let β : Path (B₁ (0, 0)) (B₁ (1, 0)) :=
      (Path.segment (0 : ℝ) 1).map (f := fun x => B₁ (x, 0)) (B₁.continuous.comp (by fun_prop))
    have e1 : f₁ (0, 0) = q (B₁ (0, 0)) := by simp [hfa₁]
    have e1' : f₁ (0, 0) = q (B₁ (1, 0)) := by
      rw [e1, ← show δ₁ • B₁ (0, 0) = B₁ (1, 0) by simpa using hδ₁ (0, 0)]
      exact (hqiff _ _).2 ⟨δ₁, Subgroup.mem_zpowers _, rfl⟩
    have e2 : f₂ (0, 0) = q (B₂ (0, 0)) := by simp [hfa₂]
    have e2' : f₂ (0, 0) = q (B₂ ((n₁ : ℝ), 0)) := by
      rw [e2, ← hn₁]
      exact (hqiff _ _).2 ⟨δ₁, Subgroup.mem_zpowers _, rfl⟩
    let ζ : Path (f₁ (0, 0)) (f₂ (0, 0)) := (ζ'.map hqc).cast e1 e2
    let γ : Path (f₂ (0, 0)) (f₂ (0, 0)) := (γ'.map hqc).cast e2 e2'
    refine hf₁.isCompact_closure_between oY hf₂ ?_ (hcyc _) hne₁ ζ γ (fun t => ?_) ?_ ?_
    · refine disjoint_left.2 ?_
      rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
      rw [← Prod.mk.eta (p := z), ← Prod.mk.eta (p := z'), hfa₁, hfa₂] at hz'
      exact hdisj c₁ c₂ B₁ B₂ hB₁ hB₂ (hl₁ 0) hl₂ (fun g hg h => hne ((hHv g hg).1.symm.trans h))
        _ _ hz'.symm
    · refine ⟨AffineMap.lineMap (0 : ℝ) (n₁ : ℝ) (t : ℝ), ?_⟩
      show f₂ _ = q (B₂ (_, 0))
      rw [hfa₂]
      simp
    · let ξ : Path (B₁ (1, 0)) (B₂ ((n₁ : ℝ), 0)) := (ζ'.map δ₁.1.continuous).cast
        (show B₁ (1, 0) = δ₁.1 (B₁ (0, 0)) by
          exact (show δ₁ • B₁ (0, 0) = B₁ (1, 0) by simpa using hδ₁ (0, 0)).symm)
        (show B₂ ((n₁ : ℝ), 0) = δ₁.1 (B₂ (0, 0)) from hn₁.symm)
      have hξ : ∀ t, q (ξ t) = q (ζ' t) := fun t =>
        (hqiff _ _).2 ⟨δ₁⁻¹, inv_mem (Subgroup.mem_zpowers _), inv_smul_smul δ₁ (ζ' t)⟩
      have h := (SimplyConnectedSpace.paths_homotopic ((ζ'.trans γ').trans ξ.symm) β).map ⟨q, hqc⟩
      have h' := h.pathCast e1 e1'
      convert h' using 1
      · ext t
        simp only [Path.cast_coe, Path.map_coe, comp_apply, ContinuousMap.coe_mk, Path.trans_apply,
          ζ, γ]
        split_ifs
        · rfl
        · rfl
        · exact (hξ _).symm
      · ext t
        show f₁ ((t : ℝ), 0) = q (B₁ (AffineMap.lineMap (0 : ℝ) 1 (t : ℝ), 0))
        rw [hfa₁]
        simp [AffineMap.lineMap_apply_ring]
    · refine closure_mono hPO ?_
      rw [e2]
      exact (hmemP hv₂ ha₂ 0).2
  -- a third circle would cut off a compact side
  by_contra! h
  obtain ⟨hne₃₁, hne₃₂⟩ := h
  have hPK : ∀ {y}, y ∈ closure P → y ∈ closure O := fun hy => closure_mono hPO hy
  obtain ⟨i, j, hij, hqij⟩ : ∃ i j : ℤ, i ≠ j ∧ q (B₃ ((i : ℝ), 0)) = q (B₃ ((j : ℝ), 0)) := by
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun y => (hπ y).choose.source)
      (fun y => (hπ y).choose.open_source) fun y _ => mem_iUnion.2 ⟨y, (hπ y).choose_spec.1⟩
    have hmem : ∀ i : ℤ, ∃ y : t, q (B₃ ((i : ℝ), 0)) ∈ (hπ y).choose.source := fun i => by
      obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 (ht (hPK (hmemP hv₃ ha₃ (i : ℝ)).2))
      exact ⟨⟨y, hy⟩, h⟩
    choose g hg using hmem
    obtain ⟨i, j, hij, hgij⟩ := Finite.exists_ne_map_eq_of_infinite g
    refine ⟨i, j, hij, (hπ (g i : Y)).choose.injOn (hg i) (hgij ▸ hg j) ?_⟩
    rw [← (hπ (g i : Y)).choose_spec.2, hπq, hπq, hB₃, hB₃]
    have := fun n : ℤ => (C.isAnnularBand c₃).apply_add_int 0 0 n
    simp only [zero_add] at this
    rw [this i, this j]
  obtain ⟨k₃, f₃, hf₃, hk₃, -, hfa₃, hne₃⟩ := hband c₃ a₃ B₃ δ₃ ha₃ hB₃ hδ₃ (by
    obtain ⟨g, hg, hgz⟩ := (hqiff _ _).1 hqij
    refine ⟨j - i, sub_ne_zero.2 (Ne.symm hij), ?_⟩
    convert hg
    refine (hfree (z := B₃ ((i : ℝ), 0)) ?_).symm
    rw [hgz, IsAnnularBand.zpow_deck_smul B₃ hδ₃]
    simp)
  have hoff : ∀ z, f₃ z ∈ Z := fun ⟨x, s⟩ h => by
    rw [hfa₃] at h
    rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
    · replace ht : f₁ (t, 0) = q (B₃ _) := ht
      rw [hfa₁] at ht
      exact hdisj c₁ c₃ B₁ B₃ hB₁ hB₃ (hl₁ 0) hl₃
        (fun g hg h => hne₃₁ (h.symm.trans (hHv g hg).1)) _ _ ht
    · replace ht : f₂ (t, 0) = q (B₃ _) := ht
      rw [hfa₂] at ht
      exact hdisj c₂ c₃ B₂ B₃ hB₂ hB₃ (hl₂ 0) hl₃
        (fun g hg h => hne₃₂ (h.symm.trans (hHv g hg).2)) _ _ ht
  have hf₃O : range f₃ ⊆ O := by
    have h1 : f₃ (0, 1) ∈ P := by rw [hfa₃]; exact (hmemP hv₃ ha₃ _).1
    rw [show O = connectedComponentIn Z (f₃ (0, 1)) from connectedComponentIn_eq (hPO h1)]
    exact (isPreconnected_range hf₃.contMDiff.continuous).subset_connectedComponentIn
      (mem_range_self _) (range_subset_iff.2 hoff)
  obtain ⟨θ, hsign, hneg, hzero⟩ := hf₃.exists_sideFunction (hcyc _) hne₃
  obtain ⟨hsign', hzero'⟩ := IsAnnularBand.flip_sideFunction hneg hzero
  have hθP : ∀ y ∈ P, 0 < θ y := fun y hy => by
    refine lt_of_not_ge fun hle => ?_
    have h1 : f₃ (0, 1) ∈ P := by rw [hfa₃]; exact (hmemP hv₃ ha₃ _).1
    obtain ⟨z, hz, hz0⟩ := hPc.intermediate_value hy h1 θ.continuous.continuousOn
      ⟨hle, ((hsign (0, 1)).2 one_pos).le⟩
    obtain ⟨t, rfl⟩ := (hzero z).1 hz0
    refine hPsub _ hz ?_
    rw [hfa₃, hπq, hB₃, mul_zero]
    exact C.apply_zero_mem c₃ _
  have hθcore : ∀ {f : ℝ × ℝ → Y}, IsAnnularBand (𝓡 2) f → f (0, 0) ∈ closure P →
      (∀ t, f (t, 0) ∉ Z) → ∀ t, 0 < θ (f (t, 0)) := by
    intro f hf hf0 hfZ t
    refine lt_of_not_ge fun hle => ?_
    have hc : IsPreconnected (range fun t : ℝ => f (t, 0)) :=
      isPreconnected_range (hf.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hc.intermediate_value ⟨t, rfl⟩ ⟨0, rfl⟩
      θ.continuous.continuousOn ⟨hle, closure_minimal (fun y hy => (hθP y hy).le)
        (isClosed_le continuous_const θ.continuous) hf0⟩
    obtain ⟨s, hs⟩ := (hzero _).1 hu
    exact hfZ u ((show f₃ (s, 0) = f (u, 0) from hs) ▸ hoff (s, 0))
  obtain ⟨-, y, hy, hyK⟩ := hf₃.exists_notMem oY
    (fun a b => by let _ := (hcyc (f₃ (0, 0))).commGroup; exact mul_comm a b) hne₃ θ hsign hneg
    hzero hK
  refine hyK (subset_closure ?_)
  have hA : {y | 0 < (-θ) y} ⊆ Z := fun z (hz : 0 < (-θ) z) h => by
    simp only [ContinuousMap.neg_apply] at hz
    rcases h with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · linarith [hθcore hf₁ (by rw [hfa₁]; simpa using (hmemP hv₁ ha₁ 0).2)
        (fun t h => h (.inl ⟨t, rfl⟩)) t]
    · linarith [hθcore hf₂ (by rw [hfa₂]; simpa using (hmemP hv₂ ha₂ 0).2)
        (fun t h => h (.inr ⟨t, rfl⟩)) t]
  rw [show O = connectedComponentIn Z (f₃ (0, -1)) from
    connectedComponentIn_eq (hf₃O (mem_range_self _))]
  exact (hf₃.flip.isPreconnected_pos (-θ) hsign' fun z => (hzero' z).1).subset_connectedComponentIn
    ((hsign' (0, 1)).2 one_pos) hA (show 0 < (-θ) y from neg_pos.2 hy)

end Canon.DualCurves

end
