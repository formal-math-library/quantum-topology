import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.PathIsoOps
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph

/-!
# Rigidity for smooth maps of the edges suffices

A homeomorphism of the edges of two compact sides is isotopic to one that is smooth both ways, and
the isotopy keeps the correspondence of paths between edge points and is absorbed by a collar of
the edge, by a homotopy that follows it. So a side is peripherally rigid once the sides with the
same structure along maps of the edges that are smooth both ways are carried onto it inducing the
structure.

## Main definitions

* `Canon.Chartwise.IsSmoothEdgeMap`
* `Canon.Chartwise.edgeHomotopy`

## Main results

* `Canon.Chartwise.IsCompactSide.exists_levelModel`: the edge of a compact side has a collar.
* `Canon.Chartwise.LevelModel.exists_extension`: a motion of the edge extends over the side,
  homotopic to the identity along it.
* `Canon.Chartwise.IsCompactSide.exists_extension_of_isotopy`: the collar absorbs an
  isotopy of the edges, conjugating the classes by its tracks.
* `Canon.Chartwise.IsPeripherallyRigid.of_smoothEdgeMap`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.Chartwise

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A map between edges which is the restriction of a smooth map of a neighbourhood of the first
edge to the second. -/
def IsSmoothEdgeMap (h : M → ℝ) (h' : N → ℝ) (b : {x // h x = 0} → {x // h' x = 0}) : Prop :=
  ∃ (O : Set M) (B : M → N), IsOpen O ∧ {x | h x = 0} ⊆ O ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ B O ∧
    MapsTo B O {x | h' x = 0} ∧ ∀ x : {x // h x = 0}, B x = b x

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A compact side is that of a function with a collar model of its edge. -/
theorem IsCompactSide.exists_levelModel {h : N → ℝ} (o : ManifoldOrientation (𝓡 3) N)
    (hh : IsCompactSide h) :
    ∃ g : N → ℝ, (∀ x, 0 ≤ g x ↔ 0 ≤ h x) ∧ (∀ x, g x = 0 ↔ h x = 0) ∧
      Nonempty (LevelModel o g) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨W, hWc, hW⟩ := exists_compact_superset hh.isCompact
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (isOpen_interior (s := W)).isClosed_compl hh.isCompact.isClosed
    (disjoint_compl_left.mono_right hW)
  set g : N → ℝ := fun x => χ x * h x + (1 - χ x) * (-1)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    (χ.contMDiff.mul hh.contMDiff).add ((contMDiff_const.sub χ.contMDiff).mul contMDiff_const)
  have hnear : ∀ x, 0 ≤ h x → g =ᶠ[𝓝 x] h := fun x hx =>
    (hχ1.filter_mono (nhds_le_nhdsSet (s := {x | 0 ≤ h x}) hx)).mono fun y hy => by simp [g, hy]
  have hneg : ∀ x, h x < 0 → g x < 0 := fun x hx => by
    rcases (hχI x).1.eq_or_lt with h0 | h0
    · simp [g, ← h0]
    · show χ x * h x + (1 - χ x) * (-1) < 0
      nlinarith [(hχI x).2, mul_neg_of_pos_of_neg h0 hx]
  have hzero : ∀ x, g x = 0 ↔ h x = 0 := fun x =>
    ⟨fun hx => by
      rcases lt_or_ge (h x) 0 with h1 | h1
      · exact absurd hx (hneg x h1).ne
      · exact (hnear x h1).eq_of_nhds.symm.trans hx,
      fun hx => (hnear x hx.ge).eq_of_nhds.trans hx⟩
  refine ⟨g, fun x => ⟨fun hx => not_lt.1 fun h1 => (hneg x h1).not_ge hx,
    fun hx => (hnear x hx).eq_of_nhds.symm ▸ hx⟩, hzero,
    nonempty_levelModel_of_isCompact o hg (fun x hx => ?_) (b := 1 / 2) (by norm_num)
      (hWc.of_isClosed_subset (isClosed_le hg.continuous.abs continuous_const) fun x hx => ?_)⟩
  · rw [(hnear x ((hzero x).1 hx).ge).mfderiv_eq]
    exact hh.regular x ((hzero x).1 hx)
  · refine interior_subset (by_contra fun hxW => ?_)
    have : g x = -1 := by simp [g, (hχ0.self_of_nhdsSet x hxW)]
    norm_num [this] at hx

omit [SigmaCompactSpace N] in
/-- A homeomorphism of the edge of a compact side isotopic to the identity extends over the
side, homotopic to the identity by a homotopy that follows the isotopy on the edge. -/
theorem LevelModel.exists_extension {o : ManifoldOrientation (𝓡 3) N} {g h : N → ℝ}
    (m : LevelModel o g) (hpos : ∀ x, 0 ≤ g x ↔ 0 ≤ h x) (hh : IsCompact {x | 0 ≤ h x})
    (K : I → m.surface.carrier → m.surface.carrier)
    (hK : Continuous fun p : I × m.surface.carrier => K p.1 p.2) (hKb : ∀ u, Bijective (K u))
    (hK0 : ∀ s, K 0 s = s) :
    ∃ (G : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x})
      (P : ContinuousMap.Homotopy (ContinuousMap.id {x // 0 ≤ h x}) (G : C(_, _))),
      ∀ (w : I) (s : m.surface.carrier) (hs : 0 ≤ h (m.collar (s, 0))),
        (P (w, ⟨_, hs⟩) : N) = m.collar (K w s, 0) := by
  classical
  rcases isEmpty_or_nonempty m.surface.carrier with _ | _
  · exact ⟨Homeomorph.refl _, ContinuousMap.Homotopy.refl _, fun _ s => isEmptyElim s⟩
  have hC := m.isOpenEmbedding
  have hside : ∀ s t, 0 ≤ h (m.collar (s, t)) ↔ 0 ≤ t := fun s t => by
    rw [← hpos, le_iff_lt_or_eq, le_iff_lt_or_eq, m.pos_iff, eq_comm, m.zero_iff]
    exact or_congr_right eq_comm
  let u : ℝ → I := fun t => projIcc 0 1 zero_le_one (1 - t)
  have hu : ∀ t, 1 ≤ t → u t = 0 := fun t ht => projIcc_of_le_left _ (by linarith)
  let E := hC.toOpenPartialHomeomorph m.collar
  have hE : ∀ p, E.symm (m.collar p) = p := fun p => hC.toOpenPartialHomeomorph_left_inv m.collar
  let G₀ : I → {x // 0 ≤ h x} → {x // 0 ≤ h x} := fun w x =>
    if hx : (x : N) ∈ range m.collar then
      ⟨m.collar (K (w * u (E.symm x).2) (E.symm x).1, (E.symm x).2), (hside _ _).2 (by
        obtain ⟨p, hp⟩ := hx
        have := x.2
        rw [← hp, hside] at this
        rwa [← hp, hE])⟩
    else x
  have hin : ∀ w s t (ht : 0 ≤ h (m.collar (s, t))),
      (G₀ w ⟨_, ht⟩ : N) = m.collar (K (w * u t) s, t) := fun w s t ht => by
    show ((dite _ _ _ : {x // 0 ≤ h x}) : N) = _
    rw [dif_pos (mem_range_self (s, t))]
    simp only [hE]
  have hout : ∀ w (x : {x // 0 ≤ h x}),
      (x : N) ∉ m.collar '' (univ ×ˢ Icc 0 1) → G₀ w x = x := by
    intro w x hx
    by_cases hr : (x : N) ∈ range m.collar
    · obtain ⟨⟨s, t⟩, hp⟩ := hr
      have ht : 0 ≤ t := (hside s t).1 (hp ▸ x.2)
      have ht1 : 1 < t := not_le.1 fun h1 => hx ⟨(s, t), ⟨mem_univ _, ht, h1⟩, hp⟩
      obtain ⟨x, hx'⟩ := x
      obtain rfl : m.collar (s, t) = x := hp
      exact Subtype.ext (by rw [hin, hu t ht1.le, mul_zero, hK0])
    · exact dif_neg hr
  have hc : Continuous fun p : I × {x // 0 ≤ h x} => G₀ p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => IsInducing.subtypeVal.continuousAt_iff.2 ?_
    by_cases hr : (p.2 : N) ∈ range m.collar
    · have hU : IsOpen ((fun q : I × {x // 0 ≤ h x} => (q.2 : N)) ⁻¹' range m.collar) :=
        hC.isOpen_range.preimage (continuous_subtype_val.comp continuous_snd)
      have hf : ContinuousOn (fun q : I × {x // 0 ≤ h x} =>
          m.collar (K (q.1 * u (E.symm q.2).2) (E.symm q.2).1, (E.symm q.2).2))
          ((fun q : I × {x // 0 ≤ h x} => (q.2 : N)) ⁻¹' range m.collar) := by
        have hs : ContinuousOn (fun q : I × {x // 0 ≤ h x} => (q.1, E.symm q.2))
            ((fun q : I × {x // 0 ≤ h x} => (q.2 : N)) ⁻¹' range m.collar) :=
          continuous_fst.continuousOn.prodMk (E.continuousOn_symm.comp
            (continuous_subtype_val.comp continuous_snd).continuousOn fun y hy => by
              simpa [E] using hy)
        have hw : Continuous fun q : I × (m.surface.carrier × ℝ) => q.1 * u q.2.2 :=
          ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp
            ((continuous_projIcc (h := zero_le_one)).comp (continuous_const.sub
              (continuous_snd.comp continuous_snd))))).subtype_mk _
        have hF : Continuous fun q : I × (m.surface.carrier × ℝ) =>
            m.collar (K (q.1 * u q.2.2) q.2.1, q.2.2) :=
          hC.continuous.comp ((hK.comp (hw.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd))
        exact hF.comp_continuousOn hs
      refine (hf.congr fun y hy => ?_).continuousAt (hU.mem_nhds hr)
      show ((dite _ _ _ : {x // 0 ≤ h x}) : N) = _
      rw [dif_pos (show (y.2 : N) ∈ range m.collar from hy)]
    · refine (continuous_subtype_val.comp continuous_snd).continuousAt.congr (eventually_of_mem
        ((((isCompact_univ (X := m.surface.carrier)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image
          hC.continuous).isClosed.isOpen_compl.preimage
          (continuous_subtype_val.comp continuous_snd) |>.mem_nhds fun hx =>
            hr (image_subset_range _ _ hx))
        fun y hy => ?_)
      simp only [Function.comp_apply, hout y.1 y.2 hy]
  have hb : Bijective (G₀ 1) := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have hrange : ∀ z : {x // 0 ≤ h x}, (G₀ 1 z : N) ∈ range m.collar ↔
        (z : N) ∈ range m.collar := by
        intro z
        by_cases hz : (z : N) ∈ range m.collar
        · refine iff_of_true ?_ hz
          show ((dite _ _ _ : {x // 0 ≤ h x}) : N) ∈ _
          rw [dif_pos hz]
          exact mem_range_self _
        · rw [show G₀ 1 z = z from dif_neg hz]
      by_cases hx : (x : N) ∈ range m.collar
      · obtain ⟨⟨s, t⟩, hs⟩ := hx
        obtain ⟨⟨s', t'⟩, hs'⟩ := (hrange y).1 (hxy ▸ (hrange x).2 ⟨(s, t), hs⟩)
        obtain ⟨x, hx'⟩ := x
        obtain rfl : m.collar (s, t) = x := hs
        obtain ⟨y, hy'⟩ := y
        obtain rfl : m.collar (s', t') = y := hs'
        have h1 := congrArg Subtype.val hxy
        rw [hin, hin, one_mul, one_mul] at h1
        obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (m.injective h1)
        obtain rfl : t = t' := h3
        obtain rfl : s = s' := (hKb _).1 h2
        rfl
      · have hy : (y : N) ∉ range m.collar := fun hy =>
          hx ((hrange x).1 (hxy.symm ▸ (hrange y).2 hy))
        rwa [show G₀ 1 x = x from dif_neg hx, show G₀ 1 y = y from dif_neg hy] at hxy
    · by_cases hy : (y : N) ∈ range m.collar
      · obtain ⟨⟨s, t⟩, hs⟩ := hy
        obtain ⟨s', hs'⟩ := (hKb (u t)).2 s
        have ht : 0 ≤ h (m.collar (s', t)) := (hside _ _).2 ((hside s t).1 (hs ▸ y.2))
        exact ⟨⟨_, ht⟩, Subtype.ext (by rw [hin, one_mul, hs', hs])⟩
      · exact ⟨y, dif_neg hy⟩
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (G₀ 1) hb)
      (hc.comp (continuous_const.prodMk continuous_id)),
    { toFun := fun p => G₀ p.1 p.2
      continuous_toFun := hc
      map_zero_left := fun x => ?_
      map_one_left := fun x => rfl }, fun w s hs => ?_⟩
  · by_cases hx : (x : N) ∈ range m.collar
    · obtain ⟨x, hx'⟩ := x
      obtain ⟨⟨s, t⟩, rfl⟩ := hx
      exact Subtype.ext (by rw [hin, zero_mul, hK0]; rfl)
    · exact dif_neg hx
  · show (G₀ w ⟨_, hs⟩ : N) = _
    rw [hin, show u 0 = 1 from projIcc_of_right_le _ (by norm_num), mul_one]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space N] [SigmaCompactSpace N] [T2Space M] [SigmaCompactSpace M] in
/-- A map between edge models followed by the collars is smooth near the edge. -/
theorem LevelModel.isSmoothEdgeMap [Nonempty N] {o : ManifoldOrientation (𝓡 3) M}
    {o' : ManifoldOrientation (𝓡 3) N} {g h : M → ℝ} {g' h' : N → ℝ}
    (m : LevelModel o g) (m' : LevelModel o' g') (hz : ∀ x, g x = 0 ↔ h x = 0)
    (hz' : ∀ x, g' x = 0 ↔ h' x = 0) {φ : m.surface.carrier → m'.surface.carrier}
    (hφ : ContMDiff (𝓡 2) (𝓡 2) ∞ φ) {b : {x // h x = 0} → {x // h' x = 0}}
    (hb : ∀ (s : m.surface.carrier) (hs : h (m.collar (s, 0)) = 0),
      (b ⟨_, hs⟩ : N) = m'.collar (φ s, 0)) : IsSmoothEdgeMap h h' b := by
  rcases isEmpty_or_nonempty m.surface.carrier with _ | _
  · have hE : ∀ x, h x ≠ 0 := fun x hx => by
      obtain ⟨p, -⟩ := m.zeros_subset ((hz x).2 hx)
      exact isEmptyElim p.1
    exact ⟨∅, fun _ => Classical.arbitrary N, isOpen_empty, fun x hx => (hE x hx).elim,
      contMDiffOn_const, mapsTo_empty _ _, fun x => (hE x x.2).elim⟩
  let Φ : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (m.surface.carrier × ℝ) M ∞ :=
    IsLocalDiffeomorph.toPartialDiffeomorphOfInjective m.isLocalDiffeomorph m.injective
  have hsub : {x | h x = 0} ⊆ range m.collar := fun x hx => m.zeros_subset ((hz x).2 hx)
  have hleft : ∀ p, Φ.symm (m.collar p) = p := fun p =>
    Φ.left_inv (mem_univ p : p ∈ Φ.source)
  refine ⟨range m.collar, fun x => m'.collar (φ (Φ.symm x).1, 0), m.isOpenEmbedding.isOpen_range,
    hsub, ?_, fun x _ => (hz' _).1 ((m'.zero_iff _ _).2 rfl), fun x => ?_⟩
  · refine m'.isLocalDiffeomorph.contMDiff.comp_contMDiffOn
      (((hφ.comp (contMDiff_fst : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 2) ∞
        (Prod.fst : m.surface.carrier × ℝ → m.surface.carrier))).comp_contMDiffOn ?_).prodMk
        contMDiffOn_const)
    exact Φ.symm.contMDiffOn.mono (by
      rintro _ ⟨p, rfl⟩
      exact Φ.map_source (mem_univ p))
  · obtain ⟨x, hx⟩ := x
    obtain ⟨⟨s, t⟩, rfl⟩ := hsub hx
    obtain rfl : t = 0 := (m.zero_iff s t).1 ((hz _).2 hx)
    show m'.collar (φ (Φ.symm (m.collar (s, 0))).1, 0) = _
    rw [hleft, hb s hx]

/-- An isotopy between maps of the edges, as a homotopy of maps to the second side. -/
def edgeHomotopy {h : M → ℝ} {h' : N → ℝ} {b b₂ : {x // h x = 0} ≃ₜ {x // h' x = 0}}
    (F : I × {x // h x = 0} ≃ₜ I × {x // h' x = 0}) (hF0 : ∀ x, F (0, x) = (0, b x))
    (hF1 : ∀ x, F (1, x) = (1, b₂ x)) :
    ContinuousMap.Homotopy ((edgeIncl h').comp (b : C({x // h x = 0}, {x // h' x = 0})))
      ((edgeIncl h').comp (b₂ : C({x // h x = 0}, {x // h' x = 0}))) where
  toFun p := edgeIncl h' (F p).2
  continuous_toFun := (edgeIncl h').continuous.comp (continuous_snd.comp F.continuous)
  map_zero_left x := by simp [hF0]
  map_one_left x := by simp [hF1]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The collar of the edge of a compact side absorbs an isotopy of the edges: a homeomorphism of
sides that induces a correspondence conjugated by the tracks of the isotopy gives one that induces
the correspondence. -/
theorem IsCompactSide.exists_extension_of_isotopy (o : ManifoldOrientation (𝓡 3) M)
    {h : M → ℝ} {h' : N → ℝ} (hh : IsCompactSide h) {b b₂ : {x // h x = 0} ≃ₜ {x // h' x = 0}}
    (F : I × {x // h x = 0} ≃ₜ I × {x // h' x = 0}) (hF : ∀ p, (F p).1 = p.1)
    (hF0 : ∀ x, F (0, x) = (0, b x)) (hF1 : ∀ x, F (1, x) = (1, b₂ x))
    (Θ : BoundaryPathIso (edgeIncl h) (edgeIncl h') (b : C(_, _)))
    {Ψ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h' x}}
    (hΨ : ∀ x, Ψ (edgeIncl h x) = edgeIncl h' (b₂ x))
    (hΨΘ : ∀ x y γ, quotientHomeomorphEquiv Ψ (hΨ x) (hΨ y) γ =
      (Path.Homotopic.Quotient.mk ((edgeHomotopy F hF0 hF1).evalAt x)).symm.trans
        ((Θ.toEquiv x y γ).trans (.mk ((edgeHomotopy F hF0 hF1).evalAt y)))) :
    ∃ (Φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h' x})
      (hΦ : ∀ x, Φ (edgeIncl h x) = edgeIncl h' (b x)),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv Φ (hΦ x) (hΦ y) γ := by
  obtain ⟨g, hgpos, hgz, ⟨m⟩⟩ := hh.exists_levelModel o
  let e : m.surface.carrier ≃ₜ {x // h x = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hgz))
  let K : I → m.surface.carrier → m.surface.carrier := fun u s =>
    e.symm (b₂.symm (F (σ u, e s)).2)
  obtain ⟨G, P, hP⟩ := m.exists_extension hgpos hh.isCompact K (by fun_prop)
    (fun u => ⟨fun s s' hss => by
        have h1 : (F (σ u, e s)).2 = (F (σ u, e s')).2 :=
          b₂.symm.injective (e.symm.injective hss)
        exact e.injective (congrArg Prod.snd
          (F.injective (Prod.ext ((hF (σ u, e s)).trans (hF (σ u, e s')).symm) h1))),
      fun s => by
        obtain ⟨⟨t, w⟩, hw⟩ := F.surjective (σ u, b₂ (e s))
        obtain rfl : t = σ u := (hF (t, w)).symm.trans (congrArg Prod.fst hw)
        exact ⟨e.symm w, by simp [K, hw]⟩⟩)
    (fun s => by simp [K, hF1])
  -- on the edge the homotopy runs back along the isotopy
  have hPe : ∀ w x, Ψ (P (w, edgeIncl h x)) = edgeIncl h' (F (σ w, x)).2 := fun w x => by
    obtain ⟨s, rfl⟩ := e.surjective x
    have h1 : P (w, edgeIncl h (e s)) = edgeIncl h (e (e.symm (b₂.symm (F (σ w, e s)).2))) :=
      Subtype.ext ((hP w s (e s).2.ge).trans rfl)
    rw [h1, hΨ, e.apply_symm_apply, b₂.apply_symm_apply]
  have hΦ : ∀ x, (G.trans Ψ) (edgeIncl h x) = edgeIncl h' (b x) := fun x => by
    have h1 := hPe 1 x
    rw [unitInterval.symm_one, hF0] at h1
    rw [Homeomorph.trans_apply]
    exact (congrArg Ψ (P.apply_one _).symm).trans h1
  let Q : ContinuousMap.Homotopy (Ψ : C({x // 0 ≤ h x}, {x // 0 ≤ h' x}))
      (G.trans Ψ : C({x // 0 ≤ h x}, {x // 0 ≤ h' x})) :=
    { toFun := fun p => Ψ (P p)
      continuous_toFun := Ψ.continuous.comp P.continuous
      map_zero_left := fun x => congrArg Ψ (P.apply_zero x)
      map_one_left := fun x => congrArg Ψ (P.apply_one x) }
  refine ⟨G.trans Ψ, hΦ, fun x y γ => ?_⟩
  have hQ : ∀ z, Path.Homotopic.Quotient.mk ((Q.evalAt (edgeIncl h z)).cast (hΨ z).symm (hΦ z).symm)
      = (Path.Homotopic.Quotient.mk ((edgeHomotopy F hF0 hF1).evalAt z)).symm := fun z => by
    rw [← Path.Homotopic.Quotient.mk_symm]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun w => hPe w z))
  rw [quotientHomeomorphEquiv_of_homotopy Q (hΨ x) (hΨ y) (hΦ x) (hΦ y), hQ, hQ, hΨΘ]
  simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  simp only [Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A side is peripherally rigid when the sides with the same structure along maps of the edges
smooth both ways are carried onto it. -/
theorem IsPeripherallyRigid.of_smoothEdgeMap [Nonempty M] [Nonempty N]
    (oM : ManifoldOrientation (𝓡 3) M) (oN : ManifoldOrientation (𝓡 3) N) {h' : N → ℝ}
      (hh' : IsCompactSide h')
    (H : ∀ h : M → ℝ, IsCompactSide h → SpheresBoundBalls {x | 0 < h x} →
      {x | 0 ≤ h x} ≠ univ →
      ∀ b : {x // h x = 0} ≃ₜ {x // h' x = 0}, IsSmoothEdgeMap h h' b →
        IsSmoothEdgeMap h' h b.symm →
        ∀ Θ : BoundaryPathIso (edgeIncl h) (edgeIncl h') (b : C(_, _)),
          ∃ (Φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h' x})
            (hΦ : ∀ x, Φ (edgeIncl h x) = edgeIncl h' (b x)),
            ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv Φ (hΦ x) (hΦ y) γ) :
    IsPeripherallyRigid M h' := by
  intro h hh hB hne b Θ
  obtain ⟨g, hgpos, hgz, ⟨m⟩⟩ := hh.exists_levelModel oM
  obtain ⟨g', -, hgz', ⟨m'⟩⟩ := hh'.exists_levelModel oN
  let e : m.surface.carrier ≃ₜ {x // h x = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hgz))
  let e' : m'.surface.carrier ≃ₜ {x // h' x = 0} :=
    m'.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hgz'))
  obtain ⟨φ, F, hF, hF0, hF1⟩ := exists_diffeomorph_areIsotopic ((e.trans b).trans e'.symm)
  let b' : {x // h x = 0} ≃ₜ {x // h' x = 0} := (e.symm.trans φ.toHomeomorph).trans e'
  let F' : I × {x // h x = 0} ≃ₜ I × {x // h' x = 0} :=
    (((Homeomorph.refl I).prodCongr e.symm).trans F).trans ((Homeomorph.refl I).prodCongr e')
  have hF0' : ∀ x, F' (0, x) = (0, b x) := fun x => by simp [F', hF0]
  have hF1' : ∀ x, F' (1, x) = (1, b' x) := fun x => by simp [F', hF1, b']
  obtain ⟨Θ', hΘ'⟩ := Θ.exists_along_homotopy (edgeHomotopy F' hF0' hF1')
  have he : ∀ s (hs : h (m.collar (s, 0)) = 0), e.symm ⟨_, hs⟩ = s := fun s hs =>
    e.injective (by rw [e.apply_symm_apply]; exact Subtype.ext rfl)
  have he' : ∀ s (hs : h' (m'.collar (s, 0)) = 0), e'.symm ⟨_, hs⟩ = s := fun s hs =>
    e'.injective (by rw [e'.apply_symm_apply]; exact Subtype.ext rfl)
  obtain ⟨Ψ, hΨ, hΨΘ⟩ := H h hh hB hne b'
    (m.isSmoothEdgeMap m' hgz hgz' φ.contMDiff fun s hs => by
      show (e' (φ (e.symm ⟨_, hs⟩)) : N) = _
      rw [he s hs]
      rfl)
    (m'.isSmoothEdgeMap m hgz' hgz φ.symm.contMDiff fun s hs => by
      show (e (φ.symm (e'.symm ⟨_, hs⟩)) : M) = _
      rw [he' s hs]
      rfl) Θ'
  exact hh.exists_extension_of_isotopy oM F' (fun p => hF _) hF0' hF1' Θ hΨ fun x y γ =>
    (hΨΘ x y γ).symm.trans (hΘ' x y γ)

end Canon.Chartwise
