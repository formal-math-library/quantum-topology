import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndComponent
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndCompression
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSides
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# The end surface of an open product

An open embedding of the product of a compact connected space with the line into a σ-compact
smooth 3-manifold has an end level whose zeros form a connected surface with the fundamental
group of the product. An end level with zeros of least measure has connected zeros, injective on
fundamental groups as there is nothing to compress; they are surjective on fundamental groups as
every loop can be pushed to either end.

## Main results

* `Canon.exists_isEndSurface`: the end surface.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {Sig : Type*} [TopologicalSpace Sig] [CompactSpace Sig] [ConnectedSpace Sig] {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [SigmaCompactSpace N] {e : Sig × ℝ → N} {H : N → ℝ}

omit [TopologicalSpace Sig] [CompactSpace Sig] [ConnectedSpace Sig] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] in
/-- The zeros of the negative of an end level for the reversed product are its zeros. -/
theorem endZeros_reverse (e : Sig × ℝ → N) (H : N → ℝ) :
    endZeros (endReverse e) (-H) = endZeros e H := by
  ext x
  simp [endZeros, range_endReverse]

omit [CompactSpace Sig] [ConnectedSpace Sig] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The product, the other way up, is openly embedded. -/
theorem isOpenEmbedding_endReverse (he : IsOpenEmbedding e) : IsOpenEmbedding (endReverse e) :=
  he.comp ((Homeomorph.refl Sig).prodCongr (Homeomorph.neg ℝ)).isOpenEmbedding

/-- The positive side of an end level with connected zeros is connected. -/
theorem IsEndLevel.isConnected_upper (he : IsOpenEmbedding e) (h : IsEndLevel e H)
    (hS : IsConnected (endZeros e H)) : IsConnected {x ∈ range e | 0 < H x} := by
  obtain ⟨ε, c, hε, hc, hcW, hcH, hc0⟩ := h.exists_slab he
  obtain ⟨R, hR⟩ := h.ends
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Sig)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  set P₀ := {x ∈ range e | 0 < H x}
  have hP₀o : IsOpen P₀ := by
    have := h.smooth.continuousOn.isOpen_inter_preimage he.isOpen_range isOpen_Ioi (s := range e)
      (t := Ioi (0 : ℝ))
    exact this
  have := Subtype.connectedSpace hS
  have hQ : IsPreconnected (c '' univ ×ˢ {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)}) := by
    refine (isPreconnected_univ.prod ?_).image _ hc.continuous.continuousOn
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    rw [show Subtype.val '' {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)} = Ioo 0 1 by
      ext u
      exact ⟨fun ⟨t, ht, htu⟩ => htu ▸ ⟨ht, t.2.2⟩,
        fun hu => ⟨⟨u, by linarith [hu.1], hu.2⟩, hu.1, rfl⟩⟩]
    exact isPreconnected_Ioo
  have hQP : c '' univ ×ˢ {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)} ⊆ P₀ := by
    rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    exact ⟨hcW (mem_range_self _), by rw [hcH]; exact mul_pos hε ht⟩
  obtain ⟨s₀, hs₀⟩ := hS.nonempty
  set q₀ := c (⟨s₀, hs₀⟩, ⟨1 / 2, by norm_num⟩)
  refine ⟨⟨_, hQP ⟨_, ⟨mem_univ _, by norm_num⟩, (rfl : q₀ = q₀)⟩⟩,
    isPreconnected_of_forall q₀ fun x hx => ?_⟩
  set P := connectedComponentIn P₀ x
  refine ⟨P, connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hx,
    isPreconnected_connectedComponentIn⟩
  by_cases hmeet : (P ∩ c '' univ ×ˢ {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)}).Nonempty
  · obtain ⟨z, hz, hzQ⟩ := hmeet
    rw [show P = connectedComponentIn P₀ z from connectedComponentIn_eq hz]
    exact hQ.subset_connectedComponentIn hzQ hQP ⟨_, ⟨mem_univ _, by norm_num⟩, rfl⟩
  exfalso
  have hPo : IsOpen P := hP₀o.connectedComponentIn
  have hsub : range e ⊆ P := by
    refine (isConnected_range he.continuous).isPreconnected.subset_of_closure_inter_subset hPo
      ⟨x, hx.1, mem_connectedComponentIn hx⟩ ?_
    rintro y ⟨hy, hye⟩
    have hHc : ContinuousAt H y :=
      h.smooth.continuousOn.continuousAt (he.isOpen_range.mem_nhds hye)
    rcases lt_trichotomy (H y) 0 with hneg | h0 | hpos
    · obtain ⟨z, hz1, hz2⟩ :=
        mem_closure_iff_nhds.1 hy _ (hHc.preimage_mem_nhds (Iio_mem_nhds hneg))
      exact absurd (connectedComponentIn_subset _ _ hz2).2 (not_lt.2 (le_of_lt hz1))
    · obtain ⟨z, ⟨⟨s, t⟩, rfl⟩, hz⟩ := mem_closure_iff_nhds.1 hy _
        (hc.isOpen_range.mem_nhds ⟨(⟨y, hye, h0⟩, ⟨0, by norm_num⟩), hc0 _⟩)
      have hpos := (connectedComponentIn_subset _ _ hz).2
      rw [hcH] at hpos
      exact absurd ⟨_, hz, ⟨(s, t), ⟨mem_univ _, pos_of_mul_pos_right hpos hε.le⟩, rfl⟩⟩ hmeet
    · obtain ⟨z, hz, hzP⟩ := mem_closure_iff_nhds.1 hy _
        (hP₀o.connectedComponentIn.mem_nhds (mem_connectedComponentIn ⟨hye, hpos⟩))
      rw [show P = connectedComponentIn P₀ z from connectedComponentIn_eq hzP,
        ← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn ⟨hye, hpos⟩
  exact ((hR x₀ (-R)).1 le_rfl).not_gt
    (connectedComponentIn_subset _ _ (hsub (mem_range_self (x₀, -R)))).2

/-- The negative side of an end level with connected zeros is connected. -/
theorem IsEndLevel.isConnected_lower (he : IsOpenEmbedding e) (h : IsEndLevel e H)
    (hS : IsConnected (endZeros e H)) : IsConnected {x ∈ range e | H x < 0} := by
  have := h.reverse.isConnected_upper (isOpenEmbedding_endReverse he) (by rwa [endZeros_reverse])
  simpa [range_endReverse] using this

omit [ConnectedSpace Sig] in
/-- If no end level has zeros of smaller measure, the zeros are injective on fundamental groups
into the image of the product. -/
theorem IsEndLevel.injective_of_minimal (he : IsOpenEmbedding e) (h : IsEndLevel e H)
    (hmin : ∀ H', IsEndLevel e H' →
      ¬ surfaceMeasure (endZeros e H') < surfaceMeasure (endZeros e H)) (s : endZeros e H) :
    Function.Injective (FundamentalGroup.map
      (⟨inclusion (fun _ hx => hx.1), continuous_inclusion _⟩ : C(endZeros e H, range e)) s) := by
  obtain ⟨ε, c, hε, hc, hcW, hcH, hc0⟩ := h.exists_slab he
  refine injective_of_level_slab h.smooth.continuousOn he.isOpen_range hc hcW
    (fun r t => ⟨fun ht => hcH r t ▸ mul_neg_of_pos_of_neg hε ht,
      fun ht => hcH r t ▸ mul_pos hε ht⟩) hc0 (fun F R hF hFW hside hR => ?_) s
  by_contra hess
  rcases hside with hup | hlow
  · obtain ⟨H', hH', hlt⟩ :=
      h.exists_lt_of_disc he hF (fun p hp => ⟨hFW p hp, hup p hp⟩) R hR hess
    exact hmin H' hH' hlt
  -- the lower side is the upper one the other way up
  let φ : endZeros e H ≃ₜ endZeros (endReverse e) (-H) :=
    Homeomorph.setCongr (endZeros_reverse e H).symm
  let φ₁ : C(endZeros e H, endZeros (endReverse e) (-H)) := φ
  let φ₂ : C(endZeros (endReverse e) (-H), endZeros e H) := φ.symm
  obtain ⟨H', hH', hlt⟩ := h.reverse.exists_lt_of_disc (isOpenEmbedding_endReverse he) hF
    (fun p hp => ⟨(range_endReverse e).symm ▸ hFW p hp, neg_nonneg.2 (hlow p hp)⟩) (φ₁.comp R)
    (fun z => hR z) fun hn => hess (by
      have h1 : φ₂.comp (φ₁.comp R) = R := ContinuousMap.ext fun z => φ.symm_apply_apply (R z)
      exact h1 ▸ hn.comp_right φ₂)
  have hback : endReverse (endReverse e) = e := funext fun p => by simp [endReverse]
  have hZ : endZeros e (-H') = endZeros (endReverse e) H' := by
    ext x
    simp [endZeros, range_endReverse]
  refine hmin (-H') (hback ▸ hH'.reverse) ?_
  rw [hZ, ← endZeros_reverse e H]
  exact hlt

omit [CompactSpace Sig] [ConnectedSpace Sig] [T2Space N] [SigmaCompactSpace N]
  [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A path between points of a path connected set which contains a whole level of the product is
homotopic to one in that set. -/
theorem exists_homotopic_path_in (he : IsOpenEmbedding e) {P : Set (range e)}
    (hP : IsPathConnected P) {T : ℝ}
    (hT : ∀ x : Sig, (⟨e (x, T), mem_range_self _⟩ : range e) ∈ P) {x₀ : Sig} {u v : range e}
    (hu : u ∈ P) (hv : v ∈ P) (γ : Path u v) :
    ∃ γ' : Path u v, γ.Homotopic γ' ∧ ∀ t, γ' t ∈ P := by
  let ψ : Sig × ℝ ≃ₜ range e := he.isEmbedding.toHomeomorph
  have hψ : ∀ x, ψ (x, T) ∈ P := fun x => hT x
  obtain ⟨ρu, hρu⟩ := hP.joinedIn u hu (ψ (x₀, T)) (hψ x₀)
  obtain ⟨ρv, hρv⟩ := hP.joinedIn v hv (ψ (x₀, T)) (hψ x₀)
  let l : Path (ψ (x₀, T)) (ψ (x₀, T)) := ρu.symm.trans (γ.trans ρv)
  let g : Path (x₀, T) (x₀, T) :=
    (l.map ψ.symm.continuous).cast (ψ.symm_apply_apply _).symm (ψ.symm_apply_apply _).symm
  let g' : Path (x₀, T) (x₀, T) := (g.map continuous_fst).prod (Path.refl T)
  have hg : g.Homotopic g' := by
    obtain ⟨Q⟩ := SimplyConnectedSpace.paths_homotopic (g.map continuous_snd) (Path.refl T)
    exact ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.refl (g.map continuous_fst)) Q).cast
      rfl rfl⟩
  obtain ⟨K⟩ := hg
  have hl : l.Homotopic (g'.map ψ.continuous) :=
    ⟨{ toFun := fun z => ψ (K z)
       continuous_toFun := ψ.continuous.comp K.continuous
       map_zero_left := fun t => by
         rw [K.apply_zero]
         exact ψ.apply_symm_apply (l t)
       map_one_left := fun t => by rw [K.apply_one]; rfl
       prop' := fun t x hx => (congrArg ψ (K.prop' t x hx)).trans (ψ.apply_symm_apply (l x)) }⟩
  refine ⟨ρu.trans ((g'.map ψ.continuous).trans ρv.symm), ?_, fun t => ?_⟩
  · refine Path.Homotopic.Quotient.eq.1 ?_
    have hl' := Path.Homotopic.Quotient.eq.2 hl
    simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hl' ⊢
    rw [← hl', Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
  · have hm : (ρu.trans ((g'.map ψ.continuous).trans ρv.symm)) t ∈
        range ρu ∪ (range (g'.map ψ.continuous) ∪ range ρv) := by
      rw [← Path.symm_range ρv, ← Path.trans_range, ← Path.trans_range]
      exact mem_range_self t
    rcases hm with ⟨r, hr⟩ | ⟨r, hr⟩ | ⟨r, hr⟩ <;> rw [← hr]
    exacts [hρu r, hψ _, hρv r]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [CompactSpace Sig]
  [ConnectedSpace Sig] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Over a path connected set which contains a whole level, a covering with connected total space
is path connected. -/
theorem isPathConnected_preimage_of_level (he : IsOpenEmbedding e) {P : Set (range e)}
    (hP : IsPathConnected P) {T : ℝ}
    (hT : ∀ x : Sig, (⟨e (x, T), mem_range_self _⟩ : range e) ∈ P) (x₀ : Sig) {E : Type*}
    [TopologicalSpace E] [PathConnectedSpace E] {p : E → range e} (hp : IsCoveringMap p)
    (hps : Function.Surjective p) : IsPathConnected (p ⁻¹' P) := by
  obtain ⟨w, hw⟩ := hP.nonempty
  obtain ⟨z, rfl⟩ := hps w
  refine ⟨z, hw, fun {v} hv => ?_⟩
  let η := PathConnectedSpace.somePath z v
  obtain ⟨γ', hγ, hγ'⟩ := exists_homotopic_path_in he hP hT (x₀ := x₀) hw hv
    (η.map hp.continuous)
  have hend := hp.liftPath_apply_one_eq_of_homotopicRel hγ z
    (η.map hp.continuous).source γ'.source
  rw [show hp.liftPath (η.map hp.continuous).toContinuousMap z (η.map hp.continuous).source =
    η.toContinuousMap from ((hp.eq_liftPath_iff' (Γ := η.toContinuousMap) _).2
      ⟨rfl, η.source⟩).symm] at hend
  refine ⟨⟨hp.liftPath γ'.toContinuousMap z γ'.source, hp.liftPath_zero .., ?_⟩, fun t => ?_⟩
  · exact hend.symm.trans η.target
  · change p (hp.liftPath γ'.toContinuousMap z γ'.source t) ∈ P
    rw [show p (hp.liftPath γ'.toContinuousMap z γ'.source t) = γ' t from
      congrFun (hp.liftPath_lifts ..) t]
    exact hγ' t

/-- The zeros of an end level are surjective on fundamental groups into the image of the product
when they are connected. -/
theorem IsEndLevel.surjective_of_isConnected (he : IsOpenEmbedding e) (h : IsEndLevel e H)
    (hS : IsConnected (endZeros e H)) (s : endZeros e H) :
    Function.Surjective (FundamentalGroup.map
      (⟨inclusion (fun _ hx => hx.1), continuous_inclusion _⟩ : C(endZeros e H, range e)) s) := by
  obtain ⟨ε, c, hε, hc, hcW, hcH, hc0⟩ := h.exists_slab he
  obtain ⟨R, hR⟩ := h.ends
  obtain ⟨x₀⟩ := (inferInstance : Nonempty Sig)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := he.isOpen_range.locallyPathConnectedSpace
  have := Subtype.connectedSpace (isConnected_range he.continuous)
  have : PathConnectedSpace (range e) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨E, _, p, hp, hps, _, _⟩ := exists_simplyConnected_covering (X := range e) fun x => by
    obtain ⟨V, hVO, hV, hxV, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡 3) (x : N) _
      (he.isOpen_range.mem_nhds x.2)
    refine ⟨Subtype.val ⁻¹' V, (hV.preimage continuous_subtype_val).mem_nhds hxV,
      fun a l hl => ?_⟩
    have := hs.simplyConnectedSpace
    let l' : Path (⟨a, l.source ▸ hl (mem_range_self 0)⟩ : V)
        ⟨a, l.source ▸ hl (mem_range_self 0)⟩ :=
      { toFun := fun t => ⟨(l t : N), hl (mem_range_self t)⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (congrArg (fun z : range e => (z : N)) l.source)
        target' := Subtype.ext (congrArg (fun z : range e => (z : N)) l.target) }
    exact (SimplyConnectedSpace.paths_homotopic l' (Path.refl _)).map
      ⟨fun z => (⟨z.1, hVO z.2⟩ : range e), by fun_prop⟩
  have : LocallyPathConnectedSpace E :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hp.isLocalHomeomorph
  set Cs : Set (range e) := Subtype.val ⁻¹' endZeros e H
  have hCs : IsCompact Cs := by
    rw [IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.2 fun x hx => hx.1]
    exact h.isCompact_endZeros he
  let cX : Cs × Ioo (-1 : ℝ) 1 → range e := fun q =>
    ⟨c (⟨q.1.1, q.1.2⟩, q.2), hcW (mem_range_self _)⟩
  let φ : Cs ≃ₜ endZeros e H :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨⟨x, x.2.1⟩, x.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcX : IsOpenEmbedding cX := he.isOpen_range.isOpenEmbedding_subtypeVal.of_comp _
    (hc.comp (φ.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
  have hcX0 : ∀ x : Cs, cX (x, ⟨0, by simp⟩) = x := fun x => Subtype.ext (hc0 (φ x))
  -- both sides stay connected in the covering
  set Up : Set (range e) := {x | 0 < H x}
  set Dn : Set (range e) := {x | H x < 0}
  have hopen : ∀ {S : Set N} (U : Set (range e)), IsConnected S → IsOpen U →
      Subtype.val '' U = S → IsPathConnected U := fun {S} U hS' hU hUS => by
    refine (hU.isConnected_iff_isPathConnected).1 ⟨?_, ?_⟩
    · exact (hUS ▸ hS'.nonempty).of_image
    · exact IsInducing.subtypeVal.isPreconnected_image.1 (hUS ▸ hS'.isPreconnected)
  have hHW : Continuous fun x : range e => H x :=
    h.smooth.continuousOn.comp_continuous continuous_subtype_val fun x => x.2
  have hUp : IsPathConnected (p ⁻¹' Up) := isPathConnected_preimage_of_level he
    (hopen Up (h.isConnected_upper he hS) (isOpen_lt continuous_const hHW) (by
      ext x; simp [Up, and_comm]))
    (T := R) (fun x => (hR x R).2 le_rfl) x₀ hp hps
  have hDn : IsPathConnected (p ⁻¹' Dn) := isPathConnected_preimage_of_level he
    (hopen Dn (h.isConnected_lower he hS) (isOpen_lt hHW continuous_const) (by
      ext x; simp [Dn, and_comm]))
    (T := -R) (fun x => (hR x (-R)).1 le_rfl) x₀ hp hps
  set x : range e := ⟨s, s.2.1⟩
  obtain ⟨z₀, hz₀⟩ := hps x
  have hz₀C : p z₀ ∈ Cs := show (p z₀ : N) ∈ endZeros e H by rw [hz₀]; exact s.2
  obtain ⟨f, hf0, hfs⟩ := TwoSidedLift.exists_sideFun hCs hcX hcX0 hp hz₀C
  -- each side meets each neighbourhood of a wall
  have hnear : ∀ z, p z ∈ Cs → ∀ U ∈ 𝓝 z,
      (∃ u ∈ U, p u ∈ Up ∧ 0 < TwoSidedLift.height cX (p u)) ∧
      ∃ u ∈ U, p u ∈ Dn ∧ TwoSidedLift.height cX (p u) < 0 := by
    intro z hz U hU
    have hpU : p '' U ∈ 𝓝 (p z) := hp.isLocalHomeomorph.isOpenMap.image_mem_nhds hU
    have hlim : Tendsto (fun t : Ioo (-1 : ℝ) 1 => cX (⟨p z, hz⟩, t)) (𝓝 ⟨0, by simp⟩)
        (𝓝 (p z)) := by
      have hct : Continuous fun t : Ioo (-1 : ℝ) 1 => cX (⟨p z, hz⟩, t) :=
        hcX.continuous.comp (Continuous.prodMk continuous_const continuous_id)
      simpa [hcX0] using hct.tendsto ⟨0, by simp⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hlim hpU)
    have hmin : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    constructor
    · let τ : Ioo (-1 : ℝ) 1 := ⟨min (δ / 2) (1 / 2), by
        constructor <;> linarith [min_le_right (δ / 2) (1 / 2)]⟩
      obtain ⟨u, hu, hup⟩ : ∃ u ∈ U, p u = cX (⟨p z, hz⟩, τ) := hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_0_eq_abs, abs_of_pos hmin]
        linarith [min_le_left (δ / 2) (1 / 2)])
      refine ⟨u, hu, ?_, ?_⟩
      · change 0 < H (p u)
        rw [hup]
        exact (hcH _ _).symm ▸ mul_pos hε hmin
      · rw [hup, TwoSidedLift.height_apply hcX.injective]
        exact hmin
    · let τ : Ioo (-1 : ℝ) 1 := ⟨-min (δ / 2) (1 / 2), by
        constructor <;> linarith [min_le_right (δ / 2) (1 / 2)]⟩
      obtain ⟨u, hu, hup⟩ : ∃ u ∈ U, p u = cX (⟨p z, hz⟩, τ) := hball (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_0_eq_abs, abs_neg, abs_of_pos hmin]
        linarith [min_le_left (δ / 2) (1 / 2)])
      refine ⟨u, hu, ?_, ?_⟩
      · change H (p u) < 0
        rw [hup]
        exact (hcH _ _).symm ▸ mul_neg_of_pos_of_neg hε (neg_lt_zero.2 hmin)
      · rw [hup, TwoSidedLift.height_apply hcX.injective]
        exact neg_lt_zero.2 hmin
  have hne : ∀ u, p u ∈ Up ∪ Dn → f u ≠ 0 := fun u hu h0 => by
    have h1 : p u ∈ Cs := connectedComponentIn_subset (p ⁻¹' Cs) z₀ ((hf0 u).1 h0)
    have h2 : H (p u) = 0 := h1.2
    exact hu.elim (fun hh => hh.ne' h2) fun hh => hh.ne h2
  obtain ⟨⟨a, ha, haU, hah⟩, b, hb, hbD, hbh⟩ :=
    hnear z₀ hz₀C _ (hfs z₀ (mem_connectedComponentIn hz₀C))
  have hfa : 0 < f a := sign_eq_one_iff.1 (ha.trans (sign_pos hah))
  have hfb : f b < 0 := sign_eq_neg_one_iff.1 (hb.trans (sign_neg hbh))
  have hwall : p ⁻¹' Cs ⊆ connectedComponentIn (p ⁻¹' Cs) z₀ := fun z hz => by
    refine (hf0 z).1 (by_contra fun h0 => ?_)
    have hev : ∀ᶠ u in 𝓝 z, (0 < f u ↔ 0 < f z) := by
      rcases Ne.lt_or_gt h0 with h' | h'
      · filter_upwards [f.continuous.continuousAt.eventually (gt_mem_nhds h')] with u hu
        exact iff_of_false hu.le.not_gt h'.le.not_gt
      · filter_upwards [f.continuous.continuousAt.eventually (lt_mem_nhds h')] with u hu
        exact iff_of_true hu h'
    obtain ⟨⟨u, hu, huU, -⟩, v, hv, hvD, -⟩ := hnear z hz _ hev
    have h1 := (TwoSidedLift.pos_iff_of_isPreconnected f.continuous
      hUp.isConnected.isPreconnected (fun w hw => hne w (.inl hw)) huU haU).2 hfa
    have h2 := (TwoSidedLift.pos_iff_of_isPreconnected f.continuous
      hDn.isConnected.isPreconnected (fun w hw => hne w (.inr hw)) hvD hbD).1 (hv.2 (hu.1 h1))
    exact h2.not_gt hfb
  have hpre : IsPreconnected (p ⁻¹' Cs) := by
    rw [hwall.antisymm (connectedComponentIn_subset _ _)]
    exact isPreconnected_connectedComponentIn
  have := (h.isTopologicalManifoldWithBoundary_endZeros he).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Cs :=
    locallyPathConnectedSpace_of_isLocalHomeomorph φ.isLocalHomeomorph
  have : LocallyPathConnectedSpace ↥(p ⁻¹' Cs) := locallyPathConnectedSpace_of_isLocalHomeomorph
    (((isCoveringMap_iff_isCoveringMapOn_univ.1 hp).mono (subset_univ Cs)
      ).isCoveringMap_restrictPreimage.isLocalHomeomorph)
  have := Subtype.connectedSpace (⟨⟨z₀, hz₀C⟩, hpre⟩ : IsConnected (p ⁻¹' Cs))
  have : PathConnectedSpace ↥(p ⁻¹' Cs) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  intro g
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  let z₁ := hp.liftPath γ.toContinuousMap z₀ (γ.source.trans hz₀.symm) 1
  have hz₁ : p z₁ = x := (congrFun (hp.liftPath_lifts ..) 1).trans γ.target
  have hz₁C : p z₁ ∈ Cs := show (p z₁ : N) ∈ endZeros e H by rw [hz₁]; exact s.2
  let δ := PathConnectedSpace.somePath (⟨z₀, hz₀C⟩ : ↥(p ⁻¹' Cs)) ⟨z₁, hz₁C⟩
  let γS : Path s s :=
    { toFun := fun t => φ ⟨p (δ t).1, (δ t).2⟩
      continuous_toFun := φ.continuous.comp
        ((hp.continuous.comp (continuous_subtype_val.comp δ.continuous)).subtype_mk _)
      source' := by rw [δ.source]; exact Subtype.ext (congrArg (fun w : range e => (w : N)) hz₀)
      target' := by rw [δ.target]; exact Subtype.ext (congrArg (fun w : range e => (w : N)) hz₁) }
  refine ⟨Path.Homotopic.Quotient.mk γS, Path.Homotopic.Quotient.eq.2 ?_⟩
  let Γ : Path z₀ z₁ := ⟨hp.liftPath γ.toContinuousMap z₀ (γ.source.trans hz₀.symm),
    hp.liftPath_zero .., rfl⟩
  obtain ⟨K⟩ := SimplyConnectedSpace.paths_homotopic (δ.map continuous_subtype_val) Γ
  exact ⟨{ toFun := fun q => p (K q)
           continuous_toFun := hp.continuous.comp K.continuous
           map_zero_left := fun t => by rw [K.apply_zero]; rfl
           map_one_left := fun t => by
             rw [K.apply_one]
             exact congrFun (hp.liftPath_lifts γ.toContinuousMap z₀ (γ.source.trans hz₀.symm)) t
           prop' := fun t y hy => (congrArg p (K.prop' t y hy)).trans rfl }⟩

/-- An open embedding of a product with the line into a σ-compact 3-manifold has an end surface. -/
theorem exists_isEndSurface (he : IsOpenEmbedding e) : ∃ H, IsEndSurface e H := by
  classical
  obtain ⟨H₀, hH₀⟩ := exists_isEndLevel he
  obtain ⟨H, h, hmin⟩ : ∃ H, IsEndLevel e H ∧ ∀ H', IsEndLevel e H' →
      ¬ surfaceMeasure (endZeros e H') < surfaceMeasure (endZeros e H) := by
    obtain ⟨_, ⟨H, h, rfl⟩, hmin⟩ := wellFounded_lt.has_min
      ((fun H => surfaceMeasure (endZeros e H)) '' {H | IsEndLevel e H}) ⟨_, H₀, hH₀, rfl⟩
    exact ⟨H, h, fun H' hH' => hmin _ ⟨H', hH', rfl⟩⟩
  have hS : IsConnected (endZeros e H) := by
    by_contra hS
    obtain ⟨H', hH', hlt⟩ := h.exists_lt_of_not_isConnected he hS
    exact hmin H' hH' hlt
  have hinj := h.injective_of_minimal he hmin
  -- make the level `-1` and `1` away from the slab
  obtain ⟨ε, c, hε, hc, hcW, hcH, hc0⟩ := h.exists_slab he
  obtain ⟨σ, hσ, hσid, hσp, hσn, -, hσpos, hσ0⟩ := exists_signProfile
  let H' : N → ℝ := fun z =>
    if z ∈ range c then σ (2 * (H z / ε)) else if 0 < H z then 1 else -1
  have hK := h.isCompact_slabMiddle he hc.continuous isClosed_univ
  have hout : ∀ z ∈ range e, z ∉ slabMiddle c univ →
      H z ≠ 0 ∧ H' z = if 0 < H z then 1 else -1 := by
    intro z hz hm
    refine ⟨fun h0 => hm ⟨(⟨z, hz, h0⟩, ⟨0, by simp⟩), ⟨mem_univ _, by norm_num⟩, hc0 _⟩, ?_⟩
    by_cases hzc : z ∈ range c
    · obtain ⟨⟨r, t⟩, rfl⟩ := hzc
      have ht : (t : ℝ) ∉ Icc (-(1 / 2)) (1 / 2) := fun ht => hm ⟨(r, t), ⟨mem_univ r, ht⟩, rfl⟩
      simp only [H', if_pos (mem_range_self (f := c) (r, t)), hcH, mul_div_cancel_left₀ _ hε.ne']
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [hσn _ (by linarith), if_neg (not_lt.2 (by nlinarith))]
      · rw [hσp _ (by linarith), if_pos (by nlinarith)]
    · exact if_neg hzc
  have hsign : ∀ z ∈ range e, (0 < H' z ↔ 0 < H z) ∧ (H' z = 0 ↔ H z = 0) := by
    intro z hz
    by_cases hzc : z ∈ range c
    · simp only [H', if_pos hzc, hσpos, hσ0]
      constructor
      · rw [mul_pos_iff_of_pos_left two_pos, div_pos_iff_of_pos_right hε]
      · simp [hε.ne']
    · obtain ⟨h0, heq⟩ := hout z hz fun hm => hzc (image_subset_range _ _ hm)
      rw [heq]
      split_ifs with hp
      · simp [hp, h0]
      · simp [hp, h0]
  obtain ⟨R₀, hR₀0, hR₀⟩ := exists_subset_endBand he hK ((image_subset_range _ _).trans hcW)
  obtain ⟨R, hR⟩ := h.ends
  have hfar : ∀ a t, R₀ ≤ |t| → H' (e (a, t)) = if 0 < H (e (a, t)) then 1 else -1 := fun a t ht =>
    (hout _ (mem_range_self _) fun hm => by
      obtain ⟨q, ⟨-, hq⟩, hqe⟩ := hR₀ hm
      rw [he.injective hqe] at hq
      exact ((abs_lt.2 hq).trans_le ht).false).2
  have hH' : IsEndLevel e H' := by
    refine ⟨fun z hz => ContMDiffAt.contMDiffWithinAt ?_, fun z hz h0 => ?_, R,
      fun a t => ⟨fun ht => ?_, fun ht => (hsign _ (mem_range_self _)).1.2 ((hR a t).2 ht)⟩⟩
    · by_cases hzc : z ∈ range c
      · exact ((hσ.comp (contDiff_const.mul (contDiff_id.div_const ε))).contMDiff.contMDiffAt.comp
          z (h.smooth.contMDiffAt (he.isOpen_range.mem_nhds hz))).congr_of_eventuallyEq
          (eventuallyEq_of_mem (hc.isOpen_range.mem_nhds hzc) fun y hy => if_pos hy)
      · have hm : z ∉ slabMiddle c univ := fun hm => hzc (image_subset_range _ _ hm)
        refine (contMDiffAt_const (c := if 0 < H z then (1 : ℝ) else -1)).congr_of_eventuallyEq ?_
        have hHc : ContinuousAt H z :=
          h.smooth.continuousOn.continuousAt (he.isOpen_range.mem_nhds hz)
        have hsg : ∀ᶠ y in 𝓝 z, (0 < H y ↔ 0 < H z) := by
          rcases (hout z hz hm).1.lt_or_gt with h' | h'
          · filter_upwards [hHc.eventually (gt_mem_nhds h')] with y hy
            exact iff_of_false hy.le.not_gt h'.le.not_gt
          · filter_upwards [hHc.eventually (lt_mem_nhds h')] with y hy
            exact iff_of_true hy h'
        filter_upwards [hsg, he.isOpen_range.mem_nhds hz,
          hK.isClosed.isOpen_compl.mem_nhds hm] with y hy hy' hy''
        rw [(hout y hy' hy'').2]
        simp only [hy]
    · have hz0 := (hsign z hz).2.1 h0
      have hev : H' =ᶠ[𝓝 z] fun y => (2 / ε) • H y := by
        filter_upwards [(hc.isOpenMap _ (isOpen_univ.prod (isOpen_lt (by fun_prop)
          continuous_const))).mem_nhds (⟨(⟨z, hz, hz0⟩, ⟨0, by simp⟩), ⟨mem_univ _, by
            change |(0 : ℝ)| < 1 / 4; norm_num⟩, hc0 _⟩ :
              z ∈ c '' univ ×ˢ {t : Ioo (-1 : ℝ) 1 | |(t : ℝ)| < 1 / 4})] with y hy
        obtain ⟨⟨r, t⟩, ⟨-, ht⟩, rfl⟩ := hy
        simp only [H', if_pos (mem_range_self (f := c) (r, t)), hcH,
          mul_div_cancel_left₀ _ hε.ne']
        rw [hσid _ (by rw [abs_mul, abs_two]; linarith [show |(t : ℝ)| < 1 / 4 from ht]),
          smul_eq_mul]
        field_simp
      rw [hev.mfderiv_eq, show (fun y => (2 / ε) • H y) = (2 / ε) • H from rfl, const_smul_mfderiv
        ((h.smooth.contMDiffAt (he.isOpen_range.mem_nhds hz)).mdifferentiableAt (by simp))]
      exact smul_ne_zero (div_ne_zero two_ne_zero hε.ne') (h.regular z hz hz0)
    · obtain ⟨h1, h2⟩ := hsign _ (mem_range_self (a, t))
      have hneg := (hR a t).1 ht
      exact lt_of_le_of_ne (not_lt.1 fun hp => hneg.not_gt (h1.1 hp)) fun h0 => hneg.ne (h2.1 h0)
  have hZ : endZeros e H' = endZeros e H := by
    ext z
    exact and_congr_right fun hz => (hsign z hz).2
  have hconn : IsConnected (endZeros e H') := hZ ▸ hS
  refine ⟨H', hH', ⟨max R R₀, fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩, hconn,
    hH'.isConnected_lower he hconn, hH'.isConnected_upper he hconn,
    fun s => ⟨?_, hH'.surjective_of_isConnected he hconn s⟩⟩
  · rw [hfar a t (by linarith [le_max_right R R₀, neg_le_abs t]),
      if_neg (not_lt.2 ((hR a t).1 (by linarith [le_max_left R R₀])).le)]
  · rw [hfar a t (by linarith [le_max_right R R₀, le_abs_self t]),
      if_pos ((hR a t).2 (le_trans (le_max_left R R₀) ht))]
  · exact hH'.injective_of_minimal he (fun H'' hH'' => hZ.symm ▸ hmin H'' hH'') s

end Canon
