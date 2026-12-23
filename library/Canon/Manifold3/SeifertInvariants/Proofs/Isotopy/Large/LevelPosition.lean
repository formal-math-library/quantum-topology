import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Large.LevelPosition.Segments
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.LevelPosition.Circles

/-!
# An essential position made a level position

Two torus systems with a common tube in essential position are brought to level position: an
isotopy in the bands of the first carries the crossing circles to levels, which are fibres, one in
the bands of the second makes them the images of levels there, and between these levels the
straightened bands lie in single solid tori.

## Main results

* `Manifold3.SeifertIsotopy.exists_isLevelPosition`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S S' : SeifertFibration M} {T : S.FibredTube} {T' : S'.FibredTube}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Common tubes have one open part. -/
theorem IsCommonTube.openPart_eq (hc : IsCommonTube T T') : T'.openPart = T.openPart := by
  unfold SeifertFibration.FibredTube.openPart
  rw [hc.toFun_eq]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A fibre of the second fibration inside a common tube is one of the first. -/
theorem IsCommonTube.mem_classes (hc : IsCommonTube T T') {L : Set M}
    (hL : L ∈ S'.fibres.classes) (hLT : L ⊆ range T.toFun) : L ∈ S.fibres.classes := by
  obtain ⟨a, rfl⟩ := hL
  have ha : a ∈ range T.toFun := hLT (S'.fibres.refl a)
  refine ⟨a, ext fun w => ?_⟩
  show S'.fibres w a ↔ S.fibres w a
  exact ⟨fun h => S.fibres.symm ((hc.rel_iff ha w).2 (S'.fibres.symm h)),
    fun h => S'.fibres.symm ((hc.rel_iff ha w).1 (S.fibres.symm h))⟩

/-- **An essential position is made a level position** by isotopies in the bands of the two
systems, still on the tube. -/
theorem exists_isLevelPosition (hc : IsCommonTube T T') (A : TorusSystem S' T')
    (B : TorusSystem S T) (h : M ≃ₜ M) (hh : Canon.IsIsotopicToIdRel (range T.toFun) h)
    (hpos : IsEssentialPosition A B h) :
    ∃ h', Canon.IsIsotopicToIdRel (range T.toFun) h' ∧ IsLevelPosition A B h' := by
  classical
  have := S.t2Space
  have hTT : range T'.toFun = range T.toFun := by rw [hc.toFun_eq]
  obtain ⟨m, γ, ξ, hN, hdis, hξ, hess⟩ := exists_crossing_circles hpos
  have hγFG : ∀ k, range (γ k) ⊆ B.frame ∩ h '' A.frame := fun k =>
    hN ▸ subset_iUnion (fun k => range (γ k)) k
  have hγξ : ∀ k, range (γ k) ⊆ range (ξ k) := fun k =>
    range_subset_iff.2 fun u => ⟨_, (hξ k).2.2.1 u⟩
  have hγT : ∀ k, ∀ u, γ k u ∉ range T.toFun := fun k u =>
    (hξ k).2.1 (hγξ k (mem_range_self u))
  have hγinj : ∀ k, Injective (γ k) := fun k u v huv => by
    rw [← (hξ k).2.2.1, ← (hξ k).2.2.1] at huv
    exact congrArg (fun x : (Circle × ℝ) × ℝ => x.1.1) ((hξ k).1.injective huv)
  have hγdis : Pairwise fun k l => Disjoint (range (γ k)) (range (γ l)) := fun k l hkl =>
    (hdis hkl).mono (hγξ k) (hγξ l)
  -- the circles become fibres of the first system
  obtain ⟨g, hg, hgB, hgl⟩ := B.exists_level_move γ hγinj
    (fun k => range_subset_iff.2 fun u => ⟨(hγFG k (mem_range_self u)).1, hγT k u⟩) hγdis
    fun k => (hess k).1
  -- their preimages become levels of the second system
  have hhout : ∀ {y}, h.symm y ∈ range T.toFun → y ∈ range T.toFun := fun {y} hy => by
    have := apply_of_isIsotopicToIdRel hh hy
    rw [h.apply_symm_apply] at this
    exact this ▸ hy
  obtain ⟨f, hf, hfA, hfl⟩ := A.exists_level_move
    (fun k => (h.symm : C(M, M)).comp (γ k)) (fun k => h.symm.injective.comp (hγinj k))
    (fun k => range_subset_iff.2 fun u => by
      obtain ⟨a, ha, hau⟩ := (hγFG k (mem_range_self u)).2
      refine ⟨?_, fun hT => hγT k u (hhout (hTT ▸ hT))⟩
      show h.symm (γ k u) ∈ A.frame
      rwa [← hau, h.symm_apply_apply])
    (fun k l hkl => by
      simp only [ContinuousMap.coe_comp, range_comp]
      exact (disjoint_image_iff h.symm.injective).2 (hγdis hkl))
    (fun k c hck hn => (hess k).2
      ((⟨fun y => ⟨h y, mem_image_of_mem h y.2⟩, by fun_prop⟩ :
        C(A.frame, (h '' A.frame : Set M))).comp c)
      (fun u => show h (c u : M) = γ k u by rw [hck]; exact h.apply_symm_apply _)
      (hn.comp_right _))
  rw [hTT] at hf
  set h' : M ≃ₜ M := f.symm.trans (h.trans g)
  have hh' : Canon.IsIsotopicToIdRel (range T.toFun) h' := hf.symm.trans (hh.trans hg)
  have hfix : ∀ x ∈ range T.toFun, h' x = x := fun x hx => apply_of_isIsotopicToIdRel hh' hx
  choose i t ht0 ht1 hit using hfl
  have hcore : ∀ k, h' '' A.level (i k) (t k) = g '' range (γ k) := fun k => by
    rw [← hit k, show ⇑h' = g ∘ h ∘ f.symm from rfl, image_comp, image_comp, ← image_comp f.symm,
      f.symm_comp_self, image_id, ContinuousMap.coe_comp, range_comp, ← image_comp, ← image_comp]
    exact image_congr fun y _ => congrArg g (h.apply_symm_apply y)
  have hG : h' '' A.frame = g '' (h '' A.frame) := by
    rw [show ⇑h' = g ∘ h ∘ f.symm from rfl, image_comp, image_comp]
    congr 2
    conv_lhs => rw [← hfA, ← image_comp, f.symm_comp_self, image_id]
  have hgF : ∀ y, g y ∈ B.frame ↔ y ∈ B.frame := fun y => by
    conv_lhs => rw [← hgB, g.injective.mem_set_image]
  have hchartT : ∀ k q, g (ξ k q) ∉ range T'.toFun := fun k q hq => by
    rw [hTT] at hq
    have := (hξ k).2.1 (mem_range_self q)
    exact this (g.injective (apply_of_isIsotopicToIdRel hg hq) ▸ hq)
  refine ⟨h', hh', fun i₀ => ?_⟩
  have hFmem : ∀ a : Circle × I,
      h' (A.band i₀ (a, 0)) ∈ B.frame ↔ ∃ k, i k = i₀ ∧ t k = a.2 := fun a => by
    constructor
    · intro hF
      have hG' : h' (A.band i₀ (a, 0)) ∈ g '' (h '' A.frame) :=
        hG ▸ mem_image_of_mem h' ((A.band_mem_frame_iff i₀ _).2 rfl)
      obtain ⟨y, hy, hgy⟩ := hG'
      have hyN : y ∈ B.frame ∩ h '' A.frame := ⟨(hgF y).1 (hgy ▸ hF), hy⟩
      rw [hN] at hyN
      obtain ⟨k, hk⟩ := mem_iUnion.1 hyN
      obtain ⟨x, ⟨z, rfl⟩, hx⟩ := (hcore k).ge (mem_image_of_mem g hk)
      have e := Subtype.ext (h'.injective (hx.trans hgy))
      obtain rfl : i k = i₀ := by
        by_contra hne
        exact disjoint_left.1 (A.disjoint_band hne) (mem_range_self _) ⟨_, e.symm⟩
      exact ⟨k, rfl, congrArg (fun q : (Circle × I) × ℝ => q.1.2)
        ((A.isBand_band (i k)).isOpenEmbedding.injective e)⟩
    · rintro ⟨k, rfl, hk⟩
      obtain ⟨y, hy, hgy⟩ := (hcore k).le (mem_image_of_mem h'
        (hk ▸ mem_range_self a.1 : (A.band (i k) ((a.1, a.2), 0) : M) ∈ A.level (i k) (t k)))
      exact hgy ▸ (hgF y).2 (hγFG k hy).1
  obtain ⟨E, hE, hE0, hET, hEF⟩ := A.exists_straightened_band (B.isClosed_frame) (h := h')
    (fun x hx => hfix x (hTT ▸ hx)) (fun k => (i k, t k)) (fun k => g ∘ ξ k)
    (fun k => g.isOpenEmbedding.comp (hξ k).1) hchartT
    (fun k l hkl => by
      simp only [range_comp]
      exact (disjoint_image_iff g.injective).2 (hdis hkl))
    (fun k q => (hgF _).trans ((hξ k).2.2.2.1 q))
    (fun k q => by rw [hG, comp_apply, g.injective.mem_set_image]; exact (hξ k).2.2.2.2 q)
    (fun k => by rw [hcore, range_comp]; exact image_mono (hγξ k)) i₀
    (fun a ha => ((hFmem a).1 ha).imp fun k hk => Prod.ext hk.1 hk.2)
  obtain ⟨n, u, hu, hu0, hu1, humem, j, c, hband, hmid, hne⟩ := B.exists_segments hTT
    hc.openPart_eq hE hET ((Finset.univ.filter fun k => i k = i₀).image t) fun q => by
      rw [hEF, hFmem]
      simp [eq_comm]
  refine ⟨n, u, hu, hu0, hu1, fun k => ?_, j, c, hband,
    fun k z s => (hmid k z s).trans (hE0 _), hne⟩
  rcases (or_assoc.2 (humem k)) with hk | hk
  · have hsub : A.level i₀ (u k) ⊆ range T.toFun := range_subset_iff.2 fun z =>
      hTT ▸ not_not.1 fun hz => by
        have := (band_notMem_range_iff T' (A.isBand_band i₀) ((z, u k), 0)).1 hz
        exact hk.elim this.1 this.2
    rw [(image_congr fun y hy => hfix y (hsub hy)).trans (image_id' _)]
    exact hc.mem_classes (A.fibre_band i₀ (u k) 0) hsub
  · obtain ⟨l, hl, hlu⟩ := Finset.mem_image.1 hk
    rw [← hlu, ← (Finset.mem_filter.1 hl).2, hcore]
    obtain ⟨b, v, -, -, hgv⟩ := hgl l
    rw [hgv]
    exact B.fibre_band b v 0

end Manifold3.SeifertIsotopy
