/-
Cuts along isotopic curves are linked by disjoint ones.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CurveChain
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutLift
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.CutRank

/-!
# Cuts along isotopic curves

On a connected surface of genus at most one two non-separating cuts are chained by linked cuts
when a map isotopic to the identity carries the curve of the one to that of the other.  The
isotopy may move the curves across the marked points: a band about the curve moves along, its
parallels at nearby times are disjoint, and all but finitely many miss the marked points.

## Main results

* `FarTopology.ConformalBlocks.reflTransGen_isLinked_of_isotopic`: the chain.
-/

open Set Function Filter Topology
open BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {Y : MarkedSurface}

/-- The image of a band under a diffeomorphism is a band. -/
theorem isAnnularBand_comp_diffeomorph {e : ℝ × ℝ → Y.surface.carrier}
    (he : Port.IsAnnularBand (𝓡 2) e)
    (f : Y.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Y.surface.carrier) :
    Port.IsAnnularBand (𝓡 2) (f ∘ e) where
  contMDiff := f.contMDiff.comp he.contMDiff
  periodic x s := congrArg f (he.periodic x s)
  injective_mod p q h := he.injective_mod p q (f.injective h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q (f.contMDiff.mdifferentiableAt (by simp))
      (he.contMDiff.mdifferentiableAt (by simp))]
    exact (f.mfderivToContinuousLinearEquiv (by simp) (e q)).bijective.comp (he.bijective_mfderiv q)

/-- A closed set separates the surface without the marked points exactly when it separates the
surface. -/
theorem isPreconnected_compl_diff_iff [ConnectedSpace Y.surface.carrier]
    {C : Set Y.surface.carrier} (hC : IsClosed C) (hne : C.Nonempty) :
    IsPreconnected ((Y.points : Set Y.surface.carrier)ᶜ \ C) ↔ IsPreconnected Cᶜ := by
  rw [show (Y.points : Set Y.surface.carrier)ᶜ \ C = Cᶜ \ (Y.points : Set Y.surface.carrier) from by
    ext x; simp [and_comm]]
  refine ⟨fun h => h.subset_closure sdiff_subset fun x hx => ?_, fun h =>
    Manifold.isPreconnected_diff_finite (I := 𝓡 2)
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) hC.isOpen_compl h
      (fun x _ => BoundarylessManifold.isInteriorPoint) Y.points.finite_toSet⟩
  by_cases hxp : x ∈ (Y.points : Set Y.surface.carrier)
  · rw [mem_closure_iff]
    intro o ho hxo
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hemp
    have hsub : o ∩ Cᶜ ⊆ (Y.points : Set Y.surface.carrier) := fun y hy => by
      by_contra hyp
      exact disjoint_left.1 hemp hy.1 ⟨hy.2, hyp⟩
    have : Nontrivial Y.surface.carrier := ⟨x, hne.some, fun h => hx (h ▸ hne.some_mem)⟩
    have hinf : (o ∩ Cᶜ).Infinite :=
      infinite_of_mem_nhds x ((ho.inter hC.isOpen_compl).mem_nhds ⟨hxo, hx⟩)
    exact hinf (Y.points.finite_toSet.subset hsub)
  · exact subset_closure ⟨hx, hxp⟩

/-- **Cuts along isotopic curves are chained by linked ones**, on a connected surface of genus at
most one. -/
theorem reflTransGen_isLinked_of_isotopic [ConnectedSpace Y.surface.carrier] (hY : HasRankLE 1 Y)
    {A A' : SurfaceCut Y} [ConnectedSpace A.source.surface.carrier]
    {h : Y.surface.carrier → Y.surface.carrier}
    (hh : Port.IsIsotopicToIdIn (𝓡 2) univ h) (him : A'.curve = h '' A.curve) :
    Relation.ReflTransGen IsLinked A A' := by
  obtain ⟨Φ, hΦ, -, h0, rfl, -⟩ := hh
  obtain ⟨γ, hγ, hγY⟩ := A.exists_simpleClosedCurve
  obtain ⟨e, he, he0, -⟩ := Port.exists_annularBand_subset Y.surface.orientation.toPort isOpen_univ
    (subset_univ γ.range)
  set P : Set Y.surface.carrier := (Y.points : Set Y.surface.carrier)
  have hb := fun t => isAnnularBand_comp_diffeomorph he (Φ t)
  set level : ℝ → ℝ → Set Y.surface.carrier := fun t s => ((hb t).parallel s).range
  have hlevel : ∀ t s, level t s = Φ t '' (he.parallel s).range := fun t s =>
    range_comp (Φ t) fun x => e (x, s)
  -- no parallel separates
  have hA : IsPreconnected (he.parallel 0).rangeᶜ := by
    rw [he0, hγ, ← isPreconnected_compl_diff_iff (hγ ▸ γ.isCompact_range.isClosed)
      (hγ ▸ ⟨_, 0, rfl⟩)]
    exact A.connectedSpace_source_iff.1 inferInstance
  have hsep : ∀ t s, IsPreconnected (level t s)ᶜ := fun t s => by
    have h1 := (Port.IsCrossingChainIn.parallel Y.surface.orientation.toPort isOpen_univ he
      (subset_univ _) 0 s).isPreconnected_diff Y.surface.orientation.toPort isOpen_univ
      (by rwa [← compl_eq_univ_sdiff])
    rw [← compl_eq_univ_sdiff] at h1
    rw [hlevel, show (Φ t '' (he.parallel s).range)ᶜ = Φ t '' (he.parallel s).rangeᶜ from
      (image_compl_eq (Φ t).bijective).symm]
    exact h1.image _ (Φ t).contMDiff.continuous.continuousOn
  -- all but finitely many parallels miss the marked points
  have hbad : ∀ t, {s | ¬ Disjoint (level t s) P}.Finite := fun t => by
    refine (Y.points.finite_toSet.image (Port.bandHeight (Φ t ∘ e))).subset fun s hs => ?_
    obtain ⟨x, hxs, hxP⟩ := not_disjoint_iff.1 hs
    exact ⟨x, hxP, ((hb t).mem_range_parallel_iff.1 hxs).2⟩
  have hfree : ∀ t a b, a < b → ∃ s ∈ Ioo a b, Disjoint (level t s) P := fun t a b hab =>
    have ⟨s, hs, hsn⟩ := ((Ioo_infinite hab).sdiff (hbad t)).nonempty
    ⟨s, hs, not_not.1 hsn⟩
  -- cuts along them
  have hcut : ∀ t s, Disjoint (level t s) P → ∃ D : SurfaceCut Y, D.curve = level t s :=
    fun t s hd => exists_surfaceCut_curve_eq (disjoint_left.1 hd)
  have hconn : ∀ {t s} {D : SurfaceCut Y}, D.curve = level t s → Disjoint (level t s) P →
      ConnectedSpace D.source.surface.carrier := fun {t s D} hD hd => by
    rw [D.connectedSpace_source_iff, hD,
      isPreconnected_compl_diff_iff ((hb t).parallel s).isCompact_range.isClosed
        ⟨_, 0, rfl⟩]
    exact hsep t s
  have hlink : ∀ {D D' : SurfaceCut Y}, ConnectedSpace D.source.surface.carrier →
      ConnectedSpace D'.source.surface.carrier → Disjoint D.curve D'.curve → IsLinked D D' :=
    fun {D D'} _ _ hd => ⟨hasRankLE_source D hY, hasRankLE_source D' hY, hd⟩
  -- the cuts of one time are chained
  let R := Relation.ReflTransGen (IsLinked (Y := Y))
  have hsymm : ∀ {D D'}, R D D' → R D' D := fun hR => by
    induction hR with
    | refl => exact .refl
    | tail _ hl ih => exact .head ⟨hl.2.1, hl.1, hl.2.2.symm⟩ ih
  have hsame : ∀ {t s s'} {D D' : SurfaceCut Y}, D.curve = level t s → D'.curve = level t s' →
      Disjoint (level t s) P → Disjoint (level t s') P → R D D' := by
    intro t s s' D D' hD hD' hd hd'
    obtain ⟨u, hu, hdu⟩ := hfree t (max s s') (max s s' + 1) (lt_add_one _)
    obtain ⟨E, hE⟩ := hcut t u hdu
    refine .head (hlink (hconn hD hd) (hconn hE hdu) ?_)
      (.single (hlink (hconn hE hdu) (hconn hD' hd') ?_))
    · exact hD ▸ hE ▸ (hb t).disjoint_parallel ((le_max_left _ _).trans_lt hu.1).ne
    · exact hE ▸ hD' ▸ (hb t).disjoint_parallel ((le_max_right _ _).trans_lt hu.1).ne'
  let Reach : ℝ → Prop := fun t =>
    ∀ s (D : SurfaceCut Y), Disjoint (level t s) P → D.curve = level t s → R A D
  -- nearby times have disjoint parallels
  have hnear : ∀ t, ∀ᶠ t' in 𝓝 t, (Reach t ↔ Reach t') := by
    intro t
    obtain ⟨u, hu, hdu⟩ := hfree t 1 2 one_lt_two
    have hev : ∀ᶠ t' in 𝓝 t, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2),
        Φ t' (e q) ∉ level t u := by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        fun q hq => ?_
      refine (hΦ.continuous.comp (continuous_fst.prodMk
        (he.contMDiff.continuous.comp continuous_snd))).continuousAt.preimage_mem_nhds
        (((hb t).parallel u).isCompact_range.isClosed.isOpen_compl.mem_nhds fun hmem => ?_)
      have := ((hb t).mem_range_parallel_iff.1 hmem).2
      change Port.bandHeight (Φ t ∘ e) ((Φ t ∘ e) q) = u at this
      rw [(hb t).bandHeight_apply] at this
      linarith [hq.2.2, hu.1]
    filter_upwards [hev] with t' ht'
    obtain ⟨v, hv, hdv⟩ := hfree t' (-1 / 2) (1 / 2) (by norm_num)
    obtain ⟨D, hD⟩ := hcut t u hdu
    obtain ⟨D', hD'⟩ := hcut t' v hdv
    have hdisj : Disjoint D.curve D'.curve := by
      rw [hD, hD', disjoint_comm, disjoint_left]
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, hxy⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun x => Φ t' (e (x, v)))
        (fun x => congrArg (Φ t') (he.periodic x v)) zero_lt_one x
      exact fun hmem => ht' (y, v) ⟨Ico_subset_Icc_self hy, Ioo_subset_Icc_self hv⟩ (hxy ▸ hmem)
    have hl := hlink (hconn hD hdu) (hconn hD' hdv) hdisj
    exact ⟨fun hr s E hs hE => ((hr u D hdu hD).tail hl).trans (hsame hD' hE hdv hs),
      fun hr s E hs hE => ((hr v D' hdv hD').trans (hsymm (.single hl))).trans
        (hsame hD hE hdu hs)⟩
  have hstart : Reach 0 := fun s D hs hD => by
    have h00 : A.curve = level 0 0 := by
      rw [hlevel, he0, hγ, image_congr (fun x _ => h0 x), image_id']
    exact hsame h00 hD (by rw [← h00, ← hγ]; exact disjoint_left.2 hγY) hs
  have hloc : IsLocallyConstant Reach := IsLocallyConstant.iff_eventually_eq _ |>.2 fun t =>
    (hnear t).mono fun t' ht => propext ht.symm
  have hend : Reach 1 := hloc.apply_eq_of_preconnectedSpace 0 1 ▸ hstart
  obtain ⟨γ', hγ', hγ'Y⟩ := A'.exists_simpleClosedCurve
  have h11 : A'.curve = level 1 0 := by rw [him, hlevel, he0, hγ]
  exact hend 0 A' (by rw [← h11, ← hγ']; exact disjoint_left.2 hγ'Y) h11

end FarTopology.ConformalBlocks

end
