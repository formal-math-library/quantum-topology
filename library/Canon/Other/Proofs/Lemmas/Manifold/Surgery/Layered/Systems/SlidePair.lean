import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.DisjointCurves
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Braid
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.MeetsOnce
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Systems.Disjoint

/-!
# A disjoint step as a pair of opposite twists

When one curve of a maximal cut system is replaced by a disjoint one, a curve meets both once, and
two opposite twists along the images of the two curves under the twist along that curve carry the
first system to the second up to an isotopy.

## Main results

* `CutVertex.IsDisjointStepAt.exists_dual`: a curve meeting both once;
* `CutVertex.IsDisjointStepAt.exists_slidePair`: the two twists.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

namespace CutVertex.IsDisjointStepAt

variable {n : ℕ} {x y : CutVertex n F} {i : Fin n}

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The new curve lies in the complement of the kept ones. -/
theorem range_subset_complExcept (h : IsDisjointStepAt i x y) :
    (y.curve i).range ⊆ x.complExcept i :=
  subset_complExcept_iff.2 fun l hl => h.2 l hl ▸ y.isCutSystem.1 hl

/-- A curve in the complement of the kept curves meets the old and the new one once each. -/
theorem exists_dual (o : ManifoldOrientation (𝓡 2) F) (h : IsDisjointStepAt i x y) :
    ∃ d : SimpleClosedCurve (𝓡 2) F, d.range ⊆ x.complExcept i ∧ d.MeetsOnce (x.curve i) ∧
      d.MeetsOnce (y.curve i) := by
  set U := x.complExcept i
  have hU := x.isOpen_complExcept i
  have hX : IsPreconnected (U \ (x.curve i).range) := by
    rw [complExcept_diff_range]
    exact x.isCutSystem.2.isPreconnected
  obtain ⟨d, hdU, hxd, hyd, hx1, hy1⟩ := exists_dual_ncard_le_one o hU
    (x.range_subset_complExcept i) h.range_subset_complExcept h.1 hX
  refine ⟨d, hdU, ⟨hxd.symm, by rwa [inter_comm]⟩, hyd.symm, ?_⟩
  rw [inter_comm]
  refine hy1.antisymm (Nat.one_le_iff_ne_zero.2 fun h0 => ?_)
  -- a curve missing `d` would leave the complement of the system connected
  have hdy : d.range ⊆ U \ (y.curve i).range := subset_sdiff.2 ⟨hdU, disjoint_left.2
    fun p hpd hpy => (eq_empty_iff_forall_notMem.1
      ((ncard_eq_zero (finite_inter_range o hyd)).1 h0)) p ⟨hpy, hpd⟩⟩
  have hyU : IsPreconnected (U \ (y.curve i).range) := by
    have hUy : U = y.complExcept i := by
      simp only [U, complExcept]
      exact congrArg compl (iUnion₂_congr fun l hl => h.2 l hl)
    rw [hUy, complExcept_diff_range]
    exact y.isCutSystem.2.isPreconnected
  refine x.maximal (y.curve i) (fun l => ?_) ?_
  · rcases eq_or_ne l i with rfl | hl
    · exact h.1
    · exact subset_complExcept_iff.1 h.range_subset_complExcept l hl
  · have := isPreconnected_diff_of_odd o (hU.sdiff (y.curve i).isCompact_range.isClosed) hyU
      (γ := x.curve i) (g := d) (subset_sdiff.2 ⟨x.range_subset_complExcept i, h.1⟩) hdy hxd
      (hx1 ▸ odd_one)
    rwa [sdiff_sdiff_comm, complExcept_diff_range] at this

/-- Two twists of equal sign along disjoint bands, the first and the inverse of the second, carry
a system to one a disjoint step away, up to an isotopy. Their cores are the images, under a twist
along a curve meeting the two exchanged curves once and an isotopy, of these curves; they cross
the replaced curve once and miss the others. -/
theorem exists_slidePair [CompactSpace F] (o : ManifoldOrientation (𝓡 2) F)
    (hxy : IsDisjointStepAt i x y) :
    ∃ (e a b : SignedBand F) (k : F → F), e.IsPositive o ∧ a.IsPositive o ∧ b.IsPositive o ∧
      IsCompactlyIsotopicToId (𝓡 2) k ∧ e.core.MeetsOnce (x.curve i) ∧
      e.core.MeetsOnce (y.curve i) ∧ a.sign = b.sign ∧ Disjoint a.core.range b.core.range ∧
      a.core.range = k '' (e.twist '' (x.curve i).range) ∧
      b.core.range = k '' (e.twist '' (y.curve i).range) ∧
      (x.curve i).MeetsOnce a.core ∧ (x.curve i).MeetsOnce b.core ∧
      a.core.range ⊆ x.complExcept i ∧ b.core.range ⊆ x.complExcept i ∧
      (x.map (TwistWord.toDiffeomorph [a, b.inverse])).IsIsotopyStep y := by
  obtain ⟨d, hdU, hdx, hdy⟩ := hxy.exists_dual o
  set U := x.complExcept i with hUdef
  have hU := x.isOpen_complExcept i
  obtain ⟨E, hE, hEs, hEU, hEc⟩ := SignedBand.exists_isPositive_subset o hU hdU 1
  -- the band of the old curve is taken off the new one
  obtain ⟨X, hX, hXs, hXU', hXc⟩ := SignedBand.exists_isPositive_subset o
    (hU.sdiff (y.curve i).isCompact_range.isClosed)
    (subset_sdiff.2 ⟨x.range_subset_complExcept i, hxy.1⟩) 1
  have hXU : range X.band ⊆ U := hXU'.trans sdiff_subset
  obtain ⟨Y, hY, hYs, hYU, hYc⟩ :=
    SignedBand.exists_isPositive_subset o hU hxy.range_subset_complExcept 1
  have hmeet : ∀ {c : SimpleClosedCurve (𝓡 2) F} {C : SignedBand F},
      d.MeetsOnce c → C.core.range = c.range → E.core.MeetsOnce C.core := fun h hc =>
    ((h.of_range_eq hEc.symm).symm.of_range_eq hc.symm).symm
  obtain ⟨f, hf, hfU, hfeq⟩ := hE.exists_isotopy_image_eq hX (hEs.trans hXs.symm)
    (hmeet hdx hXc) hU (hEc.trans_subset hdU) (hXc.trans_subset (x.range_subset_complExcept i))
    (E.eqOn_twist_compl hEU) (X.eqOn_twist_compl hXU)
  obtain ⟨g, hg, hgU, hgeq⟩ := hE.exists_isotopy_image_eq hY (hEs.trans hYs.symm)
    (hmeet hdy hYc) hU (hEc.trans_subset hdU) (hYc.trans_subset hxy.range_subset_complExcept)
    (E.eqOn_twist_compl hEU) (Y.eqOn_twist_compl hYU)
  obtain ⟨φ, rfl⟩ := hf.isIsotopicToIdIn_univ.exists_diffeomorph
  obtain ⟨f', hf', hfl, -⟩ := hf.isIsotopicToIdIn_univ.exists_inverse
  have hf'eq : f' = φ.symm := funext fun p => by
    conv_lhs => rw [← φ.apply_symm_apply p]
    exact hfl _
  subst hf'eq
  have hop : ∀ {c : SignedBand F}, c.IsPositive o → ((c.map E.twist).map φ).IsPositive o :=
    fun hc => (hc.map (Band.isOrientationPreserving_twist o E.isAnnularBand _)).map
      (hf.isOrientationPreserving)
  have hcore : ∀ {c : SignedBand F} {γ : SimpleClosedCurve (𝓡 2) F}, c.core.range = γ.range →
      ((c.map E.twist).map φ).core.range = φ '' (E.twist '' γ.range) := fun {c γ} hc => by
    rw [SignedBand.range_core_map, SignedBand.range_core_map, hc]
  have hXfix : ∀ S ⊆ (y.curve i).range, X.twist '' S = S := fun S hS =>
    (image_congr fun p hp => X.eqOn_twist_compl hXU' fun h => h.2 (hS hp)).trans (image_id _)
  have hcross : ∀ {c : SignedBand F} {γ : SimpleClosedCurve (𝓡 2) F}, c.core.range = γ.range →
      d.MeetsOnce γ → X.twist '' γ.range = γ.range →
      (x.curve i).MeetsOnce ((c.inverse.map E.twist).map φ).core := fun {c γ} hc hd hγ =>
    ((((hd.mapDiffeomorph X.twist).mapDiffeomorph E.twist).mapDiffeomorph φ).of_range_eq
      (γ' := x.curve i)
      (by simp only [SimpleClosedCurve.range_mapDiffeomorph, ← hEc,
        ← hXc]; exact hfeq)).symm.of_range_eq
      (γ' := ((c.inverse.map E.twist).map φ).core)
      (by simp only [SimpleClosedCurve.range_mapDiffeomorph, hγ]
          exact (hcore (c := c.inverse) hc).symm) |>.symm
  have hinU : ∀ {c : SignedBand F} {γ : SimpleClosedCurve (𝓡 2) F}, c.core.range = γ.range →
      γ.range ⊆ U → ((c.inverse.map E.twist).map φ).core.range ⊆ U := fun {c γ} hc hγ => by
    rw [hcore (c := c.inverse) hc]
    refine (image_mono (image_mono hγ)).trans (le_of_eq ?_)
    have hEimg : E.twist '' U = U :=
      image_eq_of_eqOn_compl E.twist.bijective (E.eqOn_twist_compl hEU)
    rw [hEimg]
    exact image_eq_of_eqOn_compl φ.bijective hfU
  refine ⟨E, (X.inverse.map E.twist).map φ, (Y.inverse.map E.twist).map φ, φ, hE, hop hX.inverse,
    hop hY.inverse, hf, hdx.of_range_eq hEc.symm,
    hdy.of_range_eq hEc.symm,
    congrArg (- ·) (hXs.trans hYs.symm), ?_, hcore (c := X.inverse) hXc,
    hcore (c := Y.inverse) hYc, hcross hXc hdx (hXc ▸ X.image_twist_range_core),
    hcross hYc hdy (hXfix _ subset_rfl), hinU hXc (x.range_subset_complExcept i),
    hinU hYc hxy.range_subset_complExcept, g ∘ φ.symm, Equiv.refl _,
    (hg.isIsotopicToIdIn_univ.comp hf').isCompactlyIsotopicToId, fun j => ?_⟩
  · rw [hcore (c := X.inverse) hXc, hcore (c := Y.inverse) hYc]
    exact disjoint_image_of_injective φ.injective
      (disjoint_image_of_injective E.twist.injective hxy.1)
  -- the word is the conjugate of the two twists by the exchange of `d` and the old curve
  have hinv : ((Y.inverse.map E.twist).map φ).inverse = (Y.map E.twist).map φ :=
    by simp [SignedBand.inverse, SignedBand.map]
  have hconj : ∀ (c : SignedBand F) p,
      ((c.map E.twist).map φ).twist (φ (E.twist p)) = φ (E.twist (c.twist p)) := fun c p => by
    rw [SignedBand.twist_map_apply, SignedBand.twist_map_apply]
  have hword : ∀ p, TwistWord.toDiffeomorph
      [(X.inverse.map E.twist).map φ, ((Y.inverse.map E.twist).map φ).inverse]
        (φ (E.twist p)) = φ (E.twist (Y.twist (X.twist.symm p))) := fun p => by
    change SignedBand.twist _ (SignedBand.twist _ _) = _
    rw [hconj, hinv, hconj, X.twist_inverse_apply]
  rw [range_map_curve, Equiv.refl_apply]
  rcases eq_or_ne j i with rfl | hj
  · rw [← hYc, ← hgeq]
    conv_lhs => rw [← hXc, ← hfeq]
    simp only [image_image, comp_apply, hword, Diffeomorph.symm_apply_apply]
  · have hfix : ∀ p ∈ (x.curve j).range, p ∈ Uᶜ := fun p hp hpU =>
      hpU (mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin n)) from hj) hp)
    rw [image_image, ← hxy.2 j hj]
    refine (image_congr fun p hp => ?_).trans (image_id _)
    have hpU := hfix p hp
    have hp' : φ (E.twist p) = p := by
      rw [show E.twist p = p from E.eqOn_twist_compl hEU hpU]
      exact hfU hpU
    have key := hword p
    rw [hp', show X.twist.symm p = p from
        X.twist.symm_apply_eq.2 (X.eqOn_twist_compl hXU hpU).symm,
      show Y.twist p = p from Y.eqOn_twist_compl hYU hpU, hp'] at key
    rw [comp_apply, key, show φ.symm p = p from φ.symm_apply_eq.2 (hfU hpU).symm]
    exact hgU hpU

end CutVertex.IsDisjointStepAt

end Canon
