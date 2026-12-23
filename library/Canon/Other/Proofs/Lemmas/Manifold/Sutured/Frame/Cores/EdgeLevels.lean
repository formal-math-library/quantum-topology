import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Pieces

/-!
# The edge of a body cut by a level

The part of the edge of a compact side where a function transversal to the edge is not negative is
a level part, so has an Euler characteristic. It is not positive, and neither is that of any
clopen part, when the edge is connected and no sphere and no disc in it has its rim in the level.

## Main results

* `Canon.Sutured.exists_isLevelPart_edgeSide`
* `Canon.Sutured.eulerNonpos_edgeSide`
* `Canon.Sutured.exists_hasEulerChar_edgeSplit`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {k v : N → ℝ}

omit [T2Space N] in
/-- The part of the edge of a compact side where a function transversal to it is not negative is a
level part. -/
theorem exists_isLevelPart_edgeSide (hk : Chartwise.IsCompactSide k)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x)) :
    ∃ h, IsLevelPart ({x | k x = 0} ∩ {x | 0 ≤ v x}) univ h k ∧ ∀ x, k x = 0 → h x = v x := by
  have hdiff : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => hf.mdifferentiableAt (by simp)
  obtain ⟨h, hh, hreg, hzero⟩ := exists_regular_sub_mul hv (n := fun x => k x * k x)
    (hk.contMDiff.mul hk.contMDiff) (fun x => mul_self_nonneg _) fun x hx hvx h0 => by
      obtain ⟨w, hw⟩ := htr x (mul_self_eq_zero.1 hx) hvx ((0 : ℝ), (1 : ℝ))
      have h1 := (mfderiv_pair_apply (hdiff hk.contMDiff x) (hdiff hv x) w).symm.trans hw
      rw [h0] at h1
      exact zero_ne_one (α := ℝ) (congrArg Prod.snd h1)
  have hz : ∀ x, k x = 0 → h x = v x ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x :=
    fun x hx => hzero x (by simp [hx])
  refine ⟨h, ⟨⟨hh, hreg, (isClosed_le continuous_const hh.continuous).isCompact⟩, hk.contMDiff,
    isOpen_univ, ?_, ?_, fun x hx => hk.regular x hx.1, fun x hx hx0 w => ?_⟩,
    fun x hx => (hz x hx).1⟩
  · ext x
    exact ⟨fun hx => ⟨mem_univ _, (hz x hx.1).1.symm ▸ hx.2, hx.1⟩,
      fun hx => ⟨hx.2.2, show 0 ≤ v x from (hz x hx.2.2).1 ▸ hx.2.1⟩⟩
  · exact ((isClosed_eq hk.contMDiff.continuous continuous_const).inter
      (isClosed_le continuous_const hv.continuous)).isCompact
  · obtain ⟨u, hu⟩ := htr x hx.1 ((hz x hx.1).1 ▸ hx0) w
    refine ⟨u, Eq.trans ?_ hu⟩
    refine (mfderiv_pair_apply (hdiff hk.contMDiff x) (hdiff hh x) u).trans
      (Eq.trans ?_ (mfderiv_pair_apply (hdiff hk.contMDiff x) (hdiff hv x) u).symm)
    rw [(hz x hx.1).2]
    rfl

/-- No part of the edge on one side of the level has positive Euler characteristic, when the edge
is connected and no sphere and has no disc with rim in the level. -/
theorem eulerNonpos_edgeSide (hN : IsOrientableManifold 3 N) (hk : Chartwise.IsCompactSide k)
    (hE : IsConnected {x | k x = 0})
    (hns : IsEmpty ({x | k x = 0} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x))
    (hess : ∀ f : ℂ → N, ContinuousOn f (closedBall 0 1) →
      MapsTo f (closedBall 0 1) {y | k y = 0} → InjOn f (sphere 0 1) →
      ¬ MapsTo f (sphere 0 1) {y | v y = 0}) :
    EulerNonpos ({x | k x = 0} ∩ {x | 0 ≤ v x}) := by
  classical
  obtain ⟨h, hL, hhv⟩ := exists_isLevelPart_edgeSide hk hv htr
  set L := {x | k x = 0} ∩ {x | 0 ≤ v x}
  refine (hL.eulerNonpos_or_exists_disc hN fun x hx hoff => ?_).resolve_right ?_
  · obtain ⟨hcl, U, hU, hCU⟩ := hL.exists_isOpen_component hx
    set C := connectedComponentIn L x
    have hCE : C ⊆ {y | k y = 0} := (connectedComponentIn_subset _ _).trans inter_subset_left
    suffices hC : C = {y | k y = 0} by
      rw [hC]
      exact hns
    have : PreconnectedSpace {y | k y = 0} := Subtype.preconnectedSpace hE.isPreconnected
    have hclop : IsClopen (Subtype.val ⁻¹' C : Set {y | k y = 0}) := by
      refine ⟨hcl.preimage continuous_subtype_val, isOpen_induced_iff.2
        ⟨U ∩ {y | 0 < v y}, hU.inter (isOpen_lt continuous_const hv.continuous), ?_⟩⟩
      ext y
      refine ⟨fun hy => hCU.symm.subset ⟨⟨y.2, (show 0 < v y from hy.2).le⟩, hy.1⟩, fun hy => ?_⟩
      have hy' := hCU.subset hy
      exact ⟨hy'.2, lt_of_le_of_ne hy'.1.2 fun h0 => hoff y.1 hy ((hhv y.1 y.2).trans h0.symm)⟩
    have huniv := hclop.eq_univ ⟨⟨x, hx.1⟩, mem_connectedComponentIn hx⟩
    exact Subset.antisymm hCE fun y hy =>
      (huniv.symm.subset (mem_univ (⟨y, hy⟩ : {y | k y = 0})) :)
  rintro ⟨D, U, hU, hDU, hDc, hD, hne, -, hχ⟩
  have hP := hL.restrict hDc.isClosed hU hDU
  obtain ⟨-, hB⟩ := isTopologicalManifoldWithBoundary_levelPart hP.isCompactSide hP.contMDiff
    hP.isOpen hP.eq hP.isCompact hP.regular hP.transverse
  have hor := isOrientableManifold_levelPart hN hP.isCompactSide hP.contMDiff hP.isOpen hP.eq
    hP.isCompact hP.regular hP.transverse hD.nonempty
  have := isCompact_iff_compactSpace.1 hDc
  have := isConnected_iff_connectedSpace.1 hD
  obtain ⟨z₀, hz₀, hz₀'⟩ := hne
  obtain ⟨e⟩ := hor.nonempty_homeomorph_closedBall_of_eulerChar_pos
    ⟨⟨z₀, hz₀⟩, hB.superset (show h z₀ = 0 from hz₀')⟩ hχ one_pos
  have hDL : ∀ z : D, k z.1 = 0 := fun z => (hDU.subset z.2).1.1
  let f : ℂ → N := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then e.symm ⟨z, hz⟩ else z₀
  have hf : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), f z = e.symm ⟨z, hz⟩ := fun z hz => dif_pos hz
  refine hess f ?_ (fun z hz => show k (f z) = 0 by rw [hf z hz]; exact hDL _) ?_ ?_
  · exact continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp e.symm.continuous).congr fun z => (hf z.1 z.2).symm)
  · intro z hz z' hz' he
    rw [hf z (sphere_subset_closedBall hz), hf z' (sphere_subset_closedBall hz')] at he
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext he))
  · intro z hz
    have hzm : (⟨z, sphere_subset_closedBall hz⟩ : closedBall (0 : ℂ) 1) ∈
        manifoldBoundary 2 (closedBall (0 : ℂ) 1) := by
      rw [← Subtype.val_injective.mem_set_image,
        image_manifoldBoundary_eq_frontier Complex.finrank_real_complex isClosed_closedBall,
        frontier_closedBall _ one_ne_zero]
      exact hz
    have hm := (image_manifoldBoundary e.symm).subset (mem_image_of_mem _ hzm)
    have h0 : h (e.symm ⟨z, sphere_subset_closedBall hz⟩ : N) = 0 := (hB.subset hm :)
    show v (f z) = 0
    rw [hf z (sphere_subset_closedBall hz), ← hhv _ (hDL _)]
    exact h0

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- A joint differential stays onto when the second function changes its sign. -/
theorem surjective_mfderiv_pair_neg {x : N} (hk : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x)
    (hv : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) v x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, -v y)) x) := fun w => by
  obtain ⟨u, hu⟩ := h ((show ℝ × ℝ from w).1, -(show ℝ × ℝ from w).2)
  have h1 := (mfderiv_pair_apply hk hv u).symm.trans hu
  refine ⟨u, (mfderiv_pair_apply hk hv.neg u).trans (Prod.ext (congrArg Prod.fst h1 :) ?_)⟩
  show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-v) x u) = (show ℝ × ℝ from w).2
  rw [mfderiv_neg]
  show -(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x u) = (show ℝ × ℝ from w).2
  rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) v x u) = -(show ℝ × ℝ from w).2 from
    congrArg Prod.snd h1, neg_neg]

/-- The edge has the Euler characteristics of its two sides of the level together. -/
theorem exists_hasEulerChar_edgeSplit (hN : IsOrientableManifold 3 N)
    (hk : Chartwise.IsCompactSide k) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v)
    (htr : ∀ x, k x = 0 → v x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k y, v y)) x)) :
    ∃ a b : ℤ, HasEulerChar ↥({x | k x = 0} ∩ {x | v x ≤ 0}) a ∧
      HasEulerChar ↥({x | k x = 0} ∩ {x | 0 ≤ v x}) b ∧
      HasEulerChar ↥{x | k x = 0} (a + b) := by
  have hkd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x =>
    hk.contMDiff.mdifferentiableAt (by simp)
  have hvd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) v x := fun x => hv.mdifferentiableAt (by simp)
  obtain ⟨h₁, hA, -⟩ := exists_isLevelPart_edgeSide (v := fun x => -v x) hk hv.neg
    fun x hx hx' => surjective_mfderiv_pair_neg (hkd x) (hvd x) (htr x hx (neg_eq_zero.1 hx'))
  obtain ⟨h₂, hB, -⟩ := exists_isLevelPart_edgeSide hk hv htr
  obtain ⟨-, a, ha, -⟩ := exists_hasEulerChar_levelPart hN hA.isCompactSide hA.contMDiff
    hA.isOpen hA.eq hA.isCompact hA.regular hA.transverse
  obtain ⟨-, b, hb, -⟩ := exists_hasEulerChar_levelPart hN hB.isCompactSide hB.contMDiff
    hB.isOpen hB.eq hB.isCompact hB.regular hB.transverse
  have ha' : HasEulerChar ↥({x | k x = 0} ∩ {x | v x ≤ 0}) a :=
    ha.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => and_congr_right fun _ =>
      show 0 ≤ -v x ↔ v x ≤ 0 from neg_nonneg))
  have hkc := hk.contMDiff.continuous
  refine ⟨a, b, ha', hb, IsLevelSplit.hasEulerChar (O := univ) (G := k) (s := v) ?_ ha' hb⟩
  exact ⟨isOpen_univ, hk.contMDiff, hv, hk.isCompact_zeros,
    (isClosed_eq hkc continuous_const).inter (isClosed_le hv.continuous continuous_const),
    (isClosed_eq hkc continuous_const).inter (isClosed_le continuous_const hv.continuous),
    Set.ext fun x => ⟨fun h => h.elim And.left And.left,
      fun h => (le_total (v x) 0).imp (And.intro h) (And.intro h)⟩,
    fun _ _ => mem_univ _, fun _ _ => Iff.rfl, fun x _ hx => ⟨And.right, And.intro hx⟩,
    fun x _ hx => ⟨And.right, And.intro hx⟩, fun x hx =>
      surjective_mfderiv_swap_pair (hvd x) (hkd x)
        (htr x hx.1.1 (le_antisymm hx.1.2 hx.2.2))⟩

end Canon.Sutured

end
