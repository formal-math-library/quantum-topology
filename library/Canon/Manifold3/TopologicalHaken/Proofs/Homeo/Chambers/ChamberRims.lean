/-
Paths of the seam homotopic to paths in a least mirror surface.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.WallEnds

/-!
# The rims of a least surface

A path of the seam that is homotopic to one in a least surface has both ends on one rim of an
annulus: an arc from rim to rim would be homotopic, in the double, to its flip, and in the
injective torus over the annulus these two differ by a meridian.  So it is homotopic to a path in
the rim.

## Main results

* `LowDimensionalTopology.Chambers.not_homotopic_inv`: a half turn of the circle and its inverse differ.
* `LowDimensionalTopology.Chambers.MirrorSurface.IsLeast.exists_rim_path`: the path in the rim.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff unitInterval
open Canon (Piece TwoSidedCut Torus manifoldBoundary IsPi1Injective)
open Path.Homotopic.Quotient renaming mk → qmk

namespace LowDimensionalTopology.Chambers

/-- A path of the circle between two different real points is not homotopic to its inverse. -/
theorem not_homotopic_inv {a b : Circle} (ha : a⁻¹ = a) (hb : b⁻¹ = b) (hab : a ≠ b)
    (u : Path a b) : ¬ u.Homotopic ((u.map continuous_inv).cast ha.symm hb.symm) := by
  intro hu
  have cov := Circle.isCoveringMap_exp
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective a
  have h₀ : u 0 = Circle.exp θ := by rw [u.source, hθ]
  have h₁ : ((u.map continuous_inv).cast ha.symm hb.symm) 0 = Circle.exp θ := by
    rw [Path.source, hθ]
  set L := cov.liftPath u θ h₀
  have hL : ∀ t, Circle.exp (L t) = u t := congrFun (cov.liftPath_lifts u θ h₀)
  have hM : (⟨fun t => 2 * θ - L t, by fun_prop⟩ : C(I, ℝ)) =
      cov.liftPath ((u.map continuous_inv).cast ha.symm hb.symm) θ h₁ := by
    refine (cov.eq_liftPath_iff' h₁).2 ⟨funext fun t => ?_, ?_⟩
    · show Circle.exp (2 * θ - L t) = (u t)⁻¹
      rw [Circle.exp_sub, hL, two_mul, Circle.exp_add, hθ,
        show a * a = 1 by nth_rw 1 [← ha]; exact inv_mul_cancel a, one_div]
    · show 2 * θ - L 0 = θ
      rw [show L 0 = θ from cov.liftPath_zero u θ h₀]
      ring
  have h := cov.liftPath_apply_one_eq_of_homotopicRel hu θ h₀ h₁
  replace h : L 1 = 2 * θ - L 1 := h.trans (DFunLike.congr_fun hM 1).symm
  refine hab ?_
  rw [← hθ, ← u.target, ← hL 1, show L 1 = θ by linarith]

variable {X M : Type} [TopologicalSpace X] [TopologicalSpace M] [T2Space X] [CompactSpace X]
  [PathConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  [T2Space M] [SecondCountableTopology M]
  {V : Type*} (D : Doubling X M) {x₀ : X} [MulAction (FundamentalGroup X x₀) V] {T : SimpleGraph V}
  {B : BoundarySets x₀ V}

namespace MirrorSurface

variable {S : MirrorSurface T B} (hS : S.IsLeast)
  (hseam : D.seam = manifoldBoundary 3 X) (hbdM : manifoldBoundary 3 M = ∅)
  (hirrM : Manifold3.IsIrreducible M) (hirr : Canon.IsIrreducible X)
  (hor : Canon.IsOrientableManifold 3 X) (hbinj : IsPi1Injective (manifoldBoundary 3 X))
  (hnc : ∀ x : manifoldBoundary 3 X, ¬ IsCyclic (FundamentalGroup.map
    (⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 X, X)) x).range)
  (hab : ∀ e : V × V, T.Adj e.1 e.2 → ∀ g g' : FundamentalGroup X x₀, g • e = e → g' • e = e →
    Commute g g')
include hS hseam hbdM hirrM hirr hor hbinj hnc hab

/-- **A path of the seam homotopic to one in a least surface is homotopic to one in a rim.** -/
theorem IsLeast.exists_rim_path {C : TwoSidedCut X} (hC : C.surface = S.surface)
    (hCs : ∀ (s : C.surface) (t : ℝ), C.collar (s, t) ∈ D.seam ↔ (s : X) ∈ D.seam)
    {u v : X} (d : Path u v) (hd : ∀ t, d t ∈ D.seam) (w : Path u v)
    (hw : ∀ t, w t ∈ C.surface) (hdw : d.Homotopic w) :
    ∃ r : Path u v, (∀ t, r t ∈ C.surface) ∧ (∀ t, r t ∈ D.seam) ∧ r.Homotopic w := by
  have hu : u ∈ S.surface := hC.subset (w.source ▸ hw 0)
  have hus : u ∈ D.seam := d.source ▸ hd 0
  have hvs : v ∈ D.seam := d.target ▸ hd 1
  set a := connectedComponentIn S.surface u with ha
  have hwa : ∀ t, w t ∈ a := fun t =>
    (isPreconnected_range w.continuous).subset_connectedComponentIn
      w.source_mem_range (range_subset_iff.2 fun s => hC.subset (hw s)) (mem_range_self t)
  obtain ⟨j, hj, hrange, hrim⟩ | ⟨hdis, -⟩ := hS.exists_annulus_or_torus hirr hor hbinj hab hu
  swap
  · exact absurd (hseam ▸ hus) (disjoint_left.1 hdis (mem_connectedComponentIn hu))
  have hrims : ∀ p, j p ∈ D.seam ↔ p.2 = 0 ∨ p.2 = 1 := fun p => by rw [hseam]; exact hrim p
  have hje : IsEmbedding j := (j.continuous.isClosedEmbedding hj).isEmbedding
  have haC : range j ⊆ C.surface :=
    hrange.subset.trans ((connectedComponentIn_subset _ _).trans hC.symm.subset)
  let e := hje.toHomeomorph
  let c : C(I, Circle × I) := ⟨fun t => e.symm ⟨w t, hrange.ge (hwa t)⟩, by fun_prop⟩
  have hc : ∀ t, j (c t) = w t := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨w t, hrange.ge (hwa t)⟩)
  by_cases hs : (c 0).2 = (c 1).2
  · -- one rim: the path slides into it
    have hend : ∀ t, j ((c t).1, (c 0).2) ∈ D.seam := fun t => by
      refine (hrims _).2 ((hrims (c 0)).1 ?_)
      rw [hc, w.source]
      exact hus
    refine ⟨⟨⟨fun t => j ((c t).1, (c 0).2), by fun_prop⟩, ?_, ?_⟩,
      fun t => haC (mem_range_self _), hend, ?_⟩
    · show j ((c 0).1, (c 0).2) = u
      rw [hc, w.source]
    · show j ((c 1).1, (c 0).2) = v
      rw [hs, hc, w.target]
    · let F : C(I × I, X) := ⟨fun q => j ((c q.2).1, projIcc 0 1 zero_le_one
        ((1 - (q.1 : ℝ)) * (c 0).2 + q.1 * (c q.2).2)), by fun_prop⟩
      refine ⟨⟨⟨F, fun t => ?_, fun t => ?_⟩, fun q t ht => ?_⟩⟩
      · show F (0, t) = j ((c t).1, (c 0).2)
        simp [F]
      · show F (1, t) = w t
        rw [← hc t]
        simp [F]
      · show F (q, t) = j ((c t).1, (c 0).2)
        rcases ht with rfl | rfl
        · simp [F, ← add_mul]
        · simp [F, ← hs, ← add_mul]
  · -- two rims: the torus over the annulus is compressed
    exfalso
    obtain ⟨-, hA⟩ := hS.exists_doubled_tori D hseam hbdM hirrM hirr hor hbinj hnc hab hC hCs
    obtain ⟨h, hh, hhr, hfold⟩ := D.exists_torus_preimage j hj hrims
    have hop : IsOpen (Subtype.val ⁻¹' range h : Set (D.doubledCut hCs).surface) := by
      obtain ⟨hcl, hrest⟩ := S.isSurface.isClosed_component u
      rw [hhr, hrange]
      convert ((hrest.preimage D.fold.continuous).preimage (continuous_subtype_val
        (p := (· ∈ (D.doubledCut hCs).surface)))).isOpen_compl using 1
      ext z
      exact ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨hC.subset z.2, h'⟩⟩
    have hmem : ∀ z, h z ∈ (D.doubledCut hCs).surface := fun z =>
      haC (hhr.le (mem_range_self z))
    have hκ : IsOpenEmbedding fun z => (⟨h z, hmem z⟩ : (D.doubledCut hCs).surface) := by
      refine ⟨hh.codRestrict _ hmem, ?_⟩
      convert hop using 1
      ext z
      exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    let eh := hh.toHomeomorph
    have hwh : ∀ t, D.copy false (w t) ∈ range h := fun t => by
      rw [hhr, mem_preimage, D.fold_copy, hrange]
      exact hwa t
    let C' : C(I, Torus) := ⟨fun t => eh.symm ⟨D.copy false (w t), hwh t⟩, by fun_prop⟩
    have hC' : ∀ t, h (C' t) = D.copy false (w t) := fun t =>
      congrArg Subtype.val (eh.apply_symm_apply ⟨D.copy false (w t), hwh t⟩)
    have hflip := D.flip_torus hh hrims hfold
    have hreal : ∀ t, D.flip (h (C' t)) = h (C' t) → (C' t).2⁻¹ = (C' t).2 := fun t e' =>
      congrArg Prod.snd (hh.injective ((hflip _ _).symm.trans e'))
    have hfix : ∀ {x : X}, x ∈ D.seam → D.flip (D.copy false x) = D.copy false x := fun hx =>
      D.flip_eq_self_iff.2 (mem_image_of_mem _ hx)
    have h0 : (C' 0).2⁻¹ = (C' 0).2 := hreal 0 (by rw [hC', w.source]; exact hfix hus)
    have h1 : (C' 1).2⁻¹ = (C' 1).2 := hreal 1 (by rw [hC', w.target]; exact hfix hvs)
    let P : Path (C' 0) (C' 1) := ⟨C', rfl, rfl⟩
    let Q : Path (C' 0) (C' 1) :=
      ⟨⟨fun t => ((C' t).1, (C' t).2⁻¹), by fun_prop⟩, Prod.ext rfl h0, Prod.ext rfl h1⟩
    have e0 : h (C' 0) = D.copy false u := by rw [hC', w.source]
    have e1 : h (C' 1) = D.copy false v := by rw [hC', w.target]
    have hP : P.map h.continuous = (w.map (D.copy false).continuous).cast e0 e1 :=
      Path.ext (funext hC')
    have hQ : Q.map h.continuous =
        ((w.map (D.copy true).continuous).cast
          (D.copy_seam hus false true) (D.copy_seam hvs false true)).cast e0 e1 :=
      Path.ext (funext fun t => by
        show h ((C' t).1, (C' t).2⁻¹) = D.copy true (w t)
        rw [← hflip, Prod.mk.eta, hC', D.flip_copy]
        rfl)
    have hPQ : (P.map h.continuous).Homotopic (Q.map h.continuous) := by
      rw [hP, hQ]
      refine Path.Homotopic.pathCast ?_ e0 e1
      refine (hdw.map (D.copy false)).symm.trans ?_
      convert (hdw.map (D.copy true)).pathCast (D.copy_seam hus false true)
        (D.copy_seam hvs false true) using 1
      exact Path.ext (funext fun t => D.copy_seam (hd t) false true)
    have hPQ' := Canon.homotopic_of_isPi1Injective_range hh
      (isPi1Injective_range_torus hA hκ fun _ => rfl) P Q hPQ
    refine not_homotopic_inv h0 h1 (fun he => hs ?_) (P.map continuous_snd) ?_
    · have hj' : ∀ t, Doubling.circleHeight (C' t).2 = (c t).2 := fun t => by
        refine congrArg Prod.snd (hj (a₁ := ((C' t).1, Doubling.circleHeight (C' t).2)) ?_)
        rw [← hfold, Prod.mk.eta, hC', D.fold_copy, hc]
      rw [← hj', ← hj', he]
    · convert hPQ'.map (⟨Prod.snd, continuous_snd⟩ : C(Torus, Circle)) using 1
      all_goals rfl

end MirrorSurface

end LowDimensionalTopology.Chambers

end
