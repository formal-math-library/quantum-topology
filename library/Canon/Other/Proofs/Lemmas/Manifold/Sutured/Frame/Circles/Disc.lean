import Canon.Other.Proofs.Lemmas.Manifold.ConstrainedBand
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Pullback.SheetDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies

/-!
# The inner disc of a circle of a sheet on a cored disc system

The ones of a map of unit modulus in a piece outside given cores are discs, transversal to the edge
and to the cores: so are the discs of a frame, and, without cores, those of a disc system. A sheet
that is transversal to the discs, whether or not it crosses the cores above their mouths, meets
them in finitely many components without points of the edge or of a core, and each of these bounds
a disc in one of the discs, in the interior of the piece off the cores.

## Main definitions

* `Canon.Sutured.IsCoredDiscSystem`

## Main results

* `Canon.Sutured.IsCoredDiscSystem.finite_circles`
* `Canon.Sutured.IsCoredDiscSystem.exists_disc_of_disjoint`
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {n : ℕ} {k : Fin n → N → ℝ} {ψ φ : N → ℂ}

/-- The ones of `ψ` in the piece outside the cores `k` are discs, transversal to the edge and to
the cores. -/
structure IsCoredDiscSystem (P : Piece N) (k : Fin n → N → ℝ) (ψ : N → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ
  contMDiff_core : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (k i)
  norm_eq_one : ∀ x ∈ offCores P k, ‖ψ x‖ = 1
  regular : ∀ x ∈ discSet P k ψ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x ≠ 0
  transverse_edge : ∀ x ∈ discSet P k ψ, P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (ψ y).im)) x)
  transverse_core : ∀ i, ∀ x ∈ discSet P k ψ, k i x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (k i y, (ψ y).im)) x)
  isDisc : ∀ x ∈ discSet P k ψ,
    Nonempty (connectedComponentIn (discSet P k ψ) x ≃ₜ closedBall (0 : ℂ) 1)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- Where a part of a set is a one-manifold with boundary and is a neighbourhood of one of its
points in the set, so is the component of the point. -/
private theorem connectedComponentIn_mem_nhdsWithin {A C : Set N} {f : C → ℝ}
    (hf : OneManifoldBoundary f) (hCA : C ⊆ A) {z : N} (hzC : z ∈ C) (hC : C ∈ 𝓝[A] z) :
    connectedComponentIn A z ∈ 𝓝[A] z := by
  have key : ∀ U : Set C, IsOpen U → IsPreconnected U → (⟨z, hzC⟩ : C) ∈ U →
      connectedComponentIn A z ∈ 𝓝[A] z := fun U hU hUc hzU => by
    have h1 : Subtype.val '' U ∈ 𝓝[C] z :=
      (mem_nhds_subtype_iff_nhdsWithin (a := ⟨z, hzC⟩)).1 (hU.mem_nhds hzU)
    exact mem_of_superset (nhdsWithin_le_of_mem hC h1)
      ((hUc.image _ continuous_subtype_val.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ hzU) (Subtype.coe_image_subset C U |>.trans hCA))
  rcases (hf.nonneg ⟨z, hzC⟩).eq_or_lt with h0 | h0
  · obtain ⟨g, hg, -, hg0, hgo, -⟩ := hf.halfArc _ h0.symm
    exact key _ hgo (isPreconnected_Ico.image g (hg.mono Ico_subset_Icc_self))
      ⟨0, left_mem_Ico.2 one_pos, hg0⟩
  · obtain ⟨g, hg, -, hg0, hgo, -⟩ := hf.arc _ h0
    exact key _ hgo (isPreconnected_Ioo.image g (hg.mono Ioo_subset_Icc_self))
      ⟨0, ⟨neg_one_lt_zero, one_pos⟩, hg0⟩

namespace IsCoredDiscSystem

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A circle in a disc bounds a disc in it, which a connected part of the disc off the circle that
meets it does not leave. -/
private theorem exists_isDiscMap {D : Set N} (e : D ≃ₜ closedBall (0 : ℂ) 1) {γ : Circle → N}
    (hγ : Continuous γ) (hi : Injective γ) (hγD : ∀ u, γ u ∈ D) :
    ∃ g : ℂ → N, IsDiscMap g ∧ MapsTo g (closedBall 0 1) D ∧
      MapsTo g (sphere 0 1) (range γ) ∧
      ∀ S ⊆ D, IsPreconnected S → Disjoint S (range γ) → (S ∩ g '' closedBall 0 1).Nonempty →
        S ⊆ g '' closedBall 0 1 := by
  classical
  let δ : Circle → ℂ := fun u => e ⟨γ u, hγD u⟩
  obtain ⟨J, hJc, hJi, hJS, hJo, hJb, -, hfr⟩ := exists_jordan_disc (γ := δ)
    (continuous_subtype_val.comp (e.continuous.comp (hγ.subtype_mk _)))
    fun u v h => hi (congrArg Subtype.val (e.injective (Subtype.ext h)))
  have hδ : range δ ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ ⟨u, rfl⟩
    exact (e ⟨γ u, hγD u⟩).2
  have hJ : ∀ z ∈ closedBall (0 : ℂ) 1, J z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [← ball_union_sphere] at hz
    exact hz.elim (fun h => (subset_closure.trans (closure_subset_of_frontier_subset
      isBounded_closedBall (isPreconnected_compl_closedBall 0 1) hJo hJb (hfr ▸ hδ)))
        (mem_image_of_mem J h)) fun h => hδ (hJS ▸ mem_image_of_mem J h)
  let g : ℂ → N := fun z => if h : J z ∈ closedBall (0 : ℂ) 1 then e.symm ⟨J z, h⟩ else γ 1
  have hgJ : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), g z = e.symm ⟨J z, hJ z hz⟩ := fun z hz =>
    dif_pos (hJ z hz)
  refine ⟨g, ⟨?_, fun a ha b hb h => ?_⟩, fun z hz => ?_, fun z hz => ?_,
    fun S hSD hS hdisj ⟨x, hxS, z, hz, hzx⟩ y hyS => ?_⟩
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine Continuous.congr (f := fun z : closedBall (0 : ℂ) 1 =>
      (e.symm ⟨J z, hJ z z.2⟩ : N)) ?_ fun z => (hgJ z z.2).symm
    exact continuous_subtype_val.comp (e.symm.continuous.comp
      ((hJc.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _))
  · rw [hgJ a ha, hgJ b hb] at h
    exact hJi ha hb (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
  · rw [hgJ z hz]
    exact (e.symm _).2
  · obtain ⟨u, hu⟩ := hJS ▸ mem_image_of_mem J hz
    refine ⟨u, ?_⟩
    rw [hgJ z (sphere_subset_closedBall hz),
      show (⟨J z, hJ z (sphere_subset_closedBall hz)⟩ : closedBall (0 : ℂ) 1) = e ⟨γ u, hγD u⟩ from
        Subtype.ext hu.symm, e.symm_apply_apply]
  · let E : S → ℂ := fun w => e ⟨w, hSD w.2⟩
    have hE : Continuous E :=
      continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
    have := Subtype.preconnectedSpace hS
    have hEδ : ∀ w : S, E w ∉ range δ := fun w ⟨u, hu⟩ =>
      disjoint_left.1 hdisj w.2 ⟨u, congrArg Subtype.val (e.injective (Subtype.ext hu))⟩
    -- the part of the plane inside the circle is open, and nothing of the part leaves it
    have hsub : range E ⊆ J '' ball 0 1 := by
      refine (isPreconnected_range hE).subset_of_closure_inter_subset hJo
        ⟨E ⟨x, hxS⟩, mem_range_self _, ?_⟩ ?_
      · have hEx : E ⟨x, hxS⟩ = J z := by
          show (e ⟨x, hSD hxS⟩ : ℂ) = J z
          have : (⟨x, hSD hxS⟩ : D) = e.symm ⟨J z, hJ z hz⟩ :=
            Subtype.ext (hzx.symm.trans (hgJ z hz))
          rw [this, e.apply_symm_apply]
        rw [← ball_union_sphere] at hz
        refine hz.elim (fun h => hEx ▸ mem_image_of_mem J h) fun h => absurd ?_ (hEδ ⟨x, hxS⟩)
        exact hEx ▸ hJS ▸ mem_image_of_mem J h
      · rintro _ ⟨hcl, w, rfl⟩
        by_contra hw
        exact hEδ w (hfr ▸ ⟨hcl, fun hi => hw (interior_subset hi)⟩)
    obtain ⟨w, hw, hwy⟩ := hsub ⟨⟨y, hyS⟩, rfl⟩
    refine ⟨w, ball_subset_closedBall hw, ?_⟩
    rw [hgJ w (ball_subset_closedBall hw),
      show (⟨J w, hJ w (ball_subset_closedBall hw)⟩ : closedBall (0 : ℂ) 1) = e ⟨y, hSD hyS⟩ from
        Subtype.ext hwy, e.symm_apply_apply]

variable (hk : IsCoredDiscSystem P k ψ)
include hk

/-- The discs together are compact. -/
theorem isCompact_discSet : IsCompact (discSet P k ψ) := by
  have h : offCores P k = P.side ∩ ⋂ i, {x | k i x ≤ 0} := by
    ext x
    simp [offCores, Piece.side]
  have hc : IsCompact (offCores P k) := by
    rw [h]
    exact P.isCompact_side.inter_right (isClosed_iInter fun i =>
      isClosed_le (hk.contMDiff_core i).continuous continuous_const)
  exact hc.inter_right (isClosed_singleton.preimage hk.contMDiff.continuous)

/-- On the piece outside the cores the ones are the zeros of the imaginary part with positive real
part. -/
theorem eq_one_of_im_eq_zero {x : N} (hx : x ∈ offCores P k) (him : (ψ x).im = 0)
    (hre : 0 < (ψ x).re) : ψ x = 1 := by
  refine Complex.ext ?_ (by simpa using him)
  have h1 : (ψ x).re * (ψ x).re + (ψ x).im * (ψ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hk.norm_eq_one x hx, one_pow]
  rw [Complex.one_re]
  nlinarith

variable [IsManifold (𝓡 3) ∞ N] (hφ : P.IsSheet φ)
  (htr : ∀ x ∈ discSet P k ψ, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => ((φ y).im, (ψ y).im)) x))
  (hedge : ∀ x ∈ discSet P k ψ, P.height x = 0 → φ x = 1 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, (ψ y).im)) x))
include hφ htr

include hedge in
/-- In an open set off the cores a sheet meets the discs in a one-manifold with its ends on the
edge. -/
private theorem oneManifoldBoundary {V : Set N} (hV : IsOpen V) (hVk : ∀ x ∈ V, ∀ i, k i x < 0) :
    OneManifoldBoundary fun x : ↥(discSet P k ψ ∩ φ ⁻¹' {1} ∩ V) => P.height x := by
  refine oneManifoldBoundary_pairLevel (g₁ := fun y => (φ y).im) (g₂ := fun y => (ψ y).im)
    (O := ({y | 0 < (φ y).re} ∩ {y | 0 < (ψ y).re}) ∩ V)
    hφ.contMDiff_im (Complex.imCLM.contMDiff.comp hk.contMDiff) P.isCompactSide.contMDiff
    (((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hk.contMDiff.continuous))).inter hV)
    (Set.ext fun x => ⟨?_, ?_⟩) (fun x hx => htr x hx.1.1 hx.1.2) fun x hx h0 p => ?_
  · rintro ⟨⟨⟨hoff, hψ⟩, hφ1 : φ x = 1⟩, hxV⟩
    have hψ1 : ψ x = 1 := hψ
    exact ⟨⟨⟨by simp [hφ1], by simp [hψ1]⟩, hxV⟩, by simp [hφ1], by simp [hψ1], hoff.1⟩
  · rintro ⟨⟨⟨hre, hre'⟩, hxV⟩, him, him', h0⟩
    have hoff : x ∈ offCores P k := ⟨h0, fun i => (hVk x hxV i).le⟩
    exact ⟨⟨⟨hoff, hk.eq_one_of_im_eq_zero hoff him' hre'⟩,
      hφ.eq_one_of_im_eq_zero h0 him (le_of_lt hre)⟩, hxV⟩
  · obtain ⟨⟨a, b⟩, c⟩ := (show (ℝ × ℝ) × ℝ from p)
    have hd₁ := hφ.contMDiff_im.mdifferentiableAt (n := ∞) (x := x) (by simp)
    have hd₂ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x :=
      (Complex.imCLM.contMDiff.comp hk.contMDiff).mdifferentiableAt (by simp)
    have hd₃ := P.isCompactSide.contMDiff.mdifferentiableAt (n := ∞) (x := x) (by simp)
    obtain ⟨w, hw₃, hw₁, hw₂⟩ :=
      exists_mfderiv_triple hd₃ hd₁ hd₂ (hedge x hx.1.1 h0 hx.1.2) c a b
    exact ⟨w, (mfderiv_pair_apply (hd₁.prodMk_space hd₂) hd₃ w).trans
      (Prod.ext ((mfderiv_pair_apply hd₁ hd₂ w).trans (Prod.ext hw₁ hw₂)) hw₃)⟩

omit htr in
/-- Above the edge, through the cores, the sheet and the levels of the discs meet in a one-manifold
without boundary. -/
private theorem oneManifoldBoundary_interior :
    OneManifoldBoundary fun _ : ↥{x | x ∈ {y | 0 < P.height y} ∩ {y | 0 < (φ y).re} ∩
      {y | 0 < (ψ y).re} ∩ interior {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun z => ((φ z).im, (ψ z).im)) y)} ∧
      (φ x).im = 0 ∧ (ψ x).im = 0 ∧ (0 : ℝ) ≤ 1} => (1 : ℝ) :=
  oneManifoldBoundary_pairLevel hφ.contMDiff_im (Complex.imCLM.contMDiff.comp hk.contMDiff)
    contMDiff_const ((((isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hk.contMDiff.continuous))).inter
      isOpen_interior) rfl (fun x hx => by exact interior_subset hx.1.2)
    fun x _ h => absurd h one_ne_zero

include hedge

/-- Off the cores the components of the sheet on the discs are open in it. -/
theorem connectedComponentIn_mem_nhdsWithin {z : N} (hz : z ∈ discSet P k ψ ∩ φ ⁻¹' {1})
    (hneg : ∀ i, k i z < 0) :
    connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) z ∈
      𝓝[discSet P k ψ ∩ φ ⁻¹' {1}] z := by
  have hV : IsOpen (⋂ i, {y | k i y < 0}) := isOpen_iInter_of_finite fun i =>
    isOpen_lt (hk.contMDiff_core i).continuous continuous_const
  exact Sutured.connectedComponentIn_mem_nhdsWithin
    (hk.oneManifoldBoundary hφ htr hedge hV fun y hy i => (mem_iInter.1 hy i :)) inter_subset_left
    ⟨hz, mem_iInter.2 hneg⟩ (inter_mem_nhdsWithin _ (hV.mem_nhds (mem_iInter.2 hneg)))

variable [T2Space N]

/-- A sheet off the mouths meets the discs in finitely many components without points of the edge
or of a core. -/
theorem finite_circles (hmouth : ∀ i x, P.height x = 0 → 0 ≤ k i x → φ x ≠ 1) :
    {K ∈ connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) '' (discSet P k ψ ∩ φ ⁻¹' {1}) |
      ∀ y ∈ K, P.height y ≠ 0 ∧ ∀ i, k i y ≠ 0}.Finite := by
  set A := discSet P k ψ ∩ φ ⁻¹' {1}
  set W := {y | 0 < P.height y} ∩ {y | 0 < (φ y).re} ∩ {y | 0 < (ψ y).re} ∩
    interior {y | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => ((φ z).im, (ψ z).im)) y)}
  set C := {x | x ∈ W ∧ (φ x).im = 0 ∧ (ψ x).im = 0 ∧ (0 : ℝ) ≤ 1}
  have hψim : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hk.contMDiff
  have hW : IsOpen W := (((isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp hk.contMDiff.continuous))).inter
    isOpen_interior
  -- above the edge the sheet on the discs lies in the one-manifold
  have hAC : ∀ y ∈ A, 0 < P.height y → y ∈ C := fun y hy h0 =>
    ⟨⟨⟨⟨h0, by simp [show φ y = 1 from hy.2]⟩, by simp [show ψ y = 1 from hy.1.2]⟩,
      mem_interior_iff_mem_nhds.2 (eventually_surjective_mfderiv_prod hφ.contMDiff_im hψim
        (htr y hy.1 hy.2))⟩, by simp [show φ y = 1 from hy.2], by simp [show ψ y = 1 from hy.1.2],
      zero_le_one⟩
  have hBW : (A ∪ C) ∩ W ⊆ C := fun y hy => hy.1.elim (fun h => hAC y h hy.2.1.1.1) id
  -- every point has a connected neighbourhood in the sheet, continued through the cores
  have hU : ∀ z ∈ A, connectedComponentIn (A ∪ C) z ∈ 𝓝[A] z := fun z hz => by
    by_cases hneg : ∀ i, k i z < 0
    · exact mem_of_superset (hk.connectedComponentIn_mem_nhdsWithin hφ htr hedge hz hneg)
        (connectedComponentIn_mono z subset_union_left)
    push Not at hneg
    obtain ⟨i, hi⟩ := hneg
    have hzC : z ∈ C := hAC z hz (hz.1.1.1.lt_of_ne' fun h0 => hmouth i z h0 hi hz.2)
    exact nhdsWithin_mono z subset_union_left (Sutured.connectedComponentIn_mem_nhdsWithin
      (hk.oneManifoldBoundary_interior hφ) subset_union_right hzC
      (mem_of_superset (inter_mem_nhdsWithin _ (hW.mem_nhds hzC.1)) hBW))
  have hA : IsCompact A :=
    hk.isCompact_discSet.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)
  obtain ⟨t, htA, hAt⟩ := hA.elim_nhdsWithin_subcover _ hU
  refine (t.finite_toSet.image (connectedComponentIn A)).subset ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hK⟩
  set K := connectedComponentIn A x
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hAt hx)
  refine ⟨z, hz, ?_⟩
  have hxK : x ∈ K := mem_connectedComponentIn hx
  suffices z ∈ K from (connectedComponentIn_eq this).symm
  by_contra hzK
  -- such a component is open and closed in the continued sheet
  have hKc : IsClosed K := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure hxK) (hA.isClosed.closure_subset_iff.2 (connectedComponentIn_subset _ _)))
  have hKo : ∀ y ∈ K, y ∈ interior (K ∪ (A ∪ C)ᶜ) := fun y hy => by
    have hyA : y ∈ A := connectedComponentIn_subset _ _ hy
    have hneg : ∀ i, k i y < 0 := fun i => (hyA.1.1.2 i).lt_of_ne ((hK y hy).2 i)
    have h1 := mem_nhdsWithin_iff_eventually.1
      (hk.connectedComponentIn_mem_nhdsWithin hφ htr hedge hyA hneg)
    have h2 : ∀ᶠ w in 𝓝 y, ∀ i, k i w < 0 := eventually_all.2 fun i =>
      (hk.contMDiff_core i).continuous.continuousAt.eventually_lt continuousAt_const (hneg i)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [h1, h2] with w hw hwk
    by_cases hwB : w ∈ A ∪ C
    · refine .inl ?_
      rw [show K = connectedComponentIn A y from connectedComponentIn_eq hy]
      refine hw (hwB.elim id fun hwC => ?_)
      have hoff : w ∈ offCores P k := ⟨(show 0 < P.height w from hwC.1.1.1.1).le,
        fun i => (hwk i).le⟩
      exact ⟨⟨hoff, hk.eq_one_of_im_eq_zero hoff hwC.2.2.1 hwC.1.1.2⟩,
        hφ.eq_one_of_im_eq_zero hoff.1 hwC.2.1 (le_of_lt hwC.1.1.1.2)⟩
    · exact .inr hwB
  obtain ⟨y, hyz, hy, hyK⟩ :=
    isPreconnected_connectedComponentIn (F := A ∪ C) (x := z) (interior (K ∪ (A ∪ C)ᶜ)) Kᶜ
      isOpen_interior hKc.isOpen_compl
      (fun y _ => (em (y ∈ K)).imp (hKo y) id) ⟨x, hxz, hKo x hxK⟩
      ⟨z, mem_connectedComponentIn (.inl (htA z hz)), hzK⟩
  exact hyK ((interior_subset hy).resolve_right fun h =>
    h (connectedComponentIn_subset _ _ hyz))

variable [SecondCountableTopology N]

/-- A component of the sheet on the discs without points of the edge or of a core bounds a disc in
one of them, inside the piece off the cores; the components through that disc are of the same
kind. -/
theorem exists_disc_of_disjoint {x : N} (hx : x ∈ discSet P k ψ ∩ φ ⁻¹' {1})
    (hdis : ∀ y ∈ connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) x,
      P.height y ≠ 0 ∧ ∀ i, k i y ≠ 0) :
    ∃ g : ℂ → N, IsDiscMap g ∧ (∀ z ∈ sphere (0 : ℂ) 1, φ (g z) = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        g z ∈ discSet P k ψ ∧ 0 < P.height (g z) ∧ ∀ i, k i (g z) < 0) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, φ (g z) = 1 →
        ∀ y ∈ connectedComponentIn (discSet P k ψ ∩ φ ⁻¹' {1}) (g z),
          P.height y ≠ 0 ∧ ∀ i, k i y ≠ 0 := by
  set D := connectedComponentIn (discSet P k ψ) x
  have hDS : D ⊆ discSet P k ψ := connectedComponentIn_subset _ _
  -- the component is compact and open in the sheet on the discs, so a one-manifold
  set A := discSet P k ψ ∩ φ ⁻¹' {1}
  set K := connectedComponentIn A x
  have hKA : K ⊆ A := connectedComponentIn_subset _ _
  have hKneg : ∀ y ∈ K, ∀ i, k i y < 0 := fun y hy i =>
    ((hKA hy).1.1.2 i).lt_of_ne ((hdis y hy).2 i)
  have hA : IsCompact A :=
    hk.isCompact_discSet.inter_right (isClosed_singleton.preimage hφ.contMDiff.continuous)
  have hKc : IsClosed K := isClosed_of_closure_subset
    (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hx)) (hA.isClosed.closure_subset_iff.2 hKA))
  set V : Set N := interior (K ∪ Aᶜ) ∩ ⋂ i, {y | k i y < 0}
  have hAV : A ∩ V = K := by
    refine Set.ext fun y => ⟨fun hy => (interior_subset hy.2.1).resolve_right fun h => h hy.1,
      fun hy => ⟨hKA hy, ?_, mem_iInter.2 (hKneg y hy)⟩⟩
    rw [mem_interior_iff_mem_nhds]
    refine mem_of_superset (mem_nhdsWithin_iff_eventually.1
      (hk.connectedComponentIn_mem_nhdsWithin hφ htr hedge (hKA hy) (hKneg y hy))) fun w hw => ?_
    by_cases hwA : w ∈ A
    · exact .inl (by rw [show K = connectedComponentIn A y from connectedComponentIn_eq hy]
                     exact hw hwA)
    · exact .inr hwA
  have : CompactSpace ↥(A ∩ V) :=
    isCompact_iff_compactSpace.1 (hAV ▸ hA.of_isClosed_subset hKc hKA)
  have hxK : x ∈ A ∩ V := hAV ▸ mem_connectedComponentIn hx
  rcases (hk.oneManifoldBoundary hφ htr hedge (V := V)
    (isOpen_interior.inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt (hk.contMDiff_core i).continuous continuous_const))
    fun y hy i => (mem_iInter.1 hy.2 i :)).arc_or_circle ⟨x, hxK⟩ with ⟨E, hE⟩ | ⟨⟨e'⟩, -⟩
  · exact absurd ((hE ⟨0, le_rfl, zero_le_one⟩).2 (.inl rfl))
      (hdis _ (hAV.subset (E ⟨0, le_rfl, zero_le_one⟩).1.2)).1
  let γ : Circle → N := fun u => (e'.symm u).1.1
  have hγc : Continuous γ :=
    continuous_subtype_val.comp (continuous_subtype_val.comp e'.symm.continuous)
  have hγ : ∀ u, γ u ∈ K := fun u => hAV.subset (e'.symm u).1.2
  have hγS : ∀ u, γ u ∈ discSet P k ψ ∩ φ ⁻¹' {1} := fun u =>
    connectedComponentIn_subset _ _ (hγ u)
  obtain ⟨d⟩ := hk.isDisc x hx.1
  obtain ⟨g, hg, hgD, hgS, hgin⟩ := exists_isDiscMap d hγc
    (Subtype.val_injective.comp (Subtype.val_injective.comp e'.symm.injective))
    fun u => connectedComponentIn_mono x inter_subset_left (hγ u)
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, φ (g z) = 1 ∧ 0 < P.height (g z) := fun z hz => by
    obtain ⟨u, hu⟩ := hgS hz
    rw [← hu]
    exact ⟨(hγS u).2, (hγS u).1.1.1.lt_of_ne' (hdis _ (hγ u)).1⟩
  -- an open set in which the discs are a regular level
  have hdisc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (ψ y).im :=
    Complex.imCLM.contMDiff.comp hk.contMDiff
  obtain ⟨U, hU, hDU, hreg⟩ : ∃ U, IsOpen U ∧ D ⊆ U ∧
      ∀ y ∈ U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) y ≠ 0 :=
    ⟨interior {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) y ≠ 0}, isOpen_interior,
      fun y hy => mem_interior_iff_mem_nhds.2
        (eventually_mfderiv_ne_zero hdisc (hk.regular y (hDS hy))),
      fun y hy => interior_subset hy⟩
  have hgU : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ U ∧ (ψ (g z)).im = 0 := fun z hz =>
    ⟨hDU (hgD hz), by simp [show ψ (g z) = 1 from (hDS (hgD hz)).2]⟩
  have hswap : ∀ {a : N → ℝ} {y : N}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => (a w, (ψ w).im)) y) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun w => ((ψ w).im, a w)) y) := fun ha h =>
    surjective_mfderiv_swap_pair (hdisc.mdifferentiableAt (by simp))
      (ha.mdifferentiableAt (by simp)) h
  have hin : ∀ z ∈ closedBall (0 : ℂ) 1,
      g z ∈ discSet P k ψ ∧ 0 < P.height (g z) ∧ ∀ i, k i (g z) < 0 := fun z hz => by
    refine ⟨hDS (hgD hz), ?_, fun i => ?_⟩
    · exact Chartwise.pos_of_levelDisc hU hdisc (fun y hy _ => hreg y hy) hg hgU
        P.isCompactSide.contMDiff
        (fun w hw h0 => hswap P.isCompactSide.contMDiff (hk.transverse_edge _ (hDS (hgD hw)) h0))
        (fun w hw => (hDS (hgD hw)).1.1) (fun w hw => (hrim w hw).2) hz
    · have hki := hk.contMDiff_core i
      have := Chartwise.pos_of_levelDisc hU hdisc (fun y hy _ => hreg y hy) hg hgU
        (a := fun y => -k i y) (contDiff_neg.contMDiff.comp hki)
        (fun w hw h0 p => by
          obtain ⟨v, hv₁, hv₂⟩ := exists_mfderiv_pair (hdisc.mdifferentiableAt (by simp))
            (hki.mdifferentiableAt (by simp))
            (hswap hki (hk.transverse_core i _ (hDS (hgD hw)) (neg_eq_zero.1 h0))) p.1 (-p.2)
          refine ⟨v, (mfderiv_pair_apply (hdisc.mdifferentiableAt (by simp))
            ((hki.mdifferentiableAt (by simp)).neg) v).trans (Prod.ext hv₁ ?_)⟩
          show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-k i) (g w) v = p.2
          rw [mfderiv_neg]
          show -(mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (k i) (g w) v) = p.2
          rw [hv₂]
          exact neg_neg (p.2 : ℝ))
        (fun w hw => neg_nonneg.2 ((hDS (hgD hw)).1.2 i))
        (fun w hw => by
          obtain ⟨u, hu⟩ := hgS hw
          exact hu ▸ neg_pos.2 (hKneg _ (hγ u) i))
        hz
      linarith
  refine ⟨g, hg, fun z hz => (hrim z hz).1, hin, fun z hz hz1 y hy => ?_⟩
  -- a component through the disc is the circle or stays inside
  set L := connectedComponentIn A (g z)
  by_cases hLK : (L ∩ range γ).Nonempty
  · obtain ⟨_, hL, u, rfl⟩ := hLK
    refine hdis y ?_
    rw [show K = L from (connectedComponentIn_eq (hγ u)).trans (connectedComponentIn_eq hL).symm]
    exact hy
  · have hgA : g z ∈ A := ⟨hDS (hgD hz), hz1⟩
    obtain ⟨w, hw, rfl⟩ := hgin L
      (((connectedComponentIn_mono (g z) inter_subset_left).trans_eq
        (connectedComponentIn_eq (hgD hz)).symm)) isPreconnected_connectedComponentIn
      (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hLK))
      ⟨g z, mem_connectedComponentIn hgA, z, hz, rfl⟩ hy
    exact ⟨(hin w hw).2.1.ne', fun i => ((hin w hw).2.2 i).ne⟩

end IsCoredDiscSystem

end Canon.Sutured

end
