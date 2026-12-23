/-
A regular compact sublevel set of three-space inside the three-sphere.
-/
import Canon.Knot.Stereographic
import Canon.Lemmas.Calculus.RegularSublevelPush
import Canon.Lemmas.Knot.Stereographic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Homotopy.Equiv

/-!
# A regular compact sublevel set of three-space inside the three-sphere

Let `ρ ≥ 0` be smooth on three-space with `N = {ρ ≤ ε}` compact and without critical points of
positive value in `N`.  In the three-sphere the image of `N` and the closure of its complement
are the two sides of a regular function, and the second side is a deformation retract of the
complement of the image of the zero set of `ρ`.

## Main results

* `RegularSublevel.exists_sideFunction`.
* `RegularSublevel.nonempty_homotopyEquiv_outer`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace RegularSublevel

variable {ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ} {ε : ℝ}

/-- The interior of the sublevel set is the strict sublevel set. -/
theorem interior_eq (hρ : ContDiff ℝ ∞ ρ) (hN : IsCompact {x | ρ x ≤ ε})
    (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0) (hε : 0 < ε) :
    interior {x | ρ x ≤ ε} = {x | ρ x < ε} := by
  rw [← self_sdiff_frontier, frontier_eq hρ hN hreg hε]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩

/-- The closure of the complement of the image of the sublevel set. -/
theorem closure_compl_image (hρ : ContDiff ℝ ∞ ρ) (hN : IsCompact {x | ρ x ≤ ε})
    (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0) (hε : 0 < ε) :
    closure (Knot.stereoInv '' {x | ρ x ≤ ε})ᶜ = (Knot.stereoInv '' {x | ρ x < ε})ᶜ := by
  rw [closure_compl, ← interior_eq hρ hN hreg hε]
  refine congrArg compl (Subset.antisymm ?_ (Knot.isOpenMap_stereoInv.image_interior_subset _))
  intro y hy
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  refine mem_image_of_mem _ ?_
  have h := preimage_interior_subset_interior_preimage Knot.continuous_stereoInv
    (show x ∈ Knot.stereoInv ⁻¹' interior (Knot.stereoInv '' {x | ρ x ≤ ε}) from hy)
  rwa [Knot.stereoInv_injective.preimage_image] at h

/-- **The side function.**  The image of the sublevel set and the closure of its complement are
the two sides of a smooth function without critical zero.  Its value at the image of a point
depends only on the norm of the point and the value of `ρ`, so it has the symmetries of `ρ` that
fix the origin, and it is one at the pole. -/
theorem exists_sideFunction (hρ : ContDiff ℝ ∞ ρ) (hN : IsCompact {x | ρ x ≤ ε})
    (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0) (hε : 0 < ε) :
    ∃ h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) ∧
      {y | h y ≤ 0} = Knot.stereoInv '' {x | ρ x ≤ ε} ∧
      {y | 0 ≤ h y} = closure (Knot.stereoInv '' {x | ρ x ≤ ε})ᶜ ∧
      {y | h y = 0} = Knot.stereoInv '' frontier {x | ρ x ≤ ε} ∧
      (∀ x x', ‖x‖ = ‖x'‖ → ρ x = ρ x' → h (Knot.stereoInv x) = h (Knot.stereoInv x')) ∧
      ∀ y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), y.1 3 = 1 → h y = 1 := by
  classical
  obtain ⟨R, hR⟩ := hN.isBounded.subset_closedBall 0
  set S : ℝ := max R 0 + 2 with hS
  let b : ContDiffBump (0 : ℝ) := ⟨(max R 0 + 1) ^ 2, S ^ 2, by positivity, by
    simp only [hS]
    nlinarith [le_max_right R 0]⟩
  let φ : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => b (‖x‖ ^ 2)
  have hφc : ContDiff ℝ ∞ φ := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hφ1 : ∀ x, ρ x ≤ ε → φ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := fun x hx =>
    ((by fun_prop : Continuous fun z : (EuclideanSpace ℝ (Fin 3)) => ‖z‖ ^ 2).tendsto x).eventually
      (b.eventuallyEq_one_of_mem_ball (by
        have h := mem_closedBall_zero_iff.1 (hR hx)
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        simp only [b]
        nlinarith [norm_nonneg x, le_max_left R 0]))
  let β : (EuclideanSpace ℝ (Fin 3)) → ℝ := fun x => φ x * (ρ x - ε) + (1 - φ x)
  have hβ : ContDiff ℝ ∞ β :=
    (hφc.mul (hρ.sub contDiff_const)).add (contDiff_const.sub hφc)
  have hβN : ∀ x, ρ x ≤ ε → β x = ρ x - ε := fun x hx => by
    simp [β, (hφ1 x hx).self_of_nhds]
  have hβout : ∀ x, ε < ρ x → 0 < β x := fun x hx => by
    simp only [β]
    rcases (b.nonneg (x := ‖x‖ ^ 2)).lt_or_eq with h | h
    · simp only [φ]
      nlinarith [b.le_one (x := ‖x‖ ^ 2)]
    · simp only [φ]
      rw [← h]
      norm_num
  let h : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ := fun y => if y.1 3 = 1 then 1 else β
      (Knot.stereoProj y.1)
  have hcomp : ∀ x, h (Knot.stereoInv x) = β x := fun x => by
    simp [h, Knot.stereoInv_apply_three_ne_one x, Knot.stereoProj_stereoInv]
  have hrange : ∀ y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), y.1 3 ≠ 1 → ∃ x, Knot.stereoInv
      x = y := fun y hy =>
    (Knot.range_stereoInv ▸ hy : y ∈ range Knot.stereoInv)
  have hnonpos : ∀ y, h y ≤ 0 ↔ y ∈ Knot.stereoInv '' {x | ρ x ≤ ε} := fun y => by
    constructor
    · intro hy
      by_cases h3 : y.1 3 = 1
      · simp [h, h3] at hy; linarith
      · obtain ⟨x, rfl⟩ := hrange y h3
        rw [hcomp] at hy
        exact mem_image_of_mem _ (not_lt.1 fun hx => absurd (hβout x hx) (not_lt.2 hy))
    · rintro ⟨x, hx, rfl⟩
      rw [hcomp, hβN x hx]
      linarith [show ρ x ≤ ε from hx]
  have hneg : ∀ y, h y < 0 ↔ y ∈ Knot.stereoInv '' {x | ρ x < ε} := fun y => by
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := (hnonpos y).1 hy.le
      rw [hcomp, hβN x hx] at hy
      exact mem_image_of_mem _ (show ρ x < ε by linarith)
    · rintro ⟨x, hx, rfl⟩
      rw [hcomp, hβN x (le_of_lt hx)]
      linarith [show ρ x < ε from hx]
  have hzero : ∀ y, h y = 0 → ∃ x, ρ x = ε ∧ Knot.stereoInv x = y := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := (hnonpos y).1 hy.le
    rw [hcomp, hβN x hx] at hy
    exact ⟨x, by linarith, rfl⟩
  have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun y => by
    by_cases h3 : y.1 3 = 1
    · -- near the pole the function is one
      set C := Knot.stereoInv '' closedBall 0 S
      have hy : y ∉ C := by
        rintro ⟨x, -, rfl⟩
        exact Knot.stereoInv_apply_three_ne_one x h3
      have hC : IsClosed C :=
        ((isCompact_closedBall 0 S).image Knot.continuous_stereoInv).isClosed
      refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hy] with z hz
      by_cases hz3 : z.1 3 = 1
      · simp [h, hz3]
      · obtain ⟨x, rfl⟩ := hrange z hz3
        have hφ : φ x = 0 := b.zero_of_le_dist (by
          have hd : S ≤ ‖x‖ := le_of_lt
            (not_le.1 fun hd => hz (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hd)))
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
          simp only [b]
          exact pow_le_pow_left₀ (by positivity) hd 2)
        rw [hcomp]
        simp [β, hφ]
    · have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
        ⟨finrank_euclideanSpace_fin⟩
      have hopen : ∀ᶠ z : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) in 𝓝 y, z.1 3 ≠ 1 :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp
          continuous_subtype_val).continuousAt).eventually_ne h3
      suffices hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z :
          (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) => β (Knot.stereoProj z.1)) y from
        hg.congr_of_eventuallyEq (hopen.mono fun z hz => by simp only [h]; rw [if_neg hz])
      have hproj : ContDiffAt ℝ ∞ Knot.stereoProj y.1 := by
        unfold Knot.stereoProj
        have h1 : ContDiffAt ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 4) => 1 - v 3) y.1 :=
          contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt
        refine (h1.inv (sub_ne_zero.2 (Ne.symm h3))).smul ?_
        refine contDiffAt_euclidean.2 fun i => ?_
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffAt
      exact ((hβ.contDiffAt.comp _ hproj).contMDiffAt).comp y contMDiff_coe_sphere.contMDiffAt
  refine ⟨h, hsm, fun y hy => ?_, Set.ext hnonpos, ?_, ?_,
    fun x x' hn hr => ?_, fun y hy => if_pos hy⟩
  · obtain ⟨x, hx, rfl⟩ := hzero y hy
    intro hd
    refine hreg x hx.le (hx ▸ hε) ?_
    have heq : β =ᶠ[𝓝 x] fun z => ρ z - ε := (hφ1 x hx.le).mono fun z hz => by simp [β, hz]
    have hb : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) β x = 0 := by
      rw [show β = h ∘ Knot.stereoInv from funext fun z => (hcomp z).symm,
        mfderiv_comp x ((hsm _).mdifferentiableAt (by simp))
          (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)), hd]
      exact ContinuousLinearMap.zero_comp _
    rw [mfderiv_eq_fderiv, heq.fderiv_eq, fderiv_sub_const] at hb
    exact hb
  · rw [closure_compl_image hρ hN hreg hε]
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, ← hneg, not_lt]
  · rw [frontier_eq hρ hN hreg hε]
    ext y
    refine ⟨fun hy => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hzero y hy
      exact mem_image_of_mem _ hx
    · rintro ⟨x, hx, rfl⟩
      show h _ = 0
      rw [hcomp, hβN x (le_of_eq hx), show ρ x = ε from hx, sub_self]
  · rw [hcomp, hcomp]
    simp only [β, φ, hn, hr]

/-- **The outer side.**  The closure of the complement of the image of the sublevel set is
homotopy equivalent to the complement of the image of the zero set. -/
theorem nonempty_homotopyEquiv_outer (hρ : ContDiff ℝ ∞ ρ) (hnn : ∀ x, 0 ≤ ρ x)
    (hN : IsCompact {x | ρ x ≤ ε}) (hreg : ∀ x, ρ x ≤ ε → 0 < ρ x → fderiv ℝ ρ x ≠ 0)
    (hε : 0 < ε) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(closure (Knot.stereoInv '' {x | ρ x ≤ ε})ᶜ)
      ↥((Knot.stereoInv '' {x | ρ x = 0})ᶜ)) := by
  classical
  rw [closure_compl_image hρ hN hreg hε]
  obtain ⟨D, hD, hD0, hD1, hDmem, hDfix⟩ := exists_push hρ hN hreg hε le_rfl
  set W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (Knot.stereoInv '' {x | ρ x = 0})ᶜ
  set C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (Knot.stereoInv '' {x | ρ x < ε})ᶜ
  have hCW : C ⊆ W := fun y hy ⟨x, hx, hxy⟩ =>
    hy ⟨x, show ρ x < ε by rw [show ρ x = 0 from hx]; exact hε, hxy⟩
  have hpos : ∀ x, Knot.stereoInv x ∈ W → 0 < ρ x := fun x hx =>
    lt_of_le_of_ne (hnn x) fun h => hx ⟨x, h.symm, rfl⟩
  set A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := Knot.stereoInv '' {x | ρ x ≤ ε}
  have hA : IsClosed A := (hN.image Knot.continuous_stereoInv).isClosed
  let move : ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → (sphere
      (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun s y =>
    if y ∈ A then Knot.stereoInv (D (s, Knot.stereoProj y.1)) else y
  have hin : ∀ s x, ρ x ≤ ε → move s (Knot.stereoInv x) = Knot.stereoInv (D (s, x)) :=
    fun s x hx => by
      simp only [move, Knot.stereoProj_stereoInv]
      exact if_pos ⟨x, hx, rfl⟩
  have hout : ∀ s, ∀ y ∈ C, move s y = y := fun s y hy => by
    simp only [move]
    split_ifs with h
    · obtain ⟨x, hx, rfl⟩ := h
      rw [Knot.stereoProj_stereoInv, hDfix s x (le_antisymm hx
          (not_lt.1 fun h' => hy ⟨x, h', rfl⟩))]
    · rfl
  have hmoveW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, move s y ∈ W := fun s hs y hy => by
    by_cases h : y ∈ A
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hin s x hx]
      rintro ⟨z, hz, hzx⟩
      rw [Knot.stereoInv_injective hzx] at hz
      have := (hDmem s hs x (hpos x hy) hx).1
      rw [show ρ (D (s, x)) = 0 from hz] at this
      exact absurd this (not_le.2 (lt_min (hpos x hy) hε))
    · simpa [move, h] using hy
  have hone : ∀ y ∈ W, move 1 y ∈ C := fun y hy => by
    by_cases h : y ∈ A
    · obtain ⟨x, hx, rfl⟩ := h
      rw [hin 1 x hx]
      rintro ⟨z, hz, hzx⟩
      rw [Knot.stereoInv_injective hzx] at hz
      exact absurd (hD1 x (hpos x hy) hx) (ne_of_lt hz)
    · simp only [move, if_neg h]
      exact fun ⟨x, hx, hxy⟩ => h ⟨x, le_of_lt (show ρ x < ε from hx), hxy⟩
  have hcont : Continuous fun z : I × ↥W => move z.1 z.2 := by
    rw [← continuousOn_univ]
    have hp : Continuous fun z : I × ↥W => (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
        by fun_prop
    have hCc : IsClosed C :=
      (Knot.isOpenMap_stereoInv _ (isOpen_lt hρ.continuous continuous_const)).isClosed_compl
    refine ((ContinuousOn.union_of_isClosed ?_ ?_ (hA.preimage hp) (hCc.preimage hp)).mono
      fun z _ => ?_)
    · have hproj : ContinuousOn (fun z : I × ↥W => Knot.stereoProj
        (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).1)
          ((fun z : I × ↥W => (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) ⁻¹' A) := by
        rintro z ⟨x, -, hx⟩
        refine (ContinuousAt.comp
            (f := fun z : I × ↥W => (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).1)
          (Knot.differentiableAt_stereoProj ?_).continuousAt
          (continuous_subtype_val.comp hp).continuousAt).continuousWithinAt
        rw [show (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).1 = (Knot.stereoInv x).1 from
            congrArg Subtype.val hx.symm]
        exact Knot.stereoInv_apply_three_ne_one x
      refine ContinuousOn.congr (Knot.continuous_stereoInv.comp_continuousOn (hD.comp
        (((continuous_subtype_val.comp continuous_fst).continuousOn).prodMk hproj) ?_))
        fun z hz => if_pos hz
      rintro z ⟨x, hx, hxz⟩
      refine ⟨mem_univ _, ?_⟩
      show Knot.stereoProj (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).1 ∈ _
      rw [show (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).1 = (Knot.stereoInv x).1 from
          congrArg Subtype.val hxz.symm,
        Knot.stereoProj_stereoInv]
      exact ⟨hpos x (hxz ▸ z.2.2), hx⟩
    · exact hp.continuousOn.congr fun z hz => hout _ _ hz
    · by_cases h : (z.2 : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ A
      · exact Or.inl h
      · exact Or.inr fun ⟨x, hx, hxy⟩ => h ⟨x, le_of_lt (show ρ x < ε from hx), hxy⟩
  let H : C(I × ↥W, ↥W) :=
    ⟨fun z => ⟨move z.1 z.2, hmoveW _ z.1.2 _ z.2.2⟩, hcont.subtype_mk _⟩
  let R : C(↥W, ↥C) := ⟨fun y => ⟨move 1 y, hone _ y.2⟩,
    (hcont.comp (by fun_prop : Continuous fun y : ↥W => ((1 : I), y))).subtype_mk _⟩
  refine ⟨⟨⟨inclusion hCW, continuous_inclusion hCW⟩, R, ?_, ?_⟩⟩
  · have : R.comp ⟨inclusion hCW, continuous_inclusion hCW⟩ = ContinuousMap.id ↥C :=
      ContinuousMap.ext fun y => Subtype.ext (hout 1 _ y.2)
    rw [this]
  · refine ⟨ContinuousMap.Homotopy.symm ⟨H, fun y => Subtype.ext ?_, fun y => rfl⟩⟩
    show move ((0 : I) : ℝ) y = y
    by_cases h : (y : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ A
    · obtain ⟨x, hx, hxy⟩ := h
      rw [← hxy, hin _ x hx, Set.Icc.coe_zero, hD0]
    · simp only [move, if_neg h]

end RegularSublevel
