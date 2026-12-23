/-
The ring homomorphism on the skein algebra of the closed disc that counts numberings.
-/
import Canon.Lemmas.MarkedSurface.Numbering.Resolution
import Canon.Lemmas.MarkedSurface.Numbering.Flip
import Canon.Lemmas.MarkedSurface.Numbering.Product
import Canon.Lemmas.MarkedSurface.Numbering.Isotopy
import Canon.Lemmas.MarkedSurface.Numbering.Finite
import Canon.Lemmas.MarkedSurface.DiskBoundary
import Canon.Lemmas.MarkedSurface.PlaneSubspace
import Canon.Lemmas.MarkedSurface.SkeinBasic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Counting numberings: a ring homomorphism on the skein algebra of the disc

Let `M` be a set of marked points on the boundary circle of the closed unit disc, `b` a point of
the circle that is not marked, and `x i` further such points.  Sending a curve diagram `K` to the
sum, over the numberings `χ` of the complement of `K` with `χ b = 0`, of the monomials
`(χ (x i))_i`, with coefficients modulo `2`, respects the defining relations of the skein
algebra (`MarkedSurface.SkeinAlgebra.exists_ringHom_numbering`):

* isotopies move the numberings and keep the values on the circle;
* at a crossing the numberings of the two resolutions that are not numberings of the diagram
  come in pairs (relation (C));
* recolouring the disc bounded by a loop or by a monogon is a fixed-point free involution of the
  numberings (relations (U) and (M)), and a loop round a marked point does not exist on the disc
  (relation (P));
* the numberings of a transverse union are the sums of numberings of the two parts.

Unlike the homomorphisms that count crossings or components, this one sees the strands that end
at a marked point of the boundary.
-/

open Topology Filter Set

namespace MarkedSurface

/-! ### The boundary circle of a disc -/

/-- The unit circle of the plane without one of its points is preconnected: the Moebius chart at
the opposite point maps it onto the real line. -/
theorem isPreconnected_unit_circle_diff_singleton {q : ℂ} (hq : ‖q‖ = 1) :
    IsPreconnected ({z : ℂ | ‖z‖ = 1} \ {q}) := by
  have hq0 : -q ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    rw [h, norm_zero] at hq
    exact zero_ne_one hq
  have hnq : ‖-q‖ = 1 := by rwa [norm_neg]
  set e := moebiusChart (-q) hq0 with he
  have hsrc : ∀ z : ℂ, z ∈ e.source ↔ z ≠ q := fun z => by
    rw [he, mem_moebiusChart_source, neg_neg]
  have htgt : ∀ t : ℝ, (t : ℂ) ∈ e.target := by
    intro t
    change (t : ℂ) ≠ -Complex.I
    intro h
    have := congrArg Complex.im h
    simp at this
  have hreal : ∀ z ∈ e.source, ((e z).im = 0 ↔ ‖z‖ = 1) := fun z hz =>
    im_I_mul_sub_div_add_eq_zero_iff hnq (by rw [neg_neg]; exact (hsrc z).1 hz)
  have himage : {z : ℂ | ‖z‖ = 1} \ {q} = range fun t : ℝ => e.symm (t : ℂ) := by
    ext z
    constructor
    · rintro ⟨hz, hzq⟩
      have hzs : z ∈ e.source := (hsrc z).2 hzq
      refine ⟨(e z).re, ?_⟩
      have h1 : ((e z).re : ℂ) = e z := Complex.ext rfl ((hreal z hzs).2 hz).symm
      change e.symm ((e z).re : ℂ) = z
      rw [h1, e.left_inv hzs]
    · rintro ⟨t, rfl⟩
      have hzs : e.symm (t : ℂ) ∈ e.source := e.map_target (htgt t)
      refine ⟨(hreal _ hzs).1 ?_, (hsrc _).1 hzs⟩
      rw [e.right_inv (htgt t)]
      exact Complex.ofReal_im t
  rw [himage]
  exact isPreconnected_range
    (e.continuousOn_symm.comp_continuous Complex.continuous_ofReal htgt)

section general

variable {S : Type*} [TopologicalSpace S] {B C : Set S}

/-- The unit circle, as a subset of the closed unit disc, without a point is preconnected. -/
theorem isPreconnected_circle_diff_singleton_subtype (q : Metric.closedBall (0 : ℂ) 1) :
    IsPreconnected ({z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {q}) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  by_cases hq : ‖(q : ℂ)‖ = 1
  · have himage : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ''
        ({z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {q}) =
        {z : ℂ | ‖z‖ = 1} \ {(q : ℂ)} := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hwq⟩, rfl⟩
        exact ⟨hw, fun h => hwq (Subtype.ext h)⟩
      · rintro ⟨hz, hzq⟩
        exact ⟨⟨z, mem_closedBall_zero_iff.2 (le_of_eq hz)⟩, ⟨hz, fun h => hzq (congrArg Subtype.val h)⟩,
          rfl⟩
    rw [himage]
    exact isPreconnected_unit_circle_diff_singleton hq
  · have himage : (Subtype.val : Metric.closedBall (0 : ℂ) 1 → ℂ) ''
        ({z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {q}) = {z : ℂ | ‖z‖ = 1} := by
      ext z
      constructor
      · rintro ⟨w, ⟨hw, -⟩, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, mem_closedBall_zero_iff.2 (le_of_eq hz)⟩, ⟨hz, fun h => hq (h ▸ hz)⟩, rfl⟩
    rw [himage]
    exact isConnected_unit_circle.isPreconnected

/-- The boundary circle of a closed disc of any space lies in the disc. -/
theorem IsDisk.boundary_subset (hD : IsDisk B C) : C ⊆ B := by
  obtain ⟨f, -, rfl, rfl⟩ := hD
  exact image_subset_range _ _

/-- The boundary circle of a closed disc without a point is preconnected. -/
theorem IsDisk.isPreconnected_circle_diff (hD : IsDisk B C) (p : S) :
    IsPreconnected (C \ {p}) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  by_cases hp : p ∈ range f
  · obtain ⟨q, rfl⟩ := hp
    rw [← image_singleton, ← image_sdiff hf.injective]
    exact (isPreconnected_circle_diff_singleton_subtype q).image _ hf.continuous.continuousOn
  · have h1 : f '' {z | ‖(z : ℂ)‖ = 1} \ {p} =
        f '' ({z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} \ {⟨0, by simp⟩}) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, -⟩
        refine ⟨z, ⟨hz, fun h => ?_⟩, rfl⟩
        rw [mem_singleton_iff] at h
        rw [mem_ofPred_eq, h, norm_zero] at hz
        exact zero_ne_one hz
      · rintro ⟨z, ⟨hz, -⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun h => hp ⟨z, h⟩⟩
    rw [h1]
    exact (isPreconnected_circle_diff_singleton_subtype _).image _ hf.continuous.continuousOn

/-- The boundary circle of a closed disc has a point different from a given point. -/
theorem IsDisk.nonempty_circle_diff (hD : IsDisk B C) (p : S) : (C \ {p}).Nonempty := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  have h1 : ‖((1 : ℂ))‖ = 1 := norm_one
  have hm1 : ‖(-1 : ℂ)‖ = 1 := by rw [norm_neg, norm_one]
  set u : Metric.closedBall (0 : ℂ) 1 := ⟨1, mem_closedBall_zero_iff.2 h1.le⟩ with hu
  set v : Metric.closedBall (0 : ℂ) 1 := ⟨-1, mem_closedBall_zero_iff.2 hm1.le⟩ with hv
  have huv : u ≠ v := by
    intro h
    have h' : (1 : ℂ) = -1 := congrArg Subtype.val h
    norm_num at h'
  by_cases hp : f u = p
  · exact ⟨f v, ⟨v, hm1, rfl⟩, fun h => huv (hf.injective (hp.trans h.symm))⟩
  · exact ⟨f u, ⟨u, h1, rfl⟩, hp⟩

/-- A closed disc in a subspace of the plane without its boundary circle is open in the
subspace. -/
theorem IsDisk.isOpen_diff_of_subtype {X : Set ℂ} {B C : Set X} (hD : IsDisk B C) :
    IsOpen (B \ C) := by
  obtain ⟨f, hf, rfl, rfl⟩ := hD
  rw [range_diff_image_sphere hf.injective]
  exact Brouwer.isOpen_image_ball_of_continuous_of_injective (E := ℂ) (F := ℂ) (H := X) rfl
    continuous_subtype_val Subtype.val_injective
    (fun q => ⟨OpenPartialHomeomorph.refl X, mem_univ q⟩) hf.continuous hf.injective

end general

/-! ### The homomorphism -/

/-- **Counting numberings is a ring homomorphism.**  Let `M` be a set of marked points on the
boundary circle of the closed unit disc, `b` a point of the circle that is not marked, and `x`
a family of such points.  There is a ring homomorphism from the skein algebra of the marked disc
to the group algebra of the functions `ι → ZMod 3` over `ZMod 2` whose value on the class of a
curve diagram `K` is the sum of the monomials `i ↦ χ (x i)` over the numberings `χ` of the
complement of `K` that vanish at `b`. -/
theorem SkeinAlgebra.exists_ringHom_numbering {M : Set (Metric.closedBall (0 : ℂ) 1)}
    (hM : ∀ m ∈ M, ‖(m : ℂ)‖ = 1) {b : Metric.closedBall (0 : ℂ) 1} (hb : ‖(b : ℂ)‖ = 1)
    (hbM : b ∉ M) {ι : Type*} (x : ι → Metric.closedBall (0 : ℂ) 1)
    (hx : ∀ i, ‖(x i : ℂ)‖ = 1 ∧ x i ∉ M) :
    ∃ Φ : SkeinAlgebra M →+* AddMonoidAlgebra (ZMod 2) (ι → ZMod 3),
      ∀ K, IsCurveDiagram M K → Φ (SkeinAlgebra.mk M K) =
        ∑ᶠ χ ∈ {χ | IsNumbering M K b χ}, AddMonoidAlgebra.single (fun i => χ (x i)) 1 := by
  classical
  set wt : (Metric.closedBall (0 : ℂ) 1 → ZMod 3) → AddMonoidAlgebra (ZMod 2) (ι → ZMod 3) :=
    fun χ => AddMonoidAlgebra.single (fun i => χ (x i)) 1 with hwt_def
  set X₀ : Set (Metric.closedBall (0 : ℂ) 1) := insert b (range x) with hX₀_def
  have hX₀ : ∀ y ∈ X₀, ‖(y : ℂ)‖ = 1 ∧ y ∉ M := by
    rintro y (rfl | ⟨i, rfl⟩)
    · exact ⟨hb, hbM⟩
    · exact hx i
  have hbX : b ∈ X₀ := mem_insert _ _
  have hxX : ∀ i, x i ∈ X₀ := fun i => mem_insert_of_mem _ ⟨i, rfl⟩
  have hwt : ∀ χ χ', (∀ y ∈ X₀, χ y = χ' y) → wt χ = wt χ' := by
    intro χ χ' h
    have : (fun i => χ (x i)) = fun i => χ' (x i) := funext fun i => h _ (hxX i)
    simp only [hwt_def, this]
  have h2 : ∀ r : AddMonoidAlgebra (ZMod 2) (ι → ZMod 3), r + r = 0 := by
    intro r
    have h : ((1 : ZMod 2) + 1) • r = 0 := by
      rw [show (1 : ZMod 2) + 1 = 0 from by decide, zero_smul]
    rwa [add_smul, one_smul] at h
  have hfin : ∀ K, IsCurveDiagram M K → {χ | IsNumbering M K b χ}.Finite := fun K hK =>
    finite_setOf_isNumbering hM hK b
  set φ : Set (Metric.closedBall (0 : ℂ) 1) → AddMonoidAlgebra (ZMod 2) (ι → ZMod 3) :=
    fun K => ∑ᶠ χ ∈ {χ | IsNumbering M K b χ}, wt χ with hφ
  have hφK : ∀ K (hK : IsCurveDiagram M K), φ K = ∑ χ ∈ (hfin K hK).toFinset, wt χ :=
    fun K hK => finsum_mem_eq_finite_toFinset_sum _ _
  have hchart : ∀ w : Metric.closedBall (0 : ℂ) 1, ‖(w : ℂ)‖ = 1 →
      ∀ e : OpenPartialHomeomorph (Metric.closedBall (0 : ℂ) 1) ℂ, w ∉ e.source :=
    fun w hw e he => not_exists_chart_closedBall_of_norm_eq_one hw ⟨e, he⟩
  -- a loop of the diagram that bounds a disc kills the count
  have hdisk : ∀ K, IsCurveDiagram M K → ∀ B C K' : Set (Metric.closedBall (0 : ℂ) 1),
      IsDisk B C → IsClosed K' → K = K' ∪ C → B ∩ K' ⊆ C → IsPreconnected (C \ M) →
      (C \ M).Nonempty → (∀ z ∈ C, z ∉ M → z ∉ K') → φ K = 0 := by
    intro K hK B C K' hD hK'c hKe hBK' hconn hne hoff
    rw [hφK K hK]
    refine sum_numbering_eq_zero_of_isDisk h2 hD (hKe ▸ subset_union_right) ?_
      hD.isOpen_diff_of_subtype ?_ hconn hne (X₀ := X₀) ?_ hbX wt hwt _
    · rw [hKe]
      rintro y ⟨hyB, hy | hy⟩
      · exact hBK' ⟨hyB, hy⟩
      · exact hy
    · intro z hzC hzM
      have hzK : z ∈ K := hKe ▸ Or.inr hzC
      rcases hK.unmarked z hzK hzM with h | h
      · exact h
      · exfalso
        refine hD.not_isCrossing_of_inter_eq (U := K'ᶜ) hK'c.isOpen_compl (hoff z hzC hzM) ?_ M
          ⟨hzK, hzM, h⟩
        rw [hKe]
        ext y
        constructor
        · rintro ⟨hy | hy, hyU⟩
          · exact absurd hy hyU
          · exact ⟨hy, hyU⟩
        · rintro ⟨hy, hyU⟩
          exact ⟨Or.inr hy, hyU⟩
    · intro y hy hyI
      exact (hD.norm_lt_one_of_mem_diff hyI).ne (hX₀ y hy).1
  refine SkeinAlgebra.exists_lift φ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- isotopy
    intro K K' hK hK' hiso
    rw [hφK K hK, hφK K' hK']
    exact sum_numbering_of_ambientIsotopic hK hiso hX₀ hbX wt hwt _ _
  · -- relation (C)
    intro K K₁ K₂ p hK hK₁ hK₂ hres
    rw [hφK K hK, hφK K₁ hK₁, hφK K₂ hK₂]
    exact sum_numbering_of_isResolution h2 hres (fun w hw => hchart w (hM w hw))
      (fun y hy => hchart y (hX₀ y hy).1) hbX wt hwt _ _ _
  · -- relation (U)
    intro K K' hK hK' hloop
    obtain ⟨B, C, hD, hKe, hBK', hBM, -⟩ := hloop
    have hCM : C \ M = C \ {b} := by
      ext y
      constructor
      · rintro ⟨hyC, hyM⟩
        refine ⟨hyC, fun h => ?_⟩
        rw [mem_singleton_iff] at h
        subst h
        have hyK : y ∈ K := hKe ▸ Or.inr hyC
        exact hK.notMem_of_norm_eq_one hb hbM hyK
      · rintro ⟨hyC, -⟩
        refine ⟨hyC, fun hyM => ?_⟩
        have : y ∈ B ∩ M := ⟨hD.boundary_subset hyC, hyM⟩
        rw [hBM] at this
        exact this
    rw [hdisk K hK B C K' hD hK'.isCompact.isClosed hKe (by rw [hBK']; exact empty_subset _)
      (hCM ▸ hD.isPreconnected_circle_diff b) (hCM ▸ hD.nonempty_circle_diff b)
      (fun z hzC _ hzK' => by
        have : z ∈ B ∩ K' := ⟨hD.boundary_subset hzC, hzK'⟩
        rw [hBK'] at this
        exact this)]
    rw [neg_mul, two_mul, h2, neg_zero]
  · -- relation (P) does not occur
    intro K K' p hK hK' hloop
    obtain ⟨B, C, hD, hKe, hBK', hBM, hpC⟩ := hloop
    exfalso
    have hpB : p ∈ B ∩ M := by
      rw [hBM]
      exact mem_singleton p
    have hpC' : p ∉ C := fun h => by
      have : p ∈ ({p} : Set (Metric.closedBall (0 : ℂ) 1)) ∩ C := ⟨mem_singleton p, h⟩
      rw [hpC] at this
      exact this
    exact (hD.norm_lt_one_of_mem_diff ⟨hpB.1, hpC'⟩).ne (hM p hpB.2)
  · -- relation (M)
    intro K hK hmono
    obtain ⟨B, C, K', p, hD, hK'c, hKe, hBK', hBM, hpC⟩ := hmono
    have hpM : p ∈ M := by
      have : p ∈ B ∩ M := by
        rw [hBM]
        exact mem_singleton p
      exact this.2
    have hCM : C \ M = C \ {p} := by
      ext y
      constructor
      · rintro ⟨hyC, hyM⟩
        refine ⟨hyC, fun h => hyM ?_⟩
        rw [mem_singleton_iff] at h
        rw [h]
        exact hpM
      · rintro ⟨hyC, hyp⟩
        refine ⟨hyC, fun hyM => hyp ?_⟩
        have : y ∈ B ∩ M := ⟨hD.boundary_subset hyC, hyM⟩
        rw [hBM] at this
        exact this
    exact hdisk K hK B C K' hD hK'c hKe (hBK'.trans (singleton_subset_iff.2 hpC))
      (hCM ▸ hD.isPreconnected_circle_diff p) (hCM ▸ hD.nonempty_circle_diff p)
      (fun z hzC hzM hzK' => by
        have : z ∈ ({p} : Set (Metric.closedBall (0 : ℂ) 1)) := hBK' ⟨hD.boundary_subset hzC, hzK'⟩
        rw [mem_singleton_iff] at this
        exact hzM (this ▸ hpM))
  · -- transverse unions
    intro K₁ K₂ hK₁ hK₂ hK ht
    rw [hφK _ hK, hφK K₁ hK₁, hφK K₂ hK₂]
    refine sum_numbering_union hM hK₁ hK₂ ht hX₀ hbX wt (fun χ χ₁ χ₂ h => ?_) _ _ _
    have : (fun i => χ (x i)) = (fun i => χ₁ (x i)) + fun i => χ₂ (x i) :=
      funext fun i => h _ (hxX i)
    simp only [hwt_def]
    rw [AddMonoidAlgebra.single_mul_single, one_mul, this]
  · -- the empty diagram
    have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
    have hset : {χ : Metric.closedBall (0 : ℂ) 1 → ZMod 3 | IsNumbering M ∅ b χ} =
        {fun _ => 0} := by
      ext χ
      constructor
      · rintro ⟨hχb, hχ⟩
        funext z
        have h1 : χ z = χ b := eq_of_isNumberingAt (M := M) (K := ∅) (P := univ)
          isPreconnected_univ (fun w _ hw => hw) (fun w _ => hχ w) (mem_univ z) (mem_univ b)
        rw [h1, hχb]
      · intro h
        rw [mem_singleton_iff] at h
        subst h
        exact ⟨rfl, fun z => isNumberingAt_of_notMem (fun h => h)
          (Eventually.of_forall fun _ => rfl)⟩
    simp only [hφ]
    rw [hset, finsum_mem_singleton]
    rfl

end MarkedSurface
