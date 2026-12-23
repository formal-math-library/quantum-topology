/-
A row of disjoint Y-graphs of the 3-sphere: surgery on some of them is never simply connected.
-/
import Canon.Lemmas.Clasper.TwistedYGroup
import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.Manifold3.YBracketExists

/-!
# A row of Y-graphs in the 3-sphere

The Y-clasper with twisted leaves `Clasper.twistedY` lies in a bounded part of the model space
`ℝ × ℂ`, so its translates by the multiples of `100` along the real axis are disjoint.  This file
shows that surgery on any non-empty set of them gives a manifold which is not simply connected:
the cocycle that detects surgery on the first one is trivial far away from it, where the others
lie.  So in the alternating sum of the family only the term of the empty subfamily is a multiple
of the class of the 3-sphere.

## Main definitions and results

* `Manifold3.YGraphRow.graph i`: the translate with index `i`.
* `Manifold3.YGraphRow.tube i`: solid tori around its framed link, in the neighbourhood
  `Manifold3.YGraphRow.nbhd i`.
* `Manifold3.YGraphRow.not_simplyConnectedSpace`: surgery on some members of the row.
-/

open Set Metric Clasper
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.YGraphRow

/-! ### The translations -/

/-- The translation of the model space by `100 i` along the real axis. -/
def shift (i : ℕ) (p : ℝ × ℂ) : ℝ × ℂ := p + (0, ((100 * i : ℝ) : ℂ))

/-- The translation back. -/
def unshift (i : ℕ) (p : ℝ × ℂ) : ℝ × ℂ := p - (0, ((100 * i : ℝ) : ℂ))

/-- The translation back undoes the translation. -/
theorem unshift_shift (i : ℕ) (p : ℝ × ℂ) : unshift i (shift i p) = p := add_sub_cancel_right _ _

/-- The translation undoes the translation back. -/
theorem shift_unshift (i : ℕ) (p : ℝ × ℂ) : shift i (unshift i p) = p := sub_add_cancel _ _

/-- The translations back are continuous. -/
theorem continuous_unshift (i : ℕ) : Continuous (unshift i) := continuous_id.sub continuous_const

/-- The map of the model space into the 3-sphere after the translation. -/
def place (i : ℕ) : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := modelToSphere ∘ shift i

/-- It is smooth. -/
theorem contMDiff_place (i : ℕ) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (place i) :=
  contMDiff_modelToSphere.comp (contDiff_id.add contDiff_const).contMDiff

/-- It is injective. -/
theorem injective_place (i : ℕ) : Function.Injective (place i) :=
  injective_modelToSphere.comp (add_left_injective _)

/-- It preserves the orientations. -/
theorem preserves_place (i : ℕ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (place i) := fun x => by
  refine Manifold.Orientation.PreservesAt.comp (g := modelToSphere) (f := shift i)
    (preserves_modelToSphere _) (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_)
    (contMDiff_modelToSphere.mdifferentiableAt (by simp))
    (differentiableAt_id.add_const _).mdifferentiableAt
  unfold shift
  rw [fderiv_add_const, fderiv_fun_id]
  simp [ContinuousLinearMap.det]

/-! ### The Y-graphs -/

/-- The charts of the Y-clasper with twisted leaves stay within distance `20` of the vertical
axis. -/
theorem norm_twistedYChart_le (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    ‖(twistedYChart c p).2‖ ≤ 20 := by
  have hdisk : ∀ q ∈ diskLeafDomain, ‖q.2‖ ≤ 7 := by
    rintro q (⟨-, h⟩ | ⟨-, h2, h3, h4⟩)
    · linarith
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [abs_of_pos h2]
      linarith
  have hrot : ∀ (k : Fin 3) (ζ : ℂ), ‖slotDir k * ζ‖ = ‖ζ‖ := fun k ζ => by
    rw [norm_mul, TorusY.norm_slotDir_eq_one, one_mul]
  rcases c with k | d | v
  · have hq := hdisk _ (leafTwist_mem (show p ∈ leafDomain from hp)).1.1
    show ‖slotDir k * (stdFlip false (leafTwist p)).2‖ ≤ 20
    rw [hrot]
    show ‖(26 / 5 : ℂ) - (leafTwist p).2‖ ≤ 20
    refine (norm_sub_le _ _).trans ?_
    norm_num
    linarith
  · exact d.elim0
  · show ‖p.2‖ ≤ 20
    rcases (show p ∈ nodeDomain from hp) with ⟨-, h⟩ | h
    · linarith
    · obtain ⟨k, q, hq, rfl⟩ := mem_iUnion.1 h
      show ‖slotDir k * q.2‖ ≤ 20
      rw [hrot]
      linarith [hdisk q (Or.inr hq)]

/-- The member of the row with index `i`: the translate of the Y-clasper with twisted leaves by
`100 i` along the real axis. -/
def graph (i : ℕ) : GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ({ numLeaves := 3
     numDiskLeaves := 0
     numNodes := 1
     numEdges := 3
     leaf := fun k => flatYChart (Sum.inl k) '' (leafTwist '' stdAnnulus)
     diskLeaf := fun d => d.elim0
     node := fun _ => stdDisc
     edge := fun k => slotRot k '' stdBand
     exists_atlas' := ⟨flatYEnds, fun _ => false, twistedYChart, isAtlas_twistedYChart⟩ } :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))).map (Manifold.sphereOrientation 3) ∅ (place i)
    (contMDiff_place i) (injective_place i) (preserves_place i)
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)

/-- The atlas of the member with index `i`. -/
theorem isAtlas_graph (i : ℕ) :
    IsAtlas (Manifold.sphereOrientation 3) (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (graph i).leaf (graph i).diskLeaf (graph i).node (graph i).edge flatYEnds (fun _ => false)
      (fun c => place i ∘ twistedYChart c) :=
  isAtlas_twistedYChart.map (contMDiff_place i) (injective_place i) (preserves_place i)
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)

/-- The members are Y-graphs. -/
theorem isYGraph_graph (i : ℕ) : (graph i).IsYGraph := by
  have hc : ∀ c, IsJoined flatYEnds (Sum.inr (Sum.inr 0)) c := by decide
  refine ⟨rfl, rfl, rfl, ⟨place i (0, 0), Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), (0, 0),
    show ((0 : ℝ), (0 : ℂ)) ∈ stdDisc from ⟨rfl, by norm_num, fun k => by simp⟩, rfl⟩))⟩, ?_⟩
  exact (isAtlas_graph i).isPreconnected_carrier _ fun c => Relation.ReflTransGen.single (hc c)

/-- The neighbourhood of the member with index `i`. -/
def nbhd (i : ℕ) : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⋃ c, (place i ∘ twistedYChart c) '' chartDomain c

/-- The solid tori around the framed link of the member with index `i`. -/
def tube (i : ℕ) (y : Fin 3 × Bool) : ℝ × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  placeTube (fun c => place i ∘ twistedYChart c) discCompress (flatYEnds.symm y)

/-- They are solid tori around the framed link of the member. -/
theorem isSurgeryTube_graph (i : ℕ) : (graph i).IsSurgeryTube (nbhd i) (tube i) :=
  ⟨flatYEnds, fun _ => false, _, isAtlas_graph i, rfl, fun x t w hw =>
    (congrArg (fun z => placeTube (fun c => place i ∘ twistedYChart c) discCompress z (t, w))
      (flatYEnds.symm_apply_apply x)).trans
        (placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw)⟩

/-- They lie in the neighbourhood. -/
theorem tube_mem (i : ℕ) (y : Fin 3 × Bool) (p : ℝ × ℂ) : tube i y p ∈ nbhd i :=
  mem_iUnion.2 ⟨endConstituent (flatYEnds.symm y), _,
    slotRot_stdTube_discMap_mem isDiscCompression_discCompress _ p, rfl⟩

/-- A point within distance `20` of the vertical axis is moved by the translations to points with
different real parts. -/
theorem re_shift (i : ℕ) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 20) :
    100 * (i : ℝ) - 20 ≤ (shift i p).2.re ∧ (shift i p).2.re ≤ 100 * i + 20 := by
  have h := abs_le.1 ((Complex.abs_re_le_norm p.2).trans hp)
  have e : (shift i p).2.re = p.2.re + 100 * i := by simp [shift]
  rw [e]
  constructor <;> linarith

/-- The neighbourhoods of distinct members are disjoint. -/
theorem disjoint_nbhd {i j : ℕ} (h : i ≠ j) : Disjoint (nbhd i) (nbhd j) := by
  refine Set.disjoint_left.2 fun q hi hj => ?_
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hi
  obtain ⟨c', p', hp', he⟩ := mem_iUnion.1 hj
  have h1 := re_shift i (norm_twistedYChart_le c hp)
  have h2 := re_shift j (norm_twistedYChart_le c' hp')
  have he' : shift j (twistedYChart c' p') = shift i (twistedYChart c p) :=
    injective_modelToSphere he
  rw [he'] at h2
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
    linarith
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    linarith

/-! ### Surgery on some of the members -/

/-- Far from the vertical axis no wall is met. -/
theorem mem_patchSet_free {p : ℝ × ℂ} (hp : 20 ≤ ‖p.2‖) : p ∈ patchSet .free := by
  have hrot : ∀ k : Fin 3, ‖(slotRot (-k) p).2‖ = ‖p.2‖ := fun k => by
    show ‖slotDir (-k) * p.2‖ = _
    rw [norm_mul, TorusY.norm_slotDir_eq_one, one_mul]
  refine ⟨fun x hx => by simp [Patch.support] at hx, fun x _ hx => ?_, trivial⟩
  obtain ⟨k, b⟩ := x
  have h0 : (wallLevel (k, b) p).re = 0 := hx.1
  cases b
  · have h1 : ‖(slotRot (-k) p).2 - 1‖ - 2 = 0 := h0
    have h2 := norm_sub_norm_le (slotRot (-k) p).2 1
    rw [hrot, norm_one] at h2
    linarith
  · have h1 : ‖(26 / 5 : ℂ) - (slotRot (-k) p).2 - 1‖ - 2 = 0 := h0
    have h2 := norm_sub_norm_le (slotRot (-k) p).2 (21 / 5)
    rw [hrot, norm_sub_rev,
      show (21 / 5 : ℂ) - (slotRot (-k) p).2 = 26 / 5 - (slotRot (-k) p).2 - 1 by ring,
      show ‖(21 / 5 : ℂ)‖ = 21 / 5 by norm_num] at h2
    linarith

/-- A cocycle which on each region is the increment of the function of the region is trivial on
the curves which meet no wall. -/
theorem segOn_eq_one_of_free {Ψ : ∀ a b : ℝ × ℂ, Path a b → Equiv.Perm (Fin 5)}
    (hP : ∀ i {a b : ℝ × ℂ} (γ : Path a b), (∀ t, γ t ∈ patchSet i) →
      Ψ _ _ γ = (patchValue i a)⁻¹ * patchValue i b) {F : ℝ → ℝ × ℂ}
    (hF : ∀ s, F s ∈ patchSet .free) (a b : ℝ) : VanKampen.segOn Ψ F a b = 1 := by
  by_cases h : ContinuousOn F (uIcc a b)
  · exact (VanKampen.segOn_eq_increment (hP .free) h fun s _ => hF s).trans (inv_mul_cancel _)
  · exact dif_neg h

/-- The value on a segment of the pull-back of a function on the paths along a translation. -/
theorem segOn_unshift {G : Type*} [Group G] (Ψ : ∀ a b : ℝ × ℂ, Path a b → G) (i : ℕ)
    {F : ℝ → ℝ × ℂ} {a b : ℝ} (h : ContinuousOn F (uIcc a b)) :
    VanKampen.segOn (fun _ _ p => Ψ _ _ (p.map (continuous_unshift i))) F a b =
      VanKampen.segOn Ψ (fun s => unshift i (F s)) a b := by
  have h' : ContinuousOn (fun s => unshift i (F s)) (uIcc a b) :=
    (continuous_unshift i).comp_continuousOn h
  rw [VanKampen.segOn_eq _ h, VanKampen.segOn_eq Ψ h']
  rfl

/-- **Surgery on some members of the row.**  Let `f i` be the distinct indices of finitely many
members of the row, at least one.  No manifold obtained from the 3-sphere by surgery along the
solid tori of these members is simply connected. -/
theorem not_simplyConnectedSpace {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℕ}
    (hf : Function.Injective f) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hs : IsTubeSurgery (Manifold.sphereOrientation 3)
      (fun p : Σ _ : ι, Fin 3 × Bool => tube (f p.1) p.2) oN) : ¬ SimplyConnectedSpace N := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
  obtain ⟨c, e, L, T, hT, hs⟩ := hs
  obtain ⟨Ψ, hΨ, hP⟩ := exists_isCocycleOn_coreComplement
  obtain ⟨m, hm, hm01, hmE, hmre, hval⟩ := exists_leafMeridian hΨ hP 1
  -- the places of the components in the model space
  let v : Fin c → Fin 3 ⊕ Fin 0 ⊕ Fin 1 × Fin 3 := fun j => flatYEnds.symm (e j).2
  let χ : Fin c → ℝ × ℂ → ℝ × ℂ := fun j p =>
    twistedYChart (endConstituent (v j)) (slotRot (endSlot (v j)) p)
  have hχ : ∀ j t {w : ℂ}, ‖w‖ ≤ 2 → ‖(χ j (stdTube (t, w))).2‖ ≤ 20 := fun j t w hw =>
    norm_twistedYChart_le _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two (v j) t hw)
  let E : Set (ℝ × ℂ) := {p | ∀ j t, shift (f (e j).1) (χ j (stdTube (t, 0))) ≠ p}
  -- the complement of the cores lies in that of the cores of the first member
  have hE : E ⊆ unshift (f i₀) ⁻¹' {p | ∀ x, wallLevel x p ≠ 0} := by
    intro p hp x hx
    obtain ⟨u, t, hu⟩ := (exists_place_eq_iff _).2 ⟨x, hx⟩
    refine hp (e.symm ⟨i₀, flatYEnds u⟩) t ?_
    have h1 : v (e.symm ⟨i₀, flatYEnds u⟩) = u := by simp [v]
    have h2 : (e (e.symm ⟨i₀, flatYEnds u⟩)).1 = i₀ := by simp
    simp only [χ]
    rw [h1, h2, hu, shift_unshift]
  have hlt : ∀ i, i ≠ i₀ → (f i₀ : ℝ) + 1 ≤ f i := fun i hi => by
    exact_mod_cast lt_of_le_of_ne (hi₀ i) fun h => hi (hf h.symm)
  have hm' : Continuous fun s => shift (f i₀) (m s) := hm.add continuous_const
  refine not_simplyConnectedSpace_of_isCocycleOn (E := E)
    (fun j p => shift (f (e j).1) (χ j p)) (fun j t w hw => ?_) (fun p => Iff.rfl)
    ((hΨ.comap (continuous_unshift (f i₀))).mono hE) (fun j hj => ?_)
    hm' (by rw [hm01])
    (fun s j t h => ?_) ?_ hs
  · rw [hT j]
    exact placeTube_of_norm_le_one _ isDiscCompression_discCompress _ t hw
  · -- the parallels
    by_cases hc : ContinuousOn (fun s => shift (f (e j).1) (χ j (stdTube (s, 1)))) (uIcc 0 (2 * π))
    · rw [segOn_unshift Ψ _ hc]
      by_cases hi : (e j).1 = i₀
      · have hj' : ∀ s, ∀ x, wallLevel x (χ j (stdTube (s, 1))) ≠ 0 := fun s => by
          have h := hE (hj s)
          rwa [mem_preimage, hi, unshift_shift] at h
        simp only [hi, unshift_shift]
        simp only [χ, twistedYChart_place] at hj' ⊢
        generalize v j = u at hj' ⊢
        rcases u with k | d | ⟨i, k⟩
        · exact segOn_leafParallel hΨ hP k hj'
        · exact d.elim0
        · exact segOn_nodeParallel hΨ hP k hj'
      · refine segOn_eq_one_of_free hP (fun s => ?_) _ _
        refine mem_patchSet_free (le_trans ?_ (Complex.re_le_norm _))
        have h1 := (re_shift (f (e j).1) (hχ j s (w := 1) (by simp))).1
        have h2 := hlt _ hi
        have h3 : (unshift (f i₀) (shift (f (e j).1) (χ j (stdTube (s, 1))))).2.re =
            (shift (f (e j).1) (χ j (stdTube (s, 1)))).2.re - 100 * f i₀ := by simp [unshift]
        rw [h3]
        linarith
    · exact dif_neg hc
  · -- the meridian lies on the other side of the first member
    by_cases hi : (e j).1 = i₀
    · rw [hi] at h
      obtain ⟨x, hx⟩ := (exists_place_eq_iff (m s)).1
        ⟨v j, t, (add_left_injective _ h : χ j (stdTube (t, 0)) = m s)⟩
      exact hmE s x hx
    · have h1 := (re_shift (f (e j).1) (hχ j t (w := 0) (by simp))).1
      have h2 := hlt _ hi
      have h3 := hmre (by decide) s
      have h4 : (shift (f i₀) (m s)).2.re = (m s).2.re + 100 * f i₀ := by simp [shift]
      rw [h, h4] at h1
      linarith
  · rw [segOn_unshift Ψ _ hm'.continuousOn]
    simpa only [unshift_shift] using hval

end Manifold3.YGraphRow
