/-
A level of genus two off a curve, unrolled along the circle of a disc.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.CurvesTransitive
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.GenusTwoCuff
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.GenusTwoFilling
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair

/-!
# The chart of a level off a curve

On a surface `L` of genus two the circle of a side disc that does not separate `L` and a curve
off the disc that does not shrink in the manifold do not separate `L` together: filled by the
disc the curve would shrink. By change of coordinates they are two curves of the standard
surface, so `L` off the curve is the torus less two points, unrolled, with the circle of the disc
as the level lines, and the discs round two adjacent holes as the sides of a band round the
curve.

## Main results

* `Manifold3.SeifertIsotopy.isConnected_compl_union_of_isSideDisc`
* `Manifold3.SeifertIsotopy.exists_unrolledPosition`
-/

open Set Function Topology
open Surface Surface.GenusTwo

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The holes of the cut data are the centres of the squares. -/
theorem holes_cutData : cutData.holes = squareCentres := by
  ext z
  constructor
  · rintro ⟨v, -, rfl | rfl⟩
    · exact ⟨v.1, v.2, by simp [squareCentre, cutData]⟩
    · exact ⟨v.1 + 1, v.2, by simp [squareCentre, cutData, add_comm]⟩
  · rintro ⟨k, n, rfl⟩
    rcases Int.even_or_odd k with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨(l + l, n), ⟨⟨l, by simp; ring⟩, trivial⟩,
        Or.inl (by simp [squareCentre, cutData])⟩
    · exact ⟨(2 * l, n), ⟨⟨l, by simp [mul_comm]⟩, trivial⟩,
        Or.inr (by simp [squareCentre, cutData, add_comm])⟩

/-- The periods of the cut data. -/
theorem mem_lattice_cutData_iff {z w : ℝ × ℝ} :
    (∃ v ∈ cutData.lattice, w = z + ((v.1 : ℝ), (v.2 : ℝ))) ↔
      ∃ i j : ℤ, w = z + (2 * (i : ℝ), (j : ℝ)) := by
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨i, hi⟩, -⟩, rfl⟩
    refine ⟨i, b, ?_⟩
    simp only [smul_eq_mul] at hi
    rw [← hi]
    push_cast
    ring_nf
  · rintro ⟨i, j, rfl⟩
    exact ⟨(2 * i, j), ⟨⟨i, by simp [mul_comm]⟩, trivial⟩, by push_cast; rfl⟩

/-- The standard surface is of its type. -/
theorem isOfType_standard_two : IsOfType (standard 2) 2 0 0 :=
  isOfType_of_homeomorph_standard (Homeomorph.refl _)

/-- The left section is a simple closed curve. -/
theorem isSimpleClosedCurve_leftSlice : IsSimpleClosedCurve (axisSection (-1) (-2 / 3)) := by
  have h := isSimpleClosedCurve_axisSection (m := -5 / 6) (h := 1 / 6) (by norm_num)
    (R := fun x => (1 - x) * (2 / 3 - x) * (1 / 3 - x) * (-(x + 1 / 3))) (by fun_prop)
    (fun x h1 h2 => by
      have : 0 < 1 - x := by linarith
      have : 0 < 2 / 3 - x := by linarith
      have : 0 < 1 / 3 - x := by linarith
      have : 0 < -(x + 1 / 3) := by linarith
      positivity)
    (fun x => by simp only [prof]; ring)
  norm_num at h ⊢
  exact h

/-- The circle of the right hole does not separate. -/
theorem isConnected_compl_rightHole : IsConnected (range (holeLoop 2 1))ᶜ := by
  refine isConnected_compl_of_subset_axis_or_holes
    (isCompact_range (holeLoop 2 1).continuous).isClosed (fun p h _ => ?_) (q₀ := outerLoop 1)
    ?_ fun h => ?_
  · have := ((mem_range_holeLoop_iff 1 p).1 h).2
    rw [Surface.GenusTwo.holeCentre_one] at this
    exact Or.inr this
  · show (outerParam 1) 1 = 0
    simp [outerParam]
  · have := ((mem_range_holeLoop_iff 1 _).1 h).2
    rw [Surface.GenusTwo.holeCentre_one] at this
    norm_num [outerLoop, outerParam] at this

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L m γ : Set M}

/-- A curve off a non-separating side disc that does not shrink in the manifold does not
separate the level with the circle of the disc. -/
theorem isConnected_compl_union_of_isSideDisc (hL : IsOfType L 2 0 0)
    (hm : IsEssentialDiscRel L m) (hmc : IsPreconnected (L \ m)) (hd : Disjoint m γ)
    (hsub : γ ⊆ L) (hγ : ∃ g : C(Circle, M), Injective g ∧ range g = γ ∧ ¬ g.Nullhomotopic) :
    IsSimpleClosedCurve (Subtype.val ⁻¹' m : Set L) ∧
      IsSimpleClosedCurve (Subtype.val ⁻¹' γ : Set L) ∧
      IsConnected (Subtype.val ⁻¹' m ∪ Subtype.val ⁻¹' γ : Set L)ᶜ := by
  obtain ⟨g, hg, rfl, hess⟩ := hγ
  obtain ⟨d, hd', rfl, hdL⟩ := hm.1
  set a := boundaryLoop d hd'.continuous hdL
  have haE : IsEmbedding a := isEmbedding_boundaryLoop hd' hdL
  have har : range a = Subtype.val ⁻¹' range d := range_boundaryLoop d hd'.continuous hdL
  let c : C(Circle, L) := ⟨fun z => ⟨g z, hsub (mem_range_self z)⟩, by fun_prop⟩
  have hc : Injective c := fun z w h => hg (congrArg Subtype.val h)
  have hcE : IsEmbedding c :=
    IsEmbedding.of_comp c.continuous continuous_subtype_val
      ((g.continuous.isClosedEmbedding hg).isEmbedding)
  have hcr : range c = Subtype.val ⁻¹' range g := by
    ext x
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  refine ⟨⟨a, haE, har⟩, ⟨c, hcE, hcr⟩, ?_⟩
  rw [← har, ← hcr]
  have hac : IsConnected (range a)ᶜ := by
    refine ⟨⟨c 1, fun h => disjoint_left.1 hd (har ▸ h : c 1 ∈ Subtype.val ⁻¹' range d)
      (mem_range_self 1)⟩, ?_⟩
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rw [har, ← preimage_compl, Subtype.image_preimage_coe, ← sdiff_eq]
    exact hmc
  obtain ⟨h, hh⟩ := hL.exists_homeomorph_image_eq_of_cutCurves isOfType_standard_two
    (a := fun _ : Fin 1 => range a) (b := fun _ : Fin 1 => range (holeLoop 2 1))
    (fun _ => ⟨a, haE, rfl⟩) Subsingleton.pairwise (by rwa [iUnion_const])
    (fun _ => isSimpleClosedCurve_range_holeLoop 1) Subsingleton.pairwise
    (by rw [iUnion_const]; exact isConnected_compl_rightHole)
  have hh : h '' range a = range (holeLoop 2 1) := hh 0
  let f : C(standard 2, M) := ⟨fun y => (h.symm y : L).1, by fun_prop⟩
  have hfill : (f.comp (holeLoop 2 1)).Nullhomotopic := by
    refine Circle.nullhomotopic_of_range_eq (hd'.comp Circle.isEmbedding_toClosedBall)
      (IsEmbedding.subtypeVal.comp
        (h.symm.isEmbedding.comp (isEmbedding_holeLoop 2 1))) ?_
      (Circle.nullhomotopic_of_extends_closedBall ⟨d, hd'.continuous⟩)
    have e : range (h.symm ∘ holeLoop 2 1) = range a := by
      rw [range_comp, ← hh, ← image_comp, h.symm_comp_self, image_id]
    show range (fun z => (a z : M)) = range (Subtype.val ∘ h.symm ∘ holeLoop 2 1)
    rw [range_comp Subtype.val (h.symm ∘ holeLoop 2 1), e, ← range_comp]
    rfl
  have hd₂ : Disjoint (range (h ∘ c)) (range (holeLoop 2 1)) := by
    rw [range_comp, ← hh, disjoint_image_iff h.injective, har, hcr]
    exact hd.symm.preimage _
  have hess₂ : ¬ (f.comp ((h : C(L, standard 2)).comp c)).Nullhomotopic := by
    convert hess using 2
    ext z
    show (h.symm (h (c z)) : L).1 = g z
    rw [h.symm_apply_apply]
    rfl
  have := isConnected_compl_union_holeLoop f hfill ((h : C(L, standard 2)).comp c)
    (h.injective.comp hc) hd₂ hess₂
  rw [show range ((h : C(L, standard 2)).comp c) = h '' range c from range_comp h c, ← hh,
    ← image_union, ← h.image_compl, union_comm] at this
  exact h.isConnected_image.1 this

/-- **A level off a curve, unrolled along the circle of a disc, with the cuff of the curve.** -/
theorem exists_unrolledPosition (hL : IsOfType L 2 0 0) (hm : IsEssentialDiscRel L m)
    (hmc : IsPreconnected (L \ m)) (hd : Disjoint m γ) (hsub : γ ⊆ L)
    (hγ : ∃ g : C(Circle, M), Injective g ∧ range g = γ ∧ ¬ g.Nullhomotopic) :
    ∃ Ψ b, UnrolledPosition L (L \ γ) (m ∩ L) cutData Ψ ∧ IsCuffBand L γ cutData Ψ b := by
  obtain ⟨ha, hc, hconn⟩ := isConnected_compl_union_of_isSideDisc hL hm hmc hd hsub hγ
  obtain ⟨hd₀, hconn₀⟩ := isConnected_compl_cutCurves
  obtain ⟨k, hk⟩ := hL.exists_homeomorph_image_eq_of_cutCurves isOfType_standard_two
    (a := ![Subtype.val ⁻¹' m, Subtype.val ⁻¹' γ])
    (b := ![axisSection (-1) (-2 / 3), range (holeLoop 2 1)])
    (Fin.forall_fin_two.2 ⟨ha, hc⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hd.preimage _ | exact hd.symm.preimage _)
    (by
      rw [show (⋃ i, ![(Subtype.val ⁻¹' m : Set L), Subtype.val ⁻¹' γ] i) =
        Subtype.val ⁻¹' m ∪ Subtype.val ⁻¹' γ by ext; simp]
      exact hconn)
    (Fin.forall_fin_two.2 ⟨isSimpleClosedCurve_leftSlice, isSimpleClosedCurve_range_holeLoop 1⟩)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | exact hd₀ | exact hd₀.symm)
    (by
      rw [show (⋃ i, ![axisSection (-1) (-2 / 3), range (holeLoop 2 1)] i) =
        axisSection (-1) (-2 / 3) ∪ range (holeLoop 2 1) by ext; simp]
      exact hconn₀)
  have hkm : k '' (Subtype.val ⁻¹' m) = axisSection (-1) (-2 / 3) := hk 0
  have hkγ : k '' (Subtype.val ⁻¹' γ) = range (holeLoop 2 1) := hk 1
  obtain ⟨Φ, b, ⟨hcont, himg, heq, hopen, hcomp, hlev⟩, hbc, hbi, hbo, hbm, hbp, hbn⟩ :=
    exists_cuffed_unroll_standard
  have himage : ∀ (X : Type) (φ : X → standard 2) (U : Set X), IsOpen (φ '' U) →
      ∃ O, IsOpen O ∧ (fun z => (k.symm (φ z) : L).1) '' U = O ∩ L := by
    intro X φ U hφ
    obtain ⟨O, hO, hOe⟩ := k.symm.isOpenMap _ hφ
    refine ⟨O, hO, ?_⟩
    rw [← image_image (fun x : L => x.1) (fun z => k.symm (φ z)), ← image_image k.symm φ, ← hOe,
      Subtype.image_preimage_coe, inter_comm]
  refine ⟨fun z => (k.symm (Φ z) : L).1, fun p => (k.symm (b p) : L).1,
    ⟨?_, ?_, ?_, fun z w hz hw => ?_, fun U hU hUo => ?_, fun r hr => ?_, fun z hz => ?_⟩,
    ⟨?_, fun p hp q hq h => hbi hp hq (k.symm.injective (Subtype.ext h)),
      fun U hU hUo => himage _ b U (hbo U hU hUo), ?_, fun u s hs => ?_,
      ⟨-1, Or.inr rfl, fun u s hs => ?_⟩⟩⟩
  · rintro ⟨⟨i, hi⟩, -⟩
    simp [cutData] at hi
    omega
  · rw [holes_cutData]
    exact continuous_subtype_val.comp_continuousOn (k.symm.continuous.comp_continuousOn hcont)
  · rw [holes_cutData, ← image_image (fun y => (k.symm y : L).1) Φ, himg, ← hkγ, ← k.image_compl,
      image_image]
    simp only [Homeomorph.symm_apply_apply]
    rw [← preimage_compl, Subtype.image_preimage_coe, sdiff_eq]
  · rw [holes_cutData] at hz hw
    rw [mem_lattice_cutData_iff, ← heq z w hz hw, Subtype.val_inj, k.symm.injective.eq_iff]
  · rw [holes_cutData] at hU
    exact himage _ Φ U (hopen U hU hUo)
  · rw [holes_cutData, ← image_image (fun y => (k.symm y : L).1) Φ]
    exact (hcomp r hr).image (continuous_subtype_val.comp k.symm.continuous)
  · rw [holes_cutData] at hz
    rw [← hlev z hz, ← hkm, k.image_eq_preimage_symm]
    exact ⟨fun h => h.1, fun h => ⟨h, (k.symm (Φ z)).2⟩⟩
  · exact continuous_subtype_val.comp_continuousOn (k.symm.continuous.comp_continuousOn hbc)
  · show range ((fun y => (k.symm y : L).1) ∘ fun u => b (u, 0)) = γ
    rw [range_comp, hbm, ← hkγ, image_image]
    simp only [Homeomorph.symm_apply_apply]
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  · rw [hbp u s hs]
    simp [squareCentre, cutData]
  · rw [hbn u s hs]
    simp [squareCentre, cutData]
    norm_num

end Manifold3.SeifertIsotopy

end
