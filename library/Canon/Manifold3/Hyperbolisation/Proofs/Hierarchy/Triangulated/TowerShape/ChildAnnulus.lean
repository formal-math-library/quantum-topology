/-
Annuli of the cusp part cut along a normal surface.
-/
import Canon.Lemmas.Jordan.PeriodicLines
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Topology.CircleBundle
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.AnnulusArcs
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.AnnulusCircles
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.TowerShape.ChildPieces

/-!
# Annuli after a cut

In an annulus of the cusp part a circle of the rim goes round the hole, as it is not null-homotopic,
and an arc runs from rim to rim, as its lift to the strip does.  An arc meets every such circle, so
the annulus is cut into annuli or into rectangles.

## Main results

* `Manifold3.Hyperbolisation.zero_mem_inside_of_not_nullhomotopic`: essential loops go round.
* `Manifold3.Hyperbolisation.IsRimToRim.not_disjoint`: arcs meet circles round the hole.
* `Manifold3.Hyperbolisation.isChildShape_annulus`
-/

noncomputable section

open Set Metric Function Topology Filter Geometry Geometry.SimplicialComplex TopManifold Canon
open Jordan (inside outside)
open scoped unitInterval

namespace Manifold3.Hyperbolisation

/-- **An essential loop of the round annulus goes round the hole.** -/
theorem zero_mem_inside_of_not_nullhomotopic {g : C(Circle, roundAnnulus)}
    (hg : ¬ g.Nullhomotopic) : (0 : ℂ) ∈ inside (range fun u => (g u : ℂ)) := by
  set K := range fun u => (g u : ℂ)
  have hn : ∀ u, 1 ≤ ‖(g u : ℂ)‖ ∧ ‖(g u : ℂ)‖ ≤ 2 := fun u => mem_roundAnnulus.1 (g u).2
  have h0 : (0 : ℂ) ∉ K := by
    rintro ⟨u, hu⟩
    have := (hn u).1
    rw [show (g u : ℂ) = 0 from hu, norm_zero] at this
    linarith
  refine (Jordan.mem_inside_or_mem_outside h0).resolve_right fun hout => hg ?_
  obtain ⟨ℓ, hℓ, hexp⟩ := Jordan.hasLogOn_id_of_zero_mem_outside
    (isCompact_range (continuous_subtype_val.comp g.continuous)) hout
  have hℓg : Continuous fun u => ℓ (g u : ℂ) :=
    hℓ.comp_continuous (continuous_subtype_val.comp g.continuous) fun u => mem_range_self u
  let r : I × Circle → ℝ := fun v =>
    max 1 (min 2 (Real.exp ((1 - (v.1 : ℝ)) * (ℓ (g v.2 : ℂ)).re)))
  let θ : I × Circle → Circle := fun v => Circle.exp ((1 - (v.1 : ℝ)) * (ℓ (g v.2 : ℂ)).im)
  have hr : ∀ v, 1 ≤ r v ∧ r v ≤ 2 := fun v =>
    ⟨le_max_left _ _, max_le one_le_two (min_le_left _ _)⟩
  have hval : ∀ v, (r v : ℂ) * θ v ∈ roundAnnulus := fun v => by
    rw [mem_roundAnnulus, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (zero_le_one.trans (hr v).1)]
    exact hr v
  have hcl : Continuous fun v : I × Circle => ℓ (g v.2 : ℂ) := hℓg.comp continuous_snd
  have hs : Continuous fun v : I × Circle => 1 - (v.1 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_fst)
  have hrc : Continuous r := continuous_const.max (continuous_const.min
    (Real.continuous_exp.comp (hs.mul (Complex.continuous_re.comp hcl))))
  have hθc : Continuous θ := Circle.exp.continuous.comp (hs.mul (Complex.continuous_im.comp hcl))
  refine ⟨⟨1, mem_roundAnnulus.2 (by simp)⟩, ⟨{
    toFun := fun v => ⟨(r v : ℂ) * θ v, hval v⟩
    continuous_toFun := Continuous.subtype_mk ((Complex.continuous_ofReal.comp hrc).mul
      (continuous_subtype_val.comp hθc)) _
    map_zero_left := fun u => Subtype.ext ?_
    map_one_left := fun u => Subtype.ext ?_ }⟩⟩
  · have he : (g u : ℂ) = Complex.exp (ℓ (g u : ℂ)) := hexp _ (mem_range_self u)
    have hre : Real.exp (ℓ (g u : ℂ)).re = ‖(g u : ℂ)‖ := by rw [← Complex.norm_exp, ← he]
    show (r (0, u) : ℂ) * θ (0, u) = g u
    conv_rhs => rw [he, ← Complex.re_add_im (ℓ (g u : ℂ)), Complex.exp_add, ← Complex.ofReal_exp]
    simp [r, θ, hre, min_eq_right (hn u).2, max_eq_right (hn u).1, Circle.coe_exp]
  · show (r (1, u) : ℂ) * θ (1, u) = 1
    simp [r, θ]

/-- The standard annulus with its radius as second coordinate. -/
private theorem exists_round_coordinates :
    ∃ η : Circle × Icc (-1 : ℝ) 1 ≃ₜ roundAnnulus, ∀ z,
      (η z : ℂ) = (((z.2 : ℝ) + 3) / 2 : ℝ) * (z.1 : ℂ) ∧ ‖(η z : ℂ)‖ = ((z.2 : ℝ) + 3) / 2 := by
  have hpos : ∀ z : Circle × Icc (-1 : ℝ) 1, 0 < ((z.2 : ℝ) + 3) / 2 := fun z => by
    linarith [z.2.2.1]
  have hn : ∀ z : Circle × Icc (-1 : ℝ) 1,
      ‖((((z.2 : ℝ) + 3) / 2 : ℝ) : ℂ) * (z.1 : ℂ)‖ = ((z.2 : ℝ) + 3) / 2 := fun z => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hpos z)]
  let g : Circle × Icc (-1 : ℝ) 1 → roundAnnulus := fun z =>
    ⟨((((z.2 : ℝ) + 3) / 2 : ℝ) : ℂ) * (z.1 : ℂ), mem_roundAnnulus.2
      ⟨by rw [hn]; linarith [z.2.2.1], by rw [hn]; linarith [z.2.2.2]⟩⟩
  have hbij : Bijective g := by
    refine ⟨fun z w h => ?_, fun v => ?_⟩
    · have h' : ((((z.2 : ℝ) + 3) / 2 : ℝ) : ℂ) * (z.1 : ℂ) =
          ((((w.2 : ℝ) + 3) / 2 : ℝ) : ℂ) * (w.1 : ℂ) := congrArg Subtype.val h
      have ht : ((z.2 : ℝ) + 3) / 2 = ((w.2 : ℝ) + 3) / 2 := by rw [← hn z, ← hn w, h']
      rw [ht] at h'
      exact Prod.ext (Circle.ext (mul_left_cancel₀ (by exact_mod_cast (hpos w).ne') h'))
        (Subtype.ext (by linarith))
    · obtain ⟨h1, h2⟩ := mem_roundAnnulus.1 v.2
      have hv : ‖(v : ℂ)‖ ≠ 0 := by linarith
      refine ⟨(⟨(‖(v : ℂ)‖⁻¹ : ℝ) * v, mem_sphere_zero_iff_norm.2 (by
        rw [norm_mul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hv])⟩,
        ⟨2 * ‖(v : ℂ)‖ - 3, by linarith, by linarith⟩), Subtype.ext ?_⟩
      show (((2 * ‖(v : ℂ)‖ - 3 + 3) / 2 : ℝ) : ℂ) * ((‖(v : ℂ)‖⁻¹ : ℝ) * v) = v
      rw [show (2 * ‖(v : ℂ)‖ - 3 + 3) / 2 = ‖(v : ℂ)‖ by ring, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hv, Complex.ofReal_one, one_mul]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) (by
    show Continuous g
    fun_prop), fun z => ⟨rfl, hn z⟩⟩

/-- **An arc from rim to rim meets a circle round the hole.** -/
theorem IsRimToRim.not_disjoint {c : C(I, roundAnnulus)} (hc : IsRimToRim c)
    {γ : C(Circle, roundAnnulus)} (hin : ∀ u, 1 < ‖(γ u : ℂ)‖ ∧ ‖(γ u : ℂ)‖ < 2)
    (h0 : (0 : ℂ) ∈ inside (range fun u => (γ u : ℂ))) : ¬ Disjoint (range c) (range γ) := by
  intro hd
  set K := range fun u => (γ u : ℂ)
  set J := range fun t => (c t : ℂ)
  have hJK : Disjoint J K := disjoint_left.2 fun z ⟨t, ht⟩ ⟨u, hu⟩ =>
    disjoint_left.1 hd (mem_range_self t) ⟨u, Subtype.ext (hu.trans ht.symm)⟩
  have hin0 : (c 0 : ℂ) ∈ inside K := by
    have hball : Disjoint (closedBall (0 : ℂ) 1) K := disjoint_left.2 fun z hz ⟨u, hu⟩ => by
      rw [mem_closedBall_zero_iff, ← hu] at hz
      exact absurd hz (not_le.2 (hin u).1)
    rcases Jordan.subset_inside_or_subset_outside (convex_closedBall 0 1).isPreconnected hball
      with h | h
    · exact h (mem_closedBall_zero_iff.2 hc.inner_end.le)
    · exact absurd (h (mem_closedBall_self zero_le_one))
        (disjoint_left.1 (Jordan.disjoint_inside_outside K) h0)
  have hout1 : (c 1 : ℂ) ∈ outside K := by
    refine Jordan.mem_outside_of_norm_le (disjoint_left.1 hJK (mem_range_self 1)) (fun h => ?_) ?_
    · have := hc.outer_end
      rw [show (c 1 : ℂ) = 0 from h, norm_zero] at this
      norm_num at this
    · rintro _ ⟨u, rfl⟩
      exact (hin u).2.le.trans hc.outer_end.ge
  rcases Jordan.subset_inside_or_subset_outside
    (isPreconnected_range (continuous_subtype_val.comp c.continuous)) hJK with h | h
  · exact disjoint_left.1 (Jordan.disjoint_inside_outside K) (h (mem_range_self 1)) hout1
  · exact disjoint_left.1 (Jordan.disjoint_inside_outside K) hin0 (h (mem_range_self 0))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A S C L P H : Set E}
  {A' : Set (E × ℝ)}

/-- **An annulus is cut into annuli or rectangles.** -/
theorem isChildShape_annulus (hl : IsTowerLevel A C L P) (hconn : IsConnected A)
    (hband : IsPolyhedralBand A S H) (h : IsBandCut A S A') (hn : IsNormalCut A C L S)
    (hfin : (L ∩ S).Finite) {W : Type} [TopologicalSpace W] {p : W → A}
    (hW : Canon.IsUniversalCover p) {y : E × ℝ} (hy : y ∈ A' ∩ Prod.fst ⁻¹' C)
    (φ : Circle × Icc (-1 : ℝ) 1 ≃ₜ connectedComponentIn C y.1)
    (hφ : ∀ z, ((φ z : E) ∈ L ↔ |(z.2 : ℝ)| = 1) ∧
      ((φ z : E) ∈ outerBoundary A C ↔ |(z.2 : ℝ)| = 1)) :
    IsChildShape A' C L S y := by
  revert φ
  set K := connectedComponentIn C y.1
  intro φ hφ
  have hKC : K ⊆ C := connectedComponentIn_subset C y.1
  have hKA : K ⊆ A := (hKC.trans hl.cusp_subset).trans (setBoundary_subset A)
  have hSA : S ⊆ A := h.surface_subset
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace (nonempty_Icc.2 (by norm_num))
  have : LocallyPathConnectedSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyConnectedSpace Circle :=
    have := Circle.locallyPathConnectedSpace
    inferInstance
  obtain ⟨η, hη⟩ := exists_round_coordinates
  have hηside : ∀ z, (‖(η z : ℂ)‖ = 1 ∨ ‖(η z : ℂ)‖ = 2) ↔ |(z.2 : ℝ)| = 1 := fun z => by
    rw [(hη z).2, abs_eq zero_le_one]
    exact ⟨fun h => h.elim (fun h => Or.inr (by linarith)) fun h => Or.inl (by linarith),
      fun h => h.elim (fun h => Or.inr (by linarith)) fun h => Or.inl (by linarith)⟩
  let ψ : roundAnnulus ≃ₜ K := η.symm.trans φ
  have hψ : ∀ r, ((ψ r : E) ∈ L ↔ ‖(r : ℂ)‖ = 1 ∨ ‖(r : ℂ)‖ = 2) ∧
      ((ψ r : E) ∈ outerBoundary A C ↔ ‖(r : ℂ)‖ = 1 ∨ ‖(r : ℂ)‖ = 2) := fun r => by
    obtain ⟨z, rfl⟩ := η.surjective r
    rw [show ψ (η z) = φ z from congrArg φ (η.symm_apply_apply z)]
    exact ⟨(hφ z).1.trans (hηside z).symm, (hφ z).2.trans (hηside z).symm⟩
  let J : C(roundAnnulus, A) :=
    ⟨fun r => ⟨ψ r, hKA (ψ r).2⟩, (continuous_subtype_val.comp ψ.continuous).subtype_mk _⟩
  have hJ : Injective J := fun r r' he =>
    ψ.injective (Subtype.ext (congrArg (Subtype.val : A → E) he))
  let ι := ↥(rimPieces C S K : Set (Set A))
  have : Finite ι := (finite_rimPieces hl hband hn hW hfin K).to_subtype
  -- each piece is an arc from rim to rim or a circle round the hole
  have hpiece : ∀ i : ι,
      (∃ d, IsRimToRim d ∧ range d = J ⁻¹' (i : Set A)) ∨
      ∃ γ : C(Circle, roundAnnulus), Injective γ ∧
        (∀ u, 1 < ‖(γ u : ℂ)‖ ∧ ‖(γ u : ℂ)‖ < 2) ∧
        (0 : ℂ) ∈ inside (range fun u => (γ u : ℂ)) ∧ ¬ γ.Nullhomotopic ∧
        range γ = J ⁻¹' (i : Set A) := by
    rintro ⟨Γ, hΓ⟩
    obtain ⟨z, hz, hzK, hΓz⟩ := id hΓ
    have hpull : ∀ {X : Type} [TopologicalSpace X] (c : C(X, A)),
        range c = connectedComponentIn (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C) z →
        ∃ d : C(X, roundAnnulus), J.comp d = c ∧ range d = J ⁻¹' Γ := by
      intro X _ c hcr
      have hmem : ∀ t, (c t : E) ∈ K := fun t => (rimPiece_subset hΓ (show c t ∈ Γ by
        rw [hΓz, ← hcr]
        exact mem_range_self t)).1
      let d : C(X, roundAnnulus) := ⟨fun t => ψ.symm ⟨c t, hmem t⟩, ψ.symm.continuous.comp
        ((continuous_subtype_val.comp c.continuous).subtype_mk _)⟩
      have hJd : ∀ t, J (d t) = c t := fun t =>
        Subtype.ext (show (ψ (ψ.symm ⟨c t, hmem t⟩) : E) = c t by rw [ψ.apply_symm_apply])
      refine ⟨d, ContinuousMap.ext hJd, ?_⟩
      ext m
      rw [mem_preimage, hΓz, ← hcr]
      exact ⟨fun ⟨t, ht⟩ => ⟨t, by rw [← ht, hJd]⟩,
        fun ⟨t, ht⟩ => ⟨t, hJ ((hJd t).trans ht)⟩⟩
    rcases rim_cases hl hband hn hW hz with ⟨c, hc, hcr, hcL, hclift⟩ | ⟨e, he, her, heL, hnull⟩
    swap
    · obtain ⟨γ, hγe, hγr⟩ := hpull e her
      have hγJ : ∀ u, (ψ (γ u) : E) = e u := fun u =>
        congrArg (Subtype.val : A → E) (DFunLike.congr_fun hγe u)
      have hγnull : ¬ γ.Nullhomotopic := fun h0 => hnull (hγe ▸ h0.comp_right J)
      refine Or.inr ⟨γ, fun u v huv => he.injective ?_, fun u => ?_,
        zero_mem_inside_of_not_nullhomotopic hγnull, hγnull, hγr⟩
      · rw [← hγe]
        exact congrArg J huv
      · have hside := mt (hψ (γ u)).1.2 (by rw [hγJ]; exact heL u)
        obtain ⟨h1, h2⟩ := mem_roundAnnulus.1 (γ u).2
        exact ⟨h1.lt_of_ne fun h => hside (Or.inl h.symm), h2.lt_of_ne fun h => hside (Or.inr h)⟩
    obtain ⟨d, hdc, hdr⟩ := hpull c hcr
    have hJd : ∀ t, J (d t) = c t := DFunLike.congr_fun hdc
    have hside : ∀ t, (‖(d t : ℂ)‖ = 1 ∨ ‖(d t : ℂ)‖ = 2) ↔ t = 0 ∨ t = 1 := fun t => by
      rw [← (hψ (d t)).1, ← hcL t]
      exact iff_of_eq (congrArg (fun r : A => (r : E) ∈ L) (hJd t))
    -- its lift to the strip has its ends on different edges
    have hne : (η.symm (d 0)).2 ≠ (η.symm (d 1)).2 := by
      intro heq
      let a : C(I, Circle) := ⟨fun t => (η.symm (d t)).1,
        continuous_fst.comp (η.symm.continuous.comp d.continuous)⟩
      obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (a 0)
      set θ := Circle.isCoveringMap_exp.liftPath a θ₀ hθ₀.symm
      have hθ : ∀ t, Circle.exp (θ t) = a t :=
        congrFun (Circle.isCoveringMap_exp.liftPath_lifts ..)
      let q : C(ℝ × Icc (-1 : ℝ) 1, roundAnnulus) :=
        ⟨fun v => η (Circle.exp v.1, v.2), η.continuous.comp (by fun_prop)⟩
      let d' : C(I, ℝ × Icc (-1 : ℝ) 1) := ⟨fun t => (θ t, (η.symm (d t)).2),
        θ.continuous.prodMk (continuous_snd.comp (η.symm.continuous.comp d.continuous))⟩
      refine false_of_lift hW (J.comp q) d' c (fun t => ?_) hclift
        (isPreconnected_univ.prod isPreconnected_singleton)
        (show d' 0 ∈ univ ×ˢ {(η.symm (d 0)).2} from ⟨trivial, rfl⟩) ⟨trivial, heq.symm⟩ ?_
      · rw [← hJd t]
        show J (η (Circle.exp (θ t), (η.symm (d t)).2)) = J (d t)
        rw [hθ]
        exact congrArg J (η.apply_symm_apply (d t))
      · rintro m ⟨-, hm⟩
        refine (hψ (q m)).1.2 ((hηside _).2 ?_)
        rw [show m.2 = (η.symm (d 0)).2 from hm, ← hηside, η.apply_symm_apply]
        exact (hside 0).2 (Or.inl rfl)
    have hn2 : ∀ t, ‖(d t : ℂ)‖ = (((η.symm (d t)).2 : ℝ) + 3) / 2 := fun t => by
      rw [← (hη _).2, η.apply_symm_apply]
    have hne' : ‖(d 0 : ℂ)‖ ≠ ‖(d 1 : ℂ)‖ := fun he => hne (Subtype.ext (by
      rw [hn2, hn2] at he
      linarith))
    have hdinj : Injective d := fun s t hst =>
      hc ((hJd s).symm.trans ((congrArg J hst).trans (hJd t)))
    left
    rcases (hside 0).2 (Or.inl rfl) with h0 | h0 <;>
      rcases (hside 1).2 (Or.inr rfl) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne'
    · exact ⟨d, ⟨hdinj, h0, h1, fun t ht => (hside t).1 ht⟩, hdr⟩
    · refine ⟨d.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩,
        ⟨hdinj.comp unitInterval.symm_bijective.injective, ?_, ?_, fun t ht => ?_⟩, ?_⟩
      · simpa using h1
      · simpa using h0
      · rcases (hside _).1 ht with h' | h'
        · exact Or.inr (by simpa using congrArg unitInterval.symm h')
        · exact Or.inl (by simpa using congrArg unitInterval.symm h')
      · rw [ContinuousMap.coe_comp]
        exact (unitInterval.symm_bijective.surjective.range_comp _).trans hdr
    · exact absurd (h0.trans h1.symm) hne'
  have hcover : ∀ r, (ψ r : E) ∈ S ↔ ∃ i : ι, J r ∈ (i : Set A) := fun r => by
    constructor
    · intro hr
      have hR : J r ∈ (Subtype.val ⁻¹' S ∩ Subtype.val ⁻¹' C : Set A) := ⟨hr, hKC (ψ r).2⟩
      exact ⟨⟨_, J r, hR, (ψ r).2, rfl⟩, mem_connectedComponentIn hR⟩
    · rintro ⟨i, hi⟩
      exact (rimPiece_subset i.2 hi).2.1
  have hdis : ∀ i j : ι, i ≠ j → Disjoint (J ⁻¹' (i : Set A)) (J ⁻¹' (j : Set A)) :=
    fun i j hij => (disjoint_rimPieces i.2 j.2 fun he => hij (Subtype.ext he)).preimage J
  have hnew : ∀ r, (ψ r : E) ∈ newSides C L S ↔ (ψ r : E) ∈ L ∨
      ∃ i : ι, J r ∈ (i : Set A) ∧ ∀ w ∈ (i : Set A), (w : E) ∉ L := fun r => by
    rw [show (ψ r : E) = (J r : E) from rfl, mem_newSides_iff hSA]
    refine or_congr Iff.rfl ⟨fun ⟨hR, hmiss⟩ => ?_, fun ⟨i, hi, hmiss⟩ => ?_⟩
    · exact ⟨⟨_, J r, hR, (ψ r).2, rfl⟩, mem_connectedComponentIn hR, hmiss⟩
    · obtain ⟨hK', hS', he⟩ := rimPiece_subset i.2 hi
      exact ⟨⟨hS', hKC hK'⟩, fun w hw => hmiss w (he.symm ▸ hw)⟩
  by_cases harc : ∃ (i : ι) (d : C(I, roundAnnulus)), IsRimToRim d ∧ range d = J ⁻¹' (i : Set A)
  · obtain ⟨i₀, d₀, hd₀, hd₀r⟩ := harc
    have hall : ∀ i : ι, ∃ d, IsRimToRim d ∧ range d = J ⁻¹' (i : Set A) := fun i => by
      refine (hpiece i).resolve_right ?_
      rintro ⟨γ, -, hin, h0, -, hγr⟩
      have hii : i₀ ≠ i := by
        rintro rfl
        obtain ⟨u, hu⟩ : d₀ 0 ∈ range γ := by
          rw [hγr, ← hd₀r]
          exact mem_range_self 0
        have := (hin u).1
        rw [hu, hd₀.inner_end] at this
        exact lt_irrefl _ this
      exact hd₀.not_disjoint hin h0 (by rw [hd₀r, hγr]; exact hdis i₀ i hii)
    choose d hd hdr using hall
    have : Nonempty ι := ⟨i₀⟩
    obtain ⟨n, g, hg, hmod⟩ := exists_spanning_arcs_model hd fun i j hij => by
      show Disjoint (range (d i)) (range (d j))
      rw [hdr, hdr]
      exact hdis i j hij
    have hU : ∀ r, (ψ r : E) ∈ S ↔ r ∈ ⋃ i, range (d i) := fun r => by
      simp only [hcover, mem_iUnion, hdr, mem_preimage]
    have hcut : IsCutMap (ψ ∘ g) (Subtype.val ⁻¹' S) := by
      refine IsCutMap.homeomorph_comp ψ ?_
      convert hg using 1
      exact Set.ext hU
    have hside : ∀ r, (ψ r : E) ∈ newSides C L S ↔ ‖(r : ℂ)‖ = 1 ∨ ‖(r : ℂ)‖ = 2 := fun r => by
      rw [hnew, ← (hψ r).1, or_iff_left]
      rintro ⟨i, -, hmiss⟩
      exact hmiss (J (d i 0)) ((hdr i).le (mem_range_self 0))
        ((hψ _).1.2 (Or.inl (hd i).inner_end))
    obtain ⟨⟨e, he⟩, hinj⟩ := exists_child_of_model hl hband h hn hW hconn (B := squareRim)
      (B₁ := {m : modelSquare | |(m.1 : ℝ)| = 1}) isThin_squareRim hy hcut
      (fun z => (hside _).trans (hmod z).1)
      (fun z => by
        rw [← (hmod z).2]
        exact ((or_congr (hU (g z)) (hψ (g z)).2).trans Or.comm).trans or_assoc)
      (fun k m => injective_of_subsingleton _)
    exact ⟨Or.inr (Or.inr ⟨e, he⟩), hinj⟩
  · have hall : ∀ i : ι, ∃ γ : C(Circle, roundAnnulus), Injective γ ∧
        (∀ u, 1 < ‖(γ u : ℂ)‖ ∧ ‖(γ u : ℂ)‖ < 2) ∧
        (0 : ℂ) ∈ inside (range fun u => (γ u : ℂ)) ∧ ¬ γ.Nullhomotopic ∧
        range γ = J ⁻¹' (i : Set A) :=
      fun i => (hpiece i).resolve_left fun ⟨d, hd⟩ => harc ⟨i, d, hd⟩
    choose γ hγi hγin hγ0 hγnull hγr using hall
    obtain ⟨n, g, hg, hrim, hedge⟩ := exists_circles_model hγi hγin hγ0 fun i j hij => by
      show Disjoint (range (γ i)) (range (γ j))
      rw [hγr, hγr]
      exact hdis i j hij
    have hU : ∀ r, (ψ r : E) ∈ S ↔ r ∈ ⋃ i, range (γ i) := fun r => by
      simp only [hcover, mem_iUnion, hγr, mem_preimage]
    have hcut : IsCutMap (ψ ∘ g) (Subtype.val ⁻¹' S) := by
      refine IsCutMap.homeomorph_comp ψ ?_
      convert hg using 1
      exact Set.ext hU
    have hside : ∀ r, (ψ r : E) ∈ newSides C L S ↔
        ‖(r : ℂ)‖ = 1 ∨ ‖(r : ℂ)‖ = 2 ∨ r ∈ ⋃ i, range (γ i) := fun r => by
      rw [hnew, (hψ r).1, or_assoc]
      refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
      simp only [mem_iUnion, hγr, mem_preimage]
      refine ⟨fun ⟨i, hi, _⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, hi, fun w hw hL => ?_⟩⟩
      obtain ⟨r', hr'⟩ := ψ.surjective ⟨w, (rimPiece_subset i.2 hw).1⟩
      have hwr : J r' = w := Subtype.ext (congrArg Subtype.val hr' : (ψ r' : E) = w)
      obtain ⟨u, hu⟩ : r' ∈ range (γ i) := by
        rw [hγr, mem_preimage, hwr]
        exact hw
      rcases (hψ r').1.1 ((congrArg Subtype.val hr' : (ψ r' : E) = w) ▸ hL) with h1 | h1
      · exact absurd (hu ▸ h1 : ‖(γ i u : ℂ)‖ = 1) (hγin i u).1.ne'
      · exact absurd (hu ▸ h1 : ‖(γ i u : ℂ)‖ = 2) (hγin i u).2.ne
    have hthin : IsThin {z : Circle × Icc (-1 : ℝ) 1 | |(z.2 : ℝ)| = 1} := by
      convert (isThin_empty (X := Circle)).prod isThin_Icc using 1
      ext z
      simp
    obtain ⟨⟨e, he⟩, hinj⟩ := exists_child_of_model hl hband h hn hW hconn hthin
      (B₁ := {z : Circle × Icc (-1 : ℝ) 1 | |(z.2 : ℝ)| = 1}) hy hcut
      (fun z => (hside _).trans (hrim z))
      (fun z => ((or_congr (hU (g z)) (hψ (g z)).2).trans (Or.comm.trans or_assoc)).trans (hrim z))
      (fun k m => by
        refine injective_map_annulus (Or.inr ⟨φ.symm⟩) _ (fun hnull => ?_) m
        have hback := hnull.comp_right (ψ.symm : C(K, roundAnnulus))
        rcases hedge k with hu | ⟨i, hu⟩
        · refine Circle.not_nullhomotopic_of_comp_eq_id _
            ⟨fun r => (η.symm r).1, continuous_fst.comp η.symm.continuous⟩ (fun u => ?_) hback
          show (η.symm (ψ.symm (ψ (g ⟨k, u, ⟨-1, _⟩⟩)))).1 = u
          rw [ψ.symm_apply_apply, show g ⟨k, u, ⟨-1, by norm_num⟩⟩ = η (u, ⟨-1, by norm_num⟩) from
            Subtype.ext (by rw [hu u, (hη _).1]; norm_num), η.symm_apply_apply]
        · refine hγnull i ?_
          convert hback using 1
          ext u : 1
          show γ i u = ψ.symm (ψ (g ⟨k, u, ⟨-1, _⟩⟩))
          rw [ψ.symm_apply_apply, hu])
    exact ⟨Or.inr (Or.inl ⟨e, he⟩), hinj⟩

end Manifold3.Hyperbolisation
