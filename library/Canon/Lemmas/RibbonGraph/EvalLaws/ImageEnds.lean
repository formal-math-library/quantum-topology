/-
The ends of the ribbons of the image of a diagram: attached ends and free ends.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFigure
import Canon.Lemmas.RibbonGraph.Centred

/-!
# The ends of the ribbons of the image of a diagram

Let `D` and `E` be ribbon diagrams and `Θ` a smooth map of space with
`E.figure = D.figure.map Θ`. The ribbons of `D`, moved by `Θ` and framed by the unit normal part
of the image of their framing (`RibbonGraphB.imageFrame`), end as the ribbons of a diagram must:

* `RibbonGraphB.Diagram.isLegAt_image`: an end attached to a base of a coupon of `D` is attached
  to the image of the coupon, with the framing on the front side;
* `RibbonGraphB.Diagram.isVerticalEnd_image`: a free end, at a point of the bottom or top framed
  by the first coordinate vector, is vertical near that point with constant framing, when `Θ`
  fixes the complement of the open cube. The map need not be the identity near the point: the
  image of the ribbon follows the vertical end of the ribbon of `E` at that point.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C} {D E : Diagram A B} {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A vector whose opposite, up to a sign, is a combination of two vectors is a combination of
them. -/
theorem eq_combination_of_neg_outward_smul {u p q : ℝ × ℝ × ℝ} {e : Bool} {x y : ℝ}
    (h : -outward e • u = x • p + y • q) :
    u = (-outward e * x) • p + (-outward e * y) • q := by
  have h' : u = (-outward e) • (-outward e • u) := by
    rw [smul_smul, neg_mul_neg, outward_mul_self, one_smul]
  rw [h', h, smul_add, smul_smul, smul_smul]

/-- **Attached ends of the image.** If the figure of `E` is the image of the figure of `D` under
the differentiable map `Θ`, a ribbon of `D` attached to a base of a coupon is carried by `Θ` to
a curve attached to the image of the coupon, for every framing that at the attached end is the
unit normal part of the image of the framing vector. -/
theorem isLegAt_image (hΘ : Differentiable ℝ Θ) (hfig : E.figure = D.figure.map Θ)
    {c : Fin D.graph.coupons} {top : Bool} {r : Fin D.graph.ribbons} {e : Bool} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1)
    (hleg : IsLegAt (D.strand r) (D.framing r) (D.plaque c) e top x) {F : ℝ → ℝ × ℝ × ℝ}
    (hF : F (level e) = imageFrame (deriv (fun s => Θ (D.strand r s)) (level e))
      (fderiv ℝ Θ (D.strand r (level e)) (D.framing r (level e))) 0) :
    IsLegAt (fun s => Θ (D.strand r s)) F (fun q => Θ (D.plaque c q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, -⟩ := hleg
  have hγd : DifferentiableAt ℝ (D.strand r) (level e) :=
    ((D.strand_contDiff r).differentiable (by simp)).differentiableAt
  have hκd : DifferentiableAt ℝ (D.plaque c) (x, level top) :=
    ((D.plaque_contDiff c).differentiable (by simp)).differentiableAt
  have hq : (x, level top) ∈ unitSquare := mem_unitSquare_level hx top
  -- the velocity of the image at the end
  have hv : -outward e • deriv (fun s => Θ (D.strand r s)) (level e) =
      a • fderiv ℝ (fun q => Θ (D.plaque c q)) (x, level top) (1, 0) +
        (b * outward top) • fderiv ℝ (fun q => Θ (D.plaque c q)) (x, level top) (0, 1) := by
    rw [deriv_comp_space hΘ.differentiableAt hγd, fderiv_comp_space hΘ.differentiableAt hκd,
      fderiv_comp_space hΘ.differentiableAt hκd, ← map_smul, h2, h1, map_add, map_smul, map_smul]
  refine ⟨by simp only [h1], ⟨a, b, hb, hv⟩, ?_⟩
  -- the coupon and the ribbon of `E` at the image of the point of attachment
  obtain ⟨c', hκ, -⟩ := exists_plaque_eq_of_figure_eq_map hfig c
  have hd := fderiv_plaque_eq_of_eqOn hΘ hκ hq
  obtain ⟨r', s', hs', a', -, b', hb', c'', hp, -, hfr, -⟩ :=
    exists_strand_eq_of_figure_eq_map hfig r (level_mem_Icc e)
  have hpl : E.strand r' s' = E.plaque c' (x, level top) := by rw [← hp, h1, hκ _ hq]
  obtain ⟨e', top', hmem, rfl, htop⟩ := E.strand_plaque r' c' s' (x, level top) hs' hq hpl
  have htop' : top = top' := level_injective htop
  subst htop'
  obtain ⟨x', hx', h1', ⟨a₁, b₁, -, h2'⟩, h3'⟩ := E.exists_isLegAt hmem
  have hxx : x' = x := congrArg Prod.fst (E.plaque_injective c' c' (x', level top)
    (x, level top) (mem_unitSquare_level hx' top) hq (by rw [← h1', hpl])).2
  subst hxx
  rw [hd] at h2' h3'
  -- the framing of `E` is on the front side, and the velocity of `E` is tangent to the square
  have hdetν : 0 < det3 (fderiv ℝ (fun q => Θ (D.plaque c q)) (x', level top) (1, 0))
      (fderiv ℝ (fun q => Θ (D.plaque c q)) (x', level top) (0, 1))
      (fderiv ℝ Θ (D.strand r (level e)) (D.framing r (level e))) := by
    rw [hfr, det3_add_right, det3_smul_right, det3_smul_right,
      eq_combination_of_neg_outward_smul h2', det3_combination, mul_zero, add_zero]
    exact mul_pos hb' h3'
  have hind := linearIndependent_fderiv_of_figure_eq_map hfig r (level_mem_Icc e)
  rw [← deriv_comp_space hΘ.differentiableAt hγd] at hind
  have hne : deriv (fun s => Θ (D.strand r s)) (level e) ≠ 0 := hind.ne_zero 0
  have hpos := dot3_normalPart_self_pos hind
  rw [hF]
  rw [eq_combination_of_neg_outward_smul hv] at hne hpos ⊢
  exact det3_imageFrame_pos hne (by rw [add_zero]; exact hpos) hdetν

/-- A differentiable curve whose first two coordinates are constant on a neighbourhood of a
parameter within `[0, 1]` has a vertical velocity there. -/
theorem deriv_vertical_of_eventually {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (h : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] σ, (γ s).1 = p.1 ∧ (γ s).2.1 = p.2) :
    (deriv γ σ).1 = 0 ∧ (deriv γ σ).2.1 = 0 := by
  have hU : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) σ := uniqueDiffOn_Icc_zero_one σ hσ
  have hd : HasDerivAt γ (deriv γ σ) σ := (hγ σ).hasDerivAt
  have h1 : HasDerivWithinAt (fun s => (γ s).1) (deriv γ σ).1 (Icc (0 : ℝ) 1) σ :=
    (hd.hasFDerivAt.fst.hasDerivAt.hasDerivWithinAt).congr_deriv (by simp)
  have h2 : HasDerivWithinAt (fun s => (γ s).2.1) (deriv γ σ).2.1 (Icc (0 : ℝ) 1) σ :=
    (hd.hasFDerivAt.snd.fst.hasDerivAt.hasDerivWithinAt).congr_deriv (by simp)
  have hσ' := h.self_of_nhdsWithin hσ
  have e1 : (fun s => (γ s).1) =ᶠ[𝓝[Icc (0 : ℝ) 1] σ] fun _ => p.1 := h.mono fun s hs => hs.1
  have e2 : (fun s => (γ s).2.1) =ᶠ[𝓝[Icc (0 : ℝ) 1] σ] fun _ => p.2 := h.mono fun s hs => hs.2
  have c1 : HasDerivWithinAt (fun _ : ℝ => p.1) (deriv γ σ).1 (Icc (0 : ℝ) 1) σ :=
    h1.congr_of_eventuallyEq e1.symm hσ'.1.symm
  have c2 : HasDerivWithinAt (fun _ : ℝ => p.2) (deriv γ σ).2.1 (Icc (0 : ℝ) 1) σ :=
    h2.congr_of_eventuallyEq e2.symm hσ'.2.symm
  exact ⟨hU.eq_deriv _ c1 (hasDerivWithinAt_const _ _ _),
    hU.eq_deriv _ c2 (hasDerivWithinAt_const _ _ _)⟩

/-- Near a free end of a ribbon of `D`, at a point of the bottom or top, the image of the ribbon
under `Θ` runs along the ribbon of `E` that ends at that point: for every open set `U` of
parameters around the end of that ribbon of `E`, the images of the points of the ribbon of `D`
close to its end are points of the ribbon of `E` with parameters in `U`. -/
theorem eventually_exists_strand_eq (hΘ : Continuous Θ) (hfig : E.figure = D.figure.map Θ)
    {r : Fin D.graph.ribbons} {e : Bool} {b' : Fin E.graph.ribbons × Bool}
    (hb' : E.graph.IsFree b') (hP : Θ (D.strand r (level e)) = E.strand b'.1 (level b'.2))
    {U : Set ℝ} (hU : IsOpen U) (hUe : level b'.2 ∈ U) :
    ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level e),
      ∃ σ ∈ U ∩ Icc (0 : ℝ) 1, Θ (D.strand r s) = E.strand b'.1 σ := by
  -- the points of `E` away from the end piece of the ribbon form a compact set
  set T : Set (ℝ × ℝ × ℝ) :=
    (⋃ r' : Fin E.graph.ribbons,
        E.strand r' '' (Icc (0 : ℝ) 1 \ (if r' = b'.1 then U else ∅))) ∪
      ⋃ c : Fin E.graph.coupons, E.plaque c '' unitSquare with hT
  have hmemT : ∀ (r' : Fin E.graph.ribbons) (σ : ℝ),
      σ ∈ Icc (0 : ℝ) 1 \ (if r' = b'.1 then U else ∅) → E.strand r' σ ∈ T :=
    fun r' σ hσ => Or.inl (mem_iUnion.2 ⟨r', σ, hσ, rfl⟩)
  have hTc : IsCompact T := by
    refine IsCompact.union (isCompact_iUnion fun r' => ?_) (isCompact_iUnion fun c => ?_)
    · refine (isCompact_Icc.diff ?_).image (E.strand_contDiff r').continuous
      split_ifs
      · exact hU
      · exact isOpen_empty
    · exact (isCompact_Icc.prod isCompact_Icc).image (E.plaque_contDiff c).continuous
  have hPT : Θ (D.strand r (level e)) ∉ T := by
    rw [hP]
    rintro (h | h)
    · obtain ⟨r', σ, ⟨hσ, hσU⟩, h⟩ := mem_iUnion.1 h
      obtain ⟨rfl, h' | ⟨h', -⟩⟩ :=
        E.strand_injective r' b'.1 σ (level b'.2) hσ (level_mem_Icc _) h
      · rw [if_pos rfl, h'] at hσU
        exact hσU hUe
      · rw [hb'.1] at h'
        exact Bool.false_ne_true h'
    · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 h
      have h1 := E.plaque_mem_openCube c q hq
      rw [h] at h1
      by_cases hfree : ∀ e', E.graph.IsFree (b'.1, e') → level b'.2 ≠ level e'
      · exact hfree b'.2 hb' rfl
      · obtain ⟨top, a, -, -, -, hv, -⟩ := E.free_end b' hb'
        have h2 : E.strand b'.1 (level b'.2) = (a.1.1, a.1.2, level top) := hv
        rw [h2] at h1
        obtain ⟨-, h3, h4⟩ := h1
        cases top <;> simp [level] at h3 h4
  have hcont : ContinuousAt (fun s => Θ (D.strand r s)) (level e) :=
    (hΘ.comp (D.strand_contDiff r).continuous).continuousAt
  have hev : ∀ᶠ s in 𝓝 (level e), Θ (D.strand r s) ∈ Tᶜ :=
    hcont.eventually (hTc.isClosed.isOpen_compl.mem_nhds hPT)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hs01
  have hE : Θ (D.strand r s) ∈ E.support := by
    rw [D.support_eq_image_of_figure_eq E hfig]
    exact mem_image_of_mem _ (D.strand_mem_support r hs01)
  rcases hE with hE | hE
  · obtain ⟨r', σ, hσ, h⟩ := mem_iUnion.1 hE
    by_cases hr : r' = b'.1
    · subst hr
      by_cases hσU : σ ∈ U
      · exact ⟨σ, ⟨hσU, hσ⟩, h.symm⟩
      · refine absurd ?_ hs
        rw [← h]
        exact hmemT b'.1 σ ⟨hσ, by rwa [if_pos rfl]⟩
    · refine absurd ?_ hs
      rw [← h]
      exact hmemT r' σ ⟨hσ, by rw [if_neg hr]; exact notMem_empty _⟩
  · exact absurd (Or.inr hE) hs

/-- **Free ends of the image.** Let the figure of `E` be the image of the figure of `D` under
the smooth map `Θ`, which fixes the complement of the open cube. A ribbon of `D` with a free
end at a point of the bottom or top framed by the first coordinate vector is carried by `Θ` to
a curve that ends vertically at the same point, for every framing that on `[0, 1]` is the unit
normal part of the image of the framing. -/
theorem isVerticalEnd_image (hΘ : ContDiff ℝ ∞ Θ) (hfix : ∀ p, p ∉ openCube → Θ p = p)
    (hfig : E.figure = D.figure.map Θ) {r : Fin D.graph.ribbons} {e top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts)
    (ha2 : a.2.1 = (1, 0)) (hend : IsVerticalEnd (D.strand r) (D.framing r) e top a.1 a.2.1)
    {F : ℝ → ℝ × ℝ × ℝ}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, F s = imageFrame (deriv (fun s => Θ (D.strand r s)) s)
      (fderiv ℝ Θ (D.strand r s) (D.framing r s)) 0) :
    IsVerticalEnd (fun s => Θ (D.strand r s)) F e top a.1 a.2.1 := by
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  obtain ⟨hP, -, -⟩ := hend
  have hPcube : ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ) ∉ openCube := by
    rintro ⟨-, h1, h2⟩
    cases top <;> simp [level] at h1 h2
  have hΘP : Θ (D.strand r (level e)) = (a.1.1, a.1.2, level top) := by
    rw [hP]
    exact hfix _ hPcube
  -- the ribbon of `E` that ends at the same point
  obtain ⟨b', hb', hb'P⟩ := E.boundary_covered top a ha
  obtain ⟨top', a', ha', -, -, hend'⟩ := E.free_end b' hb'
  have h1 : ((a'.1.1, a'.1.2, level top') : ℝ × ℝ × ℝ) = (a.1.1, a.1.2, level top) := by
    rw [← hend'.1, hb'P]
  have htop : top' = top := level_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1)
  subst htop
  have ha'a : a' = a := Boundary.position_injective _ a' ha' a ha
    (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1)
      (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1))
  subst ha'a
  obtain ⟨-, hfr0, hev⟩ := hend'
  obtain ⟨U, hU, hUe, hUsub⟩ := mem_nhdsWithin.1 hev
  have hstar := eventually_exists_strand_eq hΘ.continuous hfig hb' (hΘP.trans hb'P.symm) hU hUe
  -- on the end piece the ribbon of `E` is vertical, with constant framing
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ σ ∈ U ∩ Icc (0 : ℝ) 1, Θ (D.strand r s) = E.strand b'.1 σ) →
      (Θ (D.strand r s)).1 = a'.1.1 ∧ (Θ (D.strand r s)).2.1 = a'.1.2 ∧ F s = (1, 0, 0) := by
    rintro s hs ⟨σ, hσ, heq⟩
    obtain ⟨g1, g2, g3⟩ := hUsub hσ
    refine ⟨by rw [heq]; exact g1, by rw [heq]; exact g2, ?_⟩
    have hvert : (deriv (E.strand b'.1) σ).1 = 0 ∧ (deriv (E.strand b'.1) σ).2.1 = 0 := by
      refine deriv_vertical_of_eventually ((E.strand_contDiff b'.1).differentiable (by simp))
        hσ.2 (p := a'.1) ?_
      have hmem : U ∩ Icc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] σ :=
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hσ.1)) self_mem_nhdsWithin
      filter_upwards [hmem] with τ hτ
      exact ⟨(hUsub hτ).1, (hUsub hτ).2.1⟩
    obtain ⟨r', s', hs', k, hk, b₂, hb₂, c₂, hp, hvel, hfr, -⟩ :=
      exists_strand_eq_of_figure_eq_map hfig r hs
    obtain ⟨rfl, hd, hf⟩ := E.eq_of_strand_eq hs' hσ.2 (hp.symm.trans heq)
    have hu0 : deriv (E.strand b'.1) σ ≠ 0 := E.deriv_strand_ne_zero b'.1 hσ.2
    have hu3 : (deriv (E.strand b'.1) σ).2.2 ≠ 0 := fun h3 =>
      hu0 (Prod.ext hvert.1 (Prod.ext hvert.2 h3))
    have hu : deriv (E.strand b'.1) σ = (0, 0, (deriv (E.strand b'.1) σ).2.2) :=
      Prod.ext hvert.1 (Prod.ext hvert.2 rfl)
    have hEf : E.framing b'.1 s' = (1, 0, 0) := by
      rw [hf, g3, hfr0, ha2]
    -- the velocity of the image is vertical
    have hv : deriv (fun s => Θ (D.strand r s)) s =
        (0, 0, outward (D.graph.dir r) * (k * outward (E.graph.dir b'.1)) *
          (deriv (E.strand b'.1) σ).2.2) := by
      rw [deriv_comp_space hΘd.differentiableAt
        ((D.strand_contDiff r).differentiable (by simp)).differentiableAt]
      have h2 : fderiv ℝ Θ (D.strand r s) (deriv (D.strand r) s) =
          outward (D.graph.dir r) •
            fderiv ℝ Θ (D.strand r s) (outward (D.graph.dir r) • deriv (D.strand r) s) := by
        rw [map_smul, smul_smul, outward_mul_self, one_smul]
      rw [h2, hvel, hd, smul_smul, hu]
      simp
    have hν : fderiv ℝ Θ (D.strand r s) (D.framing r s) =
        (b₂, 0, c₂ * (deriv (E.strand b'.1) σ).2.2) := by
      rw [hfr, hEf, hd, hu]
      simp
    rw [hF s hs, hv, hν]
    exact imageFrame_of_vertical (mul_ne_zero (mul_ne_zero (outward_ne_zero _)
      (mul_ne_zero hk.ne' (outward_ne_zero _))) hu3) hb₂
  have hend0 := key (level e) (level_mem_Icc e) (hstar.self_of_nhdsWithin (level_mem_Icc e))
  refine ⟨hΘP, ?_, ?_⟩
  · rw [hend0.2.2, ha2]
  · filter_upwards [hstar, self_mem_nhdsWithin] with s hs hs01
    obtain ⟨k1, k2, k3⟩ := key s hs01 hs
    exact ⟨k1, k2, by rw [k3, hend0.2.2]⟩

end Diagram

end RibbonGraphB

end
