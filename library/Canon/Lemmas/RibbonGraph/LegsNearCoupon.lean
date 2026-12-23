/-
The bases of a coupon depend only on the figure near the coupon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.MarkFigure

/-!
# The objects of the bases of a coupon from the figure near it

If a differentiable map of space, injective near a coupon, carries this coupon onto a coupon of a
second diagram and the points of the ribbons near the first onto those near the second, with
their directed velocities and colours, then the bases of the two coupons carry the same objects.
The boundaries of the two diagrams may differ.

## Main results

* `RibbonGraphB.Diagram.baseColour_eq_of_image_near`.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The differential image of a decorated point of a figure. -/
def Figure.mapPoint (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
  (h z.1, fderiv ℝ h z.1 z.2.1, fderiv ℝ h z.1 z.2.2.1, z.2.2.2)

namespace Diagram

variable {A B A' B' : Boundary C}

/-- **The objects of the bases from the figure near the coupon.** -/
theorem baseColour_eq_of_image_near {D : Diagram A B} {D' : Diagram A' B'}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h) {c : Fin D.graph.coupons}
    {c' : Fin D'.graph.coupons} (hκ : ∀ q ∈ unitSquare, D'.plaque c' q = h (D.plaque c q))
    {O : Set (ℝ × ℝ × ℝ)} (hO : ∀ q ∈ unitSquare, D.plaque c q ∈ O) (hinj : InjOn h O)
    (hfig : {z ∈ D'.figure.1 | z.1 ∈ h '' O} =
      Figure.mapPoint h '' {z ∈ D.figure.1 | z.1 ∈ O})
    (top : Bool) :
    D'.graph.baseColour D'.colouring.ribbon c' top =
      D.graph.baseColour D.colouring.ribbon c top := by
  -- a leg of the second coupon comes from one of the first at the same position
  have back : ∀ {b'}, b' ∈ D'.graph.legs c' top → ∀ {x}, x ∈ Ioo (0 : ℝ) 1 →
      IsLegAt (D'.strand b'.1) (D'.framing b'.1) (D'.plaque c') b'.2 top x →
      ∃ b ∈ D.graph.legs c top, IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x ∧
        D'.graph.legColour D'.colouring.ribbon (!top) b' =
          D.graph.legColour D.colouring.ribbon (!top) b := by
    intro b' hb' x hx hl'
    have hq := mem_unitSquare_level hx top
    obtain ⟨z, hz, hzp⟩ := D'.exists_mem_figure_level b'
    have hp : z.1 = D'.plaque c' (x, level top) := hzp.trans hl'.1
    have hz' : z ∈ {w ∈ D'.figure.1 | w.1 ∈ h '' O} :=
      ⟨hz, ⟨_, hO _ hq, (hκ _ hq).symm.trans hp.symm⟩⟩
    rw [hfig] at hz'
    obtain ⟨z₀, ⟨hz₀, hz₀O⟩, rfl⟩ := hz'
    have hp₀ : z₀.1 = D.plaque c (x, level top) := hinj hz₀O (hO _ hq) (hp.trans (hκ _ hq))
    obtain ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩ := hz₀
    obtain ⟨e, top₁, hb, rfl, htop⟩ := D.strand_plaque r c s _ hs hq hp₀
    obtain rfl := level_inj htop
    have hleg := D.isLegAt_of_mem_legs hb (Ioo_subset_Icc_self hx) hp₀
    obtain ⟨hcol, ⟨a, β', hβ', hv⟩, -⟩ := D.figure_of_isLegAt hb hleg
      (z := (D.strand r (level e), (α * outward (D.graph.dir r)) • deriv (D.strand r) (level e),
        β • D.framing r (level e) + γ • deriv (D.strand r) (level e), D.colouring.ribbon r))
      ⟨r, level e, hs, α, hα, β, hβ, γ, rfl⟩ hp₀
    have hd := fderiv_eq_comp_of_eqOn_unitSquare hq
      ((D.plaque_contDiff c).differentiable (by simp)).differentiableAt
      ((D'.plaque_contDiff c').differentiable (by simp)).differentiableAt hh.differentiableAt hκ
    have hup := D'.upward_eq_of_isLegAt hb' (Ioo_subset_Icc_self hx) hl' hz hp hβ'
      (a := a) (up := D.graph.upward (r, e) !top) (by
        have hv' : fderiv ℝ h (D.strand r (level e))
            ((α * outward (D.graph.dir r)) • deriv (D.strand r) (level e)) = _ :=
          congrArg (fderiv ℝ h (D.strand r (level e))) hv
        refine hv'.trans ?_
        rw [show D.strand r (level e) = D.plaque c (x, level top) from hp₀, hd]
        simp)
    have hcol' := (D'.figure_of_isLegAt hb' hl' hz hp).1
    refine ⟨(r, e), hb, hleg, ?_⟩
    simp only [RibbonGraphB.legColour, hup]
    exact congrArg (fun V : C => if D.graph.upward (r, e) (!top) = true then V else (Vᘁ : C))
      (hcol'.symm.trans hcol)
  obtain ⟨xs, hxs, hxsI, hl⟩ := D.legs_attached c top
  obtain ⟨ys, hys, hysI, hl'⟩ := D'.legs_attached c' top
  obtain rfl : xs = ys := hxs.eq_of_mem_iff hys fun x => by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨b, -, hb'⟩ := exists_mem_of_forall₂_of_mem_right hl hx
      have hq := mem_unitSquare_level (hxsI x hx) top
      obtain ⟨z, hz, hzp⟩ := D.exists_mem_figure_level b
      have hz' : Figure.mapPoint h z ∈ {w ∈ D'.figure.1 | w.1 ∈ h '' O} := by
        rw [hfig]
        exact mem_image_of_mem _ ⟨hz, Set.mem_of_eq_of_mem (hzp.trans hb'.1) (hO _ hq)⟩
      obtain ⟨⟨r', s', hs', a, -, m, -, c₀, heq⟩, -⟩ := hz'
      have hpt : D'.strand r' s' = D'.plaque c' (x, level top) :=
        (congrArg Prod.fst heq).symm.trans
          ((congrArg h (hzp.trans hb'.1)).trans (hκ _ hq).symm)
      obtain ⟨e', top₁, hb₁, rfl, htop⟩ := D'.strand_plaque r' c' s' _ hs' hq hpt
      obtain rfl := level_inj htop
      obtain ⟨y, hy, hRy⟩ := exists_mem_of_forall₂_of_mem_right hl'.flip hb₁
      obtain rfl : y = x := congrArg Prod.fst (D'.plaque_injective c' c' _ _
        (mem_unitSquare_level (hysI y hy) top) hq (hRy.1.symm.trans hpt)).2
      exact hy
    · obtain ⟨b', hb', hR⟩ := exists_mem_of_forall₂_of_mem_right hl' hx
      obtain ⟨b, hb, hlb, -⟩ := back hb' (hysI x hx) hR
      obtain ⟨y, hy, hRy⟩ := exists_mem_of_forall₂_of_mem_right hl.flip hb
      obtain rfl : y = x := congrArg Prod.fst (D.plaque_injective c c _ _
        (mem_unitSquare_level (hxsI y hy) top) (mem_unitSquare_level (hysI x hx) top)
        (hRy.1.symm.trans hlb.1)).2
      exact hy
  have key : ∀ {l l' xs}, List.Forall₂ (fun b x => IsLegAt (D.strand b.1) (D.framing b.1)
        (D.plaque c) b.2 top x) l xs →
      List.Forall₂ (fun b x => IsLegAt (D'.strand b.1) (D'.framing b.1) (D'.plaque c') b.2 top x)
        l' xs →
      (∀ b ∈ l, b ∈ D.graph.legs c top) → (∀ b ∈ l', b ∈ D'.graph.legs c' top) →
      (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) →
      l'.map (D'.graph.legColour D'.colouring.ribbon (!top)) =
        l.map (D.graph.legColour D.colouring.ribbon (!top)) := by
    intro l l' zs h₁
    induction h₁ generalizing l' with
    | nil => rintro ⟨⟩ - - -; rfl
    | @cons b x l zs hbx _ ih =>
      intro h₂ hm hm' hI
      obtain ⟨b', m', hb'x, h₃, rfl⟩ := List.forall₂_cons_right_iff.1 h₂
      obtain ⟨b₀, -, hl₀, hcol⟩ := back (hm' _ List.mem_cons_self) (hI _ List.mem_cons_self) hb'x
      obtain rfl : b = b₀ := D.eq_of_strand_level_eq
        (D.annular_eq_false_of_mem_legs (hm _ List.mem_cons_self)) (hbx.1.trans hl₀.1.symm)
      simp only [List.map_cons, hcol, ih h₃ (fun b hb => hm b (List.mem_cons_of_mem _ hb))
        (fun b hb => hm' b (List.mem_cons_of_mem _ hb))
        fun x hx => hI x (List.mem_cons_of_mem _ hx)]
  unfold RibbonGraphB.baseColour
  rw [key hl hl' (fun _ h => h) (fun _ h => h) hxsI]

end Diagram

end RibbonGraphB

end
