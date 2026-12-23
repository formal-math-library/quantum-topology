/-
Marks of a ribbon diagram in terms of its figure.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence
import Canon.Lemmas.RibbonGraph.EvalLaws.Mark
import Canon.Lemmas.RibbonGraph.Det3

/-!
# Marks in terms of figures

Whether a coupon of a ribbon diagram is a mark can be read from the figure of the diagram near
the square of the coupon: the ribbons meet the square at one point of each base, with one colour
and passing the square in one direction. Hence a coupon of another diagram with the same square,
or with the image of the square under a differentiable map, and with the corresponding ribbons
there, is again a mark.

## Main results

* `RibbonGraphB.Diagram.IsMark.eq_of_strand_eq_plaque`: the ribbons meet the square of a mark
  only at its two feet.
* `RibbonGraphB.Diagram.IsMark.exists_figure`: the figure of a diagram at the feet of a mark.
* `RibbonGraphB.Diagram.isMark_of_figure`: a coupon coloured by an identity whose square meets
  the ribbons in this way is a mark.
* `RibbonGraphB.Diagram.IsMark.map`, `RibbonGraphB.Diagram.IsMark.congr`: the image of a mark
  under a differentiable map is a mark, and so is a coupon with the same square and the same
  ribbons on it.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

/-- The determinant of two vectors and a third one does not change when a combination of the
first two is added to the third, and is linear in the third. -/
theorem det3_smul_add_smul_add_smul (a b n : ℝ × ℝ × ℝ) (β x y : ℝ) :
    det3 a b (β • n + (x • a + y • b)) = β * det3 a b n := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- If a map of space, differentiable at a point of a square, carries the square onto a second
square, as parametrised squares, then the derivative of the second square at the corresponding
point is the derivative of the first followed by the derivative of the map. -/
theorem fderiv_eq_comp_of_eqOn_unitSquare {κ κ' : ℝ × ℝ → ℝ × ℝ × ℝ}
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hκ : DifferentiableAt ℝ κ q) (hκ' : DifferentiableAt ℝ κ' q)
    (hf : DifferentiableAt ℝ f (κ q)) (h : ∀ p ∈ unitSquare, κ' p = f (κ p)) :
    fderiv ℝ κ' q = (fderiv ℝ f (κ q)).comp (fderiv ℝ κ q) := by
  have hU : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have h1 : fderivWithin ℝ κ' unitSquare q = fderivWithin ℝ (f ∘ κ) unitSquare q :=
    fderivWithin_congr (fun y hy => h y hy) (h _ hq)
  rw [hκ'.fderivWithin hU, (hf.comp _ hκ).fderivWithin hU, fderiv_comp _ hf hκ] at h1
  exact h1

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' : Boundary C}

/-- A base of a ribbon attached to a base of a coupon, whose end is a given point of that base,
is attached at that point. -/
theorem isLegAt_of_mem_legs (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (h : D.strand b.1 (level b.2) = D.plaque c (x, level top)) :
    IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x := by
  obtain ⟨x', hx', hleg⟩ := D.exists_isLegAt hb
  have h1 : D.plaque c (x', level top) = D.plaque c (x, level top) := hleg.1.symm.trans h
  have h2 := (D.plaque_injective c c _ _ (mem_unitSquare_level hx' top)
    ⟨hx, level_mem top⟩ h1).2
  obtain rfl : x' = x := congrArg Prod.fst h2
  exact hleg

/-- The end of every base of a ribbon is a point of the figure. -/
theorem exists_mem_figure_level (D : Diagram A B) (b : Fin D.graph.ribbons × Bool) :
    ∃ z ∈ D.figure.1, z.1 = D.strand b.1 (level b.2) :=
  ⟨(D.strand b.1 (level b.2),
      (1 * outward (D.graph.dir b.1)) • deriv (D.strand b.1) (level b.2),
      (1 : ℝ) • D.framing b.1 (level b.2) + (0 : ℝ) • deriv (D.strand b.1) (level b.2),
      D.colouring.ribbon b.1),
    ⟨b.1, level b.2, level_mem b.2, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The figure of a diagram at the point where a base of a ribbon is attached to a base of a
coupon. An element of the figure at that point has the colour of the ribbon; its tangent vector
is a combination of the two partial derivatives of the coupon, and the coefficient of the second
one is positive exactly if the ribbon is directed upwards there; its framing vector is on the
front side of the coupon. -/
theorem figure_of_isLegAt (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) {x : ℝ}
    (hleg : IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    (hp : z.1 = D.plaque c (x, level top)) :
    z.2.2.2 = D.colouring.ribbon b.1 ∧
      (∃ a : ℝ, ∃ β > 0, z.2.1 = a • fderiv ℝ (D.plaque c) (x, level top) (1, 0) +
        (β * outward (D.graph.upward b !top)) • fderiv ℝ (D.plaque c) (x, level top) (0, 1)) ∧
      0 < det3 (fderiv ℝ (D.plaque c) (x, level top) (1, 0))
        (fderiv ℝ (D.plaque c) (x, level top) (0, 1)) z.2.2.1 := by
  obtain ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩ := hz
  obtain ⟨r₀, e⟩ := b
  have h1 : D.strand r s = D.strand r₀ (level e) := hp.trans hleg.1.symm
  obtain ⟨rfl, h2⟩ := D.strand_injective r r₀ s (level e) hs (level_mem e) h1
  have hann : D.graph.annular r = false := D.annular_eq_false_of_mem_legs hb
  obtain rfl : s = level e := by
    rcases h2 with h2 | h2
    · exact h2
    · rw [hann] at h2
      exact absurd h2.1 (by simp)
  obtain ⟨-, ⟨a, b', hb', hv⟩, hfr⟩ := hleg
  have hoe : outward e * outward e = 1 := by cases e <;> simp [outward]
  have hγ : deriv (D.strand r) (level e) =
      (-outward e) • (a • fderiv ℝ (D.plaque c) (x, level top) (1, 0) +
        (b' * outward top) • fderiv ℝ (D.plaque c) (x, level top) (0, 1)) := by
    rw [← hv, smul_smul, neg_mul_neg, hoe, one_smul]
  refine ⟨rfl, ⟨-(α * outward (D.graph.dir r) * outward e * a), α * b', mul_pos hα hb', ?_⟩, ?_⟩
  · show (α * outward (D.graph.dir r)) • deriv (D.strand r) (level e) = _
    rw [hγ]
    simp only [smul_add, smul_smul]
    congr 2
    · ring
    · unfold upward
      cases e <;> cases D.graph.dir r <;> cases top <;> simp [outward]
  · show 0 < det3 _ _ (β • D.framing r (level e) + γ • deriv (D.strand r) (level e))
    rw [hγ]
    simp only [smul_add, smul_smul]
    rw [det3_smul_add_smul_add_smul]
    exact mul_pos hβ hfr

/-- The direction of a ribbon attached to a base of a coupon, from the figure: if the tangent
vector of an element of the figure at the point of attachment has a positive coefficient along
the second partial derivative of the coupon, the ribbon is directed upwards there, and if it has
a negative one, downwards. -/
theorem upward_eq_of_isLegAt (D : Diagram A B) {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1)
    (hleg : IsLegAt (D.strand b.1) (D.framing b.1) (D.plaque c) b.2 top x)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    (hp : z.1 = D.plaque c (x, level top)) {up : Bool} {a β : ℝ} (hβ : 0 < β)
    (hv : z.2.1 = a • fderiv ℝ (D.plaque c) (x, level top) (1, 0) +
      (β * outward up) • fderiv ℝ (D.plaque c) (x, level top) (0, 1)) :
    D.graph.upward b (!top) = up := by
  obtain ⟨-, ⟨a', β', hβ', hv'⟩, -⟩ := D.figure_of_isLegAt hb hleg hz hp
  have h1 : fderiv ℝ (D.plaque c) (x, level top) (a, β * outward up) =
      fderiv ℝ (D.plaque c) (x, level top) (a', β' * outward (D.graph.upward b !top)) :=
    (fderiv_apply_eq_add (κ := D.plaque c) (x, level top) (a, β * outward up)).trans
      ((hv.symm.trans hv').trans (fderiv_apply_eq_add (κ := D.plaque c) (x, level top)
        (a', β' * outward (D.graph.upward b !top))).symm)
  have h2 : β * outward up = β' * outward (D.graph.upward b !top) :=
    congrArg Prod.snd (D.plaque_immersion c _ ⟨hx, level_mem top⟩ h1)
  generalize D.graph.upward b (!top) = u at h2 ⊢
  cases u <;> cases up <;> simp only [outward] at h2 <;>
    first | rfl | (exfalso; simp at h2; nlinarith)

/-- A list without repetitions, all of whose members are equal to one of them, has one
member. -/
theorem eq_singleton_of_nodup {α : Type*} {l : List α} {a : α} (hl : l.Nodup) (ha : a ∈ l)
    (h : ∀ b ∈ l, b = a) : l = [a] := by
  rcases l with _ | ⟨a₁, _ | ⟨a₂, l⟩⟩
  · simp at ha
  · rw [h a₁ List.mem_cons_self]
  · have h1 := h a₁ List.mem_cons_self
    have h2 := h a₂ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [h1, h2] at hl
    simp at hl

variable {W : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}

/-- The feet of a mark lie strictly inside the bases of its square. -/
theorem IsMark.mem_Ioo (h : W.IsMark c x₀ x₁) : x₀ ∈ Ioo (0 : ℝ) 1 ∧ x₁ ∈ Ioo (0 : ℝ) 1 :=
  ⟨h.mem₀, h.mem₁⟩

/-- The ribbons of a diagram meet the square of a mark only at its two feet. -/
theorem IsMark.eq_of_strand_eq_plaque (h : W.IsMark c x₀ x₁) {r : Fin W.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e : W.strand r s = W.plaque c q) : q = (x₀, 0) ∨ q = (x₁, 1) := by
  obtain ⟨b, t, hb, ht, hpb, hpt, -, -⟩ := h.exists_legs
  obtain ⟨e', top, hl, rfl, -⟩ := W.strand_plaque r c s q hs hq e
  cases top
  · left
    rw [hb, List.mem_singleton] at hl
    subst hl
    exact (W.plaque_injective c c _ _ hq (mem_unitSquare_level h.mem₀ false)
      (e.symm.trans hpb)).2
  · right
    rw [ht, List.mem_singleton] at hl
    subst hl
    exact (W.plaque_injective c c _ _ hq (mem_unitSquare_level h.mem₁ true)
      (e.symm.trans hpt)).2

/-- The figure of a diagram at a mark. The mark is coloured by the identity of `X`, if the
ribbon of colour `X` through the mark is directed upwards, and of its dual otherwise. At each
foot of the mark there is an element of the figure, and every such element has the colour `X`,
a tangent vector that is a combination of the two partial derivatives of the square, with a
coefficient along the second one that is positive exactly if the ribbon is directed upwards,
and a framing vector on the front side of the square. -/
theorem IsMark.exists_figure (h : W.IsMark c x₀ x₁) :
    ∃ (X : C) (up : Bool),
      Arrow.mk (W.colouring.coupon c) = Arrow.mk (𝟙 (if up then X else Xᘁ)) ∧
      (∃ z ∈ W.figure.1, z.1 = W.plaque c (x₀, 0)) ∧
      (∃ z ∈ W.figure.1, z.1 = W.plaque c (x₁, 1)) ∧
      ∀ z ∈ W.figure.1, ∀ top : Bool,
        z.1 = W.plaque c (if top then x₁ else x₀, level top) →
        z.2.2.2 = X ∧
        (∃ a : ℝ, ∃ b > 0, z.2.1 =
          a • fderiv ℝ (W.plaque c) (if top then x₁ else x₀, level top) (1, 0) +
          (b * outward up) • fderiv ℝ (W.plaque c) (if top then x₁ else x₀, level top) (0, 1)) ∧
        0 < det3 (fderiv ℝ (W.plaque c) (if top then x₁ else x₀, level top) (1, 0))
          (fderiv ℝ (W.plaque c) (if top then x₁ else x₀, level top) (0, 1)) z.2.2.1 := by
  obtain ⟨b, t, hb, ht, hpb, hpt, hcol, hdir⟩ := h.exists_legs
  obtain ⟨Z, hZ⟩ := h.identity
  have hbm : b ∈ W.graph.legs c false := by rw [hb]; exact List.mem_singleton_self b
  have htm : t ∈ W.graph.legs c true := by rw [ht]; exact List.mem_singleton_self t
  have hlb : IsLegAt (W.strand b.1) (W.framing b.1) (W.plaque c) b.2 false x₀ :=
    W.isLegAt_of_mem_legs hbm ⟨h.mem₀.1.le, h.mem₀.2.le⟩ hpb
  have hlt : IsLegAt (W.strand t.1) (W.framing t.1) (W.plaque c) t.2 true x₁ :=
    W.isLegAt_of_mem_legs htm ⟨h.mem₁.1.le, h.mem₁.2.le⟩ hpt
  refine ⟨W.colouring.ribbon b.1, W.graph.upward b true, ?_, ?_, ?_, ?_⟩
  · have h1 : W.graph.baseColour W.colouring.ribbon c false = Z :=
      congrArg (fun a : Arrow C => a.left) hZ
    have h2 : W.graph.baseColour W.colouring.ribbon c false =
        if W.graph.upward b true then W.colouring.ribbon b.1 else (W.colouring.ribbon b.1)ᘁ := by
      simp [baseColour, hb, tensorList, legColour]
    rw [hZ, ← h1, h2]
  · obtain ⟨z, hz, hp⟩ := W.exists_mem_figure_level b
    exact ⟨z, hz, hp.trans hpb⟩
  · obtain ⟨z, hz, hp⟩ := W.exists_mem_figure_level t
    exact ⟨z, hz, hp.trans hpt⟩
  · intro z hz top hp
    cases top
    · exact W.figure_of_isLegAt hbm hlb hz hp
    · obtain ⟨h1, h2, h3⟩ := W.figure_of_isLegAt htm hlt hz hp
      refine ⟨h1.trans hcol.symm, ?_, h3⟩
      rw [hdir]
      exact h2

/-- A coupon coloured by an identity is a mark, if the ribbons meet its square only at one point
of each base, and the elements of the figure at these two points have one colour and tangent
vectors that cross the bases of the square in one direction. -/
theorem isMark_of_figure {Z : Diagram A' B'} {c' : Fin Z.graph.coupons} {x₀ x₁ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ z ∈ Z.figure.1, ∀ q ∈ unitSquare, z.1 = Z.plaque c' q →
      q = (x₀, 0) ∨ q = (x₁, 1))
    (h₀ : ∃ z ∈ Z.figure.1, z.1 = Z.plaque c' (x₀, 0))
    (h₁ : ∃ z ∈ Z.figure.1, z.1 = Z.plaque c' (x₁, 1)) {X : C} {up : Bool}
    (hfig : ∀ z ∈ Z.figure.1, ∀ top : Bool,
      z.1 = Z.plaque c' (if top then x₁ else x₀, level top) →
      z.2.2.2 = X ∧ ∃ a : ℝ, ∃ b > 0, z.2.1 =
        a • fderiv ℝ (Z.plaque c') (if top then x₁ else x₀, level top) (1, 0) +
        (b * outward up) • fderiv ℝ (Z.plaque c') (if top then x₁ else x₀, level top) (0, 1))
    (hid : ∃ T : C, Arrow.mk (Z.colouring.coupon c') = Arrow.mk (𝟙 T)) :
    Z.IsMark c' x₀ x₁ := by
  -- the base attached to each base of the square
  have key : ∀ top : Bool, (∃ z ∈ Z.figure.1,
      z.1 = Z.plaque c' (if top then x₁ else x₀, level top)) →
      ∃ b, Z.graph.legs c' top = [b] ∧
        Z.strand b.1 (level b.2) = Z.plaque c' (if top then x₁ else x₀, level top) ∧
        Z.colouring.ribbon b.1 = X ∧ Z.graph.upward b (!top) = up := by
    intro top hex
    have hx : (if top then x₁ else x₀) ∈ Ioo (0 : ℝ) 1 := by
      cases top
      · exact hx₀
      · exact hx₁
    have hq := mem_unitSquare_level hx top
    obtain ⟨z, hz, hp⟩ := hex
    obtain ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩ := id hz
    obtain ⟨e, top', hb, rfl, htop⟩ := Z.strand_plaque r c' s _ hs hq hp
    obtain rfl : top' = top := (level_inj htop).symm
    have hleg := Z.isLegAt_of_mem_legs hb ⟨hx.1.le, hx.2.le⟩ hp
    refine ⟨(r, e), ?_, hp, ?_, ?_⟩
    · refine eq_singleton_of_nodup (Z.graph.legs_nodup c' top') hb fun b' hb' => ?_
      obtain ⟨x', hx', hleg'⟩ := Z.exists_isLegAt hb'
      obtain ⟨z', hz', hp'⟩ := Z.exists_mem_figure_level b'
      have h1 := hmeet z' hz' _ (mem_unitSquare_level hx' top') (hp'.trans hleg'.1)
      have h2 : x' = if top' then x₁ else x₀ := by
        cases top'
        · rcases h1 with h1 | h1
          · exact congrArg Prod.fst h1
          · exact absurd (congrArg Prod.snd h1) (by simp [level])
        · rcases h1 with h1 | h1
          · exact absurd (congrArg Prod.snd h1) (by simp [level])
          · exact congrArg Prod.fst h1
      subst h2
      exact Z.eq_of_strand_level_eq (Z.annular_eq_false_of_mem_legs hb') (hleg'.1.trans hp.symm)
    · exact ((Z.figure_of_isLegAt hb hleg hz hp).1.symm.trans (hfig _ hz top' hp).1)
    · obtain ⟨-, a, β, hβ, hv⟩ := hfig _ hz top' hp
      exact Z.upward_eq_of_isLegAt hb ⟨hx.1.le, hx.2.le⟩ hleg hz hp hβ hv
  obtain ⟨b, hb, hpb, hcb, hub⟩ := key false h₀
  obtain ⟨t, ht, hpt, hct, hut⟩ := key true h₁
  exact ⟨hx₀, hx₁, ⟨b, t, hb, ht, hpb, hpt, hcb.trans hct.symm, hub.trans hut.symm⟩, hid⟩

/-- A coupon of a second diagram is a mark, if its square is the image of the square of a mark
under a map of space that is differentiable at the points of that square, it has the same
colour, the images of the elements of the first figure on the square of the mark belong to the
second figure, and every element of the second figure on the image square is such an image. -/
theorem IsMark.of_map (h : W.IsMark c x₀ x₁) {Z : Diagram A' B'} {c' : Fin Z.graph.coupons}
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : ∀ q ∈ unitSquare, DifferentiableAt ℝ f (W.plaque c q))
    (hsq : ∀ q ∈ unitSquare, Z.plaque c' q = f (W.plaque c q))
    (hcol : Arrow.mk (Z.colouring.coupon c') = Arrow.mk (W.colouring.coupon c))
    (hto : ∀ z ∈ W.figure.1, z.1 ∈ W.plaque c '' unitSquare →
      (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2) ∈ Z.figure.1)
    (hfrom : ∀ z' ∈ Z.figure.1, z'.1 ∈ Z.plaque c' '' unitSquare →
      ∃ z ∈ W.figure.1, z.1 ∈ W.plaque c '' unitSquare ∧
        z' = (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)) :
    Z.IsMark c' x₀ x₁ := by
  obtain ⟨X, up, -, ⟨z₀, hz₀, hp₀⟩, ⟨z₁, hz₁, hp₁⟩, hfig⟩ := h.exists_figure
  have hq₀ : (x₀, (0 : ℝ)) ∈ unitSquare := mem_unitSquare_level h.mem₀ false
  have hq₁ : (x₁, (1 : ℝ)) ∈ unitSquare := mem_unitSquare_level h.mem₁ true
  -- an element of the second figure on the image square comes from the same point of the square
  have hback : ∀ z' ∈ Z.figure.1, ∀ q ∈ unitSquare, z'.1 = Z.plaque c' q →
      ∃ z ∈ W.figure.1, z.1 = W.plaque c q ∧
        z' = (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2) := by
    intro z' hz' q hq hp
    obtain ⟨z, hz, ⟨q', hq', hzq⟩, rfl⟩ := hfrom z' hz' ⟨q, hq, hp.symm⟩
    have h1 : Z.plaque c' q' = Z.plaque c' q := by
      rw [hsq q' hq', hzq]
      exact hp
    obtain rfl : q' = q := (Z.plaque_injective c' c' _ _ hq' hq h1).2
    exact ⟨z, hz, hzq.symm, rfl⟩
  refine isMark_of_figure h.mem₀ h.mem₁ ?_ ?_ ?_ (X := X) (up := up) ?_ ?_
  · intro z' hz' q hq hp
    obtain ⟨z, hz, hzq, -⟩ := hback z' hz' q hq hp
    obtain ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩ := hz
    exact h.eq_of_strand_eq_plaque hs hq hzq
  · refine ⟨_, hto z₀ hz₀ ⟨_, hq₀, hp₀.symm⟩, ?_⟩
    rw [hsq _ hq₀, hp₀]
  · refine ⟨_, hto z₁ hz₁ ⟨_, hq₁, hp₁.symm⟩, ?_⟩
    rw [hsq _ hq₁, hp₁]
  · intro z' hz' top hp
    have hx : (if top then x₁ else x₀) ∈ Ioo (0 : ℝ) 1 := by
      cases top
      · exact h.mem₀
      · exact h.mem₁
    have hq := mem_unitSquare_level hx top
    obtain ⟨z, hz, hzq, rfl⟩ := hback z' hz' _ hq hp
    obtain ⟨h1, ⟨a, b, hb, hv⟩, -⟩ := hfig z hz top hzq
    refine ⟨h1, a, b, hb, ?_⟩
    show fderiv ℝ f z.1 z.2.1 = _
    rw [fderiv_eq_comp_of_eqOn_unitSquare hq
      ((W.plaque_contDiff c).differentiable (by simp)).differentiableAt
      ((Z.plaque_contDiff c').differentiable (by simp)).differentiableAt (hf _ hq) hsq, hv, hzq]
    simp only [ContinuousLinearMap.comp_apply, map_add, map_smul]
  · obtain ⟨T, hT⟩ := h.identity
    exact ⟨T, hcol.trans hT⟩

/-- The image of a mark under a differentiable map of space that is injective on the diagram is
a mark: a coupon of a second diagram is a mark, if its square is the image of the square of a
mark, it has the same colour, and on the image square the ribbons of the second diagram are
the images of the ribbons of the first. -/
theorem IsMark.map (h : W.IsMark c x₀ x₁) {Z : Diagram A' B'} {c' : Fin Z.graph.coupons}
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f) (hinj : InjOn f W.support)
    (hsq : ∀ q ∈ unitSquare, Z.plaque c' q = f (W.plaque c q))
    (hcol : Arrow.mk (Z.colouring.coupon c') = Arrow.mk (W.colouring.coupon c))
    (hrib : ∀ z', z'.1 ∈ Z.plaque c' '' unitSquare →
      (z' ∈ Z.figure.1 ↔ z' ∈ (W.figure.map f).1)) :
    Z.IsMark c' x₀ x₁ := by
  refine h.of_map (fun _ _ => hf.differentiableAt) hsq hcol ?_ ?_
  · rintro z hz ⟨q, hq, hzq⟩
    refine (hrib _ ⟨q, hq, ?_⟩).2 (mem_image_of_mem _ hz)
    rw [hsq q hq, hzq]
  · rintro z' hz' ⟨q, hq, hzq⟩
    obtain ⟨z, hz, rfl⟩ := (hrib z' ⟨q, hq, hzq⟩).1 hz'
    refine ⟨z, hz, ⟨q, hq, ?_⟩, rfl⟩
    have hzs : z.1 ∈ W.support := by
      obtain ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩ := hz
      exact Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)
    refine hinj (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)) hzs ?_
    rw [← hsq q hq]
    exact hzq

/-- A coupon of a second diagram with the square and the colour of a mark, such that the two
diagrams have the same ribbons on that square, is a mark. -/
theorem IsMark.congr (h : W.IsMark c x₀ x₁) {Z : Diagram A' B'} {c' : Fin Z.graph.coupons}
    (hsq : unitSquare.domRestrict (Z.plaque c') = unitSquare.domRestrict (W.plaque c))
    (hcol : Arrow.mk (Z.colouring.coupon c') = Arrow.mk (W.colouring.coupon c))
    (hrib : ∀ z, z.1 ∈ W.plaque c '' unitSquare → (z ∈ Z.figure.1 ↔ z ∈ W.figure.1)) :
    Z.IsMark c' x₀ x₁ := by
  have hsq' : ∀ q ∈ unitSquare, Z.plaque c' q = W.plaque c q := fun q hq =>
    congrFun hsq ⟨q, hq⟩
  have hid : ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      ((id z.1 : ℝ × ℝ × ℝ), fderiv ℝ (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) z.1 z.2.1,
        fderiv ℝ (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) z.1 z.2.2.1, z.2.2.2) = z := by
    intro z
    simp
  refine h.of_map (f := id) (fun _ _ => differentiableAt_id) hsq' hcol ?_ ?_
  · intro z hz hzq
    rw [hid]
    exact (hrib z hzq).2 hz
  · rintro z' hz' ⟨q, hq, hzq⟩
    have h1 : z'.1 ∈ W.plaque c '' unitSquare := ⟨q, hq, (hsq' q hq).symm.trans hzq⟩
    exact ⟨z', (hrib z' h1).1 hz', h1, (hid z').symm⟩

end Diagram

end RibbonGraphB
