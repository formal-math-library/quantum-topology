/-
A part of a ribbon diagram replaced by a diagram in a small box.
-/
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# Replacing a part of a diagram by a diagram in a box

Some coupons and ribbons of a diagram `D` are left out.  If the bases of the other ribbons at the
left out coupons reach straight, from outside, the faces of a box over the points of two
boundaries, and the rest of `D` misses the box, then a diagram `F` between the two boundaries,
retracted into the box, takes the place of what is left out.

## Main definitions

* `RibbonGraphB.boxMap`: the homothety of space onto a box.
* `RibbonGraphB.Diagram.EntersBox`: a base of a ribbon reaches a face of a box straight from
  outside.
* `RibbonGraphB.Diagram.partFigure`: the figure of some ribbons and coupons of a diagram.

## Main results

* `RibbonGraphB.Diagram.exists_replace`: the diagram with the part replaced.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

/-! ### Boxes -/

/-- The homothety of ratio `ε` that carries the corner `0` of the cube to `o`. -/
def boxMap (o : ℝ × ℝ × ℝ) (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  o + ε • p

/-- The closed cube. -/
def closedCube : Set (ℝ × ℝ × ℝ) :=
  {p | (p.1, p.2.1) ∈ unitSquare ∧ p.2.2 ∈ Icc (0 : ℝ) 1}

section boxMap

variable {o : ℝ × ℝ × ℝ} {ε : ℝ}

theorem hasFDerivAt_boxMap (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (boxMap o ε) (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
  ((hasFDerivAt_id p).const_smul ε).const_add o

theorem fderiv_boxMap (p : ℝ × ℝ × ℝ) :
    fderiv ℝ (boxMap o ε) p = ε • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
  (hasFDerivAt_boxMap p).fderiv

theorem contDiff_boxMap : ContDiff ℝ ∞ (boxMap o ε) :=
  contDiff_const.add (contDiff_id.const_smul ε)

theorem boxMap_injective (hε : ε ≠ 0) : Function.Injective (boxMap o ε) := fun _ _ h =>
  smul_right_injective _ hε (add_left_cancel h)

theorem deriv_boxMap_comp {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => boxMap o ε (γ s)) s = ε • deriv γ s :=
  ((hγ.hasDerivAt.const_smul ε).const_add o).deriv

theorem fderiv_boxMap_comp {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ} (hκ : DifferentiableAt ℝ κ q) :
    fderiv ℝ (fun q => boxMap o ε (κ q)) q = ε • fderiv ℝ κ q :=
  ((hκ.hasFDerivAt.const_smul ε).const_add o).fderiv

/-- A curve attached to a base of a square stays attached after a homothety. -/
theorem IsLegAt.boxMap (hε : 0 < ε) {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool}
    {x : ℝ} (hγ : Differentiable ℝ γ) (hκ : Differentiable ℝ κ) (h : IsLegAt γ ν κ e top x) :
    IsLegAt (fun s => RibbonGraphB.boxMap o ε (γ s)) (fun s => ε • ν s)
      (fun q => RibbonGraphB.boxMap o ε (κ q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by simp only [h1], ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [deriv_boxMap_comp (hγ _), fderiv_boxMap_comp (hκ _)]
    simp only [smul_apply]
    rw [smul_comm, h2, smul_add, smul_comm ε, smul_comm ε]
  · rw [fderiv_boxMap_comp (hκ _)]
    simp only [smul_apply]
    have : det3 (ε • fderiv ℝ κ (x, level top) (1, 0)) (ε • fderiv ℝ κ (x, level top) (0, 1))
        (ε • ν (level e)) = ε ^ 3 * det3 (fderiv ℝ κ (x, level top) (1, 0))
          (fderiv ℝ κ (x, level top) (0, 1)) (ν (level e)) := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]
    exact mul_pos (pow_pos hε 3) h3

end boxMap

namespace Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- The base `b` reaches the point over `a` of the face `top` of the box straight from outside,
with the colour, the direction and the framing of `a`. -/
def EntersBox (D : Diagram A B) (o : ℝ × ℝ × ℝ) (ε : ℝ) (b : Fin D.graph.ribbons × Bool)
    (top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : Prop :=
  D.colouring.ribbon b.1 = a.2.2.1 ∧ a.2.2.2 = D.graph.upward b (!top) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      D.strand b.1 (fromEnd b.2 t) =
          boxMap o ε (a.1.1, a.1.2, level top - outward top * t) ∧
        D.framing b.1 (fromEnd b.2 t) = ε • (a.2.1.1, a.2.1.2, (0 : ℝ))

theorem EntersBox.strand_level {D : Diagram A B} {o : ℝ × ℝ × ℝ} {ε : ℝ}
    {b : Fin D.graph.ribbons × Bool} {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : D.EntersBox o ε b top a) :
    D.strand b.1 (level b.2) = boxMap o ε (a.1.1, a.1.2, level top) := by
  simpa [fromEnd_zero] using h.2.2.self_of_nhds.1

/-- The figure of the ribbons in `R` and of the coupons in `K`. -/
def partFigure (D : Diagram A B) (R : Set (Fin D.graph.ribbons))
    (K : Set (Fin D.graph.coupons)) : Figure C :=
  ({z | ∃ r ∈ R, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (D.strand r s, (a * outward (D.graph.dir r)) • deriv (D.strand r) s,
        b • D.framing r s + c • deriv (D.strand r) s, D.colouring.ribbon r)},
    (fun c => (unitSquare.domRestrict (D.plaque c), Arrow.mk (D.colouring.coupon c))) '' K)

/-- The points of a diagram lie in the closed cube. -/
theorem strand_mem_closedCube (F : Diagram A B) (r : Fin F.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : F.strand r s ∈ closedCube := by
  by_cases h : ∀ e, F.graph.IsFree (r, e) → s ≠ level e
  · have h := F.strand_mem_openCube r s hs h
    exact ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Ioo_subset_Icc_self h.2⟩
  · push Not at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨top, a, ha, -, -, hv⟩ := F.free_end (r, e) he
    rw [show F.strand r (level e) = (a.1.1, a.1.2, level top) from hv.1]
    have := (if top then B else A).mem_openSquare a ha
    exact ⟨⟨Ioo_subset_Icc_self this.1, Ioo_subset_Icc_self this.2⟩, level_mem_Icc top⟩

end Diagram

namespace Replace

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C}

/-- The data of a replacement: the ribbons and coupons left out of `D`, the box and the diagram
`F` that takes their place. -/
structure Data (D : Diagram A B) (F : Diagram A' B') where
  /-- The corner of the box. -/
  o : ℝ × ℝ × ℝ
  /-- The size of the box. -/
  ε : ℝ
  /-- The ribbons that are left out. -/
  R₀ : Set (Fin D.graph.ribbons)
  /-- The coupons that are left out. -/
  K₀ : Set (Fin D.graph.coupons)
  ε_pos : 0 < ε
  straight : F.IsStraight
  mem_openCube : ∀ p ∈ closedCube, boxMap o ε p ∈ openCube
  legs_kept : ∀ c ∉ K₀, ∀ top, ∀ b ∈ D.graph.legs c top, b.1 ∉ R₀
  not_free : ∀ r ∈ R₀, ∀ e, ¬D.graph.IsFree (r, e)
  enters : ∀ b : Fin D.graph.ribbons × Bool, b.1 ∉ R₀ →
    (∃ c ∈ K₀, ∃ side, b ∈ D.graph.legs c side) →
      ∃ top, ∃ a ∈ (if top then B' else A').pts, D.EntersBox o ε b top a
  covered : ∀ top, ∀ a ∈ (if top then B' else A').pts, ∃ b : Fin D.graph.ribbons × Bool,
    b.1 ∉ R₀ ∧ (∃ c ∈ K₀, ∃ side, b ∈ D.graph.legs c side) ∧ D.EntersBox o ε b top a
  strand_meets : ∀ r ∉ R₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ closedCube,
    D.strand r s = boxMap o ε p →
      ∃ e, s = level e ∧ ∃ c ∈ K₀, ∃ side, (r, e) ∈ D.graph.legs c side
  plaque_misses : ∀ c ∉ K₀, ∀ q ∈ unitSquare, ∀ p ∈ closedCube,
    D.plaque c q ≠ boxMap o ε p

variable {D : Diagram A B} {F : Diagram A' B'} (X : Data D F)

/-- The pieces: the ribbons that stay and those of `F`. -/
abbrev Piece : Type :=
  {r : Fin D.graph.ribbons // r ∉ X.R₀} ⊕ Fin F.graph.ribbons

/-- The coupons: those that stay and those of `F`. -/
abbrev Coupon : Type :=
  {c : Fin D.graph.coupons // c ∉ X.K₀} ⊕ Fin F.graph.coupons

/-- The core curves of the pieces. -/
def curve : Piece X → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun r => D.strand r.1) (fun r s => boxMap X.o X.ε (F.strand r s))

/-- The framings of the pieces. -/
def frame : Piece X → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun r => D.framing r.1) (fun r s => X.ε • F.framing r s)

/-- The squares of the coupons. -/
def plaque : Coupon X → ℝ × ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun c => D.plaque c.1) (fun c q => boxMap X.o X.ε (F.plaque c q))

/-- The directions of the pieces. -/
def dir : Piece X → Bool :=
  Sum.elim (fun r => D.graph.dir r.1) F.graph.dir

/-- The colours of the pieces. -/
def col : Piece X → C :=
  Sum.elim (fun r => D.colouring.ribbon r.1) F.colouring.ribbon

/-- The colours of the coupons. -/
def arrow : Coupon X → Arrow C :=
  Sum.elim (fun c => Arrow.mk (D.colouring.coupon c.1)) (fun c => Arrow.mk (F.colouring.coupon c))

/-- The bases attached to the coupons. -/
def legs (κ : Coupon X) (top : Bool) : List (Piece X × Bool) :=
  Sum.elim
    (fun c => (D.graph.legs c.1 top).pmap (fun b hb => (Sum.inl ⟨b.1, hb⟩, b.2))
      (X.legs_kept c.1 c.2 top))
    (fun c => (F.graph.legs c top).map (Prod.map Sum.inr id)) κ

/-- A base of a ribbon that stays and a base of a ribbon of `F` meet at a point of the box. -/
def Meet (r : {r : Fin D.graph.ribbons // r ∉ X.R₀}) (e : Bool) (r' : Fin F.graph.ribbons)
    (e' : Bool) : Prop :=
  ∃ top a, (∃ c ∈ X.K₀, ∃ side, (r.1, e) ∈ D.graph.legs c side) ∧
    D.EntersBox X.o X.ε (r.1, e) top a ∧ F.EndsAt r' e' top a

/-- Two bases of pieces are joined. -/
def Joined (z w : Piece X × Bool) : Prop :=
  match z, w with
  | (Sum.inl r, e), (Sum.inl r', e') => D.graph.annular r.1 = true ∧ r' = r ∧ e' = !e
  | (Sum.inr r, e), (Sum.inr r', e') => F.graph.annular r = true ∧ r' = r ∧ e' = !e
  | (Sum.inl r, e), (Sum.inr r', e') => Meet X r e r' e'
  | (Sum.inr r', e'), (Sum.inl r, e) => Meet X r e r' e'

variable {X}

theorem Meet.annular {r : {r : Fin D.graph.ribbons // r ∉ X.R₀}} {e : Bool}
    {r' : Fin F.graph.ribbons} {e' : Bool} (h : Meet X r e r' e') :
    D.graph.annular r.1 = false ∧ F.graph.annular r' = false := by
  obtain ⟨top, a, ⟨c, -, side, hc⟩, -, hF⟩ := h
  refine ⟨?_, hF.1.1⟩
  by_contra hann
  exact D.graph.annular_not_leg r.1 e c side (by simpa using hann) hc

theorem Meet.right_unique {r : {r : Fin D.graph.ribbons // r ∉ X.R₀}} {e : Bool}
    {r₁ r₂ : Fin F.graph.ribbons} {e₁ e₂ : Bool} (h₁ : Meet X r e r₁ e₁)
    (h₂ : Meet X r e r₂ e₂) : r₁ = r₂ ∧ e₁ = e₂ := by
  obtain ⟨top, a, -, hD, hF⟩ := h₁
  obtain ⟨top', a', -, hD', hF'⟩ := h₂
  have h := boxMap_injective X.ε_pos.ne' (hD.strand_level.symm.trans hD'.strand_level)
  simp only [Prod.mk.injEq] at h
  obtain rfl : top = top' := level_injective h.2.2
  have haa : a = a' := by
    cases top
    · exact A'.position_injective a hF.2.1 a' hF'.2.1 (Prod.ext h.1 h.2.1)
    · exact B'.position_injective a hF.2.1 a' hF'.2.1 (Prod.ext h.1 h.2.1)
  subst haa
  exact hF.inj hF'

theorem Meet.left_unique {r₁ r₂ : {r : Fin D.graph.ribbons // r ∉ X.R₀}} {e₁ e₂ : Bool}
    {r : Fin F.graph.ribbons} {e : Bool} (h₁ : Meet X r₁ e₁ r e) (h₂ : Meet X r₂ e₂ r e) :
    r₁ = r₂ ∧ e₁ = e₂ := by
  have hann := h₁.annular.1
  obtain ⟨top, a, -, hD, hF⟩ := h₁
  obtain ⟨top', a', -, hD', hF'⟩ := h₂
  obtain ⟨rfl, rfl⟩ := hF.unique hF'
  obtain ⟨h1, h2 | ⟨h2, -⟩⟩ := D.strand_injective r₁.1 r₂.1 _ _ (level_mem_Icc e₁)
    (level_mem_Icc e₂) (hD.strand_level.trans hD'.strand_level.symm)
  · exact ⟨Subtype.ext h1, level_injective h2⟩
  · rw [hann] at h2
    exact absurd h2 Bool.false_ne_true

theorem Joined.symm {z w : Piece X × Bool} (h : Joined X z w) : Joined X w z := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨h1, rfl, by simp⟩
  · exact h
  · exact h
  · obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨h1, rfl, by simp⟩

theorem Joined.unique {z w w' : Piece X × Bool} (h : Joined X z w) (h' : Joined X z w') :
    w = w' := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r₁ | r₁, e₁⟩ := w <;> obtain ⟨r₂ | r₂, e₂⟩ := w'
  · obtain ⟨-, rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := h'
    rfl
  · exact absurd h.1 (by rw [(show Meet X r e r₂ e₂ from h').annular.1]; simp)
  · exact absurd h'.1 (by rw [(show Meet X r e r₁ e₁ from h).annular.1]; simp)
  · obtain ⟨rfl, rfl⟩ := Meet.right_unique (show Meet X r e r₁ e₁ from h) h'
    rfl
  · obtain ⟨rfl, rfl⟩ := Meet.left_unique (show Meet X r₁ e₁ r e from h) h'
    rfl
  · exact absurd h'.1 (by rw [(show Meet X r₁ e₁ r e from h).annular.2]; simp)
  · exact absurd h.1 (by rw [(show Meet X r₂ e₂ r e from h').annular.2]; simp)
  · obtain ⟨-, rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := h'
    rfl

variable (X)

open Classical in
/-- The base joined to a base of a piece, or the base itself if it is joined to none. -/
def mate (z : Piece X × Bool) : Piece X × Bool :=
  if h : ∃ w, Joined X z w then h.choose else z

variable {X}

theorem mate_eq_of_joined {z w : Piece X × Bool} (h : Joined X z w) : mate X z = w := by
  have h' : ∃ w, Joined X z w := ⟨w, h⟩
  unfold mate
  rw [dif_pos h']
  exact h'.choose_spec.unique h

theorem mate_eq_self {z : Piece X × Bool} (h : ¬∃ w, Joined X z w) : mate X z = z := by
  unfold mate
  rw [dif_neg h]

theorem joined_mate_of_ne {z : Piece X × Bool} (h : mate X z ≠ z) : Joined X z (mate X z) := by
  by_cases h' : ∃ w, Joined X z w
  · obtain ⟨w, hw⟩ := h'
    rw [mate_eq_of_joined hw]
    exact hw
  · exact absurd (mate_eq_self h') h

theorem mate_mate (z : Piece X × Bool) : mate X (mate X z) = z := by
  by_cases h' : ∃ w, Joined X z w
  · obtain ⟨w, hw⟩ := h'
    rw [mate_eq_of_joined hw]
    exact mate_eq_of_joined hw.symm
  · rw [mate_eq_self h', mate_eq_self h']

theorem mem_legs_inl {r : {r : Fin D.graph.ribbons // r ∉ X.R₀}} {e : Bool} {κ : Coupon X}
    {top : Bool} :
    ((Sum.inl r, e) : Piece X × Bool) ∈ legs X κ top ↔
      ∃ c, κ = Sum.inl c ∧ (r.1, e) ∈ D.graph.legs c.1 top := by
  rcases κ with c | c
  · simp only [legs, Sum.elim_inl, List.mem_pmap, Prod.mk.injEq, Sum.inl.injEq, exists_eq_left']
    constructor
    · rintro ⟨b, hb, rfl, rfl⟩
      exact hb
    · exact fun h => ⟨(r.1, e), h, rfl, rfl⟩
  · simp [legs]

theorem mem_legs_inr {r : Fin F.graph.ribbons} {e : Bool} {κ : Coupon X} {top : Bool} :
    ((Sum.inr r, e) : Piece X × Bool) ∈ legs X κ top ↔
      ∃ c, κ = Sum.inr c ∧ (r, e) ∈ F.graph.legs c top := by
  rcases κ with c | c <;> simp [legs]

theorem Joined.col {z w : Piece X × Bool} (h : Joined X z w) : col X w.1 = col X z.1 := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨-, rfl, -⟩ := h
    rfl
  · obtain ⟨top, a, -, h1, h2⟩ := h
    exact h2.2.2.1.trans h1.1.symm
  · obtain ⟨top, a, -, h1, h2⟩ := h
    exact h1.1.trans h2.2.2.1.symm
  · obtain ⟨-, rfl, -⟩ := h
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem dir_aux {e e' d d' top : Bool} (h : ((e == d) == !top) = ((e' == d') == top)) :
    (d' == !e') = (d == e) ∧ (d == !e) = (d' == e') := by
  cases e <;> cases e' <;> cases d <;> cases d' <;> cases top <;> simp_all

theorem Joined.dir {z w : Piece X × Bool} (h : Joined X z w) :
    (dir X w.1 == !w.2) = (dir X z.1 == z.2) := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨-, rfl, rfl⟩ := h
    simp
  · obtain ⟨top, a, -, h1, h2⟩ := h
    exact (dir_aux (h1.2.1.symm.trans h2.2.2.2.1)).1
  · obtain ⟨top, a, -, h1, h2⟩ := h
    exact (dir_aux (h1.2.1.symm.trans h2.2.2.2.1)).2
  · obtain ⟨-, rfl, rfl⟩ := h
    simp

/-- Two joined bases fit together. -/
theorem Joined.fit {z w : Piece X × Bool} (h : Joined X z w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), curve X z.1 (fromEnd z.2 t) = curve X w.1 (fromEnd w.2 (-t)) ∧
      frame X z.1 (fromEnd z.2 t) = frame X w.1 (fromEnd w.2 (-t)) := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨h1, rfl, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := D.annular_periodic r'.1 h1
    exact Eventually.of_forall fun t => ⟨periodic_fromEnd hp1 e t, periodic_fromEnd hp2 e t⟩
  · obtain ⟨top, a, -, h1, h2⟩ := h
    filter_upwards [h1.2.2, hneg.eventually h2.2.2.2.2] with t ht ht'
    show D.strand r.1 (fromEnd e t) = boxMap X.o X.ε (F.strand r' (fromEnd e' (-t))) ∧
      D.framing r.1 (fromEnd e t) = X.ε • F.framing r' (fromEnd e' (-t))
    rw [ht.1, ht.2, ht'.1, ht'.2]
    refine ⟨?_, rfl⟩
    rw [mul_neg, ← sub_eq_add_neg]
  · obtain ⟨top, a, -, h1, h2⟩ := h
    filter_upwards [h2.2.2.2.2, hneg.eventually h1.2.2] with t ht ht'
    show boxMap X.o X.ε (F.strand r (fromEnd e t)) = D.strand r'.1 (fromEnd e' (-t)) ∧
      X.ε • F.framing r (fromEnd e t) = D.framing r'.1 (fromEnd e' (-t))
    rw [ht.1, ht.2, ht'.1, ht'.2]
    refine ⟨?_, rfl⟩
    rw [mul_neg, sub_neg_eq_add]
  · obtain ⟨h1, rfl, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := F.annular_periodic r' h1
    exact Eventually.of_forall fun t => ⟨congrArg (boxMap X.o X.ε) (periodic_fromEnd hp1 e t),
      congrArg (X.ε • ·) (periodic_fromEnd hp2 e t)⟩

theorem not_joined_of_mem_legs {z : Piece X × Bool} {κ : Coupon X} {top : Bool}
    (hz : z ∈ legs X κ top) : ¬∃ w, Joined X z w := by
  rintro ⟨w, hw⟩
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨c, -, hc⟩ := mem_legs_inl.1 hz
    exact D.graph.annular_not_leg r.1 e c.1 top hw.1 hc
  · obtain ⟨c, -, hc⟩ := mem_legs_inl.1 hz
    obtain ⟨top', a, ⟨c₀, hc₀, side, hc'⟩, -⟩ := hw
    exact D.graph.legs_disjoint c.1 top c₀ side
      (fun h => c.2 ((Prod.mk.inj h).1 ▸ hc₀)) hc hc'
  · obtain ⟨c, -, hc⟩ := mem_legs_inr.1 hz
    obtain ⟨top', a, -, -, h2⟩ := hw
    exact h2.1.2 c top hc
  · obtain ⟨c, -, hc⟩ := mem_legs_inr.1 hz
    exact F.graph.annular_not_leg r e c top hw.1 hc

/-- An unjoined base of a piece that is attached to no coupon is a free base of `D`. -/
theorem outer {z : Piece X × Bool} (hz : mate X z = z) (hlegs : ∀ κ top, z ∉ legs X κ top) :
    ∃ r, z.1 = Sum.inl r ∧ D.graph.IsFree (r.1, z.2) := by
  have hnot : ¬∃ w, Joined X z w := by
    rintro ⟨w, hw⟩
    have hwz : w = z := (mate_eq_of_joined hw).symm.trans hz
    subst hwz
    obtain ⟨r | r, e⟩ := w <;> simpa using hw.2.2
  obtain ⟨r | r, e⟩ := z
  · refine ⟨r, rfl, ?_, fun c top hc => ?_⟩
    · by_contra hann
      exact hnot ⟨(Sum.inl r, !e), by simpa using hann, rfl, rfl⟩
    · by_cases hc₀ : c ∈ X.K₀
      · obtain ⟨top', a, ha, hD⟩ := X.enters (r.1, e) r.2 ⟨c, hc₀, top, hc⟩
        obtain ⟨r', e', hF⟩ := X.straight.exists_endsAt top' ha
        exact hnot ⟨(Sum.inr r', e'), top', a, ⟨c, hc₀, top, hc⟩, hD, hF⟩
      · exact hlegs (Sum.inl ⟨c, hc₀⟩) top (mem_legs_inl.2 ⟨_, rfl, hc⟩)
  · exfalso
    have hfr : F.graph.IsFree (r, e) := by
      refine ⟨?_, fun c top hc => hlegs (Sum.inr c) top (mem_legs_inr.2 ⟨c, rfl, hc⟩)⟩
      by_contra hann
      exact hnot ⟨(Sum.inr r, !e), by simpa using hann, rfl, rfl⟩
    obtain ⟨top, a, hF⟩ := X.straight.exists_endsAt_of_isFree hfr
    obtain ⟨b, hb, hleg, hD⟩ := X.covered top a hF.2.1
    exact hnot ⟨(Sum.inl ⟨b.1, hb⟩, b.2), top, a, hleg, hD, hF⟩

theorem outer_inl {r : {r : Fin D.graph.ribbons // r ∉ X.R₀}} {e : Bool}
    (h : D.graph.IsFree (r.1, e)) :
    mate X (Sum.inl r, e) = (Sum.inl r, e) ∧
      ∀ κ top, ((Sum.inl r, e) : Piece X × Bool) ∉ legs X κ top := by
  constructor
  · apply mate_eq_self
    rintro ⟨⟨r' | r', e'⟩, hw⟩
    · have h1 : D.graph.annular r.1 = true := hw.1
      rw [h.1] at h1
      exact Bool.false_ne_true h1
    · obtain ⟨top, a, ⟨c, -, side, hc⟩, -⟩ := hw
      exact h.2 c side hc
  · intro κ top hmem
    obtain ⟨c, -, hc⟩ := mem_legs_inl.1 hmem
    exact h.2 c.1 top hc

/-- A point of a ribbon that stays which is a point of `F` in the box is the meeting point of
joined bases. -/
theorem cross {r : {r : Fin D.graph.ribbons // r ∉ X.R₀}} {r' : Fin F.graph.ribbons} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : D.strand r.1 s = boxMap X.o X.ε (F.strand r' s')) :
    ∃ e e', s = level e ∧ s' = level e' ∧ Meet X r e r' e' := by
  obtain ⟨e, rfl, hleg⟩ :=
    X.strand_meets r.1 r.2 s hs _ (F.strand_mem_closedCube r' hs') h
  obtain ⟨top, a, ha, hD⟩ := X.enters (r.1, e) r.2 hleg
  obtain ⟨ρ, e', hF⟩ := X.straight.exists_endsAt top ha
  have hpt : F.strand r' s' = F.strand ρ (level e') := by
    rw [hF.strand_level]
    exact boxMap_injective X.ε_pos.ne' (h.symm.trans hD.strand_level)
  obtain ⟨rfl, h1 | ⟨h1, -⟩⟩ := F.strand_injective r' ρ s' _ hs' (level_mem_Icc e') hpt
  · exact ⟨e, e', rfl, h1, top, a, hleg, hD, hF⟩
  · rw [hF.1.1] at h1
    exact absurd h1 Bool.false_ne_true

theorem curve_injective (p p' : Piece X) (s s' : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : curve X p s = curve X p' s') :
    (p = p' ∧ s = s') ∨ ∃ e e', s = level e ∧ s' = level e' ∧
      mate X (p, e) = (p', e') ∧ (p, e) ≠ (p', e') := by
  rcases p with r | r <;> rcases p' with r' | r'
  · obtain ⟨hr, h1 | ⟨h1, h2⟩⟩ := D.strand_injective r.1 r'.1 s s' hs hs' h
    · exact Or.inl ⟨by rw [Subtype.ext hr], h1⟩
    · obtain rfl := Subtype.ext hr
      obtain ⟨e, rfl, rfl⟩ := exists_level_of_abs_sub_eq_one hs hs' h2
      refine Or.inr ⟨e, !e, rfl, rfl,
        mate_eq_of_joined (z := (Sum.inl r, e)) (w := (Sum.inl r, !e)) ⟨h1, rfl, rfl⟩, ?_⟩
      simp
  · obtain ⟨e, e', rfl, rfl, hm⟩ := cross hs hs' h
    exact Or.inr ⟨e, e', rfl, rfl,
      mate_eq_of_joined (z := (Sum.inl r, e)) (w := (Sum.inr r', e')) hm, by simp⟩
  · obtain ⟨e, e', rfl, rfl, hm⟩ := cross hs' hs h.symm
    exact Or.inr ⟨e', e, rfl, rfl,
      mate_eq_of_joined (z := (Sum.inr r, e')) (w := (Sum.inl r', e)) hm, by simp⟩
  · obtain ⟨rfl, h1 | ⟨h1, h2⟩⟩ :=
      F.strand_injective r r' s s' hs hs' (boxMap_injective X.ε_pos.ne' h)
    · exact Or.inl ⟨rfl, h1⟩
    · obtain ⟨e, rfl, rfl⟩ := exists_level_of_abs_sub_eq_one hs hs' h2
      refine Or.inr ⟨e, !e, rfl, rfl,
        mate_eq_of_joined (z := (Sum.inr r, e)) (w := (Sum.inr r, !e)) ⟨h1, rfl, rfl⟩, ?_⟩
      simp

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem openCube_subset_closedCube {p : ℝ × ℝ × ℝ} (h : p ∈ openCube) : p ∈ closedCube :=
  ⟨⟨Ioo_subset_Icc_self h.1.1, Ioo_subset_Icc_self h.1.2⟩, Ioo_subset_Icc_self h.2⟩

theorem plaque_injective (κ κ' : Coupon X) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : plaque X κ q = plaque X κ' q') : κ = κ' ∧ q = q' := by
  rcases κ with c | c <;> rcases κ' with c' | c'
  · obtain ⟨h1, h2⟩ := D.plaque_injective c.1 c'.1 q q' hq hq' h
    exact ⟨by rw [Subtype.ext h1], h2⟩
  · exact absurd h (X.plaque_misses c.1 c.2 q hq _
      (openCube_subset_closedCube (F.plaque_mem_openCube c' q' hq')))
  · exact absurd h.symm (X.plaque_misses c'.1 c'.2 q' hq' _
      (openCube_subset_closedCube (F.plaque_mem_openCube c q hq)))
  · obtain ⟨rfl, h1⟩ :=
      F.plaque_injective c c' q q' hq hq' (boxMap_injective X.ε_pos.ne' h)
    exact ⟨rfl, h1⟩

theorem curve_plaque (p : Piece X) (κ : Coupon X) (s : ℝ) (q : ℝ × ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : curve X p s = plaque X κ q) :
    ∃ e top, (p, e) ∈ legs X κ top ∧ s = level e ∧ q.2 = level top := by
  rcases p with r | r <;> rcases κ with c | c
  · obtain ⟨e, top, h1, h2, h3⟩ := D.strand_plaque r.1 c.1 s q hs hq h
    exact ⟨e, top, mem_legs_inl.2 ⟨c, rfl, h1⟩, h2, h3⟩
  · exfalso
    have hcube := F.plaque_mem_openCube c q hq
    obtain ⟨e, rfl, hleg⟩ :=
      X.strand_meets r.1 r.2 s hs _ (openCube_subset_closedCube hcube) h
    obtain ⟨top, a, -, hD⟩ := X.enters (r.1, e) r.2 hleg
    have h1 := boxMap_injective X.ε_pos.ne' (h.symm.trans hD.strand_level)
    have h2 := hcube.2
    rw [h1] at h2
    cases top <;> simp [level] at h2
  · exact absurd h.symm (X.plaque_misses c.1 c.2 q hq _ (F.strand_mem_closedCube r hs))
  · obtain ⟨e, top, h1, h2, h3⟩ :=
      F.strand_plaque r c s q hs hq (boxMap_injective X.ε_pos.ne' h)
    exact ⟨e, top, mem_legs_inr.2 ⟨c, rfl, h1⟩, h2, h3⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem forall₂_pmap {α β γ : Type*} {P : α → Prop} {f : ∀ a, P a → β} {R : β → γ → Prop}
    {S : α → γ → Prop} :
    ∀ {l : List α} {xs : List γ} (H : ∀ a ∈ l, P a),
      (∀ a (h : P a) x, S a x → R (f a h) x) → List.Forall₂ S l xs →
        List.Forall₂ R (l.pmap f H) xs
  | [], _, _, _, .nil => .nil
  | a :: _, _, H, hf, .cons h t =>
    .cons (hf a _ _ h) (forall₂_pmap (fun b hb => H b (List.mem_cons_of_mem _ hb)) hf t)

theorem legs_attached (κ : Coupon X) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun z x => IsLegAt (curve X z.1) (frame X z.1) (plaque X κ) z.2 top x)
        (legs X κ top) xs := by
  rcases κ with c | c
  · obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c.1 top
    exact ⟨xs, h1, h2, forall₂_pmap _ (fun b _ x hb => hb) h3⟩
  · obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    show List.Forall₂ _ ((F.graph.legs c top).map (Prod.map Sum.inr id)) xs
    rw [List.forall₂_map_left_iff]
    exact h3.imp fun b x hb => IsLegAt.boxMap X.ε_pos
      ((F.strand_contDiff b.1).differentiable (by simp))
      ((F.plaque_contDiff c).differentiable (by simp)) hb

theorem baseColour_inl (c : {c : Fin D.graph.coupons // c ∉ X.K₀}) (top : Bool) :
    D.graph.baseColour D.colouring.ribbon c.1 top =
      tensorList ((legs X (Sum.inl c) top).map (pieceColour (dir X) (col X) !top)) := by
  simp only [legs, Sum.elim_inl, List.map_pmap]
  exact congrArg tensorList (List.pmap_eq_map (p := fun b : Fin D.graph.ribbons × Bool => b.1 ∉ X.R₀)
    (f := D.graph.legColour D.colouring.ribbon !top) _).symm

variable (X)

/-- The assembly of the ribbons that stay and of those of `F` in the box. -/
def assembly : Assembly A B (Piece X) (Coupon X) where
  M := ⟨mate X, mate_mate⟩
  dir := dir X
  col := col X
  legs := legs X
  arrow := arrow X
  curve := curve X
  frame := frame X
  plaque := plaque X
  legs_nodup κ top := by
    rcases κ with c | c
    · refine (D.graph.legs_nodup c.1 top).pmap ?_
      intro a _ b _ h
      simp only [Prod.mk.injEq, Sum.inl.injEq, Subtype.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · exact (F.graph.legs_nodup c top).map (Sum.inr_injective.prodMap Function.injective_id)
  legs_disjoint κ top κ' top' hne := by
    rintro ⟨r | r, e⟩ hz hz'
    · obtain ⟨c, rfl, hc⟩ := mem_legs_inl.1 hz
      obtain ⟨c', rfl, hc'⟩ := mem_legs_inl.1 hz'
      exact D.graph.legs_disjoint c.1 top c'.1 top' (fun h => hne (by
        rw [Subtype.ext (Prod.mk.inj h).1, (Prod.mk.inj h).2])) hc hc'
    · obtain ⟨c, rfl, hc⟩ := mem_legs_inr.1 hz
      obtain ⟨c', rfl, hc'⟩ := mem_legs_inr.1 hz'
      exact F.graph.legs_disjoint c top c' top' (fun h => hne (by rw [(Prod.mk.inj h).1,
        (Prod.mk.inj h).2])) hc hc'
  legs_unmatched κ top z hz := mate_eq_self (not_joined_of_mem_legs hz)
  mate_col z := by
    by_cases h : mate X z = z
    · show col X (mate X z).1 = _
      rw [h]
    · exact (joined_mate_of_ne h).col
  mate_dir z h := (joined_mate_of_ne h).dir
  arrow_left κ := by
    rcases κ with c | c
    · exact baseColour_inl c false
    · show F.graph.baseColour F.colouring.ribbon c false =
        tensorList (((F.graph.legs c false).map (Prod.map Sum.inr id)).map _)
      rw [List.map_map]
      rfl
  arrow_right κ := by
    rcases κ with c | c
    · exact baseColour_inl c true
    · show F.graph.baseColour F.colouring.ribbon c true =
        tensorList (((F.graph.legs c true).map (Prod.map Sum.inr id)).map _)
      rw [List.map_map]
      rfl
  curve_contDiff p := by
    rcases p with r | r
    · exact D.strand_contDiff r.1
    · exact contDiff_boxMap.comp (F.strand_contDiff r)
  frame_contDiff p := by
    rcases p with r | r
    · exact D.framing_contDiff r.1
    · exact (F.framing_contDiff r).const_smul X.ε
  plaque_contDiff κ := by
    rcases κ with c | c
    · exact D.plaque_contDiff c.1
    · exact contDiff_boxMap.comp (F.plaque_contDiff c)
  fits_curve := fits_of_ends (M := ⟨mate X, mate_mate⟩) fun z hz =>
    (joined_mate_of_ne hz).fit.mono fun _ ht => ht.1
  fits_frame := fits_of_ends (M := ⟨mate X, mate_mate⟩) fun z hz =>
    (joined_mate_of_ne hz).fit.mono fun _ ht => ht.2
  independent p s hs := by
    rcases p with r | r
    · exact D.framing_independent r.1 s hs
    · show LinearIndependent ℝ ![deriv (fun s => boxMap X.o X.ε (F.strand r s)) s,
        X.ε • F.framing r s]
      rw [deriv_boxMap_comp (((F.strand_contDiff r).differentiable (by simp)) s)]
      have h := F.framing_independent r s hs
      rw [LinearIndependent.pair_iff] at h ⊢
      intro a b hab
      have h2 := h (a * X.ε) (b * X.ε) (by rw [mul_smul, mul_smul]; exact hab)
      exact ⟨by simpa [X.ε_pos.ne'] using h2.1, by simpa [X.ε_pos.ne'] using h2.2⟩
  curve_injective := curve_injective
  plaque_upward κ q hq := by
    rcases κ with c | c
    · exact D.plaque_upward c.1 q hq
    · show 0 < (fderiv ℝ (fun q => boxMap X.o X.ε (F.plaque c q)) q (0, 1)).2.2
      rw [fderiv_boxMap_comp (((F.plaque_contDiff c).differentiable (by simp)) q)]
      simp only [smul_apply, Prod.smul_snd, smul_eq_mul]
      exact mul_pos X.ε_pos (F.plaque_upward c q hq)
  plaque_immersion κ q hq := by
    rcases κ with c | c
    · exact D.plaque_immersion c.1 q hq
    · show Function.Injective (fderiv ℝ (fun q => boxMap X.o X.ε (F.plaque c q)) q)
      rw [fderiv_boxMap_comp (((F.plaque_contDiff c).differentiable (by simp)) q)]
      exact fun a b h =>
        F.plaque_immersion c q hq (smul_right_injective _ X.ε_pos.ne' h)
  plaque_injective := plaque_injective
  plaque_mem_openCube κ q hq := by
    rcases κ with c | c
    · exact D.plaque_mem_openCube c.1 q hq
    · exact X.mem_openCube _ (openCube_subset_closedCube (F.plaque_mem_openCube c q hq))
  curve_plaque := curve_plaque
  legs_attached := legs_attached
  curve_mem_openCube p s hs h := by
    rcases p with r | r
    · exact D.strand_mem_openCube r.1 s hs fun e he =>
        h e (outer_inl he).1 (outer_inl he).2
    · exact X.mem_openCube _ (F.strand_mem_closedCube r hs)
  outer_end z hz hlegs := by
    obtain ⟨r, hr, hfr⟩ := outer hz hlegs
    obtain ⟨top, a, ha, h1, h2, h3⟩ := D.free_end (r.1, z.2) hfr
    refine ⟨top, a, ha, ?_, ?_, ?_⟩
    · rw [hr]
      exact h1
    · rw [hr]
      exact h2
    · rw [hr]
      exact h3
  boundary_covered top a ha := by
    obtain ⟨b, hfr, hb⟩ := D.boundary_covered top a ha
    have hb' : b.1 ∉ X.R₀ := fun h => X.not_free b.1 h b.2 hfr
    exact ⟨(Sum.inl ⟨b.1, hb'⟩, b.2), (outer_inl (r := ⟨b.1, hb'⟩) hfr).1,
      (outer_inl (r := ⟨b.1, hb'⟩) hfr).2, hb⟩

/-- The figure of the assembly: what stays of `D`, and `F` in the box. -/
theorem figure_assembly : (assembly X).diagram.figure =
    D.partFigure X.R₀ᶜ X.K₀ᶜ ⊔ F.figure.map (boxMap X.o X.ε) := by
  have hF : ∀ r s, deriv (fun s => boxMap X.o X.ε (F.strand r s)) s = X.ε • deriv (F.strand r) s :=
    fun r s => deriv_boxMap_comp (((F.strand_contDiff r).differentiable (by simp)) s)
  rw [Assembly.figure_diagram]
  refine Prod.ext ?_ ?_
  · ext w
    constructor
    · rintro ⟨p, s, hs, a, ha, b, hb, c, rfl⟩
      rcases p with r | r
      · exact Or.inl ⟨r.1, r.2, s, hs, a, ha, b, hb, c, rfl⟩
      · refine Or.inr ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        show _ = (boxMap X.o X.ε (F.strand r s),
          (a * outward (F.graph.dir r)) • deriv (fun s => boxMap X.o X.ε (F.strand r s)) s,
          b • (X.ε • F.framing r s) + c • deriv (fun s => boxMap X.o X.ε (F.strand r s)) s,
          F.colouring.ribbon r)
        rw [hF]
        simp only [fderiv_boxMap, smul_apply, ContinuousLinearMap.id_apply,
          smul_add, smul_comm X.ε]
    · rintro (⟨r, hr, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl ⟨r, hr⟩, s, hs, a, ha, b, hb, c, rfl⟩
      · refine ⟨Sum.inr r, s, hs, a, ha, b, hb, c, ?_⟩
        show _ = (boxMap X.o X.ε (F.strand r s),
          (a * outward (F.graph.dir r)) • deriv (fun s => boxMap X.o X.ε (F.strand r s)) s,
          b • (X.ε • F.framing r s) + c • deriv (fun s => boxMap X.o X.ε (F.strand r s)) s,
          F.colouring.ribbon r)
        rw [hF]
        simp only [fderiv_boxMap, smul_apply, ContinuousLinearMap.id_apply,
          smul_add, smul_comm X.ε]
  · ext w
    constructor
    · rintro ⟨κ, rfl⟩
      rcases κ with c | c
      · exact Or.inl ⟨c.1, c.2, rfl⟩
      · exact Or.inr ⟨_, ⟨c, rfl⟩, rfl⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨z, ⟨c, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl ⟨c, hc⟩, rfl⟩
      · exact ⟨Sum.inr c, rfl⟩

end Replace

/-- **A part of a diagram replaced by a diagram in a box.** -/
theorem Diagram.exists_replace {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B A' B' : Boundary C} {D : Diagram A B} {F : Diagram A' B'}
    (X : Replace.Data D F) :
    ∃ D' : Diagram A B,
      D'.figure = D.partFigure X.R₀ᶜ X.K₀ᶜ ⊔ F.figure.map (boxMap X.o X.ε) :=
  ⟨_, Replace.figure_assembly X⟩

end RibbonGraphB

end
