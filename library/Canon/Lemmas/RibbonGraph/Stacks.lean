/-
Every two composable ribbon diagrams have a stack.
-/
import Canon.RibbonGraph.Stack
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# The stack of two ribbon diagrams

Two ribbon diagrams, the top of the first being the bottom of the second, have a stack: a
diagram whose figure is the union of their figures retracted to the two halves of the cube. The
ribbons of the two diagrams that end on the common boundary are merged along chains.

## Main results

* `RibbonGraphB.Stack.isStack_diagram`: the diagram of the assembly of the ribbons and coupons
  of two diagrams with straight ends is a stack of the two diagrams.
* `RibbonGraphB.Diagram.exists_isStack`: every two composable diagrams have a stack.

The stack is built for diagrams with straight ends, which every diagram may be assumed to have
(`RibbonGraphB.Diagram.exists_isStraight`), as the diagram of an assembly of pieces
(`RibbonGraphB.Assembly`): the pieces are the ribbons of the two diagrams.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

open Chain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The retractions onto the halves of the cube -/

/-- The derivative of the retractions of the cube onto its halves: the vertical component of a
vector is halved. -/
noncomputable def squeezeL : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem squeezeL_apply (u : ℝ × ℝ × ℝ) : squeezeL u = (u.1, u.2.1, u.2.2 / 2) := by
  simp only [squeezeL, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Prod.mk.injEq, true_and]
  ring

theorem hasFDerivAt_squeeze (top : Bool) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (squeeze top) squeezeL p := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_fst.comp p hasFDerivAt_snd
  have h3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
    hasFDerivAt_snd.comp p hasFDerivAt_snd
  have h4 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => (level top + p.2.2) / 2)
      ((1 / 2 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := by
    have h5 := (h3.const_add (level top)).const_mul (1 / 2 : ℝ)
    have e : (fun p : ℝ × ℝ × ℝ => (level top + p.2.2) / 2) =
        fun p : ℝ × ℝ × ℝ => 1 / 2 * (level top + p.2.2) := by
      funext q
      ring
    rw [e]
    exact h5
  exact h1.prodMk (h2.prodMk h4)

theorem fderiv_squeeze (top : Bool) (p : ℝ × ℝ × ℝ) : fderiv ℝ (squeeze top) p = squeezeL :=
  (hasFDerivAt_squeeze top p).fderiv

theorem squeeze_injective (top : Bool) : Function.Injective (squeeze top) := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [squeeze, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : z = z' := by linarith
  rw [h1, h2, h4]

theorem squeezeL_injective : Function.Injective squeezeL := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  simp only [squeezeL_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : z = z' := by linarith
  rw [h1, h2, h4]

theorem contDiff_squeeze (top : Bool) : ContDiff ℝ ∞ (squeeze top) := by
  unfold squeeze
  fun_prop

theorem squeeze_mem_openCube (top : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    squeeze top p ∈ openCube := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨h1, ?_, ?_⟩ <;> cases top <;> simp only [squeeze, level] <;> norm_num <;> linarith

theorem hasDerivAt_squeeze_comp (top : Bool) {γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : ℝ}
    (h : HasDerivAt γ v s) : HasDerivAt (fun s => squeeze top (γ s)) (squeezeL v) s :=
  (hasFDerivAt_squeeze top (γ s)).comp_hasDerivAt s h

theorem deriv_squeeze_comp (top : Bool) {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (h : DifferentiableAt ℝ γ s) :
    deriv (fun s => squeeze top (γ s)) s = squeezeL (deriv γ s) :=
  (hasDerivAt_squeeze_comp top h.hasDerivAt).deriv

theorem fderiv_squeeze_comp (top : Bool) {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (h : DifferentiableAt ℝ κ q) :
    fderiv ℝ (fun q => squeeze top (κ q)) q = squeezeL.comp (fderiv ℝ κ q) :=
  ((hasFDerivAt_squeeze top (κ q)).comp q h.hasFDerivAt).fderiv

theorem det3_squeezeL (a b c : ℝ × ℝ × ℝ) :
    det3 (squeezeL a) (squeezeL b) (squeezeL c) = det3 a b c / 2 := by
  simp only [det3, squeezeL_apply]
  ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure under a retraction of the cube onto a half. -/
theorem Figure.map_squeeze (top : Bool) (T : Figure C) :
    T.map (squeeze top) =
      ((fun z => (squeeze top z.1, squeezeL z.2.1, squeezeL z.2.2.1, z.2.2.2)) '' T.1,
        (fun w => (squeeze top ∘ w.1, w.2)) '' T.2) := by
  unfold Figure.map
  simp only [fderiv_squeeze]

theorem IsVerticalEnd.squeeze {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ}
    (h : IsVerticalEnd γ ν e top p v) :
    IsVerticalEnd (fun s => squeeze top (γ s)) (fun s => squeezeL (ν s)) e top p v := by
  refine ⟨?_, ?_, ?_⟩
  · show RibbonGraphB.squeeze top (γ (level e)) = _
    rw [h.1]
    cases top <;> simp [RibbonGraphB.squeeze, level]
  · show squeezeL (ν (level e)) = _
    rw [h.2.1, squeezeL_apply]
    simp
  · filter_upwards [h.2.2] with s hs
    exact ⟨hs.1, hs.2.1, by rw [hs.2.2]⟩

theorem IsLegAt.squeeze (side : Bool) {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ}
    {e top : Bool} {x : ℝ} (hγ : DifferentiableAt ℝ γ (level e))
    (hκ : DifferentiableAt ℝ κ (x, level top)) (h : IsLegAt γ ν κ e top x) :
    IsLegAt (fun s => squeeze side (γ s)) (fun s => squeezeL (ν s))
      (fun q => squeeze side (κ q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨congrArg (RibbonGraphB.squeeze side) h1, ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [deriv_squeeze_comp side hγ, fderiv_squeeze_comp side hκ]
    simp only [ContinuousLinearMap.comp_apply]
    rw [← map_smul, h2, map_add, map_smul, map_smul]
  · rw [fderiv_squeeze_comp side hκ]
    simp only [ContinuousLinearMap.comp_apply]
    rw [det3_squeezeL]
    positivity

theorem linearIndependent_squeezeL {u w : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![u, w]) :
    LinearIndependent ℝ ![squeezeL u, squeezeL w] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  apply h s t
  apply squeezeL_injective
  rw [map_add, map_smul, map_smul, hst, map_zero]

/-! ### The free bases of a diagram with straight ends -/

namespace Diagram

variable {A B : Boundary C} (X : Diagram A B)

/-- The base `e` of the ribbon `r` is free and lies, straight, over the point `a` of the
boundary on the face `top`. -/
def EndsAt (r : Fin X.graph.ribbons) (e top : Bool) (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) : Prop :=
  X.graph.IsFree (r, e) ∧ a ∈ (if top then B else A).pts ∧ X.colouring.ribbon r = a.2.2.1 ∧
    a.2.2.2 = X.graph.upward (r, e) top ∧
      IsStraightEnd (X.strand r) (X.framing r) e top a.1 a.2.1

variable {X}

theorem EndsAt.strand_level {r : Fin X.graph.ribbons} {e top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : X.EndsAt r e top a) :
    X.strand r (level e) = (a.1.1, a.1.2, level top) :=
  h.2.2.2.2.isVerticalEnd.1

theorem EndsAt.unique {r : Fin X.graph.ribbons} {e top top' : Bool}
    {a a' : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : X.EndsAt r e top a) (h' : X.EndsAt r e top' a') :
    top = top' ∧ a = a' := by
  have h1 := h.strand_level.symm.trans h'.strand_level
  simp only [Prod.mk.injEq] at h1
  have ht : top = top' := level_injective h1.2.2
  subst ht
  refine ⟨rfl, ?_⟩
  cases top
  · exact A.position_injective a h.2.1 a' h'.2.1 (Prod.ext h1.1 h1.2.1)
  · exact B.position_injective a h.2.1 a' h'.2.1 (Prod.ext h1.1 h1.2.1)

theorem EndsAt.inj {r r' : Fin X.graph.ribbons} {e e' top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : X.EndsAt r e top a) (h' : X.EndsAt r' e' top a) :
    r = r' ∧ e = e' := by
  have h1 := h.strand_level.trans h'.strand_level.symm
  obtain ⟨h2, h3 | ⟨h3, -⟩⟩ := X.strand_injective r r' _ _ (level_mem_Icc e) (level_mem_Icc e') h1
  · exact ⟨h2, level_injective h3⟩
  · rw [h.1.1] at h3
    exact absurd h3 Bool.false_ne_true

theorem strand_height_mem (X : Diagram A B) (r : Fin X.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (X.strand r s).2.2 ∈ Icc (0 : ℝ) 1 := by
  by_cases hfree : ∃ e, X.graph.IsFree (r, e) ∧ s = level e
  · obtain ⟨e, hfr, rfl⟩ := hfree
    obtain ⟨top, a, -, -, -, hv⟩ := X.free_end (r, e) hfr
    have h1 : X.strand r (level e) = (a.1.1, a.1.2, level top) := hv.1
    rw [h1]
    exact level_mem_Icc top
  · push Not at hfree
    exact Ioo_subset_Icc_self (X.strand_mem_openCube r s hs hfree).2

/-- In a diagram with straight ends, a point of a ribbon on the bottom or top face is a free
base of the ribbon. -/
theorem IsStraight.exists_endsAt_of_height (hX : X.IsStraight) (r : Fin X.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {top : Bool} (h : (X.strand r s).2.2 = level top) :
    ∃ e a, s = level e ∧ X.EndsAt r e top a := by
  by_cases hfree : ∃ e, X.graph.IsFree (r, e) ∧ s = level e
  · obtain ⟨e, hfr, rfl⟩ := hfree
    obtain ⟨top', a, ha, hcol, hdir, hst⟩ := hX (r, e) hfr
    have h1 : X.strand r (level e) = (a.1.1, a.1.2, level top') := hst.isVerticalEnd.1
    rw [h1] at h
    have ht : top' = top := level_injective h
    subst ht
    exact ⟨e, a, rfl, hfr, ha, hcol, hdir, hst⟩
  · push Not at hfree
    have h1 := (X.strand_mem_openCube r s hs hfree).2
    rw [h] at h1
    exfalso
    cases top <;> simp [level] at h1

theorem IsStraight.exists_endsAt_of_isFree (hX : X.IsStraight) {r : Fin X.graph.ribbons}
    {e : Bool} (h : X.graph.IsFree (r, e)) : ∃ top a, X.EndsAt r e top a := by
  obtain ⟨top, a, ha, hcol, hdir, hst⟩ := hX (r, e) h
  exact ⟨top, a, h, ha, hcol, hdir, hst⟩

/-- In a diagram with straight ends, every point of the boundary is a free base of a ribbon. -/
theorem IsStraight.exists_endsAt (hX : X.IsStraight) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∃ r e, X.EndsAt r e top a := by
  obtain ⟨⟨r, e⟩, hfr, hpt⟩ := X.boundary_covered top a ha
  obtain ⟨top', a', h⟩ := hX.exists_endsAt_of_isFree hfr
  have h1 := h.strand_level.symm.trans hpt
  simp only [Prod.mk.injEq] at h1
  have ht : top' = top := level_injective h1.2.2
  subst ht
  have ha' : a' = a := by
    cases top'
    · exact A.position_injective a' h.2.1 a ha (Prod.ext h1.1 h1.2.1)
    · exact B.position_injective a' h.2.1 a ha (Prod.ext h1.1 h1.2.1)
  subst ha'
  exact ⟨r, e, h⟩

end Diagram

/-! ### The pieces of a stack -/

theorem fits_of_ends {P E : Type*} [Finite P] {M : Matching P} {γ : P → ℝ → E}
    (h : ∀ z, M.mate z ≠ z →
      ∀ᶠ t in 𝓝 (0 : ℝ), γ z.1 (fromEnd z.2 t) = γ (M.mate z).1 (fromEnd (M.mate z).2 (-t))) :
    M.Fits γ := by
  intro x hx
  filter_upwards [h (turn x) hx] with t ht
  rw [trav_eq_fromEnd, trav_eq_fromEnd, ← ht]
  congr 1
  rcases x with ⟨p, e⟩
  cases e <;> simp [turn, fromEnd, level, outward]

theorem periodic_fromEnd {E : Type*} {f : ℝ → E} (hf : Function.Periodic f 1) (e : Bool)
    (t : ℝ) : f (fromEnd e t) = f (fromEnd (!e) (-t)) := by
  cases e
  · have h := hf (-t)
    have e1 : fromEnd false t = -t := by simp [fromEnd, level, outward]
    have e2 : fromEnd (!false) (-t) = -t + 1 := by simp [fromEnd, level, outward]; ring
    rw [e1, e2, h]
  · have h := hf t
    have e1 : fromEnd true t = t + 1 := by simp [fromEnd, level, outward]; ring
    have e2 : fromEnd (!true) (-t) = t := by simp [fromEnd, level, outward]
    rw [e1, e2, h]

theorem exists_level_of_abs_sub_eq_one {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : |s - s'| = 1) : ∃ e, s = level e ∧ s' = level (!e) := by
  rcases abs_eq (zero_le_one' ℝ) |>.1 h with h1 | h1
  · exact ⟨true, by simp only [level, if_true]; linarith [hs.2, hs'.1],
      by simp only [level, Bool.not_true, Bool.false_eq_true, if_false]; linarith [hs.2, hs'.1]⟩
  · exact ⟨false, by simp only [level, Bool.false_eq_true, if_false]; linarith [hs.1, hs'.2],
      by simp only [level, Bool.not_false, if_true]; linarith [hs.1, hs'.2]⟩

theorem squeeze_cross {p p' : ℝ × ℝ × ℝ} (h : squeeze false p = squeeze true p') :
    p.1 = p'.1 ∧ p.2.1 = p'.2.1 ∧ p.2.2 = 1 + p'.2.2 := by
  simp only [squeeze, level, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq] at h
  exact ⟨h.1, h.2.1, by linarith [h.2.2]⟩

namespace Stack

variable {A B D : Boundary C} (F : Diagram A B) (G : Diagram B D)

/-- The pieces of the stack: the ribbons of the lower and of the upper diagram. -/
abbrev Piece : Type :=
  Fin F.graph.ribbons ⊕ Fin G.graph.ribbons

/-- The coupons of the stack: the coupons of the lower and of the upper diagram. -/
abbrev Coupon : Type :=
  Fin F.graph.coupons ⊕ Fin G.graph.coupons

/-- The core curves of the pieces, in the two halves of the cube. -/
noncomputable def curve : Piece F G → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun r s => squeeze false (F.strand r s)) (fun r s => squeeze true (G.strand r s))

/-- The framings of the pieces. -/
noncomputable def frame : Piece F G → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun r s => squeezeL (F.framing r s)) (fun r s => squeezeL (G.framing r s))

/-- The squares of the coupons, in the two halves of the cube. -/
noncomputable def plaque : Coupon F G → ℝ × ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun c q => squeeze false (F.plaque c q)) (fun c q => squeeze true (G.plaque c q))

/-- The directions of the pieces. -/
def dir : Piece F G → Bool :=
  Sum.elim F.graph.dir G.graph.dir

/-- The colours of the pieces. -/
def col : Piece F G → C :=
  Sum.elim F.colouring.ribbon G.colouring.ribbon

/-- The bases attached to the coupons. -/
def legs (κ : Coupon F G) (top : Bool) : List (Piece F G × Bool) :=
  Sum.elim (fun c => (F.graph.legs c top).map (Prod.map Sum.inl id))
    (fun c => (G.graph.legs c top).map (Prod.map Sum.inr id)) κ

/-- The colours of the coupons. -/
def arrow : Coupon F G → Arrow C :=
  Sum.elim (fun c => Arrow.mk (F.colouring.coupon c)) (fun c => Arrow.mk (G.colouring.coupon c))

/-- Two bases of pieces are joined in the stack: they are the two bases of an annulus, or a free
base of the lower diagram and a free base of the upper diagram over the same point of the common
boundary. -/
def Joined (z w : Piece F G × Bool) : Prop :=
  match z, w with
  | (Sum.inl r, e), (Sum.inl r', e') => F.graph.annular r = true ∧ r' = r ∧ e' = !e
  | (Sum.inr r, e), (Sum.inr r', e') => G.graph.annular r = true ∧ r' = r ∧ e' = !e
  | (Sum.inl r, e), (Sum.inr r', e') => ∃ a, F.EndsAt r e true a ∧ G.EndsAt r' e' false a
  | (Sum.inr r', e'), (Sum.inl r, e) => ∃ a, F.EndsAt r e true a ∧ G.EndsAt r' e' false a

variable {F G}

theorem Joined.symm {z w : Piece F G × Bool} (h : Joined F G z w) : Joined F G w z := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨h1, rfl, by simp⟩
  · exact h
  · exact h
  · obtain ⟨h1, rfl, rfl⟩ := h
    exact ⟨h1, rfl, by simp⟩

theorem Joined.unique {z w w' : Piece F G × Bool} (h : Joined F G z w) (h' : Joined F G z w') :
    w = w' := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r₁ | r₁, e₁⟩ := w <;> obtain ⟨r₂ | r₂, e₂⟩ := w'
  · obtain ⟨-, rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := h'
    rfl
  · obtain ⟨h1, -, -⟩ := h
    obtain ⟨a, h2, -⟩ := h'
    rw [h2.1.1] at h1
    exact absurd h1 Bool.false_ne_true
  · obtain ⟨h1, -, -⟩ := h'
    obtain ⟨a, h2, -⟩ := h
    rw [h2.1.1] at h1
    exact absurd h1 Bool.false_ne_true
  · obtain ⟨a, h1, h2⟩ := h
    obtain ⟨a', h1', h2'⟩ := h'
    obtain ⟨-, rfl⟩ := h1.unique h1'
    obtain ⟨rfl, rfl⟩ := h2.inj h2'
    rfl
  · obtain ⟨a, h1, h2⟩ := h
    obtain ⟨a', h1', h2'⟩ := h'
    obtain ⟨-, rfl⟩ := h2.unique h2'
    obtain ⟨rfl, rfl⟩ := h1.inj h1'
    rfl
  · obtain ⟨h1, -, -⟩ := h'
    obtain ⟨a, -, h2⟩ := h
    rw [h2.1.1] at h1
    exact absurd h1 Bool.false_ne_true
  · obtain ⟨h1, -, -⟩ := h
    obtain ⟨a, -, h2⟩ := h'
    rw [h2.1.1] at h1
    exact absurd h1 Bool.false_ne_true
  · obtain ⟨-, rfl, rfl⟩ := h
    obtain ⟨-, rfl, rfl⟩ := h'
    rfl

variable (F G)

open Classical in
/-- The base joined to a base of a piece, or the base itself if it is joined to none. -/
noncomputable def mate (z : Piece F G × Bool) : Piece F G × Bool :=
  if h : ∃ w, Joined F G z w then h.choose else z

variable {F G}

theorem mate_eq_of_joined {z w : Piece F G × Bool} (h : Joined F G z w) : mate F G z = w := by
  have h' : ∃ w, Joined F G z w := ⟨w, h⟩
  unfold mate
  rw [dif_pos h']
  exact h'.choose_spec.unique h

theorem mate_eq_self {z : Piece F G × Bool} (h : ¬∃ w, Joined F G z w) : mate F G z = z := by
  unfold mate
  rw [dif_neg h]

theorem joined_mate_of_ne {z : Piece F G × Bool} (h : mate F G z ≠ z) :
    Joined F G z (mate F G z) := by
  by_cases h' : ∃ w, Joined F G z w
  · obtain ⟨w, hw⟩ := h'
    rw [mate_eq_of_joined hw]
    exact hw
  · exact absurd (mate_eq_self h') h

theorem mate_mate (z : Piece F G × Bool) : mate F G (mate F G z) = z := by
  by_cases h' : ∃ w, Joined F G z w
  · obtain ⟨w, hw⟩ := h'
    rw [mate_eq_of_joined hw]
    exact mate_eq_of_joined hw.symm
  · rw [mate_eq_self h', mate_eq_self h']

variable (F G)

/-- The matching of the bases of the pieces of a stack. -/
noncomputable def matching : Matching (Piece F G) :=
  ⟨mate F G, mate_mate⟩

variable {F G}

theorem mem_legs_inl {r : Fin F.graph.ribbons} {e : Bool} {κ : Coupon F G} {top : Bool} :
    ((Sum.inl r, e) : Piece F G × Bool) ∈ legs F G κ top ↔
      ∃ c, κ = Sum.inl c ∧ (r, e) ∈ F.graph.legs c top := by
  rcases κ with c | c
  · constructor
    · intro h
      obtain ⟨b, hb, hbe⟩ := List.mem_map.1 h
      have h1 : b.1 = r := Sum.inl_injective (congrArg Prod.fst hbe)
      have h2 : b.2 = e := congrArg Prod.snd hbe
      exact ⟨c, rfl, by rw [← h1, ← h2]; exact hb⟩
    · rintro ⟨c', hc, h⟩
      obtain rfl := Sum.inl_injective hc
      exact List.mem_map.2 ⟨(r, e), h, rfl⟩
  · constructor
    · intro h
      obtain ⟨b, hb, hbe⟩ := List.mem_map.1 h
      have h1 : (Sum.inr b.1 : Piece F G) = Sum.inl r := congrArg Prod.fst hbe
      exact absurd h1 (by simp)
    · rintro ⟨c', hc, -⟩
      exact absurd hc (by simp)

theorem mem_legs_inr {r : Fin G.graph.ribbons} {e : Bool} {κ : Coupon F G} {top : Bool} :
    ((Sum.inr r, e) : Piece F G × Bool) ∈ legs F G κ top ↔
      ∃ c, κ = Sum.inr c ∧ (r, e) ∈ G.graph.legs c top := by
  rcases κ with c | c
  · constructor
    · intro h
      obtain ⟨b, hb, hbe⟩ := List.mem_map.1 h
      have h1 : (Sum.inl b.1 : Piece F G) = Sum.inr r := congrArg Prod.fst hbe
      exact absurd h1 (by simp)
    · rintro ⟨c', hc, -⟩
      exact absurd hc (by simp)
  · constructor
    · intro h
      obtain ⟨b, hb, hbe⟩ := List.mem_map.1 h
      have h1 : b.1 = r := Sum.inr_injective (congrArg Prod.fst hbe)
      have h2 : b.2 = e := congrArg Prod.snd hbe
      exact ⟨c, rfl, by rw [← h1, ← h2]; exact hb⟩
    · rintro ⟨c', hc, h⟩
      obtain rfl := Sum.inr_injective hc
      exact List.mem_map.2 ⟨(r, e), h, rfl⟩

/-- A point of the lower diagram and a point of the upper diagram that coincide in the stack
are free bases over the same point of the common boundary. -/
theorem cross_end (hF : F.IsStraight) (hG : G.IsStraight) {r : Fin F.graph.ribbons}
    {r' : Fin G.graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (h : squeeze false (F.strand r s) = squeeze true (G.strand r' s')) :
    ∃ e e' a, s = level e ∧ s' = level e' ∧ F.EndsAt r e true a ∧ G.EndsAt r' e' false a := by
  obtain ⟨h1, h2, h3⟩ := squeeze_cross h
  have hF1 := F.strand_height_mem r hs
  have hG1 := G.strand_height_mem r' hs'
  have h4 : (F.strand r s).2.2 = level true := by
    simp only [level, if_true]
    linarith [hF1.2, hG1.1]
  have h5 : (G.strand r' s').2.2 = level false := by
    simp only [level, Bool.false_eq_true, if_false]
    linarith [hF1.2, hG1.1]
  obtain ⟨e, a, rfl, ha⟩ := hF.exists_endsAt_of_height r hs h4
  obtain ⟨e', a', rfl, ha'⟩ := hG.exists_endsAt_of_height r' hs' h5
  rw [ha.strand_level] at h1 h2
  rw [ha'.strand_level] at h1 h2
  have haa : a = a' := B.position_injective a ha.2.1 a' ha'.2.1 (Prod.ext h1 h2)
  subst haa
  exact ⟨e, e', a, rfl, rfl, ha, ha'⟩

theorem Joined.col {z w : Piece F G × Bool} (h : Joined F G z w) :
    col F G w.1 = col F G z.1 := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨-, rfl, -⟩ := h
    rfl
  · obtain ⟨a, h1, h2⟩ := h
    exact h2.2.2.1.trans h1.2.2.1.symm
  · obtain ⟨a, h1, h2⟩ := h
    exact h1.2.2.1.trans h2.2.2.1.symm
  · obtain ⟨-, rfl, -⟩ := h
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem dir_aux {e e' d d' : Bool} (h : ((e == d) == true) = ((e' == d') == false)) :
    (d' == !e') = (d == e) := by
  cases e <;> cases e' <;> cases d <;> cases d' <;> simp_all

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem dir_aux' {e e' d d' : Bool} (h : ((e' == d') == true) = ((e == d) == false)) :
    (d' == !e') = (d == e) := by
  cases e <;> cases e' <;> cases d <;> cases d' <;> simp_all

theorem Joined.dir {z w : Piece F G × Bool} (h : Joined F G z w) :
    (dir F G w.1 == !w.2) = (dir F G z.1 == z.2) := by
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨-, rfl, rfl⟩ := h
    simp
  · obtain ⟨a, h1, h2⟩ := h
    exact dir_aux (h1.2.2.2.1.symm.trans h2.2.2.2.1)
  · obtain ⟨a, h1, h2⟩ := h
    exact dir_aux' (h1.2.2.2.1.symm.trans h2.2.2.2.1)
  · obtain ⟨-, rfl, rfl⟩ := h
    simp

/-- Two joined bases fit together: near the bases, the two pieces are parts of one curve. -/
theorem Joined.fit {z w : Piece F G × Bool} (h : Joined F G z w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), curve F G z.1 (fromEnd z.2 t) = curve F G w.1 (fromEnd w.2 (-t)) ∧
      frame F G z.1 (fromEnd z.2 t) = frame F G w.1 (fromEnd w.2 (-t)) := by
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    have := (continuous_neg (G := ℝ)).tendsto 0
    rwa [neg_zero] at this
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨h1, rfl, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := F.annular_periodic r' h1
    refine Eventually.of_forall fun t => ⟨?_, ?_⟩
    · exact congrArg (squeeze false) (periodic_fromEnd hp1 e t)
    · exact congrArg squeezeL (periodic_fromEnd hp2 e t)
  · obtain ⟨a, h1, h2⟩ := h
    filter_upwards [h1.2.2.2.2, hneg.eventually h2.2.2.2.2] with t ht ht'
    show squeeze false (F.strand r (fromEnd e t)) = squeeze true (G.strand r' (fromEnd e' (-t))) ∧
      squeezeL (F.framing r (fromEnd e t)) = squeezeL (G.framing r' (fromEnd e' (-t)))
    rw [ht.1, ht.2, ht'.1, ht'.2]
    refine ⟨?_, rfl⟩
    simp only [squeeze, level, outward, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq,
      true_and]
    ring
  · obtain ⟨a, h1, h2⟩ := h
    filter_upwards [h2.2.2.2.2, hneg.eventually h1.2.2.2.2] with t ht ht'
    show squeeze true (G.strand r (fromEnd e t)) = squeeze false (F.strand r' (fromEnd e' (-t))) ∧
      squeezeL (G.framing r (fromEnd e t)) = squeezeL (F.framing r' (fromEnd e' (-t)))
    rw [ht.1, ht.2, ht'.1, ht'.2]
    refine ⟨?_, rfl⟩
    simp only [squeeze, level, outward, Bool.false_eq_true, if_false, if_true, Prod.mk.injEq,
      true_and]
    ring
  · obtain ⟨h1, rfl, rfl⟩ := h
    obtain ⟨hp1, hp2⟩ := G.annular_periodic r' h1
    refine Eventually.of_forall fun t => ⟨?_, ?_⟩
    · exact congrArg (squeeze true) (periodic_fromEnd hp1 e t)
    · exact congrArg squeezeL (periodic_fromEnd hp2 e t)

theorem not_joined_of_mem_legs {z : Piece F G × Bool} {κ : Coupon F G} {top : Bool}
    (hz : z ∈ legs F G κ top) : ¬∃ w, Joined F G z w := by
  rintro ⟨w, hw⟩
  obtain ⟨r | r, e⟩ := z <;> obtain ⟨r' | r', e'⟩ := w
  · obtain ⟨c, -, hc⟩ := mem_legs_inl.1 hz
    exact F.graph.annular_not_leg r e c top hw.1 hc
  · obtain ⟨c, -, hc⟩ := mem_legs_inl.1 hz
    obtain ⟨a, h1, -⟩ := hw
    exact h1.1.2 c top hc
  · obtain ⟨c, -, hc⟩ := mem_legs_inr.1 hz
    obtain ⟨a, -, h2⟩ := hw
    exact h2.1.2 c top hc
  · obtain ⟨c, -, hc⟩ := mem_legs_inr.1 hz
    exact G.graph.annular_not_leg r e c top hw.1 hc

theorem outer_inl {r : Fin F.graph.ribbons} {e : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : F.EndsAt r e false a) :
    mate F G (Sum.inl r, e) = (Sum.inl r, e) ∧
      ∀ κ top, ((Sum.inl r, e) : Piece F G × Bool) ∉ legs F G κ top := by
  constructor
  · apply mate_eq_self
    rintro ⟨⟨r' | r', e'⟩, hw⟩
    · have h1 : F.graph.annular r = true := hw.1
      rw [h.1.1] at h1
      exact Bool.false_ne_true h1
    · obtain ⟨a', h1, -⟩ := hw
      exact Bool.false_ne_true (h.unique h1).1
  · intro κ top hmem
    obtain ⟨c, -, hc⟩ := mem_legs_inl.1 hmem
    exact h.1.2 c top hc

theorem outer_inr {r : Fin G.graph.ribbons} {e : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (h : G.EndsAt r e true a) :
    mate F G (Sum.inr r, e) = (Sum.inr r, e) ∧
      ∀ κ top, ((Sum.inr r, e) : Piece F G × Bool) ∉ legs F G κ top := by
  constructor
  · apply mate_eq_self
    rintro ⟨⟨r' | r', e'⟩, hw⟩
    · obtain ⟨a', -, h1⟩ := hw
      exact Bool.false_ne_true (h.unique h1).1.symm
    · have h1 : G.graph.annular r = true := hw.1
      rw [h.1.1] at h1
      exact Bool.false_ne_true h1
  · intro κ top hmem
    obtain ⟨c, -, hc⟩ := mem_legs_inr.1 hmem
    exact h.1.2 c top hc

theorem curve_injective (hF : F.IsStraight) (hG : G.IsStraight) (p p' : Piece F G) (s s' : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : curve F G p s = curve F G p' s') :
    (p = p' ∧ s = s') ∨ ∃ e e', s = level e ∧ s' = level e' ∧
      mate F G (p, e) = (p', e') ∧ (p, e) ≠ (p', e') := by
  rcases p with r | r <;> rcases p' with r' | r'
  · obtain ⟨rfl, h1 | ⟨h1, h2⟩⟩ := F.strand_injective r r' s s' hs hs' (squeeze_injective false h)
    · exact Or.inl ⟨rfl, h1⟩
    · obtain ⟨e, rfl, rfl⟩ := exists_level_of_abs_sub_eq_one hs hs' h2
      refine Or.inr ⟨e, !e, rfl, rfl, mate_eq_of_joined (F := F) (G := G)
        (z := (Sum.inl r, e)) (w := (Sum.inl r, !e)) ⟨h1, rfl, rfl⟩, ?_⟩
      simp
  · obtain ⟨e, e', a, rfl, rfl, h1, h2⟩ := cross_end hF hG hs hs' h
    refine Or.inr ⟨e, e', rfl, rfl, mate_eq_of_joined (F := F) (G := G)
      (z := (Sum.inl r, e)) (w := (Sum.inr r', e')) ⟨a, h1, h2⟩, ?_⟩
    simp
  · obtain ⟨e, e', a, rfl, rfl, h1, h2⟩ := cross_end hF hG hs' hs h.symm
    refine Or.inr ⟨e', e, rfl, rfl, mate_eq_of_joined (F := F) (G := G)
      (z := (Sum.inr r, e')) (w := (Sum.inl r', e)) ⟨a, h1, h2⟩, ?_⟩
    simp
  · obtain ⟨rfl, h1 | ⟨h1, h2⟩⟩ := G.strand_injective r r' s s' hs hs' (squeeze_injective true h)
    · exact Or.inl ⟨rfl, h1⟩
    · obtain ⟨e, rfl, rfl⟩ := exists_level_of_abs_sub_eq_one hs hs' h2
      refine Or.inr ⟨e, !e, rfl, rfl, mate_eq_of_joined (F := F) (G := G)
        (z := (Sum.inr r, e)) (w := (Sum.inr r, !e)) ⟨h1, rfl, rfl⟩, ?_⟩
      simp

theorem plaque_injective (κ κ' : Coupon F G) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : plaque F G κ q = plaque F G κ' q') : κ = κ' ∧ q = q' := by
  rcases κ with c | c <;> rcases κ' with c' | c'
  · obtain ⟨rfl, h1⟩ := F.plaque_injective c c' q q' hq hq' (squeeze_injective false h)
    exact ⟨rfl, h1⟩
  · exfalso
    have h1 := (squeeze_cross h).2.2
    have h2 := (F.plaque_mem_openCube c q hq).2.2
    have h3 := (G.plaque_mem_openCube c' q' hq').2.1
    linarith
  · exfalso
    have h1 := (squeeze_cross h.symm).2.2
    have h2 := (F.plaque_mem_openCube c' q' hq').2.2
    have h3 := (G.plaque_mem_openCube c q hq).2.1
    linarith
  · obtain ⟨rfl, h1⟩ := G.plaque_injective c c' q q' hq hq' (squeeze_injective true h)
    exact ⟨rfl, h1⟩

theorem curve_plaque (p : Piece F G) (κ : Coupon F G) (s : ℝ) (q : ℝ × ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : curve F G p s = plaque F G κ q) :
    ∃ e top, (p, e) ∈ legs F G κ top ∧ s = level e ∧ q.2 = level top := by
  rcases p with r | r <;> rcases κ with c | c
  · obtain ⟨e, top, h1, h2, h3⟩ := F.strand_plaque r c s q hs hq (squeeze_injective false h)
    exact ⟨e, top, mem_legs_inl.2 ⟨c, rfl, h1⟩, h2, h3⟩
  · exfalso
    have h1 := (squeeze_cross h).2.2
    have h2 := (F.strand_height_mem r hs).2
    have h3 := (G.plaque_mem_openCube c q hq).2.1
    linarith
  · exfalso
    have h1 := (squeeze_cross h.symm).2.2
    have h2 := (F.plaque_mem_openCube c q hq).2.2
    have h3 := (G.strand_height_mem r hs).1
    linarith
  · obtain ⟨e, top, h1, h2, h3⟩ := G.strand_plaque r c s q hs hq (squeeze_injective true h)
    exact ⟨e, top, mem_legs_inr.2 ⟨c, rfl, h1⟩, h2, h3⟩

theorem legs_attached (κ : Coupon F G) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun z x => IsLegAt (curve F G z.1) (frame F G z.1) (plaque F G κ) z.2 top x)
        (legs F G κ top) xs := by
  rcases κ with c | c
  · obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    show List.Forall₂ _ ((F.graph.legs c top).map (Prod.map Sum.inl id)) xs
    rw [List.forall₂_map_left_iff]
    exact h3.imp fun b x hb => IsLegAt.squeeze false
      (((F.strand_contDiff b.1).differentiable (by simp)) _)
      (((F.plaque_contDiff c).differentiable (by simp)) _) hb
  · obtain ⟨xs, h1, h2, h3⟩ := G.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    show List.Forall₂ _ ((G.graph.legs c top).map (Prod.map Sum.inr id)) xs
    rw [List.forall₂_map_left_iff]
    exact h3.imp fun b x hb => IsLegAt.squeeze true
      (((G.strand_contDiff b.1).differentiable (by simp)) _)
      (((G.plaque_contDiff c).differentiable (by simp)) _) hb

theorem curve_mem_openCube (hF : F.IsStraight) (hG : G.IsStraight) (p : Piece F G) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, mate F G (p, e) = (p, e) → (∀ κ top, (p, e) ∉ legs F G κ top) → s ≠ level e) :
    curve F G p s ∈ openCube := by
  rcases p with r | r
  · by_cases hfree : ∃ e, F.graph.IsFree (r, e) ∧ s = level e
    · obtain ⟨e, hfr, rfl⟩ := hfree
      obtain ⟨top, a, ha⟩ := hF.exists_endsAt_of_isFree hfr
      cases top
      · exact absurd rfl (h e (outer_inl ha).1 (outer_inl ha).2)
      · show squeeze false (F.strand r (level e)) ∈ openCube
        rw [ha.strand_level]
        refine ⟨B.mem_openSquare a ha.2.1, ?_⟩
        simp only [squeeze, level, Bool.false_eq_true, if_false, if_true, mem_Ioo]
        norm_num
    · push Not at hfree
      exact squeeze_mem_openCube false (F.strand_mem_openCube r s hs hfree)
  · by_cases hfree : ∃ e, G.graph.IsFree (r, e) ∧ s = level e
    · obtain ⟨e, hfr, rfl⟩ := hfree
      obtain ⟨top, a, ha⟩ := hG.exists_endsAt_of_isFree hfr
      cases top
      · show squeeze true (G.strand r (level e)) ∈ openCube
        rw [ha.strand_level]
        refine ⟨B.mem_openSquare a ha.2.1, ?_⟩
        simp only [squeeze, level, Bool.false_eq_true, if_false, if_true, mem_Ioo]
        norm_num
      · exact absurd rfl (h e (outer_inr ha).1 (outer_inr ha).2)
    · push Not at hfree
      exact squeeze_mem_openCube true (G.strand_mem_openCube r s hs hfree)

theorem outer_end (hF : F.IsStraight) (hG : G.IsStraight) (z : Piece F G × Bool)
    (hz : mate F G z = z) (hlegs : ∀ κ top, z ∉ legs F G κ top) :
    ∃ top, ∃ a ∈ (if top then D else A).pts, col F G z.1 = a.2.2.1 ∧
      a.2.2.2 = ((z.2 == dir F G z.1) == top) ∧
        IsVerticalEnd (curve F G z.1) (frame F G z.1) z.2 top a.1 a.2.1 := by
  obtain ⟨r | r, e⟩ := z
  · have hfr : F.graph.IsFree (r, e) := by
      refine ⟨?_, fun c top hc => hlegs (Sum.inl c) top (mem_legs_inl.2 ⟨c, rfl, hc⟩)⟩
      by_contra hann
      have hann' : F.graph.annular r = true := by simpa using hann
      have := mate_eq_of_joined (F := F) (G := G) (z := (Sum.inl r, e)) (w := (Sum.inl r, !e))
        ⟨hann', rfl, rfl⟩
      rw [hz] at this
      simp at this
    obtain ⟨top, a, ha⟩ := hF.exists_endsAt_of_isFree hfr
    cases top
    · exact ⟨false, a, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.isVerticalEnd.squeeze⟩
    · exfalso
      obtain ⟨r', e', ha'⟩ := hG.exists_endsAt false (a := a) ha.2.1
      have := mate_eq_of_joined (F := F) (G := G) (z := (Sum.inl r, e)) (w := (Sum.inr r', e'))
        ⟨a, ha, ha'⟩
      rw [hz] at this
      simp at this
  · have hfr : G.graph.IsFree (r, e) := by
      refine ⟨?_, fun c top hc => hlegs (Sum.inr c) top (mem_legs_inr.2 ⟨c, rfl, hc⟩)⟩
      by_contra hann
      have hann' : G.graph.annular r = true := by simpa using hann
      have := mate_eq_of_joined (F := F) (G := G) (z := (Sum.inr r, e)) (w := (Sum.inr r, !e))
        ⟨hann', rfl, rfl⟩
      rw [hz] at this
      simp at this
    obtain ⟨top, a, ha⟩ := hG.exists_endsAt_of_isFree hfr
    cases top
    · exfalso
      obtain ⟨r', e', ha'⟩ := hF.exists_endsAt true (a := a) ha.2.1
      have := mate_eq_of_joined (F := F) (G := G) (z := (Sum.inr r, e)) (w := (Sum.inl r', e'))
        ⟨a, ha', ha⟩
      rw [hz] at this
      simp at this
    · exact ⟨true, a, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2.isVerticalEnd.squeeze⟩

theorem boundary_covered (hF : F.IsStraight) (hG : G.IsStraight) (top : Bool)
    (a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (ha : a ∈ (if top then D else A).pts) :
    ∃ z, mate F G z = z ∧ (∀ κ top, z ∉ legs F G κ top) ∧
      curve F G z.1 (level z.2) = (a.1.1, a.1.2, level top) := by
  cases top
  · obtain ⟨r, e, h⟩ := hF.exists_endsAt false (a := a) ha
    refine ⟨(Sum.inl r, e), (outer_inl h).1, (outer_inl h).2, ?_⟩
    show squeeze false (F.strand r (level e)) = _
    rw [h.strand_level]
    simp [squeeze, level]
  · obtain ⟨r, e, h⟩ := hG.exists_endsAt true (a := a) ha
    refine ⟨(Sum.inr r, e), (outer_inr h).1, (outer_inr h).2, ?_⟩
    show squeeze true (G.strand r (level e)) = _
    rw [h.strand_level]
    simp only [squeeze, level, if_true, Prod.mk.injEq, true_and]
    norm_num

variable (F G)

/-- The assembly of the ribbons and coupons of two diagrams with straight ends, the lower one
retracted to the lower half of the cube and the upper one to the upper half. -/
noncomputable def assembly (hF : F.IsStraight) (hG : G.IsStraight) :
    Assembly A D (Piece F G) (Coupon F G) where
  M := matching F G
  dir := dir F G
  col := col F G
  legs := legs F G
  arrow := arrow F G
  curve := curve F G
  frame := frame F G
  plaque := plaque F G
  legs_nodup κ top := by
    rcases κ with c | c
    · exact (F.graph.legs_nodup c top).map (Sum.inl_injective.prodMap Function.injective_id)
    · exact (G.graph.legs_nodup c top).map (Sum.inr_injective.prodMap Function.injective_id)
  legs_disjoint κ top κ' top' hne := by
    rintro ⟨r | r, e⟩ hz hz'
    · obtain ⟨c, rfl, hc⟩ := mem_legs_inl.1 hz
      obtain ⟨c', rfl, hc'⟩ := mem_legs_inl.1 hz'
      exact F.graph.legs_disjoint c top c' top' (fun h => hne (by rw [(Prod.mk.inj h).1,
        (Prod.mk.inj h).2])) hc hc'
    · obtain ⟨c, rfl, hc⟩ := mem_legs_inr.1 hz
      obtain ⟨c', rfl, hc'⟩ := mem_legs_inr.1 hz'
      exact G.graph.legs_disjoint c top c' top' (fun h => hne (by rw [(Prod.mk.inj h).1,
        (Prod.mk.inj h).2])) hc hc'
  legs_unmatched κ top z hz := mate_eq_self (not_joined_of_mem_legs hz)
  mate_col z := by
    by_cases h : mate F G z = z
    · show col F G (mate F G z).1 = _
      rw [h]
    · exact (joined_mate_of_ne h).col
  mate_dir z h := (joined_mate_of_ne h).dir
  arrow_left κ := by
    rcases κ with c | c
    · show F.graph.baseColour F.colouring.ribbon c false =
        tensorList (((F.graph.legs c false).map (Prod.map Sum.inl id)).map _)
      rw [List.map_map]
      rfl
    · show G.graph.baseColour G.colouring.ribbon c false =
        tensorList (((G.graph.legs c false).map (Prod.map Sum.inr id)).map _)
      rw [List.map_map]
      rfl
  arrow_right κ := by
    rcases κ with c | c
    · show F.graph.baseColour F.colouring.ribbon c true =
        tensorList (((F.graph.legs c true).map (Prod.map Sum.inl id)).map _)
      rw [List.map_map]
      rfl
    · show G.graph.baseColour G.colouring.ribbon c true =
        tensorList (((G.graph.legs c true).map (Prod.map Sum.inr id)).map _)
      rw [List.map_map]
      rfl
  curve_contDiff p := by
    rcases p with r | r
    · exact (contDiff_squeeze false).comp (F.strand_contDiff r)
    · exact (contDiff_squeeze true).comp (G.strand_contDiff r)
  frame_contDiff p := by
    rcases p with r | r
    · exact squeezeL.contDiff.comp (F.framing_contDiff r)
    · exact squeezeL.contDiff.comp (G.framing_contDiff r)
  plaque_contDiff κ := by
    rcases κ with c | c
    · exact (contDiff_squeeze false).comp (F.plaque_contDiff c)
    · exact (contDiff_squeeze true).comp (G.plaque_contDiff c)
  fits_curve := fits_of_ends (M := matching F G) fun z hz =>
    (joined_mate_of_ne hz).fit.mono fun _ ht => ht.1
  fits_frame := fits_of_ends (M := matching F G) fun z hz =>
    (joined_mate_of_ne hz).fit.mono fun _ ht => ht.2
  independent p s hs := by
    rcases p with r | r
    · show LinearIndependent ℝ ![deriv (fun s => squeeze false (F.strand r s)) s,
        squeezeL (F.framing r s)]
      rw [deriv_squeeze_comp false (((F.strand_contDiff r).differentiable (by simp)) s)]
      exact linearIndependent_squeezeL (F.framing_independent r s hs)
    · show LinearIndependent ℝ ![deriv (fun s => squeeze true (G.strand r s)) s,
        squeezeL (G.framing r s)]
      rw [deriv_squeeze_comp true (((G.strand_contDiff r).differentiable (by simp)) s)]
      exact linearIndependent_squeezeL (G.framing_independent r s hs)
  curve_injective := curve_injective hF hG
  plaque_upward κ q hq := by
    rcases κ with c | c
    · show 0 < (fderiv ℝ (fun q => squeeze false (F.plaque c q)) q (0, 1)).2.2
      rw [fderiv_squeeze_comp false (((F.plaque_contDiff c).differentiable (by simp)) q)]
      simp only [ContinuousLinearMap.comp_apply, squeezeL_apply]
      exact div_pos (F.plaque_upward c q hq) two_pos
    · show 0 < (fderiv ℝ (fun q => squeeze true (G.plaque c q)) q (0, 1)).2.2
      rw [fderiv_squeeze_comp true (((G.plaque_contDiff c).differentiable (by simp)) q)]
      simp only [ContinuousLinearMap.comp_apply, squeezeL_apply]
      exact div_pos (G.plaque_upward c q hq) two_pos
  plaque_immersion κ q hq := by
    rcases κ with c | c
    · show Function.Injective (fderiv ℝ (fun q => squeeze false (F.plaque c q)) q)
      rw [fderiv_squeeze_comp false (((F.plaque_contDiff c).differentiable (by simp)) q)]
      exact squeezeL_injective.comp (F.plaque_immersion c q hq)
    · show Function.Injective (fderiv ℝ (fun q => squeeze true (G.plaque c q)) q)
      rw [fderiv_squeeze_comp true (((G.plaque_contDiff c).differentiable (by simp)) q)]
      exact squeezeL_injective.comp (G.plaque_immersion c q hq)
  plaque_injective := plaque_injective
  plaque_mem_openCube κ q hq := by
    rcases κ with c | c
    · exact squeeze_mem_openCube false (F.plaque_mem_openCube c q hq)
    · exact squeeze_mem_openCube true (G.plaque_mem_openCube c q hq)
  curve_plaque := curve_plaque
  legs_attached := legs_attached
  curve_mem_openCube := curve_mem_openCube hF hG
  outer_end := outer_end hF hG
  boundary_covered := boundary_covered hF hG

variable {F G} in
/-- The diagram of the assembly of the ribbons and coupons of two diagrams with straight ends is
a stack of the two diagrams. -/
theorem isStack_diagram (hF : F.IsStraight) (hG : G.IsStraight) :
    F.IsStack G (assembly F G hF hG).diagram := by
  unfold Diagram.IsStack
  rw [Assembly.figure_diagram, Figure.map_squeeze, Figure.map_squeeze]
  constructor
  · ext w
    constructor
    · rintro ⟨p, s, hs, a, ha, b, hb, c, rfl⟩
      rcases p with r | r
      · refine Or.inl ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        show _ = (squeeze false (F.strand r s),
          (a * outward (F.graph.dir r)) • deriv (fun s => squeeze false (F.strand r s)) s,
          b • squeezeL (F.framing r s) + c • deriv (fun s => squeeze false (F.strand r s)) s,
          F.colouring.ribbon r)
        rw [deriv_squeeze_comp false (((F.strand_contDiff r).differentiable (by simp)) s)]
        simp only [map_add, map_smul]
      · refine Or.inr ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        show _ = (squeeze true (G.strand r s),
          (a * outward (G.graph.dir r)) • deriv (fun s => squeeze true (G.strand r s)) s,
          b • squeezeL (G.framing r s) + c • deriv (fun s => squeeze true (G.strand r s)) s,
          G.colouring.ribbon r)
        rw [deriv_squeeze_comp true (((G.strand_contDiff r).differentiable (by simp)) s)]
        simp only [map_add, map_smul]
    · rintro (⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩ |
        ⟨z, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩)
      · refine ⟨Sum.inl r, s, hs, a, ha, b, hb, c, ?_⟩
        show _ = (squeeze false (F.strand r s),
          (a * outward (F.graph.dir r)) • deriv (fun s => squeeze false (F.strand r s)) s,
          b • squeezeL (F.framing r s) + c • deriv (fun s => squeeze false (F.strand r s)) s,
          F.colouring.ribbon r)
        rw [deriv_squeeze_comp false (((F.strand_contDiff r).differentiable (by simp)) s)]
        simp only [map_add, map_smul]
      · refine ⟨Sum.inr r, s, hs, a, ha, b, hb, c, ?_⟩
        show _ = (squeeze true (G.strand r s),
          (a * outward (G.graph.dir r)) • deriv (fun s => squeeze true (G.strand r s)) s,
          b • squeezeL (G.framing r s) + c • deriv (fun s => squeeze true (G.strand r s)) s,
          G.colouring.ribbon r)
        rw [deriv_squeeze_comp true (((G.strand_contDiff r).differentiable (by simp)) s)]
        simp only [map_add, map_smul]
  · ext w
    constructor
    · rintro ⟨κ, rfl⟩
      rcases κ with c | c
      · exact Or.inl ⟨_, ⟨c, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, ⟨c, rfl⟩, rfl⟩
    · rintro (⟨z, ⟨c, rfl⟩, rfl⟩ | ⟨z, ⟨c, rfl⟩, rfl⟩)
      · exact ⟨Sum.inl c, rfl⟩
      · exact ⟨Sum.inr c, rfl⟩

end Stack

/-- Every two composable diagrams have a stack: a diagram whose figure is the union of the
figure of the first, retracted to the lower half of the cube, and of the figure of the second,
retracted to the upper half. -/
theorem Diagram.exists_isStack {A B D : Boundary C} (F : Diagram A B) (G : Diagram B D) :
    ∃ H : Diagram A D, F.IsStack G H := by
  obtain ⟨F', hF', hFs⟩ := F.exists_isStraight
  obtain ⟨G', hG', hGs⟩ := G.exists_isStraight
  refine ⟨(Stack.assembly F' G' hFs hGs).diagram, ?_⟩
  have h := Stack.isStack_diagram hFs hGs
  unfold Diagram.IsStack at h ⊢
  rwa [← hF', ← hG']

end RibbonGraphB
