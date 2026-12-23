/-
Isotopies of stacks of coloured ribbon diagrams over the square: an isotopy of one of two
stacked diagrams gives an isotopy of the stack.
-/
import Canon.Lemmas.Export.Skein.DeformedStack
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Isotopies of stacks

Stacking two ribbon diagrams retracts them to the two halves of the cube.  An isotopy of one of
the two diagrams by maps of space, conjugated by the retraction onto its half, is an isotopy of the
stack: it does not move the other half.  A deformation of one of the two diagrams through ribbon
diagrams deforms the stack.

* `RibbonGraphB.squeezeConj`: a deformation of space conjugated by the retraction of the cube
  onto one of its halves.
* `RibbonGraphB.Diagram.IsotopicB.stack_left`, `RibbonGraphB.Diagram.IsotopicB.stack_right`: the
  stacks of isotopic diagrams with a fixed diagram are isotopic.
-/

open CategoryTheory MonoidalCategory Set Filter FurtherNotions.CouponTurn
open scoped Topology ContDiff

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### Conjugation by the retraction onto a half of the cube -/

/-- The inverse of the retraction of the cube onto its upper half (`top = true`) or its lower
half (`top = false`): the height `t` becomes `2 * t - 1` or `2 * t`. -/
def unsqueeze (top : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, 2 * p.2.2 - level top)

/-- The retraction onto a half of the cube undoes its inverse. -/
theorem squeeze_unsqueeze (top : Bool) (p : ℝ × ℝ × ℝ) : squeeze top (unsqueeze top p) = p := by
  obtain ⟨x, y, z⟩ := p
  simp only [squeeze, unsqueeze, Prod.mk.injEq, true_and]
  ring

/-- The inverse of the retraction onto a half of the cube undoes the retraction. -/
theorem unsqueeze_squeeze (top : Bool) (p : ℝ × ℝ × ℝ) : unsqueeze top (squeeze top p) = p := by
  obtain ⟨x, y, z⟩ := p
  simp only [squeeze, unsqueeze, Prod.mk.injEq, true_and]
  ring

/-- The inverse of the retraction onto a half of the cube is smooth. -/
theorem contDiff_unsqueeze (top : Bool) : ContDiff ℝ ∞ (unsqueeze top) := by
  unfold unsqueeze
  fun_prop

/-- A deformation `H` of space, conjugated by the retraction of the cube onto one of its halves:
it moves this half as `H` moves the cube. -/
noncomputable def squeezeConj (top : Bool) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeeze top (H t (unsqueeze top p))

variable {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {t : ℝ}

/-- The conjugate of a jointly smooth deformation is jointly smooth. -/
theorem contDiff_squeezeConj (top : Bool)
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => squeezeConj top H z.1 z.2 :=
  (contDiff_squeeze top).comp
    (hH.comp (contDiff_fst.prodMk ((contDiff_unsqueeze top).comp contDiff_snd)))

/-- A jointly smooth deformation is smooth at every time. -/
theorem contDiff_slice (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (t : ℝ) :
    ContDiff ℝ ∞ (H t) :=
  hH.comp (contDiff_const.prodMk contDiff_id)

/-- The conjugate of a deformation that starts at the identity starts at the identity. -/
theorem squeezeConj_zero (top : Bool) (h0 : ∀ p, H 0 p = p) (p : ℝ × ℝ × ℝ) :
    squeezeConj top H 0 p = p := by
  rw [squeezeConj, h0, squeeze_unsqueeze]

/-- The conjugated deformation moves a retracted point as the deformation moves the point. -/
theorem squeezeConj_squeeze (top : Bool) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ)
    (p : ℝ × ℝ × ℝ) : squeezeConj top H t (squeeze top p) = squeeze top (H t p) := by
  rw [squeezeConj, unsqueeze_squeeze]

/-- The interior of the cube is the open cube. -/
theorem interior_cube_subset_openCube : interior (Icc (0 : ℝ × ℝ × ℝ) 1) ⊆ openCube := by
  rw [cube_eq_prod, interior_prod_eq, interior_prod_eq, interior_Icc]
  rintro ⟨x, y, z⟩ ⟨h1, h2, h3⟩
  exact ⟨⟨h1, h2⟩, h3⟩

/-- A point whose preimage under the retraction onto a half of the cube is in the open cube is
in the open cube. -/
theorem mem_openCube_of_unsqueeze {top : Bool} {p : ℝ × ℝ × ℝ}
    (h : unsqueeze top p ∈ openCube) : p ∈ openCube := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, ?_⟩ <;> cases top <;> simp only [unsqueeze, level] at h2 h3 <;>
    norm_num at h2 h3 ⊢ <;> linarith

/-- The conjugate of a deformation that is fixed outside the open cube is fixed outside the open
cube. -/
theorem squeezeConj_of_notMem (top : Bool) (hfix : ∀ q ∉ openCube, H t q = q) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ openCube) : squeezeConj top H t p = p := by
  rw [squeezeConj, hfix _ fun h => hp (mem_openCube_of_unsqueeze h), squeeze_unsqueeze]

/-- The closed half of space that the retraction of the cube onto the other half does not
reach in its interior: the heights at least `1 / 2` for the lower half (`top = false`) and at
most `1 / 2` for the upper half (`top = true`). -/
def farHalf (top : Bool) : Set (ℝ × ℝ × ℝ) :=
  {p | if top then p.2.2 ≤ 1 / 2 else 1 / 2 ≤ p.2.2}

/-- The retraction onto the other half of the cube carries the heights between `0` and `1`
into the far half of space. -/
theorem squeeze_other_mem_farHalf (top : Bool) {q : ℝ × ℝ × ℝ} (hq : q.2.2 ∈ Icc (0 : ℝ) 1) :
    squeeze (!top) q ∈ farHalf top := by
  cases top <;> simp only [farHalf, squeeze, level, mem_ofPred_eq] <;> norm_num <;>
    linarith [hq.1, hq.2]

/-- The conjugate of a deformation that is fixed outside the open cube does not move the far
half of space. -/
theorem squeezeConj_of_mem_farHalf (top : Bool) (hfix : ∀ q ∉ openCube, H t q = q)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ farHalf top) : squeezeConj top H t p = p := by
  rw [squeezeConj, hfix, squeeze_unsqueeze]
  rintro ⟨-, h2, h3⟩
  cases top <;> simp only [farHalf, mem_ofPred_eq] at hp <;>
    simp only [unsqueeze, level] at h2 h3 <;> norm_num at hp h2 h3 <;> linarith

/-- The far half of space is the closure of its interior, an open half of space. -/
theorem farHalf_subset_closure (top : Bool) :
    farHalf top ⊆ closure {p : ℝ × ℝ × ℝ | if top then p.2.2 < 1 / 2 else 1 / 2 < p.2.2} := by
  have hopen : IsOpenMap fun p : ℝ × ℝ × ℝ => p.2.2 := isOpenMap_snd.comp isOpenMap_snd
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.snd
  cases top
  · have e := hopen.preimage_closure_eq_closure_preimage hcont (Ioi (1 / 2 : ℝ))
    rw [closure_Ioi] at e
    intro p hp
    have hp' : (1 / 2 : ℝ) ≤ p.2.2 := by simpa [farHalf] using hp
    have h1 : p ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ici (1 / 2 : ℝ) := hp'
    rw [e] at h1
    have hsub : (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Ioi (1 / 2 : ℝ) ⊆
        {p : ℝ × ℝ × ℝ | if false = true then p.2.2 < 1 / 2 else 1 / 2 < p.2.2} := by
      intro q hq
      show if false = true then q.2.2 < 1 / 2 else 1 / 2 < q.2.2
      rw [if_neg Bool.false_ne_true]
      exact hq
    exact closure_mono hsub h1
  · have e := hopen.preimage_closure_eq_closure_preimage hcont (Iio (1 / 2 : ℝ))
    rw [closure_Iio] at e
    intro p hp
    have hp' : p.2.2 ≤ (1 / 2 : ℝ) := by simpa [farHalf] using hp
    have h1 : p ∈ (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Iic (1 / 2 : ℝ) := hp'
    rw [e] at h1
    have hsub : (fun p : ℝ × ℝ × ℝ => p.2.2) ⁻¹' Iio (1 / 2 : ℝ) ⊆
        {p : ℝ × ℝ × ℝ | if true = true then p.2.2 < 1 / 2 else 1 / 2 < p.2.2} := by
      intro q hq
      show if true = true then q.2.2 < 1 / 2 else 1 / 2 < q.2.2
      rw [if_pos rfl]
      exact hq
    exact closure_mono hsub h1

/-- The derivative of the conjugate of a smooth deformation that is fixed outside the open cube
is the identity on the far half of space. -/
theorem fderiv_squeezeConj_of_mem_farHalf (top : Bool)
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2)
    (hfix : ∀ q ∉ openCube, H t q = q) {p : ℝ × ℝ × ℝ} (hp : p ∈ farHalf top) :
    fderiv ℝ (squeezeConj top H t) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
  have hf : ContDiff ℝ ∞ (squeezeConj top H t) := contDiff_slice (contDiff_squeezeConj top hH) t
  have hc : Continuous (fderiv ℝ (squeezeConj top H t)) := hf.continuous_fderiv (by simp)
  have hclosed : IsClosed {p : ℝ × ℝ × ℝ |
      fderiv ℝ (squeezeConj top H t) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)} :=
    isClosed_eq hc continuous_const
  have hU : IsOpen {p : ℝ × ℝ × ℝ | if top then p.2.2 < 1 / 2 else 1 / 2 < p.2.2} := by
    cases top
    · simpa using isOpen_lt continuous_const continuous_snd.snd
    · simpa using isOpen_lt continuous_snd.snd continuous_const
  have hsub : {p : ℝ × ℝ × ℝ | if top then p.2.2 < 1 / 2 else 1 / 2 < p.2.2} ⊆
      {p : ℝ × ℝ × ℝ |
        fderiv ℝ (squeezeConj top H t) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)} := by
    intro q hq
    have hev : squeezeConj top H t =ᶠ[𝓝 q] id := by
      filter_upwards [hU.mem_nhds hq] with q' hq'
      refine squeezeConj_of_mem_farHalf top hfix ?_
      cases top
      · have h1 : (1 / 2 : ℝ) < q'.2.2 := by simpa using hq'
        simpa [farHalf] using h1.le
      · have h1 : q'.2.2 < (1 / 2 : ℝ) := by simpa using hq'
        simpa [farHalf] using h1.le
    show fderiv ℝ (squeezeConj top H t) q = _
    rw [hev.fderiv_eq, fderiv_id]
  exact closure_minimal hsub hclosed (farHalf_subset_closure top hp)

/-! ### Figures under the conjugated deformation -/

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of an image of a figure is the image under the composite map, when both maps are
differentiable. -/
theorem Figure.map_map {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (T : Figure C) : (T.map f).map g = T.map (g ∘ f) := by
  refine Prod.ext ?_ ?_
  · show (fun z => (g z.1, fderiv ℝ g z.1 z.2.1, fderiv ℝ g z.1 z.2.2.1, z.2.2.2)) ''
        ((fun z => (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)) '' T.1) =
      (fun z => ((g ∘ f) z.1, fderiv ℝ (g ∘ f) z.1 z.2.1, fderiv ℝ (g ∘ f) z.1 z.2.2.1,
        z.2.2.2)) '' T.1
    rw [image_image]
    refine image_congr fun z _ => ?_
    rw [fderiv_comp z.1 (hg (f z.1)) (hf z.1)]
    rfl
  · show (fun w => (g ∘ w.1, w.2)) '' ((fun w => (f ∘ w.1, w.2)) '' T.2) =
      (fun w => ((g ∘ f) ∘ w.1, w.2)) '' T.2
    rw [image_image]
    rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A map of space that fixes the points of a figure, with the identity as derivative at the
points of its ribbons, does not change the figure. -/
theorem Figure.map_eq_self {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T : Figure C}
    (h1 : ∀ z ∈ T.1, f z.1 = z.1 ∧ fderiv ℝ f z.1 = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))
    (h2 : ∀ w ∈ T.2, ∀ q, f (w.1 q) = w.1 q) : T.map f = T := by
  refine Prod.ext ?_ ?_
  · show (fun z => (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)) '' T.1 = T.1
    have e : ∀ z ∈ T.1,
        (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2) = id z := by
      intro z hz
      rw [(h1 z hz).1, (h1 z hz).2]
      rfl
    rw [image_congr e, image_id]
  · show (fun w => (f ∘ w.1, w.2)) '' T.2 = T.2
    have e : ∀ w ∈ T.2, (f ∘ w.1, w.2) = id w := by
      intro w hw
      have e1 : f ∘ w.1 = w.1 := funext fun q => h2 w hw q
      rw [e1]
      rfl
    rw [image_congr e, image_id]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a figure that is the union of two figures. -/
theorem Figure.map_union {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {T U V : Figure C}
    (h1 : V.1 = T.1 ∪ U.1) (h2 : V.2 = T.2 ∪ U.2) :
    (V.map f).1 = (T.map f).1 ∪ (U.map f).1 ∧ (V.map f).2 = (T.map f).2 ∪ (U.map f).2 := by
  constructor
  · show _ '' V.1 = _ '' T.1 ∪ _ '' U.1
    rw [h1, image_union]
  · show _ '' V.2 = _ '' T.2 ∪ _ '' U.2
    rw [h2, image_union]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The conjugated deformation moves the retracted figure as the deformation moves the
figure. -/
theorem Figure.map_squeezeConj (top : Bool)
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2) (t : ℝ) (T : Figure C) :
    (T.map (squeeze top)).map (squeezeConj top H t) = (T.map (H t)).map (squeeze top) := by
  have hs : Differentiable ℝ (squeeze top) := (contDiff_squeeze top).differentiable (by simp)
  have hc : Differentiable ℝ (squeezeConj top H t) :=
    (contDiff_slice (contDiff_squeezeConj top hH) t).differentiable (by simp)
  have hd : Differentiable ℝ (H t) := (contDiff_slice hH t).differentiable (by simp)
  rw [Figure.map_map hs hc, Figure.map_map hd hs]
  congr 1
  funext p
  exact squeezeConj_squeeze top H t p

namespace Diagram

variable {A B : Boundary C}

/-- The conjugated deformation does not move the figure of a diagram retracted to the other
half of the cube. -/
theorem map_squeezeConj_figure_other (X : Diagram A B) (top : Bool)
    (hH : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => H z.1 z.2)
    (hfix : ∀ q ∉ openCube, H t q = q) :
    (X.figure.map (squeeze (!top))).map (squeezeConj top H t) = X.figure.map (squeeze (!top)) := by
  refine Figure.map_eq_self ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hmem : squeeze (!top) z.1 ∈ farHalf top :=
      squeeze_other_mem_farHalf top
        (X.mem_openSquare_and_mem_Icc_of_mem_support (X.fst_mem_support_of_mem_figure hz)).2
    exact ⟨squeezeConj_of_mem_farHalf top hfix hmem,
      fderiv_squeezeConj_of_mem_farHalf top hH hfix hmem⟩
  · rintro _ ⟨w, hw, rfl⟩ q
    exact squeezeConj_of_mem_farHalf top hfix (squeeze_other_mem_farHalf top
      (X.mem_openSquare_and_mem_Icc_of_mem_support (X.apply_mem_support_of_mem_figure hw q)).2)

/-- The points of a diagram are the points of the ribbons and of the squares of its figure. -/
theorem mem_support_iff_figure (X : Diagram A B) {p : ℝ × ℝ × ℝ} :
    p ∈ X.support ↔ (∃ z ∈ X.figure.1, z.1 = p) ∨ ∃ w ∈ X.figure.2, ∃ q, w.1 q = p := by
  constructor
  · rintro (hp | hp)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact Or.inl ⟨_, ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
      exact Or.inr ⟨_, ⟨c, rfl⟩, ⟨q, hq⟩, rfl⟩
  · rintro (⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩)
    · exact X.fst_mem_support_of_mem_figure hz
    · exact X.apply_mem_support_of_mem_figure hw q

/-- The points of a diagram whose figure is the image of the figure of another diagram are the
images of the points of that diagram. -/
theorem support_eq_image_of_figure_eq {A' B' : Boundary C} (X : Diagram A B) (E : Diagram A' B')
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (h : E.figure = X.figure.map f) : E.support = f '' X.support := by
  ext p
  rw [mem_support_iff_figure, h]
  constructor
  · rintro (⟨_, ⟨z, hz, rfl⟩, rfl⟩ | ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩)
    · exact ⟨z.1, X.fst_mem_support_of_mem_figure hz, rfl⟩
    · exact ⟨w.1 q, X.apply_mem_support_of_mem_figure hw q, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rcases X.mem_support_iff_figure.1 hx with ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩
    · exact Or.inl ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨w, hw, rfl⟩, q, rfl⟩

/-- The points of a stack of two diagrams are the points of the two diagrams, retracted to the
two halves of the cube. -/
theorem IsStack.support_eq {D : Boundary C} {F : Diagram A B} {G : Diagram B D}
    {S : Diagram A D} (h : F.IsStack G S) :
    S.support = squeeze false '' F.support ∪ squeeze true '' G.support := by
  ext p
  rw [mem_support_iff_figure, h.1, h.2]
  constructor
  · rintro (⟨z, hz | hz, rfl⟩ | ⟨w, hw | hw, q, rfl⟩)
    · obtain ⟨z', hz', rfl⟩ := hz
      exact Or.inl ⟨z'.1, F.fst_mem_support_of_mem_figure hz', rfl⟩
    · obtain ⟨z', hz', rfl⟩ := hz
      exact Or.inr ⟨z'.1, G.fst_mem_support_of_mem_figure hz', rfl⟩
    · obtain ⟨w', hw', rfl⟩ := hw
      exact Or.inl ⟨w'.1 q, F.apply_mem_support_of_mem_figure hw' q, rfl⟩
    · obtain ⟨w', hw', rfl⟩ := hw
      exact Or.inr ⟨w'.1 q, G.apply_mem_support_of_mem_figure hw' q, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · rcases F.mem_support_iff_figure.1 hx with ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩
      · exact Or.inl ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inl ⟨w, hw, rfl⟩, q, rfl⟩
    · rcases G.mem_support_iff_figure.1 hx with ⟨z, hz, rfl⟩ | ⟨w, hw, q, rfl⟩
      · exact Or.inl ⟨_, Or.inr ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inr ⟨_, Or.inr ⟨w, hw, rfl⟩, q, rfl⟩

/-- A point of a diagram on the bottom or top face of the cube lies over a point of its bottom
or top. -/
theorem exists_pt_of_mem_support (X : Diagram A B) (top : Bool) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ X.support) (h : q.2.2 = level top) :
    ∃ a ∈ (if top then B else A).pts, q = (a.1.1, a.1.2, level top) := by
  have hnot : q ∉ openCube := by
    rintro ⟨-, h1, h2⟩
    rw [h] at h1 h2
    cases top <;> simp [level] at h1 h2
  rcases hq with hq | hq
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hq
    by_cases hfree : ∀ e, X.graph.IsFree (r, e) → s ≠ level e
    · exact absurd (X.strand_mem_openCube r s hs hfree) hnot
    · push Not at hfree
      obtain ⟨e, he, rfl⟩ := hfree
      obtain ⟨top', a, ha, -, -, hv⟩ := X.free_end (r, e) he
      have h1 : X.strand r (level e) = (a.1.1, a.1.2, level top') := hv.1
      rw [h1] at h ⊢
      have h2 : top' = top := level_injective h
      subst h2
      exact ⟨a, ha, rfl⟩
  · obtain ⟨c, q', hq', rfl⟩ := mem_iUnion.1 hq
    exact absurd (X.plaque_mem_openCube c q' hq') hnot

/-- The point of the bottom or top face of the cube over a point of the bottom or top of a
diagram is a point of the diagram. -/
theorem pt_mem_support (X : Diagram A B) (top : Bool) {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then B else A).pts) : (a.1.1, a.1.2, level top) ∈ X.support := by
  obtain ⟨b, -, hb⟩ := X.boundary_covered top a ha
  rw [← hb]
  exact X.strand_mem_support b.1 (level_mem_Icc b.2)

end Diagram

/-! ### Injectivity of the conjugated deformation -/

/-- The conjugated deformation is injective on the union of a set retracted to its half of the
cube, on which the deformation is injective, and a set retracted to the other half, which it
does not move, if a moved point of the first that meets a point of the second is that point. -/
theorem injOn_squeezeConj (top : Bool) {X Y : Set (ℝ × ℝ × ℝ)} (hX : InjOn (H t) X)
    (hfix : ∀ y ∈ Y, squeezeConj top H t (squeeze (!top) y) = squeeze (!top) y)
    (hcross : ∀ x ∈ X, ∀ y ∈ Y, squeeze top (H t x) = squeeze (!top) y →
      squeeze top x = squeeze (!top) y) :
    InjOn (squeezeConj top H t) (squeeze top '' X ∪ squeeze (!top) '' Y) := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩) _ (⟨x', hx', rfl⟩ | ⟨y', hy', rfl⟩) h
  · rw [squeezeConj_squeeze, squeezeConj_squeeze] at h
    rw [hX hx hx' (squeeze_injective top h)]
  · rw [squeezeConj_squeeze, hfix y' hy'] at h
    exact hcross x hx y' hy' h
  · rw [squeezeConj_squeeze, hfix y hy] at h
    exact (hcross x' hx' y hy h.symm).symm
  · rw [hfix y hy, hfix y' hy'] at h
    exact h

/-- A point of the moved set, retracted to its half of the cube, that the deformation carries to
a point of the other set, retracted to the other half, is that point: both lie on the common
face, over a common point, which the deformation does not move. -/
theorem squeeze_eq_of_cross (top : Bool) {X Y : Set (ℝ × ℝ × ℝ)} (hX : InjOn (H t) X)
    (hXh : ∀ x ∈ X, (H t x).2.2 ∈ Icc (0 : ℝ) 1) (hYh : ∀ y ∈ Y, y.2.2 ∈ Icc (0 : ℝ) 1)
    (hjunc : ∀ y ∈ Y, y.2.2 = level top → (y.1, y.2.1, level (!top)) ∈ X)
    (hfix : ∀ q ∉ openCube, H t q = q) {x y : ℝ × ℝ × ℝ} (hx : x ∈ X) (hy : y ∈ Y)
    (h : squeeze top (H t x) = squeeze (!top) y) : squeeze top x = squeeze (!top) y := by
  simp only [squeeze, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hxh := hXh x hx
  have hyh := hYh y hy
  have h4 : (H t x).2.2 = level (!top) ∧ y.2.2 = level top := by
    cases top <;> simp only [level, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      if_false, if_true] at h3 ⊢ <;> constructor <;> linarith [hxh.1, hxh.2, hyh.1, hyh.2]
  have hP : (y.1, y.2.1, level (!top)) ∈ X := hjunc y hy h4.2
  have hPfix : H t (y.1, y.2.1, level (!top)) = (y.1, y.2.1, level (!top)) := by
    refine hfix _ ?_
    rintro ⟨-, h5, h6⟩
    cases top <;> simp [level] at h5 h6
  have hHx : H t x = (y.1, y.2.1, level (!top)) := Prod.ext h1 (Prod.ext h2 h4.1)
  have hxP : x = (y.1, y.2.1, level (!top)) := hX hx hP (hHx.trans hPfix.symm)
  rw [hxP]
  obtain ⟨y1, y2, y3⟩ := y
  simp only at h4
  rw [h4.2]
  simp only [squeeze, Prod.mk.injEq, true_and]
  ring

/-! ### Isotopies of stacks -/

namespace Diagram

variable {A B D : Boundary C}

/-- Stacks of diagrams that differ by the parameters of their coupons only differ by these parameters
only. -/
theorem IsStack.forgetParameters_eq {F F' : Diagram A B} {G G' : Diagram B D} {S S' : Diagram A D}
    (h : F.IsStack G S) (h' : F'.IsStack G' S')
    (hF : forgetParameters F.figure = forgetParameters F'.figure)
    (hG : forgetParameters G.figure = forgetParameters G'.figure) :
    forgetParameters S.figure = forgetParameters S'.figure := by
  have key : ∀ {F : Diagram A B} {G : Diagram B D} {S : Diagram A D}, F.IsStack G S →
      forgetParameters S.figure = Figure.map (squeeze false) (forgetParameters F.figure) ⊔
        Figure.map (squeeze true) (forgetParameters G.figure) := fun h => by
    rw [← forgetParameters_map, ← forgetParameters_map, ← forgetParameters_sup]
    exact congrArg forgetParameters (Prod.ext h.1 h.2)
  rw [key h, key h', hF, hG]

/-- **An isotopy of the lower diagram of a stack is an isotopy of the stack.**  If `F` is
isotopic to `F'`, every stack of `F` below `G` is isotopic to every stack of `F'` below `G`: the
isotopy is conjugated by the retraction of the cube onto its lower half. -/
theorem IsotopicB.stack_left {F F' : Diagram A B} {G : Diagram B D} {S S' : Diagram A D}
    (h : F.IsotopicB F') (hS : F.IsStack G S) (hS' : F'.IsStack G S') : S.IsotopicB S' := by
  obtain ⟨H, hH, h0, ⟨K, -, hK, hKfix⟩, hmid, hend⟩ | ⟨E, E', hE, hEE', hE'⟩ := h
  swap
  · exact Or.inr (Export.exists_isDeformationStep_stack_left hEE'
      (Export.isStack_congr hE.symm rfl hS) (Export.isStack_congr hE'.symm rfl hS'))
  have hfix : ∀ t, ∀ q ∉ openCube, H t q = q := fun t q hq =>
    hKfix t q fun hq' => hq (interior_cube_subset_openCube (interior_mono hK hq'))
  -- the figure of the stack under the conjugated deformation
  have hfig : ∀ t, ∀ E : Diagram A B, E.figure = F.figure.map (H t) → ∀ X : Diagram A D,
      E.IsStack G X → X.figure = S.figure.map (squeezeConj false H t) := by
    intro t E hE X hX
    obtain ⟨u1, u2⟩ := Figure.map_union (f := squeezeConj false H t) hS.1 hS.2
    have e1 := Figure.map_squeezeConj (C := C) false hH t F.figure
    have e2 : (G.figure.map (squeeze true)).map (squeezeConj false H t) =
        G.figure.map (squeeze true) := G.map_squeezeConj_figure_other false hH (hfix t)
    refine Prod.ext ?_ ?_
    · rw [hX.1, u1, e1, e2, hE]
    · rw [hX.2, u2, e1, e2, hE]
  obtain ⟨-, E₁, hE₁⟩ := hmid 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨X₁, hX₁⟩ := E₁.exists_isStack G
  refine Or.inl ⟨squeezeConj false H, contDiff_squeezeConj false hH, squeezeConj_zero false h0,
    ⟨Icc 0 1, isThreeBall_cube, subset_rfl, fun t p hp =>
      squeezeConj_of_notMem false (hfix t) fun hp' => hp (openCube_subset_interior_cube hp')⟩,
    fun t ht => ?_, (hS'.forgetParameters_eq hX₁ (hE₁ ▸ hend) rfl).trans
      (congrArg _ (hfig 1 E₁ hE₁ X₁ hX₁))⟩
  obtain ⟨hinj, E, hE⟩ := hmid t ht
  obtain ⟨X, hX⟩ := E.exists_isStack G
  refine ⟨?_, X, hfig t E hE X hX⟩
  rw [hS.support_eq]
  refine injOn_squeezeConj false hinj
    (fun y hy => squeezeConj_of_mem_farHalf false (hfix t) (squeeze_other_mem_farHalf false
      (G.mem_openSquare_and_mem_Icc_of_mem_support hy).2))
    (fun x hx y hy hxy => squeeze_eq_of_cross false hinj ?_ ?_ ?_ (hfix t) hx hy hxy)
  · intro x hx
    have hx' : H t x ∈ E.support := by
      rw [F.support_eq_image_of_figure_eq E hE]
      exact mem_image_of_mem _ hx
    exact (E.mem_openSquare_and_mem_Icc_of_mem_support hx').2
  · exact fun y hy => (G.mem_openSquare_and_mem_Icc_of_mem_support hy).2
  · intro y hy hyl
    obtain ⟨a, ha, rfl⟩ := G.exists_pt_of_mem_support false hy hyl
    exact F.pt_mem_support true ha

/-- **An isotopy of the upper diagram of a stack is an isotopy of the stack.**  If `G` is
isotopic to `G'`, every stack of `F` below `G` is isotopic to every stack of `F` below `G'`: the
isotopy is conjugated by the retraction of the cube onto its upper half. -/
theorem IsotopicB.stack_right {F : Diagram A B} {G G' : Diagram B D} {S S' : Diagram A D}
    (h : G.IsotopicB G') (hS : F.IsStack G S) (hS' : F.IsStack G' S') : S.IsotopicB S' := by
  obtain ⟨H, hH, h0, ⟨K, -, hK, hKfix⟩, hmid, hend⟩ | ⟨E, E', hE, hEE', hE'⟩ := h
  swap
  · exact Or.inr (Export.exists_isDeformationStep_stack_right hEE'
      (Export.isStack_congr rfl hE.symm hS) (Export.isStack_congr rfl hE'.symm hS'))
  have hfix : ∀ t, ∀ q ∉ openCube, H t q = q := fun t q hq =>
    hKfix t q fun hq' => hq (interior_cube_subset_openCube (interior_mono hK hq'))
  -- the figure of the stack under the conjugated deformation
  have hfig : ∀ t, ∀ E : Diagram B D, E.figure = G.figure.map (H t) → ∀ X : Diagram A D,
      F.IsStack E X → X.figure = S.figure.map (squeezeConj true H t) := by
    intro t E hE X hX
    obtain ⟨u1, u2⟩ := Figure.map_union (f := squeezeConj true H t) hS.1 hS.2
    have e1 := Figure.map_squeezeConj (C := C) true hH t G.figure
    have e2 : (F.figure.map (squeeze false)).map (squeezeConj true H t) =
        F.figure.map (squeeze false) := F.map_squeezeConj_figure_other true hH (hfix t)
    refine Prod.ext ?_ ?_
    · rw [hX.1, u1, e1, e2, hE]
    · rw [hX.2, u2, e1, e2, hE]
  obtain ⟨-, E₁, hE₁⟩ := hmid 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨X₁, hX₁⟩ := F.exists_isStack E₁
  refine Or.inl ⟨squeezeConj true H, contDiff_squeezeConj true hH, squeezeConj_zero true h0,
    ⟨Icc 0 1, isThreeBall_cube, subset_rfl, fun t p hp =>
      squeezeConj_of_notMem true (hfix t) fun hp' => hp (openCube_subset_interior_cube hp')⟩,
    fun t ht => ?_, (hS'.forgetParameters_eq hX₁ rfl (hE₁ ▸ hend)).trans
      (congrArg _ (hfig 1 E₁ hE₁ X₁ hX₁))⟩
  obtain ⟨hinj, E, hE⟩ := hmid t ht
  obtain ⟨X, hX⟩ := F.exists_isStack E
  refine ⟨?_, X, hfig t E hE X hX⟩
  rw [hS.support_eq, union_comm]
  refine injOn_squeezeConj true hinj
    (fun y hy => squeezeConj_of_mem_farHalf true (hfix t) (squeeze_other_mem_farHalf true
      (F.mem_openSquare_and_mem_Icc_of_mem_support hy).2))
    (fun x hx y hy hxy => squeeze_eq_of_cross true hinj ?_ ?_ ?_ (hfix t) hx hy hxy)
  · intro x hx
    have hx' : H t x ∈ E.support := by
      rw [G.support_eq_image_of_figure_eq E hE]
      exact mem_image_of_mem _ hx
    exact (E.mem_openSquare_and_mem_Icc_of_mem_support hx').2
  · exact fun y hy => (F.mem_openSquare_and_mem_Icc_of_mem_support hy).2
  · intro y hy hyl
    obtain ⟨a, ha, rfl⟩ := F.exists_pt_of_mem_support true hy hyl
    exact G.pt_mem_support false ha

end Diagram

end RibbonGraphB
