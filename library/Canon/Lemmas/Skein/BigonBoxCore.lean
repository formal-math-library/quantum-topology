/-
The cores of the arcs of a germ which is straight near the walls, extended to the line.
-/
import Canon.Lemmas.Skein.BigonBoxCoord

/-!
# The extended cores of a germ which is straight near the walls

An arc of a germ of a tangle of the strip is a map on the strip over `[0, 1]`.  If it is
straight near its two ends, its core and the transversal vectors along the core, read in the
coordinates of the thickened strip, extend to smooth maps on the whole line: the core by the two
straight lines through its ends (`Skein.Bigon.boxCore`), the transversal vectors by their values
at the ends (`Skein.Bigon.boxTrans`).  Both depend smoothly on a parameter of a family of arcs.

## Main definitions

* `Skein.Bigon.endGlue f₀ f₁ f`: the curve `f` on `[0, 1]`, replaced by `f₀` before `1/16` and by
  `f₁` after `15/16`.
* `Skein.Bigon.endLine a e`: the straight line through the end `e` of the arc `a`.
* `Skein.Bigon.IsStraightAt a e`: the arc `a` is straight near its end `e`.
* `Skein.Bigon.boxCore`, `Skein.Bigon.boxTrans`: the extended core and transversal vectors.

## Main results

* `Skein.Bigon.contDiff_boxCore`, `Skein.Bigon.contDiff_boxTrans`: smoothness in a family.
* `Skein.Bigon.boxCore_eq_endLine`, `Skein.Bigon.boxCore_of_mem`, `Skein.Bigon.boxTrans_eq_end`,
  `Skein.Bigon.boxTrans_of_mem`: the values for an arc which is straight near its ends.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Bigon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Gluing a curve on `[0, 1]` with two curves near its ends -/

/-- A smooth function which is `1` on `(-∞, 1/16]` and `0` on `[1/8, ∞)`. -/
def endCut (t : ℝ) : ℝ :=
  1 - Real.smoothTransition (16 * t - 1)

/-- `endCut` is smooth. -/
theorem contDiff_endCut : ContDiff ℝ ∞ endCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- `endCut` is `1` on `(-∞, 1/16]`. -/
theorem endCut_of_le {t : ℝ} (h : t ≤ 1 / 16) : endCut t = 1 := by
  rw [endCut, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- `endCut` is `0` on `[1/8, ∞)`. -/
theorem endCut_of_ge {t : ℝ} (h : 1 / 8 ≤ t) : endCut t = 0 := by
  rw [endCut, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The curve which is `f₀` on `(-∞, 1/16]`, `f₁` on `[15/16, ∞)` and `f` on `[1/8, 7/8]`, with
the three interpolated in between. -/
def endGlue (f₀ f₁ f : ℝ → E) (t : ℝ) : E :=
  endCut t • f₀ t + endCut (1 - t) • f₁ t + (1 - endCut t - endCut (1 - t)) • f t

/-- If `f` is `f₀` on `[0, 1/8]`, the glued curve is `f₀` on `(-∞, 1/8]`. -/
theorem endGlue_of_le {f₀ f₁ f : ℝ → E} (h : ∀ t ∈ Icc (0 : ℝ) (1 / 8), f t = f₀ t) {t : ℝ}
    (ht : t ≤ 1 / 8) : endGlue f₀ f₁ f t = f₀ t := by
  have h1 : endCut (1 - t) = 0 := endCut_of_ge (by linarith)
  rcases lt_or_ge t 0 with h0 | h0
  · rw [endGlue, h1, endCut_of_le (by linarith)]
    simp
  · rw [endGlue, h1, h t ⟨h0, ht⟩, zero_smul, add_zero, sub_zero, ← add_smul]
    simp

/-- If `f` is `f₁` on `[7/8, 1]`, the glued curve is `f₁` on `[7/8, ∞)`. -/
theorem endGlue_of_ge {f₀ f₁ f : ℝ → E} (h : ∀ t ∈ Icc (7 / 8 : ℝ) 1, f t = f₁ t) {t : ℝ}
    (ht : 7 / 8 ≤ t) : endGlue f₀ f₁ f t = f₁ t := by
  have h1 : endCut t = 0 := endCut_of_ge (by linarith)
  rcases lt_or_ge 1 t with h0 | h0
  · rw [endGlue, h1, endCut_of_le (by linarith)]
    simp
  · rw [endGlue, h1, h t ⟨ht, h0⟩, zero_smul, zero_add, sub_zero, ← add_smul]
    simp

/-- If `f` is `f₀` on `[0, 1/8]` and `f₁` on `[7/8, 1]`, the glued curve is `f` on `[0, 1]`. -/
theorem endGlue_of_mem {f₀ f₁ f : ℝ → E} (h₀ : ∀ t ∈ Icc (0 : ℝ) (1 / 8), f t = f₀ t)
    (h₁ : ∀ t ∈ Icc (7 / 8 : ℝ) 1, f t = f₁ t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    endGlue f₀ f₁ f t = f t := by
  rcases le_or_gt t (1 / 8) with h | h
  · rw [endGlue_of_le h₀ h, h₀ t ⟨ht.1, h⟩]
  rcases le_or_gt (7 / 8) t with h' | h'
  · rw [endGlue_of_ge h₁ h', h₁ t ⟨h', ht.2⟩]
  · rw [endGlue, endCut_of_ge h.le, endCut_of_ge (by linarith)]
    simp

/-- The glued curve depends smoothly on a parameter: the two end curves are smooth in the
parameter and the time, the middle curve on the times in `[0, 1]`. -/
theorem contDiff_endGlue {F₀ F₁ F : ℝ × ℝ → E} (h₀ : ContDiff ℝ ∞ F₀) (h₁ : ContDiff ℝ ∞ F₁)
    (h : ContDiffOn ℝ ∞ F (univ ×ˢ Icc (0 : ℝ) 1)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      endGlue (fun t => F₀ (p.1, t)) (fun t => F₁ (p.1, t)) (fun t => F (p.1, t)) p.2 := by
  have hc0 : ContDiff ℝ ∞ fun p : ℝ × ℝ => endCut p.2 := contDiff_endCut.comp contDiff_snd
  have hc1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => endCut (1 - p.2) :=
    contDiff_endCut.comp (contDiff_const.sub contDiff_snd)
  have hmid : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - endCut p.2 - endCut (1 - p.2)) • F p := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
    · have hF : ContDiffAt ℝ ∞ F p :=
        h.contDiffAt (prod_mem_nhds Filter.univ_mem (Icc_mem_nhds hp.1 hp.2))
      exact ((contDiff_const.sub hc0).sub hc1).contDiffAt.smul hF
    · have hev : (fun p : ℝ × ℝ => (1 - endCut p.2 - endCut (1 - p.2)) • F p) =ᶠ[𝓝 p]
          fun _ => 0 := by
        rcases lt_or_ge p.2 (1 / 16) with h' | h'
        · filter_upwards [(isOpen_Iio.preimage continuous_snd).mem_nhds h'] with q hq
          have hq' : q.2 < 1 / 16 := hq
          rw [endCut_of_le hq'.le, endCut_of_ge (by linarith)]
          simp
        · have h'' : 15 / 16 < p.2 := by
            by_contra hcon
            exact hp ⟨by linarith, by linarith [not_lt.1 hcon]⟩
          filter_upwards [(isOpen_Ioi.preimage continuous_snd).mem_nhds h''] with q hq
          have hq' : 15 / 16 < q.2 := hq
          rw [endCut_of_ge (by linarith), endCut_of_le (by linarith)]
          simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  exact ((hc0.smul h₀).add (hc1.smul h₁)).add hmid

/-! ### The derivative in the last variable -/

/-- The derivative in the last variable, along the plane where it vanishes, of a map which is
smooth on a product. -/
theorem contDiffOn_deriv_snd {K : ℝ × ℝ × ℝ → E} {D : Set ℝ} (hD : UniqueDiffOn ℝ D)
    (hK : ContDiffOn ℝ ∞ K (univ ×ˢ (D ×ˢ univ))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (fun s => K (p.1, p.2, s)) 0) (univ ×ˢ D) := by
  set S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (D ×ˢ univ) with hS
  have hSu : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (hD.prod uniqueDiffOn_univ)
  have hder : ContDiffOn ℝ ∞ (fderivWithin ℝ K S) S := hK.fderivWithin hSu le_rfl
  have hι : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ)) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hg : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => fderivWithin ℝ K S (p.1, p.2, 0) ((0, 0, 1) : ℝ × ℝ × ℝ)) (univ ×ˢ D) :=
    (hder.comp hι.contDiffOn fun p hp => ⟨mem_univ _, hp.2, mem_univ _⟩).clm_apply
      contDiffOn_const
  refine hg.congr fun p hp => ?_
  have hx : ((p.1, p.2, (0 : ℝ)) : ℝ × ℝ × ℝ) ∈ S := ⟨mem_univ _, hp.2, mem_univ _⟩
  have hF : HasFDerivWithinAt K (fderivWithin ℝ K S (p.1, p.2, 0)) S (p.1, p.2, 0) :=
    (hK.differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hline : HasDerivWithinAt (fun s : ℝ => ((p.1, p.2, s) : ℝ × ℝ × ℝ)) (0, 0, 1) univ 0 :=
    ((hasDerivAt_const (0 : ℝ) p.1).prodMk
      ((hasDerivAt_const (0 : ℝ) p.2).prodMk (hasDerivAt_id (0 : ℝ)))).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => ((p.1, p.2, s) : ℝ × ℝ × ℝ)) univ S :=
    fun s _ => ⟨mem_univ _, hp.2, mem_univ _⟩
  have hcomp := hF.comp_hasDerivWithinAt (0 : ℝ) hline hmaps
  exact (hasDerivWithinAt_univ.1 hcomp).deriv

/-- The derivative in the last variable, along the plane where it vanishes, of a smooth map. -/
theorem contDiff_deriv_snd {K : ℝ × ℝ × ℝ → E} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun s => K (p.1, p.2, s)) 0 := by
  have h := contDiffOn_deriv_snd uniqueDiffOn_univ (hK.contDiffOn (s := univ ×ˢ (univ ×ˢ univ)))
  rwa [univ_prod_univ, contDiffOn_univ] at h

/-! ### The extended core and transversal vectors of an arc -/

/-- The straight line through the end `e` (which is `0` or `1`) of the arc `a`, in the
coordinates of the thickened strip: it is orthogonal to the wall and run with the speed `4/3`,
away from the wall as the parameter leaves `e` into `[0, 1]`. -/
def endLine (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e t : ℝ) : ℝ × ℝ × ℝ :=
  thickCoord (a (e, 0)) +
    (4 / 3 * ((1 - 2 * e) * (t - e))) • ((1 - 2 * ((a (e, 0)).1.1 : ℝ), 0, 0) : ℝ × ℝ × ℝ)

/-- The arc `a` is *straight near its end* `e` (which is `0` or `1`): on the parameters within
`1/8` of `e` the core runs on the line `endLine a e`, and the transversals are vertical, with the
heights of the transversal of the end. -/
def IsStraightAt (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, (1 - 2 * e) * (t - e) ≤ 1 / 8 → ∀ s,
    thickCoord (a (t, s)) = endLine a e t + ((0, 0, (a (e, s)).2 - (a (e, 0)).2) : ℝ × ℝ × ℝ)

/-- The core of the arc `a`, in the coordinates of the thickened strip, extended to the line by
the straight lines through its two ends. -/
def boxCore (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : ℝ → ℝ × ℝ × ℝ :=
  endGlue (endLine a 0) (endLine a 1) fun t => thickCoord (a (t, 0))

/-- The transversal vectors along the core of the arc `a`, in the coordinates of the thickened
strip, extended to the line by their values at the two ends. -/
def boxTrans (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : ℝ → ℝ × ℝ × ℝ :=
  endGlue (fun _ => deriv (fun s => thickCoord (a (0, s))) 0)
    (fun _ => deriv (fun s => thickCoord (a (1, s))) 0)
    fun t => deriv (fun s => thickCoord (a (t, s))) 0

section Family

variable {A : ℝ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The end of parameter `e` of a smooth family of arcs moves smoothly. -/
theorem contDiff_thickCoord_end
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => thickCoord (A q.1 q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun u : ℝ => thickCoord (A u (e, 0)) := by
  have hι : ContDiff ℝ ∞ fun u : ℝ => ((u, e, 0) : ℝ × ℝ × ℝ) :=
    contDiff_id.prodMk contDiff_const
  exact contDiffOn_univ.1 (hA.comp hι.contDiffOn fun u _ => ⟨mem_univ _, he, mem_univ _⟩)

/-- The straight line through an end of a smooth family of arcs depends smoothly on the
parameter of the family. -/
theorem contDiff_endLine
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => thickCoord (A q.1 q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) {e : ℝ} (he : e ∈ Icc (0 : ℝ) 1) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => endLine (A p.1) e p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => thickCoord (A p.1 (e, 0)) :=
    (contDiff_thickCoord_end hA he).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => 4 / 3 * ((1 - 2 * e) * (p.2 - e)) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_snd.sub contDiff_const))
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((1 - 2 * ((A p.1 (e, 0)).1.1 : ℝ), 0, 0) : ℝ × ℝ × ℝ) :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_fst.comp h1))).prodMk contDiff_const
  exact h1.add (h2.smul h3)

/-- The extended core of a smooth family of arcs is smooth in the parameter of the family and
the parameter of the arc. -/
theorem contDiff_boxCore
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => thickCoord (A q.1 q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => boxCore (A p.1) p.2 := by
  have hι : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, p.2, 0) : ℝ × ℝ × ℝ) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hmid : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => thickCoord (A p.1 (p.2, 0)))
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    hA.comp hι.contDiffOn fun p hp => ⟨mem_univ _, hp.2, mem_univ _⟩
  exact contDiff_endGlue (contDiff_endLine hA (left_mem_Icc.2 zero_le_one))
    (contDiff_endLine hA (right_mem_Icc.2 zero_le_one)) hmid

/-- The extended transversal vectors of a smooth family of arcs are smooth in the parameter of
the family and the parameter of the arc. -/
theorem contDiff_boxTrans
    (hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => thickCoord (A q.1 q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ))) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => boxTrans (A p.1) p.2 := by
  have hmid : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => deriv (fun s => thickCoord (A p.1 (p.2, s))) 0)
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    contDiffOn_deriv_snd (uniqueDiffOn_Icc zero_lt_one) hA
  have hend : ∀ e ∈ Icc (0 : ℝ) 1,
      ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun s => thickCoord (A p.1 (e, s))) 0 := by
    intro e he
    have hι : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.1, e) : ℝ × ℝ) :=
      contDiff_fst.prodMk contDiff_const
    exact contDiffOn_univ.1 (hmid.comp hι.contDiffOn fun p _ => ⟨mem_univ _, he⟩)
  exact contDiff_endGlue (hend 0 (left_mem_Icc.2 zero_le_one))
    (hend 1 (right_mem_Icc.2 zero_le_one)) hmid

end Family

/-! ### Arcs which are straight near their ends -/

section Straight

variable {a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- The first coordinate of the straight line through an end. -/
theorem endLine_fst (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e t : ℝ) :
    (endLine a e t).1 = ((a (e, 0)).1.1 : ℝ) +
      4 / 3 * ((1 - 2 * e) * (t - e)) * (1 - 2 * ((a (e, 0)).1.1 : ℝ)) := by
  simp [endLine, thickCoord]

/-- The second and third coordinates of the straight line through an end are those of the
end. -/
theorem endLine_snd (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e t : ℝ) :
    (endLine a e t).2 = ((a (e, 0)).1.2, (a (e, 0)).2) := by
  simp [endLine, thickCoord]

/-- Near an end where the arc is straight, its core runs on the straight line through the
end. -/
theorem IsStraightAt.thickCoord_core {e : ℝ} (h : IsStraightAt a e) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hte : (1 - 2 * e) * (t - e) ≤ 1 / 8) :
    thickCoord (a (t, 0)) = endLine a e t := by
  have h' := h t ht hte 0
  rw [sub_self] at h'
  rw [h']
  exact add_zero _

/-- Near an end where the arc is straight, the transversal vectors along its core are vertical,
equal to the one of the end. -/
theorem IsStraightAt.deriv_thickCoord {e : ℝ} (h : IsStraightAt a e) {f' : ℝ}
    (hf : HasDerivAt (fun s => (a (e, s)).2) f' 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hte : (1 - 2 * e) * (t - e) ≤ 1 / 8) :
    deriv (fun s => thickCoord (a (t, s))) 0 = (0, 0, f') := by
  have hfun : (fun s => thickCoord (a (t, s))) = fun s =>
      endLine a e t + ((0, 0, (a (e, s)).2 - (a (e, 0)).2) : ℝ × ℝ × ℝ) :=
    funext fun s => h t ht hte s
  have h1 : HasDerivAt (fun s => ((0, 0, (a (e, s)).2 - (a (e, 0)).2) : ℝ × ℝ × ℝ))
      (0, 0, f') 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hf.sub_const _))
  rw [hfun]
  exact (h1.const_add _).deriv

/-- The extended core of an arc which is straight near its ends is the straight line through
the end `e` on the parameters up to `1/8` away from `e` into `[0, 1]`, and beyond `e`. -/
theorem boxCore_eq_endLine (h0 : IsStraightAt a 0) (h1 : IsStraightAt a 1) {e : ℝ}
    (he : e = 0 ∨ e = 1) {t : ℝ} (hte : (1 - 2 * e) * (t - e) ≤ 1 / 8) :
    boxCore a t = endLine a e t := by
  rcases he with rfl | rfl
  · exact endGlue_of_le (fun t ht => h0.thickCoord_core ⟨ht.1, by linarith [ht.2]⟩
      (by linarith [ht.2])) (by linarith)
  · exact endGlue_of_ge (fun t ht => h1.thickCoord_core ⟨by linarith [ht.1], ht.2⟩
      (by linarith [ht.1])) (by linarith)

/-- The extended core of an arc which is straight near its ends is the core on `[0, 1]`. -/
theorem boxCore_of_mem (h0 : IsStraightAt a 0) (h1 : IsStraightAt a 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : boxCore a t = thickCoord (a (t, 0)) :=
  endGlue_of_mem (fun t ht => h0.thickCoord_core ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2]))
    (fun t ht => h1.thickCoord_core ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])) ht

/-- The extended transversal vector of an arc which is straight near its ends is the vertical
vector of the end `e` on the parameters up to `1/8` away from `e` into `[0, 1]`, and beyond
`e`. -/
theorem boxTrans_eq_end (h0 : IsStraightAt a 0) (h1 : IsStraightAt a 1)
    (hd0 : DifferentiableAt ℝ (fun s => (a (0, s)).2) 0)
    (hd1 : DifferentiableAt ℝ (fun s => (a (1, s)).2) 0) {e : ℝ} (he : e = 0 ∨ e = 1) {t : ℝ}
    (hte : (1 - 2 * e) * (t - e) ≤ 1 / 8) :
    boxTrans a t = (0, 0, deriv (fun s => (a (e, s)).2) 0) := by
  rcases he with rfl | rfl
  · have key : ∀ t ∈ Icc (0 : ℝ) (1 / 8), deriv (fun s => thickCoord (a (t, s))) 0 =
        (0, 0, deriv (fun s => (a (0, s)).2) 0) := fun t ht =>
      h0.deriv_thickCoord hd0.hasDerivAt ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])
    have k0 := key 0 ⟨le_rfl, by norm_num⟩
    rw [boxTrans, endGlue_of_le (fun t ht => (key t ht).trans k0.symm) (by linarith)]
    exact k0
  · have key : ∀ t ∈ Icc (7 / 8 : ℝ) 1, deriv (fun s => thickCoord (a (t, s))) 0 =
        (0, 0, deriv (fun s => (a (1, s)).2) 0) := fun t ht =>
      h1.deriv_thickCoord hd1.hasDerivAt ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])
    have k1 := key 1 ⟨by norm_num, le_rfl⟩
    rw [boxTrans, endGlue_of_ge (fun t ht => (key t ht).trans k1.symm) (by linarith)]
    exact k1

/-- The extended transversal vector of an arc which is straight near its ends is the
transversal vector on `[0, 1]`. -/
theorem boxTrans_of_mem (h0 : IsStraightAt a 0) (h1 : IsStraightAt a 1)
    (hd0 : DifferentiableAt ℝ (fun s => (a (0, s)).2) 0)
    (hd1 : DifferentiableAt ℝ (fun s => (a (1, s)).2) 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxTrans a t = deriv (fun s => thickCoord (a (t, s))) 0 := by
  have key0 : ∀ t ∈ Icc (0 : ℝ) (1 / 8), deriv (fun s => thickCoord (a (t, s))) 0 =
      (0, 0, deriv (fun s => (a (0, s)).2) 0) := fun t ht =>
    h0.deriv_thickCoord hd0.hasDerivAt ⟨ht.1, by linarith [ht.2]⟩ (by linarith [ht.2])
  have key1 : ∀ t ∈ Icc (7 / 8 : ℝ) 1, deriv (fun s => thickCoord (a (t, s))) 0 =
      (0, 0, deriv (fun s => (a (1, s)).2) 0) := fun t ht =>
    h1.deriv_thickCoord hd1.hasDerivAt ⟨by linarith [ht.1], ht.2⟩ (by linarith [ht.1])
  exact endGlue_of_mem
    (fun t ht => (key0 t ht).trans (key0 0 ⟨le_rfl, by norm_num⟩).symm)
    (fun t ht => (key1 t ht).trans (key1 1 ⟨by norm_num, le_rfl⟩).symm) ht

/-- Near an end, and beyond it, the extended core of an arc which is straight near its ends
crosses the levels between the walls with the speed `4/3`. -/
theorem hasDerivAt_boxCore_fst (h0 : IsStraightAt a 0) (h1 : IsStraightAt a 1) {e : ℝ}
    (he : e = 0 ∨ e = 1) {t : ℝ} (hte : (1 - 2 * e) * (t - e) < 1 / 8) :
    HasDerivAt (fun t => (boxCore a t).1)
      (4 / 3 * (1 - 2 * e) * (1 - 2 * ((a (e, 0)).1.1 : ℝ))) t := by
  have hev : (fun t => (boxCore a t).1) =ᶠ[𝓝 t] fun t => (endLine a e t).1 := by
    have hopen : IsOpen {t : ℝ | (1 - 2 * e) * (t - e) < 1 / 8} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hte] with t' ht'
    rw [boxCore_eq_endLine h0 h1 he (le_of_lt ht')]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simp only [endLine_fst]
  have h := (((((hasDerivAt_id t).sub_const e).const_mul (1 - 2 * e)).const_mul (4 / 3)).mul_const
    (1 - 2 * ((a (e, 0)).1.1 : ℝ))).const_add ((a (e, 0)).1.1 : ℝ)
  simp only [id] at h
  convert h using 1
  ring

end Straight

end Skein.Bigon
