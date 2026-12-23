/-
The framed tangle in the box of a germ of a tangle of the strip which is straight near the walls.
-/
import Canon.Lemmas.Skein.BigonBoxCore
import Canon.Lemmas.Skein.BigonCollarEnds

/-!
# The box family of a family of germs which are straight near the walls

A germ of a tangle of the strip which is straight near the walls has an image in the box: a
framed tangle whose arcs and closed components are the images of the cores under
`Skein.Bigon.boxMap` and whose framing is `Skein.Bigon.boxFrame`.  A family of such germs gives
a smooth family of framed tangles.

## Main results

* `Skein.Bigon.exists_isSmoothFamily_isBoxModel`: the box family of a family of germs which are
  straight near the walls.
* `Skein.Bigon.exists_isBoxModel`: a germ which is straight near the walls has an image in the
  box.
* `Skein.Bigon.IsBoxModel.isReparam`: two images of one germ are the same framed tangle with
  other parameters.
-/

open scoped Manifold ContDiff Topology
open Set Skein.KRel

noncomputable section

namespace Skein.Bigon

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### Families of closed components in coordinates -/

/-- The image in the box of a closed component of a family is smooth in the parameter of the
family and the parameter of the component. -/
theorem contDiff_boxMap_family {C : ℝ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hC : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => thickCoord (C q.1 q.2)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => boxMap (C p.1 (p.2, 0)) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => thickCoord (C p.1 (p.2, 0)) :=
    hC.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => boxPoint (thickCoord (C p.1 (p.2, 0))) :=
    contDiff_boxPoint.comp h1
  simpa only [boxMap_eq_boxPoint] using h2

/-- The framing vector in the box along a closed component of a family is smooth in the
parameter of the family and the parameter of the component. -/
theorem contDiff_boxVector_family {C : ℝ → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hC : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => thickCoord (C q.1 q.2)) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => boxVector (thickCoord (C p.1 (p.2, 0)))
      (deriv (fun s => thickCoord (C p.1 (p.2, s))) 0) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => thickCoord (C p.1 (p.2, 0)) :=
    hC.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => deriv (fun s => thickCoord (C p.1 (p.2, s))) 0 :=
    contDiff_deriv_snd hC
  have h3 := contDiff_boxVector.comp (h1.prodMk h2)
  exact h3

/-! ### A germ in coordinates -/

section Germ

variable (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
  (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
include h

/-- The arcs of a germ are smooth in coordinates. -/
theorem contDiffOn_thickCoord_arc (j : Fin m) :
    ContDiffOn ℝ ∞ (fun q => thickCoord (a j q)) (Icc (0 : ℝ) 1 ×ˢ univ) :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_thickCoord.comp_contMDiffOn (h.contMDiffOn j))

/-- The closed components of a germ are smooth in coordinates. -/
theorem contDiff_thickCoord_closed (i : Fin n) : ContDiff ℝ ∞ fun q => thickCoord (c i q) :=
  contMDiff_iff_contDiff.1 (contMDiff_thickCoord.comp (h.closed.1 i))

/-- The ends of the arcs of a germ lie on the walls. -/
theorem end_fst_eq (j : Fin m) {e : ℝ} (he : e = 0 ∨ e = 1) :
    ((a j (e, 0)).1.1 : ℝ) = 0 ∨ ((a j (e, 0)).1.1 : ℝ) = 1 := by
  have hmem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  exact (mem_boundary_thickStrip_iff _).1 ((h.mem_boundary_iff j e hmem 0).2 he)

/-- The cores of the arcs of a germ lie strictly between the walls away from their ends. -/
theorem fst_mem_Ioo (j : Fin m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ((a j (t, 0)).1.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hnot : ¬ (((a j (t, 0)).1.1 : ℝ) = 0 ∨ ((a j (t, 0)).1.1 : ℝ) = 1) := fun hb =>
    absurd ((h.mem_boundary_iff j t (Ioo_subset_Icc_self ht) 0).1
      ((mem_boundary_thickStrip_iff _).2 hb)) (by
        rintro (h0 | h1)
        · exact ht.1.ne' h0
        · exact ht.2.ne h1)
  have hmem := (a j (t, 0)).1.1.2
  push Not at hnot
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm hnot.1), lt_of_le_of_ne hmem.2 hnot.2⟩

/-- The transversals of the ends of a germ have a height which is differentiable. -/
theorem differentiableAt_end (j : Fin m) {e : ℝ} (he : e = 0 ∨ e = 1) :
    DifferentiableAt ℝ (fun s => (a j (e, s)).2) 0 :=
  differentiableAt_of_deriv_ne_zero (h.end_upward j e (by simpa using he)).ne'

/-- The arcs of a germ are immersed in coordinates along their cores. -/
theorem injective_fderiv_arc (j : Fin m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (fun q => thickCoord (a j q)) (t, 0)) := by
  have hnhds : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 ((t, 0) : ℝ × ℝ) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) Filter.univ_mem
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (a j) (t, 0) :=
    ((h.contMDiffOn j).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hinj := h.injective_mfderivWithin j t (Ioo_subset_Icc_self ht)
  rw [mfderivWithin_of_mem_nhds hnhds] at hinj
  exact injective_fderiv_thickCoord_comp hmd hinj

/-- The closed components of a germ are immersed in coordinates along their cores. -/
theorem injective_fderiv_closed (i : Fin n) (s : ℝ) :
    Function.Injective (fderiv ℝ (fun q => thickCoord (c i q)) (s, 0)) :=
  injective_fderiv_thickCoord_comp ((h.closed.1 i _).mdifferentiableAt (by simp))
    (h.closed.2.2.1 i s)

/-- The extended core of an arc of a germ is smooth. -/
theorem contDiff_boxCore_arc (j : Fin m) : ContDiff ℝ ∞ (boxCore (a j)) := by
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => thickCoord (a j q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    (contDiffOn_thickCoord_arc h j).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have h2 : ContDiff ℝ ∞ fun t : ℝ => (fun p : ℝ × ℝ => boxCore (a j) p.2) ((0 : ℝ), t) :=
    (contDiff_boxCore (A := fun _ => a j) hA).comp (contDiff_prodMk_right (0 : ℝ))
  exact h2

/-- The extended transversal vectors of an arc of a germ are smooth. -/
theorem contDiff_boxTrans_arc (j : Fin m) : ContDiff ℝ ∞ (boxTrans (a j)) := by
  have hA : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => thickCoord (a j q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
    (contDiffOn_thickCoord_arc h j).comp contDiff_snd.contDiffOn fun q hq => hq.2
  have h2 : ContDiff ℝ ∞ fun t : ℝ => (fun p : ℝ × ℝ => boxTrans (a j) p.2) ((0 : ℝ), t) :=
    (contDiff_boxTrans (A := fun _ => a j) hA).comp (contDiff_prodMk_right (0 : ℝ))
  exact h2

/-- The framing vector of the image in the box of an arc of a germ is smooth. -/
theorem contDiff_boxVector_arc (j : Fin m) :
    ContDiff ℝ ∞ fun t : ℝ => boxVector (boxCore (a j) t) (boxTrans (a j) t) := by
  have h3 := contDiff_boxVector.comp
    ((contDiff_boxCore_arc h j).prodMk (contDiff_boxTrans_arc h j))
  exact h3

/-- The framing vector `boxFrame` along a closed component of a germ, in coordinates. -/
theorem boxFrame_closed (i : Fin n) (t : ℝ) :
    boxFrame (c i) t =
      boxVector (thickCoord (c i (t, 0))) (deriv (fun s => thickCoord (c i (t, s))) 0) :=
  boxFrame_eq_boxVector
    (((contDiff_thickCoord_closed h i).comp (contDiff_prodMk_right t)).differentiable
      (by simp) 0)

/-- The image in the box of a closed component of a germ is smooth. -/
theorem contDiff_boxMap_closed (i : Fin n) :
    ContDiff ℝ ∞ fun t : ℝ => boxMap (c i (t, 0)) := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => thickCoord (c i (t, 0)) :=
    (contDiff_thickCoord_closed h i).comp (contDiff_prodMk_left (0 : ℝ))
  have h2 : ContDiff ℝ ∞ fun t : ℝ => boxPoint (thickCoord (c i (t, 0))) :=
    contDiff_boxPoint.comp h1
  simpa only [boxMap_eq_boxPoint] using h2

/-- The framing vector in the box along a closed component of a germ is smooth. -/
theorem contDiff_boxFrame_closed (i : Fin n) : ContDiff ℝ ∞ (boxFrame (c i)) := by
  have hC : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => thickCoord (c i q.2) :=
    (contDiff_thickCoord_closed h i).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => boxVector (thickCoord (c i (p.2, 0)))
      (deriv (fun s => thickCoord (c i (p.2, s))) 0) :=
    contDiff_boxVector_family (C := fun _ => c i) hC
  have h2 := h1.comp (contDiff_prodMk_right (0 : ℝ))
  have hfun : boxFrame (c i) = fun t : ℝ => boxVector (thickCoord (c i (t, 0)))
      (deriv (fun s => thickCoord (c i (t, s))) 0) :=
    funext fun t => boxFrame_closed h i t
  rw [hfun]
  exact h2

end Germ

/-! ### Germs which are straight near the walls -/

/-- The arcs of a germ which is straight near the walls are straight near their ends. -/
theorem IsStraightEnded.isStraightAt (hs : IsStraightEnded c a) (j : Fin m) {e : ℝ}
    (he : e = 0 ∨ e = 1) : IsStraightAt (a j) e := by
  intro t ht hte s
  rcases he with rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := (hs.2 j).2.1 t ⟨ht.1, by linarith⟩ s
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [thickCoord, endLine, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1]
      ring
    · simp only [thickCoord, endLine, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        smul_eq_mul, h2]
      ring
    · simp only [thickCoord, endLine, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h3]
      ring
  · obtain ⟨h1, h2, h3⟩ := (hs.2 j).2.2 t ⟨by linarith, ht.2⟩ s
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [thickCoord, endLine, Prod.fst_add, Prod.smul_fst, smul_eq_mul, h1]
      ring
    · simp only [thickCoord, endLine, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
        smul_eq_mul, h2]
      ring
    · simp only [thickCoord, endLine, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h3]
      ring

/-- The extended core of an arc of a germ which is straight near the walls is its core on
`[0, 1]`. -/
theorem boxCore_arc (hs : IsStraightEnded c a) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxCore (a j) t = thickCoord (a j (t, 0)) :=
  boxCore_of_mem (hs.isStraightAt j (Or.inl rfl)) (hs.isStraightAt j (Or.inr rfl)) ht

/-- A point of the core of an arc near the end `e`: it has the height of the end, and its
distance to the wall of the end is `4/3` times the distance of its parameter to `e`. -/
theorem collar_point (hs : IsStraightEnded c a) (j : Fin m) {e : ℝ} (he : e = 0 ∨ e = 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hte : (1 - 2 * e) * (t - e) ≤ 1 / 8) :
    ((a j (t, 0)).1.1 : ℝ) = ((a j (e, 0)).1.1 : ℝ) +
        4 / 3 * ((1 - 2 * e) * (t - e)) * (1 - 2 * ((a j (e, 0)).1.1 : ℝ)) ∧
      (a j (t, 0)).2 = (a j (e, 0)).2 := by
  have hcore := (hs.isStraightAt j he).thickCoord_core ht hte
  exact ⟨(congrArg Prod.fst hcore).trans (endLine_fst _ _ _),
    (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hcore).trans (congrArg Prod.snd (endLine_snd _ _ _))⟩

/-- The cut-off vanishes along the closed components of a germ which is straight near the
walls. -/
theorem boxCut_closed (hs : IsStraightEnded c a) (i : Fin n) (s : ℝ) :
    boxCut ((c i (s, 0)).1.1 : ℝ) = 0 :=
  boxCut_of_mem ⟨by linarith [(hs.1 i s).1], by linarith [(hs.1 i s).2]⟩

/-- The images in the box of the closed components of a germ which is straight near the walls
lie in the open box. -/
theorem boxMap_closed_mem_openBox (hs : IsStraightEnded c a) (i : Fin n) (t : ℝ) :
    boxMap (c i (t, 0)) ∈ TangleB.openBox 1 1 := by
  have hx : (thickCoord (c i (t, 0))).1 ∈ Ioo (0 : ℝ) 1 := by
    change ((c i (t, 0)).1.1 : ℝ) ∈ Ioo (0 : ℝ) 1
    exact ⟨by linarith [(hs.1 i t).1], by linarith [(hs.1 i t).2]⟩
  rw [boxMap_eq_boxPoint]
  exact boxPoint_mem_openBox hx

/-! ### The image in the box of a germ which is straight near the walls -/

section Box

variable (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
  (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
  (hs : IsStraightEnded c a)
include h hs

/-- The extended transversal vector of an arc of a germ which is straight near the walls is its
transversal vector on `[0, 1]`. -/
theorem boxTrans_arc (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxTrans (a j) t = deriv (fun s => thickCoord (a j (t, s))) 0 :=
  boxTrans_of_mem (hs.isStraightAt j (Or.inl rfl)) (hs.isStraightAt j (Or.inr rfl))
    (differentiableAt_end h j (Or.inl rfl)) (differentiableAt_end h j (Or.inr rfl)) ht

/-- On the parameters in `[1/8, 7/8]` the core of an arc of a germ which is straight near the
walls stays away from the walls. -/
theorem fst_mem_Icc_of_middle (j : Fin m) {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    ((a j (t, 0)).1.1 : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := by
  rcases eq_or_lt_of_le ht.1 with h18 | h18
  · have hcore := (hs.isStraightAt j (Or.inl rfl)).thickCoord_core (t := t)
      ⟨by linarith, by linarith [ht.2]⟩ (by linarith)
    have hx : ((a j (t, 0)).1.1 : ℝ) = (endLine (a j) 0 t).1 := congrArg Prod.fst hcore
    rw [endLine_fst] at hx
    rcases end_fst_eq h j (Or.inl rfl) with h0 | h0 <;> rw [hx, h0, ← h18] <;>
      constructor <;> norm_num
  rcases eq_or_lt_of_le ht.2 with h78 | h78
  · have hcore := (hs.isStraightAt j (Or.inr rfl)).thickCoord_core (t := t)
      ⟨by linarith, by linarith [ht.2]⟩ (by linarith)
    have hx : ((a j (t, 0)).1.1 : ℝ) = (endLine (a j) 1 t).1 := congrArg Prod.fst hcore
    rw [endLine_fst] at hx
    rcases end_fst_eq h j (Or.inr rfl) with h0 | h0 <;> rw [hx, h0, h78] <;>
      constructor <;> norm_num
  · exact ⟨((hs.2 j).1 t ⟨h18, h78⟩).1.le, ((hs.2 j).1 t ⟨h18, h78⟩).2.le⟩

/-- **The middle of an arc.**  On the parameters in `[1/8, 7/8]` the image in the box of an arc
of a germ which is straight near the walls is its image under `boxStdPoint`; the velocity of the
core is not zero and the transversal vector is not tangent to the core. -/
theorem arc_middle (j : Fin m) {t : ℝ} (ht : t ∈ Icc (1 / 8 : ℝ) (7 / 8)) :
    boxCut (boxCore (a j) t).1 = 0 ∧
      HasDerivAt (fun t => boxPoint (boxCore (a j) t))
        (boxStdVector (boxCore (a j) t) (deriv (boxCore (a j)) t)) t ∧
      deriv (boxCore (a j)) t ≠ 0 ∧ ∀ k : ℝ, boxTrans (a j) t ≠ k • deriv (boxCore (a j)) t := by
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsm := contDiff_boxCore_arc h j
  have hcore := boxCore_arc hs j (Ioo_subset_Icc_self ht01)
  have hx := fst_mem_Icc_of_middle h hs j ht
  have hx' : (boxCore (a j) t).1 ∈ Ioo (1 / 9 : ℝ) (8 / 9) := by
    rw [hcore]
    change ((a j (t, 0)).1.1 : ℝ) ∈ Ioo (1 / 9 : ℝ) (8 / 9)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hev : ∀ᶠ t' in 𝓝 t, boxCut (boxCore (a j) t').1 = 0 := by
    have hcont : Continuous fun t => (boxCore (a j) t).1 := continuous_fst.comp hsm.continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hx')] with t' ht'
    exact boxCut_of_mem ⟨ht'.1.le, ht'.2.le⟩
  have hd : HasDerivAt (boxCore (a j)) (deriv (boxCore (a j)) t) t :=
    (hsm.differentiable (by simp) t).hasDerivAt
  have hev2 : (fun t => boxPoint (boxCore (a j) t)) =ᶠ[𝓝 t]
      fun t => boxStdPoint (boxCore (a j) t) :=
    hev.mono fun t' ht' => boxPoint_of_boxCut_eq_zero ht'
  have hev3 : boxCore (a j) =ᶠ[𝓝 t] fun t => thickCoord (a j (t, 0)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht01] with t' ht'
    exact boxCore_arc hs j (Ioo_subset_Icc_self ht')
  have hk : DifferentiableAt ℝ (fun q => thickCoord (a j q)) (t, 0) :=
    ((contDiffOn_thickCoord_arc h j).contDiffAt
      (prod_mem_nhds (Icc_mem_nhds ht01.1 ht01.2) Filter.univ_mem)).differentiableAt (by simp)
  have hinj := injective_fderiv_arc h j ht01
  have hderiv : deriv (boxCore (a j)) t = deriv (fun t => thickCoord (a j (t, 0))) t :=
    hev3.deriv_eq
  refine ⟨hev.self_of_nhds, (hasDerivAt_boxStdPoint hd).congr_of_eventuallyEq hev2, ?_,
    fun k => ?_⟩
  · rw [hderiv]
    exact deriv_fst_ne_zero hk hinj
  · rw [hderiv, boxTrans_arc h hs j (Ioo_subset_Icc_self ht01)]
    exact deriv_snd_ne_smul_deriv_fst hk hinj k

/-- **The collar of an arc.**  Near an end `e`, and beyond it, the image in the box of an arc
of a germ which is straight near the walls crosses the levels of the box, and the transversal
vector is vertical and upward. -/
theorem arc_collar (j : Fin m) {e : ℝ} (he : e = 0 ∨ e = 1) {t : ℝ}
    (hte : (1 - 2 * e) * (t - e) < 1 / 8) :
    (deriv (fun t => boxPoint (boxCore (a j) t)) t).2.2 ≠ 0 ∧ (boxTrans (a j) t).1 = 0 ∧
      0 < (boxTrans (a j) t).2.2 := by
  have h0 := hs.isStraightAt j (Or.inl rfl)
  have h1 := hs.isStraightAt j (Or.inr rfl)
  have hsm : ContDiff ℝ ∞ fun t => boxPoint (boxCore (a j) t) :=
    contDiff_boxPoint.comp (contDiff_boxCore_arc h j)
  have hd := (hsm.differentiable (by simp) t).hasDerivAt
  have h3 : HasDerivAt (fun t => (boxCore (a j) t).1)
      (deriv (fun t => boxPoint (boxCore (a j) t)) t).2.2 t :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t hd
  have heq := h3.unique (hasDerivAt_boxCore_fst h0 h1 he hte)
  have htr := boxTrans_eq_end h0 h1 (differentiableAt_end h j (Or.inl rfl))
    (differentiableAt_end h j (Or.inr rfl)) he hte.le
  have hwall := end_fst_eq h j he
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    rcases he with rfl | rfl <;> rcases hwall with hx | hx <;> rw [hx] <;> norm_num
  · rw [htr]
  · rw [htr]
    exact h.end_upward j e (by simpa using he)

/-- The velocity of the image in the box of an arc of a germ which is straight near the walls
is not zero. -/
theorem deriv_boxPoint_boxCore_ne_zero (j : Fin m) (t : ℝ) :
    deriv (fun t => boxPoint (boxCore (a j) t)) t ≠ 0 := by
  rcases lt_or_ge t (1 / 8) with h1 | h1
  · intro h0
    exact (arc_collar h hs j (Or.inl rfl) (t := t) (by linarith)).1 (by rw [h0]; rfl)
  rcases lt_or_ge (7 / 8) t with h2 | h2
  · intro h0
    exact (arc_collar h hs j (Or.inr rfl) (t := t) (by linarith)).1 (by rw [h0]; rfl)
  · obtain ⟨-, hd, hne, -⟩ := arc_middle h hs j ⟨h1, h2⟩
    rw [hd.deriv]
    exact boxStdVector_ne_zero hne

/-- The framing vector of the image in the box of an arc of a germ which is straight near the
walls is not tangent to the arc. -/
theorem boxVector_ne_smul_deriv (j : Fin m) (t k : ℝ) :
    boxVector (boxCore (a j) t) (boxTrans (a j) t) ≠
      k • deriv (fun t => boxPoint (boxCore (a j) t)) t := by
  rcases lt_or_ge t (1 / 8) with h1 | h1
  · obtain ⟨hw, hv1, hv3⟩ := arc_collar h hs j (Or.inl rfl) (t := t) (by linarith)
    exact boxVector_ne_smul_of_vertical hv1 hv3 hw k
  rcases lt_or_ge (7 / 8) t with h2 | h2
  · obtain ⟨hw, hv1, hv3⟩ := arc_collar h hs j (Or.inr rfl) (t := t) (by linarith)
    exact boxVector_ne_smul_of_vertical hv1 hv3 hw k
  · obtain ⟨hχ, hd, -, hne⟩ := arc_middle h hs j ⟨h1, h2⟩
    rw [hd.deriv, boxVector_of_boxCut_eq_zero hχ]
    exact boxStdVector_ne_smul hne k

/-- The images in the box of the arcs of a germ which is straight near the walls are embedded
and pairwise disjoint. -/
theorem boxPoint_boxCore_injective (j j' : Fin m) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1)
    (heq : boxPoint (boxCore (a j) t) = boxPoint (boxCore (a j') t')) : j = j' ∧ t = t' := by
  rw [boxCore_arc hs j ht, boxCore_arc hs j' ht'] at heq
  obtain ⟨hx, hz, hy⟩ := boxPoint_eq_imp heq
  by_cases hχ : boxCut (thickCoord (a j (t, 0))).1 = 1
  swap
  · exact h.arc_injective j j' t ht t' ht' (thickCoord_injective (hy hχ))
  have key : ∀ (i : Fin m) (r : ℝ), r ∈ Icc (0 : ℝ) 1 → boxCut ((a i (r, 0)).1.1 : ℝ) = 1 →
      ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ 0 ≤ (1 - 2 * e) * (r - e) ∧ (1 - 2 * e) * (r - e) ≤ 1 / 8 := by
    intro i r hr hcut
    rcases lt_or_ge r (1 / 8) with h1 | h1
    · exact ⟨0, Or.inl rfl, by linarith [hr.1], by linarith⟩
    rcases lt_or_ge (7 / 8) r with h2 | h2
    · exact ⟨1, Or.inr rfl, by linarith [hr.2], by linarith⟩
    · have hmid := fst_mem_Icc_of_middle h hs i ⟨h1, h2⟩
      rw [boxCut_of_mem ⟨by linarith [hmid.1], by linarith [hmid.2]⟩] at hcut
      exact absurd hcut zero_ne_one
  have hX : ((a j (t, 0)).1.1 : ℝ) = ((a j' (t', 0)).1.1 : ℝ) := hx
  have hZ : (a j (t, 0)).2 = (a j' (t', 0)).2 := hz
  have hχ' : boxCut ((a j' (t', 0)).1.1 : ℝ) = 1 := by
    rw [← hX]
    exact hχ
  obtain ⟨e, he, hd0, hd1⟩ := key j t ht hχ
  obtain ⟨e', he', hd0', hd1'⟩ := key j' t' ht' hχ'
  obtain ⟨hxe, hze⟩ := collar_point hs j he ht hd1
  obtain ⟨hxe', hze'⟩ := collar_point hs j' he' ht' hd1'
  have hwall := end_fst_eq h j he
  have hwall' := end_fst_eq h j' he'
  have hxx : ((a j (e, 0)).1.1 : ℝ) = ((a j' (e', 0)).1.1 : ℝ) ∧
      (1 - 2 * e) * (t - e) = (1 - 2 * e') * (t' - e') := by
    rw [hxe, hxe'] at hX
    rcases hwall with h0 | h0 <;> rcases hwall' with h0' | h0' <;> rw [h0, h0'] at hX ⊢ <;>
      constructor <;> linarith
  have hcc : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a j (e, 0)).1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a j' (e', 0)).1 := by
    rw [connectedComponentIn_boundary_strip (h.end_vertical j e (by simpa using he) 0).2,
      connectedComponentIn_boundary_strip (h.end_vertical j' e' (by simpa using he') 0).2, hxx.1]
  obtain ⟨hj, hee⟩ := h.end_height j j' e (by simpa using he) e' (by simpa using he') hcc
    (hze.symm.trans (hZ.trans hze'))
  refine ⟨hj, ?_⟩
  have hdd := hxx.2
  rw [← hee] at hdd
  have hne : (1 - 2 * e) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hcancel := mul_left_cancel₀ hne hdd
  linarith

/-- The images in the box of the arcs of a germ which is straight near the walls lie in the
open box away from their ends. -/
theorem boxPoint_boxCore_mem_openBox (j : Fin m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    boxPoint (boxCore (a j) t) ∈ TangleB.openBox 1 1 := by
  rw [boxCore_arc hs j (Ioo_subset_Icc_self ht)]
  exact boxPoint_mem_openBox (fst_mem_Ioo h j ht)

/-- The images in the box of the ends of the arcs of a germ which is straight near the walls
lie on the lines of the bottom and top faces. -/
theorem boxPoint_boxCore_mem_endLines (j : Fin m) {e : ℝ} (he : e = 0 ∨ e = 1) :
    boxPoint (boxCore (a j) e) ∈ TangleB.endLines 1 1 := by
  have hmem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  rw [boxCore_arc hs j hmem]
  exact boxPoint_mem_endLines (end_fst_eq h j he)

/-- The framing vector of the image in the box of an arc of a germ which is straight near the
walls is `(0, -1, 0)` at the two ends. -/
theorem boxVector_boxCore_end (j : Fin m) {e : ℝ} (he : e = 0 ∨ e = 1) :
    boxVector (boxCore (a j) e) (boxTrans (a j) e) = (0, -1, 0) := by
  have hmem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  refine boxVector_of_boxCut_eq_one ?_ _
  rw [boxCore_arc hs j hmem]
  change boxCut ((a j (e, 0)).1.1 : ℝ) = 1
  rcases end_fst_eq h j he with h0 | h0 <;> rw [h0]
  · exact boxCut_of_le (by norm_num)
  · exact boxCut_of_ge (by norm_num)

/-- The framing vector of the image in the box of an arc of a germ which is straight near the
walls is `boxFrame` on `[0, 1]`. -/
theorem boxVector_boxCore_eq_boxFrame (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    boxVector (boxCore (a j) t) (boxTrans (a j) t) = boxFrame (a j) t := by
  have hι : ContDiff ℝ ∞ fun s : ℝ => ((t, s) : ℝ × ℝ) := contDiff_prodMk_right t
  have hsm : ContDiff ℝ ∞ fun s : ℝ => thickCoord (a j (t, s)) :=
    contDiffOn_univ.1 ((contDiffOn_thickCoord_arc h j).comp hι.contDiffOn
      fun s _ => ⟨ht, mem_univ _⟩)
  rw [boxFrame_eq_boxVector (hsm.differentiable (by simp) 0), boxCore_arc hs j ht,
    boxTrans_arc h hs j ht]

/-- The velocity of the image in the box of a closed component of a germ which is straight near
the walls. -/
theorem hasDerivAt_boxMap_closed (i : Fin n) (t : ℝ) :
    HasDerivAt (fun t => boxMap (c i (t, 0)))
      (boxStdVector (thickCoord (c i (t, 0))) (deriv (fun t => thickCoord (c i (t, 0))) t)) t := by
  have hfun : (fun t => boxMap (c i (t, 0))) = fun t => boxStdPoint (thickCoord (c i (t, 0))) :=
    funext fun t => boxPoint_of_boxCut_eq_zero (q := thickCoord (c i (t, 0)))
      (boxCut_closed hs i t)
  have hsm : ContDiff ℝ ∞ fun t : ℝ => thickCoord (c i (t, 0)) :=
    (contDiff_thickCoord_closed h i).comp (contDiff_prodMk_left (0 : ℝ))
  rw [hfun]
  exact hasDerivAt_boxStdPoint (hsm.differentiable (by simp) t).hasDerivAt

/-- The velocity of the image in the box of a closed component of a germ which is straight near
the walls is not zero. -/
theorem deriv_boxMap_closed_ne_zero (i : Fin n) (t : ℝ) :
    deriv (fun t => boxMap (c i (t, 0))) t ≠ 0 := by
  have hk : DifferentiableAt ℝ (fun q => thickCoord (c i q)) (t, 0) :=
    (contDiff_thickCoord_closed h i).differentiable (by simp) _
  rw [(hasDerivAt_boxMap_closed h hs i t).deriv]
  exact boxStdVector_ne_zero (deriv_fst_ne_zero hk (injective_fderiv_closed h i t))

/-- The framing vector of the image in the box of a closed component of a germ which is straight
near the walls is not tangent to the component. -/
theorem boxFrame_closed_ne_smul (i : Fin n) (t k : ℝ) :
    boxFrame (c i) t ≠ k • deriv (fun t => boxMap (c i (t, 0))) t := by
  have hk : DifferentiableAt ℝ (fun q => thickCoord (c i q)) (t, 0) :=
    (contDiff_thickCoord_closed h i).differentiable (by simp) _
  rw [(hasDerivAt_boxMap_closed h hs i t).deriv, boxFrame_closed h i t,
    boxVector_of_boxCut_eq_zero (boxCut_closed hs i t)]
  exact boxStdVector_ne_smul (deriv_snd_ne_smul_deriv_fst hk (injective_fderiv_closed h i t)) k

/-- The images in the box of the closed components of a germ which is straight near the walls
are embedded and pairwise disjoint. -/
theorem boxMap_closed_injective (i i' : Fin n) {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (heq : boxMap (c i (t, 0)) = boxMap (c i' (t', 0))) :
    i = i' ∧ t = t' := by
  obtain ⟨-, -, hy⟩ := boxPoint_eq_imp (q := thickCoord (c i (t, 0)))
    (q' := thickCoord (c i' (t', 0))) heq
  have hne : boxCut (thickCoord (c i (t, 0))).1 ≠ 1 := by
    change boxCut ((c i (t, 0)).1.1 : ℝ) ≠ 1
    rw [boxCut_closed hs i t]
    exact zero_ne_one
  obtain ⟨hi, k, hk⟩ := h.closed.2.2.2.1 i i' t t' (thickCoord_injective (hy hne))
  refine ⟨hi, ?_⟩
  have h1 : (k : ℝ) < 1 := by linarith [ht.1, ht'.2]
  have h2 : (-1 : ℝ) < k := by linarith [ht.2, ht'.1]
  have h1' : k < 1 := by exact_mod_cast h1
  have h2' : -1 < k := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  rw [hk, hk0]
  simp

/-- The images in the box of the arcs of a germ which is straight near the walls do not meet
the images of the closed components. -/
theorem boxPoint_boxCore_ne_boxMap_closed (j : Fin m) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (t' : ℝ) : boxPoint (boxCore (a j) t) ≠ boxMap (c i (t', 0)) := by
  intro heq
  rw [boxCore_arc hs j ht] at heq
  obtain ⟨hx, -, hy⟩ := boxPoint_eq_imp (q := thickCoord (a j (t, 0)))
    (q' := thickCoord (c i (t', 0))) heq
  have hne : boxCut (thickCoord (a j (t, 0))).1 ≠ 1 := by
    rw [hx]
    change boxCut ((c i (t', 0)).1.1 : ℝ) ≠ 1
    rw [boxCut_closed hs i t']
    exact zero_ne_one
  exact h.closed_ne_arc i t' j t ht (thickCoord_injective (hy hne)).symm

/-- The framed tangle in the box of a germ of a tangle of the strip which is straight near the
walls: its arcs and closed components are the images of the cores under `boxMap`, and its
framing is `boxFrame`. -/
def boxTangle : FramedTangleB m n where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  arc j t := boxPoint (boxCore (a j) t)
  circle i t := boxMap (c i (t, 0))
  arc_contDiff j := contDiff_boxPoint.comp (contDiff_boxCore_arc h j)
  circle_contDiff i := contDiff_boxMap_closed h i
  circle_periodic i t := by
    show boxMap (c i (t + 1, 0)) = boxMap (c i (t, 0))
    rw [h.closed.2.1 i t 0]
  arc_deriv_ne_zero j t _ := deriv_boxPoint_boxCore_ne_zero h hs j t
  circle_deriv_ne_zero i t := deriv_boxMap_closed_ne_zero h hs i t
  arc_injective j j' _ ht _ ht' heq := boxPoint_boxCore_injective h hs j j' ht ht' heq
  circle_injective i i' _ ht _ ht' heq := boxMap_closed_injective h hs i i' ht ht' heq
  arc_ne_circle j i _ ht t' := boxPoint_boxCore_ne_boxMap_closed h hs j i ht t'
  arc_mem_openBox j _ ht := boxPoint_boxCore_mem_openBox h hs j ht
  circle_mem_openBox i t := boxMap_closed_mem_openBox hs i t
  arc_zero_mem j := boxPoint_boxCore_mem_endLines h hs j (Or.inl rfl)
  arc_one_mem j := boxPoint_boxCore_mem_endLines h hs j (Or.inr rfl)
  arcFrame j t := boxVector (boxCore (a j) t) (boxTrans (a j) t)
  circleFrame i t := boxFrame (c i) t
  arcFrame_not_tangent j t _ k := boxVector_ne_smul_deriv h hs j t k
  arcFrame_zero j := boxVector_boxCore_end h hs j (Or.inl rfl)
  arcFrame_one j := boxVector_boxCore_end h hs j (Or.inr rfl)
  arcFrame_contDiff j := contDiff_boxVector_arc h j
  circleFrame_not_tangent i t k := boxFrame_closed_ne_smul h hs i t k
  circleFrame_periodic i t := by
    show boxFrame (c i) (t + 1) = boxFrame (c i) t
    have hfun : ∀ s : ℝ, c i (t + 1, s) = c i (t, s) := fun s => h.closed.2.1 i t s
    simp only [boxFrame, hfun]
  circleFrame_contDiff i := contDiff_boxFrame_closed h i

/-- The framed tangle `boxTangle` is the image in the box of its germ. -/
theorem isBoxModel_boxTangle : IsBoxModel c a (boxTangle h hs) := by
  refine ⟨rfl, rfl, fun j t ht => ⟨?_, boxVector_boxCore_eq_boxFrame h hs j ht⟩,
    fun _ _ => ⟨rfl, rfl⟩⟩
  rw [boxMap_eq_boxPoint, ← boxCore_arc hs j ht]
  rfl

/-- A germ which is straight near the walls has an image in the box. -/
theorem exists_isBoxModel : ∃ B : FramedTangleB m n, IsBoxModel c a B :=
  ⟨boxTangle h hs, isBoxModel_boxTangle h hs⟩

end Box

/-! ### Two images of one germ, and the box family -/

/-- Two images of one germ are the same framed tangle with other parameters. -/
theorem IsBoxModel.isReparam {B B' : FramedTangleB m n} (h : IsBoxModel c a B)
    (h' : IsBoxModel c a B') : B.IsReparam B' := by
  have hid : TangleB.IsIncrDiffeo (id : ℝ → ℝ) :=
    ⟨contDiff_id, fun t => by rw [deriv_id]; exact one_pos, Function.surjective_id⟩
  refine ⟨1, 1, fun _ => id, fun _ => id, ⟨h.1.trans h'.1.symm, h.2.1.trans h'.2.1.symm,
    fun i => ⟨hid, rfl, rfl, fun t ht => ?_⟩, fun j => ⟨hid, fun t => rfl, fun t => ?_⟩⟩,
    fun i t ht => ?_, fun j t => ?_⟩
  · exact (h'.2.2.1 i t ht).1.trans (h.2.2.1 i t ht).1.symm
  · exact (h'.2.2.2 j t).1.trans (h.2.2.2 j t).1.symm
  · exact (h'.2.2.1 i t ht).2.trans (h.2.2.1 i t ht).2.symm
  · exact (h'.2.2.2 j t).2.trans (h.2.2.2 j t).2.symm

/-- **The box family.**  A family of germs which are straight near the walls gives a smooth
family of framed tangles in the box; its members at the times `0` and `1` are the images of the
germs at these times.  (The time is clamped by a smooth step; the arcs are affine near their
ends, which extends them to the line.) -/
theorem exists_isSmoothFamily_isBoxModel {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A)
    (hs : ∀ u ∈ Icc (0 : ℝ) 1, IsStraightEnded (C u) (A u)) :
    ∃ F : ℝ → FramedTangleB m n, FramedTangleB.IsSmoothFamily F ∧
      IsBoxModel (C 0) (A 0) (F 0) ∧ IsBoxModel (C 1) (A 1) (F 1) := by
  have hτ : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (Real.smoothTransition q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hA : ∀ j, ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ × ℝ => thickCoord (A (Real.smoothTransition q.1) j q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    intro j
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => thickCoord (A q.1 j q.2))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      contMDiffOn_iff_contDiffOn.1 (contMDiff_thickCoord.comp_contMDiffOn (h.contMDiffOn j))
    exact h1.comp hφ.contDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  have hC : ∀ i, ContDiff ℝ ∞
      fun q : ℝ × ℝ × ℝ => thickCoord (C (Real.smoothTransition q.1) i q.2) := by
    intro i
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => thickCoord (C q.1 i q.2) :=
      contMDiff_iff_contDiff.1 (contMDiff_thickCoord.comp (h.contMDiff i))
    exact h1.comp hφ
  have key : ∀ (u v : ℝ) (_ : u = v) (hg : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (C u) (A u))
      (hst : IsStraightEnded (C u) (A u)), IsBoxModel (C v) (A v) (boxTangle hg hst) := by
    rintro u v rfl hg hst
    exact isBoxModel_boxTangle hg hst
  refine ⟨fun u => boxTangle (h.isTangleGerm (hτ u)) (hs _ (hτ u)),
    ⟨⟨fun _ => rfl, fun _ => rfl, fun j => ?_, fun i => ?_⟩, fun j => ?_, fun i => ?_⟩,
    key _ 0 (Real.smoothTransition.zero_of_nonpos le_rfl) _ _,
    key _ 1 (Real.smoothTransition.one_of_one_le le_rfl) _ _⟩
  · have h2 := contDiff_boxPoint.comp
      (contDiff_boxCore (A := fun u => A (Real.smoothTransition u) j) (hA j))
    exact h2
  · exact contDiff_boxMap_family (C := fun u => C (Real.smoothTransition u) i) (hC i)
  · have h2 := contDiff_boxVector.comp
      ((contDiff_boxCore (A := fun u => A (Real.smoothTransition u) j) (hA j)).prodMk
        (contDiff_boxTrans (A := fun u => A (Real.smoothTransition u) j) (hA j)))
    exact h2
  · have h2 := contDiff_boxVector_family (C := fun u => C (Real.smoothTransition u) i) (hC i)
    have hfun : (fun p : ℝ × ℝ => boxFrame (C (Real.smoothTransition p.1) i) p.2) =
        fun p : ℝ × ℝ => boxVector (thickCoord (C (Real.smoothTransition p.1) i (p.2, 0)))
          (deriv (fun s => thickCoord (C (Real.smoothTransition p.1) i (p.2, s))) 0) :=
      funext fun p => boxFrame_closed (h.isTangleGerm (hτ p.1)) i p.2
    change ContDiff ℝ ∞ fun p : ℝ × ℝ => boxFrame (C (Real.smoothTransition p.1) i) p.2
    rw [hfun]
    exact h2

end Skein.Bigon
