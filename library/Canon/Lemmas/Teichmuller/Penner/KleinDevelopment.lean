/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.Cusp
import Canon.Lemmas.Teichmuller.DevelopedFaces
import Canon.Lemmas.Teichmuller.Penner.Horocycle

/-!
# A tessellation of the hyperbolic plane by ideal triangles of vectors

Let a family of ideal triangles be glued along their sides, their vertices being named by cusps,
and let every cusp be given a vector of the plane.  If every triangle is counterclockwise, any
two are separated by a side, no side is free and every point of the upper half-plane lies in one
of the triangles of vectors, then the glued space is homeomorphic to the upper half-plane by the
map that is `Teichmuller.kleinFace` on every triangle.

The side functions `Teichmuller.horoSide` of a point of a triangle of vectors are, up to one
positive factor, the combinations of the determinants `Teichmuller.vecDet3` with the weights of
the point as coefficients; this gives the injectivity, and the weights back from the point, which
gives the continuity of the inverse.

## Main statements

* `Teichmuller.horoPair_kleinFace`, `Teichmuller.horoSide_kleinFace`: the forms at a point of a
  triangle of vectors.
* `Teichmuller.exists_kleinFace_inverse`: the weights of a point of a triangle.
* `Teichmuller.exists_homeomorph_kleinFace`: the homeomorphism.
-/

open UpperHalfPlane Topology Surface Surface.IdealRealization

namespace Teichmuller

variable {F : Type*} {P : F → Fin 3 → ℝ × ℝ} (hP : ∀ p, 0 < vecDet3 (P p 0) (P p 1) (P p 2))
include hP

/-- The last coefficient of the form of a point of a triangle of vectors is positive. -/
theorem kleinCoeff_snd_sq_pos (f : F) (y : idealTriangle) :
    0 < kleinCoeff P (fun U => U.2 ^ 2) f y := by
  obtain ⟨h1, h2, h3⟩ := vecDet3_ne_zero (hP f)
  have hs := idealTriangle_sum_three y.2
  exact kleinTri_last_pos h1 h2 h3 (idealTriangle_nonneg y.2 0) (idealTriangle_nonneg y.2 1)
    (idealTriangle_nonneg y.2 2) (by have := idealTriangle_lt_one y.2 2; linarith)
    (by have := idealTriangle_lt_one y.2 0; linarith)
    (by have := idealTriangle_lt_one y.2 1; linarith)

/-- The bilinear form at a point of a triangle of vectors is, up to a positive factor, the
combination with its weights of the products of the determinants. -/
theorem horoPair_kleinFace (f : F) (y : idealTriangle) (v w : ℝ × ℝ) :
    kleinCoeff P (fun U => U.2 ^ 2) f y * (kleinFace P hP f y).im *
        horoPair (kleinFace P hP f y) v w =
      kleinCoeff P (fun U => vecDet U v * vecDet U w) f y := by
  have hC := kleinCoeff_snd_sq_pos hP f y
  set z := kleinFace P hP f y with hzdef
  have hz : (z : ℂ) = kleinTri (P f 0) (P f 1) (P f 2) ((y : Fin 3 → ℝ) 0) ((y : Fin 3 → ℝ) 1)
      ((y : Fin 3 → ℝ) 2) := rfl
  rw [kleinTri] at hz
  obtain ⟨h1, h2⟩ := (eq_kleinPoint_iff hC z).1 hz
  rw [coe_re] at h1
  rw [Complex.normSq_apply, coe_re, coe_im] at h2
  simp only [kleinCoeff] at h1 h2 ⊢
  have hy := z.im_pos.ne'
  simp only [horoPair, vecDet]
  field_simp
  linear_combination (v.2 * w.2) * h2 - (v.1 * w.2 + v.2 * w.1) * h1

/-- The side function at a point of a triangle of vectors is, up to a positive factor, the
combination with its weights of the orientations. -/
theorem horoSide_kleinFace (f : F) (y : idealTriangle) (v w : ℝ × ℝ) :
    kleinCoeff P (fun U => U.2 ^ 2) f y * (kleinFace P hP f y).im *
        horoSide (kleinFace P hP f y) v w =
      kleinCoeff P (fun U => vecDet3 v U w) f y := by
  rw [horoSide, mul_left_comm, horoPair_kleinFace hP f y v w]
  simp only [kleinCoeff, vecDet3, vecDet]
  ring

/-- The side function of the side `k` at a point of the triangle. -/
theorem horoSide_kleinFace_side (f : F) (y : idealTriangle) (k : Fin 3) :
    kleinCoeff P (fun U => U.2 ^ 2) f y * (kleinFace P hP f y).im *
        horoSide (kleinFace P hP f y) (P f k) (P f (k + 1)) =
      -((y : Fin 3 → ℝ) (k + 2) * vecDet3 (P f k) (P f (k + 1)) (P f (k + 2))) := by
  rw [horoSide_kleinFace hP, kleinCoeff_cyclic _ f k]
  simp only [vecDet3, vecDet]
  ring

/-- A point of a triangle of vectors is on the non-positive side of its three sides. -/
theorem horoSide_kleinFace_nonpos (f : F) (y : idealTriangle) (k : Fin 3) :
    horoSide (kleinFace P hP f y) (P f k) (P f (k + 1)) ≤ 0 := by
  have h := horoSide_kleinFace_side hP f y k
  have hpos := mul_pos (kleinCoeff_snd_sq_pos hP f y) (kleinFace P hP f y).im_pos
  have := mul_nonneg (idealTriangle_nonneg y.2 (k + 2)) (vecDet3_cyclic P hP f k).le
  nlinarith

/-- A point of a triangle of vectors with positive weight at a vertex is strictly on the inner
side of the opposite side. -/
theorem horoSide_kleinFace_neg (f : F) (y : idealTriangle) (k : Fin 3)
    (hy : 0 < (y : Fin 3 → ℝ) (k + 2)) :
    horoSide (kleinFace P hP f y) (P f k) (P f (k + 1)) < 0 := by
  have h := horoSide_kleinFace_side hP f y k
  have hpos := mul_pos (kleinCoeff_snd_sq_pos hP f y) (kleinFace P hP f y).im_pos
  have := mul_pos hy (vecDet3_cyclic P hP f k)
  nlinarith

/-- **The weights of a point**: the points on the non-positive side of the three sides of a
triangle of vectors are its points, with continuously varying weights. -/
theorem exists_kleinFace_inverse (f : F) :
    ∃ ψ : {z : ℍ // ∀ k, horoSide z (P f k) (P f (k + 1)) ≤ 0} → idealTriangle,
      Continuous ψ ∧ ∀ z, kleinFace P hP f (ψ z) = z := by
  classical
  let good : ℍ → Prop := fun z => ∀ k, horoSide z (P f k) (P f (k + 1)) ≤ 0
  set w : Subtype good → Fin 3 → ℝ := fun z i => -horoSide z.1 (P f (i + 1)) (P f (i + 2)) with hw
  have hnonneg : ∀ z i, 0 ≤ w z i := by
    intro z i
    have := z.2 (i + 1)
    rw [add_assoc] at this
    simp only [hw]
    simpa using this
  have htwo : ∀ z (i : Fin 3), 0 < w z i + w z (i + 1) := by
    intro z i
    by_contra hle
    have e1 : w z i = 0 := le_antisymm (by linarith [hnonneg z (i + 1)]) (hnonneg z i)
    have e2 : w z (i + 1) = 0 := le_antisymm (by linarith [hnonneg z i]) (hnonneg z (i + 1))
    obtain ⟨hUV, hVW, hWU⟩ := vecDet3_ne_zero (vecDet3_cyclic P hP f i)
    have hne : P f (i + 2) ≠ 0 := fun e => hWU (by simp [e, vecDet])
    have hpos := horoHeight_pos z.1 hne
    have key : horoHeight z.1 (P f (i + 2)) * vecDet (P f i) (P f (i + 1)) =
        vecDet (P f (i + 2)) (P f (i + 1)) * horoPair z.1 (P f i) (P f (i + 2)) +
          vecDet (P f i) (P f (i + 2)) * horoPair z.1 (P f (i + 1)) (P f (i + 2)) := by
      have := z.1.im_pos.ne'
      simp only [horoHeight, horoPair, vecDet]
      field_simp
      ring
    have e3 : i + 1 + 1 = i + 2 := by rw [add_assoc]; rfl
    have e4 : i + 1 + 2 = i := by rw [add_assoc]; simp
    simp only [hw, neg_eq_zero, horoSide, mul_eq_zero, hVW, false_or] at e1
    simp only [hw, neg_eq_zero, horoSide, mul_eq_zero, e3, e4, hWU, false_or] at e2
    rw [horoPair_comm] at e2
    rw [e1, e2, mul_zero, mul_zero, add_zero] at key
    exact hUV ((mul_eq_zero.1 key).resolve_left hpos.ne')
  have hsum : ∀ z, 0 < ∑ i, w z i := by
    intro z
    have h01 : 0 < w z 0 + w z 1 := by simpa using htwo z 0
    have := hnonneg z 2
    rw [Fin.sum_univ_three]
    linarith
  have hmem : ∀ z, (fun i => w z i / ∑ j, w z j) ∈ idealTriangle := by
    intro z
    rw [mem_idealTriangle_iff]
    refine ⟨fun i => div_nonneg (hnonneg z i) (hsum z).le, ?_, fun i => ?_⟩
    · rw [← Fin.sum_univ_three (f := fun i => w z i / ∑ j, w z j), ← Finset.sum_div,
        div_self (hsum z).ne']
    · refine ne_of_lt ?_
      rw [div_lt_one (hsum z), Fin.sum_univ_three]
      have := htwo z (i + 1)
      fin_cases i <;> simp at this ⊢ <;> linarith
  refine ⟨fun z => ⟨_, hmem z⟩, ?_, fun z => ?_⟩
  · have hc : ∀ v v' : ℝ × ℝ, Continuous fun z : Subtype good => horoSide z.1 v v' := by
      intro v v'
      have hre : Continuous fun z : Subtype good => z.1.re := UpperHalfPlane.continuous_re.comp continuous_subtype_val
      have him : Continuous fun z : Subtype good => z.1.im := UpperHalfPlane.continuous_im.comp continuous_subtype_val
      simp only [horoSide, horoPair]
      exact continuous_const.mul ((by fun_prop : Continuous fun z : Subtype good =>
        (v.1 - z.1.re * v.2) * (v'.1 - z.1.re * v'.2) + z.1.im * v.2 * (z.1.im * v'.2)).div him
        fun z => z.1.im_pos.ne')
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (hc _ _).neg.div (continuous_finsetSum _ fun j _ => (hc _ _).neg) fun z => (hsum z).ne'
  · apply UpperHalfPlane.ext
    change kleinTri (P f 0) (P f 1) (P f 2) (w z 0 / _) (w z 1 / _) (w z 2 / _) = (z.1 : ℂ)
    rw [eq_kleinTri_horoSide z.1 (hP f)]
    have hs := hsum z
    generalize ∑ j, w z j = s at hs
    simp only [hw]
    have e : ∀ {A B C : ℝ}, kleinPoint (A / s) (B / s) (C / s) = kleinPoint A B C := by
      intro A B C
      unfold kleinPoint
      have hd : A / s * (C / s) - (B / s) ^ 2 = (A * C - B ^ 2) / s ^ 2 := by
        field_simp
      rw [hd, Real.sqrt_div' _ (sq_nonneg s), Real.sqrt_sq hs.le, div_div_div_cancel_right₀ hs.ne',
        div_div_div_cancel_right₀ hs.ne']
    simp only [kleinTri, div_mul_eq_mul_div, ← add_div, e]
    rfl

omit hP in
/-- A side function is continuous. -/
theorem continuous_horoSide (v w : ℝ × ℝ) : Continuous fun z : ℍ => horoSide z v w := by
  simp only [horoSide, horoPair]
  exact continuous_const.mul ((((continuous_const.sub
    (UpperHalfPlane.continuous_re.mul continuous_const)).mul (continuous_const.sub
    (UpperHalfPlane.continuous_re.mul continuous_const))).add
    ((UpperHalfPlane.continuous_im.mul continuous_const).mul
      (UpperHalfPlane.continuous_im.mul continuous_const))).div UpperHalfPlane.continuous_im
    fun z => z.im_pos.ne')

omit hP

variable {E C : Type*} {side : F → Fin 3 → E} {vert : F → Fin 3 → C}

/-- **The tessellation.**  If the triangles of vectors are separated by their sides, no side is
free and every point lies in one of them, the space glued from them is the upper half-plane. -/
theorem exists_homeomorph_kleinFace (h : IsVertexLabelling side vert) (u : C → ℝ × ℝ)
    (hpos : ∀ f, 0 < vecDet3 (u (vert f 0)) (u (vert f 1)) (u (vert f 2)))
    (hsep : ∀ f g, f ≠ g → ∃ k, ∀ j, vert g j = vert f k ∨ vert g j = vert f (k + 1) ∨
      0 < vecDet3 (u (vert f k)) (u (vert g j)) (u (vert f (k + 1))))
    (hside : ∀ f g k l, vert f k = vert g (l + 1) → vert f (k + 1) = vert g l →
      side f k = side g l)
    (hfull : ∀ f k, ∃ g l, (f, k) ≠ (g, l) ∧ side f k = side g l)
    (hcover : ∀ z : ℍ, ∃ f, ∀ k, horoSide z (u (vert f k)) (u (vert f (k + 1))) ≤ 0) :
    ∃ Φ : IdealRealization side ≃ₜ ℍ, ∀ f y,
      Φ (IdealRealization.mk side f y) = kleinFace (fun f k => u (vert f k)) hpos f y := by
  set P : F → Fin 3 → ℝ × ℝ := fun f k => u (vert f k)
  replace hpos : ∀ f, 0 < vecDet3 (P f 0) (P f 1) (P f 2) := hpos
  -- the triangles taken one by one
  have hfam := isDevelopedFamily_kleinFace (P := P) (side := fun (f : F) (k : Fin 3) => (f, k)) hpos
    (fun _ => 1) (fun p k q l hne e => absurd e hne) (fun p k q l hne e => absurd e hne)
  have hglue : ∀ a b : (_ : F) × idealTriangle, SideGlued side a b →
      kleinFace P hpos a.1 a.2 = kleinFace P hpos b.1 b.2 := by
    rintro ⟨p, y⟩ ⟨q, y'⟩ ⟨k, l, hne, hs, hy, hy', h1, h2⟩
    obtain ⟨e1, e2⟩ := h.eq_of_side_eq p q k l hne hs
    apply UpperHalfPlane.ext
    simp only at hy hy' h1 h2
    change (kleinFace P hpos p y : ℂ) = (kleinFace P hpos q y' : ℂ)
    rw [coe_kleinFace hpos p k y, coe_kleinFace hpos q l y', hy, hy', h1, h2]
    simp only [P, ← e1, ← e2]
    exact kleinTri_side _ _ _ _ _ _
  set dev : IdealRealization side → ℍ := IdealRealization.lift (kleinFace P hpos) hglue
  have hdev : ∀ f y, dev (IdealRealization.mk side f y) = kleinFace P hpos f y := fun _ _ => rfl
  have hinj : Function.Injective dev := by
    intro a b hab
    obtain ⟨f, x, rfl⟩ := exists_rep a
    obtain ⟨g, y, rfl⟩ := exists_rep b
    rw [hdev, hdev] at hab
    by_cases hfg : f = g
    · subst hfg
      rw [hfam.injective_face f hab]
    obtain ⟨k, hk⟩ := hsep f g hfg
    set z := kleinFace P hpos f x with hz
    -- both sides of the separating geodesic
    have hf : horoSide z (P f k) (P f (k + 1)) ≤ 0 := horoSide_kleinFace_nonpos hpos f x k
    have hterm : ∀ j, 0 ≤ (y : Fin 3 → ℝ) j * vecDet3 (P f k) (P g j) (P f (k + 1)) := by
      intro j
      refine mul_nonneg (idealTriangle_nonneg y.2 j) ?_
      rcases hk j with e | e | e
      · simp [P, e, vecDet3, vecDet, mul_comm]
      · simp [P, e, vecDet3, vecDet, mul_comm]
      · exact e.le
    have hg := horoSide_kleinFace hpos g y (P f k) (P f (k + 1))
    rw [← hab] at hg
    have hpos' := mul_pos (kleinCoeff_snd_sq_pos hpos g y) z.im_pos
    have hle := mul_nonpos_of_nonneg_of_nonpos hpos'.le hf
    rw [hg, kleinCoeff] at hle
    have t0 := hterm 0
    have t1 := hterm 1
    have t2 := hterm 2
    have hz0 : ∀ j, (y : Fin 3 → ℝ) j * vecDet3 (P f k) (P g j) (P f (k + 1)) = 0 := by
      intro j
      fin_cases j <;> dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    have hs0 : horoSide z (P f k) (P f (k + 1)) = 0 := by
      refine (mul_eq_zero.1 (hg.trans ?_)).resolve_left hpos'.ne'
      rw [kleinCoeff, hz0 0, hz0 1, hz0 2]
      simp
    have hx0 : (x : Fin 3 → ℝ) (k + 2) = 0 := by
      have e := horoSide_kleinFace_side hpos f x k
      rw [← hz, hs0, mul_zero] at e
      exact (mul_eq_zero.1 (neg_eq_zero.1 e.symm)).resolve_right (vecDet3_cyclic P hpos f k).ne'
    have hend : ∀ j, (y : Fin 3 → ℝ) j ≠ 0 → vert g j = vert f k ∨ vert g j = vert f (k + 1) := by
      intro j hj
      rcases hk j with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd ((mul_eq_zero.1 (hz0 j)).resolve_left hj) e.ne'
    obtain ⟨m, hm⟩ : ∃ m : Fin 3, (y : Fin 3 → ℝ) m = 0 := by
      by_contra hcon
      push Not at hcon
      have i01 : vert g 0 ≠ vert g 1 := fun e => absurd (h.injective g e) (by decide)
      have i02 : vert g 0 ≠ vert g 2 := fun e => absurd (h.injective g e) (by decide)
      have i12 : vert g 1 ≠ vert g 2 := fun e => absurd (h.injective g e) (by decide)
      rcases hend 0 (hcon 0) with c0 | c0 <;> rcases hend 1 (hcon 1) with c1 | c1 <;>
        rcases hend 2 (hcon 2) with c2 | c2 <;> simp_all
    obtain ⟨l, rfl⟩ : ∃ l : Fin 3, m = l + 2 := ⟨m + 1, by fin_cases m <;> rfl⟩
    obtain ⟨yl, yl1⟩ := idealTriangle_pos_of_side y.2 hm
    have il : vert g l ≠ vert g (l + 1) := h.ne_add_one g l
    have hopp : vert g l = vert f (k + 1) ∧ vert g (l + 1) = vert f k := by
      rcases hend l yl.ne' with cl | cl <;> rcases hend (l + 1) yl1.ne' with cl1 | cl1
      · exact absurd (cl.trans cl1.symm) il
      · exfalso
        have hp := vecDet3_cyclic P hpos g l
        rcases hk (l + 2) with e | e | e
        · exact h.ne_add_two g l (cl.trans e.symm)
        · exact absurd (h.injective g (cl1.trans e.symm)) (by fin_cases l <;> decide)
        · simp only [P, cl, cl1] at hp
          simp only [vecDet3, vecDet] at hp e
          linarith
      · exact ⟨cl, cl1⟩
      · exact absurd (cl.trans cl1.symm) il
    -- the point of `g` glued to the point of `f`
    obtain ⟨x0, x1⟩ := idealTriangle_pos_of_side x.2 hx0
    have hxs := idealTriangle_sum x.2 k
    rw [hx0, add_zero] at hxs
    have hm' : sideAt l ((x : Fin 3 → ℝ) k) ∈ idealTriangle :=
      sideAt_mem l x0 (by linarith)
    have hg' : SideGlued side ⟨f, x⟩ ⟨g, ⟨_, hm'⟩⟩ := by
      refine ⟨k, l, fun e => hfg (congrArg Prod.fst e), hside f g k l hopp.2.symm hopp.1.symm,
        hx0, sideAt_add_two l _, ?_, sideAt_add_one l _⟩
      change sideAt l ((x : Fin 3 → ℝ) k) l = (x : Fin 3 → ℝ) (k + 1)
      rw [sideAt_self]
      linarith
    have e : kleinFace P hpos g ⟨_, hm'⟩ = kleinFace P hpos g y := (hglue _ _ hg').symm.trans hab
    rw [mk_eq_mk_of_glued hg', hfam.injective_face g e]
  have hsurj : Function.Surjective dev := by
    intro z
    obtain ⟨f, hf⟩ := hcover z
    obtain ⟨ψ, -, hψ⟩ := exists_kleinFace_inverse hpos f
    exact ⟨IdealRealization.mk side f (ψ ⟨z, hf⟩), hψ ⟨z, hf⟩⟩
  set Φ := Equiv.ofBijective dev ⟨hinj, hsurj⟩
  have hsymm : ∀ f, ContinuousOn Φ.symm {z | ∀ k, horoSide z (P f k) (P f (k + 1)) ≤ 0} := by
    intro f
    obtain ⟨ψ, hψc, hψ⟩ := exists_kleinFace_inverse hpos f
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_mk side f).comp hψc).congr fun z => ?_
    refine (Φ.symm_apply_eq.2 ?_).symm
    exact (hψ z).symm
  have hclosed : ∀ f, IsClosed {z : ℍ | ∀ k, horoSide z (P f k) (P f (k + 1)) ≤ 0} := fun f => by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le (continuous_horoSide _ _) continuous_const
  refine ⟨⟨Φ, IdealRealization.continuous_lift _ hfam.continuous, ?_⟩, hdev⟩
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨a, rfl⟩ := hsurj z₀
  obtain ⟨f, x, rfl⟩ := exists_rep a
  rw [hdev]
  by_cases hint : ∀ k : Fin 3, 0 < (x : Fin 3 → ℝ) (k + 2)
  · refine (hsymm f).continuousAt ?_
    have hmem : ∀ k, ∀ᶠ z in 𝓝 (kleinFace P hpos f x),
        horoSide z (P f k) (P f (k + 1)) < 0 := fun k =>
      (continuous_horoSide _ _).continuousAt.eventually_lt continuousAt_const
        (horoSide_kleinFace_neg hpos f x k (hint k))
    filter_upwards [hmem 0, hmem 1, hmem 2] with z h0 h1 h2 k
    fin_cases k
    exacts [h0.le, h1.le, h2.le]
  · push Not at hint
    obtain ⟨k, hk⟩ := hint
    have hx0 : (x : Fin 3 → ℝ) (k + 2) = 0 := le_antisymm hk (idealTriangle_nonneg x.2 _)
    obtain ⟨x0, x1⟩ := idealTriangle_pos_of_side x.2 hx0
    obtain ⟨g, l, hne, hs⟩ := hfull f k
    obtain ⟨e1, e2⟩ := h.eq_of_side_eq f g k l hne hs
    have hxs := idealTriangle_sum x.2 k
    rw [hx0, add_zero] at hxs
    have hm' : sideAt l ((x : Fin 3 → ℝ) k) ∈ idealTriangle :=
      sideAt_mem l x0 (by linarith)
    have hg' : SideGlued side ⟨f, x⟩ ⟨g, ⟨_, hm'⟩⟩ := by
      refine ⟨k, l, hne, hs, hx0, sideAt_add_two l _, ?_, sideAt_add_one l _⟩
      change sideAt l ((x : Fin 3 → ℝ) k) l = (x : Fin 3 → ℝ) (k + 1)
      rw [sideAt_self]
      linarith
    have e := hglue _ _ hg'
    have hfk : ∀ i, i ≠ k → ∀ᶠ z in 𝓝 (kleinFace P hpos f x),
        horoSide z (P f i) (P f (i + 1)) < 0 := fun i hi =>
      (continuous_horoSide _ _).continuousAt.eventually_lt continuousAt_const
        (horoSide_kleinFace_neg hpos f x i (by
          fin_cases i <;> fin_cases k <;> simp at hi x0 x1 ⊢ <;> assumption))
    have hgl : ∀ i, i ≠ l → ∀ᶠ z in 𝓝 (kleinFace P hpos f x),
        horoSide z (P g i) (P g (i + 1)) < 0 := fun i hi => by
      refine (continuous_horoSide _ _).continuousAt.eventually_lt continuousAt_const ?_
      rw [show kleinFace P hpos f x = kleinFace P hpos g ⟨_, hm'⟩ from e]
      refine horoSide_kleinFace_neg hpos g _ i ?_
      obtain ⟨y0, y1⟩ := idealTriangle_pos_of_side hm' (sideAt_add_two l _)
      fin_cases i <;> fin_cases l <;> simp at hi y0 y1 ⊢ <;> assumption
    refine ((hsymm f).union_of_isClosed (hsymm g) (hclosed f) (hclosed g)).continuousAt ?_
    have e3 : k + 1 + 1 = k + 2 := by rw [add_assoc]; rfl
    have e4 : l + 1 + 1 = l + 2 := by rw [add_assoc]; rfl
    have ek : k + 1 ≠ k ∧ k + 2 ≠ k := by fin_cases k <;> decide
    have el : l + 1 ≠ l ∧ l + 2 ≠ l := by fin_cases l <;> decide
    filter_upwards [hfk _ ek.1, hfk _ ek.2, hgl _ el.1, hgl _ el.2] with z a1 a2 b1 b2
    have cases3 : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
    rcases le_total (horoSide z (P f k) (P f (k + 1))) 0 with hz | hz
    · refine Or.inl fun i => ?_
      rcases cases3 i k with rfl | rfl | rfl
      exacts [hz, a1.le, a2.le]
    · refine Or.inr fun i => ?_
      rcases cases3 i l with rfl | rfl | rfl
      · simp only [P, ← e1, ← e2]
        rw [horoSide_swap]
        exact neg_nonpos.2 hz
      exacts [b1.le, b2.le]

end Teichmuller
