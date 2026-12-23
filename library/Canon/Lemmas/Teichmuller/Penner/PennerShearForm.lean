/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Innermost
import Canon.Lemmas.Teichmuller.DevelopedFaces
import Canon.Lemmas.Teichmuller.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.ShearHolonomy
import Canon.Teichmuller.Shear

/-!
# Shear parameters in Penner coordinates

The model of a decorated point by horocycle vectors develops the faces of the triangulation onto
the ideal triangles of their vectors.  In the metric it gives the edges are geodesics, and the
shear parameter of an edge is the quotient of the products of the Penner coordinates of the two
pairs of opposite sides of its quadrilateral.

## Main statements

* `Teichmuller.exists_point_isShearCoordinates`: the metric and its shear parameters.
* `Teichmuller.shear_eq_sideCrossRatio`: the metrics of the class with `T` geodesic have no
  others.
-/

open UpperHalfPlane Topology Filter FareySet FareySet.IdealTriangulation Surface
open Surface.IdealRealization
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {j : S → Sbar} {g n : ℕ}
  {F E : Type*}

/-- The quotient of the products at the edge under the side `k` of `f` and `k'` of `f'`. -/
def sideCrossRatio (side : F → Fin 3 → E) (y : E → ℝ) (a b : F × Fin 3) : ℝ :=
  y (side a.1 (a.2 + 1)) * y (side b.1 (b.2 + 1)) /
    (y (side a.1 (a.2 + 2)) * y (side b.1 (b.2 + 2)))

/-- **The shear parameters of given Penner coordinates.**  At the decorated point with the Penner
coordinates `y` some metric of the class has shear parameters along `T`, and they are the
quotients `y a * y c / (y b * y d)` of the quadrilaterals. -/
theorem exists_point_isShearCoordinates (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F E) {y : E → ℝ} (hy : ∀ e, 0 < y e) :
    ∃ x : DecoratedSpace j,
      (∀ e, Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) = y e) ∧
      ∃ (p : ℍ → S) (hp : IsFiniteAreaUniformization p) (s : E → ℝ),
        x.forget = FiniteAreaSpace.mk p hp ∧ IsShearCoordinates T p id s ∧
        ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
          s (T.side f k) = sideCrossRatio T.side y (f, k) (f', k') := by
  classical
  have : Finite E := T.finite_edges
  have := T.finite_faces
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨N, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  set lam₀ : Surface.IdealTriangulation S (Fin N) E := T.reindexBoth ε.symm (Equiv.refl E)
    with hlam₀
  obtain ⟨G, C, X, _, _, _, _, _, _, P, cusp, Tf, π, hπ, hL⟩ := exists_marking_of_connected lam₀
  have := Tf.isFareyAction
  obtain ⟨B⟩ := Developing.nonempty_baseFace (T := Tf)
  set u : C → ℝ × ℝ := pennerVec Tf y B with hu_def
  have hin : ∀ a b, Tf.IsEdge s(a, b) → ∃ c, sbtw a c b := fun a b h => by
    obtain ⟨i, hi⟩ := Tf.isEdge_iff_exists.1 h
    exact Tf.isInnerEdge_of_isOfType hS.isOfType i a b hi
  have hu : ∀ a b c, Tf.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b) :=
    fun a b c h hc => vecDet3_pennerVec_pos Tf hy B h hc
  have hd : ∀ a b i, Tf.label s(a, b) = some i → |vecDet (u a) (u b)| = y i :=
    fun a b i h => abs_vecDet_pennerVec Tf hy B hin h
  obtain ⟨a₀, b₀, d₀, -, -, -⟩ := Tf.exists_three
  obtain ⟨v₀, y₀, z₀, hc₀, -⟩ := exists_isCorner_of_cusp Tf.not_crosses Tf.finite_crosses
    Tf.exists_crosses Tf.exists_three a₀
  obtain ⟨i₀, -⟩ := Option.isSome_iff_exists.1 hc₀.2.1
  have : Nonempty E := ⟨i₀⟩
  obtain ⟨i₁, h₁⟩ := Finite.exists_min y
  obtain ⟨i₂, h₂⟩ := Finite.exists_max y
  have hlo : ∀ a b, Tf.IsEdge s(a, b) → y i₁ ≤ |vecDet (u a) (u b)| := fun a b h => by
    obtain ⟨i, hi⟩ := Tf.isEdge_iff_exists.1 h
    rw [hd a b i hi]
    exact h₁ i
  have hhi : ∀ a b, Tf.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ y i₂ := fun a b h => by
    obtain ⟨i, hi⟩ := Tf.isEdge_iff_exists.1 h
    rw [hd a b i hi]
    exact h₂ i
  obtain ⟨c0, hsec, Θ, hsurj, hlab, hΘp, hΘG, hΘc⟩ := Tf.exists_homeomorph_modelCover_of lam₀ hπ hL
  set vert : G × Fin N → Fin 3 → C := fun q k => cornerVertex (q.1 • c0 q.2) k with hvert
  have hV : IsVertexLabelling (liftedSide G c0) vert := hsec.isVertexLabelling
  have hpos := hsec.vecDet3_cornerVertex_pos hu
  obtain ⟨Φ, hΦ, hcusp, heq⟩ := exists_homeomorph_developed_of Tf hin hu (hy i₁) hlo hhi hsec Θ
    hsurj hΘG hΘc hpos
  obtain ⟨x, hx⟩ := exists_isVectorModel_of_developed hS Tf B hu
    (fun a b i h a' b' h' => (hd a b i h).trans (hd a' b' i h').symm) (hy i₁) hlo hhi hcusp heq
  have hval : ∀ e, Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2) = y e := fun e => by
    obtain ⟨s, hs⟩ := Tf.exists_label_eq e
    induction s using Sym2.ind with
    | _ a b => ?_
    have h := (hx.signedLength_edgeSet hS (fun a b h => vecDet_pennerVec_ne_zero Tf hy B h)
      hπ hL hs).2
    rw [show lam₀.edgeSet e = T.edgeSet e by
      rw [hlam₀, Surface.IdealTriangulation.reindexBoth_edgeSet]; rfl] at h
    rw [h, mul_div_cancel_left₀ _ two_ne_zero, hd a b e hs, Real.exp_log (hy e)]
  obtain ⟨hp, hforget⟩ := hx.forget_eq
  -- the labels of the lifted sides
  have hlabel : ∀ (q : G × Fin N) k,
      Tf.label s(vert q k, vert q (k + 1)) = some (lam₀.side q.2 k) := by
    intro q k
    have h := Tf.label_smul q.1 (cornerSide (c0 q.2) k)
    rw [← cornerSide_smul, hlab q.2 k] at h
    exact h
  have hedge : ∀ q k, Tf.IsEdge s(vert q k, vert q (k + 1)) := fun q k =>
    Tf.isEdge_of_label_eq_some (hlabel q k)
  -- the quotient depends only on the edge
  have huniq : ∀ a b a' b' : Fin N × Fin 3, a ≠ b → a' ≠ b' →
      lam₀.side a.1 a.2 = lam₀.side b.1 b.2 → lam₀.side a'.1 a'.2 = lam₀.side b'.1 b'.2 →
      lam₀.side a.1 a.2 = lam₀.side a'.1 a'.2 →
      sideCrossRatio lam₀.side y a b = sideCrossRatio lam₀.side y a' b' := by
    intro a b a' b' hab hab' h h' he
    have k1 := (lam₀.side_le_two a b a' h (h.symm.trans he)).resolve_left hab
    have k2 := (lam₀.side_le_two a b b' h (h.symm.trans (he.trans h'))).resolve_left hab
    rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl
    all_goals first
      | exact absurd rfl hab'
      | rfl
      | (simp only [sideCrossRatio]; ring)
  have htwo : ∀ (f : Fin N) (k : Fin 3),
      ∃ b : Fin N × Fin 3, (f, k) ≠ b ∧ lam₀.side f k = lam₀.side b.1 b.2 := by
    intro f k
    by_contra hb
    push Not at hb
    refine lam₀.not_isBoundarySide_of_isOfType hS.isOfType f k fun r hr => ?_
    by_contra hne
    exact hb r (fun e => hne e.symm) hr.symm
  choose prim hprim using fun e => lam₀.side_surjective e
  choose kk hkk using hprim
  choose other hother using fun e => htwo (prim e) (kk e)
  set s : E → ℝ := fun e => sideCrossRatio lam₀.side y (prim e, kk e) (other e) with hs_def
  have hs : ∀ a b : Fin N × Fin 3, a ≠ b → lam₀.side a.1 a.2 = lam₀.side b.1 b.2 →
      s (lam₀.side a.1 a.2) = sideCrossRatio lam₀.side y a b := fun a b hab h => by
    set e := lam₀.side a.1 a.2 with he
    exact huniq _ _ _ _ (hother e).1 hab (hother e).2 h (hkk e)
  have hspos : ∀ e, 0 < s e := fun e =>
    div_pos (mul_pos (hy _) (hy _)) (mul_pos (hy _) (hy _))
  -- the developed family
  set x' : Sym2 C → ℝ := fun t => (Tf.label t).elim 1 s with hx'
  have hside : ∀ q k, x' (liftedSide G c0 q k) = s (lam₀.side q.2 k) := fun q k => by
    have h : Tf.label (liftedSide G c0 q k) = some (lam₀.side q.2 k) := hlabel q k
    rw [hx']
    simp only [h, Option.elim_some]
  have hshare : ∀ p k q l, (p, k) ≠ (q, l) → liftedSide G c0 p k = liftedSide G c0 q l →
      u (vert q l) = u (vert p (k + 1)) ∧ u (vert q (l + 1)) = u (vert p k) := fun p k q l hne h =>
    ⟨congrArg u (hV.eq_of_side_eq p q k l hne h).2.symm,
      congrArg u (hV.eq_of_side_eq p q k l hne h).1.symm⟩
  have hdown : ∀ (p : G × Fin N) (k : Fin 3) (q : G × Fin N) (l : Fin 3), (p, k) ≠ (q, l) →
      liftedSide G c0 p k = liftedSide G c0 q l → (p.2, k) ≠ (q.2, l) := by
    rintro ⟨a, f⟩ k ⟨b, f'⟩ l hne h e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1, e2⟩ := hV.eq_of_side_eq _ _ k k hne h
    have hd' : vert (b, f) k ≠ vert (b, f) (k + 1) := hV.ne_add_one _ k
    have hsm : ∀ i, vert (a, f) i = (a * b⁻¹) • vert (b, f) i := fun i => by
      simp only [hvert, ← cornerVertex_smul, ← mul_smul, inv_mul_cancel_right]
    rw [hsm] at e1 e2
    have h2 : (a * b⁻¹) ^ 2 = 1 := by
      refine Tf.eq_one_of_smul_eq _ _ _ hd' ?_ ?_
      · rw [pow_two, mul_smul, e1, e2]
      · rw [pow_two, mul_smul, e2, e1]
    have h1 := Tf.eq_one_of_pow_eq_one _ 2 two_ne_zero h2
    rw [h1, one_smul] at e1
    exact hd' e1
  have hformula : ∀ p k q l, (p, k) ≠ (q, l) → liftedSide G c0 p k = liftedSide G c0 q l →
      x' (liftedSide G c0 p k) =
        -(vecDet (u (vert p (k + 1))) (u (vert p (k + 2))) *
            vecDet (u (vert p k)) (u (vert q (l + 2)))) /
          (vecDet (u (vert p (k + 2))) (u (vert p k)) *
            vecDet (u (vert q (l + 2))) (u (vert p (k + 1)))) := by
    intro p k q l hne h
    obtain ⟨e1, e2⟩ := hV.eq_of_side_eq p q k l hne h
    have hside' : lam₀.side p.2 k = lam₀.side q.2 l := by
      have h1 : Tf.label (liftedSide G c0 p k) = some (lam₀.side p.2 k) := hlabel p k
      have h2 : Tf.label (liftedSide G c0 q l) = some (lam₀.side q.2 l) := hlabel q l
      rw [h] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hP := vecDet3_cyclic (fun q k => u (vert q k)) hpos p k
    have hQ : 0 < vecDet3 (u (vert p (k + 1))) (u (vert p k)) (u (vert q (l + 2))) := by
      rw [e1, e2]
      exact vecDet3_cyclic (fun q k => u (vert q k)) hpos q l
    have hr := transition_pos hP hQ
    rw [hside, hs (p.2, k) (q.2, l) (hdown p k q l hne h) hside', ← abs_of_pos hr, neg_div,
      abs_neg, abs_div, abs_mul, abs_mul, sideCrossRatio]
    have A : ∀ (r : G × Fin N) (i : Fin 3),
        |vecDet (u (vert r i)) (u (vert r (i + 1)))| = y (lam₀.side r.2 i) := fun r i =>
      hd _ _ _ (hlabel r i)
    have a1 := A p (k + 1)
    have a2 := A p (k + 2)
    have b1 := A q (l + 1)
    have b2 := A q (l + 2)
    simp only [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
      add_zero, ← e1, ← e2] at a1 a2 b1 b2
    rw [a1, a2, b1, b2]
  have hfam := isDevelopedFamily_kleinFace (P := fun q k => u (vert q k))
    (side := liftedSide G c0) hpos x' hshare hformula
  have hdev : hfam.dev = fun z => Φ (Θ z) := funext fun z => by
    obtain ⟨q, w, rfl⟩ := exists_rep z
    rw [hfam.dev_mk, hΦ]
  obtain ⟨Δ, hΔ⟩ := hp.1
  have hcov : IsCoveringMap (P ∘ Φ.symm) :=
    Tf.isQuotientCoveringMap.isCoveringMap.comp_homeomorph Φ.symm
  have hπ₀ : IsDevelopment (P ∘ Θ) hfam.dev := by
    refine ⟨Tf.isQuotientCoveringMap.isCoveringMap.comp_homeomorph Θ, hfam.continuous_dev,
      fun a => ⟨Set.univ, univ_mem, ?_⟩, fun a b hab => ?_⟩
    · rw [hdev]
      exact (Φ.injective.comp Θ.injective).injOn
    · obtain ⟨γ, hγ⟩ := Tf.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hab.symm
      have : ContinuousConstSMul G X := Tf.isQuotientCoveringMap.toContinuousConstSMul
      obtain ⟨M, hM⟩ := hx.exists_matrix γ
      refine ⟨(Θ.trans (Homeomorph.smul γ)).trans Θ.symm, M, ?_, fun c => ?_, fun c => ?_⟩
      · exact Θ.symm_apply_eq.2 hγ
      · simp only [Function.comp_apply, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
        exact Tf.isQuotientCoveringMap.map_smul γ
      · simp only [hdev, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
        exact heq γ M hM (Θ c)
  obtain ⟨h1, h2⟩ := hfam.developedFaces (T := T) hπ₀ (φ := fun q => ε.symm q.2)
    (fun q w => (hΘp q w).trans (T.reindexBoth_faceMap ε.symm (Equiv.refl E) q.2 w))
    (fun f => (1, ε f)) (fun f => ε.symm_apply_apply f) (x₀ := s) fun f f' k k' hne hside' => by
      have hside₀ : lam₀.side (ε f) k = lam₀.side (ε f') k' := by
        simp only [hlam₀, Surface.IdealTriangulation.reindexBoth, Equiv.symm_apply_apply,
          Equiv.refl_symm, Equiv.refl_apply, hside']
      obtain ⟨g₁, hg₁⟩ := Tf.exists_smul_eq _ _ _ (hlabel (1, ε f') k')
        ((hlabel (1, ε f) k).trans (congrArg some hside₀))
      refine ⟨(g₁, ε f'), ε.symm_apply_apply f', fun e => hne ?_, ?_, ?_⟩
      · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
        rw [ε.injective (congrArg Prod.snd e1)]
      · rw [show ((g₁, ε f') : G × Fin N) = (g₁ * (1, ε f').1, (1, ε f').2) by simp,
          liftedSide_mul]
        exact hg₁.symm
      · rw [hside]
        exact congrArg s (by simp [hlam₀, Surface.IdealTriangulation.reindexBoth])
  have hb : ∀ e, T.IsBoundaryEdge e → s e = 1 := fun e he => by
    obtain ⟨f, k, rfl⟩ := T.side_surjective e
    exact (T.not_isBoundarySide_of_isOfType hS.isOfType f k
      fun r hr => he.unique hr rfl).elim
  refine ⟨x, hval, P ∘ Φ.symm, hp, s, hforget, ?_, fun f f' k k' hne h => ?_⟩
  · have h := isShearCoordinates_comp_of_developedFaces hcov
      (Tf.isQuotientCoveringMap.toIsQuotientMap.surjective.comp Φ.symm.surjective) hπ₀.2.1 hπ₀.2.2.1
      hspos hb h1 h2 ⟨fun z => Θ.symm (Φ.symm z), by fun_prop⟩
      (fun c => by simp)
    convert h using 1
    funext z
    simp [hdev]
  · have e := hs (ε f, k) (ε f', k') (fun e => hne ?_) ?_
    · simpa [hlam₀, Surface.IdealTriangulation.reindexBoth, sideCrossRatio] using e
    · obtain ⟨e1, rfl⟩ := Prod.mk.inj e
      rw [ε.injective e1]
    · simp [hlam₀, Surface.IdealTriangulation.reindexBoth, h]

/-- The cusp of a vector at the corner that tends to `0` in normal form has first entry `0`. -/
theorem fst_eq_mul_snd_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {c : α → ℍ} {a : ℝ}
    {v : ℝ × ℝ} (hc : Tendsto (fun y => (c y : ℂ)) l (𝓝 (a : ℂ)))
    (hh : Tendsto (fun y => horoHeight (c y) v) l (𝓝 0)) : v.1 = a * v.2 := by
  have hre : Tendsto (fun y => (c y).re) l (𝓝 a) := (Complex.continuous_re.tendsto _).comp hc
  have him : Tendsto (fun y => (c y).im) l (𝓝 0) := (Complex.continuous_im.tendsto _).comp hc
  have h1 : Tendsto (fun y => horoHeight (c y) v * (c y).im) l (𝓝 (0 * 0)) := hh.mul him
  have h2 : Tendsto (fun y => horoHeight (c y) v * (c y).im) l
      (𝓝 ((v.1 - a * v.2) ^ 2 + (0 * v.2) ^ 2)) := by
    refine ((((hre.mul_const v.2).const_sub v.1).pow 2).add ((him.mul_const v.2).pow 2)).congr
      fun y => ?_
    rw [horoHeight, div_mul_cancel₀ _ (c y).im_pos.ne']
  have h := tendsto_nhds_unique h1 h2
  nlinarith [sq_nonneg (v.1 - a * v.2)]

/-- The cusp of a vector at the corner that tends to `∞` in normal form has last entry `0`. -/
theorem snd_eq_zero_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {c : α → ℍ} {v : ℝ × ℝ}
    (hc : Tendsto (fun y => (c y).im) l atTop)
    (hh : Tendsto (fun y => horoHeight (c y) v) l (𝓝 0)) : v.2 = 0 := by
  by_contra hv
  have hv2 : 0 < v.2 ^ 2 := by positivity
  obtain ⟨y, hy1, hy2⟩ := ((hh.eventually_lt_const hv2).and (hc.eventually_gt_atTop 1)).exists
  rw [horoHeight, div_lt_iff₀ (zero_lt_one.trans hy2)] at hy1
  nlinarith [sq_nonneg (v.1 - (c y).re * v.2)]

/-- A vector whose small horoballs meet the triangle `0, t, ∞` near a point of the real line is
at one of the three vertices. -/
theorem fst_eq_of_range_subset_shearedTriangle {α : Type*} {l : Filter α} [l.NeBot] {c : α → ℍ}
    {t : ℝ} (ht : 0 < t) {v : ℝ × ℝ} (hv1 : v.1 ≠ 0) (hv2 : v.2 ≠ 0)
    (hc : ∀ y, c y ∈ shearedTriangle t)
    (hh : Tendsto (fun y => horoHeight (c y) v) l (𝓝 0)) : v.1 = t * v.2 := by
  have hr : ∀ y, |v.1 - (c y).re * v.2| ≤
      horoHeight (c y) v * (1 + 1 / v.2 ^ 2) + horoHeight (c y) v := fun y => by
    set A := v.1 - (c y).re * v.2
    set η := (c y).im
    have hη : 0 < η := (c y).im_pos
    set h := horoHeight (c y) v
    have he : h * η = A ^ 2 + (η * v.2) ^ 2 := by
      simp only [h, A, η, horoHeight]
      field_simp
    have hb : η ≤ h / v.2 ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg A]
    have h0 : 0 ≤ h := by nlinarith [sq_nonneg A, sq_nonneg (η * v.2)]
    have hq : A ^ 2 ≤ (h * (1 + 1 / v.2 ^ 2) + h) ^ 2 := by
      have hA : A ^ 2 ≤ h * (h / v.2 ^ 2) := by
        nlinarith [sq_nonneg (η * v.2), mul_le_mul_of_nonneg_left hb h0]
      rw [show h / v.2 ^ 2 = h * (1 / v.2 ^ 2) by ring] at hA
      have : 0 ≤ 1 / v.2 ^ 2 := by positivity
      generalize 1 / v.2 ^ 2 = w at hA this
      nlinarith [sq_nonneg h, mul_nonneg (mul_nonneg h0 h0) this, sq_nonneg (h * w)]
    exact abs_le_of_sq_le_sq hq (by positivity)
  have hA : Tendsto (fun y => v.1 - (c y).re * v.2) l (𝓝 0) := by
    refine squeeze_zero_norm hr ?_
    have h := (hh.mul_const (1 + 1 / v.2 ^ 2)).add hh
    rw [zero_mul, add_zero] at h
    exact h
  have hre : Tendsto (fun y => (c y).re) l (𝓝 (v.1 / v.2)) := by
    have := ((hA.const_sub v.1).div_const v.2)
    simp only [sub_zero, sub_sub_cancel] at this
    exact this.congr fun y => by field_simp
  have him : Tendsto (fun y => (c y).im) l (𝓝 0) := by
    refine squeeze_zero (fun y => (c y).im_pos.le) (fun y => ?_) (by simpa using hh.div_const (v.2 ^ 2))
    rw [le_div_iff₀ (by positivity), horoHeight, le_div_iff₀ (c y).im_pos]
    nlinarith [sq_nonneg (v.1 - (c y).re * v.2)]
  have hm : ∀ y, 0 ≤ (c y).re ∧ (c y).re ≤ t ∧
      t * (c y).re ≤ (c y).re ^ 2 + (c y).im ^ 2 := fun y => by
    obtain ⟨h1, h2, h3⟩ := (mem_shearedTriangle_iff ht).1 (hc y)
    rw [Complex.normSq_apply] at h3
    simp only [coe_re, coe_im] at h3
    exact ⟨h1, h2, by nlinarith⟩
  have h0 : 0 ≤ v.1 / v.2 := ge_of_tendsto hre (.of_forall fun y => (hm y).1)
  have h1 : v.1 / v.2 ≤ t := le_of_tendsto hre (.of_forall fun y => (hm y).2.1)
  have h2 : t * (v.1 / v.2) ≤ (v.1 / v.2) ^ 2 + 0 ^ 2 :=
    le_of_tendsto_of_tendsto (hre.const_mul t) ((hre.pow 2).add (him.pow 2))
      (.of_forall fun y => (hm y).2.2)
  have hpos : 0 < v.1 / v.2 := lt_of_le_of_ne h0 (Ne.symm (div_ne_zero hv1 hv2))
  have he : v.1 / v.2 = t := le_antisymm h1 (by nlinarith)
  rw [← he, div_mul_cancel₀ _ hv2]

/-- **Uniqueness of the shear parameters.**  If some metric of the class of `x` has shear
parameters `s` along `T`, they are the quotients of the Penner coordinates of `x`. -/
theorem shear_eq_sideCrossRatio (hS : Surface.IsPuncturedSurface j g n)
    (T : Surface.IdealTriangulation S F E) (x : DecoratedSpace j) {p : ℍ → S}
    (hp : IsFiniteAreaUniformization p) (hx : x.forget = FiniteAreaSpace.mk p hp) {s : E → ℝ}
    (hs : IsShearCoordinates T p id s) {f f' : F} {k k' : Fin 3} (hne : (f, k) ≠ (f', k'))
    (h : T.side f k = T.side f' k') :
    s (T.side f k) = sideCrossRatio T.side
      (fun e => Real.exp (DecoratedSpace.signedLength x (T.edgeSet e) / 2)) (f, k) (f', k') := by
  classical
  have : Finite E := T.finite_edges
  have := T.finite_faces
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨N, ⟨ε⟩⟩ := Finite.exists_equiv_fin F
  set lam₀ : Surface.IdealTriangulation S (Fin N) E := T.reindexBoth ε.symm (Equiv.refl E)
    with hlam₀
  obtain ⟨G, C, X, _, _, _, _, _, _, P, cusp, Tf, π, hπ, hL⟩ := exists_marking_of_connected lam₀
  have := Tf.isFareyAction
  obtain ⟨Φ, u, hm, hdet, hP⟩ := exists_cusp_vectors_of hS Tf x hp hx
  obtain ⟨c0, hsec, Θ, hsurj, hlab, hΘp, hΘG, hΘc⟩ := Tf.exists_homeomorph_modelCover_of lam₀ hπ hL
  set vert : G × Fin N → Fin 3 → C := fun q k => cornerVertex (q.1 • c0 q.2) k with hvert
  have hV : IsVertexLabelling (liftedSide G c0) vert := hsec.isVertexLabelling
  have hlabel : ∀ (q : G × Fin N) k,
      Tf.label s(vert q k, vert q (k + 1)) = some (lam₀.side q.2 k) := by
    intro q k
    have h := Tf.label_smul q.1 (cornerSide (c0 q.2) k)
    rw [← cornerSide_smul, hlab q.2 k] at h
    exact h
  -- a lift of the second face across the side `k` of the first
  have hside₀ : lam₀.side (ε f) k = lam₀.side (ε f') k' := by
    simp only [hlam₀, Surface.IdealTriangulation.reindexBoth, Equiv.symm_apply_apply,
      Equiv.refl_symm, Equiv.refl_apply, h]
  obtain ⟨γ, hγ⟩ := Tf.exists_smul_eq _ _ _ (hlabel (1, ε f') k')
    ((hlabel (1, ε f) k).trans (congrArg some hside₀))
  set q₁ : G × Fin N := (1, ε f)
  set q₂ : G × Fin N := (γ, ε f')
  have hqne : (q₁, k) ≠ (q₂, k') := fun e => hne (by
    simp only [q₁, q₂, Prod.mk.injEq] at e
    obtain ⟨⟨-, e1⟩, e2⟩ := e
    rw [ε.injective e1, e2])
  have hglue : liftedSide G c0 q₁ k = liftedSide G c0 q₂ k' := by
    rw [show q₂ = (γ * (1, ε f').1, (1, ε f').2) by simp [q₂], liftedSide_mul]
    exact hγ.symm
  obtain ⟨e1, e2⟩ := hV.eq_of_side_eq q₁ q₂ k k' hqne hglue
  let J : G × Fin N → idealTriangle → ℍ := fun q w => Φ (Θ (IdealRealization.mk _ q w))
  have hJ : ∀ q : G × Fin N, IsFaceLift T p (ε.symm q.2) (J q) := fun q =>
    ⟨Φ.continuous.comp (Θ.continuous.comp (continuous_mk _ q)), fun w => by
      rw [show p (J q w) = P (Θ (IdealRealization.mk _ q w)) from hP _, hΘp]
      exact T.reindexBoth_faceMap ε.symm (Equiv.refl E) q.2 w⟩
  have hJ₁ : IsFaceLift T p f (J q₁) := by simpa [q₁] using hJ q₁
  have hJ₂ : IsFaceLift T p f' (J q₂) := by simpa [q₂] using hJ q₂
  have hagree : ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
      (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J q₁ y = J q₂ y' := by
    intro w w' hw hw' hww
    obtain ⟨w0, w1⟩ := idealTriangle_pos_of_side w.2 hw
    have hsum := idealTriangle_sum w.2 k
    rw [hw, add_zero] at hsum
    have hm' : sideAt k' ((w : Fin 3 → ℝ) k) ∈ idealTriangle := sideAt_mem k' w0 (by linarith)
    have hg : SideGlued (liftedSide G c0) ⟨q₁, w⟩ ⟨q₂, ⟨_, hm'⟩⟩ := by
      refine ⟨k, k', hqne, hglue, hw, sideAt_add_two k' _, ?_, sideAt_add_one k' _⟩
      change sideAt k' ((w : Fin 3 → ℝ) k) k' = (w : Fin 3 → ℝ) (k + 1)
      rw [sideAt_self]
      linarith
    have hJJ : J q₁ w = J q₂ ⟨_, hm'⟩ := congrArg (fun z => Φ (Θ z)) (Quot.sound hg)
    have : (⟨_, hm'⟩ : idealTriangle) = w' :=
      T.eq_of_faceMap_eq_of_side (sideAt_add_two k' _) hw' (by
        rw [← hJ₂.2, ← hJJ, hJ₁.2, hww])
    rw [hJJ, this]
  obtain ⟨M, hM, hrange⟩ := hs.2.2.2.2.2 f f' k k' hne h (J q₁) (J q₂) hJ₁ hJ₂ hagree
  simp only [id] at hM hrange
  obtain ⟨-, -, hzero, hinfty, hminus⟩ := hM
  -- the corners go to the small horoballs of the vectors
  have hheight : ∀ q i, Tendsto (fun w => horoHeight (M • J q w) (mobVec M (u (vert q i))))
      (comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single i 1))) (𝓝 0) := by
    intro q i
    simp only [horoHeight_smul]
    have h1 : comap (Subtype.val : idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single i 1)) ≤
        vertexFilter i := by
      refine tendsto_iff_comap.1 ?_
      have h := ((continuous_apply i).tendsto (Pi.single i (1 : ℝ))).comp
        (tendsto_comap (f := (Subtype.val : idealTriangle → Fin 3 → ℝ)))
      simpa [Function.comp_def] using h
    have h2 : Tendsto (fun w => J q w) (vertexFilter i)
        (comap (fun z => horoHeight z (u (vert q i))) (𝓝 0)) := by
      rw [← hm.map_cusp, ← hΘc, Filter.map_map]
      exact tendsto_map.comp (hV.tendsto_mk_cusp (f := q) rfl)
    exact (tendsto_comap.comp h2).mono_left h1
  set U := mobVec M (u (vert q₁ k))
  set V := mobVec M (u (vert q₁ (k + 1)))
  set W := mobVec M (u (vert q₁ (k + 2)))
  set R := mobVec M (u (vert q₂ (k' + 2)))
  have := idealVertex_neBot k
  have := idealVertex_neBot (k + 1)
  have := idealVertex_neBot (k + 2)
  have := idealVertex_neBot (k' + 2)
  have hU : U.1 = 0 := by
    have := fst_eq_mul_snd_of_tendsto (a := 0) (by simpa using hzero) (hheight q₁ k)
    simpa using this
  have hV' : V.2 = 0 := snd_eq_zero_of_tendsto hinfty (hheight q₁ (k + 1))
  have hW : W.1 = -1 * W.2 :=
    fst_eq_mul_snd_of_tendsto (a := -1) (by simpa using hminus) (hheight q₁ (k + 2))
  have hdets : ∀ q a b, a ≠ b →
      vecDet (mobVec M (u (vert q a))) (mobVec M (u (vert q b))) ≠ 0 := fun q a b hab => by
    rw [vecDet_mobVec]
    exact hdet _ _ fun e => hab (hV.injective q e)
  have hUV : vecDet U V ≠ 0 := hdets q₁ _ _ (by fin_cases k <;> decide)
  have hWU : vecDet W U ≠ 0 := hdets q₁ _ _ (by fin_cases k <;> decide)
  have hUR : vecDet U R ≠ 0 := by
    simp only [U, e1]
    exact hdets q₂ _ _ (by fin_cases k' <;> decide)
  have hRV : vecDet R V ≠ 0 := by
    simp only [V, e2]
    exact hdets q₂ _ _ (by fin_cases k' <;> decide)
  simp only [vecDet, hU, hV', zero_mul, zero_sub, mul_zero] at hUV hWU hUR hRV
  have hR : R.1 = s (T.side f k) * R.2 := by
    refine fst_eq_of_range_subset_shearedTriangle (hs.2.2.1 _) (fun e => hUR (by simp [e]))
      (fun e => hRV (by simp [e])) (fun w => ?_) (hheight q₂ (k' + 2))
    rw [← hrange]
    exact ⟨w, rfl⟩
  have hy : ∀ (q : G × Fin N) i,
      Real.exp (DecoratedSpace.signedLength x (T.edgeSet (lam₀.side q.2 i)) / 2) =
        |vecDet (mobVec M (u (vert q i))) (mobVec M (u (vert q (i + 1))))| := fun q i => by
    have h := (hm.signedLength_edgeSet hS hdet hπ hL (hlabel q i)).2
    rw [show lam₀.edgeSet (lam₀.side q.2 i) = T.edgeSet (lam₀.side q.2 i) by
      rw [hlam₀, Surface.IdealTriangulation.reindexBoth_edgeSet]; rfl] at h
    rw [h, vecDet_mobVec, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (abs_pos.2
      (hdet _ _ fun e => hV.ne_add_one q i e))]
  have a1 := hy q₁ (k + 1)
  have a2 := hy q₁ (k + 2)
  have b1 := hy q₂ (k' + 1)
  have b2 := hy q₂ (k' + 2)
  simp only [add_assoc, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    add_zero, ← e1, ← e2, q₁, q₂, hlam₀, Surface.IdealTriangulation.reindexBoth,
    Equiv.symm_apply_apply, Equiv.refl_symm, Equiv.refl_apply] at a1 a2 b1 b2
  simp only [sideCrossRatio]
  rw [a1, a2, b1, b2]
  change s (T.side f k) = |vecDet V W| * |vecDet U R| / (|vecDet W U| * |vecDet R V|)
  have hW2 : W.2 ≠ 0 := fun e => hWU (by simp [hW, e])
  have hV1 : V.1 ≠ 0 := fun e => hUV (by simp [e])
  have hU2 : U.2 ≠ 0 := fun e => hUV (by simp [e])
  have hR2 : R.2 ≠ 0 := fun e => hRV (by simp [e])
  have e : s (T.side f k) = -(vecDet V W * vecDet U R) / (vecDet W U * vecDet R V) := by
    simp only [vecDet, hU, hV', hW, hR]
    field_simp
    ring_nf
    field_simp
  rw [← abs_mul, ← abs_mul, ← abs_div]
  have hpos := hs.2.2.1 (T.side f k)
  rw [← abs_neg, ← neg_div, ← e, abs_of_pos hpos]

end Teichmuller
