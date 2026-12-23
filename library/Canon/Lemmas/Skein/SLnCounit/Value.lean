/-
The value of a resolved drawing.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.Eval.Centred
import Canon.Lemmas.Skein.SLnCounit.ResolvedDiagram
import Canon.Lemmas.Skein.SLnCounit.Room
import Canon.RibbonGraph.Deformation

/-!
# The value of a resolved drawing

The value of a drawing with a choice at a size is that of its resolved diagram in the category of
strands coloured by the vector representation.  It is constant along smooth families, so it does
not depend on the size once the size is small.

## Main definitions

* `Skein.SLnCounit.shapeVal`: the value at a size.
* `Skein.SLnCounit.drawingVal`: the value at small sizes.

## Main results

* `Skein.SLnCounit.shapeVal_eq_of_family`: invariance along smooth families.
* `Skein.SLnCounit.drawingVal_eq`: the value at small sizes is well defined.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ) {N : Net n}

/-- Values of drawings: morphisms from the unit to the word of the end points. -/
abbrev ValHom (N : Net n) : Type u :=
  (∅ : Boundary (VectorCat R n v)).evalObj ⟶ (topBoundary v N).evalObj

open Classical in
/-- The value of the resolved diagram, zero if there is none. -/
def shapeVal (D : Drawing N) (C : Choice N) (η : ℝ) : ValHom v N :=
  if h : ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
      T.shape = resolvedShape v D C η then
    h.choose.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
      (isCentred_topBoundary v N)
  else 0

/-- The value is that of every diagram with the data of the resolved drawing. -/
theorem shapeVal_eq {D : Drawing N} {C : Choice N} {η : ℝ}
    {T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)}
    (hT : T.shape = resolvedShape v D C η) :
    shapeVal v D C η = T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
      (isCentred_topBoundary v N) := by
  have h : ∃ T' : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
      T'.shape = resolvedShape v D C η := ⟨T, hT⟩
  rw [shapeVal, dif_pos h]
  congr 1
  exact Diagram.shape_injective (h.choose_spec.trans hT.symm)

omit [NeZero n] in
/-- Colourings of equal graphs with equal colours of ribbons and coupons are equal. -/
theorem colouring_heq {C₀ : Type*} [Category C₀] [MonoidalCategory C₀] [RightRigidCategory C₀]
    {G G' : RibbonGraphB} (h : G = G') {c : G.Colouring C₀} {c' : G'.Colouring C₀}
    (hr : HEq c.ribbon c'.ribbon) (hc : HEq c.coupon c'.coupon) : HEq c c' := by
  subst h
  cases c
  cases c'
  cases hr
  cases hc
  rfl

omit [NeZero n] in
/-- A morphism after a transport. -/
theorem eqToHom_comp_heq {C₀ : Type*} [Category C₀] {X X' Y Z : C₀} (e : X = Y) (e' : X' = Y)
    (g : Y ⟶ Z) : HEq (eqToHom e ≫ g) (eqToHom e' ≫ g) := by
  subst e
  subst e'
  rfl

omit [NeZero n] in
/-- Choices with the same orders of legs give the same coloured graph. -/
theorem resolvedColouring_heq {C C' : Choice N} (h : ∀ c, C.legOrder c = C'.legOrder c) :
    resolvedGraph C = resolvedGraph C' ∧
      HEq (resolvedColouring (R := R) v C) (resolvedColouring (R := R) v C') := by
  have hG : resolvedGraph C = resolvedGraph C' := by
    simp only [resolvedGraph, RibbonGraphB.mk.injEq, heq_eq_eq, true_and]
    funext c top
    rw [h c]
  exact ⟨hG, colouring_heq hG HEq.rfl
    (Function.hfunext rfl fun c c' hc => (eq_of_heq hc) ▸ eqToHom_comp_heq _ _ _)⟩

variable {D : ℝ → Drawing N} {C : ℝ → Choice N} {η : ℝ → ℝ} {δ : ℝ} {t : ℝ}

/-- The strands of the resolved drawings of a family depend smoothly on the parameter. -/
theorem contDiffAt_resolvedShape (h : IsSmoothFamilyAt D C t) (hη : ContDiffAt ℝ ∞ η t)
    (hfit : ∀ᶠ u in 𝓝 t, ∃ δ r, Fits (D u) (C u) (η u) δ r) (j : Fin N.edges) (σ : ℝ) :
    ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => resolvedEdge (D p.1) (C p.1) (η p.1) j (edgeTime (D p.1) j p.2))
        (t, σ) ∧
      ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => resolvedFraming (D p.1) (η p.1) j (edgeTime (D p.1) j p.2)) (t, σ) := by
  obtain ⟨δ₀, r₀, hf⟩ := hfit.self_of_nhds
  have hC := hf.adapted
  have hstart : ∀ b, ContDiffAt ℝ ∞ (fun u => startTime (D u) (j, b)) t := fun b =>
    h.startTime (j, b) fun i hi => (hf.away_neg hi).ne
  have htime : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (p.1, edgeTime (D p.1) j p.2)) (t, σ) :=
    contDiffAt_fst.prodMk (((hstart false).comp (t, σ) contDiffAt_fst).add
      (contDiffAt_snd.mul ((contDiffAt_const.sub ((hstart true).comp (t, σ) contDiffAt_fst)).sub
        ((hstart false).comp (t, σ) contDiffAt_fst))))
  have key : ∀ s, ContDiffAt ℝ ∞
        (fun p : ℝ × ℝ => resolvedEdge (D p.1) (C p.1) (η p.1) j p.2) (t, s) ∧
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => resolvedFraming (D p.1) (η p.1) j p.2) (t, s) := by
    intro s
    have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, s), ∃ δ r, Fits (D p.1) (C p.1) (η p.1) δ r :=
      (continuousAt_fst : ContinuousAt Prod.fst (t, s)).eventually hfit
    have hηc : ContinuousAt (fun p : ℝ × ℝ => η p.1) (t, s) :=
      ContinuousAt.comp' (g := η) (f := Prod.fst) hη.continuousAt continuousAt_fst
    by_cases hb : ∃ b, intoTime b s < 2 * η t
    · obtain ⟨b, hb⟩ := hb
      have hcb : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, intoTime b p.2) := by
        unfold intoTime
        fun_prop
      have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, s),
          resolvedEdge (D p.1) (C p.1) (η p.1) j p.2 =
              endPiece (D p.1) (C p.1) (η p.1) (j, b) (intoTime b p.2) ∧
            resolvedFraming (D p.1) (η p.1) j p.2 =
              endPieceFraming (D p.1) (j, b) (intoTime b p.2) := by
        filter_upwards [hev1, (continuous_snd.comp hcb.continuous).continuousAt.eventually_lt
          (continuousAt_const.mul hηc) hb] with p hp hlt
        obtain ⟨δ', r', hp⟩ := hp
        have e := hp.resolvedEdge_intoTime (j, b) hlt
        simp only [Function.comp_apply, intoTime_intoTime] at e
        exact e
      exact ⟨(ContDiffAt.comp
          (g := fun p : ℝ × ℝ => endPiece (D p.1) (C p.1) (η p.1) (j, b) p.2)
          (f := fun p : ℝ × ℝ => (p.1, intoTime b p.2)) (t, s) (h.endPiece hC hη hf.pos.ne' (j, b) _)
          hcb.contDiffAt).congr_of_eventuallyEq (hev.mono fun _ e => e.1),
        (ContDiffAt.comp (g := fun p : ℝ × ℝ => endPieceFraming (D p.1) (j, b) p.2)
          (f := fun p : ℝ × ℝ => (p.1, intoTime b p.2)) (t, s) (h.endPieceFraming (j, b) _)
          hcb.contDiffAt).congr_of_eventuallyEq (hev.mono fun _ e => e.2)⟩
    · have hb : ∀ b, 2 * η t ≤ intoTime b s := fun b => not_lt.1 fun hlt => hb ⟨b, hlt⟩
      have h0 := hb false
      have h1 := hb true
      rw [intoTime_false] at h0
      rw [intoTime_true] at h1
      have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, s),
          resolvedEdge (D p.1) (C p.1) (η p.1) j p.2 = (D p.1).edge j p.2 ∧
            resolvedFraming (D p.1) (η p.1) j p.2 = (D p.1).edgeFraming j p.2 := by
        filter_upwards [hev1,
          hηc.eventually_lt continuousAt_snd (show η t < s by linarith [hf.pos]),
          continuousAt_snd.eventually_lt (continuousAt_const.sub hηc)
            (show s < 1 - η t by linarith [hf.pos])] with p hp hlo hhi
        obtain ⟨δ', r', hp⟩ := hp
        exact hp.resolvedEdge_of_mem j ⟨hlo.le, hhi.le⟩
      exact ⟨(h.edge_contDiffAt j s).congr_of_eventuallyEq (hev.mono fun _ e => e.1),
        (h.edgeFraming_contDiffAt j s).congr_of_eventuallyEq (hev.mono fun _ e => e.2)⟩
  exact ⟨ContDiffAt.comp (g := fun p : ℝ × ℝ => resolvedEdge (D p.1) (C p.1) (η p.1) j p.2)
      (f := fun p : ℝ × ℝ => (p.1, edgeTime (D p.1) j p.2)) (t, σ) (key _).1 htime,
    ContDiffAt.comp (g := fun p : ℝ × ℝ => resolvedFraming (D p.1) (η p.1) j p.2)
      (f := fun p : ℝ × ℝ => (p.1, edgeTime (D p.1) j p.2)) (t, σ) (key _).2 htime⟩

/-- **The value is constant along smooth families of fitting drawings.** -/
theorem shapeVal_eq_of_family
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsSmoothFamilyAt D C u ∧ ContDiffAt ℝ ∞ η u ∧
      ∀ᶠ w in 𝓝 u, ∃ δ r, Fits (D w) (C w) (η w) δ r) :
    shapeVal v (D 0) (C 0) (η 0) = shapeVal v (D 1) (C 1) (η 1) := by
  have hfit : ∀ u ∈ Icc (0 : ℝ) 1, ∃ δ r, Fits (D u) (C u) (η u) δ r :=
    fun u hu => (h u hu).2.2.self_of_nhds
  have hord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c, (C u).legOrder c = (C 0).legOrder c := fun u hu c => by
    refine isPreconnected_Icc.induction₂ (fun u w => (C u).legOrder c = (C w).legOrder c)
      (fun w hw => ?_) (fun _ _ _ _ _ _ e e' => e.trans e') (fun _ _ _ _ e => e.symm) hu
      (left_mem_Icc.2 zero_le_one)
    obtain ⟨δ', r', hw'⟩ := hfit w hw
    exact ((h w hw).1.legOrder_eventually hw'.adapted c).filter_mono nhdsWithin_le_nhds |>.mono
      fun _ e => e.symm
  let γ : Fin (N.loops + N.edges) → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    Fin.addCases (fun i => (D p.1).loop i)
      (fun j σ => resolvedEdge (D p.1) (C p.1) (η p.1) j (edgeTime (D p.1) j σ)) r p.2
  let ν : Fin (N.loops + N.edges) → ℝ × ℝ → ℝ × ℝ × ℝ := fun r p =>
    Fin.addCases (fun i => (D p.1).loopFraming i)
      (fun j σ => resolvedFraming (D p.1) (η p.1) j (edgeTime (D p.1) j σ)) r p.2
  let κ : Fin N.vertices → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun c p =>
    resolvedPlaque (D p.1) (C p.1) (η p.1) c p.2
  have hshape : ∀ u ∈ Icc (0 : ℝ) 1, resolvedShape v (D u) (C u) (η u) =
      ⟨resolvedGraph (C 0), resolvedColouring v (C 0), fun r s => γ r (u, s),
        fun r s => ν r (u, s), fun c q => κ c (u, q)⟩ := by
    intro u hu
    obtain ⟨hG, hc⟩ := resolvedColouring_heq (R := R) v (hord u hu)
    have pair : ∀ {G G' : RibbonGraphB} (_ : G = G') (c : G.Colouring (VectorCat R n v))
        (c' : G'.Colouring (VectorCat R n v)) (a b : Fin G.ribbons → ℝ → ℝ × ℝ × ℝ)
        (a' b' : Fin G'.ribbons → ℝ → ℝ × ℝ × ℝ) (k : Fin G.coupons → ℝ × ℝ → ℝ × ℝ × ℝ)
        (k' : Fin G'.coupons → ℝ × ℝ → ℝ × ℝ × ℝ), HEq c c' → HEq a a' → HEq b b' → HEq k k' →
        (⟨G, c, a, b, k⟩ : Shape (VectorCat R n v)) = ⟨G', c', a', b', k'⟩ := by
      intro G G' e c c' a b a' b' k k' h1 h2 h3 h4
      subst e
      cases h1
      cases h2
      cases h3
      cases h4
      rfl
    exact pair hG _ _ _ _ _ _ _ _ hc HEq.rfl HEq.rfl HEq.rfl
  have hdiag : ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
        T.shape = resolvedShape v (D u) (C u) (η u) := fun u hu => by
    obtain ⟨δ', r', hu'⟩ := hfit u hu
    exact hu'.exists_diagram v
  obtain ⟨T₀, hT₀⟩ := hdiag 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨T₁, hT₁⟩ := hdiag 1 (right_mem_Icc.2 zero_le_one)
  rw [shapeVal_eq v hT₀, shapeVal_eq v hT₁]
  rw [hshape 0 (left_mem_Icc.2 zero_le_one)] at hT₀
  rw [hshape 1 (right_mem_Icc.2 zero_le_one)] at hT₁
  refine Diagram.IsDeformableTo.presentedVal_eq _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_))
  have hex : ∀ u ∈ Icc (0 : ℝ) 1,
      ∃ T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N),
        T.shape = ⟨resolvedGraph (C 0), resolvedColouring v (C 0), fun r s => γ r (u, s),
          fun r s => ν r (u, s), fun c q => κ c (u, q)⟩ := fun u hu =>
    (hdiag u hu).imp fun T hT => hT.trans (hshape u hu)
  have hT₀' : T₀ = T₀.ofShape _ hT₀ := (T₀.ofShape_eq _ hT₀).symm
  rw [hT₀']
  refine ⟨γ, ν, κ, fun r => ?_, fun r => ?_, fun c => ?_, hex, rfl, hT₁⟩
  · rintro ⟨u, σ⟩ ⟨hu, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    induction r using Fin.addCases with
    | left i => simpa [γ] using (h u hu).1.loop_contDiffAt i σ
    | right j =>
      simpa [γ] using (contDiffAt_resolvedShape (h u hu).1 (h u hu).2.1 (h u hu).2.2 j σ).1
  · rintro ⟨u, σ⟩ ⟨hu, -⟩
    refine ContDiffAt.contDiffWithinAt ?_
    induction r using Fin.addCases with
    | left i => simpa [ν] using (h u hu).1.loopFraming_contDiffAt i σ
    | right j =>
      simpa [ν] using (contDiffAt_resolvedShape (h u hu).1 (h u hu).2.1 (h u hu).2.2 j σ).2
  · rintro ⟨u, q⟩ ⟨hu, -⟩
    exact ((h u hu).1.resolvedPlaque (h u hu).2.1 c q).contDiffWithinAt

open Classical in
/-- **The value of a drawing with a choice**: the value at all small sizes, zero if the sizes
have no common value. -/
def drawingVal (D : Drawing N) (C : Choice N) : ValHom v N :=
  if h : ∃ m, ∀ᶠ e in 𝓝[>] (0 : ℝ), shapeVal v D C e = m then h.choose else 0

/-- **The value at small sizes is well defined**, and small sizes fit. -/
theorem drawingVal_eq {D : Drawing N} {C : Choice N} (hD : D.IsGood) (hC : C.IsAdapted D) :
    ∃ δ r, ∀ᶠ e in 𝓝[>] (0 : ℝ), Fits D C e δ r ∧ shapeVal v D C e = drawingVal v D C := by
  obtain ⟨δ, hδ, hst⟩ := hD.straight
  obtain ⟨δ', r, hev⟩ := (isSmoothFamilyAt_const (E := ℝ) hD.toIsSmooth C 0).eventually_fits hδ
    (Eventually.of_forall fun _ => ⟨hD, hC, hst⟩)
  have hfit : ∀ᶠ e in 𝓝[>] (0 : ℝ), Fits D C e δ' r := by
    have h0 : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < e → Fits D C e δ' r :=
      (Continuous.tendsto (by fun_prop : Continuous fun e : ℝ => ((0 : ℝ), e)) 0).eventually hev
    filter_upwards [h0.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e he hpos
      using he hpos
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hfit
  have hconst : ∀ e ∈ Ioo (0 : ℝ) b, shapeVal v D C e = shapeVal v D C (b / 2) := by
    intro e he
    have hm : b / 2 ∈ Ioo (0 : ℝ) b := ⟨by linarith [he.1, he.2], by linarith [he.1, he.2]⟩
    have key := shapeVal_eq_of_family v (D := fun _ : ℝ => D) (C := fun _ => C)
      (η := fun u => e + u * (b / 2 - e)) fun u hu => ⟨isSmoothFamilyAt_const hD.toIsSmooth C u,
        by fun_prop, ?_⟩
    · simpa using key
    · have hmem : e + u * (b / 2 - e) ∈ Ioo (0 : ℝ) b := by
        simpa [smul_eq_mul] using (convex_Ioo (0 : ℝ) b).add_smul_sub_mem he hm hu
      exact ((by fun_prop : Continuous fun w => e + w * (b / 2 - e)).continuousAt.eventually
        (isOpen_Ioo.mem_nhds hmem)).mono fun w hw => ⟨δ', r, hb' hw⟩
  have hm : ∀ᶠ e in 𝓝[>] (0 : ℝ), shapeVal v D C e = shapeVal v D C (b / 2) :=
    mem_of_superset (Ioo_mem_nhdsGT hb) hconst
  refine ⟨δ', r, ?_⟩
  have hex : ∃ m, ∀ᶠ e in 𝓝[>] (0 : ℝ), shapeVal v D C e = m := ⟨_, hm⟩
  filter_upwards [hfit, hex.choose_spec] with e he heq
  refine ⟨he, ?_⟩
  rw [drawingVal, dif_pos hex]
  exact heq

end Skein.SLnCounit

end
