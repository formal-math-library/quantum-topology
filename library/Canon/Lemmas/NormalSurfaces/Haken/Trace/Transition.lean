/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Section
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Seen

/-!
# Transitions between the lifts of the zeros

A function on the lifted crossings with equal differences along every arc from both sides gives
a cocycle between the lifts of zeros with one image: on edges and on seen zeros of faces it is
the quotient of the two values, on the other zeros of faces it is given.

* `NormalSurfaces.Haken.overCrossing`: the zero at a crossing, over the zero set.
* `NormalSurfaces.Haken.transition`: the cocycle.
* `NormalSurfaces.Haken.transition_mul`, `eventually_transition_eq`: its laws.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {f : g.space → ℝ}
  (hf : IsInGeneralPosition g f) (hN : IsFine g f N)

/-- A point of a tetrahedron is on an edge: two coordinates vanish. -/
def IsOnEdge (a : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ c d, c ≠ d ∧ (a.2 : Fin 4 → ℝ) c = 0 ∧ (a.2 : Fin 4 → ℝ) d = 0

/-- Points with one image are on edges together. -/
theorem isOnEdge_iff {a b : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued a = Quot.mk g.Glued b) : IsOnEdge a ↔ IsOnEdge b := by
  obtain ⟨e, Z, -, -, he⟩ := g.exists_isLinkedBy h
  have key : ∀ c, (b.2 : Fin 4 → ℝ) (e c) = (a.2 : Fin 4 → ℝ) c := fun c => by simp [he]
  constructor
  · rintro ⟨c, d, hcd, hc, hd⟩
    exact ⟨e c, e d, e.injective.ne hcd, (key c).trans hc, (key d).trans hd⟩
  · rintro ⟨c, d, hcd, hc, hd⟩
    refine ⟨e.symm c, e.symm d, e.symm.injective.ne hcd, ?_, ?_⟩ <;>
      rw [← key, Equiv.apply_symm_apply] <;> assumption

/-- Off the edges a point has at most one other point over its image, its mate in a face. -/
theorem exists_eq_gluedPoint {a b : Σ _ : τ, stdSimplex ℝ (Fin 4)} (ha : ¬ IsOnEdge a)
    (h : Quot.mk g.Glued a = Quot.mk g.Glued b) (hne : a ≠ b) :
    ∃ c, (∀ d, (a.2 : Fin 4 → ℝ) d = 0 ↔ d = c) ∧ b = gluedPoint g (a.1, c) a.2 := by
  by_cases h0 : ∀ d, (a.2 : Fin 4 → ℝ) d ≠ 0
  · exact absurd (eq_of_mk_eq_of_interior h0 h) hne
  push Not at h0
  obtain ⟨c, hc⟩ := h0
  have hc' : ∀ d, (a.2 : Fin 4 → ℝ) d = 0 ↔ d = c := fun d =>
    ⟨fun hd => by_contra fun e => ha ⟨d, c, e, hd, hc⟩, fun e => e ▸ hc⟩
  exact ⟨c, hc', (eq_or_eq_gluedPoint (f := (a.1, c)) hc' h).resolve_left (Ne.symm hne)⟩

/-- The zero at a crossing, over the zero set. -/
noncomputable def overCrossing (φ : (traceState hf hN).Crossing) : OverPoint g {x | f x = 0} :=
  ⟨⟨φ.tetrahedron, crossingPlace hf hN φ⟩, (crossingParam_spec hf hN φ).2.1⟩

/-- The mate of the zero at a crossing. -/
theorem overCrossing_sheetFlip (φ : (traceState hf hN).Crossing) :
    (overCrossing hf hN φ.sheetFlip).1 =
      gluedPoint g (φ.tetrahedron, φ.face) (crossingPlace hf hN φ) :=
  (gluedPoint_crossingPlace hf hN φ).symm

/-- A crossing and its mate in the next face have one zero. -/
theorem overCrossing_sideFlip (φ : (traceState hf hN).Crossing) :
    overCrossing hf hN φ.sideFlip = overCrossing hf hN φ :=
  rfl

/-- A crossing and its mate in the next tetrahedron have zeros with one image. -/
theorem image_overCrossing_sheetFlip (φ : (traceState hf hN).Crossing) :
    (overCrossing hf hN φ).image = (overCrossing hf hN φ.sheetFlip).image :=
  Subtype.ext ((mk_gluedPoint (crossingPlace_face hf hN φ)).trans
    (congrArg _ (overCrossing_sheetFlip hf hN φ).symm))

/-- The zero at a crossing is on an edge. -/
theorem isOnEdge_overCrossing (φ : (traceState hf hN).Crossing) :
    IsOnEdge (overCrossing hf hN φ).1 :=
  ⟨φ.face, φ.sideFlip.face, φ.sideFlip_face_ne.symm, crossingPlace_face hf hN φ,
    crossingPlace_face hf hN φ.sideFlip⟩

/-- Two crossings of a tetrahedron with one zero differ at most by the face. -/
theorem eq_or_eq_sideFlip_of_overCrossing_eq {φ ψ : (traceState hf hN).Crossing}
    (h : overCrossing hf hN ψ = overCrossing hf hN φ) : ψ = φ ∨ ψ = φ.sideFlip := by
  have h1 := congrArg Subtype.val h
  have ht : ψ.tetrahedron = φ.tetrahedron := congrArg Sigma.fst h1
  have hz : crossingPlace hf hN ψ = crossingPlace hf hN φ := eq_of_heq (Sigma.ext_iff.1 h1).2
  obtain ⟨hn, hfar⟩ := near_far_eq_of_crossingPlace_eq hf hN ht hz
  by_cases hc : ψ.face = φ.face
  · exact Or.inl (State.Crossing.ext ht hc hn hfar)
  · exact Or.inr (State.Crossing.eq_sideFlip ht hn hfar hc)

/-- **Every zero on an edge is at a crossing of each face at the edge.** -/
theorem exists_overCrossing_eq {a : OverPoint g {x | f x = 0}} (h : IsOnEdge a.1) {c : Fin 4}
    (hc : (a.1.2 : Fin 4 → ℝ) c = 0) :
    ∃ φ : (traceState hf hN).Crossing, φ.face = c ∧ overCrossing hf hN φ = a := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  obtain ⟨d, hd, hd0⟩ : ∃ d, c ≠ d ∧ (a.1.2 : Fin 4 → ℝ) d = 0 := by
    by_cases e : c = u
    · exact ⟨v, e ▸ huv, hv⟩
    · exact ⟨u, e, hu⟩
  obtain ⟨φ, ht, hφc, hφ⟩ := exists_crossingPlace_eq hf hN hd hc hd0
    (t := a.1.1) (z := a.1.2) a.2
  exact ⟨φ, hφc, Subtype.ext (Sigma.ext ht (heq_of_eq hφ))⟩

variable [PathConnectedSpace g.space] (x₀ : g.space) {H : Type} [Group H]
  (F : (traceState hf hN).Crossing → FundamentalGroup g.space x₀ → H)
  (U : OverPoint g {x | f x = 0} → OverPoint g {x | f x = 0} →
    FundamentalGroup g.space x₀ → H)

open Classical in
/-- The value at a zero on an edge. -/
noncomputable def edgeValue (a : OverPoint g {x | f x = 0})
    (h : FundamentalGroup g.space x₀) : H :=
  if e : ∃ φ, overCrossing hf hN φ = a then F e.choose h else 1

open Classical in
/-- The cocycle between zeros with one image. -/
noncomputable def transition (a b : OverPoint g {x | f x = 0})
    (h : FundamentalGroup g.space x₀) : H :=
  if IsOnEdge a.1 then
    edgeValue hf hN x₀ F a h * (edgeValue hf hN x₀ F b (h * shift x₀ a.1 b.1))⁻¹
  else if a = b then 1
  else if e : ∃ φ : (traceState hf hN).Crossing, Sees hf hN φ a.1 then
    F e.choose h * (F e.choose.sheetFlip (h * shift x₀ a.1 b.1))⁻¹
  else U a b h

variable (hF₁ : ∀ φ h, F φ.sideFlip h = F φ h)
  (hF₂ : ∀ (φ : (traceState hf hN).Crossing) h,
    (F φ.sheetFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)))⁻¹ *
      F φ.sheetFlip.endFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)) =
      (F φ h)⁻¹ * F φ.endFlip h)

omit [PathConnectedSpace g.space] in
include hF₁ in
/-- The value at the zero of a crossing. -/
theorem edgeValue_overCrossing (φ : (traceState hf hN).Crossing)
    (h : FundamentalGroup g.space x₀) :
    edgeValue hf hN x₀ F (overCrossing hf hN φ) h = F φ h := by
  have e : ∃ ψ, overCrossing hf hN ψ = overCrossing hf hN φ := ⟨φ, rfl⟩
  rw [edgeValue, dif_pos e]
  rcases eq_or_eq_sideFlip_of_overCrossing_eq hf hN e.choose_spec with e' | e' <;> rw [e']
  exact hF₁ φ h

include hF₁ hF₂ in
/-- **On the zeros seen by a crossing the cocycle is the quotient of its two values.** -/
theorem transition_of_sees {φ : (traceState hf hN).Crossing} {a b : OverPoint g {x | f x = 0}}
    (ha : Sees hf hN φ a.1) (hb : b.1 = gluedPoint g (φ.tetrahedron, φ.face) a.1.2)
    (h : FundamentalGroup g.space x₀) : transition hf hN x₀ F U a b h =
      F φ h * (F φ.sheetFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)))⁻¹ := by
  obtain ⟨⟨t, z⟩, hz⟩ := a
  obtain rfl : t = φ.tetrahedron := ha.1
  have hface : (z : Fin 4 → ℝ) φ.face = 0 := ha.mem_zero.1
  have hshift : shift x₀ (⟨φ.tetrahedron, z⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) b.1 =
      faceTranslation x₀ (φ.tetrahedron, φ.face) := by
    rw [hb]
    exact shift_gluedPoint x₀ (f := (φ.tetrahedron, φ.face)) hface
  -- the two ends of the arc give one quotient
  have hend : ∀ ψ : (traceState hf hN).Crossing, ψ = φ ∨ ψ = φ.endFlip →
      F ψ h * (F ψ.sheetFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)))⁻¹ =
        F φ h * (F φ.sheetFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)))⁻¹ := by
    rintro ψ (rfl | rfl)
    · rfl
    rw [← State.Crossing.endFlip_sheetFlip,
      show F φ.sheetFlip.endFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)) =
        F φ.sheetFlip (h * faceTranslation x₀ (φ.tetrahedron, φ.face)) *
          ((F φ h)⁻¹ * F φ.endFlip h) by rw [← hF₂ φ h, mul_inv_cancel_left]]
    group
  unfold transition
  simp only
  split_ifs with he heq e
  · obtain ⟨ψ, hψc, hψ⟩ := exists_overCrossing_eq hf hN (a := ⟨⟨φ.tetrahedron, z⟩, hz⟩) he
      hface
    have hψs : Sees hf hN ψ ⟨φ.tetrahedron, z⟩ := by
      have := sees_crossingPlace hf hN ψ
      rwa [show (⟨ψ.tetrahedron, crossingPlace hf hN ψ⟩ : Σ _ : τ, stdSimplex ℝ (Fin 4)) =
        ⟨φ.tetrahedron, z⟩ from congrArg Subtype.val hψ] at this
    have hb' : b = overCrossing hf hN ψ.sheetFlip := Subtype.ext (by
      rw [hb, overCrossing_sheetFlip, hψc, show ψ.tetrahedron = φ.tetrahedron from hψs.1.symm,
        show crossingPlace hf hN ψ = z from
          eq_of_heq (Sigma.ext_iff.1 (congrArg Subtype.val hψ)).2])
    rw [hshift, hb', ← hψ, edgeValue_overCrossing hf hN x₀ F hF₁,
      edgeValue_overCrossing hf hN x₀ F hF₁]
    exact hend ψ (Sees.eq_or_eq_endFlip ha hψs hψc)
  · -- off the edges a point is not its own mate
    exfalso
    have e1 : gluedPoint g (φ.tetrahedron, φ.face) z = ⟨φ.tetrahedron, z⟩ :=
      hb.symm.trans (congrArg Subtype.val heq).symm
    refine g.partner_ne (φ.tetrahedron, φ.face) (Prod.ext (congrArg Sigma.fst e1) ?_)
    by_contra hne
    refine he ⟨(g.partner (φ.tetrahedron, φ.face)).2, φ.face, hne, ?_, hface⟩
    have hg := gluedPoint_apply_face (g := g) (f := (φ.tetrahedron, φ.face)) hface
    rwa [e1] at hg
  · rw [hshift]
    refine hend _ (Sees.eq_or_eq_endFlip ha e.choose_spec (by_contra fun hne => he ?_))
    exact ⟨_, _, hne, e.choose_spec.mem_zero.1, hface⟩
  · exact absurd ⟨φ, ha⟩ e

variable
  (hU : ∀ a b : OverPoint g {x | f x = 0}, a.image = b.image → a ≠ b → ¬ IsOnEdge a.1 →
    ∀ h, U a b h * U b a (h * shift x₀ a.1 b.1) = 1)
  (hUev : ∀ a b : OverPoint g {x | f x = 0}, a.image = b.image → a ≠ b → ¬ IsOnEdge a.1 →
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1.image = p.2.image → U p.1 p.2 = U a b)

/-- The cocycle on a repeated point is trivial. -/
theorem transition_self (a : OverPoint g {x | f x = 0}) (h : FundamentalGroup g.space x₀) :
    transition hf hN x₀ F U a a h = 1 := by
  unfold transition
  split_ifs
  · rw [show shift x₀ a.1 a.1 = 1 from mul_inv_cancel _, mul_one, mul_inv_cancel]
  · rfl
  all_goals exact absurd rfl ‹¬ a = a›

include hF₁ hF₂ hU in
/-- **The cocycle identity.** -/
theorem transition_mul (a b d : OverPoint g {x | f x = 0}) (e : a.image = b.image)
    (e' : b.image = d.image) (h : FundamentalGroup g.space x₀) :
    transition hf hN x₀ F U a b h * transition hf hN x₀ F U b d (h * shift x₀ a.1 b.1) =
      transition hf hN x₀ F U a d h := by
  have hσ : h * shift x₀ a.1 b.1 * shift x₀ b.1 d.1 = h * shift x₀ a.1 d.1 := by
    unfold shift; group
  by_cases hE : IsOnEdge a.1
  · have hE' : IsOnEdge b.1 := (isOnEdge_iff (congrArg Subtype.val e)).1 hE
    simp only [transition, if_pos hE, if_pos hE', hσ]
    group
  by_cases hab : a = b
  · subst hab
    rw [transition_self, one_mul, show shift x₀ a.1 a.1 = 1 from mul_inv_cancel _, mul_one]
  by_cases hbd : b = d
  · subst hbd
    rw [transition_self, mul_one]
  have hEb : ¬ IsOnEdge b.1 := fun e'' => hE ((isOnEdge_iff (congrArg Subtype.val e)).2 e'')
  obtain ⟨c, hc, hb⟩ := exists_eq_gluedPoint hE (congrArg Subtype.val e)
    (fun e'' => hab (Subtype.ext e''))
  obtain rfl : d = a := Subtype.ext (((eq_or_eq_gluedPoint (f := (a.1.1, c)) hc
    (congrArg Subtype.val (e.trans e'))).resolve_right fun e'' =>
      hbd (Subtype.ext (hb.trans e''.symm))))
  rw [transition_self]
  by_cases hs : ∃ φ : (traceState hf hN).Crossing, Sees hf hN φ d.1
  · obtain ⟨φ, hφ⟩ := hs
    have hφc : φ.face = c := (hc _).1 hφ.mem_zero.1
    have hdt : d.1.1 = φ.tetrahedron := hφ.1
    have hb' : b.1 = gluedPoint g (φ.tetrahedron, φ.face) d.1.2 := by rw [hb, hφc, hdt]
    have hφ' : Sees hf hN φ.sheetFlip b.1 := by
      rw [hb']
      exact Sees.sheetFlip (z := d.1.2) (by rwa [← hdt])
    have hd' : d.1 = gluedPoint g (φ.sheetFlip.tetrahedron, φ.sheetFlip.face) b.1.2 := by
      rw [hb']
      exact (show d.1 = ⟨φ.tetrahedron, d.1.2⟩ from Sigma.ext hdt HEq.rfl).trans
        (gluedPoint_gluedPoint (g := g) (φ.tetrahedron, φ.face) d.1.2).symm
    rw [transition_of_sees hf hN x₀ F U hF₁ hF₂ hφ hb',
      transition_of_sees hf hN x₀ F U hF₁ hF₂ hφ' hd', State.Crossing.sheetFlip_sheetFlip]
    have h1 : shift x₀ d.1 b.1 = faceTranslation x₀ (φ.tetrahedron, φ.face) := by
      rw [hb']
      conv_lhs => rw [show d.1 = ⟨φ.tetrahedron, d.1.2⟩ from Sigma.ext hdt HEq.rfl]
      exact shift_gluedPoint x₀ (f := (φ.tetrahedron, φ.face)) hφ.mem_zero.1
    have h2 : shift x₀ b.1 d.1 =
        faceTranslation x₀ (φ.sheetFlip.tetrahedron, φ.sheetFlip.face) := by
      conv_lhs => rw [hd', show b.1 = ⟨φ.sheetFlip.tetrahedron, b.1.2⟩ from
        Sigma.ext hφ'.1 HEq.rfl]
      exact shift_gluedPoint x₀ (f := (φ.sheetFlip.tetrahedron, φ.sheetFlip.face))
        hφ'.mem_zero.1
    rw [← h2, ← h1, show h * shift x₀ d.1 b.1 * shift x₀ b.1 d.1 = h by unfold shift; group]
    group
  · have hs' : ¬ ∃ φ : (traceState hf hN).Crossing, Sees hf hN φ b.1 := fun ⟨φ, hφ⟩ => hs (by
      obtain ⟨hc1, hc2⟩ : φ.tetrahedron = (g.partner (d.1.1, c)).1 ∧
          φ.face = (g.partner (d.1.1, c)).2 := by
        refine ⟨hφ.1.symm.trans (congrArg Sigma.fst hb), by_contra fun hne => hEb ?_⟩
        refine ⟨_, _, hne, hφ.mem_zero.1, ?_⟩
        rw [hb]
        exact gluedPoint_apply_face ((hc c).2 rfl)
      have hfc : (φ.tetrahedron, φ.face) = g.partner (d.1.1, c) := Prod.ext hc1 hc2
      have h1 := Sees.sheetFlip (φ := φ) (z := b.1.2) (by rw [← hφ.1]; exact hφ)
      rw [hfc, hb, gluedPoint_gluedPoint] at h1
      exact ⟨φ.sheetFlip, h1⟩)
    simp only [transition, if_neg hE, if_neg hEb, if_neg hab, if_neg (Ne.symm hab), dif_neg hs,
      dif_neg hs']
    exact hU d b e hab hE h

omit [PathConnectedSpace g.space] in
include hf hN in
/-- Edge zeros are isolated. -/
theorem eventually_eq_of_isOnEdge [Finite τ] (q : OverPoint g {x | f x = 0}) :
    ∀ᶠ q' in 𝓝 q, IsOnEdge q'.1 → q' = q := by
  classical
  have := g.t2Space_space
  have hfin : {q : OverPoint g {x | f x = 0} | IsOnEdge q.1}.Finite := by
    have : Finite (traceState hf hN).Crossing := State.instFiniteCrossing _
    refine (finite_range (overCrossing hf hN)).subset fun q hq => ?_
    obtain ⟨u, v, huv, hu, hv⟩ := id hq
    obtain ⟨φ, -, hφ⟩ := exists_overCrossing_eq hf hN hq hu
    exact ⟨φ, hφ⟩
  filter_upwards [((hfin.subset fun _ h => h.1 : ({q' : OverPoint g {x | f x = 0} |
    IsOnEdge q'.1 ∧ q' ≠ q}).Finite).isClosed.isOpen_compl).mem_nhds
      (fun h => h.2 rfl)] with q' hq' hE
  exact by_contra fun hne => hq' ⟨hE, hne⟩

omit [PathConnectedSpace g.space] in
/-- Pairs of mates near a pair are mates in the same face. -/
theorem eventually_gluedPoint_eq [Finite τ] (a b : OverPoint g {x | f x = 0}) (c : Fin 4) :
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b,
      p.2.1 = gluedPoint g (a.1.1, c) p.1.1.2 → b.1 = gluedPoint g (a.1.1, c) a.1.2 := by
  have := g.t2Space_space
  by_cases hb : b.1 = gluedPoint g (a.1.1, c) a.1.2
  · exact Eventually.of_forall fun _ _ => hb
  obtain ⟨A, B, hA, hB, hAb, hBb, hd⟩ := t2_separation hb
  have h1 : Tendsto (fun p : OverPoint g {x | f x = 0} × OverPoint g {x | f x = 0} => p.2.1)
      (𝓝 a ×ˢ 𝓝 b) (𝓝 b.1) := (continuous_subtype_val.tendsto b).comp tendsto_snd
  have h2 : Tendsto (fun p : OverPoint g {x | f x = 0} × OverPoint g {x | f x = 0} => p.1.1)
      (𝓝 a ×ˢ 𝓝 b) (𝓝 a.1) := (continuous_subtype_val.tendsto a).comp tendsto_fst
  have h3 : ContinuousAt (fun q : Σ _ : τ, stdSimplex ℝ (Fin 4) =>
      gluedPoint g (a.1.1, c) q.2) a.1 :=
    ((continuous_gluedPoint g (a.1.1, c)).comp
      (continuous_sigma fun _ => continuous_id)).continuousAt
  filter_upwards [h1.eventually (hA.mem_nhds hAb),
    (h3.tendsto.comp h2).eventually (hB.mem_nhds hBb)] with p hp1 hp2 hpe
  exact (Set.disjoint_iff.1 hd ⟨hp1, hpe.symm ▸ hp2⟩).elim

include hF₁ hF₂ hUev in
/-- **The cocycle is constant near each pair.** -/
theorem eventually_transition_eq [Finite τ] (hs : SemilocallySimplyConnected g.space)
    (a b : OverPoint g {x | f x = 0}) (e : a.image = b.image) :
    ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1.image = p.2.image →
      transition hf hN x₀ F U p.1 p.2 = transition hf hN x₀ F U a b := by
  classical
  have := g.t2Space_space
  have hiso := eventually_eq_of_isOnEdge hf hN
  have hcoord : ∀ᶠ q in 𝓝 a, q.1.1 = a.1.1 ∧
      ∀ c, (q.1.2 : Fin 4 → ℝ) c = 0 → (a.1.2 : Fin 4 → ℝ) c = 0 := by
    refine (continuous_subtype_val.tendsto a).eventually (p := fun q => q.1 = a.1.1 ∧
      ∀ c, (q.2 : Fin 4 → ℝ) c = 0 → (a.1.2 : Fin 4 → ℝ) c = 0) ?_
    rw [Sigma.nhds_eq, eventually_map]
    refine Eventually.mono (eventually_all.2 fun c => ?_) fun z hz => ⟨rfl, hz⟩
    by_cases h0 : (a.1.2 : Fin 4 → ℝ) c = 0
    · exact Eventually.of_forall fun _ _ => h0
    · filter_upwards [((continuous_apply c).comp
        continuous_subtype_val).continuousAt.eventually_ne h0] with z hz hz0
      exact absurd hz0 hz
  have hne : a ≠ b → ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1 ≠ p.2 := fun hab => by
    obtain ⟨A, B, hA, hB, haA, hbB, hd⟩ := t2_separation hab
    filter_upwards [prod_mem_prod (hA.mem_nhds haA) (hB.mem_nhds hbB)] with p hp hpe
    exact hd.le_bot ⟨hp.1, hpe.symm ▸ hp.2⟩
  have hglue := eventually_gluedPoint_eq a b
  have hseen : ∀ c, (a.1.2 : Fin 4 → ℝ) c = 0 → ∀ᶠ q in 𝓝 a, q.1.1 = a.1.1 →
      (q.1.2 : Fin 4 → ℝ) c = 0 → ∀ φ : (traceState hf hN).Crossing,
        φ.tetrahedron = a.1.1 → φ.face = c → (Sees hf hN φ q.1 ↔ Sees hf hN φ a.1) :=
    fun c hc => by
      have h := eventually_sees_iff (hf := hf) (hN := hN) (t := a.1.1) (c := c) ⟨hc, a.2⟩
      have hsnd : Tendsto (fun q : OverPoint g {x | f x = 0} => q.1.2) (𝓝 a) (𝓝 a.1.2) :=
        ((continuous_sigma fun _ => continuous_id).comp continuous_subtype_val).tendsto a
      filter_upwards [hsnd.eventually h] with q hq hqt hqc φ ht hφc
      have := hq ⟨hqc, hqt ▸ q.2⟩ φ ht hφc
      rwa [← show q.1 = ⟨a.1.1, q.1.2⟩ from Sigma.ext hqt HEq.rfl] at this
  have hU' : ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, ¬ IsOnEdge a.1 → a ≠ b → p.1.image = p.2.image →
      U p.1 p.2 = U a b := by
    by_cases h : IsOnEdge a.1 ∨ a = b
    · exact Eventually.of_forall fun p h1 h2 => absurd h (not_or.2 ⟨h1, h2⟩)
    · obtain ⟨h1, h2⟩ := not_or.1 h
      filter_upwards [hUev a b e h2 h1] with p hp _ _ using hp
  have hσ : ∀ᶠ p in 𝓝 a ×ˢ 𝓝 b, p.1.image = p.2.image →
      shift x₀ p.1.1 p.2.1 = shift x₀ a.1 b.1 := by
    have hval : Tendsto (fun p : OverPoint g {x | f x = 0} × OverPoint g {x | f x = 0} =>
        (p.1.1, p.2.1)) (𝓝 a ×ˢ 𝓝 b) (𝓝 a.1 ×ˢ 𝓝 b.1) :=
      (continuous_subtype_val.tendsto a).prodMap (continuous_subtype_val.tendsto b)
    filter_upwards [hval.eventually (eventually_shift_eq x₀ hs (congrArg Subtype.val e))]
      with p hp hpe using hp (congrArg Subtype.val hpe)
  filter_upwards [tendsto_fst.eventually hcoord, tendsto_fst.eventually (hiso a),
    tendsto_snd.eventually (hiso b), eventually_all.2 hglue,
    tendsto_fst.eventually (eventually_all.2 fun c => (eventually_imp_distrib_left).2 (hseen c)),
    eventually_imp_distrib_left.2 hne, hσ, hU']
    with ⟨a', b'⟩ ⟨ht, hsub⟩ ha hb hgl hse hne' hσ' hU'' hpe
  dsimp only at ht hsub ha hb hgl hse hne' hσ' hU'' hpe ⊢
  by_cases hE : IsOnEdge a'.1
  · rw [ha hE, hb ((isOnEdge_iff (congrArg Subtype.val hpe)).1 hE)]
  by_cases heq : a' = b'
  · obtain rfl : a = b := by_contra fun hab => hne' hab heq
    funext h
    rw [heq, transition_self, transition_self]
  obtain ⟨c, hc, hb'⟩ := exists_eq_gluedPoint hE (congrArg Subtype.val hpe)
    (fun e'' => heq (Subtype.ext e''))
  rw [ht] at hb'
  have hca := hsub c ((hc c).2 rfl)
  have hbeq := hgl c hb'
  have hiff := hse c hca ht ((hc c).2 rfl)
  funext h
  by_cases hsee : ∃ φ : (traceState hf hN).Crossing, φ.tetrahedron = a.1.1 ∧ φ.face = c ∧
      Sees hf hN φ a.1
  · obtain ⟨φ, hφt, hφc, hφ⟩ := hsee
    rw [transition_of_sees hf hN x₀ F U hF₁ hF₂ ((hiff φ hφt hφc).2 hφ)
        (by rw [hb', hφt, hφc]),
      transition_of_sees hf hN x₀ F U hF₁ hF₂ hφ (by rw [hbeq, hφt, hφc])]
  · have hEa : ¬ IsOnEdge a.1 := fun hEa => by
      obtain ⟨φ, hφc, hφ⟩ := exists_overCrossing_eq hf hN hEa hca
      have hφt : φ.tetrahedron = a.1.1 := congrArg Sigma.fst (congrArg Subtype.val hφ)
      refine hsee ⟨φ, hφt, hφc, ?_⟩
      rw [← hφ]
      exact sees_crossingPlace hf hN φ
    have hab : a ≠ b := fun hab => by
      subst hab
      refine g.partner_ne (a.1.1, c) (Prod.ext (congrArg Sigma.fst hbeq).symm ?_)
      by_contra hne
      refine hEa ⟨(g.partner (a.1.1, c)).2, c, hne, ?_, hca⟩
      have hg := gluedPoint_apply_face (g := g) (f := (a.1.1, c)) hca
      rwa [← hbeq] at hg
    have hn : ¬ ∃ φ : (traceState hf hN).Crossing, Sees hf hN φ a.1 := fun ⟨φ, hφ⟩ =>
      hsee ⟨φ, hφ.1.symm, by_contra fun hne => hEa ⟨_, _, hne, hφ.mem_zero.1, hca⟩, hφ⟩
    have hn' : ¬ ∃ φ : (traceState hf hN).Crossing, Sees hf hN φ a'.1 := fun ⟨φ, hφ⟩ =>
      hsee ⟨φ, hφ.1.symm.trans ht, (hc _).1 hφ.mem_zero.1,
        (hiff φ (hφ.1.symm.trans ht) ((hc _).1 hφ.mem_zero.1)).1 hφ⟩
    simp only [transition, if_neg hE, if_neg hEa, if_neg heq, if_neg hab, dif_neg hn, dif_neg hn',
      hU'' hEa hab hpe]

end NormalSurfaces.Haken
