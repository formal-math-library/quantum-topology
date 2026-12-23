/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.SwapIdentity

/-!
# Vertical arcs across a glued edge and their quantum traces

Let a triangulated surface without inner edges be glued along an edge to a triangle, in a glued
space of triangles triangulated by its own triangles.  An arc of the first piece which ends on
the glued edge, continued in the triangle by an arc which starts where it ends, is an arc of the
glued surface, and the vertical band over it is a vertical arc in the sense of
`Skein.StatedSurfaceTangle.IsVerticalArc`.  The State Sum Property gives the image of its
quantum trace in the tensor product of the Chekhov–Fock algebras of the two pieces: the sum over
the two states at the glued edge of the products of the values of the two arcs.

## Main statements

* `Skein.exists_isVerticalArc_isGluing_iff`: the chain of one arc and of the arcs of a fan that
  continue it is a vertical arc of the glued surface, with its ends, and the pairs of stated
  tangles of the two pieces that glue to it.
* `Skein.IsQuantumTrace.exists_isVerticalArc_chekhovFockHom_cross`: a vertical arc across the
  glued edge, between any two of the other sides of the two faces at this edge, and the image
  of its quantum trace.
* `Skein.IsQuantumTrace.exists_isVerticalArc_chekhovFockHom_corner`: a vertical arc around a
  corner of a face of the first piece, and the image of its quantum trace.
-/

open scoped Manifold ContDiff TensorProduct
open MulOpposite Set Surface Surface.IdealTriangulation Surface.IdealRealization

universe u v t

noncomputable section

namespace Skein

/-- **The chain of one arc is a vertical arc.**  Let `(S, lam)` and `(T, lam₂)` be triangulated
surfaces without inner edges, glued by `G` into a glued space of triangles triangulated by its
own triangles.  Let `x` be an arc system of `lam` with one arc and `y` an arc system of `lam₂`
whose arcs start at the ends of the arc of `x` on the glued edge and end elsewhere, and let `η`
be an admissible height of `x`, constant near the ends on the glued edge, with which the
constant heights of the arcs of `y` are admissible.  Then there is a stated tangle `M` of the
glued surface, a vertical arc, such that the pairs of stated tangles of the two pieces that glue
to `M` are the arc of `x` and the arcs of `y` with any states at the glued ends.  The end `b`
of `M` lies over the end `b` of the arc of `x` if no arc of `y` starts there, and over the far
end of the arc of `y` which starts there otherwise. -/
theorem exists_isVerticalArc_isGluing_iff {S T : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T]
    [ChartedSpace (EuclideanHalfSpace 2) T] [IsManifold (𝓡∂ 2) ∞ T]
    {F F₂ FQ : Type v} {E E₂ EQ : Type t} {lam : Surface.IdealTriangulation S F E}
    {lam₂ : Surface.IdealTriangulation T F₂ E₂} {Fm : Type u} {Em : Type*}
    {sideQ : Fm → Fin 3 → Em} [Fact (SideLeTwo sideQ)]
    {lamQ : Surface.IdealTriangulation (IdealRealization sideQ) FQ EQ}
    (G : Surface.IdealTriangulation.Gluing lam lam₂ lamQ) {φ : FQ → Fm}
    (hφ : Function.Injective φ)
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    {n : ℕ} {f : Fin 1 → F} {x : Fin 1 → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x)
    {g : Fin n → F₂} {y : Fin n → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ g y)
    (ends : Fin n → Fin 1 × Bool) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hjoin : ∀ i, G.map₁ (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2)) =
      G.map₂ (lam₂.arcCurve (g i) (y i) 0))
    {η : Fin 1 → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r)
    (hflat : ∀ i, ∃ δ > 0, ∀ τ, |τ - endParam (ends i).2| ≤ δ →
      η (ends i).1 τ = arcEndHeight η (ends i))
    (hζ : IsArcParam lam₂ g y (fun i _ => arcEndHeight η (ends i)) r)
    (σ : Fin 1 → Bool → ℤˣ) (s : Fin n → ℤˣ) :
    ∃ (M : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization sideQ))
      (q : Bool → IdealRealization sideQ × ℝ),
      (∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S) (L₂ : StatedSurfaceTangle (𝓡∂ 2) T),
        StatedTangle.IsGluing G.map₁ G.map₂ M L₁ L₂ ↔ ∃ t : Fin n → ℤˣ,
          L₁ = arcSystemTangle hη (restate σ ends t) ∧
          L₂ = arcSystemTangle hζ fun i b => if b then s i else t i) ∧
      StatedTangle.IsVerticalArc M (q false) (q true) (chainState ends σ s 0 false)
        (chainState ends σ s 0 true) ∧
      (∀ b, ((0 : Fin 1), b) ∉ Set.range ends →
        (q b).1 = G.map₁ (lam.arcCurve (f 0) (x 0) (endParam b))) ∧
      ∀ i, (q (ends i).2).1 = G.map₂ (lam₂.arcCurve (g i) (y i) 1) := by
  obtain ⟨ℓ, hℓ⟩ := exists_isChainLength hφ hstd hx hy hends hjoin
  have hr := hη.2.1
  have hnn := hℓ.nonneg
  have hT : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sideQ))
      (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ η r) := by
    refine isTangleParam_gluedBands hstd hside hside₂ hx hy hends hrange hy₁ hℓ hη.1 hr hflat
      (fun p q e' _ hpq hp hq => hη.two_mul_lt_abs_arcEndHeight_sub hside hx hpq hp hq)
      (fun i i' e₂ hii h3 h4 => ?_)
    have hne : ((i, true) : Fin n × Bool) ≠ (i', true) := fun h => hii (Prod.mk.inj h).1
    exact hζ.two_mul_lt_abs_arcEndHeight_sub hside₂ hy hne h3 h4
  set γ : ℝ → IdealRealization sideQ :=
    fun u => gluedChain G f x g y ends ℓ 0 (chainParam ℓ 0 u) with hγ
  set hgt : ℝ → ℝ := fun u => chainHeight ends η 0 (chainParam ℓ 0 u) with hhgt
  have ea : gluedBands G f x g y ends ℓ η r = fun _ : Fin 1 => verticalBand γ hgt r := by
    funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  have hmemI : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
  refine ⟨StatedTangle.ofParam hT (chainState ends σ s),
    fun b => (γ (endParam b), hgt (endParam b)), fun L₁ L₂ => ?_, ?_, fun b hb => ?_, fun i => ?_⟩
  · have hset : (StatedTangle.ofParam hT (chainState ends σ s)).1.1 =
        Prod.map G.map₁ id '' arcBandSet (arcBands lam f x η r) ∪
          Prod.map G.map₂ id ''
            arcBandSet (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r) := by
      rw [← arcBandSet_gluedBands hends hℓ.pos hℓ.eq_zero hjoin η r]
      change bandSystemSet (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ η r) = _
      rw [bandSystemSet, bandSet_fin_zero, empty_union]
    exact isGluing_iff_of_bandSet_eq hside hside₂ hx hy hends hrange hy₁ hjoin hη hζ σ s _ hset
      (fun l => bandEnds_gluedBands hends hℓ.pos hℓ.eq_zero η hr σ s l) L₁ L₂
  · have hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sideQ))
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => verticalBand γ hgt r) := ea ▸ hT
    have eσ : chainState ends σ s = fun _ b =>
        bif b then chainState ends σ s 0 true else chainState ends σ s 0 false := by
      funext j b
      obtain rfl : j = 0 := Subsingleton.elim _ _
      cases b <;> rfl
    refine ⟨verticalBand γ hgt r, hp, ?_, fun t _ s _ => rfl, fun t _ s _ s' _ hss' => ?_, ?_,
      by simp [endParam], by simp [endParam]⟩
    · refine Prod.ext ?_ ?_
      · show bandSystemSet (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ η r) = _
        rw [ea]
      · show bandEnds (gluedBands G f x g y ends ℓ η r) (chainState ends σ s) =
          bandEnds (fun _ : Fin 1 => verticalBand γ hgt r) (fun _ b =>
            bif b then chainState ends σ s 0 true else chainState ends σ s 0 false)
        rw [ea]
        exact congrArg _ eσ
    · have := mul_lt_mul_of_pos_left hss' hr
      simpa using this
    · intro u hu u' hu' e
      have h := (gluedChain_eq_iff hx hy hends hy₁ hℓ.pos hℓ.eq_zero
        (chainParam_mem hnn 0 hu) (chainParam_mem hnn 0 hu')).1 e
      exact chainParam_injective hnn 0 h.2
  · show γ (endParam b) = _
    rw [hγ]
    simp only
    rw [chainParam_endParam, hℓ.eq_zero _ hb, beyondParam_zero, gluedChain_of_mem 0 (hmemI b)]
  · show γ (endParam (ends i).2) = _
    have hi : ends i = (0, (ends i).2) := Prod.ext (Subsingleton.elim _ _) rfl
    have hpos : 0 < ℓ (0, (ends i).2) := hi ▸ hℓ.pos i
    rw [hγ]
    simp only
    rw [chainParam_endParam, gluedChain_beyondParam hends hi hpos, div_self hpos.ne']

/-! ### One arc of a fan -/

section OneArc

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : Surface.IdealTriangulation S F E}
  {g : F} {l : Fin 3} {κ : Bool} {x : Fin 1 → ℝ → Fin 3 → ℝ}

/-- The start of an arc that leaves the side `l` of a face lies on the edge of that side
only. -/
theorem endOn_false_iff_of_fan (hx : IsArcSystem lam (fun _ => g) x) (hx0 : x 0 0 (l + 2) = 0)
    (e : E) : EndOn lam (fun _ => g) x (0, false) e ↔ e = lam.side g l := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : x 0 0 (k + 2) = 0 := hk
    rw [hx.eq_of_apply_eq_zero 0 (τ := 0) ⟨le_rfl, zero_le_one⟩ hk' hx0]
  · rintro rfl
    exact ⟨l, hx0, rfl⟩

/-- The end of an arc that arrives on the side `l'` of a face lies on the edge of that side
only. -/
theorem endOn_true_iff_of_fan (hx : IsArcSystem lam (fun _ => g) x) {l' : Fin 3}
    (hx1 : x 0 1 (l' + 2) = 0) (e : E) :
    EndOn lam (fun _ => g) x (0, true) e ↔ e = lam.side g l' := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : x 0 1 (k + 2) = 0 := hk
    rw [hx.eq_of_apply_eq_zero 0 (τ := 1) ⟨zero_le_one, le_rfl⟩ hk' hx1]
  · rintro rfl
    exact ⟨l', hx1, rfl⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}

/-- An arc of a face of a smooth triangulation without inner edges which joins two different
sides carries a vertical band of half-width `1` at any constant height. -/
theorem isArcParam_const_of_fan (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hx : IsArcSystem lam (fun _ => g) x) (hx0 : x 0 0 (l + 2) = 0) {l' : Fin 3}
    (hx1 : x 0 1 (l' + 2) = 0) (hl : l' ≠ l) (c : ℝ) :
    IsArcParam lam (fun _ => g) x (fun _ _ => c) 1 := by
  refine hx.isArcParam h hside (fun _ => contDiff_const) one_pos fun p q e hpq hp hq => ?_
  exfalso
  have key : ∀ e, EndOn lam (fun _ => g) x (0, false) e → EndOn lam (fun _ => g) x (0, true) e →
      False := fun e h0 h1 => by
    rw [endOn_false_iff_of_fan hx hx0] at h0
    rw [endOn_true_iff_of_fan hx hx1] at h1
    exact hl (Prod.mk.inj (hside (a₁ := (g, l')) (a₂ := (g, l)) (h1.symm.trans h0))).2
  obtain ⟨j, b⟩ := p
  obtain ⟨j', b'⟩ := q
  obtain rfl : j = 0 := Subsingleton.elim _ _
  obtain rfl : j' = 0 := Subsingleton.elim _ _
  cases b <;> cases b'
  · exact hpq rfl
  · exact key e hp hq
  · exact key e hq hp
  · exact hpq rfl

end OneArc

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S T : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [IsManifold (𝓡∂ 2) ∞ T] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o₂ : Manifold.Orientation (𝓡∂ 2) T} {F F₂ FQ : Type v} {E E₂ EQ : Type t} [Fintype F]
  [Fintype F₂] [Subsingleton F₂] [Fintype FQ] {lam : Surface.IdealTriangulation S F E}
  {lam₂ : Surface.IdealTriangulation T F₂ E₂} {Fm : Type u} {Em : Type*}
  {sideQ : Fm → Fin 3 → Em} [Fact (SideLeTwo sideQ)]
  {oQ : Manifold.Orientation (𝓡∂ 2) (IdealRealization sideQ)}
  {lamQ : Surface.IdealTriangulation (IdealRealization sideQ) FQ EQ}

omit [Subsingleton F₂] [Fintype F₂] in
/-- The value of a trace on one arc of a fan, when the trace has the corner values of the
Elementary Cases on the vertical arcs of the face of the arc: the arc leaves the side `l` of
the face `g` and arrives on the side `l + 1` (`κ = true`) or `l + 2` (`κ = false`). -/
theorem coe_apply_mk_arcSystemTangle_of_corner (h : lam.IsSmooth (𝓡∂ 2) o) (g : F)
    (hcorner : ∀ (k : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ lam.edgeSet (lam.side g (k + 1)) →
      p₂.1 ∈ lam.edgeSet (lam.side g k) →
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        cornerValue w lam.side g k ε₁ ε₂)
    (l : Fin 3) {x : Fin 1 → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam (fun _ => g) x) (κ : Bool)
    (h0 : x 0 0 (l + 2) = 0) (h1 : x 0 1 ((if κ then l + 1 else l + 2) + 2) = 0)
    {η : Fin 1 → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam (fun _ => g) x η r)
    (σ : Fin 1 → Bool → ℤˣ) :
    (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ (arcSystemTangle hη σ))) :
        ChekhovFock R w lam.side) =
      if κ then cornerValue w lam.side g l (σ 0 true) (σ 0 false)
      else cornerValue w lam.side g (l + 2) (σ 0 false) (σ 0 true) := by
  have hadd : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have hva := isVerticalArc_arcSystemTangle hx hη σ
  have hstart : lam.arcCurve g (x 0) 0 ∈ lam.edgeSet (lam.side g l) :=
    hx.arcCurve_mem_edgeSet (p := (0, false)) ⟨l, h0, rfl⟩
  cases κ
  · have h1' : x 0 1 (l + 2 + 2) = 0 := by simpa using h1
    have hend : lam.arcCurve g (x 0) 1 ∈ lam.edgeSet (lam.side g (l + 2)) :=
      hx.arcCurve_mem_edgeSet (p := (0, true)) ⟨l + 2, h1', rfl⟩
    have key := hcorner (l + 2) _ _ _ _ _ hva (by rw [hadd]; exact hstart) hend
    simpa using key
  · have h1' : x 0 1 (l + 1 + 2) = 0 := by simpa using h1
    have hend : lam.arcCurve g (x 0) 1 ∈ lam.edgeSet (lam.side g (l + 1)) :=
      hx.arcCurve_mem_edgeSet (p := (0, true)) ⟨l + 1, h1', rfl⟩
    have key := hcorner l _ _ _ _ _ hva.symm hend hstart
    simpa using key

/-- **A vertical arc across the glued edge and its trace.**  Let `(S, lam)`, a smooth
triangulated surface without inner edges, and a smooth triangle `(T, lam₂)` be glued by `G`
along the side `l₁` of the face `g₁` and the side `l₂` of the triangle, in a glued space of
triangles triangulated by its own triangles, and let the trace of `lam` have the corner values
of the Elementary Cases on the vertical arcs of the face `g₁`.  For each choice of one of the
two other sides of `g₁` and of one of the two other sides of the triangle, and all states
`ε₁`, `ε₂`, the glued surface has a vertical arc from the first side, with the state `ε₁`, to
the second, with the state `ε₂`, at which the image of the trace of the glued triangulation is
the sum over the states `μ` of the glued edge of the products of the corner values of the two
pieces of the arc. -/
theorem exists_isVerticalArc_chekhovFockHom_cross (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂)
    (hQ : lamQ.IsSmooth (𝓡∂ 2) oQ) (G : Surface.IdealTriangulation.Gluing lam lam₂ lamQ)
    (hm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hp₁ : o.Preserves oQ G.map₁)
    (hm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (hp₂ : o₂.Preserves oQ G.map₂) {φ : FQ → Fm}
    (hφ : Function.Injective φ)
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    (g₁ : F) (l₁ : Fin 3) (hg₁ : lam.side g₁ l₁ = G.edge₁) (g₂ : F₂) (l₂ : Fin 3)
    (hg₂ : lam₂.side g₂ l₂ = G.edge₂)
    (hcorner : ∀ (k : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ lam.edgeSet (lam.side g₁ (k + 1)) →
      p₂.1 ∈ lam.edgeSet (lam.side g₁ k) →
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        cornerValue w lam.side g₁ k ε₁ ε₂)
    (κ₁ κ₂ : Bool) (ε₁ ε₂ : ℤˣ) :
    ∃ (M : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization sideQ))
      (p₁ p₂ : IdealRealization sideQ × ℝ), M.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ G.map₁ '' lam.edgeSet (lam.side g₁ (if κ₁ then l₁ + 1 else l₁ + 2)) ∧
      p₂.1 ∈ G.map₂ '' lam₂.edgeSet (lam₂.side g₂ (if κ₂ then l₂ + 1 else l₂ + 2)) ∧
      G.chekhovFockHom w (Tr (IdealRealization sideQ) oQ FQ EQ lamQ hQ
          (op (CoarseStatedSkein.mk oQ R _ M)) : ChekhovFock R w lamQ.side) =
        ∑ μ : ℤˣ,
          (if κ₁ then cornerValue w lam.side g₁ l₁ ε₁ μ
            else cornerValue w lam.side g₁ (l₁ + 2) μ ε₁) ⊗ₜ[R]
          (if κ₂ then cornerValue w lam₂.side g₂ l₂ ε₂ μ
            else cornerValue w lam₂.side g₂ (l₂ + 2) μ ε₂) := by
  classical
  have hhalf : ∀ _ : Fin 1, (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun _ => by norm_num
  have hpinj : Function.Injective fun _ : Fin 1 => (1 / 2 : ℝ) :=
    fun i j _ => Subsingleton.elim i j
  have hadd1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  have hadd2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
  obtain ⟨x, hx, hx0, hx1⟩ := exists_isArcSystem_fan lam hside g₁ l₁
    (fun _ : Fin 1 => (1 / 2 : ℝ)) hhalf hpinj (fun _ => κ₁)
    (fun i i' h1 h2 => absurd (h1.symm.trans h2) (by simp))
  obtain ⟨y, hy, hy0, hy1⟩ := exists_isArcSystem_fan lam₂ hside₂ g₂ l₂
    (fun _ : Fin 1 => (1 / 2 : ℝ)) hhalf hpinj (fun _ => κ₂)
    (fun i i' h1 h2 => absurd (h1.symm.trans h2) (by simp))
  have hx0z : x 0 0 (l₁ + 2) = 0 := by
    rw [hx0]
    simp
  have hy0z : ∀ i, y i 0 (l₂ + 2) = 0 := fun i => by
    rw [hy0]
    simp
  have hl₁ : (if κ₁ then l₁ + 1 else l₁ + 2) ≠ l₁ := by cases κ₁ <;> simp [hadd1, hadd2]
  have hl₂ : (if κ₂ then l₂ + 1 else l₂ + 2) ≠ l₂ := by cases κ₂ <;> simp [hadd1, hadd2]
  have hinj₂ : Function.Injective (lam₂.side g₂) := fun k k' hkk =>
    (Prod.mk.inj (hside₂ (a₁ := (g₂, k)) (a₂ := (g₂, k')) hkk)).2
  set ends : Fin 1 → Fin 1 × Bool := fun _ => (0, false) with hendsdef
  have hends : Function.Injective ends := fun i j _ => Subsingleton.elim i j
  have hnot : ((0 : Fin 1), true) ∉ Set.range ends := fun ⟨i, hi⟩ =>
    absurd (Prod.mk.inj hi).2 (by simp)
  have hrange : ∀ p, EndOn lam (fun _ => g₁) x p G.edge₁ ↔ p ∈ Set.range ends := by
    rintro ⟨j, b⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b
    · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => (endOn_false_iff_of_fan hx hx0z _).2 hg₁.symm⟩
    · refine ⟨fun hp => ?_, fun hp => absurd hp hnot⟩
      rw [endOn_true_iff_of_fan hx (hx1 0), ← hg₁] at hp
      exact absurd (Prod.mk.inj (hside (a₁ := (g₁, l₁)) (a₂ := (g₁, _)) hp)).2.symm hl₁
  have hy₁ : ∀ i, ¬ EndOn lam₂ (fun _ => g₂) y (i, true) G.edge₂ := by
    intro i hp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [endOn_true_iff_of_fan hy (hy1 0), ← hg₂] at hp
    exact absurd (Prod.mk.inj (hside₂ (a₁ := (g₂, l₂)) (a₂ := (g₂, _)) hp)).2.symm hl₂
  have hjoin : ∀ i, G.map₁ (lam.arcCurve ((fun _ => g₁) (ends i).1) (x (ends i).1)
      (endParam (ends i).2)) = G.map₂ (lam₂.arcCurve ((fun _ => g₂) i) (y i) 0) := by
    intro i
    have hymem : y i 0 ∈ Surface.idealTriangle := (hy.isFaceArc i).mem 0 ⟨le_rfl, zero_le_one⟩
    rw [lam.arcCurve_of_mem _ (hx.end_mem (ends i)), lam₂.arcCurve_of_mem _ hymem,
      G.map₁_faceMap, G.map₂_faceMap]
    refine congrArg lamQ.toHomeomorph (Quot.sound ⟨l₁, l₂, ?_, ?_, hx0z, hy0z i, ?_, ?_⟩)
    · intro hh
      have h1 : Sum.elim G.faceMap₁ G.faceMap₂ (Sum.inl g₁) =
          Sum.elim G.faceMap₁ G.faceMap₂ (Sum.inr g₂) := congrArg Prod.fst hh
      exact Sum.inl_ne_inr (G.faceMap_bijective.1 h1)
    · rw [G.side_faceMap₁, G.side_faceMap₂]
      exact (G.edgeMap_eq_iff _ _).2 ⟨hg₁, hg₂⟩
    · change y i 0 l₂ = x 0 0 (l₁ + 1)
      rw [hy0, hx0]
      simp
      norm_num
    · change y i 0 (l₂ + 1) = x 0 0 l₁
      rw [hy0, hx0]
      simp
      norm_num
  have hη : IsArcParam lam (fun _ => g₁) x (fun _ _ => (0 : ℝ)) 1 :=
    isArcParam_const_of_fan h hside hx hx0z (hx1 0) hl₁ 0
  have hζ : IsArcParam lam₂ (fun _ => g₂) y
      (fun i _ => arcEndHeight (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ)) (ends i)) 1 :=
    isArcParam_const_of_fan h₂ hside₂ hy (hy0z 0) (hy1 0) hl₂ 0
  obtain ⟨M, q, hM, hva, hq₁, hq₂⟩ := exists_isVerticalArc_isGluing_iff G hφ hstd hside hside₂
    hx hy ends hends hrange hy₁ hjoin hη (fun i => ⟨1, one_pos, fun τ _ => rfl⟩) hζ
    (fun _ _ => ε₁) (fun _ => ε₂)
  have e1 : chainState ends (fun _ _ => ε₁) (fun _ => ε₂) 0 false = ε₂ :=
    chainState_ends hends _ _ 0
  have e2 : chainState ends (fun _ _ => ε₁) (fun _ => ε₂) 0 true = ε₁ :=
    chainState_of_notMem _ _ hnot
  rw [e1, e2] at hva
  refine ⟨M, q true, q false, hva.symm, ?_, ?_, ?_⟩
  · rw [hq₁ true hnot]
    exact ⟨_, hx.arcCurve_mem_edgeSet (p := (0, true)) ⟨_, hx1 0, rfl⟩, rfl⟩
  · have hq := hq₂ 0
    change (q false).1 = _ at hq
    rw [hq]
    exact ⟨_, hy.arcCurve_mem_edgeSet (p := (0, true)) ⟨_, hy1 0, rfl⟩, rfl⟩
  · have hfin : List.finRange 1 = [0] := rfl
    have hsum := chekhovFockHom_apply_mk_eq_sum_fanValue hTr h h₂ hQ G hm₁ hp₁ hm₂ hp₂ g₂ hinj₂
      l₂ hη hy (fun _ => κ₂) hy0z hy1 hζ (ord := List.finRange 1) (List.Perm.refl _)
      (by rw [hfin]; exact List.pairwise_singleton _ _) ends (fun _ _ => ε₁) (fun _ => ε₂) hM
    rw [hsum]
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) ℤˣ) _ _ fun t => ?_
    have r0 : restate (fun (_ : Fin 1) (_ : Bool) => ε₁) ends t 0 false = t 0 :=
      hends.extend_apply t _ 0
    have r1 : restate (fun (_ : Fin 1) (_ : Bool) => ε₁) ends t 0 true = ε₁ :=
      Function.extend_apply' _ _ _ hnot
    rw [coe_apply_mk_arcSystemTangle_of_corner h g₁ hcorner l₁ hx κ₁ hx0z (hx1 0) hη, r0, r1]
    have hdef : Equiv.funUnique (Fin 1) ℤˣ t = t 0 := rfl
    rw [hdef]
    congr 1
    simp [fanValue, hfin]

/-- **A vertical arc around a corner of the first piece and its trace.**  In the situation of
`Skein.IsQuantumTrace.exists_isVerticalArc_chekhovFockHom_cross`, let the sides `m` and `m + 1`
of a face `g` of the first piece not be glued.  For all states `ε₁`, `ε₂` the glued surface has
a vertical arc from the side `m + 1` of `g`, with the state `ε₁`, to its side `m`, with the
state `ε₂`, at which the image of the trace of the glued triangulation is the corner value of
the Elementary Cases in the first factor. -/
theorem exists_isVerticalArc_chekhovFockHom_corner (hTr : IsQuantumTrace w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h₂ : lam₂.IsSmooth (𝓡∂ 2) o₂)
    (hQ : lamQ.IsSmooth (𝓡∂ 2) oQ) (G : Surface.IdealTriangulation.Gluing lam lam₂ lamQ)
    (hm₁ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₁) (hp₁ : o.Preserves oQ G.map₁)
    (hm₂ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map₂) (hp₂ : o₂.Preserves oQ G.map₂) {φ : FQ → Fm}
    (hφ : Function.Injective φ)
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    (g : F) (m : Fin 3) (hm : lam.side g m ≠ G.edge₁) (hm' : lam.side g (m + 1) ≠ G.edge₁)
    (g₂ : F₂)
    (hcorner : ∀ (k : Fin 3) (K : StatedSurfaceTangle (𝓡∂ 2) S) (p₁ p₂ : S × ℝ) (ε₁ ε₂ : ℤˣ),
      K.IsVerticalArc p₁ p₂ ε₁ ε₂ → p₁.1 ∈ lam.edgeSet (lam.side g (k + 1)) →
      p₂.1 ∈ lam.edgeSet (lam.side g k) →
      (Tr S o F E lam h (op (CoarseStatedSkein.mk o R _ K)) : ChekhovFock R w lam.side) =
        cornerValue w lam.side g k ε₁ ε₂)
    (ε₁ ε₂ : ℤˣ) :
    ∃ (M : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization sideQ))
      (p₁ p₂ : IdealRealization sideQ × ℝ), M.IsVerticalArc p₁ p₂ ε₁ ε₂ ∧
      p₁.1 ∈ G.map₁ '' lam.edgeSet (lam.side g (m + 1)) ∧
      p₂.1 ∈ G.map₁ '' lam.edgeSet (lam.side g m) ∧
      G.chekhovFockHom w (Tr (IdealRealization sideQ) oQ FQ EQ lamQ hQ
          (op (CoarseStatedSkein.mk oQ R _ M)) : ChekhovFock R w lamQ.side) =
        cornerValue w lam.side g m ε₁ ε₂ ⊗ₜ[R] 1 := by
  classical
  have hhalf : ∀ _ : Fin 1, (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun _ => by norm_num
  have hpinj : Function.Injective fun _ : Fin 1 => (1 / 2 : ℝ) :=
    fun i j _ => Subsingleton.elim i j
  have hadd1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
  obtain ⟨x, hx, hx0, hx1⟩ := exists_isArcSystem_fan lam hside g m
    (fun _ : Fin 1 => (1 / 2 : ℝ)) hhalf hpinj (fun _ => true)
    (fun i i' h1 h2 => absurd (h1.symm.trans h2) (by simp))
  have hx0z : x 0 0 (m + 2) = 0 := by
    rw [hx0]
    simp
  have hx1z : x 0 1 (m + 1 + 2) = 0 := by simpa using hx1 0
  have hinj₂ : Function.Injective (lam₂.side g₂) := fun k k' hkk =>
    (Prod.mk.inj (hside₂ (a₁ := (g₂, k)) (a₂ := (g₂, k')) hkk)).2
  set y : Fin 0 → ℝ → Fin 3 → ℝ := fun i => i.elim0 with hydef
  have hy : IsArcSystem lam₂ (fun _ : Fin 0 => g₂) y :=
    ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
  set ends : Fin 0 → Fin 1 × Bool := fun i => i.elim0 with hendsdef
  have hends : Function.Injective ends := fun i => i.elim0
  have hnot : ∀ p : Fin 1 × Bool, p ∉ Set.range ends := fun p ⟨i, _⟩ => i.elim0
  have hrange : ∀ p, EndOn lam (fun _ => g) x p G.edge₁ ↔ p ∈ Set.range ends := by
    rintro ⟨j, b⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    refine ⟨fun hp => ?_, fun hp => absurd hp (hnot _)⟩
    cases b
    · rw [endOn_false_iff_of_fan hx hx0z] at hp
      exact absurd hp.symm hm
    · rw [endOn_true_iff_of_fan hx hx1z] at hp
      exact absurd hp.symm hm'
  have hη : IsArcParam lam (fun _ => g) x (fun _ _ => (0 : ℝ)) 1 :=
    isArcParam_const_of_fan h hside hx hx0z hx1z (hadd1 m) 0
  have hζ : IsArcParam lam₂ (fun _ : Fin 0 => g₂) y
      (fun i _ => arcEndHeight (fun (_ : Fin 1) (_ : ℝ) => (0 : ℝ)) (ends i)) 1 :=
    hy.isArcParam h₂ hside₂ (fun j => j.elim0) one_pos fun p => p.1.elim0
  obtain ⟨M, q, hM, hva, hq₁, -⟩ := exists_isVerticalArc_isGluing_iff G hφ hstd hside hside₂
    hx hy ends hends hrange (fun i => i.elim0) (fun i => i.elim0) hη (fun i => i.elim0) hζ
    (fun _ b => if b then ε₁ else ε₂) (fun i => i.elim0)
  have e1 : chainState ends (fun (_ : Fin 1) (b : Bool) => if b then ε₁ else ε₂)
      (fun i => i.elim0) 0 false = ε₂ := chainState_of_notMem _ _ (hnot (0, false))
  have e2 : chainState ends (fun (_ : Fin 1) (b : Bool) => if b then ε₁ else ε₂)
      (fun i => i.elim0) 0 true = ε₁ := chainState_of_notMem _ _ (hnot (0, true))
  rw [e1, e2] at hva
  refine ⟨M, q true, q false, hva.symm, ?_, ?_, ?_⟩
  · rw [hq₁ true (hnot _)]
    exact ⟨_, hx.arcCurve_mem_edgeSet (p := (0, true)) ⟨_, hx1z, rfl⟩, rfl⟩
  · rw [hq₁ false (hnot _)]
    exact ⟨_, hx.arcCurve_mem_edgeSet (p := (0, false)) ⟨_, hx0z, rfl⟩, rfl⟩
  · have hsum := chekhovFockHom_apply_mk_eq_sum_fanValue hTr h h₂ hQ G hm₁ hp₁ hm₂ hp₂ g₂ hinj₂
      0 hη hy (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) hζ (ord := [])
      (by simp) List.Pairwise.nil ends (fun _ b => if b then ε₁ else ε₂) (fun i => i.elim0) hM
    rw [hsum, Fintype.sum_unique]
    have hre : ∀ t : Fin 0 → ℤˣ,
        restate (fun (_ : Fin 1) (b : Bool) => if b then ε₁ else ε₂) ends t =
          fun _ b => if b then ε₁ else ε₂ := by
      intro t
      funext j b
      exact Function.extend_apply' _ _ _ (hnot (j, b))
    rw [hre, coe_apply_mk_arcSystemTangle_of_corner h g hcorner m hx true hx0z (by simpa using hx1z)
      hη]
    simp [fanValue]

end IsQuantumTrace

end Skein
