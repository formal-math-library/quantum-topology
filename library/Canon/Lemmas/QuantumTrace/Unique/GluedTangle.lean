/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.GluedRegular
import Canon.Lemmas.QuantumTrace.Unique.GluedDisjoint
import Canon.Lemmas.QuantumTrace.Unique.GluedHeight
import Canon.Lemmas.QuantumTrace.Unique.GluedSets
import Canon.Lemmas.QuantumTrace.Unique.GluedPairs

/-!
# Arc systems glued along an edge

Let two triangulated surfaces without inner edges be glued along an edge into a glued space of
triangles, and let an arc system `x` of the first one and a fan `y` of the second one fit along
the glued edge: every arc of the fan starts at an end of `x` on the glued edge, and every end of
`x` on the glued edge is the start of an arc of the fan.  The chains of
`Canon/Lemmas/QuantumTrace/Unique/GluedChain.lean` are then pairwise disjoint regular arcs of
the glued surface, and the vertical bands over them form a stated tangle whose pieces in the two
surfaces are the arc system and the fan.

## Main results

* `Skein.isTangleParam_gluedBands`: the vertical bands over the chains parametrise a tangle of
  the glued surface, for heights which are constant near the glued edge and separated at the
  ends on the outer edges.
* `Skein.exists_isotopicB_isGluing_iff`: two systems of heights which order the outer ends in
  the same way give isotopic tangles of the glued surface, and the pairs of stated tangles of
  the two pieces which glue to each of them are the arc system and the fan with any states at
  the glued ends.  This is the geometric input of the uniqueness of the quantum trace: the
  State Sum Property is applied to these two tangles.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface Surface.IdealTriangulation Surface.IdealRealization

universe u v t

section Param

variable {S T : Type u} [TopologicalSpace S] [TopologicalSpace T] {F F₂ FQ : Type v}
  {E E₂ EQ : Type t} {lam : IdealTriangulation S F E} {lam₂ : IdealTriangulation T F₂ E₂}
  {Fm : Type u} {Em : Type*} {sideQ : Fm → Fin 3 → Em} [Fact (SideLeTwo sideQ)]
  {lamQ : IdealTriangulation (IdealRealization sideQ) FQ EQ} {G : Gluing lam lam₂ lamQ}
  {φ : FQ → Fm} {m n : ℕ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} {g : Fin n → F₂}
  {y : Fin n → ℝ → Fin 3 → ℝ} {ends : Fin n → Fin m × Bool} {ℓ : Fin m × Bool → ℝ}

/-- **The bands over the chains form a tangle.**  Let the arc system `x` and the fan `y` be
glued into chains in a glued space of triangles which is triangulated by its own triangles, the
lengths of the arcs of the fan matching the collars.  Smooth heights `η` on the arcs of `x`,
constant near the ends where the arcs of the fan start, whose values at two different ends of
`x` on one edge other than the glued one, and at the starts of two different arcs of the fan
which end on one edge, differ by more than `2 * r`, give a tangle of the glued surface: the
vertical bands of half-width `r` over the chains, with the heights continued along the
chains. -/
theorem isTangleParam_gluedBands
    (hstd : ∀ f x, lamQ.faceMap f x = IdealRealization.mk sideQ (φ f) x)
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    (hside₂ : Function.Injective fun q : F₂ × Fin 3 => lam₂.side q.1 q.2)
    (hx : IsArcSystem lam f x) (hy : IsArcSystem lam₂ g y) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hℓ : IsChainLength G φ f x g y ends ℓ) {η : Fin m → ℝ → ℝ} {r : ℝ}
    (hη : ∀ j, ContDiff ℝ ∞ (η j)) (hr : 0 < r)
    (hflat : ∀ i, ∃ δ > 0, ∀ τ, |τ - endParam (ends i).2| ≤ δ →
      η (ends i).1 τ = arcEndHeight η (ends i))
    (hsep : ∀ (p q : Fin m × Bool) (e' : E), e' ≠ G.edge₁ → p ≠ q → EndOn lam f x p e' →
      EndOn lam f x q e' → 2 * r < |arcEndHeight η p - arcEndHeight η q|)
    (hsep₂ : ∀ (i i' : Fin n) (e₂ : E₂), i ≠ i' → EndOn lam₂ g y (i, true) e₂ →
      EndOn lam₂ g y (i', true) e₂ →
      2 * r < |arcEndHeight η (ends i) - arcEndHeight η (ends i')|) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sideQ)) (fun i : Fin 0 => i.elim0)
      (gluedBands G f x g y ends ℓ η r) := by
  have hnn := hℓ.nonneg
  have hdom : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, chainParam ℓ j s ∈ chainDom ℓ j := fun j s hs =>
    chainParam_mem hnn j hs
  have hbd : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1,
      (gluedChain G f x g y ends ℓ j (chainParam ℓ j s) ∈
        (𝓡∂ 2).boundary (IdealRealization sideQ) ↔ s = 0 ∨ s = 1) := by
    intro j s hs
    rw [gluedChain_mem_boundary_iff hside hside₂ hx hy hends hrange hy₁ hℓ.pos hℓ.eq_zero j
      (hdom j s hs)]
    have e0 : chainParam ℓ j 0 = -ℓ (j, false) := by simp [chainParam]
    have e1 : chainParam ℓ j 1 = 1 + ℓ (j, true) := by
      simp only [chainParam]
      ring
    rw [← e0, ← e1, (chainParam_injective hnn j).eq_iff, (chainParam_injective hnn j).eq_iff]
  have hend : ∀ {t : ℝ}, t ∈ ({0, 1} : Set ℝ) → ∃ b : Bool, t = endParam b := by
    rintro t (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hheight : ∀ p : Fin m × Bool,
      chainHeight ends η p.1 (chainParam ℓ p.1 (endParam p.2)) = arcEndHeight η p := by
    intro p
    rw [chainParam_endParam]
    by_cases hp : p ∈ range ends
    · exact chainHeight_beyondParam η hp (hnn p)
    · rw [hℓ.eq_zero p hp, beyondParam_zero,
        chainHeight_of_mem _ _ _ (by cases p.2 <;> simp [endParam])]
      rfl
  refine isTangleParam_verticalArcs
    (γ := fun j s => gluedChain G f x g y ends ℓ j (chainParam ℓ j s))
    (η := fun j s => chainHeight ends η j (chainParam ℓ j s)) (r := fun _ => r)
    (isBandFamily_fin_zero _ _) ?_
    (fun j s hs => (mfderivWithin_gluedChain_ne_zero hstd hx hy hends hℓ j hs).1)
    (fun j s hs => (mfderivWithin_gluedChain_ne_zero hstd hx hy hends hℓ j hs).2)
    (fun j => ?_) (fun _ => hr) ?_ hbd
    (fun j => ⟨(hbd j 0 (by simp)).2 (Or.inl rfl), (hbd j 1 (by simp)).2 (Or.inr rfl)⟩) ?_
  · rw [bandSet_fin_zero]
    exact empty_disjoint _
  · have hsm : ContDiff ℝ ∞ (chainHeight ends η j) := by
      refine contDiff_chainHeight (hη j) fun b hb => ?_
      obtain ⟨i, hi⟩ := hb
      obtain ⟨δ, hδ, h⟩ := hflat i
      rw [hi] at h
      exact ⟨δ, hδ, h⟩
    have haff : ContDiff ℝ ∞ (chainParam ℓ j) := by
      unfold chainParam
      fun_prop
    exact (hsm.comp haff).contDiffOn
  · intro j j' s hs s' hs' he
    obtain ⟨rfl, h⟩ := (gluedChain_eq_iff hx hy hends hy₁ hℓ.pos hℓ.eq_zero (hdom j s hs)
      (hdom j' s' hs')).1 he
    exact Or.inl ⟨rfl, chainParam_injective hnn j h⟩
  · intro j j' s hs s' hs' hcomp
    obtain ⟨b, rfl⟩ := hend hs
    obtain ⟨b', rfl⟩ := hend hs'
    by_cases hpq : (j, b) = (j', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq
      exact Or.inl ⟨rfl, rfl⟩
    · right
      rw [chainParam_endParam, chainParam_endParam] at hcomp
      rw [hheight (j, b), hheight (j', b')]
      rcases endOn_of_connectedComponentIn_gluedChain_eq hside hside₂ hx hy hends hrange hy₁
        hℓ.pos hℓ.eq_zero (p := (j, b)) (q := (j', b')) hcomp with
        ⟨e', he', hp, hq⟩ | ⟨i, i', e₂, hi, hi', h3, h4⟩
      · have := hsep _ _ e' he' hpq hp hq
        linarith
      · have hii : i ≠ i' := fun h => hpq (by rw [← hi, ← hi', h])
        have := hsep₂ i i' e₂ hii h3 h4
        rw [hi, hi'] at this
        linarith

end Param

/-- **Glued arc systems.**  Let `(S, lam)` and `(T, lam₂)` be triangulated surfaces without
inner edges, glued by `G` into a glued space of triangles with its own charts, triangulated by
its own triangles (`hstd`).  Let `x` be an arc system of `lam` and `y` an arc
system of `lam₂` (the fan) such that every arc of `y` starts on the glued edge and ends
elsewhere, and the starts of the arcs of `y` are exactly the ends of the arcs of `x` on the
glued edge: `ends i` is the end of `x` at which the `i`-th arc of `y` starts (`hjoin`).  Let
`η`, `η'` be admissible heights of `x`, constant near the ends on the glued edge, which order
the ends on every other edge in the same way, and such that the constant heights of the fan
given by the heights of `η`, respectively `η'`, at the ends on the glued edge are admissible and
order the far ends of the fan on every edge in the same way.

Then there are two isotopic stated tangles `M`, `M'` of the glued surface such that the pairs
of stated tangles of the two pieces that glue to `M` are exactly the arc system `x` with the
heights `η` and the fan with the heights of `η`, with any states `t` at the glued ends, the
given states `σ` at the other ends of `x` and the given states `s` at the far ends of the fan;
likewise for `M'` and `η'`.

The tangle `M` consists of the vertical bands over the chains: an arc of `x` continued at each
of its ends on the glued edge by the arc of the fan that starts there
(`Skein.isTangleParam_gluedBands`); the straight path from `η` to `η'` is an isotopy. -/
theorem exists_isotopicB_isGluing_iff {S T : Type u} [TopologicalSpace S]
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
    {m n : ℕ} {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ} (hx : IsArcSystem lam f x)
    {g : Fin n → F₂} {y : Fin n → ℝ → Fin 3 → ℝ} (hy : IsArcSystem lam₂ g y)
    (ends : Fin n → Fin m × Bool) (hends : Function.Injective ends)
    (hrange : ∀ p, EndOn lam f x p G.edge₁ ↔ p ∈ Set.range ends)
    (hy₁ : ∀ i, ¬ EndOn lam₂ g y (i, true) G.edge₂)
    (hjoin : ∀ i, G.map₁ (lam.arcCurve (f (ends i).1) (x (ends i).1) (endParam (ends i).2)) =
      G.map₂ (lam₂.arcCurve (g i) (y i) 0))
    {η η' : Fin m → ℝ → ℝ} {r : ℝ} (hη : IsArcParam lam f x η r)
    (hη' : IsArcParam lam f x η' r)
    (hflat : ∀ i, ∃ δ > 0, ∀ τ, |τ - endParam (ends i).2| ≤ δ →
      η (ends i).1 τ = arcEndHeight η (ends i) ∧ η' (ends i).1 τ = arcEndHeight η' (ends i))
    (hζ : IsArcParam lam₂ g y (fun i _ => arcEndHeight η (ends i)) r)
    (hζ' : IsArcParam lam₂ g y (fun i _ => arcEndHeight η' (ends i)) r)
    (hord : ∀ (p q : Fin m × Bool) (e' : E), e' ≠ G.edge₁ → EndOn lam f x p e' →
      EndOn lam f x q e' →
      (arcEndHeight η p < arcEndHeight η q ↔ arcEndHeight η' p < arcEndHeight η' q))
    (hord₂ : ∀ (i i' : Fin n) (e₂ : E₂), EndOn lam₂ g y (i, true) e₂ →
      EndOn lam₂ g y (i', true) e₂ →
      (arcEndHeight η (ends i) < arcEndHeight η (ends i') ↔
        arcEndHeight η' (ends i) < arcEndHeight η' (ends i')))
    (σ : Fin m → Bool → ℤˣ) (s : Fin n → ℤˣ) :
    ∃ M M' : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization sideQ), M.IsotopicB M' ∧
      (∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S) (L₂ : StatedSurfaceTangle (𝓡∂ 2) T),
        StatedTangle.IsGluing G.map₁ G.map₂ M L₁ L₂ ↔ ∃ t : Fin n → ℤˣ,
          L₁ = arcSystemTangle hη (restate σ ends t) ∧
          L₂ = arcSystemTangle hζ fun i b => if b then s i else t i) ∧
      ∀ (L₁ : StatedSurfaceTangle (𝓡∂ 2) S) (L₂ : StatedSurfaceTangle (𝓡∂ 2) T),
        StatedTangle.IsGluing G.map₁ G.map₂ M' L₁ L₂ ↔ ∃ t : Fin n → ℤˣ,
          L₁ = arcSystemTangle hη' (restate σ ends t) ∧
          L₂ = arcSystemTangle hζ' fun i b => if b then s i else t i := by
  obtain ⟨ℓ, hℓ⟩ := exists_isChainLength hφ hstd hx hy hends hjoin
  have hr := hη.2.1
  -- the bands over the chains form a tangle at every time of the straight path of heights
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam (𝓡∂ 2)
      ((𝓡∂ 2).boundary (IdealRealization sideQ)) (fun i : Fin 0 => i.elim0)
      (gluedBands G f x g y ends ℓ (arcHeightPath η η' u) r) := by
    intro u hu
    have hcombo : ∀ {a b : ℝ}, 2 * r < |a| → 2 * r < |b| → (a < 0 ↔ b < 0) →
        2 * r < |(1 - u) * a + u * b| := by
      intro a b ha hb hab
      have h := two_mul_lt_abs_combo hu ha hb hab
      have e : (1 - u) * r + u * r = r := by ring
      rwa [e] at h
    refine isTangleParam_gluedBands hstd hside hside₂ hx hy hends hrange hy₁ hℓ
      (fun j => (contDiff_const.mul (hη.1 j)).add (contDiff_const.mul (hη'.1 j))) hr ?_ ?_ ?_
    · intro i
      obtain ⟨δ, hδ, h⟩ := hflat i
      refine ⟨δ, hδ, fun τ hτ => ?_⟩
      rw [arcEndHeight_arcHeightPath, ← (h τ hτ).1, ← (h τ hτ).2]
      rfl
    · intro p q e' he' hpq hp hq
      have e1 : arcEndHeight (arcHeightPath η η' u) p - arcEndHeight (arcHeightPath η η' u) q =
          (1 - u) * (arcEndHeight η p - arcEndHeight η q) +
            u * (arcEndHeight η' p - arcEndHeight η' q) := by
        rw [arcEndHeight_arcHeightPath, arcEndHeight_arcHeightPath]
        ring
      rw [e1]
      refine hcombo (hη.two_mul_lt_abs_arcEndHeight_sub hside hx hpq hp hq)
        (hη'.two_mul_lt_abs_arcEndHeight_sub hside hx hpq hp hq) ?_
      rw [sub_neg, sub_neg]
      exact hord p q e' he' hp hq
    · intro i i' e₂ hii h3 h4
      have hne : ((i, true) : Fin n × Bool) ≠ (i', true) := fun h => hii (Prod.mk.inj h).1
      have e1 : arcEndHeight (arcHeightPath η η' u) (ends i) -
          arcEndHeight (arcHeightPath η η' u) (ends i') =
          (1 - u) * (arcEndHeight η (ends i) - arcEndHeight η (ends i')) +
            u * (arcEndHeight η' (ends i) - arcEndHeight η' (ends i')) := by
        rw [arcEndHeight_arcHeightPath, arcEndHeight_arcHeightPath]
        ring
      rw [e1]
      refine hcombo (hζ.two_mul_lt_abs_arcEndHeight_sub hside₂ hy hne h3 h4)
        (hζ'.two_mul_lt_abs_arcEndHeight_sub hside₂ hy hne h3 h4) ?_
      rw [sub_neg, sub_neg]
      exact hord₂ i i' e₂ h3 h4
  have hT₀ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sideQ))
      (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ η r) := by
    simpa using hT 0 (by simp)
  have hT₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sideQ))
      (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ η' r) := by
    simpa using hT 1 (by simp)
  -- the heights along the chains are smooth
  have hsm : ∀ {η : Fin m → ℝ → ℝ}, (∀ j, ContDiff ℝ ∞ (η j)) →
      (∀ i, ∃ δ > 0, ∀ τ, |τ - endParam (ends i).2| ≤ δ →
        η (ends i).1 τ = arcEndHeight η (ends i)) →
      ∀ j, ContDiff ℝ ∞ (chainHeight ends η j) := by
    intro η hη hfl j
    refine contDiff_chainHeight (hη j) fun b hb => ?_
    obtain ⟨i, hi⟩ := hb
    obtain ⟨δ, hδ, h⟩ := hfl i
    rw [hi] at h
    exact ⟨δ, hδ, h⟩
  -- the bands and the ends of the two tangles
  have hset : ∀ (η : Fin m → ℝ → ℝ)
      (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sideQ))
        (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ η r)),
      (StatedTangle.ofParam h (chainState ends σ s)).1.1 =
        Prod.map G.map₁ id '' arcBandSet (arcBands lam f x η r) ∪
          Prod.map G.map₂ id ''
            arcBandSet (arcBands lam₂ g y (fun i _ => arcEndHeight η (ends i)) r) := by
    intro η h
    rw [← arcBandSet_gluedBands hends hℓ.pos hℓ.eq_zero hjoin η r]
    change bandSystemSet (fun i : Fin 0 => i.elim0) (gluedBands G f x g y ends ℓ η r) = _
    rw [bandSystemSet, bandSet_fin_zero, empty_union]
  refine ⟨StatedTangle.ofParam hT₀ (chainState ends σ s),
    StatedTangle.ofParam hT₁ (chainState ends σ s), ?_, fun L₁ L₂ => ?_, fun L₁ L₂ => ?_⟩
  · exact isotopicB_ofParam_gluedBands
      (hsm hη.1 fun i => (hflat i).imp fun δ h => ⟨h.1, fun τ hτ => (h.2 τ hτ).1⟩)
      (hsm hη'.1 fun i => (hflat i).imp fun δ h => ⟨h.1, fun τ hτ => (h.2 τ hτ).2⟩)
      hT hT₀ hT₁ _
  · exact isGluing_iff_of_bandSet_eq hside hside₂ hx hy hends hrange hy₁ hjoin hη hζ σ s _
      (hset η hT₀) (fun l => bandEnds_gluedBands hends hℓ.pos hℓ.eq_zero η hr σ s l) L₁ L₂
  · exact isGluing_iff_of_bandSet_eq hside hside₂ hx hy hends hrange hy₁ hjoin hη' hζ' σ s _
      (hset η' hT₁) (fun l => bandEnds_gluedBands hends hℓ.pos hℓ.eq_zero η' hr σ s l) L₁ L₂

end Skein
