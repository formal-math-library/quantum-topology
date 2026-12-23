/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Close
import Canon.FurtherTheorems.TangleMovie
import Canon.Models.FurtherTheorems.TangleMovie.BallMap
import Canon.Tangle.Basic.Sanity

/-!
# Tangles of a box as tangles in the ball

A tangle of a box with straight ends is taken into the unit ball by
`FurtherTheorems.TangleMovieBall.toBall`, with its end points on the great circle.

## Main definitions

* `FurtherTheorems.TangleMovieBall.ballMap T₀`: the diffeomorphism for the end points of `T₀`.
* `FurtherTheorems.TangleMovieBall.ballTangle`: the image of a tangle with the same end points.
-/

open Set KhovanovRozansky FurtherTheorems.TangleMovie FurtherTheorems.TangleCobordism OneCobordism
open scoped ContDiff

namespace FurtherTheorems.TangleMovieBall

variable {k l k' l' : ℕ} (T₀ : TangleB k l)

/-- The end points of a tangle: the starts and the ends of its arcs. -/
def endPoint : Fin k ⊕ Fin k → ℝ × ℝ × ℝ := Sum.elim (fun i => T₀.arc i 0) fun i => T₀.arc i 1

/-- The abscissae of the end points of a tangle at the height `z`. -/
noncomputable def abscissae (z : ℝ) : Finset ℝ :=
  (Finset.univ.filter fun e => (endPoint T₀ e).2.2 = z).image fun e => (endPoint T₀ e).1

/-- The diffeomorphism of space that takes the box of the tangle `T₀` into the unit ball, with only
the end points of `T₀` on the sphere. -/
noncomputable def ballMap : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ) × ℝ :=
  toBall (abscissae T₀ 0) (abscissae T₀ T₀.height) T₀.width_pos T₀.height_pos

variable {T₀}

theorem endPoint_mem (e : Fin k ⊕ Fin k) :
    endPoint T₀ e ∈ TangleB.endLines T₀.width T₀.height := by
  rcases e with i | i
  exacts [T₀.arc_zero_mem i, T₀.arc_one_mem i]

theorem endPoint_injective : Function.Injective (endPoint T₀) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rintro (i | i) (j | j) h
  · rw [(T₀.arc_injective i j 0 h0 0 h0 h).1]
  · exact absurd (T₀.arc_injective i j 0 h0 1 h1 h).2 (by norm_num)
  · exact absurd (T₀.arc_injective i j 1 h1 0 h0 h).2 (by norm_num)
  · rw [(T₀.arc_injective i j 1 h1 1 h1 h).1]

theorem unit_sq_iff {v : (ℝ × ℝ) × ℝ} :
    v ∈ interior unitBall ↔ v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1 := by
  have h : interior unitBall = {v : (ℝ × ℝ) × ℝ | v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 < 1} :=
    FlatStrip.interior_ball
  rw [h]
  rfl

theorem ballMap_mem {p : ℝ × ℝ × ℝ} (hp : p ∈ closure (TangleB.openBox T₀.width T₀.height)) :
    ballMap T₀ p ∈ unitBall ∧ (ballMap T₀ p ∉ interior unitBall ↔ ∃ e, p = endPoint T₀ e) := by
  rw [TangleB.BasicSanity.closure_openBox T₀.width_pos T₀.height_pos] at hp
  obtain ⟨h1, h2⟩ := toBall_sq_le (A := abscissae T₀ 0) (B := abscissae T₀ T₀.height)
    (hw := T₀.width_pos) (hh := T₀.height_pos) hp
  refine ⟨h1, ?_⟩
  have h3 : ∀ x z, x ∈ abscissae T₀ z ↔ ∃ e, (endPoint T₀ e).2.2 = z ∧ (endPoint T₀ e).1 = x := by
    simp [abscissae]
  rw [unit_sq_iff, not_lt]
  refine (h1.ge_iff_eq.trans h2).trans ?_
  rw [h3, h3]
  constructor
  · rintro ⟨hy, ⟨hz, e, he, hx⟩ | ⟨hz, e, he, hx⟩⟩ <;>
      exact ⟨e, Prod.ext hx.symm
        (Prod.ext (hy.trans (endPoint_mem e).2.2.1.symm) (hz.trans he.symm))⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨-, -, hy, hz | hz⟩ := endPoint_mem e
    exacts [⟨hy, Or.inl ⟨hz, e, hz, rfl⟩⟩, ⟨hy, Or.inr ⟨hz, e, hz, rfl⟩⟩]

/-! ### The one-manifold of a tangle -/

variable (k) in
/-- The end points at which arcs start are negative, the others positive. -/
def endSign : Fin k ⊕ Fin k → ℤˣ := Sum.elim (fun _ => -1) fun _ => 1

theorem isBalanced_endSign : IsBalanced (endSign k) := by
  refine Nat.card_congr ((Equiv.sumComm _ _).subtypeEquiv fun e => ?_)
  rcases e with i | i <;> simp [endSign, neg_units_ne_self, units_ne_neg_self]

variable (T₀) in
/-- The end points in the ball, on the great circle. -/
noncomputable def endEmbedding : Fin k ⊕ Fin k ↪ ℝ × ℝ where
  toFun e := (ballMap T₀ (endPoint T₀ e)).1
  inj' e e' h := endPoint_injective ((ballMap T₀).injective (Prod.ext h (by
    show -((endPoint T₀ e).2.1 / 4) = -((endPoint T₀ e').2.1 / 4)
    rw [(endPoint_mem e).2.2.1, (endPoint_mem e').2.2.1])))

theorem ballMap_endPoint (e : Fin k ⊕ Fin k) :
    ballMap T₀ (endPoint T₀ e) = (endEmbedding T₀ e, 0) := by
  refine Prod.ext rfl ?_
  show -((endPoint T₀ e).2.1 / 4) = 0
  rw [(endPoint_mem e).2.2.1]
  norm_num

/-- The starts of the arcs of a one-manifold with the end points of `T₀`, numbered. -/
def tailEquiv : Tail (OrientedZeroManifold.std 0) (zeroManifold (endSign k) isBalanced_endSign) ≃
    Fin k where
  toFun
    | .inl x => isEmptyElim x.1
    | .inr ⟨.inl i, _⟩ => i
    | .inr ⟨.inr i, h⟩ => absurd h (by simp [zeroManifold, endSign])
  invFun i := .inr ⟨.inl i, by simp [zeroManifold, endSign, neg_units_ne_self]⟩
  left_inv
    | .inl x => isEmptyElim x.1
    | .inr ⟨.inl i, _⟩ => rfl
    | .inr ⟨.inr i, h⟩ => absurd h (by simp [zeroManifold, endSign])
  right_inv _ := rfl

/-- The ends of the arcs of a one-manifold with the end points of `T₀`, numbered. -/
def headEquiv : Head (OrientedZeroManifold.std 0) (zeroManifold (endSign k) isBalanced_endSign) ≃
    Fin k where
  toFun
    | .inl x => isEmptyElim x.1
    | .inr ⟨.inr i, _⟩ => i
    | .inr ⟨.inl i, h⟩ => absurd h (by simp [zeroManifold, endSign, neg_units_ne_self])
  invFun i := .inr ⟨.inr i, by simp [zeroManifold, endSign]⟩
  left_inv
    | .inl x => isEmptyElim x.1
    | .inr ⟨.inr i, _⟩ => rfl
    | .inr ⟨.inl i, h⟩ => absurd h (by simp [zeroManifold, endSign, neg_units_ne_self])
  right_inv _ := rfl

/-- The one-manifold whose arc with the number `i` runs from the start with the number `a i` to the
end with the number `b i`, with `l'` circles. -/
def oneManifold (l' : ℕ) (a b : Fin k' ≃ Fin k) :
    OneManifold (Fin k ⊕ Fin k) (endSign k) isBalanced_endSign where
  arc := tailEquiv.trans ((a.symm.trans b).trans headEquiv.symm)
  circles := l'

/-- The one-manifold of a tangle is the disjoint union of the parameter spaces of its
components. -/
def spaceEquiv (l' : ℕ) (a b : Fin k' ≃ Fin k) : (oneManifold l' a b).space ≃
    (Fin k' × Icc (0 : ℝ) 1) ⊕ (Fin l' × AddCircle (1 : ℝ)) where
  toFun := Sum.map (fun x => (a.symm (tailEquiv x.1), x.2)) fun x => (x.1, x.2)
  invFun := Sum.map (fun x => ⟨tailEquiv.symm (a x.1), x.2⟩) fun x => ⟨x.1, x.2⟩
  left_inv := by rintro (⟨t, u⟩ | ⟨j, θ⟩) <;> simp
  right_inv := by rintro (⟨t, u⟩ | ⟨j, θ⟩) <;> simp

theorem continuous_spaceEquiv (l' : ℕ) (a b : Fin k' ≃ Fin k) : Continuous (spaceEquiv l' a b) :=
  ((continuous_sigma fun _ => by fun_prop).sumMap (continuous_sigma fun _ => by fun_prop) :
    Continuous (Sum.map (fun x : Σ _ : Tail _ _, unitInterval => (a.symm (tailEquiv x.1), x.2))
      fun x : Σ _ : Fin l', AddCircle (1 : ℝ) => (x.1, x.2)))

/-- The components of a tangle, parametrized by its one-manifold. -/
noncomputable def components (T : TangleB k' l') (a b : Fin k' ≃ Fin k) :
    (oneManifold l' a b).space → ℝ × ℝ × ℝ :=
  Sum.elim (fun p : Fin k' × Icc (0 : ℝ) 1 => T.arc p.1 p.2)
    (fun q : Fin l' × AddCircle (1 : ℝ) => (T.circle_periodic q.1).lift q.2) ∘ spaceEquiv l' a b

theorem isEmbedding_components (T : TangleB k' l') (a b : Fin k' ≃ Fin k) :
    Topology.IsEmbedding (components T a b) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  exact (TangleB.BasicSanity.isEmbedding_components k' l' T).1.comp
    ((continuous_spaceEquiv l' a b).isClosedEmbedding (spaceEquiv l' a b).injective).isEmbedding

theorem range_components (T : TangleB k' l') (a b : Fin k' ≃ Fin k) :
    range (components T a b) = T.carrier :=
  ((spaceEquiv l' a b).surjective.range_comp _).trans
    (TangleB.BasicSanity.isEmbedding_components k' l' T).2

/-! ### The image of a tangle -/

section Diffeomorphism

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {Ψ : E ≃ₜ E'}

/-- The derivative of the inverse of a diffeomorphism undoes that of the diffeomorphism. -/
theorem fderiv_symm_apply (h : ContDiff ℝ ∞ Ψ) (h' : ContDiff ℝ ∞ Ψ.symm) (p v : E) :
    fderiv ℝ Ψ.symm (Ψ p) (fderiv ℝ Ψ p v) = v := by
  have h1 := ((h'.differentiable (by simp) (Ψ p)).hasFDerivAt.comp p
    (h.differentiable (by simp) p).hasFDerivAt).fderiv
  rw [show Ψ.symm ∘ Ψ = id from funext Ψ.symm_apply_apply, fderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

theorem deriv_comp_eq (h : ContDiff ℝ ∞ Ψ) {γ : ℝ → E} {s : ℝ} (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => Ψ (γ s)) s = fderiv ℝ Ψ (γ s) (deriv γ s) :=
  ((h.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s hγ.hasDerivAt).deriv

theorem deriv_comp_ne_zero (h : ContDiff ℝ ∞ Ψ) (h' : ContDiff ℝ ∞ Ψ.symm) {γ : ℝ → E} {s : ℝ}
    (hγ : deriv γ s ≠ 0) : deriv (fun s => Ψ (γ s)) s ≠ 0 := by
  rw [deriv_comp_eq h (differentiableAt_of_deriv_ne_zero hγ)]
  intro h0
  have h1 := fderiv_symm_apply h h' (γ s) (deriv γ s)
  rw [h0, map_zero] at h1
  exact hγ h1.symm

end Diffeomorphism

theorem hasRays {T : TangleB k' l'} (hT : HasStraightEnds T) : HasRays T := by
  obtain ⟨δ, hδ, h⟩ := hT
  refine ⟨fun i d hd => ?_, fun i d hd => ?_⟩
  · rw [(h i (-d)).1 (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [TangleMovie.inward, rayPoint, TangleCobordism.inward, mul_comm d, sub_eq_add_neg]
  · rw [(h i (1 + d)).2 (by linarith)]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [TangleMovie.inward, rayPoint, TangleCobordism.inward, mul_comm d, sub_eq_add_neg]

theorem endPoint_mem_closure (e : Fin k ⊕ Fin k) :
    endPoint T₀ e ∈ closure (TangleB.openBox T₀.width T₀.height) :=
  frontier_subset_closure (TangleB.BasicSanity.endLines_subset_frontier T₀.width_pos T₀.height_pos
    (endPoint_mem e))

theorem endPoint_notMem (e : Fin k ⊕ Fin k) :
    endPoint T₀ e ∉ TangleB.openBox T₀.width T₀.height := fun h =>
  (TangleB.BasicSanity.endLines_subset_frontier T₀.width_pos T₀.height_pos (endPoint_mem e)).2
    ((TangleB.BasicSanity.isOpen_openBox _ _).interior_eq.ge h)

theorem components_boundary {T : TangleB k' l'} {a b : Fin k' ≃ Fin k} (he : EndsAgree T₀ T a b)
    (e : Fin k ⊕ Fin k) :
    components T a b ((oneManifold l' a b).boundary (.inr e)) = endPoint T₀ e := by
  rcases e with i | i
  · have h : (zeroManifold (endSign k) isBalanced_endSign).isPlus (.inl i) = false := by
      simp [zeroManifold, endSign, neg_units_ne_self]
    rw [FlatStrip.boundary_inr_of_not_isPlus _ h]
    exact (he.start (a.symm i)).trans (by rw [a.apply_symm_apply]; rfl)
  · have h : (zeroManifold (endSign k) isBalanced_endSign).isPlus (.inr i) = true := by
      simp [zeroManifold, endSign]
    rw [FlatStrip.boundary_inr_of_isPlus _ h]
    have h1 : a.symm (tailEquiv ((oneManifold l' a b).arc.symm (.inr ⟨.inr i, h⟩))) = b.symm i := by
      simp [oneManifold, headEquiv]
    refine (congrArg (fun j => T.arc j 1) h1).trans ((he.stop (b.symm i)).trans ?_)
    rw [b.apply_symm_apply]
    rfl

/-- The image in the ball of a tangle with straight ends, whose end points are those of `T₀`. -/
noncomputable def ballTangle {T : TangleB k' l'} {a b : Fin k' ≃ Fin k} (hT : HasStraightEnds T)
    (he : EndsAgree T₀ T a b) (hw : T.width = T₀.width) :
    BallTangle (endEmbedding T₀) (endSign k) isBalanced_endSign where
  onCircle e := by
    obtain ⟨h1, h2⟩ := ballMap_mem (endPoint_mem_closure (T₀ := T₀) e)
    have h3 := h2.2 ⟨e, rfl⟩
    have h4 : (ballMap T₀ (endPoint T₀ e)).1.1 ^ 2 + (ballMap T₀ (endPoint T₀ e)).1.2 ^ 2 +
      (ballMap T₀ (endPoint T₀ e)).2 ^ 2 ≤ 1 := h1
    rw [unit_sq_iff, not_lt] at h3
    rw [ballMap_endPoint] at h3 h4
    simp only at h3 h4
    linarith
  N := oneManifold l' a b
  emb x := ballMap T₀ (components T a b x)
  isEmbedding := (ballMap T₀).isEmbedding.comp (isEmbedding_components T a b)
  boundary e := (congrArg (ballMap T₀) (components_boundary he e)).trans (ballMap_endPoint e)
  interior x hx := by
    have h1 : components T a b x ∈ closure (TangleB.openBox T₀.width T₀.height) := by
      rw [TangleB.BasicSanity.closure_openBox T₀.width_pos T₀.height_pos, ← hw, ← he.height]
      exact TangleB.BasicSanity.carrier_subset_closedBox k' l' T
        (range_components T a b ▸ mem_range_self x)
    rw [← unit_sq_iff]
    by_contra h
    obtain ⟨e, h2⟩ := (ballMap_mem h1).2.1 h
    exact hx ⟨.inr e, (isEmbedding_components T a b).injective
      ((components_boundary he e).trans h2.symm)⟩
  regular := by
    refine ⟨fun t => ⟨fun s => ballMap T₀ (T.arc (a.symm (tailEquiv t)) s), ?_, fun u => ?_,
      fun u => rfl⟩, fun j => ⟨fun s => ballMap T₀ (T.circle j s), ?_, fun u => ?_, fun u => rfl⟩⟩
    · exact (contDiff_toBall.comp (T.arc_contDiff _)).of_le (by simp)
    · exact deriv_comp_ne_zero contDiff_toBall contDiff_toBall_symm ((hasRays hT).deriv_ne_zero _ u)
    · exact (contDiff_toBall.comp (T.circle_contDiff _)).of_le (by simp)
    · exact deriv_comp_ne_zero contDiff_toBall contDiff_toBall_symm (T.circle_deriv_ne_zero j u)

end FurtherTheorems.TangleMovieBall
