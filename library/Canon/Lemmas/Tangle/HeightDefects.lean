/-
Generic heights of a family of tangles: the degenerate points of the height of the projection,
the nodes at one height, and the Morse position of a member of the family.
-/
import Canon.Lemmas.Tangle.HeightJets
import Canon.Lemmas.Tangle.DefectJets

/-!
# Generic heights of a family of tangles

The projection of a tangle to the `(x, z)`-plane is read with `z` as a height.  A *critical
point* is a point of the tangle at which the projected velocity is horizontal, and the *nodes*
of the projection are the critical points and the double points (`TangleB.IsNodeOver`).  The
projection is in *Morse position* (`TangleB.IsMorseAt`) when it is generic, the second derivative
of the height does not vanish at the critical points, no branch of a double point is critical
and different nodes lie at different heights.

Along a family of tangles Morse position fails at some times.  This file translates the generic
properties of the jets of `Canon.Lemmas.Tangle.HeightJets` into properties of the family at a
time `u` (`TangleB.HasGenericHeights`):

* the degenerate points of the height (`TangleB.IsHeightDefectOver`: a critical point with
  vanishing second derivative of the height, a double point with a critical branch, a cusp, a
  tangency, a triple point) are as simple as possible and are nondegenerate zeros of their maps;
* two nodes at one height are a nondegenerate zero of their map, no node lies at the height of a
  degenerate point over another point of the plane, and no three nodes lie at one height.

## Main definitions and results

* `TangleB.flatCritMap`, `TangleB.crossCritMap`, `TangleB.critLevelCritMap`,
  `TangleB.crossLevelCritMap`, `TangleB.crossLevelCrossMap`: the maps whose zeros are the
  degenerate points of the height and the pairs of nodes at one height.
* `TangleB.HasGenericHeights`: the generic properties of the heights at a time.
* `TangleB.hasGenericHeights_of_heightJetsOn`: generic jets of the heights give them.
* `TangleB.IsMorseAt`, `TangleB.IsMorseAt.congr`, `TangleB.IsMorseAt.hasGenericHeights`: Morse
  position, which depends only on the member of the family, and implies the generic properties.
-/

open Set Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### The maps of the events of the height -/

/-- The map whose zeros are the critical points of the height of a moving plane curve at which
the second derivative of the height vanishes: at the time `x.1` and the parameter `x.2` it
records the first two derivatives of the height. -/
noncomputable def flatCritMap (γ : ℝ → ℝ → ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((deriv (γ x.1) x.2).2, (iteratedDeriv 2 (γ x.1) x.2).2)

/-- The map whose zeros are the double points of two moving plane curves at which the first
curve has a critical point of the height. -/
noncomputable def crossCritMap (γ₁ γ₂ : ℝ → ℝ → ℝ × ℝ) (x : ℝ × ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2, (deriv (γ₁ x.1) x.2.1).2)

/-- The map whose zeros are the pairs of critical points of the height of two moving plane
curves at one height. -/
noncomputable def critLevelCritMap (γ₁ γ₂ : ℝ → ℝ → ℝ × ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((deriv (γ₁ x.1) x.2.1).2, (deriv (γ₂ x.1) x.2.2).2, (γ₁ x.1 x.2.1).2 - (γ₂ x.1 x.2.2).2)

/-- The map whose zeros are the double points of the first two of three moving plane curves
that lie at the height of a critical point of the third. -/
noncomputable def crossLevelCritMap (γ₁ γ₂ γ₃ : ℝ → ℝ → ℝ × ℝ) (x : ℝ × ℝ × ℝ × ℝ) :
    (ℝ × ℝ) × ℝ × ℝ :=
  (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1, (deriv (γ₃ x.1) x.2.2.2).2,
    (γ₁ x.1 x.2.1).2 - (γ₃ x.1 x.2.2.2).2)

/-- The map whose zeros are the pairs of a double point of the first two and a double point of
the last two of four moving plane curves at one height. -/
noncomputable def crossLevelCrossMap (γ₁ γ₂ γ₃ γ₄ : ℝ → ℝ → ℝ × ℝ) (x : ℝ × ℝ × ℝ × ℝ × ℝ) :
    (ℝ × ℝ) × (ℝ × ℝ) × ℝ :=
  (γ₁ x.1 x.2.1 - γ₂ x.1 x.2.2.1, γ₃ x.1 x.2.2.2.1 - γ₄ x.1 x.2.2.2.2,
    (γ₁ x.1 x.2.1).2 - (γ₃ x.1 x.2.2.2.1).2)

/-- The linear map `(u, a, b, d, e) ↦ (u, ![a, b, d, e])` from a time and four parameters to a
time and a quadruple of parameters. -/
noncomputable def timeParamsFour : ℝ × ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × (Fin 4 → ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ × ℝ)).prod
    (ContinuousLinearMap.pi ![(ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)),
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))),
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ)))),
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ × ℝ))))])

/-- The value of `timeParamsFour`. -/
theorem timeParamsFour_apply (z : ℝ × ℝ × ℝ × ℝ × ℝ) :
    timeParamsFour z = (z.1, ![z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2]) := by
  refine Prod.ext rfl (funext fun l => ?_)
  fin_cases l <;> rfl

/-- The map `timeParamsFour` is injective. -/
theorem injective_timeParamsFour : Function.Injective timeParamsFour := by
  intro z z' h
  rw [timeParamsFour_apply, timeParamsFour_apply] at h
  have h1 : z.1 = z'.1 := (Prod.mk.inj h).1
  have h2 : ![z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2] = ![z'.2.1, z'.2.2.1, z'.2.2.2.1, z'.2.2.2.2] :=
    (Prod.mk.inj h).2
  exact Prod.ext h1 (Prod.ext (congrFun h2 0) (Prod.ext (congrFun h2 1)
    (Prod.ext (congrFun h2 2) (congrFun h2 3))))

/-! ### The jets of the projected curves of a family of tangles -/

/-- The height of the image in the Euclidean plane of a vector of the plane is its second
coordinate. -/
theorem hgtL_planeEquiv (v : ℝ × ℝ) : hgtL (planeEquiv v) = v.2 := by
  rw [hgtL_apply, planeEquiv_apply_one]

variable (G : ℝ → TangleB a c) {n : ℕ}

/-- The entry of order `0` of the jets of the projected curves of a family of tangles. -/
theorem jets_planeEquiv_zero (κ : Fin n → Fin a ⊕ Fin c) (x : ℝ × (Fin n → ℝ)) (l : Fin n) :
    Reidemeister.Smooth.jets (fun v k t => planeEquiv (projCurve G k v t)) κ x l 0 =
      planeEquiv (projCurve G (κ l) x.1 (x.2 l)) :=
  jets_apply_zero _ _ _ _

/-- The entry of order `1` of the jets of the projected curves of a family of tangles. -/
theorem jets_planeEquiv_one (κ : Fin n → Fin a ⊕ Fin c) (x : ℝ × (Fin n → ℝ)) (l : Fin n) :
    Reidemeister.Smooth.jets (fun v k t => planeEquiv (projCurve G k v t)) κ x l 1 =
      planeEquiv (deriv (projCurve G (κ l) x.1) (x.2 l)) := by
  rw [jets_apply_one]
  exact deriv_equiv_comp planeEquiv _ _

/-- The entry of order `2` of the jets of the projected curves of a family of tangles. -/
theorem jets_planeEquiv_two (κ : Fin n → Fin a ⊕ Fin c) (x : ℝ × (Fin n → ℝ)) (l : Fin n) :
    Reidemeister.Smooth.jets (fun v k t => planeEquiv (projCurve G k v t)) κ x l 2 =
      planeEquiv (iteratedDeriv 2 (projCurve G (κ l) x.1) (x.2 l)) := by
  have h : Reidemeister.Smooth.jets (fun v k t => planeEquiv (projCurve G k v t)) κ x l 2 =
      iteratedDeriv 2 (fun t => planeEquiv (projCurve G (κ l) x.1 t)) (x.2 l) := rfl
  rw [h, iteratedDeriv_equiv_comp]


/-! ### Nodes and degenerate points of the height -/

/-- At the time `u` a critical point of the height of the projection of the family `G` lies over
the point `x` of the plane: the projected velocity at a parameter point over `x` is
horizontal. -/
def IsCritOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ k t, t ∈ familyDomain k ∧ projCurve G k u t = x ∧ (deriv (projCurve G k u) t).2 = 0

/-- At the time `u` the point `x` of the plane is a double point of the projection of the family
`G`: two distinct points of the tangle lie over `x`. -/
def IsCrossingOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ k₁ t₁ k₂ t₂, t₁ ∈ familyDomain k₁ ∧ t₂ ∈ familyDomain k₂ ∧
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ ∧ projCurve G k₁ u t₁ = x ∧
    projCurve G k₂ u t₂ = x

/-- At the time `u` the point `x` of the plane is a node of the projection of the family `G`: a
critical point of the height or a double point lies over it. -/
def IsNodeOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  IsCritOver G u x ∨ IsCrossingOver G u x

/-- At the time `u` a critical point of the height at which the second derivative of the height
vanishes lies over the point `x` of the plane. -/
def IsFlatCritOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ k t, t ∈ familyDomain k ∧ projCurve G k u t = x ∧ (deriv (projCurve G k u) t).2 = 0 ∧
    (iteratedDeriv 2 (projCurve G k u) t).2 = 0

/-- At the time `u` the point `x` of the plane is a double point of the projection one of whose
branches has a critical point of the height there. -/
def IsCrossCritOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  ∃ k₁ t₁ k₂ t₂, t₁ ∈ familyDomain k₁ ∧ t₂ ∈ familyDomain k₂ ∧
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ ∧ projCurve G k₁ u t₁ = x ∧
    projCurve G k₂ u t₂ = x ∧ (deriv (projCurve G k₁ u) t₁).2 = 0

/-- At the time `u` a degenerate point of the height lies over the point `x` of the plane: a
critical point with vanishing second derivative of the height, a double point with a critical
branch, or a defect of the projection (a cusp, a tangency or a triple point). -/
def IsHeightDefectOver (G : ℝ → TangleB a c) (u : ℝ) (x : ℝ × ℝ) : Prop :=
  IsFlatCritOver G u x ∨ IsCrossCritOver G u x ∨ IsDefectOver G u x

/-- The parameter point `p` lies in the parameter set of its component and is a singular point
of the projection of `G u` or a critical point of the height. -/
def IsNodeParam (G : ℝ → TangleB a c) (u : ℝ) (p : (Fin a ⊕ Fin c) × ℝ) : Prop :=
  p.2 ∈ familyDomain p.1 ∧
    (IsSingularPoint G u p.1 p.2 ∨ (deriv (projCurve G p.1 u) p.2).2 = 0)

variable {G} {u : ℝ}

/-- A critical point of the height in the parameter set is a node parameter. -/
theorem isNodeParam_of_crit {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain k)
    (h0 : (deriv (projCurve G k u) t).2 = 0) : IsNodeParam G u (k, t) :=
  ⟨ht, Or.inr h0⟩

/-- A parameter point of the domain at which the projected velocity vanishes is a node
parameter. -/
theorem isNodeParam_of_deriv_eq_zero {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain k)
    (h0 : deriv (projCurve G k u) t = 0) : IsNodeParam G u (k, t) :=
  ⟨ht, Or.inl (Or.inl h0)⟩

/-- A parameter point of the domain over whose point of the plane another point of the tangle
lies is a node parameter. -/
theorem isNodeParam_of_projCurve_eq {k k' : Fin a ⊕ Fin c} {t t' : ℝ}
    (ht : t ∈ familyDomain k) (ht' : t' ∈ familyDomain k')
    (hne : familyCurve G k u t ≠ familyCurve G k' u t')
    (hp : projCurve G k u t = projCurve G k' u t') : IsNodeParam G u (k, t) :=
  ⟨ht, Or.inl (Or.inr ⟨k', t', ht', hne.symm, hp.symm⟩)⟩

/-- A predicate on families of parameter points that holds at the time `u` for the families of
node parameters giving pairwise different points of the tangle `G u` admits these points. -/
theorem admitsPts_isNodeParam {P : ∀ k : ℕ, (Fin k → Fin a ⊕ Fin c) → ℝ × (Fin k → ℝ) → Prop}
    (hP : ∀ (n : ℕ) (κ : Fin n → Fin a ⊕ Fin c) (τ : Fin n → ℝ),
      (∀ l, τ l ∈ familyDomain (κ l)) →
      (∀ l l', l ≠ l' → familyCurve G (κ l) u (τ l) ≠ familyCurve G (κ l') u (τ l')) →
      (∀ l, IsSingularPoint G u (κ l) (τ l) ∨ (deriv (projCurve G (κ l) u) (τ l)).2 = 0) →
      P n κ (u, τ)) :
    AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u) := by
  intro k A hA hs
  refine hP k _ _ (fun l => (hA l).1) (fun l l' hne => ?_) (fun l => (hA l).2)
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact hs l l' hl
  · exact fun heq => hs l' l hl heq.symm

/-- The parameters of a pair of parameter points. -/
theorem snd_vec2 {α β : Type*} (p q : α × β) : (fun l => (![p, q] l).2) = ![p.2, q.2] := by
  funext l
  fin_cases l <;> rfl

/-- The parameters of a triple of parameter points. -/
theorem snd_vec3 {α β : Type*} (p q r : α × β) :
    (fun l => (![p, q, r] l).2) = ![p.2, q.2, r.2] := by
  funext l
  fin_cases l <;> rfl

/-- The parameters of a quadruple of parameter points. -/
theorem snd_vec4 {α β : Type*} (p q r s : α × β) :
    (fun l => (![p, q, r, s] l).2) = ![p.2, q.2, r.2, s.2] := by
  funext l
  fin_cases l <;> rfl

section Nondegenerate

variable {P : ∀ k : ℕ, (Fin k → Fin a ⊕ Fin c) → ℝ × (Fin k → ℝ) → Prop}

/-- **Flat critical points are nondegenerate.**  In a family whose heights are generic at the
node parameters, a critical point of the height with vanishing second derivative of the height
is a nondegenerate zero of `TangleB.flatCritMap`. -/
theorem injective_fderiv_flatCritMap (hG : IsSmoothFamily G)
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {p : (Fin a ⊕ Fin c) × ℝ}
    (hp : IsNodeParam G u p) (h1 : (deriv (projCurve G p.1 u) p.2).2 = 0)
    (h2 : (iteratedDeriv 2 (projCurve G p.1 u) p.2).2 = 0) :
    Function.Injective (fderiv ℝ (flatCritMap (projCurve G p.1)) (u, p.2)) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => planeEquiv (projCurve G i q.1 q.2) := fun i =>
    planeEquiv.contDiff.comp (hG.contDiff_projCurve i)
  have hinj := hgen.flatCrit (fun _ => p.1) (u, fun _ => p.2) (hA.one hp)
    (by simp [flatCritSys, jetCoord_apply, jets_planeEquiv_one, jets_planeEquiv_two,
      hgtL_planeEquiv, h1, h2])
  refine injective_fderiv_of_forall_eq
    (g := fun x => flatCritSys (Reidemeister.Smooth.jets
      (fun v k t => planeEquiv (projCurve G k v t)) (fun _ => p.1) x))
    (ContinuousLinearMap.id ℝ _) timeParamsOne Function.injective_id injective_timeParamsOne
    (u, p.2) ?_ ?_ ?_
  · exact (flatCritSys.contDiff.comp (contDiff_jets hc _)).differentiable (by simp) _
  · intro z
    rw [timeParamsOne_apply]
    simp [flatCritMap, flatCritSys, jetCoord_apply, jets_planeEquiv_one, jets_planeEquiv_two,
      hgtL_planeEquiv]
  · rw [timeParamsOne_apply]
    exact hinj

/-- The linear isomorphism between the Euclidean plane with a factor and the plane with the
same factor. -/
noncomputable def planeProd (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    EuclideanSpace ℝ (Fin 2) × Y →L[ℝ] (ℝ × ℝ) × Y :=
  ((planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)

/-- The value of `planeProd`. -/
theorem planeProd_apply (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : EuclideanSpace ℝ (Fin 2) × Y) : planeProd Y z = (planeEquiv.symm z.1, z.2) := rfl

/-- The map `planeProd` is injective. -/
theorem injective_planeProd (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Function.Injective (planeProd Y) := by
  intro z z' h
  rw [planeProd_apply, planeProd_apply] at h
  exact Prod.ext (planeEquiv.symm.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- **Double points with a critical branch are nondegenerate.**  In a family whose heights are
generic at the node parameters, two node parameters giving different points of the tangle over
one point of the plane, the first a critical point of the height, form a nondegenerate zero of
`TangleB.crossCritMap`. -/
theorem injective_fderiv_crossCritMap (hG : IsSmoothFamily G)
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {p q : (Fin a ⊕ Fin c) × ℝ}
    (hp : IsNodeParam G u p) (hq : IsNodeParam G u q) (hpq : ¬ SameTanglePoint G u p q)
    (heq : projCurve G p.1 u p.2 = projCurve G q.1 u q.2)
    (h1 : (deriv (projCurve G p.1 u) p.2).2 = 0) :
    Function.Injective
      (fderiv ℝ (crossCritMap (projCurve G p.1) (projCurve G q.1)) (u, p.2, q.2)) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => planeEquiv (projCurve G i q.1 q.2) := fun i =>
    planeEquiv.contDiff.comp (hG.contDiff_projCurve i)
  have hinj := hgen.crossCrit (fun l => (![p, q] l).1) (u, fun l => (![p, q] l).2)
    (hA 2 ![p, q] (by simp [Fin.forall_fin_succ, hp, hq])
      (by simp [separatedPts_cons, separatedPts_empty, hpq]))
    (by simp [crossCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
      hgtL_planeEquiv, h1, heq])
  rw [snd_vec2] at hinj
  refine injective_fderiv_of_forall_eq
    (g := fun x => crossCritSys (Reidemeister.Smooth.jets
      (fun v k t => planeEquiv (projCurve G k v t)) (fun l => (![p, q] l).1) x))
    (planeProd ℝ) timeParamsTwo (injective_planeProd ℝ) injective_timeParamsTwo
    (u, p.2, q.2) ?_ ?_ ?_
  · exact (crossCritSys.contDiff.comp (contDiff_jets hc _)).differentiable (by simp) _
  · intro z
    rw [timeParamsTwo_apply]
    simp [planeProd_apply, crossCritMap, crossCritSys, jetCoord_apply, jets_planeEquiv_zero,
      jets_planeEquiv_one, hgtL_planeEquiv]
  · rw [timeParamsTwo_apply]
    exact hinj

/-- **Two critical points at one height are nondegenerate.**  In a family whose heights are
generic at the node parameters, two critical points of the height giving different points of the
tangle at one height form a nondegenerate zero of `TangleB.critLevelCritMap`. -/
theorem injective_fderiv_critLevelCritMap (hG : IsSmoothFamily G)
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {p q : (Fin a ⊕ Fin c) × ℝ}
    (hp : IsNodeParam G u p) (hq : IsNodeParam G u q) (hpq : ¬ SameTanglePoint G u p q)
    (h1 : (deriv (projCurve G p.1 u) p.2).2 = 0) (h2 : (deriv (projCurve G q.1 u) q.2).2 = 0)
    (hz : (projCurve G p.1 u p.2).2 = (projCurve G q.1 u q.2).2) :
    Function.Injective
      (fderiv ℝ (critLevelCritMap (projCurve G p.1) (projCurve G q.1)) (u, p.2, q.2)) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => planeEquiv (projCurve G i q.1 q.2) := fun i =>
    planeEquiv.contDiff.comp (hG.contDiff_projCurve i)
  have hinj := hgen.critLevelCrit (fun l => (![p, q] l).1) (u, fun l => (![p, q] l).2)
    (hA 2 ![p, q] (by simp [Fin.forall_fin_succ, hp, hq])
      (by simp [separatedPts_cons, separatedPts_empty, hpq]))
    (by simp [critLevelCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
      hgtL_planeEquiv, h1, h2, hz])
  rw [snd_vec2] at hinj
  refine injective_fderiv_of_forall_eq
    (g := fun x => critLevelCritSys (Reidemeister.Smooth.jets
      (fun v k t => planeEquiv (projCurve G k v t)) (fun l => (![p, q] l).1) x))
    (ContinuousLinearMap.id ℝ _) timeParamsTwo Function.injective_id injective_timeParamsTwo
    (u, p.2, q.2) ?_ ?_ ?_
  · exact (critLevelCritSys.contDiff.comp (contDiff_jets hc _)).differentiable (by simp) _
  · intro z
    rw [timeParamsTwo_apply]
    simp [critLevelCritMap, critLevelCritSys, jetCoord_apply, jets_planeEquiv_zero,
      jets_planeEquiv_one, hgtL_planeEquiv]
  · rw [timeParamsTwo_apply]
    exact hinj

/-- **A double point and a critical point at one height are nondegenerate.**  In a family whose
heights are generic at the node parameters, three node parameters giving pairwise different
points of the tangle, the first two over one point of the plane and the third a critical point
of the height at the height of that point, form a nondegenerate zero of
`TangleB.crossLevelCritMap`. -/
theorem injective_fderiv_crossLevelCritMap (hG : IsSmoothFamily G)
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u))
    {p q r : (Fin a ⊕ Fin c) × ℝ} (hp : IsNodeParam G u p) (hq : IsNodeParam G u q)
    (hr : IsNodeParam G u r) (hpq : ¬ SameTanglePoint G u p q)
    (hpr : ¬ SameTanglePoint G u p r) (hqr : ¬ SameTanglePoint G u q r)
    (heq : projCurve G p.1 u p.2 = projCurve G q.1 u q.2)
    (h1 : (deriv (projCurve G r.1 u) r.2).2 = 0)
    (hz : (projCurve G p.1 u p.2).2 = (projCurve G r.1 u r.2).2) :
    Function.Injective
      (fderiv ℝ (crossLevelCritMap (projCurve G p.1) (projCurve G q.1) (projCurve G r.1))
        (u, p.2, q.2, r.2)) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => planeEquiv (projCurve G i q.1 q.2) := fun i =>
    planeEquiv.contDiff.comp (hG.contDiff_projCurve i)
  have hinj := hgen.crossLevelCrit (fun l => (![p, q, r] l).1) (u, fun l => (![p, q, r] l).2)
    (hA 3 ![p, q, r] (by simp [Fin.forall_fin_succ, hp, hq, hr])
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hpq, hpr, hqr]))
    (by simp [crossLevelCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
      hgtL_planeEquiv, h1, heq, ← hz])
  rw [snd_vec3] at hinj
  refine injective_fderiv_of_forall_eq
    (g := fun x => crossLevelCritSys (Reidemeister.Smooth.jets
      (fun v k t => planeEquiv (projCurve G k v t)) (fun l => (![p, q, r] l).1) x))
    (planeProd (ℝ × ℝ)) timeParamsThree (injective_planeProd _) injective_timeParamsThree
    (u, p.2, q.2, r.2) ?_ ?_ ?_
  · exact (crossLevelCritSys.contDiff.comp (contDiff_jets hc _)).differentiable (by simp) _
  · intro z
    rw [timeParamsThree_apply]
    simp [planeProd_apply, crossLevelCritMap, crossLevelCritSys, jetCoord_apply,
      jets_planeEquiv_zero, jets_planeEquiv_one, hgtL_planeEquiv]
  · rw [timeParamsThree_apply]
    exact hinj

/-- The linear isomorphism between two Euclidean planes with a factor and two planes with the
same factor. -/
noncomputable def planeProd₂ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × Y →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) × Y :=
  ((planeEquiv.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod ((planeProd Y).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The value of `planeProd₂`. -/
theorem planeProd₂_apply (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) × Y) :
    planeProd₂ Y z = (planeEquiv.symm z.1, planeEquiv.symm z.2.1, z.2.2) := rfl

/-- The map `planeProd₂` is injective. -/
theorem injective_planeProd₂ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    Function.Injective (planeProd₂ Y) := by
  intro z z' h
  rw [planeProd₂_apply, planeProd₂_apply] at h
  have h2 := (Prod.mk.inj h).2
  exact Prod.ext (planeEquiv.symm.injective (Prod.mk.inj h).1)
    (Prod.ext (planeEquiv.symm.injective (Prod.mk.inj h2).1) (Prod.mk.inj h2).2)

/-- **Two double points at one height are nondegenerate.**  In a family whose heights are
generic at the node parameters, four node parameters giving pairwise different points of the
tangle, the first two over one point of the plane and the last two over a point of the same
height, form a nondegenerate zero of `TangleB.crossLevelCrossMap`. -/
theorem injective_fderiv_crossLevelCrossMap (hG : IsSmoothFamily G)
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u))
    {p q r s : (Fin a ⊕ Fin c) × ℝ} (hp : IsNodeParam G u p) (hq : IsNodeParam G u q)
    (hr : IsNodeParam G u r) (hs : IsNodeParam G u s) (hpq : ¬ SameTanglePoint G u p q)
    (hpr : ¬ SameTanglePoint G u p r) (hps : ¬ SameTanglePoint G u p s)
    (hqr : ¬ SameTanglePoint G u q r) (hqs : ¬ SameTanglePoint G u q s)
    (hrs : ¬ SameTanglePoint G u r s)
    (heq : projCurve G p.1 u p.2 = projCurve G q.1 u q.2)
    (heq' : projCurve G r.1 u r.2 = projCurve G s.1 u s.2)
    (hz : (projCurve G p.1 u p.2).2 = (projCurve G r.1 u r.2).2) :
    Function.Injective
      (fderiv ℝ (crossLevelCrossMap (projCurve G p.1) (projCurve G q.1) (projCurve G r.1)
        (projCurve G s.1)) (u, p.2, q.2, r.2, s.2)) := by
  have hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => planeEquiv (projCurve G i q.1 q.2) := fun i =>
    planeEquiv.contDiff.comp (hG.contDiff_projCurve i)
  have hinj := hgen.crossLevelCross (fun l => (![p, q, r, s] l).1)
    (u, fun l => (![p, q, r, s] l).2)
    (hA 4 ![p, q, r, s] (by simp [Fin.forall_fin_succ, hp, hq, hr, hs])
      (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, hpq, hpr, hps,
        hqr, hqs, hrs]))
    (by simp [crossLevelCrossSys, jetCoord_apply, jets_planeEquiv_zero, hgtL_planeEquiv, ← heq,
      ← heq', ← hz])
  rw [snd_vec4] at hinj
  refine injective_fderiv_of_forall_eq
    (g := fun x => crossLevelCrossSys (Reidemeister.Smooth.jets
      (fun v k t => planeEquiv (projCurve G k v t)) (fun l => (![p, q, r, s] l).1) x))
    (planeProd₂ ℝ) timeParamsFour (injective_planeProd₂ ℝ) injective_timeParamsFour
    (u, p.2, q.2, r.2, s.2) ?_ ?_ ?_
  · exact (crossLevelCrossSys.contDiff.comp (contDiff_jets hc _)).differentiable (by simp) _
  · intro z
    rw [timeParamsFour_apply]
    simp [planeProd₂_apply, crossLevelCrossMap, crossLevelCrossSys, jetCoord_apply,
      jets_planeEquiv_zero, hgtL_planeEquiv]
  · rw [timeParamsFour_apply]
    exact hinj

end Nondegenerate


section Never

variable {P : ∀ k : ℕ, (Fin k → Fin a ⊕ Fin c) → ℝ × (Fin k → ℝ) → Prop}

/-- Parameter points over different points of the plane give different points of the tangle. -/
theorem familyCurve_ne_of_projCurve_ne {k k' : Fin a ⊕ Fin c} {t t' : ℝ} {x y : ℝ × ℝ}
    (hx : projCurve G k u t = x) (hy : projCurve G k' u t' = y) (hxy : x ≠ y) :
    familyCurve G k u t ≠ familyCurve G k' u t' := fun h =>
  hxy (by rw [← hx, ← hy]; exact congrArg proj h)

/-- **The critical branch of a double point is not flat.**  In a family whose heights are
generic at the node parameters, the second derivative of the height does not vanish at a
critical point of the height over which a second point of the tangle lies. -/
theorem iteratedDeriv_snd_ne_zero_of_crossCrit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {p q : (Fin a ⊕ Fin c) × ℝ}
    (hp : IsNodeParam G u p) (hq : IsNodeParam G u q) (hpq : ¬ SameTanglePoint G u p q)
    (heq : projCurve G p.1 u p.2 = projCurve G q.1 u q.2)
    (h1 : (deriv (projCurve G p.1 u) p.2).2 = 0) :
    (iteratedDeriv 2 (projCurve G p.1 u) p.2).2 ≠ 0 := by
  intro h2
  exact hgen.crossFlatCrit (fun l => (![p, q] l).1) (u, fun l => (![p, q] l).2)
    (hA 2 ![p, q] (by simp [Fin.forall_fin_succ, hp, hq])
      (by simp [separatedPts_cons, separatedPts_empty, hpq]))
    (by simp [crossFlatCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
      jets_planeEquiv_two, hgtL_planeEquiv, ← heq, h1, h2])

/-- **The acceleration at a cusp is not horizontal.**  In a family whose heights are generic at
the node parameters, the second derivative of the height does not vanish at a parameter point
with vanishing projected velocity. -/
theorem iteratedDeriv_snd_ne_zero_of_cusp
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {p : (Fin a ⊕ Fin c) × ℝ}
    (hp : IsNodeParam G u p) (h0 : deriv (projCurve G p.1 u) p.2 = 0) :
    (iteratedDeriv 2 (projCurve G p.1 u) p.2).2 ≠ 0 := by
  intro h2
  exact hgen.cuspFlat (fun _ => p.1) (u, fun _ => p.2) (hA.one hp)
    (by simp [cuspFlatSys, jetCoord_apply, jets_planeEquiv_one, jets_planeEquiv_two,
      hgtL_planeEquiv, h0, h2])

/-- **The second branch of a double point with a critical branch is not critical.**  In a
family whose heights are generic at the node parameters, two points of the tangle over one point
of the plane are not both critical points of the height. -/
theorem deriv_snd_ne_zero_of_crossCrit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {p q : (Fin a ⊕ Fin c) × ℝ}
    (hp : IsNodeParam G u p) (hq : IsNodeParam G u q) (hpq : ¬ SameTanglePoint G u p q)
    (heq : projCurve G p.1 u p.2 = projCurve G q.1 u q.2)
    (h1 : (deriv (projCurve G p.1 u) p.2).2 = 0) :
    (deriv (projCurve G q.1 u) q.2).2 ≠ 0 := by
  intro h2
  exact hgen.crossCritCrit (fun l => (![p, q] l).1) (u, fun l => (![p, q] l).2)
    (hA 2 ![p, q] (by simp [Fin.forall_fin_succ, hp, hq])
      (by simp [separatedPts_cons, separatedPts_empty, hpq]))
    (by simp [crossCritCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
      hgtL_planeEquiv, ← heq, h1, h2])

/-- **The branches of a triple point are not critical.**  In a family whose heights are generic
at the node parameters, the first of three points of the tangle over one point of the plane is
not a critical point of the height. -/
theorem deriv_snd_ne_zero_of_triple
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u))
    {k₁ k₂ k₃ : Fin a ⊕ Fin c} {t₁ t₂ t₃ : ℝ} (ht₁ : t₁ ∈ familyDomain k₁)
    (ht₂ : t₂ ∈ familyDomain k₂) (ht₃ : t₃ ∈ familyDomain k₃)
    (h12 : familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂)
    (h13 : familyCurve G k₁ u t₁ ≠ familyCurve G k₃ u t₃)
    (h23 : familyCurve G k₂ u t₂ ≠ familyCurve G k₃ u t₃)
    (e12 : projCurve G k₁ u t₁ = projCurve G k₂ u t₂)
    (e13 : projCurve G k₁ u t₁ = projCurve G k₃ u t₃) :
    (deriv (projCurve G k₁ u) t₁).2 ≠ 0 := by
  intro h1
  have hP := hA 3 ![(k₁, t₁), (k₂, t₂), (k₃, t₃)]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_projCurve_eq ht₁ ht₂ h12 e12,
      isNodeParam_of_projCurve_eq ht₂ ht₁ h12.symm e12.symm,
      isNodeParam_of_projCurve_eq ht₃ ht₁ h13.symm e13.symm])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, h12,
      h13, h23])
  refine hgen.tripleCrit _ (u, _) hP ?_
  simp [tripleCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, ← e12, ← e13, h1]

/-- No critical point of the height lies at the height of a flat critical point: in a family
whose heights are generic at the node parameters, a critical point with vanishing second
derivative of the height and a critical point over another point of the plane have different
heights. -/
theorem false_of_flatCrit_of_crit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsFlatCritOver G u x) (h1 : IsCritOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, hta, hx, h1a, h2a⟩ := h0
  obtain ⟨kb, tb, htb, hy, h1b⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have hP := hA 2 ![(ka, ta), (kb, tb)]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_crit hta h1a, isNodeParam_of_crit htb h1b])
    (by simp [separatedPts_cons, separatedPts_empty, SameTanglePoint, e1])
  refine hgen.flatCritLevelCrit _ (u, _) hP ?_
  simp [flatCritLevelCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    jets_planeEquiv_two, hgtL_planeEquiv, hx, h1a, h2a, hy, h1b, ← hh]

/-- No double point lies at the height of a flat critical point, in a family whose heights are
generic at the node parameters. -/
theorem false_of_flatCrit_of_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsFlatCritOver G u x) (h1 : IsCrossingOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, hta, hx, h1a, h2a⟩ := h0
  obtain ⟨kb, tb, kb', tb', htb, htb', hneb, hy, hy'⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy' hxy
  have hP := hA 3 ![(ka, ta), (kb, tb), (kb', tb')]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_crit hta h1a,
      isNodeParam_of_projCurve_eq htb htb' hneb (hy.trans hy'.symm),
      isNodeParam_of_projCurve_eq htb' htb hneb.symm (hy'.trans hy.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hneb, e1,
      e2])
  refine hgen.flatCritLevelCross _ (u, _) hP ?_
  simp [flatCritLevelCrossSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    jets_planeEquiv_two, hgtL_planeEquiv, hx, h1a, h2a, hy, hy', ← hh]

/-- No critical point of the height over another point of the plane lies at the height of a
double point with a critical branch, in a family whose heights are generic at the node
parameters. -/
theorem false_of_crossCrit_of_crit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsCrossCritOver G u x) (h1 : IsCritOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, ka', ta', hta, hta', hnea, hx, hx', h1a⟩ := h0
  obtain ⟨kb, tb, htb, hy, h1b⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy hxy
  have hP := hA 3 ![(ka, ta), (ka', ta'), (kb, tb)]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_projCurve_eq hta hta' hnea (hx.trans hx'.symm),
      isNodeParam_of_projCurve_eq hta' hta hnea.symm (hx'.trans hx.symm),
      isNodeParam_of_crit htb h1b])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hnea, e1,
      e2])
  refine hgen.crossCritLevelCrit _ (u, _) hP ?_
  simp [crossCritLevelCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, hx, hx', h1a, hy, h1b, ← hh]

/-- No second double point lies at the height of a double point with a critical branch, in a
family whose heights are generic at the node parameters. -/
theorem false_of_crossCrit_of_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsCrossCritOver G u x) (h1 : IsCrossingOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, ka', ta', hta, hta', hnea, hx, hx', h1a⟩ := h0
  obtain ⟨kb, tb, kb', tb', htb, htb', hneb, hy, hy'⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy' hxy
  have e3 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy hxy
  have e4 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy' hxy
  have hP := hA 4 ![(ka, ta), (ka', ta'), (kb, tb), (kb', tb')]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_projCurve_eq hta hta' hnea (hx.trans hx'.symm),
      isNodeParam_of_projCurve_eq hta' hta hnea.symm (hx'.trans hx.symm),
      isNodeParam_of_projCurve_eq htb htb' hneb (hy.trans hy'.symm),
      isNodeParam_of_projCurve_eq htb' htb hneb.symm (hy'.trans hy.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hnea,
      hneb, e1, e2, e3, e4])
  refine hgen.crossCritLevelCross _ (u, _) hP ?_
  simp [crossCritLevelCrossSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, hx, hx', h1a, hy, hy', ← hh]

/-- No critical point of the height over another point of the plane lies at the height of a
cusp, in a family whose heights are generic at the node parameters. -/
theorem false_of_cusp_of_crit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsCuspOver G u x) (h1 : IsCritOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, hta, hx, h0a⟩ := h0
  obtain ⟨kb, tb, htb, hy, h1b⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have hP := hA 2 ![(ka, ta), (kb, tb)]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_deriv_eq_zero hta h0a,
      isNodeParam_of_crit htb h1b])
    (by simp [separatedPts_cons, separatedPts_empty, SameTanglePoint, e1])
  refine hgen.cuspLevelCrit _ (u, _) hP ?_
  simp [cuspLevelCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, hx, h0a, hy, h1b, ← hh]

/-- No double point lies at the height of a cusp, in a family whose heights are generic at the
node parameters. -/
theorem false_of_cusp_of_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsCuspOver G u x) (h1 : IsCrossingOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, hta, hx, h0a⟩ := h0
  obtain ⟨kb, tb, kb', tb', htb, htb', hneb, hy, hy'⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy' hxy
  have hP := hA 3 ![(ka, ta), (kb, tb), (kb', tb')]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_deriv_eq_zero hta h0a,
      isNodeParam_of_projCurve_eq htb htb' hneb (hy.trans hy'.symm),
      isNodeParam_of_projCurve_eq htb' htb hneb.symm (hy'.trans hy.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hneb, e1,
      e2])
  refine hgen.cuspLevelCross _ (u, _) hP ?_
  simp [cuspLevelCrossSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, hx, h0a, hy, hy', ← hh]

/-- No critical point of the height over another point of the plane lies at the height of a
tangency, in a family whose heights are generic at the node parameters. -/
theorem false_of_tangency_of_crit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsTangencyOver G u x) (h1 : IsCritOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, ka', ta', hta, hta', hnea, hx, hx', hdet⟩ := h0
  by_cases h0a : deriv (projCurve G ka u) ta = 0
  · exact false_of_cusp_of_crit hgen hA ⟨ka, ta, hta, hx, h0a⟩ h1 hxy hh
  obtain ⟨kb, tb, htb, hy, h1b⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy hxy
  have hP := hA 3 ![(ka, ta), (ka', ta'), (kb, tb)]
    (by simp [Fin.forall_fin_succ,
      isNodeParam_of_projCurve_eq hta hta' hnea (hx.trans hx'.symm),
      isNodeParam_of_projCurve_eq hta' hta hnea.symm (hx'.trans hx.symm),
      isNodeParam_of_crit htb h1b])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hnea,
      e1, e2])
  refine hgen.tangencyLevelCrit _ (u, _) hP (fun _ => Or.inl ?_) ?_
  · simpa [levelTanA, jetCoord_apply, jets_planeEquiv_one] using h0a
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [crossLevelCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
        hgtL_planeEquiv, hx, hx', hy, h1b, ← hh]
    · simpa [levelTanA, levelTanB, jetCoord_apply, jets_planeEquiv_one, planeDet_planeEquiv]
        using hdet

/-- No double point lies at the height of a tangency over another point of the plane, in a
family whose heights are generic at the node parameters. -/
theorem false_of_tangency_of_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsTangencyOver G u x) (h1 : IsCrossingOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨ka, ta, ka', ta', hta, hta', hnea, hx, hx', hdet⟩ := h0
  by_cases h0a : deriv (projCurve G ka u) ta = 0
  · exact false_of_cusp_of_crossing hgen hA ⟨ka, ta, hta, hx, h0a⟩ h1 hxy hh
  obtain ⟨kb, tb, kb', tb', htb, htb', hneb, hy, hy'⟩ := h1
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy' hxy
  have e3 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy hxy
  have e4 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy' hxy
  have hP := hA 4 ![(ka, ta), (ka', ta'), (kb, tb), (kb', tb')]
    (by simp [Fin.forall_fin_succ,
      isNodeParam_of_projCurve_eq hta hta' hnea (hx.trans hx'.symm),
      isNodeParam_of_projCurve_eq hta' hta hnea.symm (hx'.trans hx.symm),
      isNodeParam_of_projCurve_eq htb htb' hneb (hy.trans hy'.symm),
      isNodeParam_of_projCurve_eq htb' htb hneb.symm (hy'.trans hy.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hnea,
      hneb, e1, e2, e3, e4])
  refine hgen.tangencyLevelCross _ (u, _) hP (fun _ => Or.inl ?_) ?_
  · simpa [levelTanA, jetCoord_apply, jets_planeEquiv_one] using h0a
  · rw [detSystem_eq_zero_iff]
    refine ⟨?_, fun _ => ?_⟩
    · simp [crossLevelCrossSys, jetCoord_apply, jets_planeEquiv_zero, hgtL_planeEquiv, hx, hx',
        hy, hy', ← hh]
    · simpa [levelTanA, levelTanB, jetCoord_apply, jets_planeEquiv_one, planeDet_planeEquiv]
        using hdet

/-- The parameter points of a triple point are node parameters. -/
theorem isNodeParam_of_triple {K : Fin 3 → Fin a ⊕ Fin c} {T : Fin 3 → ℝ} {x : ℝ × ℝ}
    (hT : ∀ l, T l ∈ familyDomain (K l))
    (hne : ∀ l l', l ≠ l' → familyCurve G (K l) u (T l) ≠ familyCurve G (K l') u (T l'))
    (hx : ∀ l, projCurve G (K l) u (T l) = x) (l : Fin 3) : IsNodeParam G u (K l, T l) := by
  obtain ⟨l', hl'⟩ := exists_ne l
  exact isNodeParam_of_projCurve_eq (hT l) (hT l') (hne l l' hl'.symm)
    ((hx l).trans (hx l').symm)

/-- No critical point of the height over another point of the plane lies at the height of a
triple point, in a family whose heights are generic at the node parameters. -/
theorem false_of_triple_of_crit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsTripleOver G u x) (h1 : IsCritOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨K, T, hT, hne, hx⟩ := h0
  obtain ⟨kb, tb, htb, hy, h1b⟩ := h1
  have e : ∀ l, familyCurve G (K l) u (T l) ≠ familyCurve G kb u tb := fun l =>
    familyCurve_ne_of_projCurve_ne (hx l) hy hxy
  have hP := hA 4 ![(K 0, T 0), (K 1, T 1), (K 2, T 2), (kb, tb)]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_triple hT hne hx, isNodeParam_of_crit htb h1b])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, e,
      hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide)])
  refine hgen.tripleLevelCrit _ (u, _) hP ?_
  simp [tripleLevelCritSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, hx, hy, h1b, ← hh]

/-- No double point lies at the height of a triple point over another point of the plane, in a
family whose heights are generic at the node parameters. -/
theorem false_of_triple_of_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y : ℝ × ℝ}
    (h0 : IsTripleOver G u x) (h1 : IsCrossingOver G u y)
    (hxy : x ≠ y) (hh : x.2 = y.2) : False := by
  obtain ⟨K, T, hT, hne, hx⟩ := h0
  obtain ⟨kb, tb, kb', tb', htb, htb', hneb, hy, hy'⟩ := h1
  have e : ∀ l, familyCurve G (K l) u (T l) ≠ familyCurve G kb u tb := fun l =>
    familyCurve_ne_of_projCurve_ne (hx l) hy hxy
  have e' : ∀ l, familyCurve G (K l) u (T l) ≠ familyCurve G kb' u tb' := fun l =>
    familyCurve_ne_of_projCurve_ne (hx l) hy' hxy
  have hP := hA 5 ![(K 0, T 0), (K 1, T 1), (K 2, T 2), (kb, tb), (kb', tb')]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_triple hT hne hx,
      isNodeParam_of_projCurve_eq htb htb' hneb (hy.trans hy'.symm),
      isNodeParam_of_projCurve_eq htb' htb hneb.symm (hy'.trans hy.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, e, e',
      hneb, hne 0 1 (by decide), hne 0 2 (by decide), hne 1 2 (by decide)])
  refine hgen.tripleLevelCross _ (u, _) hP ?_
  simp [tripleLevelCrossSys, jetCoord_apply, jets_planeEquiv_zero, hgtL_planeEquiv, hx, hy, hy',
    ← hh]

/-- No three critical points of the height over three points of the plane lie at one height,
in a family whose heights are generic at the node parameters. -/
theorem false_of_three_crit
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y z : ℝ × ℝ}
    (h0 : IsCritOver G u x) (h1 : IsCritOver G u y) (h2 : IsCritOver G u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hh : x.2 = y.2)
    (hh' : x.2 = z.2) : False := by
  obtain ⟨ka, ta, hta, hx, h1a⟩ := h0
  obtain ⟨kb, tb, htb, hy, h1b⟩ := h1
  obtain ⟨kd, td, htd, hz, h1d⟩ := h2
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hz hxz
  have e3 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy hz hyz
  have hP := hA 3 ![(ka, ta), (kb, tb), (kd, td)]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_crit hta h1a, isNodeParam_of_crit htb h1b,
      isNodeParam_of_crit htd h1d])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, e1, e2,
      e3])
  refine hgen.critLevel3 _ (u, _) hP ?_
  simp [critLevel3Sys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one, hgtL_planeEquiv,
    hx, h1a, hy, h1b, hz, h1d, ← hh, ← hh']

/-- No two critical points of the height and a double point, over three points of the plane,
lie at one height, in a family whose heights are generic at the node parameters. -/
theorem false_of_crit_crit_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y z : ℝ × ℝ}
    (h0 : IsCritOver G u x) (h1 : IsCritOver G u y) (h2 : IsCrossingOver G u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hh : x.2 = y.2)
    (hh' : x.2 = z.2) : False := by
  obtain ⟨ka, ta, hta, hx, h1a⟩ := h0
  obtain ⟨kb, tb, htb, hy, h1b⟩ := h1
  obtain ⟨kd, td, kd', td', htd, htd', hned, hz, hz'⟩ := h2
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hz hxz
  have e3 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hz' hxz
  have e4 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy hz hyz
  have e5 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy hz' hyz
  have hP := hA 4 ![(ka, ta), (kb, tb), (kd, td), (kd', td')]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_crit hta h1a, isNodeParam_of_crit htb h1b,
      isNodeParam_of_projCurve_eq htd htd' hned (hz.trans hz'.symm),
      isNodeParam_of_projCurve_eq htd' htd hned.symm (hz'.trans hz.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hned, e1,
      e2, e3, e4, e5])
  refine hgen.critCritLevelCross _ (u, _) hP ?_
  simp [critCritLevelCrossSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, hx, h1a, hy, h1b, hz, hz', ← hh, ← hh']

/-- No critical point of the height and two double points, over three points of the plane, lie
at one height, in a family whose heights are generic at the node parameters. -/
theorem false_of_crit_crossing_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y z : ℝ × ℝ}
    (h0 : IsCritOver G u x) (h1 : IsCrossingOver G u y) (h2 : IsCrossingOver G u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hh : x.2 = y.2)
    (hh' : x.2 = z.2) : False := by
  obtain ⟨ka, ta, hta, hx, h1a⟩ := h0
  obtain ⟨kb, tb, kb', tb', htb, htb', hneb, hy, hy'⟩ := h1
  obtain ⟨kd, td, kd', td', htd, htd', hned, hz, hz'⟩ := h2
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy' hxy
  have e3 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hz hxz
  have e4 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hz' hxz
  have e5 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy hz hyz
  have e6 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy hz' hyz
  have e7 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy' hz hyz
  have e8 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy' hz' hyz
  have hP := hA 5 ![(ka, ta), (kb, tb), (kb', tb'), (kd, td), (kd', td')]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_crit hta h1a,
      isNodeParam_of_projCurve_eq htb htb' hneb (hy.trans hy'.symm),
      isNodeParam_of_projCurve_eq htb' htb hneb.symm (hy'.trans hy.symm),
      isNodeParam_of_projCurve_eq htd htd' hned (hz.trans hz'.symm),
      isNodeParam_of_projCurve_eq htd' htd hned.symm (hz'.trans hz.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hneb,
      hned, e1, e2, e3, e4, e5, e6, e7, e8])
  refine hgen.critLevelCrossCross _ (u, _) hP ?_
  simp [critLevelCrossCrossSys, jetCoord_apply, jets_planeEquiv_zero, jets_planeEquiv_one,
    hgtL_planeEquiv, hx, h1a, hy, hy', hz, hz', ← hh, ← hh']

/-- No three double points lie at one height, in a family whose heights are generic at the node
parameters. -/
theorem false_of_three_crossing
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) {x y z : ℝ × ℝ}
    (h0 : IsCrossingOver G u x) (h1 : IsCrossingOver G u y) (h2 : IsCrossingOver G u z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hh : x.2 = y.2)
    (hh' : x.2 = z.2) : False := by
  obtain ⟨ka, ta, ka', ta', hta, hta', hnea, hx, hx'⟩ := h0
  obtain ⟨kb, tb, kb', tb', htb, htb', hneb, hy, hy'⟩ := h1
  obtain ⟨kd, td, kd', td', htd, htd', hned, hz, hz'⟩ := h2
  have e1 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy hxy
  have e2 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hy' hxy
  have e3 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy hxy
  have e4 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hy' hxy
  have e5 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hz hxz
  have e6 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx hz' hxz
  have e7 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hz hxz
  have e8 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hx' hz' hxz
  have e9 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy hz hyz
  have e10 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy hz' hyz
  have e11 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy' hz hyz
  have e12 := familyCurve_ne_of_projCurve_ne (G := G) (u := u) hy' hz' hyz
  have hP := hA 6 ![(ka, ta), (ka', ta'), (kb, tb), (kb', tb'), (kd, td), (kd', td')]
    (by simp [Fin.forall_fin_succ, isNodeParam_of_projCurve_eq hta hta' hnea (hx.trans hx'.symm),
      isNodeParam_of_projCurve_eq hta' hta hnea.symm (hx'.trans hx.symm),
      isNodeParam_of_projCurve_eq htb htb' hneb (hy.trans hy'.symm),
      isNodeParam_of_projCurve_eq htb' htb hneb.symm (hy'.trans hy.symm),
      isNodeParam_of_projCurve_eq htd htd' hned (hz.trans hz'.symm),
      isNodeParam_of_projCurve_eq htd' htd hned.symm (hz'.trans hz.symm)])
    (by simp [separatedPts_cons, separatedPts_empty, Fin.forall_fin_succ, SameTanglePoint, hnea,
      hneb, hned, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12])
  refine hgen.crossLevel3 _ (u, _) hP ?_
  simp [crossLevel3Sys, jetCoord_apply, jets_planeEquiv_zero, hgtL_planeEquiv, hx, hx', hy, hy', hz,
    hz', ← hh, ← hh']


end Never


/-! ### Generic heights at a time -/

/-- At the time `u` the heights of the projection of the family `G` are generic.

The degenerate points of the height are nondegenerate zeros of their maps and as simple as
possible: a critical point of the height with vanishing second derivative of the height is a
nondegenerate zero of `TangleB.flatCritMap`; a double point with a critical branch is a
nondegenerate zero of `TangleB.crossCritMap`, the second derivative of the height does not vanish
on its critical branch and its other branch is not critical; the acceleration at a cusp is not
horizontal; and no branch of a triple point is critical.

Two nodes (critical points of the height and double points) at one height are nondegenerate
zeros of `TangleB.critLevelCritMap`, `TangleB.crossLevelCritMap` or `TangleB.crossLevelCrossMap`.
No node lies at the height of a degenerate point over another point of the plane, and no three
nodes over three points of the plane lie at one height. -/
structure HasGenericHeights (G : ℝ → TangleB a c) (u : ℝ) : Prop where
  /-- Critical points with vanishing second derivative of the height are nondegenerate. -/
  flatCrit : ∀ k t, t ∈ familyDomain k → (deriv (projCurve G k u) t).2 = 0 →
    (iteratedDeriv 2 (projCurve G k u) t).2 = 0 →
    Function.Injective (fderiv ℝ (flatCritMap (projCurve G k)) (u, t))
  /-- Double points with a critical branch are nondegenerate, the critical branch is not flat
  and the other branch is not critical. -/
  crossCrit : ∀ k₁ t₁ k₂ t₂, t₁ ∈ familyDomain k₁ → t₂ ∈ familyDomain k₂ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
    projCurve G k₁ u t₁ = projCurve G k₂ u t₂ → (deriv (projCurve G k₁ u) t₁).2 = 0 →
    Function.Injective
        (fderiv ℝ (crossCritMap (projCurve G k₁) (projCurve G k₂)) (u, t₁, t₂)) ∧
      (iteratedDeriv 2 (projCurve G k₁ u) t₁).2 ≠ 0 ∧ (deriv (projCurve G k₂ u) t₂).2 ≠ 0
  /-- The acceleration at a cusp is not horizontal. -/
  cusp : ∀ k t, t ∈ familyDomain k → deriv (projCurve G k u) t = 0 →
    (iteratedDeriv 2 (projCurve G k u) t).2 ≠ 0
  /-- The branches of a triple point are not critical. -/
  triple : ∀ k₁ t₁ k₂ t₂ k₃ t₃, t₁ ∈ familyDomain k₁ → t₂ ∈ familyDomain k₂ →
    t₃ ∈ familyDomain k₃ → familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₃ u t₃ →
    familyCurve G k₂ u t₂ ≠ familyCurve G k₃ u t₃ →
    projCurve G k₁ u t₁ = projCurve G k₂ u t₂ → projCurve G k₁ u t₁ = projCurve G k₃ u t₃ →
    (deriv (projCurve G k₁ u) t₁).2 ≠ 0
  /-- Two critical points at one height are a nondegenerate zero. -/
  critLevelCrit : ∀ k₁ t₁ k₂ t₂, t₁ ∈ familyDomain k₁ → t₂ ∈ familyDomain k₂ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ → (deriv (projCurve G k₁ u) t₁).2 = 0 →
    (deriv (projCurve G k₂ u) t₂).2 = 0 →
    (projCurve G k₁ u t₁).2 = (projCurve G k₂ u t₂).2 →
    Function.Injective
      (fderiv ℝ (critLevelCritMap (projCurve G k₁) (projCurve G k₂)) (u, t₁, t₂))
  /-- A double point and a critical point at one height are a nondegenerate zero. -/
  crossLevelCrit : ∀ k₁ t₁ k₂ t₂ k₃ t₃, t₁ ∈ familyDomain k₁ → t₂ ∈ familyDomain k₂ →
    t₃ ∈ familyDomain k₃ → familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₃ u t₃ →
    familyCurve G k₂ u t₂ ≠ familyCurve G k₃ u t₃ →
    projCurve G k₁ u t₁ = projCurve G k₂ u t₂ → (deriv (projCurve G k₃ u) t₃).2 = 0 →
    (projCurve G k₁ u t₁).2 = (projCurve G k₃ u t₃).2 →
    Function.Injective
      (fderiv ℝ (crossLevelCritMap (projCurve G k₁) (projCurve G k₂) (projCurve G k₃))
        (u, t₁, t₂, t₃))
  /-- Two double points at one height are a nondegenerate zero. -/
  crossLevelCross : ∀ k₁ t₁ k₂ t₂ k₃ t₃ k₄ t₄, t₁ ∈ familyDomain k₁ → t₂ ∈ familyDomain k₂ →
    t₃ ∈ familyDomain k₃ → t₄ ∈ familyDomain k₄ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₃ u t₃ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₄ u t₄ →
    familyCurve G k₂ u t₂ ≠ familyCurve G k₃ u t₃ →
    familyCurve G k₂ u t₂ ≠ familyCurve G k₄ u t₄ →
    familyCurve G k₃ u t₃ ≠ familyCurve G k₄ u t₄ →
    projCurve G k₁ u t₁ = projCurve G k₂ u t₂ → projCurve G k₃ u t₃ = projCurve G k₄ u t₄ →
    (projCurve G k₁ u t₁).2 = (projCurve G k₃ u t₃).2 →
    Function.Injective
      (fderiv ℝ (crossLevelCrossMap (projCurve G k₁) (projCurve G k₂) (projCurve G k₃)
        (projCurve G k₄)) (u, t₁, t₂, t₃, t₄))
  /-- No node over another point of the plane lies at the height of a degenerate point. -/
  level_defect : ∀ x y, IsHeightDefectOver G u x → IsNodeOver G u y → x.2 = y.2 → x = y
  /-- No three nodes over three points of the plane lie at one height. -/
  level_three : ∀ x y z, IsNodeOver G u x → IsNodeOver G u y → IsNodeOver G u z →
    x.2 = y.2 → x.2 = z.2 → x = y ∨ y = z ∨ x = z

variable {P : ∀ k : ℕ, (Fin k → Fin a ⊕ Fin c) → ℝ × (Fin k → ℝ) → Prop}

/-- **Generic jets of the heights give generic heights.**  If the projected curves of a smooth
family of tangles, read in the Euclidean plane, have the generic properties of the heights at
the families of parameter points singled out by a predicate that holds, at the time `u`, for the
node parameters giving pairwise different points of the tangle, then the heights of the
projection at the time `u` are generic. -/
theorem hasGenericHeights_of_admitsPts (hG : IsSmoothFamily G)
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hA : AdmitsPts P u (IsNodeParam G u) (SameTanglePoint G u)) : HasGenericHeights G u where
  flatCrit k t ht h1 h2 :=
    injective_fderiv_flatCritMap hG hgen hA (p := (k, t)) (isNodeParam_of_crit ht h1) h1 h2
  crossCrit k₁ t₁ k₂ t₂ ht₁ ht₂ hne heq h1 := by
    have hp : IsNodeParam G u (k₁, t₁) := isNodeParam_of_projCurve_eq ht₁ ht₂ hne heq
    have hq : IsNodeParam G u (k₂, t₂) := isNodeParam_of_projCurve_eq ht₂ ht₁ hne.symm heq.symm
    exact ⟨injective_fderiv_crossCritMap hG hgen hA (p := (k₁, t₁)) (q := (k₂, t₂)) hp hq hne
        heq h1,
      iteratedDeriv_snd_ne_zero_of_crossCrit hgen hA (p := (k₁, t₁)) (q := (k₂, t₂)) hp hq hne
        heq h1,
      deriv_snd_ne_zero_of_crossCrit hgen hA (p := (k₁, t₁)) (q := (k₂, t₂)) hp hq hne heq h1⟩
  cusp k t ht h0 :=
    iteratedDeriv_snd_ne_zero_of_cusp hgen hA (p := (k, t)) (isNodeParam_of_deriv_eq_zero ht h0)
      h0
  triple _ _ _ _ _ _ ht₁ ht₂ ht₃ h12 h13 h23 e12 e13 :=
    deriv_snd_ne_zero_of_triple hgen hA ht₁ ht₂ ht₃ h12 h13 h23 e12 e13
  critLevelCrit k₁ t₁ k₂ t₂ ht₁ ht₂ hne h1 h2 hz :=
    injective_fderiv_critLevelCritMap hG hgen hA (p := (k₁, t₁)) (q := (k₂, t₂))
      (isNodeParam_of_crit ht₁ h1) (isNodeParam_of_crit ht₂ h2) hne h1 h2 hz
  crossLevelCrit k₁ t₁ k₂ t₂ k₃ t₃ ht₁ ht₂ ht₃ h12 h13 h23 heq h1 hz :=
    injective_fderiv_crossLevelCritMap hG hgen hA (p := (k₁, t₁)) (q := (k₂, t₂))
      (r := (k₃, t₃)) (isNodeParam_of_projCurve_eq ht₁ ht₂ h12 heq)
      (isNodeParam_of_projCurve_eq ht₂ ht₁ h12.symm heq.symm) (isNodeParam_of_crit ht₃ h1)
      h12 h13 h23 heq h1 hz
  crossLevelCross k₁ t₁ k₂ t₂ k₃ t₃ k₄ t₄ ht₁ ht₂ ht₃ ht₄ h12 h13 h14 h23 h24 h34 heq heq' hz :=
    injective_fderiv_crossLevelCrossMap hG hgen hA (p := (k₁, t₁)) (q := (k₂, t₂))
      (r := (k₃, t₃)) (s := (k₄, t₄)) (isNodeParam_of_projCurve_eq ht₁ ht₂ h12 heq)
      (isNodeParam_of_projCurve_eq ht₂ ht₁ h12.symm heq.symm)
      (isNodeParam_of_projCurve_eq ht₃ ht₄ h34 heq')
      (isNodeParam_of_projCurve_eq ht₄ ht₃ h34.symm heq'.symm) h12 h13 h14 h23 h24 h34 heq
      heq' hz
  level_defect x y hx hy hh := by
    by_contra hxy
    rcases hx with hx | hx | hx | hx | hx <;> rcases hy with hy | hy
    · exact false_of_flatCrit_of_crit hgen hA hx hy hxy hh
    · exact false_of_flatCrit_of_crossing hgen hA hx hy hxy hh
    · exact false_of_crossCrit_of_crit hgen hA hx hy hxy hh
    · exact false_of_crossCrit_of_crossing hgen hA hx hy hxy hh
    · exact false_of_cusp_of_crit hgen hA hx hy hxy hh
    · exact false_of_cusp_of_crossing hgen hA hx hy hxy hh
    · exact false_of_tangency_of_crit hgen hA hx hy hxy hh
    · exact false_of_tangency_of_crossing hgen hA hx hy hxy hh
    · exact false_of_triple_of_crit hgen hA hx hy hxy hh
    · exact false_of_triple_of_crossing hgen hA hx hy hxy hh
  level_three x y z hx hy hz hh hh' := by
    by_contra hne
    push Not at hne
    obtain ⟨hxy, hyz, hxz⟩ := hne
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
    · exact false_of_three_crit hgen hA hx hy hz hxy hxz hyz hh hh'
    · exact false_of_crit_crit_crossing hgen hA hx hy hz hxy hxz hyz hh hh'
    · exact false_of_crit_crit_crossing hgen hA hx hz hy hxz hxy hyz.symm hh' hh
    · exact false_of_crit_crossing_crossing hgen hA hx hy hz hxy hxz hyz hh hh'
    · exact false_of_crit_crit_crossing hgen hA hy hz hx hyz hxy.symm hxz.symm
        (hh.symm.trans hh') hh.symm
    · exact false_of_crit_crossing_crossing hgen hA hy hx hz hxy.symm hyz hxz hh.symm
        (hh.symm.trans hh')
    · exact false_of_crit_crossing_crossing hgen hA hz hx hy hxz.symm hyz.symm hxy hh'.symm
        (hh'.symm.trans hh)
    · exact false_of_three_crossing hgen hA hx hy hz hxy hxz hyz hh hh'

/-- **Generic jets of the heights give generic heights**, in terms of the parameter points: if
the predicate `P` holds at the time `u` for the families of parameter points of the parameter
sets that give pairwise different points of the tangle and are singular points of the projection
or critical points of the height, then the heights of the projection at the time `u` are
generic. -/
theorem hasGenericHeights_of_heightJetsOn (hG : IsSmoothFamily G)
    (hgen : HeightJetsOn (fun v k t => planeEquiv (projCurve G k v t)) P)
    (hP : ∀ (n : ℕ) (κ : Fin n → Fin a ⊕ Fin c) (τ : Fin n → ℝ),
      (∀ l, τ l ∈ familyDomain (κ l)) →
      (∀ l l', l ≠ l' → familyCurve G (κ l) u (τ l) ≠ familyCurve G (κ l') u (τ l')) →
      (∀ l, IsSingularPoint G u (κ l) (τ l) ∨ (deriv (projCurve G (κ l) u) (τ l)).2 = 0) →
      P n κ (u, τ)) :
    HasGenericHeights G u :=
  hasGenericHeights_of_admitsPts hG hgen (admitsPts_isNodeParam hP)

/-! ### Morse position -/

/-- Three points of the parameter sets that give pairwise different points of the tangle over
one point of the plane form a triple point. -/
theorem isTripleOver_of_three {k₁ k₂ k₃ : Fin a ⊕ Fin c} {t₁ t₂ t₃ : ℝ}
    (ht₁ : t₁ ∈ familyDomain k₁) (ht₂ : t₂ ∈ familyDomain k₂) (ht₃ : t₃ ∈ familyDomain k₃)
    (h12 : familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂)
    (h13 : familyCurve G k₁ u t₁ ≠ familyCurve G k₃ u t₃)
    (h23 : familyCurve G k₂ u t₂ ≠ familyCurve G k₃ u t₃)
    (e12 : projCurve G k₁ u t₁ = projCurve G k₂ u t₂)
    (e13 : projCurve G k₁ u t₁ = projCurve G k₃ u t₃) :
    IsTripleOver G u (projCurve G k₁ u t₁) := by
  refine ⟨![k₁, k₂, k₃], ![t₁, t₂, t₃], fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · fin_cases l
    · exact ht₁
    · exact ht₂
    · exact ht₃
  · fin_cases l <;> fin_cases l'
    · exact absurd rfl hll
    · exact h12
    · exact h13
    · exact h12.symm
    · exact absurd rfl hll
    · exact h23
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl hll
  · fin_cases l
    · rfl
    · exact e12.symm
    · exact e13.symm

/-- At the time `u` the projection of the family `G` is in Morse position: the projection is
generic, the second derivative of the height does not vanish at the critical points of the
height, the branches of the double points are not critical, and different nodes (critical points
of the height and double points) lie at different heights. -/
structure IsMorseAt (G : ℝ → TangleB a c) (u : ℝ) : Prop where
  /-- The projection is generic. -/
  generic : (G u).HasGenericProjection
  /-- The critical points of the height are nondegenerate. -/
  crit : ∀ k t, t ∈ familyDomain k → (deriv (projCurve G k u) t).2 = 0 →
    (iteratedDeriv 2 (projCurve G k u) t).2 ≠ 0
  /-- The branches of the double points are not critical. -/
  crossing : ∀ k₁ t₁ k₂ t₂, t₁ ∈ familyDomain k₁ → t₂ ∈ familyDomain k₂ →
    familyCurve G k₁ u t₁ ≠ familyCurve G k₂ u t₂ →
    projCurve G k₁ u t₁ = projCurve G k₂ u t₂ → (deriv (projCurve G k₁ u) t₁).2 ≠ 0
  /-- Different nodes lie at different heights. -/
  level : ∀ x y, IsNodeOver G u x → IsNodeOver G u y → x.2 = y.2 → x = y

/-- Morse position at a time depends only on the member of the family at that time. -/
theorem IsMorseAt.congr {F G : ℝ → TangleB a c} {u v : ℝ} (h : IsMorseAt F v) (hG : G u = F v) :
    IsMorseAt G u := by
  have e : ∀ k, familyCurve G k u = familyCurve F k v := fun k => by
    cases k <;> simp only [familyCurve, hG]
  have e' : ∀ k, projCurve G k u = projCurve F k v := fun k => funext fun t => by
    simp only [projCurve, e]
  have hn : ∀ x, IsNodeOver G u x ↔ IsNodeOver F v x := fun x => by
    simp only [IsNodeOver, IsCritOver, IsCrossingOver, e, e']
  refine ⟨hG ▸ h.generic, fun k t ht h1 => ?_, fun k₁ t₁ k₂ t₂ ht₁ ht₂ hne heq => ?_,
    fun x y hx hy hh => h.level x y ((hn x).1 hx) ((hn y).1 hy) hh⟩
  · rw [e'] at h1 ⊢
    exact h.crit k t ht h1
  · simp only [e, e'] at hne heq ⊢
    exact h.crossing k₁ t₁ k₂ t₂ ht₁ ht₂ hne heq

/-- A projection in Morse position has no degenerate point of the height. -/
theorem IsMorseAt.not_isHeightDefectOver (h : IsMorseAt G u) (x : ℝ × ℝ) :
    ¬ IsHeightDefectOver G u x := by
  rintro (⟨k, t, ht, -, h1, h2⟩ | ⟨k₁, t₁, k₂, t₂, ht₁, ht₂, hne, hx₁, hx₂, h1⟩ | hd)
  · exact h.crit k t ht h1 h2
  · exact h.crossing k₁ t₁ k₂ t₂ ht₁ ht₂ hne (hx₁.trans hx₂.symm) h1
  · exact h.generic.not_isDefectOver x hd

/-- A projection in Morse position has generic heights: it has no degenerate point of the
height and no two nodes at one height. -/
theorem IsMorseAt.hasGenericHeights (h : IsMorseAt G u) : HasGenericHeights G u where
  flatCrit k t ht h1 h2 := absurd h2 (h.crit k t ht h1)
  crossCrit k₁ t₁ k₂ t₂ ht₁ ht₂ hne heq h1 := absurd h1 (h.crossing k₁ t₁ k₂ t₂ ht₁ ht₂ hne heq)
  cusp k t ht h0 := absurd (Or.inl ⟨k, t, ht, rfl, h0⟩) (h.generic.not_isDefectOver _)
  triple k₁ t₁ k₂ t₂ k₃ t₃ ht₁ ht₂ ht₃ h12 h13 h23 e12 e13 :=
    absurd (Or.inr (Or.inr (isTripleOver_of_three ht₁ ht₂ ht₃ h12 h13 h23 e12 e13)))
      (h.generic.not_isDefectOver _)
  critLevelCrit k₁ t₁ k₂ t₂ ht₁ ht₂ hne h1 h2 hz := by
    have hxy := h.level _ _ (Or.inl ⟨k₁, t₁, ht₁, rfl, h1⟩) (Or.inl ⟨k₂, t₂, ht₂, rfl, h2⟩) hz
    exact absurd h1 (h.crossing k₁ t₁ k₂ t₂ ht₁ ht₂ hne hxy)
  crossLevelCrit k₁ t₁ k₂ t₂ k₃ t₃ ht₁ ht₂ ht₃ h12 h13 h23 heq h1 hz := by
    have hxy := h.level _ _ (Or.inr ⟨k₁, t₁, k₂, t₂, ht₁, ht₂, h12, rfl, heq.symm⟩)
      (Or.inl ⟨k₃, t₃, ht₃, rfl, h1⟩) hz
    exact absurd h1 (h.crossing k₃ t₃ k₁ t₁ ht₃ ht₁ h13.symm hxy.symm)
  crossLevelCross k₁ t₁ k₂ t₂ k₃ t₃ k₄ t₄ ht₁ ht₂ ht₃ ht₄ h12 h13 h14 h23 h24 h34 heq heq' hz := by
    have hxy := h.level _ _ (Or.inr ⟨k₁, t₁, k₂, t₂, ht₁, ht₂, h12, rfl, heq.symm⟩)
      (Or.inr ⟨k₃, t₃, k₄, t₄, ht₃, ht₄, h34, rfl, heq'.symm⟩) hz
    exact absurd (Or.inr (Or.inr (isTripleOver_of_three ht₁ ht₂ ht₃ h12 h13 h23 heq hxy)))
      (h.generic.not_isDefectOver _)
  level_defect x y hx _ _ := absurd hx (h.not_isHeightDefectOver x)
  level_three x y z hx hy _ hh _ := Or.inl (h.level x y hx hy hh)

end TangleB
