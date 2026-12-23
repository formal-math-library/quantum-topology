/-
A singular knot from crossings of a diagram.
-/
import Canon.Lemmas.Vassiliev.ResolutionDiagram

/-!
# A singular knot from crossings of a diagram

Every choice of `k` crossings of a diagram of a knot in `ℝ³` comes from a singular knot with `k`
double points: there are a singular knot and a complete resolution of it whose `2 ^ k` knots are
presented by the diagram with some of the chosen crossings changed.  This is the converse of
`Vassiliev.exists_isDiagramOf_resolution`.

The singular knot is the knot of the diagram with the upper branch at each chosen crossing
lowered, near the crossing, to the height of the lower branch; the resolution is its push-off
along the vertical direction (`Vassiliev.isUnfolding_add_height`), which moves that branch up
or down again.  All these curves have the vertical projection of the knot.

## Main results

* `Vassiliev.exists_singularLink_planeDiagram`: the construction for a vertical projection with
  `k` chosen crossings, given by their parameters.
* `Vassiliev.exists_singularLink_of_crossings`: the statement for codes.
-/

open scoped Manifold ContDiff

namespace Vassiliev

open Knot Diagram

variable {k : ℕ}

/-- Adding a multiple of the vertical unit vector does not change the vertical projection. -/
theorem vertProj_add_smul_single (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    vertProj (x + r • EuclideanSpace.single 2 1) = vertProj x := by
  unfold vertProj
  simp

/-- Adding `r` times the vertical unit vector raises the height by `r`. -/
theorem add_smul_single_apply_two (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (x + r • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3))) 2 = x 2 + r := by
  simp

/-- Two points of `ℝ³` have the same vertical projection exactly when they differ by a multiple
of the vertical unit vector. -/
theorem vertProj_eq_iff_sub_eq_smul (x y : EuclideanSpace ℝ (Fin 3)) :
    vertProj x = vertProj y ↔ ∃ r : ℝ, x - y = r • EuclideanSpace.single 2 1 :=
  vertProj_isometry_eq_iff (A := LinearIsometryEquiv.refl ℝ _) rfl x y

/-- The vertical projection of the vertical unit vector vanishes. -/
theorem vertProj_single_two : vertProj (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by
  unfold vertProj
  ext i
  fin_cases i <;> simp

/-- A multiple of the vertical unit vector vanishes only if the factor does. -/
theorem eq_zero_of_smul_single_eq_zero {r : ℝ}
    (h : r • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0) : r = 0 := by
  have h4 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  simpa using h4

/-- A vector with nonzero vertical projection is not parallel to the vertical direction. -/
theorem linearIndependent_single_of_vertProj_ne_zero {v : EuclideanSpace ℝ (Fin 3)}
    (h : vertProj v ≠ 0) : LinearIndependent ℝ ![v, EuclideanSpace.single 2 1] := by
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h1 : α • vertProj v = 0 := by
    have h2 := congrArg vertProjL hαβ
    rw [map_add, map_smul, map_smul, map_zero, vertProjL_apply, vertProjL_apply,
      vertProj_single_two, smul_zero, add_zero] at h2
    exact h2
  have hα : α = 0 := (smul_eq_zero.1 h1).resolve_right h
  subst hα
  rw [zero_smul, zero_add] at hαβ
  exact ⟨rfl, eq_zero_of_smul_single_eq_zero hαβ⟩

/-- Two vectors with linearly independent vertical projections are linearly independent of each
other and of the vertical direction. -/
theorem linearIndependent_single_of_vertProj {v w : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![vertProj v, vertProj w]) :
    LinearIndependent ℝ ![v, w, EuclideanSpace.single 2 1] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have h2 := congrArg vertProjL hg
  rw [map_add, map_add, map_smul, map_smul, map_smul, map_zero, vertProjL_apply, vertProjL_apply,
    vertProjL_apply, vertProj_single_two, smul_zero, add_zero] at h2
  have h5 := LinearIndependent.pair_iff.1 h (g 0) (g 1) h2
  rw [h5.1, h5.2, zero_smul, zero_smul, zero_add, zero_add] at hg
  have h4 := eq_zero_of_smul_single_eq_zero hg
  intro i
  fin_cases i
  · exact h5.1
  · exact h5.2
  · exact h4

/-- Two vectors with linearly independent vertical projections are linearly independent. -/
theorem linearIndependent_of_vertProj {v w : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![vertProj v, vertProj w]) : LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro α β hαβ
  have h2 := congrArg vertProjL hαβ
  rw [map_add, map_smul, map_smul, map_zero, vertProjL_apply, vertProjL_apply] at h2
  exact LinearIndependent.pair_iff.1 h α β h2

/-- **Squeezing crossings of a projection.** Let `D` be the vertical projection of the knot `L`
of `ℝ³`, let `a j`, `b j` be the two parameters of `k` different crossings of `D`, and let the
parameters of all crossings of `D` be, up to the period, in a finite set `S`.  Then there are a
singular knot with `k` double points, a complete resolution `T` of it and plane diagrams `D' ε`
of the knots `T ε` with the curve of `D`, such that the branch through `a j` passes over in
`D' ε` exactly when `ε j` is true, and the overcrossings at the other crossings are those of
`D`. -/
theorem exists_singularLink_planeDiagram
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {D : PlaneDiagram 1}
    (hD : D.IsProjectionOf L) (a b : Fin k → ℝ)
    (hab : ∀ j, D 0 (a j) = D 0 (b j) ∧ ¬ SamePt (a j) (b j))
    (hinj : ∀ j j', D 0 (a j) = D 0 (a j') → j = j')
    (S : Finset ℝ) (hS : ∀ s t, D 0 s = D 0 t → ¬ SamePt s t → ∃ x ∈ S, SamePt s x) :
    ∃ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
      (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (D' : (Fin k → Bool) → PlaneDiagram 1),
      K.IsUnsignedResolution T ∧ (∀ ε, (D' ε).IsDiagramOf (T ε)) ∧ (∀ ε i t, D' ε i t = D i t) ∧
      (∀ ε j, (D' ε).IsOver 0 (a j) ↔ ε j = true) ∧
      ∀ ε s, (∀ j, D 0 s ≠ D 0 (a j)) → ((D' ε).IsOver 0 s ↔ D.IsOver 0 s) := by
  classical
  set e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1 with he_def
  have hproj : ∀ t, D 0 t = vertProj (L 0 t) := fun t => hD.1 0 t
  have hsp : ∀ (i j : Fin 1) (s t : ℝ), Diagram.SameParam i j s t ↔ SamePt s t :=
    fun i j s t => ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩
  have hfin0 : ∀ i : Fin 1, i = 0 := fun i => Subsingleton.elim _ _
  have htri : ∀ s t u, D 0 s = D 0 t → D 0 t = D 0 u →
      SamePt s t ∨ SamePt t u ∨ SamePt s u := by
    intro s t u h h'
    have h3 := D.no_triple h h'
    simpa only [hsp] using h3
  have hDper : ∀ {s t}, SamePt s t → D 0 s = D 0 t := fun h => h.apply_eq (D.periodic 0)
  -- bump functions at the parameters `a l`
  have hbump : ∀ l : Fin k, ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ (∀ t, γ (t + 2 * Real.pi) = γ t) ∧
      γ (a l) = 1 ∧ ∀ x ∈ S.filter (fun x => ¬ SamePt x (a l)), γ x = 0 := fun l =>
    exists_bump_of_finset (a l) _ fun x hx => (Finset.mem_filter.1 hx).2
  choose ζ z1 z2 z3 z4 using hbump
  have hζ0 : ∀ l s t, D 0 s = D 0 t → ¬ SamePt s t → ¬ SamePt s (a l) → ζ l s = 0 := by
    intro l s t h hne hsa
    obtain ⟨x, hx, hsx⟩ := hS s t h hne
    rw [hsx.apply_eq (z2 l)]
    exact z4 l x (Finset.mem_filter.2 ⟨hx, fun hxa => hsa (hsx.trans hxa)⟩)
  have hζa : ∀ l j, j ≠ l → ζ l (a j) = 0 := fun l j hjl =>
    hζ0 l (a j) (b j) (hab j).1 (hab j).2 fun h => hjl (hinj j l (hDper h))
  have hζb : ∀ l j, ζ l (b j) = 0 := fun l j =>
    hζ0 l (b j) (a j) (hab j).1.symm (fun h => (hab j).2 h.symm) fun h => by
      have hjl : j = l := hinj j l ((hab j).1.trans (hDper h))
      subst hjl
      exact (hab j).2 h.symm
  have hζc : ∀ l s t, D 0 s = D 0 t → ¬ SamePt s t → (∀ j, D 0 s ≠ D 0 (a j)) → ζ l s = 0 :=
    fun l s t h hne hs => hζ0 l s t h hne fun hsa => hs l (hDper hsa)
  -- the heights removed at the chosen crossings
  set g : ℝ → ℝ := fun t => ∑ l, (L 0 (b l) 2 - L 0 (a l) 2) * ζ l t with hg_def
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun l _ => contDiff_const.mul (z1 l)
  have hgpt : ∀ {s t}, SamePt s t → g s = g t := fun h => sum_mul_eq_of_samePt z2 _ h
  have hga : ∀ j, g (a j) = L 0 (b j) 2 - L 0 (a j) 2 := sum_mul_bump_eq z3 hζa _
  have hgb : ∀ j, g (b j) = 0 := fun j =>
    Finset.sum_eq_zero fun l _ => by rw [hζb, mul_zero]
  have hsum0 : ∀ (u : Fin k → ℝ) (s t : ℝ), D 0 s = D 0 t → ¬ SamePt s t →
      (∀ j, D 0 s ≠ D 0 (a j)) → ∑ l, u l * ζ l s = 0 := fun u s t h hne hs =>
    Finset.sum_eq_zero fun l _ => by rw [hζc l s t h hne hs, mul_zero]
  -- the singular curve
  set κ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => L 0 t + g t • e with hκ_def
  have hκproj : ∀ t, vertProj (κ t) = D 0 t := fun t => by
    rw [hproj]
    exact vertProj_add_smul_single _ _
  have hκh : ∀ t, κ t 2 = L 0 t 2 + g t := fun t => add_smul_single_apply_two _ _
  have hDd : ∀ t, deriv (D 0) t = vertProj (deriv (L 0) t) := fun t => by
    have hDfun : D 0 = fun t => vertProj (L 0 t) := funext hproj
    rw [hDfun]
    exact deriv_vertProj_comp ((L.contDiff 0).differentiable (by simp) t)
  have hκdp : ∀ t, vertProj (deriv κ t) = deriv (D 0) t := fun t => by
    rw [hκ_def, deriv_add_height (L.contDiff 0) hg e t, vertProj_add_smul_single, hDd]
  have hκpt : ∀ {s t}, SamePt s t → κ s = κ t := fun {s t} h => by
    simp only [hκ_def]
    rw [hgpt h, h.apply_eq (L.periodic 0)]
  have hκab : ∀ j, κ (a j) = κ (b j) := fun j =>
    eq_of_vertProj_eq_of_apply_two_eq (by rw [hκproj, hκproj]; exact (hab j).1)
      (by rw [hκh, hκh, hga, hgb]; ring)
  have hκD : ∀ {s t} (r : ℝ), κ s - κ t = r • e → D 0 s = D 0 t := fun {s t} r h => by
    rw [← hκproj, ← hκproj]
    exact (vertProj_eq_iff_sub_eq_smul _ _).2 ⟨r, h⟩
  have hκr : ∀ {s t} {r : ℝ}, κ s - κ t = r • e → κ s = κ t → r = 0 := fun {s t r} h h' => by
    rw [h', sub_self] at h
    exact eq_zero_of_smul_single_eq_zero h.symm
  have hκeq : ∀ s t, κ s = κ t ↔ SamePt s t ∨ ∃ j, IsChordPair a b j s t := by
    intro s t
    constructor
    · intro hst
      by_cases hne : SamePt s t
      · exact Or.inl hne
      right
      have hDst : D 0 s = D 0 t := by rw [← hκproj, ← hκproj, hst]
      by_cases hj : ∃ j, D 0 s = D 0 (a j)
      · obtain ⟨j, hj⟩ := hj
        refine ⟨j, ?_⟩
        rcases htri s (a j) (b j) hj (hab j).1 with h1 | h1 | h1
        · rcases htri t (a j) (b j) (hDst.symm.trans hj) (hab j).1 with h2 | h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · exact absurd h2 (hab j).2
          · exact Or.inl ⟨h1, h2⟩
        · exact absurd h1 (hab j).2
        · rcases htri t (a j) (b j) (hDst.symm.trans hj) (hab j).1 with h2 | h2 | h2
          · exact Or.inr ⟨h1, h2⟩
          · exact absurd h2 (hab j).2
          · exact absurd (h1.trans h2.symm) hne
      · exfalso
        rw [not_exists] at hj
        have hgs : g s = 0 := hsum0 _ s t hDst hne hj
        have hgt : g t = 0 := hsum0 _ t s hDst.symm (fun h => hne h.symm) fun j => hDst ▸ hj j
        have h2 : L 0 s 2 = L 0 t 2 := by
          have h3 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hst
          simp only [hκh, hgs, hgt, add_zero] at h3
          exact h3
        have h3 : L 0 s = L 0 t :=
          eq_of_vertProj_eq_of_apply_two_eq (by rw [← hproj, ← hproj, hDst]) h2
        exact hne (L.injective h3).2
    · rintro (h1 | ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · exact hκpt h1
      · rw [hκpt h1, hκpt h2, hκab]
      · rw [hκpt h1, hκpt h2, hκab]
  have hchord : IsChordParams a b := by
    refine ⟨fun j j' h => hinj j j' (hDper h), fun j j' h => ?_, fun j j' h => ?_⟩
    · exact hinj j j' ((hab j).1.trans ((hDper h).trans (hab j').1.symm))
    · have hjj : j = j' := hinj j j' ((hDper h).trans (hab j').1.symm)
      subst hjj
      exact (hab j).2 h
  have htr : ∀ {s t}, D 0 s = D 0 t → ¬ SamePt s t →
      LinearIndependent ℝ ![vertProj (deriv κ s), vertProj (deriv κ t)] := fun {s t} h hne => by
    rw [hκdp, hκdp]
    exact D.transversal h fun h' => hne ((hsp _ _ _ _).1 h')
  have hκ : IsSingCurve κ a b := by
    refine ⟨(L.contDiff 0).add (hg.smul contDiff_const), fun t h0 => ?_, hκeq, fun j => ?_⟩
    · apply D.deriv_ne_zero 0 t
      rw [← hκdp, h0]
      exact map_zero vertProjL
    · exact linearIndependent_of_vertProj (htr (hab j).1 (hab j).2)
  have he : IsRegularDir κ a b e := by
    refine ⟨fun t => ?_, fun j => ?_, fun s t r hr hst => ?_, fun s j r hr hst => ?_,
      fun s t u r r' hr hr' hrr hst hst' => ?_⟩
    · refine linearIndependent_single_of_vertProj_ne_zero ?_
      rw [hκdp]
      exact D.deriv_ne_zero 0 t
    · exact linearIndependent_single_of_vertProj (htr (hab j).1 (hab j).2)
    · exact linearIndependent_single_of_vertProj
        (htr (hκD r hst) fun h => hr (hκr hst (hκpt h)))
    · rcases htri s (a j) (b j) (hκD r hst) (hab j).1 with h1 | h1 | h1
      · exact hr (hκr hst (hκpt h1))
      · exact (hab j).2 h1
      · exact hr (hκr hst ((hκpt h1).trans (hκab j).symm))
    · rcases htri s t u (hκD r hst) (hκD r' hst') with h1 | h1 | h1
      · exact hr (hκr hst (hκpt h1))
      · exact hr' (hκr hst' (hκpt h1))
      · have h2 : κ s - κ u = (r + r') • e := by
          rw [add_smul, ← hst, ← hst']
          abel
        exact hrr (hκr h2 (hκpt h1))
  -- the singular knot and its push-off along the vertical direction
  have hF := isUnfolding_add_height (hκ.singularLink hchord) (e := e) he z1 z2 z3 hζa hζb
    fun l s t r hr hst' => by
      have hst : κ s - κ t = r • e := hst'
      have hDst : D 0 s = D 0 t := hκD r hst
      have hne : ¬ SamePt s t := fun h => hr (hκr hst (hκpt h))
      refine ⟨hζ0 l s t hDst hne fun hs => ?_,
        hζ0 l t s hDst.symm (fun h => hne h.symm) fun ht => ?_⟩
      · refine he.2.2.2.1 t l (-r) (neg_ne_zero.2 hr) ?_
        rw [← hκpt hs, neg_smul, ← hst]
        abel
      · refine he.2.2.2.1 s l r hr ?_
        rw [← hκpt ht]
        exact hst
  have hT : ∀ (ε : Fin k → Bool) (i : Fin 1) (t : ℝ),
      hF.link (fun j => if ε j then 1 else -1) (MarkedSingularLink.IsUnfolding.corner_ne_zero ε) i t
        =
        κ t + (∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t) • e := fun _ _ _ => rfl
  set T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
    fun ε => hF.link (fun j => if ε j then 1 else -1) (MarkedSingularLink.IsUnfolding.corner_ne_zero
      ε)
    with hT_def
  have hTproj : ∀ ε i t, vertProj (T ε i t) = D 0 t := fun ε i t => by
    rw [hT, vertProj_add_smul_single, hκproj]
  have hTh : ∀ ε i t, T ε i t 2 =
      L 0 t 2 + g t + ∑ l, (if ε l then (1 : ℝ) else -1) * ζ l t := fun ε i t => by
    rw [hT, add_smul_single_apply_two, hκh]
  have hTd : ∀ ε i t, vertProj (deriv (T ε i) t) = deriv (D 0) t := fun ε i t => by
    rw [← deriv_vertProj_comp (((T ε).contDiff i).differentiable (by simp) t)]
    congr 1
    funext s
    exact hTproj ε i s
  have himm : ∀ ε i t, vertProj (deriv (T ε i) t) ≠ 0 := fun ε i t => by
    rw [hTd]
    exact D.deriv_ne_zero 0 t
  have htrans : ∀ ε i j s t, vertProj (T ε i s) = vertProj (T ε j t) →
      ¬ Diagram.SameParam i j s t →
      LinearIndependent ℝ ![vertProj (deriv (T ε i) s), vertProj (deriv (T ε j) t)] := by
    intro ε i j s t h hne
    rw [hTproj, hTproj] at h
    rw [hTd, hTd]
    exact D.transversal h fun h' => hne ((hsp _ _ _ _).2 ((hsp _ _ _ _).1 h'))
  have htriple : ∀ ε i j l s t u, vertProj (T ε i s) = vertProj (T ε j t) →
      vertProj (T ε j t) = vertProj (T ε l u) →
      Diagram.SameParam i j s t ∨ Diagram.SameParam j l t u ∨ Diagram.SameParam i l s u := by
    intro ε i j l s t u h h'
    rw [hTproj, hTproj] at h h'
    simp only [hsp]
    exact htri s t u h h'
  have hD'over : ∀ ε s t, D 0 s = D 0 t → ¬ SamePt s t →
      ((PlaneDiagram.ofLink (T ε) (himm ε) (htrans ε) (htriple ε)).IsOver 0 s ↔
        T ε 0 t 2 < T ε 0 s 2) := fun ε s t h hne =>
    (PlaneDiagram.isProjectionOf_ofLink (T ε) (himm ε) (htrans ε) (htriple ε)).2 0 0 s t
      (by rw [PlaneDiagram.ofLink_apply, PlaneDiagram.ofLink_apply, hTproj, hTproj]; exact h)
      fun h' => hne ((hsp _ _ _ _).1 h')
  refine ⟨hκ.singularLink hchord, T,
    fun ε => PlaneDiagram.ofLink (T ε) (himm ε) (htrans ε) (htriple ε), hF.isUnsignedResolution,
    fun ε => PlaneDiagram.isDiagramOf_ofLink _ _ _ _, fun ε i t => ?_, fun ε j => ?_,
    fun ε s hs => ?_⟩
  · rw [PlaneDiagram.ofLink_apply, hTproj, hfin0 i]
  · rw [hD'over ε (a j) (b j) (hab j).1 (hab j).2, hTh, hTh, hga, hgb, sum_mul_bump_eq z3 hζa,
      Finset.sum_eq_zero fun l _ => by rw [hζb, mul_zero]]
    cases ε j <;> simp
  · by_cases hcr : ∃ t, D 0 s = D 0 t ∧ ¬ SamePt s t
    · obtain ⟨t, hst, hne⟩ := hcr
      have ht : ∀ j, D 0 t ≠ D 0 (a j) := fun j => hst ▸ hs j
      have hne' : ¬ SamePt t s := fun h => hne h.symm
      have hgs : g s = 0 := hsum0 _ s t hst hne hs
      have hgt : g t = 0 := hsum0 _ t s hst.symm hne' ht
      rw [hD'over ε s t hst hne, hD.2 0 0 s t hst fun h' => hne ((hsp _ _ _ _).1 h'), hTh, hTh,
        hsum0 _ s t hst hne hs, hsum0 _ t s hst.symm hne' ht, hgs, hgt, add_zero, add_zero,
        add_zero, add_zero]
    · constructor
      · intro hov
        obtain ⟨j, t, h, hne⟩ := PlaneDiagram.isOver_crossing _ hov
        rw [PlaneDiagram.ofLink_apply, PlaneDiagram.ofLink_apply, hTproj, hTproj] at h
        exact absurd ⟨t, h, fun h' => hne ((hsp _ _ _ _).2 h')⟩ hcr
      · intro hov
        obtain ⟨j, t, h, hne⟩ := D.isOver_crossing hov
        rw [hfin0 j] at h
        exact absurd ⟨t, h, fun h' => hne ((hsp _ _ _ _).2 h')⟩ hcr

/-- **A singular knot from `k` crossings of a diagram.**  Let `(P, o)` be a diagram of the
knot `L` of `ℝ³` and `c j`, `j < k`, different crossings of `P`.  Then there are a singular knot
with `k` double points and a complete resolution `T` of it such that, for every sequence `ε` of
truth values, the code `P` with the crossings `c j`, `ε j` false, changed is a diagram of `T ε`.
This is the converse of `Vassiliev.exists_isDiagramOf_resolution`. -/
theorem exists_singularLink_of_crossings
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {P : PD}
    {o : P.Orientation} (hP : P.IsDiagramOf o L) (c : Fin k → P.Crossing)
    (hc : Function.Injective c) :
    ∃ (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k)
      (T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      K.IsUnsignedResolution T ∧ ∀ ε : Fin k → Bool,
        (P.crossingChanges ((Finset.univ.filter fun j => ε j = false).image c)).IsDiagramOf
          (o.crossingChanges ((Finset.univ.filter fun j => ε j = false).image c)) (T ε) := by
  classical
  obtain ⟨D, ⟨comp, par, hm⟩, L', -, hD⟩ := hP
  have hcomp : ∀ d, comp d = 0 := fun d => Subsingleton.elim _ _
  have hsp : ∀ (i j : Fin 1) (s t : ℝ), Diagram.SameParam i j s t ↔ SamePt s t :=
    fun i j s t => ⟨fun h => h.2, fun h => ⟨Subsingleton.elim _ _, h⟩⟩
  have htri : ∀ s t u, D 0 s = D 0 t → D 0 t = D 0 u →
      SamePt s t ∨ SamePt t u ∨ SamePt s u := by
    intro s t u h h'
    have h3 := D.no_triple h h'
    simpa only [hsp] using h3
  -- the two parameters of a crossing of the code
  have hpt : ∀ x : P.Crossing, D 0 (par (x, 0)) = D 0 (par (x, 1)) ∧
      ¬ SamePt (par (x, 0)) (par (x, 1)) := by
    intro x
    have h1 := hm.2.1 x
    rw [hcomp, hcomp] at h1
    exact ⟨h1.1, fun h => h1.2 ((hsp _ _ _ _).2 h)⟩
  have hcinj : ∀ x y : P.Crossing, D 0 (par (x, 0)) = D 0 (par (y, 0)) → x = y := by
    intro x y h
    refine hm.bijOn.injOn (Set.mem_univ _) (Set.mem_univ _) ?_
    show D (comp (x, 0)) (par (x, 0)) = D (comp (y, 0)) (par (y, 0))
    rw [hcomp, hcomp]
    exact h
  -- the parameters of the upper and of the lower branch at the chosen crossings
  set a : Fin k → ℝ := fun j =>
    if D.IsOver 0 (par (c j, 1)) then par (c j, 1) else par (c j, 0) with ha_def
  set b : Fin k → ℝ := fun j =>
    if D.IsOver 0 (par (c j, 1)) then par (c j, 0) else par (c j, 1) with hb_def
  have haD : ∀ j, D 0 (a j) = D 0 (par (c j, 0)) := by
    intro j
    simp only [ha_def]
    split_ifs
    · exact (hpt _).1.symm
    · rfl
  have hab : ∀ j, D 0 (a j) = D 0 (b j) ∧ ¬ SamePt (a j) (b j) := by
    intro j
    simp only [ha_def, hb_def]
    split_ifs
    · exact ⟨(hpt _).1.symm, fun h => (hpt _).2 h.symm⟩
    · exact hpt _
  have hinj : ∀ j j', D 0 (a j) = D 0 (a j') → j = j' := by
    intro j j' h
    rw [haD, haD] at h
    exact hc (hcinj _ _ h)
  have hS : ∀ s t, D 0 s = D 0 t → ¬ SamePt s t →
      ∃ x ∈ Finset.univ.image par, SamePt s x := by
    intro s t h hne
    have hmem : D 0 s ∈ D.crossings :=
      ⟨0, 0, s, t, rfl, h.symm, fun h' => hne ((hsp _ _ _ _).1 h')⟩
    obtain ⟨x, -, hx⟩ := hm.bijOn.surjOn hmem
    have hx' : D 0 (par (x, 0)) = D 0 s := by
      have h1 : D (comp (x, 0)) (par (x, 0)) = D 0 s := hx
      rwa [hcomp] at h1
    rcases htri s (par (x, 0)) (par (x, 1)) hx'.symm (hpt x).1 with h1 | h1 | h1
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (x, 0)), h1⟩
    · exact absurd h1 (hpt x).2
    · exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (x, 1)), h1⟩
  obtain ⟨K, T, D', hT, hdiag, hfun, hover, hrest⟩ :=
    exists_singularLink_planeDiagram hD a b hab hinj _ hS
  refine ⟨K, T, hT, fun ε =>
    ⟨D' ε, ⟨comp, par, hm.crossingChanges (hfun ε) _ fun x => ?_⟩, hdiag ε⟩⟩
  rw [hcomp]
  by_cases hx : ∃ j, x = c j
  · obtain ⟨j, rfl⟩ := hx
    have hmemS : c j ∉ (Finset.univ.filter fun j => ε j = false).image c ↔ ε j = true := by
      rw [Finset.mem_image]
      constructor
      · intro h
        by_contra h'
        exact h ⟨j, by simpa using h', rfl⟩
      · rintro h ⟨j', hj', hcc⟩
        have hjj := hc hcc
        subst hjj
        simp [h] at hj'
    rw [hmemS]
    by_cases hov : D.IsOver 0 (par (c j, 1))
    · have h1 := hover ε j
      rw [show a j = par (c j, 1) from if_pos hov] at h1
      rw [h1]
      simp [hov]
    · have haj : a j = par (c j, 0) := if_neg hov
      have hxor := (D' ε).isOver_xor (i := 0) (j := 0) (s := par (c j, 1)) (t := a j)
        (by rw [hfun, hfun, haj]; exact (hpt _).1.symm)
        (by rw [haj]; exact fun h => (hpt (c j)).2 ((hsp _ _ _ _).1 h).symm)
      rw [hxor, hover]
      simp [hov]
  · have hmemS : x ∉ (Finset.univ.filter fun j => ε j = false).image c := by
      rw [Finset.mem_image]
      rintro ⟨j, -, rfl⟩
      exact hx ⟨j, rfl⟩
    simp only [hmemS, not_false_eq_true, iff_true]
    refine hrest ε _ fun j h => hx ⟨j, hcinj _ _ ?_⟩
    rw [(hpt x).1, h, haD]

end Vassiliev
