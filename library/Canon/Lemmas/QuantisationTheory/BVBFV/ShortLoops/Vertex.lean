/-
The contributions at the vertex of a short loop, when only the product with its form vanishes.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces
import Canon.Lemmas.QuantisationTheory.BVBFV.ShortLoops.Sign

/-!
# Short loops which contribute zero

At a point of the manifold a short loop with the top form `∑ (-1)^(n + (n+1) deg r) χ_r ∧ χ^r`
contributes zero if this form vanishes there, if the coefficient of the vertex has positive degree,
or if the contraction of the coefficients of degree zero vanishes there.

* `QuantisationTheory.BVBFV.sum_laplacianSign_loopIntegrand_eq_zero`: the pointwise cancellation.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {G : GaugeData n M N} {k : ℕ}
  {V : Interaction n M ι} {l : List (G.variables ι).Point} {v : Fin k}

/-- The value of a form at one point, as a form everywhere if its degree is zero. -/
def frozenForm (q : ℕ) (A : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) (x : M) :
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
  show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from if q = 0 then A else 0

/-- A frozen form is smooth and closed. -/
theorem isSmoothForm_frozenForm_and_extDeriv (q : ℕ)
    (A : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.IsSmoothForm (𝓡∂ (n + 1)) (frozenForm (M := M) q A) ∧
      Manifold.extDeriv (𝓡∂ (n + 1)) (frozenForm (M := M) q A) = 0 := by
  rcases q with _ | q
  · have e : frozenForm (M := M) 0 A = constantForm (A fun i => i.elim0) := by
      funext x
      show (if (0 : ℕ) = 0 then A else 0) = _
      ext u
      rw [if_pos rfl, Subsingleton.elim u fun i => i.elim0]
      rfl
    rw [e]
    exact ⟨isSmoothForm_constantForm _, extDeriv_constantForm _⟩
  · have e : frozenForm (M := M) (q + 1) A = 0 := by
      funext x
      show (if q + 1 = 0 then A else 0) = _
      rw [if_neg (Nat.succ_ne_zero q)]
      rfl
    rw [e]
    refine ⟨Manifold.isSmoothForm_zero, funext fun x => ?_⟩
    have h : Manifold.formInChartB (𝓡∂ (n + 1)) x
        (0 : (x : M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) = fun _ => 0 := by
      funext z; ext u; rfl
    simp only [Manifold.extDeriv, h, Pi.zero_apply]
    simp [extDerivWithin]
    ext u
    simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    rfl

/-- The interaction with the coefficients of degree zero frozen at `z` and no others. -/
@[reducible] def frozenInteraction (V : Interaction n M ι) (z : M) : Interaction n M ι where
  Monomial := V.Monomial
  fintypeMonomial := V.fintypeMonomial
  arity := V.arity
  field := V.field
  coeffDegree := V.coeffDegree
  coeff t := frozenForm (V.coeffDegree t) (V.coeff t z)
  degree_eq := V.degree_eq
  isSmooth t := (isSmoothForm_frozenForm_and_extDeriv (V.coeffDegree t) _).1
  closed t := (isSmoothForm_frozenForm_and_extDeriv (V.coeffDegree t) _).2

variable [Fintype ι] [DecidableEq ι]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- If the contraction of the coefficients of degree zero vanishes at a point, the interaction
frozen there is unimodular. -/
theorem isUnimodular_frozenInteraction (z : M)
    (hz : ∀ w : List (ι ⊕ ι),
      V.loopCoefficient w z (fun i : Fin 0 => (i.elim0 : EuclideanSpace ℝ (Fin (n + 1)))) = 0) :
    (frozenInteraction V z).IsUnimodular := by
  classical
  intro w x q u
  by_cases hq : q = 0
  · subst hq
    rw [Subsingleton.elim u fun i : Fin 0 => (i.elim0 : EuclideanSpace ℝ (Fin (n + 1))), ← hz w]
    unfold Interaction.loopCoefficient
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun σ _ => ?_
    refine if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
    show wedgeValue [(⟨V.coeffDegree t,
      if V.coeffDegree t = 0 then V.coeff t z else 0⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))]
        _ = wedgeValue [V.coeffAt t z] _
    by_cases h : V.coeffDegree t = 0
    · exact congrArg (fun A => wedgeValue [(⟨V.coeffDegree t, A⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1))))] _) (if_pos h)
    · rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum] using h),
        wedgeValue_of_degreeSum_ne (by simpa [degreeSum, Interaction.coeffAt] using h)]
  · unfold Interaction.loopCoefficient
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun σ _ => ite_eq_right_iff.mpr fun _ => mul_eq_zero_of_right _ ?_
    show wedgeValue [(⟨V.coeffDegree t,
      if V.coeffDegree t = 0 then V.coeff t z else 0⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1))))]
        _ = 0
    by_cases h : V.coeffDegree t = 0
    · exact wedgeValue_of_degreeSum_ne (by simpa [degreeSum, h] using fun e => hq e.symm) _
    · exact (congrArg (fun A => wedgeValue [(⟨V.coeffDegree t, A⟩ :
        HomForm (EuclideanSpace ℝ (Fin (n + 1))))] _) (if_neg h)).trans (wedgeValue_eq_zero_of_mem List.mem_cons_self _)

omit [Fintype ι] [DecidableEq ι] in
/-- A configuration of the loop for the interaction is one for the frozen interaction. -/
def frozenConfiguration (z : M) (x : LoopConfiguration V l v) :
    LoopConfiguration (frozenInteraction V z) l v where
  monomial := x.monomial
  component := x.component
  start := x.start
  finish := x.finish
  joins := x.joins
  cuttable := ⟨x.cuttable.forward, x.cuttable.backward, x.cuttable.field_left,
    x.cuttable.field_right,
    fun h h' n₁ n₂ e => by
      have H := x.cuttable.join h h' n₁ n₂ e
      simp only [HalfEdge.CanJoin] at H ⊢
      rcases h with h | h <;> rcases h' with h' | h' <;> exact H,
    fun h a e => by
      have H := x.cuttable.leaf h a e
      simp only [HalfEdge.CanBeLeaf] at H ⊢
      rcases h with h | h <;> exact H,
    x.cuttable.covered⟩

omit [Fintype ι] [DecidableEq ι] in
/-- And conversely. -/
def thawedConfiguration (z : M) (x : LoopConfiguration (frozenInteraction V z) l v) :
    LoopConfiguration V l v where
  monomial := x.monomial
  component := x.component
  start := x.start
  finish := x.finish
  joins := x.joins
  cuttable := ⟨x.cuttable.forward, x.cuttable.backward, x.cuttable.field_left,
    x.cuttable.field_right,
    fun h h' n₁ n₂ e => by
      have H := x.cuttable.join h h' n₁ n₂ e
      simp only [HalfEdge.CanJoin] at H ⊢
      rcases h with h | h <;> rcases h' with h' | h' <;> exact H,
    fun h a e => by
      have H := x.cuttable.leaf h a e
      simp only [HalfEdge.CanBeLeaf] at H ⊢
      rcases h with h | h <;> exact H,
    x.cuttable.covered⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The contraction at one point**: over the changes to a configuration whose coefficient has
degree zero, the coefficients with the signs of the loop add up to zero at a point where the
contraction of the coefficients of degree zero does. -/
theorem sum_loopSign_smul_coeffForm_at (y : LoopConfiguration V l v) (z : M)
    (hq : V.coeffDegree (y.monomial v) = 0)
    (hz : ∀ w : List (ι ⊕ ι),
      V.loopCoefficient w z (fun i : Fin 0 => (i.elim0 : EuclideanSpace ℝ (Fin (n + 1)))) = 0) :
    ∑ t : Σ x, VertexChange x y, signValue t.2.loopSign • t.2.coeffForm z = 0 := by
  classical
  refine Eq.trans ?_ (sum_loopSign_smul_coeffForm (isUnimodular_frozenInteraction z hz)
    (frozenConfiguration z y) z)
  refine Finset.sum_bij' (fun t _ => ⟨frozenConfiguration z t.1,
      ⟨t.2.equiv, t.2.monomial_eq, t.2.val_eq, t.2.map_start, t.2.map_finish, t.2.field_eq,
        t.2.joins_eq⟩⟩)
    (fun t _ => ⟨thawedConfiguration z t.1,
      ⟨t.2.equiv, t.2.monomial_eq, t.2.val_eq, t.2.map_start, t.2.map_finish, t.2.field_eq,
        t.2.joins_eq⟩⟩) (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) fun t _ => ?_
  refine congrArg (signValue t.2.loopSign • ·) ?_
  exact congrArg (castDegree _) (if_pos (t.2.coeffDegree_eq.trans hq)).symm

/-- The representatives of `r` and of its dual at a point, as forms on the model space. -/
def representativePair (r : G.Res) (x : M) : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))) :=
  [⟨G.deg r, show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (G.deg r)]→L[ℝ] ℝ from G.chi r x⟩,
    ⟨n + 1 - G.deg r,
      show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ from G.chiDual r x⟩]

omit [Fintype ι] [DecidableEq ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The summand of `r` in the form of a cut loop is a form on the tangent space at the vertex,
pulled back. -/
theorem wedgeForm_cutForms (y : LoopConfiguration V l v) (r : G.Res) (z : Fin k → M)
    (yb : Fin (boundaryCount G l) → N) :
    wedgeForm (n + 1) [cutFormA z yb (Sum.inl ⟨v, y.start⟩ : HalfEdge V G y.monomial l) r,
        cutFormB z yb (Sum.inl ⟨v, y.finish⟩ : HalfEdge V G y.monomial l) r] =
      (wedgeForm (n + 1) (representativePair r (z v))).compContinuousLinearMap (bulkProjection n v) := by
  ext u
  rw [wedgeForm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    ← wedgeValue_map_comp]
  rfl

omit [Fintype ι] [DecidableEq ι] [IsManifold (𝓡∂ (n + 1)) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- The value at a vector of the product of two representatives at a point. -/
theorem wedgeValue_pair_eq_crossValue (r : G.Res) (x : M) {N' : ℕ}
    (u : Fin N' → EuclideanSpace ℝ (Fin (n + 1))) :
    wedgeValue (representativePair r x) u =
      crossValue (G.chi r x) (G.chiDual r x) (fun i => (u i, u i)) :=
  (crossValue_comp _ _ (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _) u).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The cancellation at the vertex**: if at every point the contraction of the coefficients of
degree zero times the form of the short loop vanishes, then over the changes to a configuration
and the elements of the basis the integrands of the cut loops, with the coefficients of the
Laplacian, add up to zero. -/
theorem sum_laplacianSign_loopIntegrand_eq_zero
    (hloop : ∀ (w : List (ι ⊕ ι)) (x : M) (u : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1))),
      V.loopCoefficient w x (fun i : Fin 0 => (i.elim0 : EuclideanSpace ℝ (Fin (n + 1)))) *
        ∑ r : G.Res, (-1) ^ (n + (n + 1) * G.deg r) *
          crossValue (G.chi r x) (G.chiDual r x) (fun i => (u i, u i)) = 0)
    (hdeg : ∀ r, G.deg r ≤ n + 1) (y : LoopConfiguration V l v) (z : Fin k → M)
    (yb : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    ∑ t : Σ x, VertexChange x y,
      ∑ r, ((laplacianSign G r : ℤ) : ℂ) * loopIntegrand t.1 r z yb w = 0 := by
  classical
  rcases isEmpty_or_nonempty G.Res with hR | ⟨⟨r₀⟩⟩
  · simp
  set σ : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
    ∑ r : G.Res, ((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) •
      wedgeForm (n + 1) (representativePair r (z v))
  have hσ : ∀ u, σ u = ∑ r : G.Res, (-1) ^ (n + (n + 1) * G.deg r) *
      crossValue (G.chi r (z v)) (G.chiDual r (z v)) (fun i => (u i, u i)) := fun u => by
    simp only [σ, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, wedgeForm_apply, wedgeValue_pair_eq_crossValue]
  by_cases hzero : V.coeffDegree (y.monomial v) = 0 ∧ σ ≠ 0
  · obtain ⟨hq, hne⟩ := hzero
    obtain ⟨u, hu⟩ : ∃ u, σ u ≠ 0 := by
      by_contra hc
      exact hne (ContinuousAlternatingMap.ext fun u => not_exists_not.mp hc u)
    have hz : ∀ w', V.loopCoefficient w' (z v)
        (fun i : Fin 0 => (i.elim0 : EuclideanSpace ℝ (Fin (n + 1)))) = 0 := fun w' =>
      (mul_eq_zero.mp (hloop w' (z v) u)).resolve_right (by rwa [hσ] at hu)
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    obtain ⟨C, hC⟩ := exists_loopIntegrand_change hdeg y r
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun t _ => hC t.1 t.2 z yb w, ← Complex.ofReal_sum]
    refine mul_eq_zero_of_right _ (Complex.ofReal_eq_zero.mpr ?_)
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← wedgeValue_smul]
    rw [← wedgeValue_sum,
      show ∑ t : Σ x, VertexChange x y, signValue t.2.loopSign •
          (t.2.coeffForm (z v)).compContinuousLinearMap (bulkProjection n v) =
            (0 : ConfigurationVector n k (boundaryCount G l)
              [⋀^Fin (V.coeffDegree (y.monomial v))]→L[ℝ] ℝ) from
        ContinuousAlternatingMap.ext fun u' => by
          have h := congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1))
            [⋀^Fin (V.coeffDegree (y.monomial v))]→L[ℝ] ℝ => T (bulkProjection n v ∘ u'))
            (sum_loopSign_smul_coeffForm_at y (z v) hq hz)
          simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply] at h ⊢
          exact h]
    exact mul_eq_zero_of_right _ (wedgeValue_eq_zero_of_mem (q := V.coeffDegree (y.monomial v))
      (List.mem_append_right _ List.mem_cons_self) w)
  refine Finset.sum_eq_zero fun t _ => ?_
  obtain ⟨x, c⟩ := t
  obtain ⟨C, hC⟩ := exists_laplacianSign_mul_loopIntegrand hdeg x r₀
  rw [Finset.sum_congr rfl fun r _ => hC r z yb w, ← Complex.ofReal_sum, Complex.ofReal_eq_zero,
    ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ ?_
  simp only [wedgeForm_cutForms]
  set rest := (restSlots x r₀).map (slotHom x.joins z yb)
  have hsmul : ∀ r : G.Res, (-1 : ℝ) ^ (n + (n + 1) * G.deg r) * wedgeValue
      ((⟨n + 1, (wedgeForm (n + 1)
        (representativePair r (z v))).compContinuousLinearMap (bulkProjection n v)⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l))) ::
        ⟨_, (V.coeffAt (x.monomial v) (z v)).2.compContinuousLinearMap (bulkProjection n v)⟩ :: rest) w =
      wedgeValue ([] ++ (⟨n + 1, ((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) • (wedgeForm (n + 1)
        (representativePair r (z v))).compContinuousLinearMap (bulkProjection n v)⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l))) ::
        ⟨_, (V.coeffAt (x.monomial v) (z v)).2.compContinuousLinearMap (bulkProjection n v)⟩ :: rest) w := fun r => by
    rw [wedgeValue_smul]; rfl
  refine (Finset.sum_congr rfl fun r _ => hsmul r).trans ?_
  rw [← wedgeValue_sum, List.nil_append,
    show ∑ r : G.Res, ((-1 : ℝ) ^ (n + (n + 1) * G.deg r)) • (wedgeForm (n + 1)
        (representativePair r (z v))).compContinuousLinearMap
          (bulkProjection n (m := boundaryCount G l) v) =
        σ.compContinuousLinearMap (bulkProjection n v) from
      ContinuousAlternatingMap.ext fun u' => by
        simp [σ, ContinuousAlternatingMap.sum_apply]]
  by_cases hσ0 : σ = 0
  · rw [hσ0]
    exact wedgeValue_eq_zero_of_mem (q := n + 1) (List.mem_cons.mpr (Or.inl (by
      congr 1))) w
  have hpos : V.coeffDegree (x.monomial v) ≠ 0 := fun h =>
    hzero ⟨c.coeffDegree_eq.symm.trans h, hσ0⟩
  refine (wedgeValue_merge [] rest _ _ rfl w).trans ?_
  have h0 : wedgeForm (n + 1 + V.coeffDegree (x.monomial v))
      [(⟨n + 1, σ.compContinuousLinearMap (bulkProjection n v)⟩ :
          HomForm (ConfigurationVector n k (boundaryCount G l))),
        ⟨_, (V.coeffAt (x.monomial v) (z v)).2.compContinuousLinearMap (bulkProjection n v)⟩] = 0 := by
    ext u'
    rw [wedgeForm_apply]
    refine (wedgeValue_map_comp [(⟨n + 1, σ⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))), ⟨_, (V.coeffAt (x.monomial v) (z v)).2⟩]
      (bulkProjection n v) u').trans ?_
    rw [← wedgeForm_apply]
    refine AlternatingMap.map_linearDependent
      (wedgeForm (n + 1 + V.coeffDegree (x.monomial v))
        [(⟨n + 1, σ⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))), ⟨_, (V.coeffAt (x.monomial v) (z v)).2⟩]).toAlternatingMap _
      fun hli => ?_
    have := hli.fintype_card_le_finrank
    simp at this
    omega
  exact wedgeValue_eq_zero_of_mem (q := n + 1 + V.coeffDegree (x.monomial v))
    (List.mem_cons.mpr (Or.inl (congrArg (fun A : ConfigurationVector n k (boundaryCount G l)
      [⋀^Fin (n + 1 + V.coeffDegree (x.monomial v))]→L[ℝ] ℝ => (⟨_, A⟩ : HomForm _)) h0.symm))) w

end QuantisationTheory.BVBFV
