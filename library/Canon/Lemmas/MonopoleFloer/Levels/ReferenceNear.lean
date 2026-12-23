/-
Signs of operators near one time, seen from a reference.
-/
import Canon.Lemmas.MonopoleFloer.Levels.MovingComplexTerms
import Canon.Lemmas.MonopoleFloer.Levels.MovingOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Triangles

/-!
# Signs near one time, seen from a reference

Two limits of operators over the cylinders, `x` and a reference `r`, move along a path of data.  At
one time an invertible operator leads from a complex linear limit to `x`.  At all near times there
is such an operator near it.  Coherent signs are given for each datum.  The signs of these operators
agree, beside the signs of operators from `r` to `x` and the signs of the reference.

The proof goes around the triangle of the reference, the complex linear limit and `x`.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsReferenceSign.eventually_exists_mul_eq`.
-/

open Filter MeasureTheory UniformSpace
open scoped ContDiff Manifold Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {σ : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section Congr

variable {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (A : H ≃L[ℝ] H')
  {R : PathOperator H} {β₀ β₁ : H →L[ℝ] H}

/-- Operators with two limits are carried along. -/
private theorem operatorEquiv_mem_greenOperators {T : PathOperator H}
    (hT : T ∈ greenOperators σ R β₀ β₁) : operatorEquiv A T ∈
      greenOperators σ (operatorEquiv A R) (A.arrowCongr A β₀) (A.arrowCongr A β₁) := by
  obtain ⟨b, h₀, h₁, rfl⟩ := hT
  let c : (H →L[ℝ] H) →L[ℝ] H' →L[ℝ] H' := (A.arrowCongr A).toContinuousLinearMap
  exact ⟨c.compLeftContinuousBounded ℝ b, (c.continuous.tendsto _).comp h₀,
    (c.continuous.tendsto _).comp h₁, operatorEquiv_greenOperator A fun _ => rfl⟩

/-- Operators with two limits are carried back. -/
private theorem mem_greenOperators_of_congr {T : PathOperator H'}
    (hT : T ∈ greenOperators σ (operatorEquiv A R) (A.arrowCongr A β₀) (A.arrowCongr A β₁)) :
    operatorEquiv A.symm T ∈ greenOperators σ R β₀ β₁ := by
  have h1 : operatorEquiv A.symm (operatorEquiv A R) = R := (operatorEquiv A).symm_apply_apply R
  have h2 (β : H →L[ℝ] H) : A.symm.arrowCongr A.symm (A.arrowCongr A β) = β :=
    (A.arrowCongr A).symm_apply_apply β
  have h3 := operatorEquiv_mem_greenOperators A.symm hT
  rwa [h1, h2, h2] at h3

end Congr

/-- The operator `T` for the unknowns of another static operator. -/
private def withUnknowns (R : PathOperator H) (δ : H →L[ℝ] H) {m n : ℕ}
    (T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)) :
    SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ) :=
  T ∘L (greenOperator R (.const ℝ δ)).prodMap (.id ℝ _)

private theorem isInvertible_withUnknowns {R : PathOperator H} {δ : H →L[ℝ] H} {m n : ℕ}
    {T : SquarePaths H × (Fin m → ℝ) →L[ℝ] SquarePaths H × (Fin n → ℝ)} (hT : T.IsInvertible)
    (h : (greenOperator R (.const ℝ δ)).IsInvertible) : (withUnknowns R δ T).IsInvertible :=
  hT.comp (h.prodMap ⟨.refl ℝ _, rfl⟩)

section Families

variable {W : Type*} [TopologicalSpace W] {S : W → Type*} [∀ w, NormedAddCommGroup (S w)]
  [∀ w, InnerProductSpace ℝ (S w)] {A : ∀ w, S w ≃L[ℝ] H} {R : ∀ w, PathOperator (S w)}
  {m n : ℕ}

/-- **Operators move with their limits** and with the Green operator. -/
private theorem exists_continuous_carried (hσ : σ * σ = 1)
    (hR : Continuous fun w => operatorEquiv (A w) (R w)) {β₀ β₁ : ∀ w, S w →L[ℝ] S w}
    (h₀ : Continuous fun w => (A w).arrowCongr (A w) (β₀ w))
    (h₁ : Continuous fun w => (A w).arrowCongr (A w) (β₁ w)) {t : W}
    {T : SquarePaths (S t) × (Fin m → ℝ) →L[ℝ] SquarePaths (S t) × (Fin n → ℝ)}
    (hT : corner T ∈ greenOperators σ (R t) (β₀ t) (β₁ t)) :
    ∃ T' : ∀ w, SquarePaths (S w) × (Fin m → ℝ) →L[ℝ] SquarePaths (S w) × (Fin n → ℝ),
      (Continuous fun w => carried (pathEquiv (A w)) (pathEquiv (A w)) (T' w)) ∧ T' t = T ∧
        ∀ w, corner (T' w) ∈ greenOperators σ (R w) (β₀ w) (β₁ w) := by
  obtain ⟨c, hc₀, hc₁, hc⟩ : corner (carried (pathEquiv (A t)) (pathEquiv (A t)) T) ∈ _ := by
    rw [corner_carried]
    exact operatorEquiv_mem_greenOperators (A t) hT
  obtain ⟨b, hb, h2⟩ := exists_terms hσ h₀ h₁
  let T' (w : W) := withCorner (carried (pathEquiv (A t)) (pathEquiv (A t)) T)
    (greenOperator (operatorEquiv (A w) (R w)) (c + (b w - b t)))
  refine ⟨fun w => carried (pathEquiv (A w)).symm (pathEquiv (A w)).symm (T' w), ?_, ?_,
    fun w => ?_⟩
  · have h3 : Continuous T' := (continuous_withCorner _).comp (continuous_const.add
      (((FloerAnalysis.fibreMul volume 2).continuous.comp
        (continuous_const.add (hb.sub continuous_const))).clm_comp hR))
    exact h3.congr fun w => (carried_symm_carried (a := (pathEquiv (A w)).symm)
      (b := (pathEquiv (A w)).symm) (T' w)).symm
  · have h3 : T' t = carried (pathEquiv (A t)) (pathEquiv (A t)) T := by
      simp only [T']
      rw [sub_self, add_zero, ← hc, withCorner_corner]
    exact (congrArg (carried _ _) h3).trans (carried_symm_carried _)
  · have h4 := hc₀.add ((h2 w).1.sub (h2 t).1)
    have h5 := hc₁.add ((h2 w).2.sub (h2 t).2)
    rw [add_sub_cancel] at h4 h5
    rw [corner_carried, corner_withCorner]
    exact mem_greenOperators_of_congr (A w) ⟨_, h4, h5, rfl⟩

/-- Operators on other unknowns move continuously. -/
private theorem continuous_carried_withUnknowns
    {T : ∀ w, SquarePaths (S w) × (Fin m → ℝ) →L[ℝ] SquarePaths (S w) × (Fin n → ℝ)}
    (hT : Continuous fun w => carried (pathEquiv (A w)) (pathEquiv (A w)) (T w))
    (hR : Continuous fun w => operatorEquiv (A w) (R w)) {δ : ∀ w, S w →L[ℝ] S w}
    (hδ : Continuous fun w => (A w).arrowCongr (A w) (δ w)) :
    Continuous fun w => carried (pathEquiv (A w)) (pathEquiv (A w))
      (withUnknowns (R w) (δ w) (T w)) := by
  have h1 := hT.clm_comp ((continuous_greenOperator_const hR hδ).prod_mapL ℝ
    (continuous_const (y := ContinuousLinearMap.id ℝ (Fin m → ℝ))))
  refine h1.congr fun w => ContinuousLinearMap.ext fun ⟨f, c⟩ => ?_
  obtain ⟨f, rfl⟩ := (pathEquiv (A w)).surjective f
  have h2 := operatorEquiv_greenOperator (A w) (R := R w) (b := .const ℝ (δ w))
    (b' := .const ℝ ((A w).arrowCongr (A w) (δ w))) fun _ => rfl
  rw [← h2]
  simp [withUnknowns, carried, operatorEquiv_apply_pathEquiv]

end Families

section Near

variable {W : Type*} [TopologicalSpace W] {S : W → Type*} [∀ w, NormedAddCommGroup (S w)]
  [∀ w, InnerProductSpace ℝ (S w)] {A : ∀ w, S w ≃L[ℝ] H} {t : W} {ε : ℝ}

/-- Invertible static operators at near points. -/
private theorem eventually_isInvertible_greenOperator [CompleteSpace H]
    {R : ∀ w, PathOperator (S w)} (hR : Continuous fun w => operatorEquiv (A w) (R w))
    {β : ∀ w, S w →L[ℝ] S w} (hβ : Continuous fun w => (A w).arrowCongr (A w) (β w))
    (h : (greenOperator (R t) (.const ℝ (β t))).IsInvertible) :
    ∀ᶠ w in 𝓝 t, (greenOperator (R w) (.const ℝ (β w))).IsInvertible := by
  filter_upwards [(continuous_greenOperator_const hR hβ).continuousAt.eventually
    (isInvertible_greenOperator_congr (A t) h).eventually_nhds] with w ⟨e, he⟩
  rw [← operatorEquiv_greenOperator (A w) (b := .const ℝ (β w)) fun _ => rfl] at he
  refine ⟨((pathEquiv (A w)).trans e).trans (pathEquiv (A w)).symm, ContinuousLinearMap.ext fun f =>
    (pathEquiv (A w)).symm_apply_eq.2 ((DFunLike.congr_fun he _).trans
      (operatorEquiv_apply_pathEquiv (A w) f))⟩

variable {C : ∀ w, S w ≃L[ℝ] S t} (hC : ∀ w x, A t (C w x) = A w x) (hε : 0 < ε)

include hC hε

/-- Terms at near points. -/
private theorem eventually_norm_arrowCongr_sub_le {β : ∀ w, S w →L[ℝ] S w}
    (hβ : Continuous fun w => (A w).arrowCongr (A w) (β w)) :
    ∀ᶠ w in 𝓝 t, ‖(C w).arrowCongr (C w) (β w) - β t‖ ≤ ε := by
  have h1 := (((A t).arrowCongr (A t)).symm.continuous.tendsto _).comp (hβ.tendsto t)
  rw [ContinuousLinearEquiv.symm_apply_apply] at h1
  filter_upwards [h1.eventually (Metric.closedBall_mem_nhds _ hε)] with w hw
  obtain h2 : C w = (A w).trans (A t).symm :=
    ContinuousLinearEquiv.ext (funext fun x => (A t).eq_symm_apply.2 (hC w x))
  rw [h2]
  exact mem_closedBall_iff_norm.1 hw

/-- Operators at near points. -/
private theorem eventually_norm_carried_sub_le [CompleteSpace H] {m n : ℕ}
    {T : ∀ w, SquarePaths (S w) × (Fin m → ℝ) →L[ℝ] SquarePaths (S w) × (Fin n → ℝ)}
    (hT : Continuous fun w => carried (pathEquiv (A w)) (pathEquiv (A w)) (T w))
    (h : (T t).IsInvertible) : ∀ᶠ w in 𝓝 t, (T w).IsInvertible ∧
      ‖carried (pathEquiv (C w)) (pathEquiv (C w)) (T w) - T t‖ ≤ ε := by
  have h1 := (continuous_const (y := (pathEquiv (A t)).symm.toContinuousLinearMap.prodMap
    (.id ℝ (Fin n → ℝ)))).clm_comp (hT.clm_comp (continuous_const
      (y := (pathEquiv (A t)).toContinuousLinearMap.prodMap (.id ℝ (Fin m → ℝ)))))
  have h2 (w) : pathEquiv (C w) = (pathEquiv (A w)).trans (pathEquiv (A t)).symm := by
    refine ContinuousLinearEquiv.ext (funext fun f => (pathEquiv (A t)).eq_symm_apply.2 (Lp.ext ?_))
    filter_upwards [coeFn_pathEquiv (A t) (pathEquiv (C w) f), coeFn_pathEquiv (C w) f,
      coeFn_pathEquiv (A w) f] with v h3 h4 h5
    rw [h3, h4, hC]
    exact h5.symm
  have h3 := h1.tendsto' t (T t) (by ext x <;> simp [carried])
  have h4 : Tendsto (fun w => carried (pathEquiv (C w)) (pathEquiv (C w)) (T w)) (𝓝 t) (𝓝 (T t)) :=
    h3.congr fun w => by
      rw [h2]
      ext x <;> simp [carried]
  filter_upwards [h4 (Metric.closedBall_mem_nhds (T t) hε), hT.continuousAt.eventually
    (isInvertible_carried h).eventually_nhds] with w h5 h6
  have h7 := isInvertible_carried (a := (pathEquiv (A w)).symm) (b := (pathEquiv (A w)).symm) h6
  rw [carried_symm_carried] at h7
  exact ⟨h7, mem_closedBall_iff_norm.1 h5⟩

end Near

/-- **Signs around a triangle** of limits in isomorphic spaces. -/
private theorem mul_eq_of_carried [CompleteSpace H] {hσ : σ * σ = 1} {S : unitInterval → Type*}
    [∀ z, NormedAddCommGroup (S z)] [∀ z, InnerProductSpace ℝ (S z)] [∀ z, CompleteSpace (S z)]
    {A : ∀ z, S z ≃L[ℝ] H} {R : ∀ z, PathOperator (S z)}
    (hR : Continuous fun z => operatorEquiv (A z) (R z)) (hG : ∀ z, IsGreen (R z))
    {𝓛 : unitInterval → Type*} {β : ∀ z, 𝓛 z → S z →L[ℝ] S z} {i j k : ∀ z, 𝓛 z}
    (hi : Continuous fun z => (A z).arrowCongr (A z) (β z (i z)))
    (hj : Continuous fun z => (A z).arrowCongr (A z) (β z (j z)))
    (hk : Continuous fun z => (A z).arrowCongr (A z) (β z (k z)))
    (h : ∀ z l, (greenOperator (R z) (.const ℝ (β z l - β z (i z)))).IsInvertible)
    {τ : 𝓛 0 → 𝓛 0 → BorderFunction (SquarePaths (S 0)) (SquarePaths (S 0))}
    (hτ : IsGreenLine hσ (R 0) (fun l => β 0 l - β 0 (i 0)) τ)
    {τ' : 𝓛 1 → 𝓛 1 → BorderFunction (SquarePaths (S 1)) (SquarePaths (S 1))}
    (hτ' : IsGreenLine hσ (R 1) (fun l => β 1 l - β 1 (i 1)) τ') {m n m' n' m'' n'' : ℕ}
    {T : ∀ z, SquarePaths (S z) × (Fin m → ℝ) →L[ℝ] SquarePaths (S z) × (Fin n → ℝ)}
    {T' : ∀ z, SquarePaths (S z) × (Fin m' → ℝ) →L[ℝ] SquarePaths (S z) × (Fin n' → ℝ)}
    {T'' : ∀ z, SquarePaths (S z) × (Fin m'' → ℝ) →L[ℝ] SquarePaths (S z) × (Fin n'' → ℝ)}
    (hT : Continuous fun z => carried (pathEquiv (A z)) (pathEquiv (A z)) (T z))
    (hT' : Continuous fun z => carried (pathEquiv (A z)) (pathEquiv (A z)) (T' z))
    (hT'' : Continuous fun z => carried (pathEquiv (A z)) (pathEquiv (A z)) (T'' z))
    (h01 : ∀ z, corner (T z) ∈ greenHull σ (R z) 0 (β z (j z) - β z (i z)))
    (h12 : ∀ z, corner (T' z) ∈
      greenHull σ (R z) (β z (j z) - β z (i z)) (β z (k z) - β z (i z)))
    (h02 : ∀ z, corner (T'' z) ∈ greenHull σ (R z) 0 (β z (k z) - β z (i z)))
    (i01 : ∀ z, (T z).IsInvertible) (i12 : ∀ z, (T' z).IsInvertible)
    (i02 : ∀ z, (T'' z).IsInvertible) {a a' u u' : ℤ} (ha : τ (j 0) (k 0) (T' 0) = a)
    (ha' : τ' (j 1) (k 1) (T' 1) = a') (hu : u * u = 1)
    (hu' : τ (i 0) (j 0) (T 0) * τ' (i 1) (j 1) (T 1) = u * u') :
    a * (τ (i 0) (k 0) (T'' 0) * u) = a' * (τ' (i 1) (k 1) (T'' 1) * u') := by
  have h1 {p q : ℕ} (z) {β₀ β₁ : S z →L[ℝ] S z}
      {T : SquarePaths (S z) × (Fin p → ℝ) →L[ℝ] SquarePaths (S z) × (Fin q → ℝ)}
      (h : corner T ∈ greenHull σ (R z) β₀ β₁) :
      corner (carried (pathEquiv (A z)) (pathEquiv (A z)) T) ∈ greenHull σ
        (operatorEquiv (A z) (R z)) ((A z).arrowCongr (A z) β₀) ((A z).arrowCongr (A z) β₁) := by
    rw [corner_carried, ← carriedClass_greenHull]
    exact comp_comp_mem_carriedClass h
  have h2 (z) : (0 : S z →L[ℝ] S z) = β z (i z) - β z (i z) := (sub_self _).symm
  let f (z) : Fin 3 → 𝓛 z := ![i z, j z, k z]
  have hf (l) : Continuous fun z => (A z).arrowCongr (A z) (β z (f z l)) := by
    fin_cases l
    exacts [hi, hj, hk]
  have h3 := IsGreenLine.mul_mul_eq_of_path
    (β := fun z l => (A z).arrowCongr (A z) (β z (f z l) - β z (i z)))
    hR (fun z => (hG z).congr (A z)) (fun l => ((hf l).sub hi).congr fun z => (map_sub _ _ _).symm)
    (fun z l => isInvertible_greenOperator_congr (A z) (h z (f z l))) ((hτ.comp (f 0)).congr (A 0))
    ((hτ'.comp (f 1)).congr (A 1)) hT hT' hT'' (fun z => h1 z (h2 z ▸ h01 z))
    (fun z => h1 z (h12 z)) (fun z => h1 z (h2 z ▸ h02 z)) (fun z => isInvertible_carried (i01 z))
    (fun z => isInvertible_carried (i12 z)) fun z => isInvertible_carried (i02 z)
  simp only [BorderFunction.carried_apply] at h3
  have h4 : τ (i 0) (j 0) (T 0) * a * τ (i 0) (k 0) (T'' 0) =
      τ' (i 1) (j 1) (T 1) * a' * τ' (i 1) (k 1) (T'' 1) := ha ▸ ha' ▸ h3
  have h5 := (hτ.isSignedLine.orients (i 0) (j 0)).mul_self (h2 0 ▸ h01 0) (i01 0)
  linear_combination u * τ (i 0) (j 0) (T 0) * h4 - a * τ (i 0) (k 0) (T'' 0) * u * h5 +
    a' * τ' (i 1) (k 1) (T'' 1) * (u * hu' + u' * hu)

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Unknowns

variable {X F P U W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup U]
  [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] {a a' : X ≃L[ℝ] P} {b : F ≃L[ℝ] P}
  {G : P →L[ℝ] P} (hG : ∀ x, G (a x) = a' x) {S : P × U →L[ℝ] P × W}

/-- Values of an operator which is carried back. -/
private theorem eq_carried_symm {x : X} {y : P} (hy : a' x = y) (c : U) :
    S (y, c) = (b (carried a'.symm b.symm S (x, c)).1, (carried a'.symm b.symm S (x, c)).2) := by
  simp [carried, hy]

include hG

/-- Other unknowns. -/
private theorem corner_comp_mem {𝒟 : Set (X →L[ℝ] F)} (hS : corner S ∈ carriedClass a' b 𝒟) :
    corner (S ∘L G.prodMap (.id ℝ U)) ∈ carriedClass a b 𝒟 := by
  have h : b.symm.toContinuousLinearMap ∘L corner (S ∘L G.prodMap (.id ℝ U)) ∘L
      a.toContinuousLinearMap = b.symm.toContinuousLinearMap ∘L corner S ∘L
        a'.toContinuousLinearMap := by
    ext x
    simp [hG]
  exact (congrArg (· ∈ 𝒟) h).mpr hS

/-- Values of an operator with other unknowns. -/
private theorem comp_apply_eq {x : X} {y : P} (hy : a x = y) (c : U) :
    (S ∘L G.prodMap (.id ℝ U)) (y, c) =
      (b (carried a'.symm b.symm S (x, c)).1, (carried a'.symm b.symm S (x, c)).2) :=
  eq_carried_symm (y := G y) (by rw [← hG, hy]) c

end Unknowns

namespace SliceDatum

variable {D : SliceDatum} {β β' : D.ZeroTerm} {ρ : D.LimitSigns} {τ τ' : D.PathSigns}
  {s t : D.Limit} {p q : ℕ}
  {S : SquarePaths (Completion (SmoothSection D.pairs)) × (Fin p → ℝ) →L[ℝ]
    SquarePaths (Completion (SmoothSection D.pairs)) × (Fin q → ℝ)}
  (hβ : (D.line (.const ℝ β)).IsInvertible) (hβ' : (D.line (.const ℝ β')).IsInvertible)

include hβ in
/-- Invertible static operators on paths are invertible over the cylinder. -/
private theorem isInvertible_line_of_green
    (h : (greenOperator (D.green β) (.const ℝ (β' - β))).IsInvertible) :
    (D.line (.const ℝ β')).IsInvertible := by
  obtain ⟨e, he⟩ := h
  exact ⟨((jetPaths hβ).trans e).trans D.valuePaths.symm, ContinuousLinearMap.ext fun J =>
    D.valuePaths.symm_apply_eq.2 ((DFunLike.congr_fun he _).trans ((congrArg _
      (jetPaths_apply hβ J)).trans (greenOperator_green hβ (.const ℝ β') J)))⟩

include hβ hβ'

/-- The unknowns for two constant terms. -/
private theorem greenOperator_jetPaths (J : D.spinc.pairs.jets) :
    greenOperator (D.green β) (.const ℝ (β' - β)) (jetPaths hβ J) = jetPaths hβ' J := by
  rw [jetPaths_apply, jetPaths_apply]
  exact greenOperator_green hβ (.const ℝ β') J

/-- Operators with another limit as the base. -/
private theorem corner_withUnknowns_mem
    (hS : corner S ∈ greenOperators (-1) (D.green β') (s.term - β') (t.term - β')) :
    corner (withUnknowns (D.green β) (β' - β) S) ∈
      greenOperators (-1) (D.green β) (s.term - β) (t.term - β) := by
  rw [← carriedClass_lines hβ' (by norm_num)] at hS
  rw [← carriedClass_lines hβ (by norm_num)]
  exact corner_comp_mem (greenOperator_jetPaths hβ hβ') hS

/-- **The signs with another limit as the base.** -/
private theorem IsPathLine.apply_withUnknowns (h : IsPathLine β ρ τ) (h' : IsPathLine β' ρ τ')
    (hS : corner S ∈ greenOperators (-1) (D.green β') (s.term - β') (t.term - β'))
    (hi : S.IsInvertible) : τ s t (withUnknowns (D.green β) (β' - β) S) = τ' s t S := by
  rw [← carriedClass_lines hβ' (by norm_num)] at hS
  have h1 := corner_carried_symm_mem hS
  have h2 : (carried (jetPaths hβ').symm D.valuePaths.symm S).IsInvertible :=
    isInvertible_carried hi
  have h3 := h'.apply_eq h1 h2 (S' := S) fun J c => eq_carried_symm (jetPaths_apply hβ' J) c
  have h4 := h.apply_eq h1 h2 (S' := withUnknowns (D.green β) (β' - β) S) fun J c =>
    comp_apply_eq (greenOperator_jetPaths hβ hβ') (jetPaths_apply hβ J) c
  exact h4.2.trans h3.2.symm

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}

/-- **Signs around a triangle** of limits which move with the data. -/
private theorem mul_eq_of_isMovingLimit {s : unitInterval → V} (hs : Continuous s)
    {i j k : ∀ v, (P.datum (s v)).Limit} (hi : P.IsMovingLimit s i) (hj : P.IsMovingLimit s j)
    (hk : P.IsMovingLimit s k) {ρ : (P.datum (s 0)).LimitSigns} {ρ' : (P.datum (s 1)).LimitSigns}
    {τ : (P.datum (s 0)).PathSigns} {τ' : (P.datum (s 1)).PathSigns}
    (hτ : SliceDatum.IsPathLine (i 0).term ρ τ) (hτ' : SliceDatum.IsPathLine (i 1).term ρ' τ')
    {m n m' n' m'' n'' : ℕ}
    {T : ∀ v, SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin n → ℝ)}
    {T' : ∀ v, SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin m' → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin n' → ℝ)}
    {T'' : ∀ v, SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) ×
      (Fin m'' → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) ×
        (Fin n'' → ℝ)}
    (hT : P.IsMovingOperator s i j T) (hT'' : P.IsMovingOperator s i k T'')
    (hT' : Continuous fun v =>
      carried (pathEquiv (P.sliceChange (s v) 0)) (pathEquiv (P.sliceChange (s v) 0)) (T' v))
    (h12 : ∀ v, corner (T' v) ∈ greenHull (-1) ((P.datum (s v)).green (i v).term)
      ((j v).term - (i v).term) ((k v).term - (i v).term)) (i12 : ∀ v, (T' v).IsInvertible)
    {a a' u u' : ℤ} (ha : τ (j 0) (k 0) (T' 0) = a) (ha' : τ' (j 1) (k 1) (T' 1) = a')
    (hu : u * u = 1) (hu' : τ (i 0) (j 0) (T 0) * τ' (i 1) (j 1) (T 1) = u * u') :
    a * (τ (i 0) (k 0) (T'' 0) * u) = a' * (τ' (i 1) (k 1) (T'' 1) * u') :=
  mul_eq_of_carried (P.continuous_green 0 hs hi fun v => (i v).isInvertible_line)
    (fun v => SliceDatum.isGreen_green (i v).isInvertible_line) hi hj hk (fun v l =>
      MetricBundle.isInvertible_greenOperator
        (Ψ := (P.datum (s v)).metric.cylinderEnd 1 (by norm_num)) (i v).isInvertible_line
        l.isInvertible_line) hτ.isGreenLine hτ'.isGreenLine hT.continuous hT' hT''.continuous
    hT.corner_mem h12 hT''.corner_mem hT.isInvertible i12 hT''.isInvertible ha ha' hu hu'

/-- **Signs beside a reference** along a path. -/
private theorem IsReferenceSign.mul_eq_of_path {s : unitInterval → V} (hs : Continuous s)
    {x r : ∀ v, (P.datum (s v)).Limit} (hx : P.IsMovingLimit s x) (hr : P.IsMovingLimit s r)
    {u : ∀ v, (P.datum (s v)).LimitSigns → ℤ} (hu : P.IsReferenceSign s r u) {m n : ℕ}
    {T : ∀ v, SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin n → ℝ)}
    (hT : P.IsMovingOperator s r x T) {y : ∀ v, (P.datum (s v)).ComplexTerm}
    (hy : P.IsMovingLimit s fun v => .inr (y v)) {p q : ℕ}
    {S : ∀ v, SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin q → ℝ)}
    (hSc : Continuous fun v =>
      carried (pathEquiv (P.sliceChange (s v) 0)) (pathEquiv (P.sliceChange (s v) 0)) (S v))
    (hS : ∀ v, corner (S v) ∈
      greenOperators (-1) ((P.datum (s v)).green (x v).term) ((y v).1 - (x v).term) 0)
    (hSi : ∀ v, (S v).IsInvertible) {ρ : (P.datum (s 0)).LimitSigns}
    {ρ' : (P.datum (s 1)).LimitSigns} (hρ : (P.datum (s 0)).IsLimitLine ρ)
    (hρ' : (P.datum (s 1)).IsLimitLine ρ') {τ τ₁ : (P.datum (s 0)).PathSigns}
    {τ' τ₁' : (P.datum (s 1)).PathSigns} (hτ : SliceDatum.IsPathLine (r 0).term ρ τ)
    (hτ₁ : SliceDatum.IsPathLine (x 0).term ρ τ₁) (hτ' : SliceDatum.IsPathLine (r 1).term ρ' τ')
    (hτ₁' : SliceDatum.IsPathLine (x 1).term ρ' τ₁') :
    τ₁ (.inr (y 0)) (x 0) (S 0) * (τ (r 0) (x 0) (T 0) * u 0 ρ) =
      τ₁' (.inr (y 1)) (x 1) (S 1) * (τ' (r 1) (x 1) (T 1) * u 1 ρ') := by
  obtain ⟨m', n', U, hU⟩ := P.exists_isMovingOperator hs hr hy
  have hd : Continuous fun v => (P.sliceChange (s v) 0).arrowCongr (P.sliceChange (s v) 0)
      ((x v).term - (r v).term) := (hx.sub hr).congr fun v => (map_sub _ _ _).symm
  have hi (v) := (r v).isInvertible_line
  have h2 (v) : corner (S v) ∈ greenOperators (-1) ((P.datum (s v)).green (x v).term)
      (SliceDatum.Limit.term (.inr (y v)) - (x v).term) ((x v).term - (x v).term) := by
    rw [sub_self]
    exact hS v
  exact mul_eq_of_isMovingLimit hs hr hy hx hτ hτ' hU hT
    (continuous_carried_withUnknowns hSc (P.continuous_green 0 hs hr hi) hd)
    (fun v => subset_hull _
      (SliceDatum.corner_withUnknowns_mem (hi v) (x v).isInvertible_line (h2 v)))
    (fun v => isInvertible_withUnknowns (hSi v) (MetricBundle.isInvertible_greenOperator
      (Ψ := (P.datum (s v)).metric.cylinderEnd 1 (by norm_num)) (hi v) (x v).isInvertible_line))
    (hτ.apply_withUnknowns (hi 0) (x 0).isInvertible_line hτ₁ (h2 0) (hSi 0))
    (hτ'.apply_withUnknowns (hi 1) (x 1).isInvertible_line hτ₁' (h2 1) (hSi 1)) (hu.mul_self hρ)
    (hu.mul_eq_mul continuous_id hy hU hρ hρ' hτ hτ')

/-- The complex linear part of a complex linear term. -/
private theorem linearPart_eq {D : SliceDatum} {b c : D.ZeroTerm} (hb : D.IsComplexTerm b)
    (hc : D.IsComplexTerm c) : D.isComplexField.linearPart b c = c := by
  have h1 (x) : D.isComplexField.term (D.isComplexField.term x) = -x :=
    DFunLike.congr_fun D.isComplexField.term_comp_term x
  refine ContinuousLinearMap.ext fun x => ?_
  have h2 : (c - b) (D.isComplexField.term x) = D.isComplexField.term ((c - b) x) :=
    CarriesTerm.sub_apply hc hb x
  rw [D.isComplexField.linearPart_apply, ← sub_apply, h2, h1, sub_apply]
  module

/-- Complex linear terms which move continuously. -/
private theorem exists_isComplexTerm {W : Type*} [TopologicalSpace W] {s : W → V}
    (hs : Continuous s) {t : W} {y : (P.datum (s t)).ZeroTerm}
    (hy : (P.datum (s t)).IsComplexTerm y) : ∃ b : ∀ w, (P.datum (s w)).ZeroTerm,
      (∀ w, (P.datum (s w)).IsComplexTerm (b w)) ∧
      (Continuous fun w => (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0) (b w)) ∧
        b t = y := by
  let E (w) := (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0)
  let b₀ (w) : (P.datum (s w)).ComplexTerm := Classical.arbitrary _
  refine ⟨fun w => (P.datum (s w)).isComplexField.linearPart (b₀ w).1 ((E w).symm (E t y)),
    fun w => (P.datum (s w)).isComplexField.isLinearTerm_linearPart (b₀ w).2.1 _,
      P.continuous_linearPart 0 hs ?_ fun w => (b₀ w).2.1, ?_⟩
  · exact continuous_const.congr fun w => ((E w).apply_symm_apply (E t y)).symm
  · exact (congrArg _ ((E t).symm_apply_apply y)).trans (linearPart_eq (b₀ t).2.1 hy)

/-- Operators to a limit which moves with the data. -/
private theorem exists_continuous_operator {W : Type*} [TopologicalSpace W] {s : W → V}
    (hs : Continuous s) {x : ∀ w, (P.datum (s w)).Limit} (hx : P.IsMovingLimit s x)
    {b : ∀ w, (P.datum (s w)).ZeroTerm}
    (hb : Continuous fun w => (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0) (b w))
    {t : W} {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) ((P.datum (s t)).green (x t).term) (b t - (x t).term) 0) :
    ∃ S' : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin q → ℝ),
      (Continuous fun w =>
        carried (pathEquiv (P.sliceChange (s w) 0)) (pathEquiv (P.sliceChange (s w) 0)) (S' w)) ∧
      S' t = S ∧ ∀ w, corner (S' w) ∈
        greenOperators (-1) ((P.datum (s w)).green (x w).term) (b w - (x w).term) 0 :=
  exists_continuous_carried (S := fun w => Completion (SmoothSection (P.datum (s w)).pairs))
    (A := fun w => P.sliceChange (s w) 0) (R := fun w => (P.datum (s w)).green (x w).term)
    (β₀ := fun w => b w - (x w).term) (β₁ := fun _ => 0) (by norm_num)
    (P.continuous_green 0 hs hx fun w => (x w).isInvertible_line)
    ((hb.sub hx).congr fun w => (map_sub _ _ _).symm)
    (continuous_const.congr fun w => (map_zero _).symm) hS

/-- Terms near an invertible one. -/
private theorem eventually_isInvertible_line {W : Type*} [TopologicalSpace W] {s : W → V}
    (hs : Continuous s) {x : ∀ w, (P.datum (s w)).Limit} (hx : P.IsMovingLimit s x)
    {b : ∀ w, (P.datum (s w)).ZeroTerm}
    (hb : Continuous fun w => (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0) (b w))
    {t : W} (h : ((P.datum (s t)).line (.const ℝ (b t))).IsInvertible) :
    ∀ᶠ w in 𝓝 t, ((P.datum (s w)).line (.const ℝ (b w))).IsInvertible :=
  (eventually_isInvertible_greenOperator (S := fun w => Completion (SmoothSection
    (P.datum (s w)).pairs)) (A := fun w => P.sliceChange (s w) 0)
    (R := fun w => (P.datum (s w)).green (x w).term) (β := fun w => b w - (x w).term)
    (P.continuous_green 0 hs hx fun w => (x w).isInvertible_line)
    ((hb.sub hx).congr fun w => (map_sub _ _ _).symm) (MetricBundle.isInvertible_greenOperator
      (Ψ := (P.datum (s t)).metric.cylinderEnd 1 (by norm_num)) (x t).isInvertible_line h)).mono
    fun w => SliceDatum.isInvertible_line_of_green (x w).isInvertible_line

/-- Terms and operators near invertible ones. -/
private theorem eventually_isInvertible {W : Type*} [TopologicalSpace W] {s : W → V}
    (hs : Continuous s) {x : ∀ w, (P.datum (s w)).Limit} (hx : P.IsMovingLimit s x)
    {b : ∀ w, (P.datum (s w)).ZeroTerm}
    (hb : Continuous fun w => (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0) (b w))
    {p q : ℕ}
    {S : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin q → ℝ)}
    (hS : Continuous fun w =>
      carried (pathEquiv (P.sliceChange (s w) 0)) (pathEquiv (P.sliceChange (s w) 0)) (S w)) {t : W}
    {y : (P.datum (s t)).ZeroTerm} (hy : b t = y)
    (h : ((P.datum (s t)).line (.const ℝ y)).IsInvertible)
    {S₀ : SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin q → ℝ)}
    (hS₀ : S t = S₀) (hi : S₀.IsInvertible) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 t, (((P.datum (s w)).line (.const ℝ (b w))).IsInvertible ∧ (S w).IsInvertible) ∧
        ‖(P.sliceChange (s w) (s t)).arrowCongr (P.sliceChange (s w) (s t)) (b w) - y‖ ≤ ε ∧
        ‖carried (pathEquiv (P.sliceChange (s w) (s t))) (pathEquiv (P.sliceChange (s w) (s t)))
          (S w) - S₀‖ ≤ ε := by
  subst hy hS₀
  have h1 := eventually_norm_arrowCongr_sub_le (A := fun w => P.sliceChange (s w) 0)
    (C := fun w => P.sliceChange (s w) (s t))
    (fun w => P.sliceChange_sliceChange (s w) (s t) 0) hε hb
  have h2 := eventually_norm_carried_sub_le (A := fun w => P.sliceChange (s w) 0)
    (C := fun w => P.sliceChange (s w) (s t))
    (fun w => P.sliceChange_sliceChange (s w) (s t) 0) hε hS hi
  exact ((eventually_isInvertible_line hs hx hb h).and (h1.and h2)).mono fun w h =>
    ⟨⟨h.1, h.2.2.1⟩, h.2.1, h.2.2.2⟩

/-- **Signs beside a reference** at two points which are joined by a path. -/
private theorem IsReferenceSign.mul_eq_of_joined {W : Type*} [TopologicalSpace W] {s : W → V}
    (hs : Continuous s) {x r : ∀ w, (P.datum (s w)).Limit} (hx : P.IsMovingLimit s x)
    (hr : P.IsMovingLimit s r) {u : ∀ w, (P.datum (s w)).LimitSigns → ℤ}
    (hu : P.IsReferenceSign s r u) {m n : ℕ}
    {T : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin n → ℝ)}
    (hT : P.IsMovingOperator s r x T) {b : ∀ w, (P.datum (s w)).ZeroTerm}
    (hb : Continuous fun w => (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0) (b w))
    {p q : ℕ}
    {S : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin q → ℝ)}
    (hSc : Continuous fun w =>
      carried (pathEquiv (P.sliceChange (s w) 0)) (pathEquiv (P.sliceChange (s w) 0)) (S w))
    (hS : ∀ w, corner (S w) ∈
      greenOperators (-1) ((P.datum (s w)).green (x w).term) (b w - (x w).term) 0)
    {ℓ : unitInterval → W} (hℓ : Continuous ℓ)
    (hi : ∀ z, ((P.datum (s (ℓ z))).IsComplexTerm (b (ℓ z)) ∧
      ((P.datum (s (ℓ z))).line (.const ℝ (b (ℓ z)))).IsInvertible) ∧ (S (ℓ z)).IsInvertible)
    {v t : W} (hv : ℓ 0 = v) (ht : ℓ 1 = t) {y : (P.datum (s v)).ComplexTerm} (hy : b v = y.1)
    {y' : (P.datum (s t)).ComplexTerm} (hy' : b t = y'.1)
    {S₀ : SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin q → ℝ)}
    (hS₀ : S t = S₀) {ρ : (P.datum (s v)).LimitSigns}
    {ρ' : (P.datum (s t)).LimitSigns} (hρ : (P.datum (s v)).IsLimitLine ρ)
    (hρ' : (P.datum (s t)).IsLimitLine ρ') {τ τ₁ : (P.datum (s v)).PathSigns}
    {τ' τ₁' : (P.datum (s t)).PathSigns} (hτ : SliceDatum.IsPathLine (r v).term ρ τ)
    (hτ₁ : SliceDatum.IsPathLine (x v).term ρ τ₁) (hτ' : SliceDatum.IsPathLine (r t).term ρ' τ')
    (hτ₁' : SliceDatum.IsPathLine (x t).term ρ' τ₁') :
    τ₁ (.inr y) (x v) (S v) * (τ (r v) (x v) (T v) * u v ρ) =
      τ₁' (.inr y') (x t) S₀ * (τ' (r t) (x t) (T t) * u t ρ') := by
  subst hv ht hS₀
  obtain rfl : ⟨b (ℓ 0), (hi 0).1⟩ = y := Subtype.ext hy
  obtain rfl : ⟨b (ℓ 1), (hi 1).1⟩ = y' := Subtype.ext hy'
  exact (hu.comp hℓ).mul_eq_of_path (hs.comp hℓ) (hx.comp hℓ) (hr.comp hℓ)
    ⟨hT.continuous.comp hℓ, fun z => hT.corner_mem (ℓ z), fun z => hT.isInvertible (ℓ z)⟩
    (y := fun z => ⟨b (ℓ z), (hi z).1⟩) (hb.comp hℓ) (hSc.comp hℓ) (fun z => hS (ℓ z))
    (fun z => (hi z).2) hρ hρ' hτ hτ₁ hτ' hτ₁'

/-- **The signs near one point** of a family. -/
private theorem IsReferenceSign.eventually_exists {W : Type*} [TopologicalSpace W]
    [LocallyPathConnectedSpace W] {s : W → V} (hs : Continuous s)
    {x r : ∀ w, (P.datum (s w)).Limit} (hx : P.IsMovingLimit s x)
    (hr : P.IsMovingLimit s r) {u : ∀ w, (P.datum (s w)).LimitSigns → ℤ}
    (hu : P.IsReferenceSign s r u) {m n : ℕ}
    {T : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin n → ℝ)}
    (hT : P.IsMovingOperator s r x T) (t : W) (y : (P.datum (s t)).ComplexTerm) {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s t)).pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) ((P.datum (s t)).green (x t).term) (y.1 - (x t).term) 0)
    (iS : S.IsInvertible) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ v in 𝓝 t, ∃ (b : (P.datum (s v)).ComplexTerm)
        (S' : SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin p → ℝ) →L[ℝ]
          SquarePaths (Completion (SmoothSection (P.datum (s v)).pairs)) × (Fin q → ℝ)),
        ‖(P.sliceChange (s v) (s t)).arrowCongr (P.sliceChange (s v) (s t)) b.1 - y.1‖ ≤ ε ∧
        corner S' ∈ greenOperators (-1) ((P.datum (s v)).green (x v).term) (b.1 - (x v).term) 0 ∧
        S'.IsInvertible ∧ ‖carried (pathEquiv (P.sliceChange (s v) (s t)))
          (pathEquiv (P.sliceChange (s v) (s t))) S' - S‖ ≤ ε ∧
        ∀ {ρ : (P.datum (s v)).LimitSigns} {ρ' : (P.datum (s t)).LimitSigns},
          (P.datum (s v)).IsLimitLine ρ → (P.datum (s t)).IsLimitLine ρ' →
          ∀ {τ τ₁ : (P.datum (s v)).PathSigns} {τ' τ₁' : (P.datum (s t)).PathSigns},
          SliceDatum.IsPathLine (r v).term ρ τ → SliceDatum.IsPathLine (x v).term ρ τ₁ →
          SliceDatum.IsPathLine (r t).term ρ' τ' → SliceDatum.IsPathLine (x t).term ρ' τ₁' →
          τ₁ (.inr b) (x v) S' * (τ (r v) (x v) (T v) * u v ρ) =
            τ₁' (.inr y) (x t) S * (τ' (r t) (x t) (T t) * u t ρ') := by
  have h0 := exists_isComplexTerm hs y.2.1
  cases h0 with | intro b h0 =>
  have hSb : corner S ∈ greenOperators (-1) ((P.datum (s t)).green (x t).term)
      (b t - (x t).term) 0 := by rwa [h0.2.2]
  have h1 := exists_continuous_operator hs hx h0.2.1 hSb
  cases h1 with | intro S' h1 =>
  have h2 := eventually_isInvertible hs hx h0.2.1 h1.1 h0.2.2 y.2.2 h1.2.1 iS hε
  have h3 := (path_connected_basis t).mem_iff.1 h2
  cases h3 with | intro V h3 =>
  refine Filter.mem_of_superset h3.1.1 fun v hv => ?_
  have h4 := h3.1.2.joinedIn v hv t (mem_of_mem_nhds h3.1.1)
  cases h4 with | intro ℓ hℓ =>
  have h5 := h3.2 hv
  refine ⟨⟨b v, h0.1 v, h5.1.1⟩, S' v, h5.2.1, h1.2.2 v, h5.1.2, h5.2.2,
    fun {ρ ρ'} hρ hρ' {τ τ₁ τ' τ₁'} hτ hτ₁ hτ' hτ₁' => ?_⟩
  exact hu.mul_eq_of_joined hs hx hr hT h0.2.1 h1.1 h1.2.2 ℓ.continuous
    (fun z => ⟨⟨h0.1 (ℓ z), (h3.2 (hℓ z)).1.1⟩, (h3.2 (hℓ z)).1.2⟩) ℓ.source ℓ.target
    (y := ⟨b v, h0.1 v, h5.1.1⟩) rfl h0.2.2 h1.2.1 hρ hρ' hτ hτ₁ hτ' hτ₁'

/-- **The signs near one time.**  Let `S` be an invertible operator from a complex linear limit `y`
to the limit `x t`.  At all near times there is one near it, and beside the signs of the operators
`T` it has the same sign. -/
theorem IsReferenceSign.eventually_exists_mul_eq {P : DataPath Y}
    {x r : ∀ v : unitInterval, (P.datum v).Limit}
    (hx : P.IsMovingLimit (fun v : unitInterval => (v : ℝ)) x)
    (hr : P.IsMovingLimit (fun v : unitInterval => (v : ℝ)) r)
    {u : ∀ v : unitInterval, (P.datum v).LimitSigns → ℤ}
    (hu : P.IsReferenceSign (fun v : unitInterval => (v : ℝ)) r u) {m n : ℕ}
    {T : ∀ v : unitInterval, SquarePaths (Completion (SmoothSection (P.datum v).pairs)) ×
      (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum v).pairs)) × (Fin n → ℝ)}
    (hT : P.IsMovingOperator (fun v : unitInterval => (v : ℝ)) r x T) (t : unitInterval)
    (y : (P.datum t).ComplexTerm) {p q : ℕ}
    {S : SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin p → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum t).pairs)) × (Fin q → ℝ)}
    (hS : corner S ∈ greenOperators (-1) ((P.datum t).green (x t).term) (y.1 - (x t).term) 0)
    (iS : S.IsInvertible) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ v : unitInterval in 𝓝 t,
      ∃ (b : (P.datum v).ComplexTerm)
        (S' : SquarePaths (Completion (SmoothSection (P.datum v).pairs)) × (Fin p → ℝ) →L[ℝ]
          SquarePaths (Completion (SmoothSection (P.datum v).pairs)) × (Fin q → ℝ)),
        ‖(P.sliceChange v t).arrowCongr (P.sliceChange v t) b.1 - y.1‖ ≤ ε ∧
        corner S' ∈ greenOperators (-1) ((P.datum v).green (x v).term) (b.1 - (x v).term) 0 ∧
        S'.IsInvertible ∧
        ‖carried (pathEquiv (P.sliceChange v t)) (pathEquiv (P.sliceChange v t)) S' - S‖ ≤ ε ∧
        ∀ {ρ : (P.datum v).LimitSigns} {ρ' : (P.datum t).LimitSigns}, (P.datum v).IsLimitLine ρ →
          (P.datum t).IsLimitLine ρ' → ∀ {τ τ₁ : (P.datum v).PathSigns}
            {τ' τ₁' : (P.datum t).PathSigns},
          SliceDatum.IsPathLine (r v).term ρ τ → SliceDatum.IsPathLine (x v).term ρ τ₁ →
          SliceDatum.IsPathLine (r t).term ρ' τ' → SliceDatum.IsPathLine (x t).term ρ' τ₁' →
          τ₁ (.inr b) (x v) S' * (τ (r v) (x v) (T v) * u v ρ) =
            τ₁' (.inr y) (x t) S * (τ' (r t) (x t) (T t) * u t ρ') := by
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact hu.eventually_exists (s := fun v : unitInterval => (v : ℝ)) continuous_subtype_val hx hr hT
    t y hS iS hε

end DataPath

end FurtherProofs.MonopoleKnot
