/-
Tests for quasi-fibred classes.
-/
import Canon.Lemmas.Convexity.TopFace
import Canon.Manifold3.QuasiFibred
import Canon.Manifold3.ThurstonSeminorm.Sanity

/-!
# Tests for `Manifold3.IsQuasiFibred`

* Properties: fibred classes are quasi-fibred; so are non-negative multiples and negatives of
  quasi-fibred classes; `0` is quasi-fibred exactly when some class is fibred.
* Property: they form the least closed set containing the positive multiples of fibred classes.
* Link: with finitely generated `π₁`, if the fibred integral classes are those in the open cones
  over the fibred faces, as Thurston proved for non-zero norm, then the quasi-fibred classes form
  the closure of these cones.
* Examples: every class of the solid torus, where the norm is zero and has no face, is
  quasi-fibred, `0` and irrational multiples of the projection class included.
* Non-examples: without fibred classes there are no quasi-fibred ones; next to a three-sphere the
  half-turn bundle has a non-zero class that is not quasi-fibred.
-/

namespace Manifold3.QuasiFibredSanity

open scoped Manifold ContDiff Topology
open Filter Set

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- Property.  The class of a smoothly fibred integral class is quasi-fibred. -/
theorem isQuasiFibred_realClass {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (h : IsSmoothlyFibred φ) : IsQuasiFibred (realClass φ) := by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  exact subset_closure ⟨1, φ, one_pos, h, (one_smul ℝ _).symm⟩

/-- Property.  Non-negative multiples of quasi-fibred classes are quasi-fibred: the cone is
closed. -/
theorem isQuasiFibred_smul {v : RealFirstCohomology N x₀} (h : IsQuasiFibred v) {r : ℝ}
    (hr : 0 ≤ r) : IsQuasiFibred (r • v) := by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (RealFirstCohomology N x₀) := ⟨rfl⟩
  have : ContinuousSMul ℝ (RealFirstCohomology N x₀) := IsModuleTopology.toContinuousSMul ℝ _
  rcases hr.eq_or_lt with rfl | hpos
  · refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨w, t, φ, ht, hφ, rfl⟩ := closure_nonempty_iff.1 ⟨v, h⟩
    have hc : ContinuousAt (fun s : ℝ => s • realClass φ) 0 := by fun_prop
    rw [zero_smul] at hU
    have hmem : (fun s : ℝ => s • realClass φ) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hc.preimage_mem_nhds (by rwa [zero_smul])
    obtain ⟨s, hs, hsU⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds hmem)).exists
    exact ⟨_, hsU, s, φ, hs, hφ, rfl⟩
  · refine map_mem_closure (continuous_const_smul r) h ?_
    rintro _ ⟨t, φ, ht, hφ, rfl⟩
    exact ⟨r * t, φ, mul_pos hpos ht, hφ, smul_smul r t _⟩

/-- Property.  The negative of a quasi-fibred class is quasi-fibred. -/
theorem isQuasiFibred_neg {v : RealFirstCohomology N x₀} (h : IsQuasiFibred v) :
    IsQuasiFibred (-v) := by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (RealFirstCohomology N x₀) := ⟨rfl⟩
  have : ContinuousSMul ℝ (RealFirstCohomology N x₀) := IsModuleTopology.toContinuousSMul ℝ _
  rw [← neg_one_smul ℝ v]
  refine map_mem_closure (continuous_const_smul (-1 : ℝ)) h ?_
  rintro _ ⟨t, φ, ht, hφ, rfl⟩
  refine ⟨t, φ⁻¹, ht, SmoothlyFibredSanity.isSmoothlyFibred_inv hφ, ?_⟩
  rw [← zpow_neg_one φ, RealClassSanity.realClass_zpow, smul_smul, smul_smul]
  push_cast
  ring_nf

/-- Non-example.  Without a smoothly fibred class no class is quasi-fibred, not even `0`. -/
theorem not_isQuasiFibred_of_forall_not
    (h : ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, ¬ IsSmoothlyFibred φ)
    (v : RealFirstCohomology N x₀) : ¬ IsQuasiFibred v := fun hv => by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  obtain ⟨w, t, φ, -, hφ, -⟩ := closure_nonempty_iff.1 ⟨v, hv⟩
  exact h φ hφ

/-- Property.  The class `0` is quasi-fibred exactly when some class is smoothly fibred. -/
theorem isQuasiFibred_zero_iff :
    IsQuasiFibred (0 : RealFirstCohomology N x₀) ↔
      ∃ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, IsSmoothlyFibred φ := by
  refine ⟨fun h => ?_, fun ⟨φ, hφ⟩ => ?_⟩
  · by_contra! hne
    exact not_isQuasiFibred_of_forall_not hne 0 h
  · simpa using isQuasiFibred_smul (isQuasiFibred_realClass hφ) (le_refl (0 : ℝ))

/-- Property.  The quasi-fibred classes form the least closed set that contains every positive
multiple of a smoothly fibred class; no convexity or linear span enters. -/
theorem isQuasiFibred_least {C : Set (RealFirstCohomology N x₀)}
    (hC : @IsClosed _ (moduleTopology ℝ (RealFirstCohomology N x₀)) C)
    (h : ∀ (t : ℝ) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ),
      0 < t → IsSmoothlyFibred φ → t • realClass φ ∈ C)
    {v : RealFirstCohomology N x₀} (hv : IsQuasiFibred v) : v ∈ C := by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  refine closure_minimal ?_ hC hv
  rintro _ ⟨t, φ, ht, hφ, rfl⟩
  exact h t φ ht hφ

/-- Property.  Conversely, the quasi-fibred classes themselves form a closed set. -/
theorem isClosed_setOf_isQuasiFibred :
    @IsClosed _ (moduleTopology ℝ (RealFirstCohomology N x₀))
      {v : RealFirstCohomology N x₀ | IsQuasiFibred v} := by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  exact isClosed_closure

/-- With finitely generated `π₁`, some basis of `H¹(N; ℝ)` consists of integral classes. -/
theorem exists_basis_realClass {X : Type} [TopologicalSpace X] {x : X}
    [Group.FG (FundamentalGroup X x)] :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℝ (RealFirstCohomology X x))
      (ψ : Fin n → FundamentalGroup X x →* Multiplicative ℤ), ∀ i, b i = realClass (ψ i) := by
  have hA : AddGroup.FG (Additive (Abelianization (FundamentalGroup X x))) :=
    have := Group.fg_of_surjective (f := Abelianization.of (G := FundamentalGroup X x))
      fun c => QuotientGroup.mk_surjective c
    inferInstance
  obtain ⟨n, b, hb⟩ :=
    AddMonoidHom.exists_basis_realPart (Additive (Abelianization (FundamentalGroup X x)))
  let e : (Additive (Abelianization (FundamentalGroup X x)) →+ ℝ) ≃ₗ[ℝ]
      RealFirstCohomology X x :=
    { toFun := fun w => w.comp (MonoidHom.toAdditive Abelianization.of)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := abelianEval
      left_inv := fun w => AddMonoidHom.ext fun c => by
        obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = c :=
          QuotientGroup.mk_surjective c.toMul
        simp [abelianEval]
      right_inv := fun v => AddMonoidHom.ext fun c => by simp [abelianEval] }
  have hmem : ∀ i, ∃ φ : Additive (Abelianization (FundamentalGroup X x)) →+ ℤ,
      (Int.castAddHom ℝ).comp φ = b i := fun i => by
    have : b i ∈ Submodule.span ℤ (Set.range b) := Submodule.subset_span ⟨i, rfl⟩
    rwa [← SetLike.mem_coe, ← hb] at this
  choose φ hφ using hmem
  refine ⟨n, b.map e, fun i => AddMonoidHom.toMultiplicativeRight
    ((φ i).comp (MonoidHom.toAdditive Abelianization.of)), fun i => ?_⟩
  rw [Module.Basis.map_apply, ← hφ i]
  rfl

/-- Link.  With finitely generated `π₁`, when the smoothly fibred integral classes are those in
the open cones over the fibred faces (Thurston's theorem, for a norm that is not zero), a class
is quasi-fibred exactly when it lies in the closure of the fibred cones. -/
theorem isQuasiFibred_iff_mem_closure_fibredCones [T2Space N] [CompactSpace N]
    [Group.FG (FundamentalGroup N x₀)] {p : Seminorm ℝ (RealFirstCohomology N x₀)}
    (hfib : ∀ φ : FundamentalGroup N x₀ →* Multiplicative ℤ, IsSmoothlyFibred φ ↔
      ∃ F : Set (RealFirstCohomology N x₀),
        IsFibredFace p F ∧ realClass φ ∈ Seminorm.openConeOver F)
    (v : RealFirstCohomology N x₀) :
    IsQuasiFibred v ↔
      letI : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
      v ∈ closure (⋃ F ∈ {F | IsFibredFace p F}, Seminorm.openConeOver F) := by
  let _ : TopologicalSpace (RealFirstCohomology N x₀) := moduleTopology ℝ _
  have : IsModuleTopology ℝ (RealFirstCohomology N x₀) := ⟨rfl⟩
  have : ContinuousSMul ℝ (RealFirstCohomology N x₀) := IsModuleTopology.toContinuousSMul ℝ _
  have : ContinuousAdd (RealFirstCohomology N x₀) := IsModuleTopology.toContinuousAdd ℝ _
  obtain ⟨n, b, ψ, hb⟩ := exists_basis_realClass (X := N) (x := x₀)
  have : FiniteDimensional ℝ (RealFirstCohomology N x₀) := Module.Finite.of_basis b
  constructor
  · refine fun h => closure_mono ?_ h
    rintro _ ⟨t, φ, ht, hφ, rfl⟩
    obtain ⟨F, hF, hφF⟩ := (hfib φ).1 hφ
    obtain ⟨ℓ, -, -, -, hsmul, -⟩ := hF.2.2.1.exists_linear_on_openConeOver
    exact mem_biUnion hF (hsmul _ hφF t ht)
  · refine fun h => closure_minimal ?_ isClosed_closure h
    intro w hw
    obtain ⟨F, hF, hwF⟩ := mem_iUnion₂.1 hw
    obtain ⟨-, ℓ, hball, hFeq⟩ := hF.2.2.1.1
    have hℓ := Seminorm.le_of_forall_mem_closedBall_le_one hball
    have hcone : ∀ x, x ∈ Seminorm.openConeOver F ↔ 0 < ℓ x ∧ ∀ᶠ y in 𝓝 x, p y = ℓ y :=
      fun x => hF.2.2.1.mem_intrinsicInterior_iff hFeq hℓ
    have hopen : Seminorm.openConeOver F ∈ 𝓝 w := by
      obtain ⟨h1, h2⟩ := (hcone w).1 hwF
      filter_upwards [(Seminorm.continuous_linearMap ℓ).continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds h1), h2.eventually_nhds] with x hx hx'
      exact (hcone x).2 ⟨hx, hx'⟩
    let L : (Fin n → ℝ) →ₗ[ℝ] RealFirstCohomology N x₀ :=
      Fintype.linearCombination ℝ b
    have hL : Continuous L := IsModuleTopology.continuous_of_linearMap L
    let c : ℕ → Fin n → ℝ := fun k i => (⌊((k : ℝ) + 1) * b.repr w i⌋ : ℝ) / ((k : ℝ) + 1)
    have hc : Tendsto c atTop (𝓝 fun i => b.repr w i) := tendsto_pi_nhds.2 fun i => by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) (fun k => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat)
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hd : c k i - b.repr w i =
          ((⌊((k : ℝ) + 1) * b.repr w i⌋ : ℝ) - ((k : ℝ) + 1) * b.repr w i) / ((k : ℝ) + 1) := by
        simp only [c]
        field_simp
      rw [Real.dist_eq, hd, abs_div, abs_of_pos hk]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) hk.le
      · linarith [Int.lt_floor_add_one (((k : ℝ) + 1) * b.repr w i)]
      · linarith [Int.floor_le (((k : ℝ) + 1) * b.repr w i)]
    have hw' : L (fun i => b.repr w i) = w := by
      rw [Fintype.linearCombination_apply]
      exact b.sum_repr w
    refine mem_closure_of_tendsto ((hL.tendsto _).comp hc |>.trans (le_of_eq (by rw [hw']))) ?_
    filter_upwards [((hL.tendsto _).comp hc).eventually (hw'.symm ▸ hopen)] with k hk
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let φ : FundamentalGroup N x₀ →* Multiplicative ℤ :=
      ∏ i, ψ i ^ ⌊((k : ℝ) + 1) * b.repr w i⌋
    have hφ : realClass φ = ((k : ℝ) + 1) • L (c k) := by
      have hprod : ∀ s : Finset (Fin n), realClass (∏ i ∈ s, ψ i ^ ⌊((k : ℝ) + 1) * b.repr w i⌋) =
          ∑ i ∈ s, (⌊((k : ℝ) + 1) * b.repr w i⌋ : ℝ) • b i := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp [RealClassSanity.realClass_one]
        | cons i s hi ih =>
          rw [Finset.prod_cons, Finset.sum_cons, RealClassSanity.realClass_mul, ih,
            RealClassSanity.realClass_zpow, hb]
      rw [hprod Finset.univ, Fintype.linearCombination_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ hk1.ne']
    obtain ⟨_, -, -, -, hsmul, -⟩ := hF.2.2.1.exists_linear_on_openConeOver
    refine ⟨((k : ℝ) + 1)⁻¹, φ, inv_pos.2 hk1, (hfib φ).2 ⟨F, hF, ?_⟩, ?_⟩
    · rw [hφ]
      exact hsmul _ hk _ hk1
    · rw [hφ, inv_smul_smul₀ hk1.ne']
      rfl

/-! ### Examples -/

/-- Example.  On the three-torus every real multiple of the projection class is quasi-fibred. -/
theorem isQuasiFibred_smul_threeTorus (x₁ : Manifold.ThreeTorusOverHalfSpace) (r : ℝ) :
    IsQuasiFibred (r • realClass ((Circle.windingNumber (Manifold.ThreeTorusOverHalfSpace.proj x₁)).comp
      (FundamentalGroup.map Manifold.ThreeTorusOverHalfSpace.proj x₁))) := by
  have h := isQuasiFibred_realClass (SmoothlyFibredSanity.isSmoothlyFibred_threeTorus x₁)
  rcases le_total 0 r with hr | hr
  · exact isQuasiFibred_smul h hr
  · rw [← neg_neg r, neg_smul]
    exact isQuasiFibred_neg (isQuasiFibred_smul h (neg_nonneg.2 hr))

/-- Example.  The class `0` of the three-torus, which is no positive multiple of a fibred class,
is quasi-fibred. -/
theorem isQuasiFibred_zero_threeTorus (x₁ : Manifold.ThreeTorusOverHalfSpace) :
    IsQuasiFibred (0 : RealFirstCohomology Manifold.ThreeTorusOverHalfSpace x₁) :=
  isQuasiFibred_zero_iff.2 ⟨_, SmoothlyFibredSanity.isSmoothlyFibred_threeTorus x₁⟩

/-- Non-example.  On the three-sphere no class is quasi-fibred, not even `0`. -/
theorem not_isQuasiFibred_zero_threeSphere
    (y : Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsQuasiFibred (0 : RealFirstCohomology
      (Manifold.OverHalfSpace 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) y) := by
  have : SimplyConnectedSpace ThurstonSeminormSanity.ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : CompactSpace ThurstonSeminormSanity.ThreeSphere :=
    inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : LocallyPathConnectedSpace ThurstonSeminormSanity.ThreeSphere :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  refine not_isQuasiFibred_of_forall_not ?_ 0
  rintro φ ⟨f, hf, -⟩
  obtain ⟨y₁, hy₁⟩ := Circle.exists_map_nhds_ne_of_map_eq_one f y fun γ => by
    rw [Subsingleton.elim γ 1, map_one]
  obtain ⟨F, _, _, _, e, he, -, -⟩ := hf (f y₁)
  exact hy₁ (e.map_proj_nhds (e.mem_source.2 he))

open ThurstonSeminormSanity (base proj)

/-- The projection class of the solid torus is smoothly fibred. -/
theorem isSmoothlyFibred_proj : IsSmoothlyFibred proj :=
  SmoothlyFibredSanity.isSmoothlyFibred_solidTorus base

/-- Example.  Every class of the solid torus is quasi-fibred, although its norm ball has no
face. -/
theorem isQuasiFibred_solidTorus (v : RealFirstCohomology SolidTorus base) :
    IsQuasiFibred v := by
  have h := isQuasiFibred_realClass isSmoothlyFibred_proj
  rw [ThurstonSeminormSanity.eq_smul_realClass v]
  rcases le_total 0 (v (Additive.ofMul ThurstonSeminormSanity.core)) with hr | hr
  · exact isQuasiFibred_smul h hr
  · rw [← neg_neg (v (Additive.ofMul ThurstonSeminormSanity.core)), neg_smul]
    exact isQuasiFibred_neg (isQuasiFibred_smul h (neg_nonneg.2 hr))

/-- Example.  An irrational multiple of the projection class, and `0`, are quasi-fibred: the
first is no multiple by a rational, the second no positive multiple of a fibred class. -/
theorem isQuasiFibred_sqrt_two_smul_proj :
    IsQuasiFibred (Real.sqrt 2 • realClass proj) ∧
      IsQuasiFibred (0 : RealFirstCohomology SolidTorus base) :=
  ⟨isQuasiFibred_solidTorus _, isQuasiFibred_solidTorus _⟩

/-- Example.  On the half-turn bundle the projection class is quasi-fibred, with its multiples. -/
theorem isQuasiFibred_halfTurnBundle (g : ℕ) (r : ℝ) :
    IsQuasiFibred (r • realClass (HalfTurnBundle.projClass g)) := by
  have h := isQuasiFibred_realClass (HalfTurnBundle.isSmoothlyFibred_projClass g)
  rcases le_total 0 r with hr | hr
  · exact isQuasiFibred_smul h hr
  · rw [← neg_neg r, neg_smul]
    exact isQuasiFibred_neg (isQuasiFibred_smul h (neg_nonneg.2 hr))

/-- On a disjoint union with a three-sphere no class is smoothly fibred: on the sphere a bundle
projection to the circle would lift to a real function, which has a maximum. -/
theorem not_isSmoothlyFibred_sum_sphere
    (x₁ : HalfTurnBundle 2 ⊕ ThurstonSeminormSanity.ThreeSphere)
    (φ : FundamentalGroup (HalfTurnBundle 2 ⊕ ThurstonSeminormSanity.ThreeSphere) x₁ →*
      Multiplicative ℤ) : ¬ IsSmoothlyFibred φ := by
  rintro ⟨f, hf, -⟩
  have : SimplyConnectedSpace ThurstonSeminormSanity.ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : CompactSpace ThurstonSeminormSanity.ThreeSphere :=
    inferInstanceAs (CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : LocallyPathConnectedSpace ThurstonSeminormSanity.ThreeSphere :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) _
  obtain ⟨y⟩ := (inferInstance : Nonempty ThurstonSeminormSanity.ThreeSphere)
  obtain ⟨y₁, hy₁⟩ := Circle.exists_map_nhds_ne_of_map_eq_one
    (f.comp ⟨Sum.inr, continuous_inr⟩) y fun γ => by rw [Subsingleton.elim γ 1, map_one]
  obtain ⟨F, _, _, _, e, he, -, -⟩ := hf (f (Sum.inr y₁))
  refine hy₁ ?_
  have h := e.map_proj_nhds (e.mem_source.2 he)
  rw [← Topology.IsOpenEmbedding.inr.map_nhds_eq, Filter.map_map] at h
  exact h

/-- Non-example.  Next to a three-sphere the half-turn bundle has a non-zero class, and it is not
quasi-fibred; nor is `0`. -/
theorem not_isQuasiFibred_sum_sphere :
    ∃ v : RealFirstCohomology (HalfTurnBundle 2 ⊕ ThurstonSeminormSanity.ThreeSphere)
        (Sum.inl (HalfTurnBundle.base 2)),
      v ≠ 0 ∧ ¬ IsQuasiFibred v ∧
        ¬ IsQuasiFibred (0 : RealFirstCohomology
          (HalfTurnBundle 2 ⊕ ThurstonSeminormSanity.ThreeSphere)
          (Sum.inl (HalfTurnBundle.base 2))) := by
  let i : C(HalfTurnBundle 2, HalfTurnBundle 2 ⊕ ThurstonSeminormSanity.ThreeSphere) :=
    ⟨Sum.inl, continuous_inl⟩
  let g : C(HalfTurnBundle 2 ⊕ ThurstonSeminormSanity.ThreeSphere, Circle) :=
    ⟨Sum.elim (HalfTurnBundle.proj 2) fun _ => 1,
      (HalfTurnBundle.proj 2).continuous.sumElim continuous_const⟩
  refine ⟨realClass ((Circle.windingNumber (g (Sum.inl (HalfTurnBundle.base 2)))).comp
    (FundamentalGroup.map g (Sum.inl (HalfTurnBundle.base 2)))), fun h0 => ?_,
    not_isQuasiFibred_of_forall_not (not_isSmoothlyFibred_sum_sphere _) _,
    not_isQuasiFibred_of_forall_not (not_isSmoothlyFibred_sum_sphere _) _⟩
  obtain ⟨L, hL⟩ := (HalfTurnBundle.exists_eq_zpow 2).2
  have h := congrArg (fun w => w (Additive.ofMul (FundamentalGroup.map i _ L))) h0
  simp only [RealClassSanity.realClass_apply, AddMonoidHom.zero_apply, Int.cast_eq_zero] at h
  have he := congrArg (Circle.windingNumber (g (Sum.inl (HalfTurnBundle.base 2))))
    (FundamentalGroup.map_comp_apply g i (HalfTurnBundle.base 2) L)
  have h' : (HalfTurnBundle.projClass 2 L).toAdd = 0 :=
    (congrArg Multiplicative.toAdd he).trans h
  rw [hL] at h'
  simp at h'

end Manifold3.QuasiFibredSanity
