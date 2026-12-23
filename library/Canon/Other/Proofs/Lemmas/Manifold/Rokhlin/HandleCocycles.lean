import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.HandleDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleCount
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.RelativeCocycleFinite
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalCochains

/-!
# The cocycles of the middle handles

Below the top of a window each middle handle has a cocycle which is that of its cocore, and above
the bottom one which is that of its core. Every cocycle of the band which vanishes at the lower
end is a combination of the former up to a coboundary, and dually above; so the cup form of two
cocycles vanishing at both ends is the sum over the handles of the products of their values on
the two discs.

## Main results

* `Canon.Bordism.MiddleHandles.exists_window`;
* `Canon.Bordism.MiddleHandles.exists_normalForm_below`,
  `Canon.Bordism.MiddleHandles.exists_normalForm_above`;
* `Canon.Bordism.MiddleHandles.cupEvaluation_eq_sum`
-/

noncomputable section

open Set Filter Topology

namespace Canon

open BoxCochain

section

variable {X : Type} [TopologicalSpace X]

/-- A relative cocycle is closed. -/
theorem isClosedOn_of_mem_relativeTwoCocycles {A O : Set X} {a : SingularSimplex X 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles A) : IsClosedOn a O := fun c _ =>
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain a).comp (singularBoundary X 2)) (g := 0) fun τ => by
      rw [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, AddMonoidHom.zero_apply,
        ← ha.1 τ]
      exact Finset.sum_congr rfl fun i _ => by simp) c

private theorem evalChain_sub_cochain {n : ℕ} (a a' : SingularSimplex X n → ℝ)
    (c : singularChains X n) :
    evalChain (fun σ => a σ - a' σ) c = evalChain a c - evalChain a' c :=
  DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain fun σ => a σ - a' σ)
    (g := evalChain a - evalChain a') fun σ => by simp) c

/-- A cocycle of a plane of a box is, on the small simplices, a cocycle of an open set which the
closure of the plane meets only in the box. -/
theorem exists_localisedPlane {β : C(Fin 4 → ℝ, X)} (hβ : IsOpenEmbedding β) {O : Set X}
    (hO : IsOpen O) (a : C(Fin 4 → ℝ, ℂ))
    (hcl : O ∩ closure (β '' {w | a w = 0}) ⊆ β '' {w | a w = 0}) :
    ∃ φ : SingularSimplex X 2 → ℝ, IsClosedOn φ O ∧
      (∀ τ, φ (β.comp τ) = planeCocycle a τ) ∧
      (∀ σ : SingularSimplex X 2, range σ ⊆ O \ closure (β '' {w | a w = 0}) → φ σ = 0) ∧
      ∀ q ∈ O, ∃ U ∈ 𝓝 q, ∀ σ : SingularSimplex X 2, range σ ⊆ U →
        φ σ = boxPullback β (planeCocycle a) σ := by
  set p := boxPullback β (planeCocycle a)
  have hzero : ∀ σ : SingularSimplex X 2, range σ ⊆ O \ closure (β '' {w | a w = 0}) → p σ = 0 :=
    fun σ hσ => boxPullback_planeCocycle_eq_zero
      (disjoint_left.2 fun x hx h => (hσ hx).2 (subset_closure h))
  let U : Bool → Set X := fun i => bif i then range β else O \ closure (β '' {w | a w = 0})
  have hU : ∀ i, IsOpen (U i) := fun i => by
    cases i
    exacts [hO.sdiff isClosed_closure, hβ.isOpen_range]
  have hclosed : ∀ i, IsClosedOn p (U i) := fun i => by
    cases i
    · intro c hc
      exact evalChain_eq_zero_of_mem_chainsWithin hzero (singularBoundary_mem_chainsWithin hc)
    · intro c hc
      rw [← pushChain_liftChain hβ.isEmbedding (show c ∈ chainsWithin (range β) 3 from hc),
        ← pushChain_singularBoundary]
      have h : (evalChain p).comp (pushChain β 2) = evalChain (planeCocycle a) :=
        singularChains_addHom_ext fun τ => by simp [p, boxPullback_comp hβ.injective]
      refine (DFunLike.congr_fun h _).trans
        (isClosedOn_of_mem_relativeTwoCocycles (O := univ) (planeCocycle_mem_relativeTwoCocycles a
          (A := ∅) fun x hx => absurd hx (notMem_empty x)) _ ?_)
      rw [chainsWithin_univ]
      exact AddSubgroup.mem_top _
  obtain ⟨φ, hφ, heq⟩ := exists_isClosedOn_eq_on_small (O := O) hU (fun x hx => by
    by_cases h : x ∈ closure (β '' {w | a w = 0})
    · exact ⟨true, image_subset_range _ _ (hcl ⟨hx, h⟩)⟩
    · exact ⟨false, hx, h⟩) hclosed
  refine ⟨φ, hφ, fun τ => ?_, fun σ hσ => ?_, fun q hq => ?_⟩
  · rw [heq true _ (range_comp_subset_range τ β)]
    exact boxPullback_comp hβ.injective _ τ
  · rw [heq false σ hσ]
    exact hzero σ hσ
  · by_cases h : q ∈ closure (β '' {w | a w = 0})
    · exact ⟨range β, hβ.isOpen_range.mem_nhds (image_subset_range _ _ (hcl ⟨hq, h⟩)),
        fun σ hσ => heq true σ hσ⟩
    · exact ⟨_, (hO.sdiff isClosed_closure).mem_nhds ⟨hq, h⟩, fun σ hσ => heq false σ hσ⟩

/-- A cochain which is closed, zero at the end and zero on a family of dual discs is a
coboundary, so every one is the combination with its values on the discs, up to a coboundary. -/
theorem exists_eq_sum_add_coboundary {k : ℕ} {O B : Set X} {𝒟 : Finset (singularChains X 2)}
    (hcard : 𝒟.card ≤ k)
    (hspan : ∀ a : SingularSimplex X 2 → ℝ, IsClosedOn a O →
      (∀ σ : SingularSimplex X 2, range σ ⊆ B → a σ = 0) →
      (∀ D ∈ 𝒟, evalChain a D = 0) → VanishesOnRelCycles a B O)
    {φ : Fin k → SingularSimplex X 2 → ℝ} {core : Fin k → SingularSimplex X 2}
    (hφ : ∀ i, IsClosedOn (φ i) O)
    (hφB : ∀ i (σ : SingularSimplex X 2), range σ ⊆ B → φ i σ = 0)
    (hcore : ∀ j, range (core j) ⊆ O ∧ ∀ i, range ((core j).face i) ⊆ B)
    (hdual : ∀ i j, φ i (core j) = if i = j then 1 else 0)
    {y : SingularSimplex X 2 → ℝ} (hy : IsClosedOn y O)
    (hyB : ∀ σ : SingularSimplex X 2, range σ ⊆ B → y σ = 0) :
    ∃ g : SingularSimplex X 1 → ℝ, (∀ e : SingularSimplex X 1, range e ⊆ B → g e = 0) ∧
      ∀ σ : SingularSimplex X 2, range σ ⊆ O →
        y σ = ∑ i, y (core i) * φ i σ + coboundaryOne g σ := by
  classical
  set a : SingularSimplex X 2 → ℝ := fun σ => y σ - ∑ i, y (core i) * φ i σ
  have ha : IsClosedOn a O := fun c hc => by
    rw [evalChain_sub_cochain, hy c hc, evalChain_sum_smul,
      Finset.sum_eq_zero fun i _ => by rw [hφ i c hc, mul_zero], sub_zero]
  have haB : ∀ σ : SingularSimplex X 2, range σ ⊆ B → a σ = 0 := fun σ hσ => by
    simp [a, hyB σ hσ, hφB _ σ hσ]
  obtain ⟨g, hg, hga⟩ := (VanishesOnRelCycles.of_dual (O := O) (core := fun j => (core j).toChain)
    (by simpa using hcard) hspan hφ hφB (fun j => ⟨toChain_mem_chainsOf (hcore j).1, by
      rw [singularBoundary_toChain]
      exact sum_mem fun i _ => zsmul_mem (toChain_mem_chainsOf ((hcore j).2 i)) _⟩)
    (fun i j => by rw [evalChain_toChain]; exact hdual i j) ha haB fun j => by
      rw [evalChain_toChain]
      simp [a, hdual]).exists_primitive
  refine ⟨g, hg, fun σ hσ => ?_⟩
  rw [coboundaryOne_eq_evalChain, hga σ hσ]
  simp [a]

end

namespace Bordism.MiddleHandles

variable {M : ClosedOrientedManifold 3} {W : Bordism M (ClosedOrientedManifold.empty 3)}
  {N N' : ClosedOrientedManifold 3} {f : W.carrier → ℝ} {a b : ℝ} {ι : N.carrier → W.carrier}
  {ι' : N'.carrier → W.carrier} {H : W.MiddleHandles f a b ι ι'} {l h : ℝ}

/-- There is a window beyond whose ends up to the levels no value is critical. -/
theorem exists_window (H : W.MiddleHandles f a b ι ι') (hf : W.IsOrderedMorse f a b) :
    ∃ l h, H.IsWindow l h ∧ (∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ioc l a) ∧
      ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ico b h := by
  have hS : IsClosed (f '' {x | IsCriticalPoint (collarModel 3) f x}) :=
    (hf.isAdapted.finite_criticalPoints.image f).isClosed
  have ha : a ∉ f '' {x | IsCriticalPoint (collarModel 3) f x} := by
    rintro ⟨x, hx, e⟩
    exact (hf.ne_value x hx).1 e
  have hb : b ∉ f '' {x | IsCriticalPoint (collarModel 3) f x} := by
    rintro ⟨x, hx, e⟩
    exact (hf.ne_value x hx).2 e
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (hS.isOpen_compl.mem_nhds ha)
  obtain ⟨ε', hε', hεs'⟩ := Metric.mem_nhds_iff.1 (hS.isOpen_compl.mem_nhds hb)
  have h1 := H.lo_lt
  have h2 := H.lt_hi
  obtain ⟨l, hl1, hl2⟩ := exists_between (max_lt h1 (show a - ε < a by linarith))
  obtain ⟨h, hh1, hh2⟩ := exists_between (lt_min h2 (show b < b + ε' by linarith))
  rw [max_lt_iff] at hl1
  rw [lt_min_iff] at hh2
  refine ⟨l, h, ⟨hl1.1, hl2, hh1, hh2.1⟩, fun x hx hm => hεs ?_ (mem_image_of_mem f hx),
    fun x hx hm => hεs' ?_ (mem_image_of_mem f hx)⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm.1, hm.2, hl1.2]
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hm.1, hm.2, hh2.2]

variable (hl : H.IsWindow l h)

/-- Another box misses the closure of a subset of a box. -/
theorem disjoint_range_closure {i j : Fin H.count} (hij : i ≠ j) (s : Set (Fin 4 → ℝ)) :
    Disjoint (range (handleBox hl i)) (closure (handleBox hl j '' s)) :=
  ((pairwise_disjoint_range_handleBox hl hij).mono_right (image_subset_range _ _)).closure_right
    (isOpenEmbedding_handleBox hl i).isOpen_range

/-- The cocycles of the cocores below the top of the window. -/
theorem exists_cocoreCocycles (hf : W.IsOrderedMorse f a b) :
    ∃ φ : Fin H.count → SingularSimplex W.carrier 2 → ℝ, ∀ j,
      IsClosedOn (φ j) {x | f x < h} ∧
      (∀ i τ, φ j ((handleBox hl i).comp τ) =
        if j = i then planeCocycle offCocorePair τ else 0) ∧
      (∀ σ : SingularSimplex W.carrier 2,
        range σ ⊆ {x | f x < h} \ closure (handleBox hl j '' {w | offCocorePair w = 0}) →
          φ j σ = 0) ∧
      (∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} → φ j σ = 0) ∧
      ∀ q, f q < h → ∃ U ∈ 𝓝 q, ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ U →
        φ j σ = boxPullback (handleBox hl j) (planeCocycle offCocorePair) σ := by
  have hfc : Continuous f := hf.isAdapted.isMorse.1.continuous
  choose φ h1 h2 h3 h4 using fun j => exists_localisedPlane (isOpenEmbedding_handleBox hl j)
    (isOpen_lt hfc continuous_const) offCocorePair (closure_cocore_inter_subset hl j)
  refine ⟨φ, fun j => ⟨h1 j, fun i τ => ?_, h3 j, fun σ hσ => h3 j σ fun x hx => ⟨?_, ?_⟩, h4 j⟩⟩
  · split_ifs with e
    · subst e
      exact h2 j τ
    · exact h3 j _ ((range_comp_subset_range τ (handleBox hl i)).trans fun x hx =>
        ⟨by obtain ⟨w, rfl⟩ := hx; exact (handleBox_height hl i w).2,
          disjoint_left.1 (disjoint_range_closure hl (Ne.symm e) _) hx⟩)
  · exact (show f x ≤ a from hσ hx).trans_lt (hf.lt.trans hl.b_lt)
  · exact fun hc => (closure_cocore_subset hl j hc).not_gt ((hσ hx).trans_lt (H.value_mem j).1)

/-- The cocycles of the cores above the bottom of the window. -/
theorem exists_coreCocycles (hf : W.IsOrderedMorse f a b) :
    ∃ ψ : Fin H.count → SingularSimplex W.carrier 2 → ℝ, ∀ j,
      IsClosedOn (ψ j) {x | l < f x} ∧
      (∀ i τ, ψ j ((handleBox hl i).comp τ) =
        if j = i then planeCocycle offCorePair τ else 0) ∧
      (∀ σ : SingularSimplex W.carrier 2,
        range σ ⊆ {x | l < f x} \ closure (handleBox hl j '' {w | offCorePair w = 0}) →
          ψ j σ = 0) ∧
      (∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | b ≤ f x} → ψ j σ = 0) ∧
      ∀ q, l < f q → ∃ U ∈ 𝓝 q, ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ U →
        ψ j σ = boxPullback (handleBox hl j) (planeCocycle offCorePair) σ := by
  have hfc : Continuous f := hf.isAdapted.isMorse.1.continuous
  choose φ h1 h2 h3 h4 using fun j => exists_localisedPlane (isOpenEmbedding_handleBox hl j)
    (isOpen_lt continuous_const hfc) offCorePair (closure_core_inter_subset hl j)
  refine ⟨φ, fun j => ⟨h1 j, fun i τ => ?_, h3 j, fun σ hσ => h3 j σ fun x hx => ⟨?_, ?_⟩, h4 j⟩⟩
  · split_ifs with e
    · subst e
      exact h2 j τ
    · exact h3 j _ ((range_comp_subset_range τ (handleBox hl i)).trans fun x hx =>
        ⟨by obtain ⟨w, rfl⟩ := hx; exact (handleBox_height hl i w).1,
          disjoint_left.1 (disjoint_range_closure hl (Ne.symm e) _) hx⟩)
  · exact (hl.lt_a.trans hf.lt).trans_le (show b ≤ f x from hσ hx)
  · exact fun hc => (closure_core_subset hl j hc).not_gt ((H.value_mem j).2.trans_le (hσ hx))

/-- Below the top of the window a cocycle which vanishes up to the lower level is the combination
of the cocycles of the cocores with its values on triangles across them, up to a coboundary. -/
theorem exists_normalForm_below (hf : W.IsOrderedMorse f a b)
    (hcrit : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ico b h)
    {φ : Fin H.count → SingularSimplex W.carrier 2 → ℝ}
    (hφ : ∀ j, IsClosedOn (φ j) {x | f x < h})
    (hφa : ∀ j (σ : SingularSimplex W.carrier 2), range σ ⊆ {x | f x ≤ a} → φ j σ = 0)
    (hφbox : ∀ j i τ, φ j ((handleBox hl i).comp τ) =
      if j = i then planeCocycle offCocorePair τ else 0)
    {τ : Fin H.count → SingularSimplex (Fin 4 → ℝ) 2}
    (hτ : ∀ j, planeCocycle offCocorePair (τ j) = 1)
    (hτa : ∀ j i t, f (handleBox hl j ((τ j).face i t)) = a)
    {y : SingularSimplex W.carrier 2 → ℝ} (hy : IsClosedOn y {x | f x < h})
    (hya : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} → y σ = 0) :
    ∃ g : SingularSimplex W.carrier 1 → ℝ,
      (∀ e : SingularSimplex W.carrier 1, range e ⊆ {x | f x ≤ a} → g e = 0) ∧
      ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x < h} →
        y σ = ∑ j, y ((handleBox hl j).comp (τ j)) * φ j σ + coboundaryOne g σ := by
  obtain ⟨𝒟, hcard, -, hspan⟩ := hf.exists_middle_cycles W (hf.lt.trans hl.b_lt)
    (hl.lt_hi.trans H.hi_lt_one).le hcrit
  refine exists_eq_sum_add_coboundary (hcard.trans H.ncard_criticalPoints_le) hspan hφ hφa
    (core := fun j => (handleBox hl j).comp (τ j)) (fun j => ⟨?_, fun i => ?_⟩)
    (fun i j => ?_) hy hya
  · rintro _ ⟨t, rfl⟩
    exact (handleBox_height hl j _).2
  · rintro _ ⟨t, rfl⟩
    exact (hτa j i t).le
  · rw [hφbox, hτ]

/-- Above the bottom of the window a cocycle which vanishes from the upper level on is the
combination of the cocycles of the cores with its values on triangles across them, up to a
coboundary. -/
theorem exists_normalForm_above (hf : W.IsOrderedMorse f a b)
    (hcrit : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ioc l a)
    {ψ : Fin H.count → SingularSimplex W.carrier 2 → ℝ}
    (hψ : ∀ j, IsClosedOn (ψ j) {x | l < f x})
    (hψb : ∀ j (σ : SingularSimplex W.carrier 2), range σ ⊆ {x | b ≤ f x} → ψ j σ = 0)
    (hψbox : ∀ j i τ, ψ j ((handleBox hl i).comp τ) =
      if j = i then planeCocycle offCorePair τ else 0)
    {τ : Fin H.count → SingularSimplex (Fin 4 → ℝ) 2}
    (hτ : ∀ j, planeCocycle offCorePair (τ j) = 1)
    (hτb : ∀ j i t, f (handleBox hl j ((τ j).face i t)) = b)
    {x : SingularSimplex W.carrier 2 → ℝ} (hx : IsClosedOn x {x | l < f x})
    (hxb : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | b ≤ f x} → x σ = 0) :
    ∃ g : SingularSimplex W.carrier 1 → ℝ,
      (∀ e : SingularSimplex W.carrier 1, range e ⊆ {x | b ≤ f x} → g e = 0) ∧
      ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | l < f x} →
        x σ = ∑ j, x ((handleBox hl j).comp (τ j)) * ψ j σ + coboundaryOne g σ := by
  obtain ⟨𝒟, hcard, -, hspan⟩ := hf.exists_middle_cycles_above W (hl.lt_a.trans hf.lt) hcrit
  refine exists_eq_sum_add_coboundary (hcard.trans H.ncard_criticalPoints_le) hspan hψ hψb
    (core := fun j => (handleBox hl j).comp (τ j)) (fun j => ⟨?_, fun i => ?_⟩)
    (fun i j => ?_) hx hxb
  · rintro _ ⟨t, rfl⟩
    exact (handleBox_height hl j _).1
  · rintro _ ⟨t, rfl⟩
    exact (hτb j i t).ge
  · rw [hψbox, hτ]

/-- The cup form of two cocycles vanishing below and above the middle band is the sum over the
handles of the products of their values on the triangles across the cores and the cocores. -/
theorem cupEvaluation_eq_sum (hf : W.IsOrderedMorse f a b)
    (hcl : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ioc l a)
    (hch : ∀ x, IsCriticalPoint (collarModel 3) f x → f x ∉ Ico b h)
    {τ τ' : Fin H.count → SingularSimplex (Fin 4 → ℝ) 2}
    (hτ : ∀ j, planeCocycle offCocorePair (τ j) = 1)
    (hτa : ∀ j i t, f (handleBox hl j ((τ j).face i t)) = a)
    (hτ' : ∀ j, planeCocycle offCorePair (τ' j) = 1)
    (hτb : ∀ j i t, f (handleBox hl j ((τ' j).face i t)) = b)
    {c : singularChains W.carrier 4} (hc : IsFundamentalCycle W.orientation c)
    {x y : SingularSimplex W.carrier 2 → ℝ}
    (hx : x ∈ relativeTwoCocycles ((collarModel 3).boundary W.carrier))
    (hy : y ∈ relativeTwoCocycles ((collarModel 3).boundary W.carrier))
    (hxb : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | b ≤ f x} → x σ = 0)
    (hya : ∀ σ : SingularSimplex W.carrier 2, range σ ⊆ {x | f x ≤ a} → y σ = 0) :
    cupEvaluation c x y =
      ∑ j, x ((handleBox hl j).comp (τ' j)) * y ((handleBox hl j).comp (τ j)) := by
  have hfc : Continuous f := hf.isAdapted.isMorse.1.continuous
  obtain ⟨φ, hφ⟩ := exists_cocoreCocycles hl hf
  obtain ⟨ψ, hψ⟩ := exists_coreCocycles hl hf
  obtain ⟨g, -, hg⟩ := exists_normalForm_below hl hf hch (fun j => (hφ j).1)
    (fun j => (hφ j).2.2.2.1) (fun j => (hφ j).2.1) hτ hτa
    (isClosedOn_of_mem_relativeTwoCocycles hy) hya
  obtain ⟨g', hg', hgx⟩ := exists_normalForm_above hl hf hcl (fun j => (hψ j).1)
    (fun j => (hψ j).2.2.2.1) (fun j => (hψ j).2.1) hτ' hτb
    (isClosedOn_of_mem_relativeTwoCocycles hx) hxb
  refine cupEvaluation_eq_sum_of_boxes (k := H.count) (β := fun j => handleBox hl j)
    (U := {q | f q < h}) (V := {q | b < f q}) (fun j => isOpenEmbedding_handleBox hl j)
    (isOpen_lt hfc continuous_const) (isOpen_lt continuous_const hfc)
    (eq_univ_of_forall fun q => (lt_or_ge (f q) h).imp id fun e => hl.b_lt.trans_le e) ?_
    (fun j => closure_cocore_inter_subset hl j)
    (fun j => disjoint_left.2 fun q hq hqV =>
      ((closure_core_subset hl j hq).trans_lt (H.value_mem j).2).not_gt hqV)
    hc.1 (fun j => isNullAway_handleBox hl j hf hc) hx hy
    (fun σ hσ => hxb σ fun q hq => le_of_lt (show b < f q from hσ hq)) _ _ g
      (fun q hq => ?_) fun j => ?_
  · intro q hq
    rw [hf.boundary_eq W] at hq
    exact hf.lt_one.trans_eq (show f q = 1 from hq).symm
  · choose U hU hUφ using fun j => (hφ j).2.2.2.2 q hq
    refine ⟨(⋂ j, U j) ∩ {q | f q < h},
      Filter.inter_mem (Filter.iInter_mem.2 hU) ((isOpen_lt hfc continuous_const).mem_nhds hq),
      fun σ hσ => ?_⟩
    rw [hg σ (hσ.trans inter_subset_right)]
    congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg _
      (hUφ j σ ((hσ.trans inter_subset_left).trans (iInter_subset U j)))
  · refine ⟨fun e => g' ((handleBox hl j).comp e),
      fun e he => hg' _ fun q hq => le_of_lt (show b < f q from he hq), fun s => ?_⟩
    rw [hgx _ (by rintro _ ⟨t, rfl⟩; exact (handleBox_height hl j _).1),
      Finset.sum_eq_single j (fun i _ hi => by rw [(hψ i).2.1, if_neg hi, mul_zero])
        (fun hj => absurd (Finset.mem_univ j) hj), (hψ j).2.1, if_pos rfl]
    simp [coboundaryOne, SingularSimplex.face, ContinuousMap.comp_assoc]

end Bordism.MiddleHandles

end Canon

end
