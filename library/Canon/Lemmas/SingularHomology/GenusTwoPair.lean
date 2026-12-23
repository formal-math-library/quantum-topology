/-
Classes of a disjoint union that need a surface in each summand.
-/
import Canon.Lemmas.SingularHomology.GenusTwoCup
import Canon.Lemmas.SingularHomology.ParallelSlices
import Canon.Lemmas.Surface.TypeCompact

/-!
# Classes that need two pieces of genus two

In the disjoint union of two copies of `Σ₂ × P`, the sum of the classes of a slice in either copy
is detected by two cup functionals, each of which is blind to everything in the other copy.  So a
surface that carries it has a piece of positive complexity in each copy: it is not connected and
its complexity is at least `4`.  In one copy, every non-zero multiple of the class of a slice
needs complexity at least `2`.

* `AlgebraicTopology.exists_isSurfaceClass_pair_genusTwo`: the class of the pair.
* `AlgebraicTopology.exists_isSurfaceClass_genusTwo_multiples`: the multiples of a slice class.
-/

open CategoryTheory

namespace AlgebraicTopology

/-- A map to a point of the circle has cup product `0` with every map on every triangle. -/
theorem circleCup_eq_zero_of_forall_eq {X : Type} [TopologicalSpace X] (f g : C(X, Circle))
    (σ : C(stdSimplex ℝ (Fin 3), X)) {u : Circle} (h : ∀ t, f (σ t) = u) :
    circleCup f g σ = 0 := by
  obtain ⟨θ, hθ⟩ := exists_lift_stdSimplex (g.comp σ)
  obtain ⟨a, ha⟩ := Circle.exp_surjective u
  rw [circleCup_eq f g σ (θ₁ := fun _ => a) (θ₂ := θ) continuous_const θ.continuous
    (fun t => ha.trans (h t).symm) hθ]
  ring

/-- A connected piece of a surface in a sum of two spaces lies in one of the summands. -/
theorem subset_range_inl_or_inr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {T : Set (A ⊕ B)} (hT : IsPreconnected T) :
    T ⊆ Set.range Sum.inl ∨ T ⊆ Set.range Sum.inr := by
  refine hT.subset_or_subset isOpen_range_inl isOpen_range_inr
    Set.isCompl_range_inl_range_inr.disjoint ?_
  rw [Set.range_inl_union_range_inr]
  exact Set.subset_univ _

/-- In the disjoint union of two copies of `Σ₂ × P` the two slices together carry a class whose
carriers are disconnected and have complexity at least `4`. -/
theorem exists_isSurfaceClass_pair_genusTwo {P : Type} [TopologicalSpace P] [T2Space P] (p : P) :
    ∃ α₁ α₂ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of ((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P))),
      IsSurfaceClass (Sum.inl '' ((Set.univ : Set (Surface.standard 2)) ×ˢ ({p} : Set P))) α₁ ∧
      IsSurfaceClass (Sum.inr '' ((Set.univ : Set (Surface.standard 2)) ×ˢ ({p} : Set P))) α₂ ∧
      ∀ S, IsSurfaceClass S (α₁ + α₂) → ¬ IsPreconnected S ∧
        ∀ c, Surface.HasChiMinus S c → 4 ≤ c := by
  obtain ⟨z, hz, hS⟩ := exists_isSurfaceClass_genusTwo
  have : Nonempty (Surface.standard 2) := ⟨genusTwoTriangle 1 0 (stdSimplex.vertex 0)⟩
  obtain ⟨q₀⟩ := this
  have hr : ∀ f : Surface.standard 2 × P → (Surface.standard 2 × P) ⊕ (Surface.standard 2 × P),
      (fun x => f (x, p)) '' Set.univ =
        f '' ((Set.univ : Set (Surface.standard 2)) ×ˢ ({p} : Set P)) := by
    intro f
    rw [show (fun x => f (x, p)) = f ∘ (fun x => (x, p)) from rfl, Set.image_comp]
    congr 1
    ext ⟨x, q⟩
    simp [eq_comm]
  let j₁ : C(Surface.standard 2, (Surface.standard 2 × P) ⊕ (Surface.standard 2 × P)) :=
    ⟨fun x => Sum.inl (x, p), continuous_inl.comp (continuous_id.prodMk continuous_const)⟩
  let j₂ : C(Surface.standard 2, (Surface.standard 2 × P) ⊕ (Surface.standard 2 × P)) :=
    ⟨fun x => Sum.inr (x, p), continuous_inr.comp (continuous_id.prodMk continuous_const)⟩
  have h₁ := hS.map j₁ (Topology.IsEmbedding.inl.comp (isEmbedding_prodMkLeft p))
  have h₂ := hS.map j₂ (Topology.IsEmbedding.inr.comp (isEmbedding_prodMkLeft p))
  let a₁ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₁)).hom
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).homologyπ 2).hom z)
  let a₂ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom j₂)).hom
      (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2))).homologyπ 2).hom z)
  refine ⟨a₁, a₂, hr Sum.inl ▸ h₁, hr Sum.inr ▸ h₂, fun S hSα => ?_⟩
  let φ₁ : C((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P), Surface.standard 2) :=
    ⟨Sum.elim Prod.fst (fun _ => q₀), continuous_fst.sumElim continuous_const⟩
  let φ₂ : C((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P), Surface.standard 2) :=
    ⟨Sum.elim (fun _ => q₀) Prod.fst, continuous_const.sumElim continuous_fst⟩
  obtain ⟨Φ₁, hΦ₁⟩ := exists_circleCup_homology ((Surface.angleDir 2 0).comp φ₁)
    ((Surface.heightDir 2 0).comp φ₁)
  obtain ⟨Φ₂, hΦ₂⟩ := exists_circleCup_homology ((Surface.angleDir 2 0).comp φ₂)
    ((Surface.heightDir 2 0).comp φ₂)
  have hπ : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have v₁ : Φ₁ a₁ = 4 * Real.pi ^ 2 := (circleCup_homology_map j₁ _ _ Φ₁ hΦ₁ z _ _ hz).trans
    (sum_circleCup_angleDir_heightDir 0)
  have v₂ : Φ₂ a₂ = 4 * Real.pi ^ 2 := (circleCup_homology_map j₂ _ _ Φ₂ hΦ₂ z _ _ hz).trans
    (sum_circleCup_angleDir_heightDir 0)
  have w₁ : Φ₁ a₂ = 0 := (circleCup_homology_map j₂ _ _ Φ₁ hΦ₁ z _ _ hz).trans
    (Finset.sum_eq_zero fun i _ => by
      rw [circleCup_eq_zero_of_forall_eq (u := Surface.angleDir 2 0 q₀) _ _ _ fun t => rfl,
        mul_zero])
  have w₂ : Φ₂ a₁ = 0 := (circleCup_homology_map j₁ _ _ Φ₂ hΦ₂ z _ _ hz).trans
    (Finset.sum_eq_zero fun i _ => by
      rw [circleCup_eq_zero_of_forall_eq (u := Surface.angleDir 2 0 q₀) _ _ _ fun t => rfl,
        mul_zero])
  have e₁ : Φ₁ (a₁ + a₂) ≠ 0 := by
    rw [map_add, v₁, w₁, add_zero]
    exact hπ.ne'
  have e₂ : Φ₂ (a₁ + a₂) ≠ 0 := by
    rw [map_add, w₂, v₂, zero_add]
    exact hπ.ne'
  have hconst₁ : ∀ {T : Set ((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P))},
      T ⊆ Set.range Sum.inr → ∀ x ∈ T, φ₁ x = q₀ := by
    intro T hT x hx
    obtain ⟨y, rfl⟩ := hT hx
    rfl
  have hconst₂ : ∀ {T : Set ((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P))},
      T ⊆ Set.range Sum.inl → ∀ x ∈ T, φ₂ x = q₀ := by
    intro T hT x hx
    obtain ⟨y, rfl⟩ := hT hx
    rfl
  refine ⟨fun hpre => ?_, fun c hc => ?_⟩
  · -- a connected carrier lies in one summand, where one of the functionals is `0`
    obtain ⟨γ, hγ, hα'⟩ := hSα.exists_sum_of_partition (fun _ : Fin 1 => Set.univ)
      (fun _ => isOpen_univ) (fun i j h => absurd (Subsingleton.elim i j) h)
      (Set.iUnion_const _)
    have key : ∀ (φ : C((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P), Surface.standard 2))
        (Φ : _ →ₗ[ℤ] ℝ), (∀ (w : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P)))).cycles 2)
          {ι : Type} [Fintype ι] (σ : ι → C(stdSimplex ℝ (Fin 3), _)) (m : ι → ℤ),
          ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
              (TopCat.of ((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P)))).iCycles 2).hom
                w = ∑ i, m i • simplexChain (σ i) →
          Φ (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
              (TopCat.of ((Surface.standard 2 × P) ⊕ (Surface.standard 2 × P)))).homologyπ 2).hom
                w) = ∑ i, (m i : ℝ) * circleCup ((Surface.angleDir 2 0).comp φ)
                  ((Surface.heightDir 2 0).comp φ) (σ i)) →
        (∀ x ∈ S, φ x = q₀) → ∀ β, IsSurfaceClass S β → Φ β = 0 := by
      intro φ Φ hΦ hq β hβ
      obtain ⟨-, -, k, σ, ε, -, hrange, -, -, w, hw, hwβ⟩ := hβ
      rw [← hwβ, hΦ w σ (fun i => ((ε i : ℤˣ) : ℤ)) hw]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [circleCup_eq_zero_of_forall_eq (u := Surface.angleDir 2 0 q₀) _ _ _ fun t => ?_,
        mul_zero]
      show Surface.angleDir 2 0 (φ (σ i t)) = _
      rw [hq _ (hrange ▸ Set.mem_iUnion.2 ⟨i, Set.mem_range_self t⟩)]
    rcases subset_range_inl_or_inr hpre with h | h
    · exact e₂ (key φ₂ Φ₂ hΦ₂ (hconst₂ h) _ hSα)
    · exact e₁ (key φ₁ Φ₁ hΦ₁ (hconst₁ h) _ hSα)
  · -- each functional finds a piece of genus at least two, in different summands
    obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, hsum⟩ := hc
    have hside : ∀ j, (Subtype.val '' C j) ⊆ Set.range Sum.inl ∨
        (Subtype.val '' C j) ⊆ Set.range Sum.inr := fun j =>
      subset_range_inl_or_inr (((isPreconnected_iff_preconnectedSpace.2
        (htype j).connectedSpace.toPreconnectedSpace)).image _ continuous_subtype_val.continuousOn)
    have hj₁ : ∃ j, 2 ≤ g j ∧ Subtype.val '' C j ⊆ Set.range Sum.inl := by
      by_contra hcon
      push Not at hcon
      refine e₁ (circleCup_homology_eq_zero_of_pieces φ₁ Φ₁ hΦ₁ hSα C g n hopen hdisj hcover
        htype fun j => ?_)
      rcases hside j with h | h
      · exact Or.inl (Nat.le_of_lt_succ (not_le.1 fun hg => hcon j hg h))
      · exact Or.inr ⟨q₀, fun x hx => hconst₁ h _ (Set.mem_image_of_mem _ hx)⟩
    have hj₂ : ∃ j, 2 ≤ g j ∧ Subtype.val '' C j ⊆ Set.range Sum.inr := by
      by_contra hcon
      push Not at hcon
      refine e₂ (circleCup_homology_eq_zero_of_pieces φ₂ Φ₂ hΦ₂ hSα C g n hopen hdisj hcover
        htype fun j => ?_)
      rcases hside j with h | h
      · exact Or.inr ⟨q₀, fun x hx => hconst₂ h _ (Set.mem_image_of_mem _ hx)⟩
      · exact Or.inl (Nat.le_of_lt_succ (not_le.1 fun hg => hcon j hg h))
    obtain ⟨a, ha, ha'⟩ := hj₁
    obtain ⟨b, hb, hb'⟩ := hj₂
    have hab : a ≠ b := by
      rintro rfl
      obtain ⟨x⟩ := (htype a).connectedSpace.toNonempty
      obtain ⟨y, hy⟩ := ha' (Set.mem_image_of_mem _ x.2)
      obtain ⟨y', hy'⟩ := hb' (Set.mem_image_of_mem _ x.2)
      exact Sum.inl_ne_inr (hy.trans hy'.symm)
    have h2 : Surface.chiMinusOfType (g a) (n a) + Surface.chiMinusOfType (g b) (n b) ≤ c := by
      rw [hsum, ← Finset.sum_pair (f := fun i => Surface.chiMinusOfType (g i) (n i)) hab]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    unfold Surface.chiMinusOfType at h2
    omega

/-- In `Σ₂ × P` the class of a slice has all of its non-zero multiples carried only by surfaces
of complexity at least `2`. -/
theorem exists_isSurfaceClass_genusTwo_multiples {P : Type} [TopologicalSpace P] (p : P) :
    ∃ β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Surface.standard 2)),
      IsSurfaceClass (Set.univ : Set (Surface.standard 2)) β ∧
      ∀ (m : ℤ), m ≠ 0 → ∀ (S : Set (Surface.standard 2 × P)) (c : ℕ),
        IsSurfaceClass S (m • (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨fun x => (x, p), continuous_id.prodMk continuous_const⟩ :
              C(Surface.standard 2, Surface.standard 2 × P)))).hom β) →
        Surface.HasChiMinus S c → 2 ≤ c := by
  obtain ⟨z, hz, hS⟩ := exists_isSurfaceClass_genusTwo
  refine ⟨_, hS, fun m hm S c hSα hc => ?_⟩
  by_contra hlt
  obtain ⟨Φ, hΦ⟩ := exists_circleCup_homology
    ((Surface.angleDir 2 0).comp
      (ContinuousMap.fst : C(Surface.standard 2 × P, Surface.standard 2)))
    ((Surface.heightDir 2 0).comp
      (ContinuousMap.fst : C(Surface.standard 2 × P, Surface.standard 2)))
  have h0 := circleCup_homology_eq_zero_of_hasChiMinus ContinuousMap.fst Φ hΦ hSα hc
    (not_le.1 hlt)
  have hv : Φ _ = 4 * Real.pi ^ 2 :=
    (circleCup_homology_map (⟨fun x => (x, p), continuous_id.prodMk continuous_const⟩ :
      C(Surface.standard 2, Surface.standard 2 × P)) _ _ Φ hΦ z _ _ hz).trans
      (sum_circleCup_angleDir_heightDir 0)
  rw [map_zsmul, hv, zsmul_eq_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact hm (by exact_mod_cast h0)
  · exact (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2).ne' h0

end AlgebraicTopology
