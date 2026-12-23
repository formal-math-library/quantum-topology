/-
Simplices are cells.
-/
import Canon.Lemmas.CobordismGeneral.ClassifyingSpace.CellPoints
import Canon.Lemmas.Supplements.TuraevViro.TubeSpaces
import Canon.Lemmas.Topology.SimplexToClosedBallBijective

/-!
# The simplices of a triangulated space with discs

An open simplex of a triangulated space has a characteristic map from a closed ball.  The sphere
goes to the proper faces of the simplex.
-/

open Set Function Topology Metric

namespace Supplements.Tubes

/-- A map of a space that is a closed ball with the interior `U` gives a characteristic map. -/
theorem exists_ball_map {A Y : Type*} [TopologicalSpace A] [TopologicalSpace Y] {n : ℕ}
    (ψ : A ≃ₜ closedBall (0 : Fin n → ℝ) 1) {U : Set A}
    (hU : ∀ a, (ψ a : Fin n → ℝ) ∈ ball 0 1 ↔ a ∈ U) {f : A → Y} (hf : Continuous f)
    (hi : InjOn f U) :
    ∃ φ : (Fin n → ℝ) → Y, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (ball 0 1) ∧
      φ '' ball 0 1 = f '' U ∧ ∀ x ∈ sphere (0 : Fin n → ℝ) 1, ∃ a ∉ U, φ x = f a := by
  classical
  let φ : (Fin n → ℝ) → Y := fun y => f (ψ.symm
    (if h : y ∈ closedBall 0 1 then ⟨y, h⟩ else ⟨0, mem_closedBall_self zero_le_one⟩))
  have hφ : ∀ a, φ (ψ a) = f a := fun a => by
    show f (ψ.symm (dite _ _ _)) = f a
    rw [dif_pos (ψ a).2, Subtype.coe_eta, ψ.symm_apply_apply]
  have hψ : ∀ y ∈ closedBall (0 : Fin n → ℝ) 1, ∃ a, (ψ a : Fin n → ℝ) = y := fun y hy =>
    ⟨ψ.symm ⟨y, hy⟩, by simp⟩
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (hf.comp ψ.symm.continuous).congr fun y => ?_
    obtain ⟨a, rfl⟩ := ψ.surjective y
    simp [hφ]
  · intro y hy y' hy' h
    obtain ⟨a, rfl⟩ := hψ y (ball_subset_closedBall hy)
    obtain ⟨a', rfl⟩ := hψ y' (ball_subset_closedBall hy')
    rw [hφ, hφ] at h
    rw [hi ((hU a).1 hy) ((hU a').1 hy') h]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := hψ y (ball_subset_closedBall hy)
      exact ⟨a, (hU a).1 hy, (hφ a).symm⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, (hU a).2 ha, hφ a⟩
  · intro y hy
    obtain ⟨a, rfl⟩ := hψ y (sphere_subset_closedBall hy)
    exact ⟨a, fun h => sphere_disjoint_ball.le_bot ⟨hy, (hU a).2 h⟩, hφ a⟩

/-- An open simplex of the triangulated space is a cell. -/
theorem exists_simplex_map {X N : Type} [TopologicalSpace X] [TopologicalSpace N] {m : ℕ}
    {L : AbstractSimplicialComplex (Fin m)} (h : L.stdRealization ≃ₜ X) (c : N → X)
    {s : Finset (Fin m)} (hs : s ∈ L.faces) :
    ∃ φ : (Fin (s.card - 1) → ℝ) → WithDiscs c, ContinuousOn φ (closedBall 0 1) ∧
      InjOn φ (ball 0 1) ∧ φ '' ball 0 1 = Quot.mk _ '' openSimplex h s ∧
        ∀ x ∈ sphere (0 : Fin (s.card - 1) → ℝ) 1, ∃ t ∈ L.faces, t ⊂ s ∧
          φ x ∈ Quot.mk _ '' openSimplex h t := by
  have hcard : s.card = s.card - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos (L.isRelLowerSet_faces hs).1.card_pos).symm
  let g := s.orderEmbOfFin hcard
  have hg : ∀ i, i ∈ s ↔ i ∈ range g := fun i => by
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
  have hmap : ∀ t : stdSimplex ℝ (Fin (s.card - 1 + 1)),
      ∀ i, 0 < stdSimplex.map g t i ↔ ∃ j, g j = i ∧ 0 < t j :=
    CobordismGeneral.pos_map_iff g
  have hmem : ∀ t : stdSimplex ℝ (Fin (s.card - 1 + 1)),
      (stdSimplex.map g t : Fin m → ℝ) ∈ L.stdRealization := fun t => by
    refine mem_biUnion hs ⟨(stdSimplex.map g t).2, fun i hi => ?_⟩
    refine le_antisymm (not_lt.1 fun h0 => hi ?_) (stdSimplex.zero_le _ i)
    obtain ⟨j, rfl, -⟩ := (hmap t i).1 h0
    exact (hg _).2 ⟨j, rfl⟩
  let f : stdSimplex ℝ (Fin (s.card - 1 + 1)) → WithDiscs c :=
    fun t => Quot.mk _ (.inl (h ⟨_, hmem t⟩))
  have hf : Continuous f := continuous_quot_mk.comp (continuous_inl.comp (h.continuous.comp
    (Continuous.subtype_mk (continuous_subtype_val.comp (stdSimplex.continuous_map g)) _)))
  have hi : Injective f := fun t t' ht => by
    have h' := congrArg Subtype.val (h.injective (mk_inl_eq_inl.1 ht))
    refine stdSimplex.ext (funext fun i => ?_)
    rw [← CobordismGeneral.map_apply_of_injective g g.injective t i,
      ← CobordismGeneral.map_apply_of_injective g g.injective t' i]
    exact congrFun h' (g i)
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_ball_map (stdSimplex.toClosedBallHomeomorph (s.card - 1))
    (U := {t | ∀ i, 0 < t i}) (fun t => by
      rw [mem_ball_zero_iff]
      exact stdSimplex.norm_toClosedBall_lt_one_iff _ t) hf hi.injOn
  refine ⟨φ, h1, h2, h3.trans ?_, fun x hx => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      refine ⟨_, ⟨⟨_, hmem t⟩, fun i => ?_, rfl⟩, rfl⟩
      rw [hg]
      exact (hmap t i).trans (exists_congr fun j => and_iff_left (ht j))
    · rintro _ ⟨_, ⟨⟨z, hz⟩, hzs, rfl⟩, rfl⟩
      have hz' : z ∈ stdSimplex ℝ (Fin m) := by
        obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 hz
        exact hu.1
      have h0 : ∀ i ∉ range g, z i = 0 := fun i hi =>
        le_antisymm (not_lt.1 fun hi' => hi ((hg i).1 ((hzs i).1 hi'))) (hz'.1 i)
      let t : stdSimplex ℝ (Fin (s.card - 1 + 1)) := ⟨fun j => z (g j), fun j => hz'.1 _,
        (Fintype.sum_of_injective g g.injective _ z h0 fun _ => rfl).trans hz'.2⟩
      refine ⟨t, fun j => (hzs _).2 ((hg _).2 ⟨j, rfl⟩), ?_⟩
      refine congrArg (fun z => Quot.mk _ (Sum.inl (h z))) (Subtype.ext (funext fun i => ?_))
      by_cases hi : i ∈ range g
      · obtain ⟨j, rfl⟩ := hi
        exact CobordismGeneral.map_apply_of_injective g g.injective t j
      · show stdSimplex.map g t i = z i
        rw [h0 i hi]
        exact le_antisymm (not_lt.1 fun h' => hi (((hmap t i).1 h').imp fun _ h => h.1))
          (stdSimplex.zero_le _ i)
  · obtain ⟨t, ht, hxt⟩ := h4 x hx
    let u : Finset (Fin m) := {i | 0 < stdSimplex.map g t i}
    have hu : ∀ i, 0 < stdSimplex.map g t i ↔ i ∈ u := fun i => by
      simp only [u, Finset.mem_filter_univ]
    have hus : u ⊆ s := fun i hi => (hg i).2 (((hmap t i).1 ((hu i).2 hi)).imp fun _ h => h.1)
    refine ⟨u, (L.isRelLowerSet_faces hs).2 hus ?_, hus.ssubset_of_ne fun h' => ht fun j => ?_, ?_⟩
    · by_contra hne
      have := stdSimplex.sum_eq_one (stdSimplex.map g t)
      rw [Finset.sum_eq_zero fun i _ => le_antisymm (not_lt.1 fun h' => hne ⟨i, (hu i).1 h'⟩)
        (stdSimplex.zero_le _ i)] at this
      exact zero_ne_one this
    · rw [← CobordismGeneral.map_apply_of_injective g g.injective t j, hu, h', hg]
      exact ⟨j, rfl⟩
    · rw [hxt]
      exact ⟨_, ⟨⟨_, hmem t⟩, hu, rfl⟩, rfl⟩

end Supplements.Tubes
