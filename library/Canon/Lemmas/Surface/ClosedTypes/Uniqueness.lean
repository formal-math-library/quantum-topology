/-
Gluings with folded circles only are determined by genus and number of circles.
-/
import Canon.Lemmas.Surface.ClosedTypes.Boundary
import Canon.Lemmas.Surface.ClosedTypes.Gluing
import Canon.Lemmas.Surface.ClosedTypes.Split
import Canon.Lemmas.Surface.BoundaryGluing.Model
import Canon.Lemmas.Surface.TypeCompact

/-!
# Gluings with folded circles only

* `Surface.IsOfType.exists_homeomorph_of_circles`: two surfaces of one type are homeomorphic by
  a homeomorphism which carries marked boundary circles to marked boundary circles.
* `Surface.IsClosedGluing.nonempty_homeomorph`: the gluings with `a` folded circles of a surface
  of genus `g` and no tubes are all homeomorphic.
* `Surface.exists_isClosedGluing`: they exist.
* `Surface.IsClosedGluing.of_isOfType`: a closed orientable surface is a gluing with nothing glued.
-/

open Set Function Metric Topology

namespace Surface

/-- Two surfaces of type `(g, n, 0)` with all their boundary circles marked are homeomorphic by a
homeomorphism which carries each marked circle to the corresponding one, up to its direction. -/
theorem IsOfType.exists_homeomorph_of_circles {S T : Type*} [TopologicalSpace S]
    [TopologicalSpace T] {g n : ℕ} (hS : IsOfType S g n 0) (hT : IsOfType T g n 0)
    {γ : Fin n → Circle → S} (hγc : ∀ i, Continuous (γ i)) (hγi : ∀ i, Injective (γ i))
    (hγb : ∀ i z, ¬ IsPlanarAt (γ i z))
    (hγd : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j)))
    {δ : Fin n → Circle → T} (hδc : ∀ i, Continuous (δ i)) (hδi : ∀ i, Injective (δ i))
    (hδb : ∀ i z, ¬ IsPlanarAt (δ i z))
    (hδd : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j))) :
    ∃ (H : S ≃ₜ T) (ε : Fin n → ℤˣ), ∀ i z, H (γ i z) = δ i (z ^ ((ε i : ℤˣ) : ℤ)) := by
  obtain ⟨E, hE, hEd, -, -⟩ := exists_isOfType g n
  obtain ⟨H₁, ε₁, h₁⟩ :=
    (show IsOfType S g (n + 0) 0 from hS).exists_homeomorph_compl_discs_of_circles
    (k := n) (m := 0) hγc hγi hγb hγd ⟨Homeomorph.refl _⟩ (E := E) hE hEd
  obtain ⟨H₂, ε₂, h₂⟩ :=
    (show IsOfType T g (n + 0) 0 from hT).exists_homeomorph_compl_discs_of_circles
    (k := n) (m := 0) hδc hδi hδb hδd ⟨Homeomorph.refl _⟩ (E := E) hE hEd
  refine ⟨H₁.trans H₂.symm, fun i => ε₁ i * ε₂ i, fun i z => ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
  refine Subtype.ext ?_
  rw [h₁, h₂, ← zpow_mul, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

/-- A closed orientable surface is a gluing with nothing glued. -/
theorem IsClosedGluing.of_isOfType {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℕ}
    (h : IsOfType X g 0 0) : IsClosedGluing X g 0 0 := by
  obtain ⟨D, P, -, -, -, -, ⟨e⟩⟩ := id h
  have hP := h.of_homeomorph e
  exact ⟨_, inferInstance, hP.compactSpace, inferInstance, fun i => i.elim0, fun i => i.elim0,
    e.symm, hP,
    { continuous_circle := by
        rintro (i | ⟨i, s⟩ | i) <;> exact i.elim0
      injective_circle := by
        rintro (i | ⟨i, s⟩ | i) <;> exact i.elim0
      not_isPlanarAt := by
        rintro (i | ⟨i, s⟩ | i) <;> exact i.elim0
      pairwise_disjoint := by
        rintro (i | ⟨i, s⟩ | i) <;> exact i.elim0
      continuous := e.symm.continuous
      eq_iff := fun x y => ⟨fun h => Or.inl (e.symm.injective h), by
        rintro (rfl | ⟨i, -⟩ | ⟨i, -⟩)
        · rfl
        · exact i.elim0
        · exact i.elim0⟩ }, e.symm.surjective⟩

/-- Every genus and number of folded circles occurs in a compact Hausdorff gluing. -/
theorem exists_isClosedGluing (g a : ℕ) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y),
      IsClosedGluing Y g a 0 := by
  obtain ⟨E, hE, hEd, hcpt, hP⟩ := exists_isOfType g a
  have hmem : ∀ i z, E i (circlePlane z) ∈ (⋃ j, E j '' ball 0 1)ᶜ := by
    intro i z hz
    obtain ⟨j, v, hv, hvz⟩ := mem_iUnion.1 hz
    by_cases hij : j = i
    · subst hij
      rw [(hE j).injective hvz, mem_ball_zero_iff, norm_circlePlane] at hv
      exact lt_irrefl _ hv
    · exact disjoint_left.1 (hEd hij) ⟨v, ball_subset_closedBall hv, hvz⟩
        ⟨circlePlane z, by rw [mem_closedBall_zero_iff, norm_circlePlane], rfl⟩
  let γ : Fin a → Circle → ↥(⋃ j, E j '' ball 0 1)ᶜ := fun i z => ⟨_, hmem i z⟩
  have hc : ∀ i, Continuous (γ i) := fun i =>
    ((hE i).continuous.comp continuous_circlePlane).subtype_mk _
  have hi : ∀ i, Injective (γ i) := fun i z w h =>
    injective_circlePlane ((hE i).injective (congrArg Subtype.val h))
  have hd : ∀ i j, i ≠ j → Disjoint (range (γ i)) (range (γ j)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro x ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hEd hij)
      ⟨circlePlane z, by rw [mem_closedBall_zero_iff, norm_circlePlane], rfl⟩
      ⟨circlePlane w, by rw [mem_closedBall_zero_iff, norm_circlePlane], congrArg Subtype.val hw⟩
  have hgc : ∀ k, Continuous (gluingCircles γ (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) k) := by
    rintro (i | ⟨i, s⟩ | i)
    exacts [hc i, i.elim0, i.elim0]
  have hgi : ∀ k, Injective (gluingCircles γ (fun i : Fin 0 => i.elim0)
      (fun i : Fin 0 => i.elim0) k) := by
    rintro (i | ⟨i, s⟩ | i)
    exacts [hi i, i.elim0, i.elim0]
  have hgd : Pairwise fun k l => Disjoint
      (range (gluingCircles γ (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) k))
      (range (gluingCircles γ (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) l)) := by
    rintro (i | ⟨i, s⟩ | i) (j | ⟨j, t⟩ | j) hij
    all_goals first | exact i.elim0 | exact j.elim0 | exact hd i j fun h => hij (h ▸ rfl)
  obtain ⟨Y, _, _, _, q, hqc, hqs, hq⟩ := exists_circle_gluing γ (fun i => i.elim0) hgc hgi hgd
  refine ⟨Y, inferInstance, inferInstance, inferInstance, _, inferInstance, hcpt, inferInstance,
    γ, fun i => i.elim0, q, hP,
    { continuous_circle := hgc
      injective_circle := hgi
      not_isPlanarAt := ?_
      pairwise_disjoint := hgd
      continuous := hqc
      eq_iff := hq }, hqs⟩
  rintro (i | ⟨i, s⟩ | i) z
  · exact (not_isPlanarAt_compl_iUnion_iff (StandardModel.exists_chart g)
      (fun j => (hE j).continuous) _).2
      (mem_iUnion.2 ⟨i, circlePlane z, by rw [mem_sphere_zero_iff_norm, norm_circlePlane], rfl⟩)
  · exact i.elim0
  · exact i.elim0

/-- **Uniqueness.**  Gluings of surfaces of one genus along one number of folded circles, and
nothing else, are homeomorphic. -/
theorem IsClosedGluing.nonempty_homeomorph {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {g a : ℕ} (hX : IsClosedGluing X g a 0)
    (hY : IsClosedGluing Y g a 0) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨P, _, _, _, γ, γt, q, hP, hq, hqs⟩ := hX
  obtain ⟨Q, _, _, _, δ, δt, r, hQ, hr, hrs⟩ := hY
  obtain ⟨H, ε, hH⟩ := (show IsOfType P g a 0 from hP).exists_homeomorph_of_circles
    (show IsOfType Q g a 0 from hQ)
    (fun i => hq.continuous_circle (Sum.inl i)) (fun i => hq.injective_circle (Sum.inl i))
    (fun i z => hq.not_isPlanarAt (Sum.inl i) z)
    (fun i j h => hq.pairwise_disjoint fun h' => h (Sum.inl_injective h'))
    (fun i => hr.continuous_circle (Sum.inl i)) (fun i => hr.injective_circle (Sum.inl i))
    (fun i z => hr.not_isPlanarAt (Sum.inl i) z)
    (fun i j h => hr.pairwise_disjoint fun h' => h (Sum.inl_injective h'))
  obtain ⟨e, -⟩ := exists_homeomorph_of_fibres_eq hq.continuous hqs
    (hr.continuous.comp H.continuous) (hrs.comp H.surjective) fun x y => by
      rw [hq.eq_iff, Function.comp_apply, Function.comp_apply, hr.eq_iff]
      constructor
      · rintro (rfl | ⟨i, z, rfl, rfl⟩ | ⟨i, -⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨i, z ^ (ε i : ℤ), hH i z, by
            rw [← neg_zpow_units]
            exact hH i (-z)⟩)
        · exact i.elim0
      · rintro (h | ⟨i, z, h₁, h₂⟩ | ⟨i, -⟩)
        · exact Or.inl (H.injective h)
        · refine Or.inr (Or.inl ⟨i, z ^ (ε i : ℤ), H.injective ?_, H.injective ?_⟩)
          · refine h₁.trans ((hH i _).trans ?_).symm
            exact congrArg (δ i) (zpow_units_zpow_units _ _)
          · refine h₂.trans ((hH i _).trans ?_).symm
            refine congrArg (δ i) ?_
            rw [neg_zpow_units]
            exact congrArg Neg.neg (zpow_units_zpow_units _ _)
        · exact i.elim0
  exact ⟨e⟩

end Surface
