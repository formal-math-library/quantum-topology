/-
A loop of diffeomorphisms of a surface, made the identity near the boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CollarStraighten
import Canon.Lemmas.StatementNotions.OpenModuli.RelativeLoops

/-!
# Straightening a loop of diffeomorphisms near the boundary

A loop of diffeomorphisms of a surface which twists none of finitely many boundary circles is
homotopic to one that is the identity near these circles, relative to any fixed set that contains
with a point of a collar its half line to the end.

## Main results

* `StatementNotions.OpenModuli.exists_homotopicRel_eq_self_near_ends`.
-/

open Set Filter Topology Function Manifold
open StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A loop of diffeomorphisms does not twist the end of a collar: an angle of the track of a point
has the same value for all large parameters. -/
def NoTwist (f : Move (𝓡∂ 2) P S) (c : EuclideanHalfSpace 1 × Circle → S) : Prop :=
  ∀ θ : P → ℝ, Continuous θ →
    (∀ p, f.toFun (p, c (halfLineMk 0, 1)) = c (halfLineMk 0, Circle.exp (θ p))) →
    ∃ R : ℝ, ∀ p p', R ≤ ‖p‖ → R ≤ ‖p'‖ → θ p = θ p'

/-- The angle has one value where the loop is the identity. -/
theorem NoTwist.eq_of_le {f : Move (𝓡∂ 2) P S} {c : EuclideanHalfSpace 1 × Circle → S}
    (h : NoTwist f c) (hinj : Injective c) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ p x, R ≤ ‖p‖ → f.toFun (p, x) = x) {θ : P → ℝ} (hθ : Continuous θ)
    (hθc : ∀ p, f.toFun (p, c (halfLineMk 0, 1)) = c (halfLineMk 0, Circle.exp (θ p))) {p p' : P}
    (hp : R ≤ ‖p‖) (hp' : R ≤ ‖p'‖) : θ p = θ p' := by
  obtain ⟨R', hR'⟩ := h θ hθ hθc
  set T : ℝ := max R' 0 / R with hT
  have hT0 : 0 ≤ T := div_nonneg (le_max_right _ _) hR0.le
  have hnorm : ∀ (p : P) (t : ℝ), ‖(1 + t ^ 2) • p‖ = (1 + t ^ 2) * ‖p‖ := fun p t => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hone : ∀ p, R ≤ ‖p‖ → Circle.exp (θ p) = 1 := fun p hp =>
    (congrArg Prod.snd (hinj ((hR p _ hp).symm.trans (hθc p)))).symm
  have key : ∀ p, R ≤ ‖p‖ → θ ((1 + T ^ 2) • p) = θ p ∧ R' ≤ ‖(1 + T ^ 2) • p‖ := fun p hp => by
    refine ⟨?_, ?_⟩
    · exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq
        (g₁ := fun t : ℝ => θ ((1 + t ^ 2) • p)) (g₂ := fun _ => θ p) (hθ.comp (by fun_prop))
        continuous_const (funext fun t => by
          show Circle.exp (θ ((1 + t ^ 2) • p)) = Circle.exp (θ p)
          rw [hone p hp, hone _ (by
            rw [hnorm]
            nlinarith [norm_nonneg p, sq_nonneg t])]) 0 (by simp)) T
    · have h1 : T * R = max R' 0 := div_mul_cancel₀ _ hR0.ne'
      rw [hnorm]
      have h2 : T * R ≤ (1 + T ^ 2) * ‖p‖ :=
        mul_le_mul (by nlinarith [sq_nonneg (T - 1)]) hp hR0.le (by positivity)
      exact (le_max_left R' 0).trans (h1 ▸ h2)
  rw [← (key p hp).1, ← (key p' hp').1]
  exact hR' _ _ (key p hp).2 (key p' hp').2

variable [FiniteDimensional ℝ P] [Nontrivial P] [T2Space S]
  {ι : Type*} [Finite ι] {c : ι → EuclideanHalfSpace 1 × Circle → S}

/-- **Straightening near several boundary circles.** -/
theorem exists_homotopicRel_eq_self_near_ends
    (hc : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (c i))
    (hinj : ∀ i, Injective (c i)) (hdisj : Pairwise (Disjoint on fun i => range (c i)))
    {f : Move (𝓡∂ 2) P S} (hf : f.IsLoop) (hdeg : ∀ i, NoTwist f (c i))
    {A : Set S} (hA : ∀ p, ∀ x ∈ A, f.toFun (p, x) = x)
    (hsat : ∀ i t y, c i (t, y) ∈ A → ∀ t', halfLineCoord t' ≤ halfLineCoord t → c i (t', y) ∈ A) :
    ∃ g : Move (𝓡∂ 2) P S, HomotopicRel A f g ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ i p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < ε →
        g.toFun (p, c i z) = c i z := by
  classical
  have := Fintype.ofFinite ι
  have hoff : ∀ {i j}, i ≠ j → ∀ z, c j z ∉ range (c i) := fun {i j} hij z hz =>
    Set.disjoint_left.1 (hdisj hij) hz (mem_range_self z)
  suffices key : ∀ s : Finset ι, ∃ g : Move (𝓡∂ 2) P S, HomotopicRel A f g ∧
      (∀ i ∉ s, ∀ p y, g.toFun (p, c i (halfLineMk 0, y)) = f.toFun (p, c i (halfLineMk 0, y))) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ∀ p (z : EuclideanHalfSpace 1 × Circle), halfLineCoord z.1 < ε →
        g.toFun (p, c i z) = c i z by
    obtain ⟨g, hg, -, ε, hε, h⟩ := key Finset.univ
    exact ⟨g, hg, ε, hε, fun i => h i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f, .refl hf hA, fun _ _ _ _ => rfl, 1, one_pos, by simp⟩
  | insert i s hi ih =>
    obtain ⟨g, hg, hgf, ε, hε, hgs⟩ := ih
    obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ p x, R ≤ ‖p‖ → g.toFun (p, x) = x := by
      obtain ⟨R, hR⟩ := hg.isLoop_right
      exact ⟨max R 1, lt_max_of_lt_right one_pos, fun p x hp => hR p x (le_of_max_le_left hp)⟩
    have hgA := fun p x hx => hg.right_eq p (x := x) hx
    -- the track of the points of the circle is that of the given loop
    have hgi : NoTwist g (c i) := fun θ hθ h => hdeg i θ hθ fun p => by rw [← hgf i hi, h]
    obtain ⟨F, δ, hδ, hF0, hF1, hFR, hFoff, hFfix⟩ :=
      exists_homotopy_eq_self_near_end (hc i) (hinj i) g hR fun θ hθ h p p' hp hp' =>
        hgi.eq_of_le (hinj i) hR0 hR hθ h hp hp'
    refine ⟨F.comap (fun p => (1, p)) (contDiff_const.prodMk contDiff_id), hg.trans
      ⟨F, hF0, fun _ _ => rfl, ⟨R, hFR⟩, fun t p x hx => ?_⟩, fun j hj p y => ?_, min ε δ,
      lt_min hε hδ, fun j hj p z hz => ?_⟩
    · by_cases h : x ∈ range (c i)
      · obtain ⟨⟨t', y⟩, rfl⟩ := h
        exact hFfix t' y (fun p t'' ht => hgA p _ (hsat i t' y hx t'' ht)) t p
      · rw [hFoff t p x (by rwa [hgA p x hx]), hgA p x hx]
    · rw [Finset.mem_insert, not_or] at hj
      rw [← hgf j hj.2]
      refine hFoff 1 p _ ?_
      obtain ⟨y', hy'⟩ := exists_apply_end (hc j) g hR p y
      rw [hy']
      exact hoff (Ne.symm hj.1) _
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hF1 p z (lt_of_lt_of_le hz (min_le_right _ _))
      · have h := hgs j hj p z (lt_of_lt_of_le hz (min_le_left _ _))
        have hij : i ≠ j := fun e => hi (e ▸ hj)
        exact (hFoff 1 p _ (by rw [h]; exact hoff hij z)).trans h

end StatementNotions.OpenModuli
