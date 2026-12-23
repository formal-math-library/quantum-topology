/-
Vectors over the points of a configuration are a homogenisation of it.
-/
import Canon.Published3.PointConfiguration.Homogenization
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Projective

/-!
# Homogenisations of a configuration

`SpineCalculus.Regular.IsConeOver τ π P pt v` says that the vectors `v i`, `i ∈ P`, lie over the
different points `pt i` of `E` for a given height `τ` and a given projection `π`.  The official
notion `Published3.PointConfiguration.IsHomogenization` asks for an injective linear map `L` to
`E × ℝ` that puts the vectors on the rays of the points.  This map is the projection together with
the height, `L = π.prod τ`, and the two notions determine each other.

## Main results

* `Published3.Links.PointConfiguration.exists_isConeOver_iff`: the agreement, for a given height and
  projection and for some height and projection.
* `Published3.Links.PointConfiguration.isConeOver_iff_isHomogenization`: the notion of the proofs in
  terms of the official one, for a given height and projection.
* `Published3.Links.PointConfiguration.isHomogenization_iff`: the official notion in terms of the
  one of the proofs, also for points that coincide.
-/

namespace Published3.Links.PointConfiguration

open SpineCalculus.Regular Published3.PointConfiguration

variable {ι E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V] {P : Set ι}
  {pt : ι → E} {v : ι → V}

/-- **The two notions agree.**  For a given height `τ` and a given projection `π` the vectors
`v i`, `i ∈ P`, lie over the points `pt i` exactly when the points are different and `L = π.prod τ`
is a map as in the definition of a homogenisation: injective, and with `L (v i)` a positive multiple
of `(pt i, 1)`.  So there are such a height and projection exactly when the points are different and
the vectors are a homogenisation of them. -/
theorem exists_isConeOver_iff :
    (∀ (τ : V →ₗ[ℝ] ℝ) (π : V →ₗ[ℝ] E), IsConeOver τ π P pt v ↔ Set.InjOn pt P ∧
        Function.Injective (π.prod τ) ∧
          ∀ i ∈ P, ∃ c : ℝ, 0 < c ∧ π.prod τ (v i) = c • (pt i, 1)) ∧
      ((∃ (τ : V →ₗ[ℝ] ℝ) (π : V →ₗ[ℝ] E), IsConeOver τ π P pt v) ↔
        Set.InjOn pt P ∧ IsHomogenization (fun i : P => pt i) (fun i : P => v i)) := by
  have key (τ : V →ₗ[ℝ] ℝ) (π : V →ₗ[ℝ] E) : IsConeOver τ π P pt v ↔ Set.InjOn pt P ∧
      Function.Injective (π.prod τ) ∧
        ∀ i ∈ P, ∃ c : ℝ, 0 < c ∧ π.prod τ (v i) = c • (pt i, 1) := by
    constructor
    · refine fun h => ⟨h.injOn, fun x y hxy => h.injective ?_, fun i hi =>
        ⟨τ (v i), h.pos i hi, Prod.ext (h.proj i hi) (mul_one _).symm⟩⟩
      exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
    · rintro ⟨hpt, hL, h⟩
      refine ⟨fun x y hxy => hL ?_, fun i hi => ?_, fun i hi => ?_, hpt⟩
      · exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
      all_goals
        obtain ⟨c, hc, e⟩ := h i hi
        have h1 : π (v i) = c • pt i := congrArg Prod.fst e
        have h2 : τ (v i) = c := (congrArg Prod.snd e).trans (mul_one c)
        simp [h1, h2, hc]
  refine ⟨key, ?_⟩
  simp only [key]
  constructor
  · rintro ⟨τ, π, hpt, hL, h⟩
    exact ⟨hpt, π.prod τ, hL, fun i => h i i.2⟩
  · rintro ⟨hpt, L, hL, h⟩
    exact ⟨LinearMap.snd ℝ E ℝ ∘ₗ L, LinearMap.fst ℝ E ℝ ∘ₗ L, hpt, hL, fun i hi => h ⟨i, hi⟩⟩

/-- **The notion of the proofs from the official one**: the vectors `v i`, `i ∈ P`, lie over the
points `pt i` for a given height `τ` and a given projection `π` exactly when the points are
different, the linear map `π.prod τ` to `E × ℝ` is injective, and the images of the vectors together
with the vectors `(pt i, 1)` are a homogenisation of the points, each taken twice. -/
theorem isConeOver_iff_isHomogenization {τ : V →ₗ[ℝ] ℝ} {π : V →ₗ[ℝ] E} :
    IsConeOver τ π P pt v ↔ Set.InjOn pt P ∧ Function.Injective (π.prod τ) ∧
      IsHomogenization (Sum.elim (fun i : P => pt i) fun i : P => pt i)
        (Sum.elim (fun i : P => (pt i, (1 : ℝ))) fun i : P => π.prod τ (v i)) := by
  rw [exists_isConeOver_iff.1]
  refine and_congr_right' (and_congr_right'
    ⟨fun h => ⟨LinearMap.id, Function.injective_id, ?_⟩, ?_⟩)
  · rintro (i | i)
    · exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
    · exact h i i.2
  · rintro ⟨L, hL, h⟩ i hi
    obtain ⟨a, ha, h1⟩ := h (.inl ⟨i, hi⟩)
    obtain ⟨b, hb, h2⟩ := h (.inr ⟨i, hi⟩)
    have h1 : L (pt i, 1) = a • (pt i, 1) := h1
    have h2 : L (π.prod τ (v i)) = b • (pt i, 1) := h2
    refine ⟨b / a, div_pos hb ha, hL ?_⟩
    rw [h2, map_smul, h1, smul_smul, div_mul_cancel₀ _ ha.ne']

/-- **The official notion from the one of the proofs**: vectors are a homogenisation of points,
which may coincide, exactly when there are a height and a projection for which each single vector
lies over its point.  (The condition for the empty family says that the two maps determine a vector;
it follows from the others when there is a point.) -/
theorem isHomogenization_iff :
    IsHomogenization pt v ↔ ∃ (τ : V →ₗ[ℝ] ℝ) (π : V →ₗ[ℝ] E),
      IsConeOver τ π ∅ pt v ∧ ∀ i, IsConeOver τ π {i} pt v := by
  simp only [exists_isConeOver_iff.1, Set.injOn_empty, Set.injOn_singleton, Set.mem_singleton_iff,
    forall_eq, true_and, Set.mem_empty_iff_false, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨LinearMap.snd ℝ E ℝ ∘ₗ L, LinearMap.fst ℝ E ℝ ∘ₗ L, hL, fun i => ⟨hL, h i⟩⟩
  · rintro ⟨τ, π, hL, h⟩
    exact ⟨π.prod τ, hL, fun i => (h i).2⟩

end Published3.Links.PointConfiguration
