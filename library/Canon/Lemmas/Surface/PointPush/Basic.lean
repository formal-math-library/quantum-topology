/-
Bookkeeping for the point-pushing map: loop classes and their representatives, diffeomorphisms
fixing a marked point.
-/
import Canon.Surface.MappingClassGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Loop classes and diffeomorphisms fixing a point

* `FundamentalGroup.exists_fromPath_mk`, `FundamentalGroup.fromPath_mk_eq_iff`,
  `FundamentalGroup.fromPath_mk_refl`, `FundamentalGroup.fromPath_mk_trans`: every element of
  the fundamental group is the class of a loop, two loops have the same class exactly when they
  are homotopic, the constant loop has class `1`, and the class of `p.trans q` (first `p`, then
  `q`) is the product of the class of `q` with the class of `p`, in this order.
* `Surface.mem_diffeoGroup_singleton_iff`: the members of `Surface.diffeoGroup o {x₀}` are the
  members of `Surface.diffeoGroup o ∅` that fix `x₀`.
* `Surface.exists_path_track`: the track `t ↦ F t x` of a point under a smooth family `F` is a
  path.
-/

open scoped Manifold ContDiff

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- Every element of the fundamental group is the class of a loop. -/
theorem exists_fromPath_mk (γ : FundamentalGroup X x) :
    ∃ q : Path x x, fromPath (Path.Homotopic.Quotient.mk q) = γ :=
  Path.Homotopic.Quotient.mk_surjective γ

/-- Two loops have the same class in the fundamental group exactly when they are homotopic
relative to the endpoints. -/
theorem fromPath_mk_eq_iff {p q : Path x x} :
    fromPath (Path.Homotopic.Quotient.mk p) = fromPath (Path.Homotopic.Quotient.mk q) ↔
      p.Homotopic q :=
  Path.Homotopic.Quotient.eq

/-- The constant loop has the class `1`. -/
theorem fromPath_mk_refl : fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) = 1 :=
  rfl

/-- The class of the loop `p.trans q`, which runs through `p` and then through `q`, is the
product of the class of `q` with the class of `p`. -/
theorem fromPath_mk_trans (p q : Path x x) :
    fromPath (Path.Homotopic.Quotient.mk (p.trans q)) =
      fromPath (Path.Homotopic.Quotient.mk q) * fromPath (Path.Homotopic.Quotient.mk p) :=
  rfl

end FundamentalGroup

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {x₀ : S}

/-- The group of the manifold marked at the single point `x₀` consists of the members of the
group of the unmarked manifold that fix `x₀`. -/
theorem mem_diffeoGroup_singleton_iff {f : S ≃ₜ S} :
    f ∈ diffeoGroup o {x₀} ↔ f ∈ diffeoGroup o ∅ ∧ f x₀ = x₀ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, Set.image_empty _⟩, ?_⟩
    have h3 : f '' {x₀} = {x₀} := h2
    rw [Set.image_singleton] at h3
    exact Set.singleton_eq_singleton_iff.1 h3
  · rintro ⟨⟨h1, -⟩, h2⟩
    refine ⟨h1, ?_⟩
    show f '' {x₀} = {x₀}
    rw [Set.image_singleton, h2]

/-- A member of the group of the manifold marked at `x₀` fixes `x₀`. -/
theorem apply_eq_of_mem_diffeoGroup_singleton {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o {x₀}) :
    f x₀ = x₀ :=
  (mem_diffeoGroup_singleton_iff.1 hf).2

/-- A member of the group of the manifold marked at `x₀` is a member of the group of the
unmarked manifold. -/
theorem mem_diffeoGroup_empty_of_mem_singleton {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o {x₀}) :
    f ∈ diffeoGroup o ∅ :=
  (mem_diffeoGroup_singleton_iff.1 hf).1

omit [IsManifold I ∞ S] in
/-- The track of a point `x` under a family `F` of homeomorphisms that is smooth in time and point
together is a path from `F 0 x` to `F 1 x`. -/
theorem exists_path_track {F : ℝ → S ≃ₜ S}
    (hFs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun w : ℝ × S => F w.1 w.2)) {x y z : S}
    (h0 : F 0 x = y) (h1 : F 1 x = z) : ∃ p : Path y z, ∀ t : unitInterval, p t = F t x := by
  have h1c : Continuous fun w : ℝ × S => F w.1 w.2 := hFs.continuous
  have h2c : Continuous fun t : unitInterval => ((t : ℝ), x) :=
    continuous_subtype_val.prodMk continuous_const
  have hc : Continuous fun t : unitInterval => F t x := h1c.comp h2c
  exact ⟨{ toFun := fun t => F t x, continuous_toFun := hc, source' := h0, target' := h1 },
    fun _ => rfl⟩

end Surface
