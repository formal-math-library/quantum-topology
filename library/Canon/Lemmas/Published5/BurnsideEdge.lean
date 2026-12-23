/-
A diagram on the cube of dimension one in the Burnside category, with a spatial refinement.
-/
import Canon.Lemmas.Burnside.CoherentExists
import Canon.Lemmas.Burnside.CubeArrowFunctor

/-!
# A diagram on the cube of dimension one

The functor of Example 4.32 of Lawson, Lipshitz and Sarkar: two elements at either vertex of the
cube `2^1` and a correspondence with four elements, three of which have the same source. It has a
spatial refinement of dimension one with the little intervals `[2i/7, (2i+1)/7]` for
`i = 0, 1, 2, 3`.

## Main definitions

* `Published5.BurnsideEdge.fourArrows`: the correspondence, with the functor
  `Burnside.cubeArrowFunctor fourArrows`.
* `Published5.BurnsideEdge.intervals`: the little intervals.

## Main results

* `Published5.BurnsideEdge.exists_boxes_eq`: a functor on `2^1` has a spatial refinement with any
  given collection of little boxes for its correspondence.
* `Published5.BurnsideEdge.map_eq_induced`: the map of the edge in such a refinement.
* `Published5.BurnsideEdge.induced_intervals`: the values of the disjoint box map of the intervals.
-/

universe u

open CategoryTheory BoxMap Burnside

namespace Published5

namespace BurnsideEdge

/-- The morphism of the cube `2^1` that is not an identity. -/
def edge : (⟨fun _ => true⟩ : Cube 1) ⟶ ⟨fun _ => false⟩ :=
  ⟨⟨fun _ => Bool.false_le _⟩⟩

/-- A morphism of the cube `2^1` that is not an identity leads from the vertex `1` to the
vertex `0`. -/
theorem eq_true_and_eq_false {x y : Cube 1} (f : x ⟶ y) (hf : ∀ h, f ≠ eqToHom h) :
    x = ⟨fun _ => true⟩ ∧ y = ⟨fun _ => false⟩ := by
  have key : ∀ {v w : Cube 1}, v.vertex 0 = w.vertex 0 → v = w := by
    rintro ⟨v⟩ ⟨w⟩ h
    exact congrArg Cube.mk (funext fun i => by rwa [Subsingleton.elim i 0])
  have hle := f.down.down 0
  have hne : x.vertex 0 ≠ y.vertex 0 := fun h => by
    obtain rfl := key h
    exact hf rfl rfl
  have hb : ∀ a b : Bool, b ≤ a → a ≠ b → a = true ∧ b = false := by decide
  exact ⟨key (hb _ _ hle hne).1, key (hb _ _ hle hne).2⟩

variable {k : ℕ}

/-- The diagram of a correspondence `A` on the cube `2^1` has a spatial refinement with a given
collection of little boxes for the edge. -/
theorem exists_boxes_eq {X Y : FiniteSet.{u}} (A : X ⟶ Y) (e : Config k A.source) :
    ∃ R : SpatialRefinement (cubeArrowFunctor A) k, ∀ t : Fin 0 → unitInterval,
      relabel (eqToHom (cubeArrowFunctor_map A (composePath edge.toPath).toLoc))
        (R.boxes edge.toPath t) = e := by
  have aux : ∀ (A' : X ⟶ Y) (h : A' = A), ∃ e₀ : Config k A'.source,
      relabel (eqToHom h) e₀ = e := by
    rintro _ rfl
    exact ⟨e, rfl⟩
  obtain ⟨e₀, he₀⟩ := aux _ (cubeArrowFunctor_map A (composePath edge.toPath).toLoc)
  have key : ∀ ⦃x y : Cube 1⦄ (p : Quiver.Path x y), IsChain 1 p →
      ∃ e' : Config k ((cubeArrowFunctor A).map (composePath p).toLoc).source, HEq e' e₀ := by
    intro x y p hp
    obtain ⟨f, rfl, hf⟩ : ∃ f : x ⟶ y, p = f.toPath ∧ ∀ h, f ≠ eqToHom h := by
      cases p with
      | nil => exact absurd hp.2.1 (lt_irrefl 0)
      | cons p f =>
        cases p with
        | nil => exact ⟨f, rfl, (noIdentity_toPath f).1 hp.1⟩
        | cons p g => exact absurd hp.2.2 (by simp [Quiver.Path.length_cons])
    obtain ⟨rfl, rfl⟩ := eq_true_and_eq_false f hf
    exact ⟨e₀, HEq.rfl⟩
  choose e' he' using key
  have hE : Coherent (cubeArrowFunctor A) k (fun _ _ p hp _ => e' p hp : BoxFamily _ k 1) := by
    refine ⟨fun _ _ _ _ => continuous_const, fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
    · rintro x z P hP t e' ⟨y, p, q, hp, hq, h, -, -⟩
      have hl := congrArg Quiver.Path.length h
      rw [Quiver.Path.length_comp] at hl
      have := hp.2.1
      have := hq.2.1
      have := hP.2.2
      omega
    · rintro w z' P hP t e' ⟨x, y, z, p, f, g, q, -, h, -, -⟩
      have hl := congrArg Quiver.Path.length h
      simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_toPath]
        at hl
      have := hP.2.2
      omega
  obtain ⟨R, hR⟩ := exists_spatialRefinement_of_coherent (chainLengthLE_cube 1) hE
  have hp : IsChain 1 edge.toPath := ⟨(noIdentity_toPath edge).2 fun h => by
    simpa using congrArg (fun v : Cube 1 => v.vertex 0) h, Nat.one_pos, le_rfl⟩
  refine ⟨R, fun t => ?_⟩
  have ht : t = fun j : Fin 0 => (0 : unitInterval) := funext fun j => j.elim0
  rw [← he₀, ht]
  exact congrArg _ ((hR edge.toPath hp fun _ => 0).trans (eq_of_heq (he' _ hp)))

/-- The map of the edge in a spatial refinement of the diagram of a correspondence `A` is the
disjoint box map of its collection of little boxes. -/
theorem map_eq_induced {X Y : FiniteSet.{u}} (A : X ⟶ Y) (e : Config k A.source)
    (R : SpatialRefinement (cubeArrowFunctor A) k) (t : Fin 0 → unitInterval)
    (h : relabel (eqToHom (cubeArrowFunctor_map A (composePath edge.toPath).toLoc))
      (R.boxes edge.toPath t) = e) (z : Wedge X.carrier k) :
    R.diagram.map edge.toPath (t, z) = induced A.source A.target e z := by
  rw [← h]
  exact (R.map_eq edge.toPath t z).trans (induced_relabel _ _ _).symm

/-- A set with two elements, which stand for `x` and `y` at the vertex `1` of the cube and for `z`
and `w` at the vertex `0`. -/
def twoSet : FiniteSet.{0} :=
  ⟨Bool, inferInstance⟩

/-- The correspondence of Example 4.32, with the elements `a, b, c, d` in this order: the source of
`a` is `x` and that of the others is `y`; the target of `d` is `w` and that of the others is `z`. -/
def fourArrows : twoSet ⟶ twoSet :=
  ⟨Fin 4, inferInstance, ![false, true, true, true], ![false, false, false, true]⟩

/-- The little intervals `[2i/7, (2i+1)/7]` for the elements of the correspondence. -/
noncomputable def intervals : Config 1 fourArrows.source :=
  Config.ofCoord _ (fun (i : Fin 4) _ => 2 * (i : ℝ) / 7)
    (fun (i : Fin 4) _ => (2 * (i : ℝ) + 1) / 7)
    (fun i _ => by positivity) (fun i _ => by linarith) (fun (i : Fin 4) _ => by
      have h : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.2
      linarith)
    fun (i j : Fin 4) hij _ => ⟨0, by
      rcases lt_or_gt_of_ne (show (i : Fin 4) ≠ j from hij) with h | h
      · have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        exact .inl (by linarith)
      · have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        exact .inr (by linarith)⟩

/-- The disjoint box map of the intervals stretches the interval of an element `i` of the
correspondence, in the sphere of its source, over the sphere of its target. -/
theorem induced_intervals (i : Fin 4) {q r : unitInterval} (h : (7 : ℝ) * q = 2 * i + r) :
    induced fourArrows.source fourArrows.target intervals
        (Wedge.mk (fourArrows.source i) fun _ => q) =
      Wedge.mk (fourArrows.target i) fun _ => r := by
  have hl (j : Fin 1) : intervals.lower i j = 2 * (i : ℝ) / 7 := rfl
  have hu (j : Fin 1) : intervals.upper i j = (2 * (i : ℝ) + 1) / 7 := rfl
  have hq (j : Fin 1) : intervals.lower i j ≤ q ∧ (q : ℝ) ≤ intervals.upper i j := by
    have hr := r.2
    constructor <;> linarith [hl j, hu j, hr.1, hr.2]
  refine (induced_mk_of_mem_Icc fourArrows.source fourArrows.target intervals i (fun _ => q)
    hq).trans (congrArg (Wedge.mk _) (funext fun j => Subtype.ext ?_))
  rw [coe_rescale_of_mem _ _ _ (intervals.lower_lt_upper i j) (hq j).1 (hq j).2]
  change ((q : ℝ) - intervals.lower i j) / (intervals.upper i j - intervals.lower i j) = r
  rw [hl, hu]
  field_simp
  linarith

end BurnsideEdge

end Published5
