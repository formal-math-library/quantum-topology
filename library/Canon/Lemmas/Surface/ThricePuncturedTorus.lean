/-
The torus with three punctures, cut into six ideal triangles.
-/
import Canon.Lemmas.FurtherNotions.LocallyPlanar.EdgeEnds
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.TorusType
import Canon.Surface.Punctured

/-!
# A triangulation of the torus with three punctures

The map `(z, w) ↦ (z³ / w, w)` is a threefold covering of the torus by itself.  It lifts the two
triangles of the torus to six triangles with their vertices at the three points over `(1, 1)`,
nine edges with two different ends each, and no two sides of one face on one edge.  There are only
three pairs of punctures, so some of the edges have the same two ends.

## Main definitions

* `Surface.ThricePuncturedTorus.punctures`: the three points.
* `Surface.ThricePuncturedTorus.triangulation`: the lifted triangulation.

## Main results

* `Surface.ThricePuncturedTorus.isPuncturedSurface_val`: the type is `(1, 3)`.
* `Surface.ThricePuncturedTorus.not_subsingleton_closure_edgeSet`: every edge has two ends.
-/

open Set

noncomputable section

namespace Surface.ThricePuncturedTorus

open IdealTriangulation

/-- The threefold covering of the torus by itself. -/
def cover (p : Circle × Circle) : Circle × Circle :=
  (p.1 ^ 3 / p.2, p.2)

/-- The three punctures: the points over `(1, 1)`. -/
def punctures : Set (Circle × Circle) :=
  cover ⁻¹' {1}

/-- The lift number `k` of the point of the torus with the coordinates `(a, b)` in the square. -/
def lift (k : Fin 3) (a b : ℝ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * ((a + b + (k : ℕ)) / 3)), Circle.exp (2 * Real.pi * b))

/-- Angles that differ by a whole turn give one point of the circle. -/
theorem exp_eq_exp_of_eq_add (m : ℤ) {a b : ℝ} (h : a = b + m) :
    Circle.exp (2 * Real.pi * a) = Circle.exp (2 * Real.pi * b) :=
  Circle.exp_eq_exp.2 ⟨m, by rw [h]; ring⟩

/-- A lift lies over its point. -/
theorem cover_lift (k : Fin 3) (a b : ℝ) :
    cover (lift k a b) = (Circle.exp (2 * Real.pi * a), Circle.exp (2 * Real.pi * b)) := by
  refine Prod.ext ?_ rfl
  show _ ^ 3 / _ = _
  simp only [lift]
  rw [← Circle.exp_natCast_mul, ← Circle.exp_sub, Circle.exp_eq_exp]
  exact ⟨(k : ℕ), by push_cast; ring⟩

/-- The lifts of a point are different. -/
theorem lift_injective {k k' : Fin 3} {a b : ℝ} (h : lift k a b = lift k' a b) : k = k' := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
  have e : ((k : ℕ) : ℝ) = (k' : ℕ) + 3 * m :=
    mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination 3 * hm)
  have e' : ((k : ℕ) : ℤ) = (k' : ℕ) + 3 * m := by exact_mod_cast e
  exact Fin.ext (by omega)

/-- Every point of the torus is a lift of a point of the square. -/
theorem exists_lift (y : Circle × Circle) :
    ∃ (k : Fin 3) (p : unitInterval × unitInterval), lift k p.1 p.2 = y := by
  obtain ⟨c, -, hc⟩ := exists_circle_exp_two_pi_mul y.1
  obtain ⟨b, hb, hb'⟩ := exists_circle_exp_two_pi_mul y.2
  refine ⟨⟨(⌊3 * c - b⌋ % 3).toNat, by omega⟩,
    (⟨Int.fract (3 * c - b), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨b, hb⟩),
    Prod.ext ?_ hb'⟩
  rw [← hc]
  refine Circle.exp_eq_exp.2 ⟨-(⌊3 * c - b⌋ / 3), ?_⟩
  have e : ((((⌊3 * c - b⌋ % 3).toNat : ℕ) : ℤ) : ℝ) =
      ((⌊3 * c - b⌋ - 3 * (⌊3 * c - b⌋ / 3) : ℤ) : ℝ) := by
    congr 1
    omega
  push_cast at e ⊢
  rw [Int.fract]
  linear_combination (2 * Real.pi / 3) * e

/-- The edge on each side of the six triangles: the type of its image in the torus and the lift of
the lower triangle beside it. -/
def side : Fin 2 × Fin 3 → Fin 3 → Fin 3 × Fin 3 := fun p i =>
  (torusSide p.1 i, ![![p.2, p.2, p.2], ![p.2, p.2 + 1, p.2 + 2]] p.1 i)

/-- The map of the triangle number `k` over the triangle `f`. -/
def map (p : Fin 2 × Fin 3) (x : stdSimplex ℝ (Fin 3)) : Circle × Circle :=
  lift p.2 (unitSquareMap p.1 x).1 (unitSquareMap p.1 x).2

/-- The triangles lie over those of the torus. -/
theorem cover_map (p : Fin 2 × Fin 3) (x : stdSimplex ℝ (Fin 3)) :
    cover (map p x) = torusMap p.1 x :=
  cover_lift _ _ _

/-- The triangle maps are continuous. -/
theorem continuous_map (p : Fin 2 × Fin 3) : Continuous (map p) := by
  have h := continuous_unitSquareMap p.1
  unfold map lift
  fun_prop

/-- The triangles cover the torus. -/
theorem exists_map (y : Circle × Circle) : ∃ p x, map p x = y := by
  obtain ⟨k, q, rfl⟩ := exists_lift y
  obtain ⟨f, x, hx⟩ := unitSquareMap_cover q
  exact ⟨(f, k), x, by simp only [map, hx]⟩

/-- Only vertices go to the punctures. -/
theorem map_mem_punctures_iff (p : Fin 2 × Fin 3) (x : stdSimplex ℝ (Fin 3)) :
    map p x ∈ punctures ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  rw [punctures, mem_preimage, cover_map]
  exact torusMap_mem_singleton p.1 x

/-- Every edge is a side. -/
theorem side_surjective (e : Fin 3 × Fin 3) : ∃ p i, side p i = e := by
  revert e
  decide

/-- No two sides of one face lie on one edge. -/
theorem side_injective (p : Fin 2 × Fin 3) : Function.Injective (side p) := by
  revert p
  decide

/-- No edge is a side three times. -/
theorem side_le_two : SideLeTwo side := by
  unfold SideLeTwo
  decide +kernel

/-- Glued points of an upper and a lower triangle agree. -/
theorem map_eq_of_glued {k k' : Fin 3} {i l : Fin 3} (hs : side (0, k) i = side (1, k') l)
    {x y : idealTriangle} (hx : (x : Fin 3 → ℝ) (i + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h1 : (y : Fin 3 → ℝ) l = (x : Fin 3 → ℝ) (i + 1))
    (h2 : (y : Fin 3 → ℝ) (l + 1) = (x : Fin 3 → ℝ) i) :
    map (0, k) (toSimplex x) = map (1, k') (toSimplex y) := by
  obtain ⟨a0, a1, a2, as, -, -, -⟩ := idealTriangle_facts x
  obtain ⟨c0, c1, c2, cs, -, -, -⟩ := idealTriangle_facts y
  simp only [map, lift, (unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_one _).1,
    (unitSquareMap_one _).2, toSimplex_apply, Prod.mk.injEq]
  fin_cases i <;> fin_cases l <;> fin_cases k' <;> simp [side, torusSide] at hs <;> subst hs <;>
    simp at hx hy h1 h2 ⊢ <;>
    constructor <;>
    first
      | exact exp_eq_exp_of_eq_add 0 (by push_cast; linarith)
      | exact exp_eq_exp_of_eq_add 1 (by push_cast; linarith)
      | exact exp_eq_exp_of_eq_add (-1) (by push_cast; linarith)

/-- Glued points of the triangles agree. -/
theorem map_eq_of_sideGlued {p q : (_ : Fin 2 × Fin 3) × idealTriangle}
    (h : SideGlued side p q) : map p.1 (toSimplex p.2) = map q.1 (toSimplex q.2) := by
  obtain ⟨⟨f, k⟩, x⟩ := p
  obtain ⟨⟨f', k'⟩, y⟩ := q
  obtain ⟨i, l, hne, hs, hp, hq, h1, h2⟩ := h
  have key : ∀ f f' k k' i l, side (f, k) i = side (f', k') l →
      ((f, k), i) ≠ ((f', k'), l) → (f = 0 ∧ f' = 1 ∨ f = 1 ∧ f' = 0) := by decide
  rcases key f f' k k' i l hs hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact map_eq_of_glued hs hp hq h1 h2
  · exact (map_eq_of_glued hs.symm hq hp h2.symm h1.symm).symm

/-- Two points of the triangles have the same image exactly when they are equal or glued. -/
theorem map_eq_iff (p q : (_ : Fin 2 × Fin 3) × idealTriangle) :
    map p.1 (toSimplex p.2) = map q.1 (toSimplex q.2) ↔ p = q ∨ SideGlued side p q := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨⟨f, k⟩, x⟩ := p
    obtain ⟨⟨f', k'⟩, y⟩ := q
    have hb : torusMap f (toSimplex x) = torusMap f' (toSimplex y) :=
      (cover_map (f, k) _).symm.trans ((congrArg cover h).trans (cover_map (f', k') _))
    rcases (torusMap_eq_iff ⟨f, x⟩ ⟨f', y⟩).1 hb with hxy | ⟨i, l, hne, hs, hp, hq, h1, h2⟩
    · rw [Sigma.mk.injEq] at hxy
      obtain ⟨rfl, hxy⟩ := hxy
      obtain rfl := eq_of_heq hxy
      obtain rfl := lift_injective h
      exact .inl rfl
    · have key : ∀ f f' k i l, torusSide f i = torusSide f' l →
          ∃ k'', side (f', k'') l = side (f, k) i := by decide
      obtain ⟨k'', hk⟩ := key f f' k i l hs
      have hg : SideGlued side ⟨(f, k), x⟩ ⟨(f', k''), y⟩ :=
        ⟨i, l, fun e => hne (by simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1.1, e.2⟩), hk.symm, hp,
          hq, h1, h2⟩
      obtain rfl := lift_injective ((map_eq_of_sideGlued hg).symm.trans h)
      exact .inr hg
  · rintro (rfl | h)
    · rfl
    · exact map_eq_of_sideGlued h

/-- The triangulation of the torus with three punctures by six ideal triangles. -/
def triangulation : IdealTriangulation ↥(puncturesᶜ) (Fin 2 × Fin 3) (Fin 3 × Fin 3) :=
  ofClosed punctures side side_surjective side_le_two map continuous_map
    (fun y _ => exists_map y) map_mem_punctures_iff map_eq_iff

/-- The labelling of the triangulation. -/
theorem triangulation_side : triangulation.side = side :=
  rfl

/-- The punctures are `(exp (2π k / 3), 1)`. -/
theorem punctures_eq : punctures = range fun k : Fin 3 => lift k 0 0 := by
  refine Subset.antisymm (fun y hy => ?_) ?_
  · obtain ⟨p, x, rfl⟩ := exists_map y
    obtain ⟨i, hi⟩ := (map_mem_punctures_iff p x).1 hy
    obtain ⟨f, k⟩ := p
    obtain ⟨h0, h1, h2, hs⟩ := stdSimplex_coords x
    refine ⟨k + ![![0, 1, 2], ![0, 2, 1]] f i, ?_⟩
    fin_cases f <;> fin_cases i <;> fin_cases k <;>
      refine Prod.ext ?_ ?_ <;>
      simp only [map, lift, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk,
        (unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_one _).1,
        (unitSquareMap_one _).2] at hi ⊢ <;>
      first
        | exact exp_eq_exp_of_eq_add 0 (by simp; linarith)
        | exact exp_eq_exp_of_eq_add (-1) (by simp; linarith)
  · rintro _ ⟨k, rfl⟩
    simp [punctures, cover_lift]

/-- **The torus with three punctures.** -/
theorem isPuncturedSurface_val :
    IsPuncturedSurface (Subtype.val : ↥(puncturesᶜ) → Circle × Circle) 1 3 := by
  have hr : (range (Subtype.val : ↥(puncturesᶜ) → Circle × Circle))ᶜ = punctures := by
    rw [Subtype.range_coe, compl_compl]
  have hfin : punctures.Finite := punctures_eq ▸ finite_range _
  refine ⟨isOfType_torus, hfin.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal,
    by rw [hr]; exact hfin, ?_⟩
  rw [hr, punctures_eq, ← Nat.card_coe_set_eq,
    Nat.card_range_of_injective fun k k' h => lift_injective h, Nat.card_fin]

/-- Every edge has two ends. -/
theorem not_subsingleton_closure_edgeSet (e : Fin 3 × Fin 3) :
    ¬ (closure (Subtype.val '' triangulation.edgeSet e) ∩
      (range (Subtype.val : ↥(puncturesᶜ) → Circle × Circle))ᶜ).Subsingleton := by
  obtain ⟨i, k⟩ := e
  have he : side (0, k) i = (i, k) := by revert i k; decide
  have hends := FurtherNotions.LocallyPlanar.closure_edgeSet_inter (ι := Subtype.val) triangulation
    continuous_map (fun _ _ => rfl) (fun p i => by
      rw [Subtype.range_coe, notMem_compl_iff, map_mem_punctures_iff]
      exact ⟨i, Pi.single_eq_same i 1⟩) (0, k) i
  rw [triangulation_side, he] at hends
  intro hs
  rw [hends] at hs
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (hs (.inl rfl) (.inr rfl)))
  have hm' := mul_left_cancel₀ Real.two_pi_pos.ne'
    (hm.trans (by ring : _ = 2 * Real.pi * (((((unitSquareMap 0 (triangleCorner (i + 1))).1 : ℝ) +
      (unitSquareMap 0 (triangleCorner (i + 1))).2 + (k : ℕ)) / 3) + m)))
  rw [(unitSquareMap_zero _).1, (unitSquareMap_zero _).2, (unitSquareMap_zero _).1,
    (unitSquareMap_zero _).2] at hm'
  have e : (3 : ℝ) * m = -1 ∨ (3 : ℝ) * m = 2 := by
    fin_cases i <;> simp [triangleCorner_apply] at hm'
    exacts [.inl (by linarith), .inl (by linarith), .inr (by linarith)]
  rcases e with e | e
  · have e' : 3 * m = -1 := by exact_mod_cast e
    omega
  · have e' : 3 * m = 2 := by exact_mod_cast e
    omega

end Surface.ThricePuncturedTorus

end
