import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Families of rectilinear embeddings of discs

A family over a simplex of rectilinear embeddings of some unit discs into others is a map of
pointed sets together with, for each disc not sent to the base point, a centre and a radius
depending continuously on the parameter, the images in one disc being disjoint.
-/

open CategoryTheory

namespace Canon

/-- The open unit disc in `ℝⁿ`. -/
abbrev Disc (n : ℕ) : Type := Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1

/-- An `l`-simplex of the space of maps from `X` to `Y` in the category of operators of the
little `n`-discs operad. The disc `i` goes into the disc `map i` by `x ↦ centre + radius • x`;
images lie in the unit disc and those in one disc are disjoint.


-/
@[ext]
structure RectilinearFamily (n : ℕ) (X Y : SegalGamma) (l : ℕ) where
  /-- The underlying map of finite pointed sets. -/
  map : X ⟶ Y
  /-- The centre of the image of a disc. -/
  centre : Fin X.card → C(TopologicalSimplex l, EuclideanSpace ℝ (Fin n))
  /-- The radius of the image of a disc. -/
  radius : Fin X.card → C(TopologicalSimplex l, ℝ)
  radius_pos : ∀ i s, 0 < radius i s
  inside : ∀ i s, map.toFun i ≠ none → ‖centre i s‖ + radius i s ≤ 1
  separated : ∀ i j s, i ≠ j → map.toFun i ≠ none → map.toFun i = map.toFun j →
    radius i s + radius j s ≤ dist (centre i s) (centre j s)
  centre_of_none : ∀ i, map.toFun i = none → centre i = ContinuousMap.const _ 0
  radius_of_none : ∀ i, map.toFun i = none → radius i = ContinuousMap.const _ 1
  radius_of_dim_zero : n = 0 → ∀ i, radius i = ContinuousMap.const _ 1

namespace RectilinearFamily

variable {n : ℕ} {X Y Z : SegalGamma} {l l' : ℕ}

/-- The identity family. -/
def id (n : ℕ) (X : SegalGamma) (l : ℕ) : RectilinearFamily n X X l where
  map := 𝟙 X
  centre _ := ContinuousMap.const _ 0
  radius _ := ContinuousMap.const _ 1
  radius_pos _ _ := one_pos
  inside _ _ _ := by simp
  separated i j _ hij _ h := absurd (Option.some_injective _ h) hij
  centre_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_none _ h := (Option.some_ne_none _ h).elim
  radius_of_dim_zero _ _ := rfl

/-- The centre of a composite: the first centre seen through the second embedding. -/
def compCentre (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l) (i : Fin X.card) :
    C(TopologicalSimplex l, EuclideanSpace ℝ (Fin n)) :=
  (f.map.toFun i).elim (ContinuousMap.const _ 0) fun j ↦
    (g.map.toFun j).elim (ContinuousMap.const _ 0) fun _ ↦
      g.centre j + g.radius j • f.centre i

/-- The radius of a composite: the product of the radii. -/
def compRadius (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l) (i : Fin X.card) :
    C(TopologicalSimplex l, ℝ) :=
  (f.map.toFun i).elim (ContinuousMap.const _ 1) fun j ↦
    (g.map.toFun j).elim (ContinuousMap.const _ 1) fun _ ↦ g.radius j * f.radius i

theorem exists_of_comp_ne_none {f : RectilinearFamily n X Y l} {g : RectilinearFamily n Y Z l}
    {i : Fin X.card} (h : (f.map ≫ g.map).toFun i ≠ none) :
    ∃ j c, f.map.toFun i = some j ∧ g.map.toFun j = some c := by
  rcases hi : f.map.toFun i with - | j
  · exact absurd (show (f.map.toFun i).bind g.map.toFun = none by rw [hi]; rfl) h
  rcases hj : g.map.toFun j with - | c
  · exact absurd (show (f.map.toFun i).bind g.map.toFun = none by rw [hi]; exact hj) h
  exact ⟨j, c, rfl, hj⟩

theorem compRadius_pos (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (i : Fin X.card) (s : TopologicalSimplex l) : 0 < f.compRadius g i s := by
  unfold compRadius
  rcases f.map.toFun i with - | j
  · simp
  rcases hj : g.map.toFun j with - | c
  · simp [hj]
  · simpa [hj] using mul_pos (g.radius_pos j s) (f.radius_pos i s)

theorem norm_compCentre_add_compRadius_le (f : RectilinearFamily n X Y l)
    (g : RectilinearFamily n Y Z l) (i : Fin X.card) (s : TopologicalSimplex l)
    (h : (f.map ≫ g.map).toFun i ≠ none) :
    ‖f.compCentre g i s‖ + f.compRadius g i s ≤ 1 := by
  obtain ⟨j, c, hi, hj⟩ := exists_of_comp_ne_none h
  have h₁ := g.inside j s (by simp [hj])
  have h₂ := f.inside i s (by simp [hi])
  have h₃ := norm_add_le (g.centre j s) (g.radius j s • f.centre i s)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (g.radius_pos j s)] at h₃
  simp only [compCentre, compRadius, hi, hj, Option.elim_some, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.coe_smul', Pi.smul_apply', ge_iff_le]
  nlinarith [g.radius_pos j s]

theorem le_dist_compCentre (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (i i' : Fin X.card) (s : TopologicalSimplex l) (hne : i ≠ i')
    (h : (f.map ≫ g.map).toFun i ≠ none)
    (heq : (f.map ≫ g.map).toFun i = (f.map ≫ g.map).toFun i') :
    f.compRadius g i s + f.compRadius g i' s ≤
      dist (f.compCentre g i s) (f.compCentre g i' s) := by
  obtain ⟨j, c, hi, hj⟩ := exists_of_comp_ne_none h
  obtain ⟨j', c', hi', hj'⟩ := exists_of_comp_ne_none (heq ▸ h)
  simp only [compCentre, compRadius, hi, hi', hj, hj', Option.elim_some,
    ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_smul', Pi.smul_apply']
  have hc : c = c' := by
    have h' : (f.map.toFun i).bind g.map.toFun = (f.map.toFun i').bind g.map.toFun := heq
    simpa [hi, hi', hj, hj'] using h'
  by_cases hjj : j = j'
  · subst hjj
    have h' := f.separated i i' s hne (by simp [hi]) (hi.trans hi'.symm)
    rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos (g.radius_pos j s)]
    nlinarith [g.radius_pos j s]
  · have h' := g.separated j j' s hjj (by simp [hj]) (by rw [hj, hj', hc])
    have h₁ : dist (g.centre j s) (g.centre j s + g.radius j s • f.centre i s) ≤
        g.radius j s * (1 - f.radius i s) := by
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_pos (g.radius_pos j s)]
      nlinarith [f.inside i s (by simp [hi]), g.radius_pos j s]
    have h₂ : dist (g.centre j' s + g.radius j' s • f.centre i' s) (g.centre j' s) ≤
        g.radius j' s * (1 - f.radius i' s) := by
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos (g.radius_pos j' s)]
      nlinarith [f.inside i' s (by simp [hi']), g.radius_pos j' s]
    linarith [dist_triangle4 (g.centre j s) (g.centre j s + g.radius j s • f.centre i s)
      (g.centre j' s + g.radius j' s • f.centre i' s) (g.centre j' s)]

theorem compCentre_of_none (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (i : Fin X.card) (h : (f.map ≫ g.map).toFun i = none) :
    f.compCentre g i = ContinuousMap.const _ 0 := by
  have h' : (f.map.toFun i).bind g.map.toFun = none := h
  unfold compCentre
  rcases hi : f.map.toFun i with - | j
  · rfl
  · rw [hi] at h'
    simp [show g.map.toFun j = none from h']

theorem compRadius_of_none (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (i : Fin X.card) (h : (f.map ≫ g.map).toFun i = none) :
    f.compRadius g i = ContinuousMap.const _ 1 := by
  have h' : (f.map.toFun i).bind g.map.toFun = none := h
  unfold compRadius
  rcases hi : f.map.toFun i with - | j
  · rfl
  · rw [hi] at h'
    simp [show g.map.toFun j = none from h']

theorem compRadius_of_dim_zero (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l)
    (h : n = 0) (i : Fin X.card) : f.compRadius g i = ContinuousMap.const _ 1 := by
  unfold compRadius
  rcases f.map.toFun i with - | j
  · rfl
  rcases hj : g.map.toFun j with - | c
  · simp [hj]
  · ext1 s
    simp [hj, g.radius_of_dim_zero h, f.radius_of_dim_zero h]

/-- The composite of two families of rectilinear embeddings: the maps of indices compose and the
discs compose as affine maps.


-/
def comp (f : RectilinearFamily n X Y l) (g : RectilinearFamily n Y Z l) :
    RectilinearFamily n X Z l where
  map := f.map ≫ g.map
  centre := f.compCentre g
  radius := f.compRadius g
  radius_pos := by exact f.compRadius_pos g
  inside := by exact f.norm_compCentre_add_compRadius_le g
  separated := by exact f.le_dist_compCentre g
  centre_of_none := by exact f.compCentre_of_none g
  radius_of_none := by exact f.compRadius_of_none g
  radius_of_dim_zero := by exact f.compRadius_of_dim_zero g

/-- The family pulled back along a continuous map of simplices. -/
def comap (f : RectilinearFamily n X Y l) (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    RectilinearFamily n X Y l' where
  map := f.map
  centre i := (f.centre i).comp u
  radius i := (f.radius i).comp u
  radius_pos i s := f.radius_pos i (u s)
  inside i s := f.inside i (u s)
  separated i j s := f.separated i j (u s)
  centre_of_none i h := by rw [f.centre_of_none i h]; rfl
  radius_of_none i h := by rw [f.radius_of_none i h]; rfl
  radius_of_dim_zero h i := by rw [f.radius_of_dim_zero h i]; rfl

end RectilinearFamily

end Canon
