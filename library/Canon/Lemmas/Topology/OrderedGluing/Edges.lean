/-
The edges of an ordered gluing of tetrahedra.
-/
import Canon.Topology.Triangulation.NormalPath

/-!
# The edges of an ordered gluing

Two edges of tetrahedra are identified in the gluing exactly if they are one path in the glued
space. A generic point of an edge is glued to points of edges only, with the same coordinates, so
the identifications of such points are those of the edges.

## Main results

* `OrderedGluing.edgeGlued_iff_forall_toSpace_eq`: the characterisation.
-/

open stdSimplex

namespace OrderedGluing

/-- The coordinates of a point of a triangle in the tetrahedron. -/
private theorem map_succAbove (i : Fin 4) (y : stdSimplex ℝ (Fin 3)) :
    map i.succAbove y i = 0 ∧ ∀ j, map i.succAbove y (i.succAbove j) = y j := by
  simp only [map_coe, FunOnFinite.linearMap_apply_apply]
  refine ⟨Finset.sum_eq_zero fun j hj => ?_, fun j => ?_⟩
  · exact absurd (Finset.mem_filter.1 hj).2 (Fin.succAbove_ne i j)
  · rw [Finset.sum_eq_single j] <;> simp +contextual

private theorem eq_map_succAbove {i : Fin 4} {x : stdSimplex ℝ (Fin 4)} {y : stdSimplex ℝ (Fin 3)}
    (h : ∀ j, x (i.succAbove j) = y j) : x = map i.succAbove y := by
  obtain ⟨h0, h1⟩ := map_succAbove i y
  refine stdSimplex.ext (funext fun c => ?_)
  rcases eq_or_ne c i with rfl | hc
  · have hx := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_succAbove _ c, Finset.sum_congr rfl fun j _ => h j,
      stdSimplex.sum_eq_one y] at hx
    rw [h0]
    linarith
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
    rw [h, h1]

variable (K : OrderedGluing)

/-- The points that are glued in one step are the images of one point of a triangle. -/
theorem glueStep_iff {p q : Fin K.numTet × stdSimplex ℝ (Fin 4)} :
    K.GlueStep p q ↔ ∃ (i : Fin 4) (y : stdSimplex ℝ (Fin 3)), p.2 = map i.succAbove y ∧
      q = ((K.partner (p.1, i)).1, map (K.partner (p.1, i)).2.succAbove y) := by
  constructor
  · rintro ⟨i, hi, hq, h⟩
    have hs := stdSimplex.sum_eq_one p.2
    rw [Fin.sum_univ_succAbove _ i, show p.2 i = 0 from hi, zero_add] at hs
    exact ⟨i, ⟨fun j => p.2 (i.succAbove j), fun j => stdSimplex.zero_le _ _, hs⟩,
      eq_map_succAbove fun _ => rfl, Prod.ext hq (eq_map_succAbove h)⟩
  · rintro ⟨i, y, hp, rfl⟩
    obtain ⟨h0, h1⟩ := map_succAbove i y
    exact ⟨i, (congrFun (congrArg (⇑) hp) i).trans h0, rfl, fun j =>
      ((map_succAbove _ y).2 j).trans ((congrFun (congrArg (⇑) hp) _).trans (h1 j)).symm⟩

/-- The point with the coordinates `x 0` at `a` and `x 1` at `b`. -/
private theorem map_apply (a b c : Fin 4) (x : stdSimplex ℝ (Fin 2)) :
    map ![a, b] x c = (if a = c then x 0 else 0) + if b = c then x 1 else 0 := by
  rw [map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter, Fin.sum_univ_two]
  rfl

private theorem map_map (i : Fin 4) (k l : Fin 3) (x : stdSimplex ℝ (Fin 2)) :
    map i.succAbove (map ![k, l] x) = map ![i.succAbove k, i.succAbove l] x := by
  rw [map_comp_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

variable {K} in
/-- Identified edges are the same path in the glued space. -/
theorem EdgeGlued.toSpace_eq {e e' : Fin K.numTet × Fin 4 × Fin 4} (h : K.EdgeGlued e e')
    (x : stdSimplex ℝ (Fin 2)) :
    K.toSpace e.1 (map ![e.2.1, e.2.2] x) = K.toSpace e'.1 (map ![e'.2.1, e'.2.2] x) := by
  induction h with
  | rel e e' h =>
    obtain ⟨i, k, l, hk, hl, rfl⟩ := h
    refine Quot.sound ((glueStep_iff K).2 ⟨i, map ![k, l] x, ?_, ?_⟩)
    · rw [map_map, hk, hl]
    · rw [map_map]
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- A point of an edge that is neither a vertex nor the midpoint. -/
private noncomputable def generic : stdSimplex ℝ (Fin 2) :=
  ⟨![2 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

private theorem eq_of_map_generic {a b a' b' : Fin 4}
    (h : map ![a, b] generic = map ![a', b'] generic) : a = a' ∧ b = b' := by
  have h0 : generic 0 = 2 / 3 := rfl
  have h1 : generic 1 = 1 / 3 := rfl
  have key : ∀ c, _ := fun c => congrFun (congrArg (⇑) h) c
  simp only [map_apply, h0, h1] at key
  have ha : a = a' := by
    have h2 := key a
    rw [if_pos rfl] at h2
    by_contra hne
    rw [if_neg (Ne.symm hne)] at h2
    split_ifs at h2 <;> norm_num at h2
  subst ha
  have h2 := key b
  rw [if_pos rfl] at h2
  refine ⟨rfl, ?_⟩
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h2
  norm_num at h2

/-- A generic point of an edge is glued to the corresponding point of an identified edge. -/
private theorem exists_of_glueStep {p q : Fin K.numTet × stdSimplex ℝ (Fin 4)}
    (h : K.GlueStep p q) {a b : Fin 4} (hp : p.2 = map ![a, b] generic) :
    ∃ a' b', q.2 = map ![a', b'] generic ∧ K.EdgeGlued (p.1, a, b) (q.1, a', b') := by
  obtain ⟨i, y, hy, rfl⟩ := (glueStep_iff K).1 h
  obtain ⟨h0, h1⟩ := map_succAbove i y
  have hg : generic 0 = 2 / 3 ∧ generic 1 = 1 / 3 := ⟨rfl, rfl⟩
  rw [← hy, hp, map_apply, hg.1, hg.2] at h0
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := a) (y := i) fun h => by
    rw [if_pos h] at h0
    split_ifs at h0 <;> norm_num at h0
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq (x := b) (y := i) fun h => by
    rw [if_pos h] at h0
    split_ifs at h0 <;> norm_num at h0
  have hkl : y = map ![k, l] generic := stdSimplex.ext (funext fun j => by
    rw [← h1, ← hy, hp, ← map_map, (map_succAbove i _).2])
  exact ⟨_, _, hkl ▸ map_map _ k l _, .rel _ _ ⟨i, k, l, rfl, rfl, rfl⟩⟩

/-- Gluing is mutual. -/
private theorem glueStep_symm {p q : Fin K.numTet × stdSimplex ℝ (Fin 4)} (h : K.GlueStep p q) :
    K.GlueStep q p := by
  obtain ⟨i, y, hy, rfl⟩ := (glueStep_iff K).1 h
  refine (glueStep_iff K).2 ⟨_, y, rfl, ?_⟩
  rw [K.partner_partner (p.1, i), ← hy]

private theorem exists_of_eqvGen {p q : Fin K.numTet × stdSimplex ℝ (Fin 4)}
    (h : Relation.EqvGen K.GlueStep p q) :
    (∀ a b, p.2 = map ![a, b] generic →
      ∃ a' b', q.2 = map ![a', b'] generic ∧ K.EdgeGlued (p.1, a, b) (q.1, a', b')) ∧
    ∀ a b, q.2 = map ![a, b] generic →
      ∃ a' b', p.2 = map ![a', b'] generic ∧ K.EdgeGlued (q.1, a, b) (p.1, a', b') := by
  induction h with
  | rel p q h => exact ⟨fun _ _ => exists_of_glueStep K h,
      fun _ _ => exists_of_glueStep K (glueStep_symm K h)⟩
  | refl => exact ⟨fun a b h => ⟨a, b, h, .refl _⟩, fun a b h => ⟨a, b, h, .refl _⟩⟩
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' =>
    refine ⟨fun a b hp => ?_, fun a b hp => ?_⟩
    · obtain ⟨a₁, b₁, h₁, e₁⟩ := h.1 a b hp
      obtain ⟨a₂, b₂, h₂, e₂⟩ := h'.1 a₁ b₁ h₁
      exact ⟨a₂, b₂, h₂, e₁.trans _ _ _ e₂⟩
    · obtain ⟨a₁, b₁, h₁, e₁⟩ := h'.2 a b hp
      obtain ⟨a₂, b₂, h₂, e₂⟩ := h.2 a₁ b₁ h₁
      exact ⟨a₂, b₂, h₂, e₁.trans _ _ _ e₂⟩

/-- **Two edges of tetrahedra are identified exactly if they are one path in the glued space.** -/
theorem edgeGlued_iff_forall_toSpace_eq {t t' : Fin K.numTet} {a b a' b' : Fin 4} :
    K.EdgeGlued (t, a, b) (t', a', b') ↔ ∀ x : stdSimplex ℝ (Fin 2),
      K.toSpace t (map ![a, b] x) = K.toSpace t' (map ![a', b'] x) := by
  refine ⟨fun h => h.toSpace_eq, fun h => ?_⟩
  obtain ⟨c, d, hc, e⟩ := (exists_of_eqvGen K (Quot.eqvGen_exact (h generic))).1 a b rfl
  obtain ⟨rfl, rfl⟩ := eq_of_map_generic hc
  exact e

end OrderedGluing
