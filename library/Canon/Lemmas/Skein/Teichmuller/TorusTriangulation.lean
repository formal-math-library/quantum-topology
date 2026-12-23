import Canon.Skein.Surface.Triangulation.Ideal
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The once-punctured torus cut into two ideal triangles

The torus `S¹ × S¹` without the point `(1, 1)` is a punctured surface, `torusPunctured`. The unit
square, cut along its diagonal into two triangles and wrapped around the torus by `ang`, gives an
ideal triangulation of it with two faces and three edges, `torusIdealTriangulation`: the edge `0`
is the circle `b = 1`, the edge `1` the circle `a = 1` and the edge `2` the diagonal `a = b`.
-/

noncomputable section

open Set unitInterval CombinatorialTriangulation Real Topology
open scoped Manifold

namespace TorusTriangulation

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The once-punctured torus `S¹ × S¹ ∖ {(1, 1)}`. -/
def torusPunctured : PuncturedSurface ((𝓡 1).prod (𝓡 1)) Torus where
  punctures := {(1, 1)}
  meets_boundary x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  finrank_eq := by simp [Module.finrank_prod]
  compactSpace := inferInstance
  t2Space := inferInstance

/-- The once-punctured torus: two faces, side `i` of each carrying the edge `i`. -/
abbrev torusΔ : CombinatorialTriangulation where
  Edge := Fin 3
  Face := Fin 2
  side _ i := i
  card_side e := by
    rw [Nat.card_eq_fintype_card]
    revert e
    decide

/-- `s ↦ e^{2πis}`. -/
def ang (s : ℝ) : Circle := Circle.exp (2 * π * s)

theorem continuous_ang : Continuous ang := Circle.exp.continuous.comp (by fun_prop)

theorem ang_zero : ang 0 = 1 := by simp [ang]

theorem ang_one : ang 1 = 1 := by simp [ang]

theorem ang_eq_iff {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) :
    ang s = ang s' ↔ s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
    have e : s = s' + m := by nlinarith [pi_pos]
    have h1 : (m : ℝ) ≤ 1 := by linarith [hs.2, hs'.1]
    have h2 : -1 ≤ (m : ℝ) := by linarith [hs.1, hs'.2]
    have h1' : m ≤ 1 := by exact_mod_cast h1
    have h2' : -1 ≤ m := by exact_mod_cast h2
    interval_cases m
    · right; left; constructor <;> push_cast at e <;> linarith [hs.1, hs'.2]
    · left; simpa using e
    · right; right; constructor <;> push_cast at e <;> linarith [hs.2, hs'.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [ang_zero, ang_one]
    · rw [ang_zero, ang_one]

theorem ang_eq_one_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ang s = 1 ↔ s = 0 ∨ s = 1 := by
  rw [← ang_zero, ang_eq_iff hs ⟨le_rfl, zero_le_one⟩]
  constructor
  · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact Or.inl h
    · exact absurd h zero_ne_one
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h, rfl⟩)

theorem exists_ang (a : Circle) : ∃ s ∈ Ico (0 : ℝ) 1, ang s = a := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective a
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
    Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π)⌋, ?_⟩⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- The point of the square hit by the point `x` of face `f`. -/
def sq (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) : ℝ × ℝ :=
  if f = 0 then (x.1 1 + x.1 2, x.1 2) else (x.1 0, 1 - x.1 2)

theorem sq_zero (x : stdSimplex ℝ (Fin 3)) : sq 0 x = (x.1 1 + x.1 2, x.1 2) := rfl

theorem sq_one (x : stdSimplex ℝ (Fin 3)) : sq 1 x = (x.1 0, 1 - x.1 2) := rfl

theorem sum_three (x : stdSimplex ℝ (Fin 3)) : x.1 0 + x.1 1 + x.1 2 = 1 := by
  have := x.2.2
  rwa [Fin.sum_univ_three] at this

/-- The gluing of the two faces onto the torus, vertices included. -/
def torusMap : C(Σ _ : Fin 2, stdSimplex ℝ (Fin 3), Torus) where
  toFun p := (ang (sq p.1 p.2).1, ang (sq p.1 p.2).2)
  continuous_toFun := by
    refine continuous_sigma fun f => ?_
    have hc : ∀ j, Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    fin_cases f
    · exact (continuous_ang.comp ((hc 1).add (hc 2))).prodMk (continuous_ang.comp (hc 2))
    · exact (continuous_ang.comp (hc 0)).prodMk
        (continuous_ang.comp (continuous_const.sub (hc 2)))

theorem torusMap_apply (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) :
    torusMap ⟨f, x⟩ = (ang (sq f x).1, ang (sq f x).2) := rfl

/-- A vertex of a face is sent to the puncture. -/
theorem torusMap_vertex (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) {j : Fin 3} (hj : x.1 j = 1) :
    torusMap ⟨f, x⟩ = (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  fin_cases f <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
    simp only [sq_zero, sq_one] <;>
    first
    | (rw [show x.1 1 + x.1 2 = 0 by linarith, show x.1 2 = 0 by linarith, ang_zero])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, show x.1 2 = 0 by linarith, ang_zero, ang_one])
    | (rw [show x.1 1 + x.1 2 = 1 by linarith, hj, ang_one])
    | (rw [hj, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_one])
    | (rw [show x.1 0 = 0 by linarith, show (1 : ℝ) - x.1 2 = 1 by linarith, ang_zero, ang_one])
    | (rw [show x.1 0 = 0 by linarith, hj, sub_self, ang_zero])

/-- Only the vertices of the faces are sent to the puncture. -/
theorem torusMap_ne (f : Fin 2) (x : stdSimplex ℝ (Fin 3)) (hx : ∀ j, x.1 j ≠ 1) :
    torusMap ⟨f, x⟩ ≠ (1, 1) := by
  have h0 := x.2.1 0
  have h1 := x.2.1 1
  have h2 := x.2.1 2
  have hs := sum_three x
  rw [torusMap_apply]
  intro h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 0 (by linarith)
    · exact hx 2 hb
    · exact hx 1 (by linarith)
    · exact hx 2 hb
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_one_iff ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact hx 2 (by linarith)
    · exact hx 1 (by linarith)
    · exact hx 0 ha
    · exact hx 0 ha

theorem ang_eq_of {s s' : ℝ} (h : s = s' ∨ (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0)) :
    ang s = ang s' := by
  rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [ang_zero, ang_one]
  · rw [ang_zero, ang_one]

/-- The point `(a, b, c)` of the triangle. -/
def mk3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a + b + c = 1) :
    stdSimplex ℝ (Fin 3) :=
  ⟨![a, b, c], fun j => by fin_cases j <;> simpa, by simpa [Fin.sum_univ_three] using h⟩

theorem ext3 {x y : stdSimplex ℝ (Fin 3)} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1)
    (h2 : x.1 2 = y.1 2) : x = y :=
  Subtype.ext (funext fun j => by fin_cases j <;> assumption)

theorem mem_carrier {z : Torus} : z ∈ torusPunctured.carrier ↔ z ≠ (1, 1) := by
  simp [PuncturedSurface.carrier, torusPunctured]

/-- The faces minus their vertices inside the faces. -/
def incl : torusΔ.CutSurface → Σ _ : Fin 2, stdSimplex ℝ (Fin 3) :=
  Sigma.map id fun _ => Subtype.val

theorem isInducing_incl : IsInducing incl :=
  (isInducing_sigmaMap Function.injective_id).2 fun _ => IsInducing.subtypeVal

theorem mem_range_incl {k : Σ _ : Fin 2, stdSimplex ℝ (Fin 3)} (hk : torusMap k ≠ (1, 1)) :
    k ∈ range incl :=
  ⟨⟨k.1, k.2, fun _ hj => hk (torusMap_vertex k.1 k.2 hj)⟩, rfl⟩

/-- The gluing map of the two ideal triangles onto the once-punctured torus. -/
def realMap : C(torusΔ.CutSurface, torusPunctured.carrier) where
  toFun p := ⟨torusMap (incl p), mem_carrier.2 (torusMap_ne p.1 p.2.1 p.2.2)⟩
  continuous_toFun := (torusMap.continuous.comp
    (continuous_sigma_map.2 fun _ => continuous_subtype_val)).subtype_mk _

theorem isClosedMap_realMap : IsClosedMap realMap := by
  intro C hC
  have hCK : C = incl ⁻¹' closure (incl '' C) := by
    rw [← isInducing_incl.closure_eq_preimage_closure_image, hC.closure_eq]
  have e : realMap '' C = Subtype.val ⁻¹' (torusMap '' closure (incl '' C)) := by
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨incl c, (Set.ext_iff.1 hCK c).1 hc, rfl⟩
    · rintro ⟨k, hk, hkz⟩
      obtain ⟨c, rfl⟩ := mem_range_incl (hkz ▸ mem_carrier.1 z.2)
      exact ⟨c, (Set.ext_iff.1 hCK c).2 hk, Subtype.ext hkz⟩
  rw [e]
  exact (isClosed_closure.isCompact.image torusMap.continuous).isClosed.preimage
    continuous_subtype_val

theorem realMap_surjective : Function.Surjective realMap := by
  rintro ⟨⟨a, b⟩, hz⟩
  rw [mem_carrier] at hz
  obtain ⟨s, hs, rfl⟩ := exists_ang a
  obtain ⟨t, ht, rfl⟩ := exists_ang b
  have hst : ¬ (s = 0 ∧ t = 0) := by
    rintro ⟨rfl, rfl⟩
    exact hz (by rw [ang_zero])
  rcases le_or_gt t s with h | h
  · refine ⟨⟨0, mk3 (1 - s) (s - t) t (by linarith [hs.2]) (by linarith) ht.1 (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · exact hst ⟨by linarith, by linarith [ht.1]⟩
      · linarith [hs.2, ht.1]
      · linarith [ht.2]
    · refine Subtype.ext ?_
      change torusMap ⟨0, _⟩ = _
      rw [torusMap_apply, sq_zero]
      simp [mk3]
  · refine ⟨⟨1, mk3 s (t - s) (1 - t) hs.1 (by linarith) (by linarith [ht.2]) (by ring), ?_⟩,
      ?_⟩
    · intro j
      fin_cases j <;> simp [mk3] <;> intro hj
      · linarith [hs.2]
      · linarith [ht.2, hs.1]
      · linarith [hs.1]
    · refine Subtype.ext ?_
      change torusMap ⟨1, _⟩ = _
      rw [torusMap_apply, sq_one]
      simp [mk3]

theorem eq_of_torusMap_eq {f : Fin 2} {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (hy : ∀ j, y.1 j ≠ 1) (h : torusMap ⟨f, x⟩ = torusMap ⟨f, y⟩) : x = y := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  fin_cases f
  · simp only [Fin.zero_eta, sq_zero] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨ha, -⟩ | ⟨-, ha⟩
    · rcases hb with hb | ⟨-, hb⟩ | ⟨hb, -⟩
      · exact ext3 (by linarith) (by linarith) hb
      · exact absurd hb (hy 2)
      · exact absurd hb (hx 2)
    · exact absurd (by linarith) (hx 0)
    · exact absurd (by linarith) (hy 0)
  · simp only [Fin.mk_one, sq_one] at ha hb
    rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
    rcases ha with ha | ⟨-, ha⟩ | ⟨ha, -⟩
    · rcases hb with hb | ⟨hb, -⟩ | ⟨-, hb⟩
      · exact ext3 ha (by linarith) (by linarith)
      · exact absurd (by linarith) (hx 2)
      · exact absurd (by linarith) (hy 2)
    · exact absurd ha (hy 0)
    · exact absurd ha (hx 0)

theorem glue_of_torusMap_eq {x y : stdSimplex ℝ (Fin 3)} (hx : ∀ j, x.1 j ≠ 1)
    (h : torusMap ⟨0, x⟩ = torusMap ⟨1, y⟩) :
    ∃ i t, x = triangleEdge i t ∧ y = triangleEdge i (σ t) := by
  have := x.2.1 0; have := x.2.1 1; have := x.2.1 2; have := sum_three x
  have := y.2.1 0; have := y.2.1 1; have := y.2.1 2; have := sum_three y
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one] at h
  obtain ⟨ha, hb⟩ := Prod.mk.inj h
  rw [ang_eq_iff ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩] at ha hb
  rcases ha with ha | ⟨ha, -⟩ | ⟨ha, ha'⟩
  · rcases hb with hb | ⟨hb, hb'⟩ | ⟨hb, -⟩
    · refine ⟨2, ⟨x.1 0, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · refine ⟨0, ⟨x.1 1, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd hb (hx 2)
  · exact absurd (by linarith) (hx 0)
  · rcases hb with hb | ⟨hb, -⟩ | ⟨hb, -⟩
    · refine ⟨1, ⟨x.1 2, by linarith, by linarith⟩, ?_, ?_⟩ <;>
        refine ext3 ?_ ?_ ?_ <;> simp [triangleEdge] <;> linarith
    · exact absurd (by linarith) (hx 1)
    · exact absurd hb (hx 2)

/-- Glued sides have one image on the torus. -/
theorem torusMap_triangleEdge (i : Fin 3) (t : I) :
    torusMap ⟨0, triangleEdge i t⟩ = torusMap ⟨1, triangleEdge i (σ t)⟩ := by
  rw [torusMap_apply, torusMap_apply, sq_zero, sq_one, Prod.mk.injEq]
  refine ⟨ang_eq_of ?_, ang_eq_of ?_⟩ <;> fin_cases i <;> simp [triangleEdge]

/-- The once-punctured torus is glued from two ideal triangles along three edges. -/
def torusRealization : torusΔ.IdealRealization torusPunctured.carrier where
  toFun := realMap
  isQuotientMap := isClosedMap_realMap.isQuotientMap realMap.continuous realMap_surjective
  apply_eq_iff p q := by
    constructor
    · intro h
      have h' : torusMap (incl p) = torusMap (incl q) := congrArg Subtype.val h
      obtain ⟨f, x, hx⟩ := p
      obtain ⟨g, y, hy⟩ := q
      change torusMap ⟨f, x⟩ = torusMap ⟨g, y⟩ at h'
      fin_cases f <;> fin_cases g
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
      · obtain ⟨i, t, hxi, hyi⟩ := glue_of_torusMap_eq hx h'
        exact .rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e), rfl,
          rfl, hxi, rfl, hyi⟩
      · obtain ⟨i, t, hyi, hxi⟩ := glue_of_torusMap_eq hy h'.symm
        exact .symm _ _ (.rel _ _ ⟨0, 1, i, i, t, fun e => zero_ne_one (congrArg Prod.fst e),
          rfl, rfl, hyi, rfl, hxi⟩)
      · obtain rfl := eq_of_torusMap_eq hx hy h'
        exact .refl _
    · intro h
      induction h with
      | rel a b hab =>
        obtain ⟨f, g, i, j, t, hne, hs, ha, hta, hb, htb⟩ := hab
        change i = j at hs
        subst hs
        obtain ⟨f', a⟩ := a
        obtain ⟨g', b⟩ := b
        obtain rfl : f' = f := ha
        obtain rfl : g' = g := hb
        refine Subtype.ext ?_
        change torusMap ⟨f', a.1⟩ = torusMap ⟨g', b.1⟩
        rw [hta, htb]
        fin_cases f' <;> fin_cases g'
        · exact absurd rfl hne
        · exact torusMap_triangleEdge i t
        · rw [← symm_symm t, symm_symm (σ t)]
          exact (torusMap_triangleEdge i (σ t)).symm
        · exact absurd rfl hne
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The ideal triangulation of the once-punctured torus by two triangles and three edges. -/
def torusIdealTriangulation : torusPunctured.IdealTriangulation := ⟨torusΔ, torusRealization⟩

end TorusTriangulation
