/-
The glued space of ideal triangles: when two points are identified, open sets, maps out of it.
-/
import Canon.Lemmas.Surface.IdealRealization.Triangle
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Maps.Basic

/-!
# Points and open sets of the glued space of ideal triangles

For a labelling `side : F → Fin 3 → E` in which no edge is a side three times
(`Surface.SideLeTwo side`), two points of the triangles are identified in
`Surface.IdealRealization side` exactly when they are equal or glued in one step.  A subset of the
glued space is open when its trace on every triangle is open.
-/

open Topology

namespace Surface

variable {F E : Type*} {side : F → Fin 3 → E}

/-- No edge is a side of the triangles three times: among three sides with the same label two
are equal.  This is the condition `side_le_two` of `Surface.IdealTriangulation`. -/
def SideLeTwo (side : F → Fin 3 → E) : Prop :=
  ∀ p q r : F × Fin 3, side p.1 p.2 = side q.1 q.2 → side q.1 q.2 = side r.1 r.2 →
    p = q ∨ q = r ∨ p = r

/-- The labelling of an ideal triangulation satisfies `Surface.SideLeTwo`. -/
theorem IdealTriangulation.sideLeTwo {S : Type*} [TopologicalSpace S]
    (T : IdealTriangulation S F E) : SideLeTwo T.side :=
  T.side_le_two

/-- The one-step gluing relation is symmetric. -/
theorem SideGlued.symm {p q : (_ : F) × idealTriangle} (h : SideGlued side p q) :
    SideGlued side q p := by
  obtain ⟨k, l, hne, hs, hp, hq, h1, h2⟩ := h
  exact ⟨l, k, fun h => hne h.symm, hs.symm, hq, hp, h2.symm, h1.symm⟩

/-- Two points glued in one step to the same third point are equal, when no edge is a side three
times. -/
theorem SideGlued.eq_of_glued (hs : SideLeTwo side) {p q r : (_ : F) × idealTriangle}
    (h1 : SideGlued side p q) (h2 : SideGlued side q r) : p = r := by
  obtain ⟨k, l, hne, hl, hp, hq, a1, a2⟩ := h1
  obtain ⟨l', m, hne', hl', hq', hr, b1, b2⟩ := h2
  obtain rfl : l' = l := side_unique q.2.2 hq' hq
  rcases hs (p.1, k) (q.1, l') (r.1, m) hl hl' with h | h | h
  · exact absurd h hne
  · exact absurd h hne'
  · obtain ⟨f, x⟩ := p
    obtain ⟨g, y⟩ := r
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hx := idealTriangle_sum x.2 k
    have hy := idealTriangle_sum y.2 k
    have hqs := idealTriangle_sum q.2.2 l'
    simp only at hp hr a1 a2 b1 b2 hx hy
    have e0 : (y : Fin 3 → ℝ) k = (x : Fin 3 → ℝ) k := by rw [b1, a2]
    have e2 : (y : Fin 3 → ℝ) (k + 2) = (x : Fin 3 → ℝ) (k + 2) := by rw [hr, hp]
    have e1 : (y : Fin 3 → ℝ) (k + 1) = (x : Fin 3 → ℝ) (k + 1) := by linarith
    have : x = y := by
      apply Subtype.ext
      funext i
      have key : i = k ∨ i = k + 1 ∨ i = k + 2 := by
        fin_cases i <;> fin_cases k <;> simp
      rcases key with rfl | rfl | rfl
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm
    rw [this]

/-- Two points of the triangles give the same point of the glued space exactly when they are
equal or glued in one step, when no edge is a side three times. -/
theorem IdealRealization.quot_eq_iff (hs : SideLeTwo side) {p q : (_ : F) × idealTriangle} :
    (Quot.mk (SideGlued side) p : IdealRealization side) = Quot.mk (SideGlued side) q ↔
      p = q ∨ SideGlued side p q := by
  constructor
  · intro h
    have h' : Relation.EqvGen (SideGlued side) p q := Quot.eqvGen_exact h
    induction h' with
    | rel x y hxy => exact Or.inr hxy
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih (Quot.eqvGen_sound ‹_›) with rfl | h
      · exact Or.inl rfl
      · exact Or.inr h.symm
    | trans x y z hxy hyz ih1 ih2 =>
      rcases ih1 (Quot.eqvGen_sound hxy) with rfl | h1
      · exact ih2 (Quot.eqvGen_sound hyz)
      · rcases ih2 (Quot.eqvGen_sound hyz) with rfl | h2
        · exact Or.inr h1
        · exact Or.inl (h1.eq_of_glued hs h2)
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

/-- Two points of the triangles give the same point of the glued space exactly when they are
equal or glued in one step, in terms of `Surface.IdealRealization.mk`. -/
theorem IdealRealization.mk_eq_mk_iff (hs : SideLeTwo side) {f g : F} {x y : idealTriangle} :
    IdealRealization.mk side f x = IdealRealization.mk side g y ↔
      (f = g ∧ x = y) ∨ SideGlued side ⟨f, x⟩ ⟨g, y⟩ := by
  refine (IdealRealization.quot_eq_iff hs (p := ⟨f, x⟩) (q := ⟨g, y⟩)).trans ?_
  constructor
  · rintro (h | h)
    · left
      cases h
      exact ⟨rfl, rfl⟩
    · exact Or.inr h
  · rintro (⟨rfl, rfl⟩ | h)
    · exact Or.inl rfl
    · exact Or.inr h

/-- Two points of the same triangle that are identified in the glued space are equal or lie on
two different sides with the same label. -/
theorem IdealRealization.mk_eq_mk_of_glued {f g : F} {x y : idealTriangle}
    (h : SideGlued side ⟨f, x⟩ ⟨g, y⟩) :
    IdealRealization.mk side f x = IdealRealization.mk side g y :=
  Quot.sound h

/-- Every point of the glued space comes from a point of a triangle. -/
theorem IdealRealization.exists_rep (z : IdealRealization side) :
    ∃ (f : F) (x : idealTriangle), IdealRealization.mk side f x = z := by
  induction z using Quot.ind with
  | mk p => exact ⟨p.1, p.2, rfl⟩

/-- The map from a triangle to the glued space is continuous. -/
theorem IdealRealization.continuous_mk (side : F → Fin 3 → E) (f : F) :
    Continuous (IdealRealization.mk side f) :=
  (continuous_quot_mk (r := SideGlued side)).comp (continuous_sigmaMk (i := f))

/-- A subset of the glued space is open exactly when its trace on every triangle is open. -/
theorem IdealRealization.isOpen_iff {U : Set (IdealRealization side)} :
    IsOpen U ↔ ∀ f : F, IsOpen {x : idealTriangle | IdealRealization.mk side f x ∈ U} := by
  refine Iff.trans (isQuotientMap_quot_mk (r := SideGlued side)).isOpen_preimage.symm ?_
  rw [isOpen_sigma_iff]
  rfl

/-- A map out of the glued space is continuous on an open subset as soon as its restrictions to
the traces of that subset on the triangles are continuous. -/
theorem IdealRealization.continuousOn_of_isOpen {Y : Type*} [TopologicalSpace Y]
    {U : Set (IdealRealization side)} (hU : IsOpen U) {φ : IdealRealization side → Y}
    (h : ∀ f : F, ContinuousOn (fun x => φ (IdealRealization.mk side f x))
      {x : idealTriangle | IdealRealization.mk side f x ∈ U}) :
    ContinuousOn φ U := by
  rw [continuousOn_open_iff hU]
  intro V hV
  rw [IdealRealization.isOpen_iff]
  intro f
  have hUf := IdealRealization.isOpen_iff.1 hU f
  exact (continuousOn_open_iff hUf).1 (h f) V hV

/-- The map out of the glued space given by maps on the triangles that agree on glued points. -/
def IdealRealization.lift {Y : Type*} (Φ : F → idealTriangle → Y)
    (h : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → Φ p.1 p.2 = Φ q.1 q.2) :
    IdealRealization side → Y :=
  Quot.lift (fun p : (_ : F) × idealTriangle => Φ p.1 p.2) h

@[simp] theorem IdealRealization.lift_mk {Y : Type*} (Φ : F → idealTriangle → Y)
    (h : ∀ p q : (_ : F) × idealTriangle, SideGlued side p q → Φ p.1 p.2 = Φ q.1 q.2)
    (f : F) (x : idealTriangle) :
    IdealRealization.lift Φ h (IdealRealization.mk side f x) = Φ f x :=
  rfl

end Surface

/-!
## Maps of glued spaces

An injective map of faces `φ : F₁ → F` that is compatible with two labellings of sides, through
a map of edges `ψ : E₁ → E`, induces a continuous map between the glued spaces
`Surface.IdealRealization side₁ → Surface.IdealRealization side`.
-/

namespace Surface

variable {F₁ E₁ F E : Type*} {side₁ : F₁ → Fin 3 → E₁} {side : F → Fin 3 → E}

/-- Points glued in one step stay glued in one step under an injective map of faces that is
compatible with the labellings of the sides. -/
theorem SideGlued.map (φ : F₁ → F) (hφ : Function.Injective φ) (ψ : E₁ → E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) {p q : (_ : F₁) × idealTriangle}
    (hpq : SideGlued side₁ p q) :
    SideGlued side (⟨φ p.1, p.2⟩ : (_ : F) × idealTriangle) ⟨φ q.1, q.2⟩ := by
  obtain ⟨k, l, hne, hs, rest⟩ := hpq
  refine ⟨k, l, fun e => hne ?_, ?_, rest⟩
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨hφ e.1, e.2⟩
  · simp only [h, hs]

/-- The map between glued spaces of ideal triangles induced by an injective map of faces `φ`
that is compatible with the labellings of the sides through a map of edges `ψ`: the point of the
triangle `f` with given barycentric coordinates goes to the point of the triangle `φ f` with the
same coordinates. -/
def IdealRealization.map (φ : F₁ → F) (hφ : Function.Injective φ) (ψ : E₁ → E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) : IdealRealization side₁ → IdealRealization side :=
  IdealRealization.lift (fun f x => IdealRealization.mk side (φ f) x)
    fun _ _ hpq => Quot.sound (hpq.map φ hφ ψ h)

@[simp] theorem IdealRealization.map_mk (φ : F₁ → F) (hφ : Function.Injective φ) (ψ : E₁ → E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) (f : F₁) (x : idealTriangle) :
    IdealRealization.map φ hφ ψ h (IdealRealization.mk side₁ f x) =
      IdealRealization.mk side (φ f) x :=
  rfl

/-- The map induced between glued spaces is continuous. -/
theorem IdealRealization.continuous_map (φ : F₁ → F) (hφ : Function.Injective φ) (ψ : E₁ → E)
    (h : ∀ f k, side (φ f) k = ψ (side₁ f k)) :
    Continuous (IdealRealization.map (side₁ := side₁) (side := side) φ hφ ψ h) := by
  refine (isQuotientMap_quot_mk (r := SideGlued side₁)).continuous_iff.2 ?_
  exact continuous_sigma fun f => IdealRealization.continuous_mk side (φ f)

end Surface
