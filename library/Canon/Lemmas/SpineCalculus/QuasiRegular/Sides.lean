/-
The two sides of a face of a triangulation by glued tetrahedra.
-/
import Canon.RelativeModular.Spherical.HTriangulation
import Canon.Lemmas.TuraevViro.GluedTetrahedra

/-!
# The sides of the faces and the points glued to a point

For a side `s` of a tetrahedron, `otherSide T s` is the side glued to it and `sideGluing T s` the
map of the vertices. A point inside a tetrahedron is glued to nothing and a point inside a side
only to its partner; in a quasi-regular triangulation the two sides of a face lie in different
tetrahedra.

## Main definitions

* `SpineCalculus.otherSide`, `SpineCalculus.sideGluing`.

## Main results

* `SpineCalculus.tetrahedronMap_sideGluing`: glued points have the same image.
* `SpineCalculus.eq_of_tetrahedronMap_eq_of_ne_zero`: the points inside the tetrahedra.
* `SpineCalculus.eq_or_of_tetrahedronMap_eq_of_side`: the points inside the sides.
* `SpineCalculus.otherSide_fst_ne`: the sides of a face lie in different tetrahedra.
-/

open TuraevViro

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The side glued to a side. -/
def otherSide (s : T.Tet × Fin 4) : T.Tet × Fin 4 :=
  T.side ((T.side.symm s).1, !(T.side.symm s).2)

/-- The gluing of the vertices from a side to the side glued to it. -/
def sideGluing (s : T.Tet × Fin 4) : Equiv.Perm (Fin 4) :=
  bif (T.side.symm s).2 then (T.perm (T.side.symm s).1).symm else T.perm (T.side.symm s).1

/-- The side glued to the first side of a face. -/
@[simp] theorem otherSide_first (f : T.Face) :
    otherSide T (T.side (f, false)) = T.side (f, true) := by
  simp [otherSide]

/-- The side glued to the second side of a face. -/
@[simp] theorem otherSide_second (f : T.Face) :
    otherSide T (T.side (f, true)) = T.side (f, false) := by
  simp [otherSide]

/-- The gluing from the first side of a face. -/
@[simp] theorem sideGluing_first (f : T.Face) : sideGluing T (T.side (f, false)) = T.perm f := by
  simp [sideGluing]

/-- The gluing from the second side of a face. -/
@[simp] theorem sideGluing_second (f : T.Face) :
    sideGluing T (T.side (f, true)) = (T.perm f).symm := by
  simp [sideGluing]

/-- Every side is the first or the second side of a face. -/
theorem exists_eq_side (s : T.Tet × Fin 4) :
    ∃ f : T.Face, s = T.side (f, false) ∨ s = T.side (f, true) := by
  obtain ⟨⟨f, b⟩, rfl⟩ := T.side.surjective s
  cases b <;> exact ⟨f, by simp⟩

/-- Gluing twice leads back to the side. -/
@[simp] theorem otherSide_otherSide (s : T.Tet × Fin 4) : otherSide T (otherSide T s) = s := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s <;> simp

/-- A side is not glued to itself. -/
theorem otherSide_ne (s : T.Tet × Fin 4) : otherSide T s ≠ s := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s <;> simp

/-- The gluing from the partner is the inverse gluing. -/
@[simp] theorem sideGluing_otherSide (s : T.Tet × Fin 4) :
    sideGluing T (otherSide T s) = (sideGluing T s).symm := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s <;> simp

/-- The gluing takes the apex of a side to the apex of its partner. -/
theorem sideGluing_apex (s : T.Tet × Fin 4) : sideGluing T s s.2 = (otherSide T s).2 := by
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
  · simpa using T.perm_apex f
  · simp [Equiv.symm_apply_eq, T.perm_apex f]

/-- A gluing step leads from a first side to the partner with the permuted coordinates. -/
theorem glueStep_iff (p q : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) :
    GlueStep T.side T.perm T.ideal p q ↔ ∃ f : T.Face, p.1 = (T.side (f, false)).1 ∧
      (p.2 : Fin 4 → ℝ) (T.side (f, false)).2 = 0 ∧
      q.1 = (otherSide T (T.side (f, false))).1 ∧
      (q.2 : Fin 4 → ℝ) = (p.2 : Fin 4 → ℝ) ∘ (sideGluing T (T.side (f, false))).symm := by
  simp [GlueStep]

/-- A point on a side and the corresponding point on the partner have the same image. -/
theorem tetrahedronMap_sideGluing (s : T.Tet × Fin 4)
    (x : TuraevViro.truncatedTetrahedron (T.ideal s.1))
    (y : TuraevViro.truncatedTetrahedron (T.ideal (otherSide T s).1)) (hx : (x : Fin 4 → ℝ) s.2 = 0)
    (hy : (y : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ (sideGluing T s).symm) :
    T.tetrahedronMap (otherSide T s).1 y = T.tetrahedronMap s.1 x := by
  refine congrArg T.homeo ?_
  obtain ⟨f, rfl | rfl⟩ := exists_eq_side T s
  · exact (Quot.sound ((glueStep_iff T ⟨_, x⟩ ⟨_, y⟩).2 ⟨f, rfl, hx, rfl, hy⟩)).symm
  · refine Quot.sound ⟨f, by simp, ?_, rfl, ?_⟩
    · simp [hy, T.perm_apex f, hx]
    · funext b
      simp [hy]

/-- A point of a tetrahedron none of whose coordinates vanishes is glued to nothing. -/
theorem eq_of_tetrahedronMap_eq_of_ne_zero {t u : T.Tet}
    {x : TuraevViro.truncatedTetrahedron (T.ideal t)}
    {y : TuraevViro.truncatedTetrahedron (T.ideal u)} (hx : ∀ b, (x : Fin 4 → ℝ) b ≠ 0)
    (h : T.tetrahedronMap t x = T.tetrahedronMap u y) : t = u ∧ (x : Fin 4 → ℝ) = y := by
  have e := (QuotInvariant.mk_eq_mk_iff_of_isolated (r := GlueStep T.side T.perm T.ideal)
    (a := (⟨t, x⟩ : Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t))) (b := ⟨u, y⟩)
    (fun b ⟨f, _, h0, _, _⟩ => hx _ h0)
    (fun b ⟨f, _, h0, _, hb⟩ => hx (T.perm f (T.side (f, false)).2)
      (by rw [show (x : Fin 4 → ℝ) = _ from hb, Function.comp_apply, Equiv.symm_apply_apply,
        h0]))).1 (T.homeo.injective h)
  cases e
  exact ⟨rfl, rfl⟩

/-- A point inside a side is glued only to the corresponding point of the partner. -/
theorem eq_or_of_tetrahedronMap_eq_of_side (s : T.Tet × Fin 4)
    {x : TuraevViro.truncatedTetrahedron (T.ideal s.1)} (hx : ∀ b, (x : Fin 4 → ℝ) b = 0 ↔ b = s.2)
    {u : T.Tet} {y : TuraevViro.truncatedTetrahedron (T.ideal u)}
    (h : T.tetrahedronMap s.1 x = T.tetrahedronMap u y) :
    (u = s.1 ∧ (y : Fin 4 → ℝ) = x) ∨
      (u = (otherSide T s).1 ∧ (y : Fin 4 → ℝ) = (x : Fin 4 → ℝ) ∘ (sideGluing T s).symm) := by
  let P : (T.Tet × Fin 4) → (Fin 4 → ℝ) →
      (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → Prop :=
    fun r z c => c.1 = r.1 ∧ (c.2 : Fin 4 → ℝ) = z
  let z' : Fin 4 → ℝ := (x : Fin 4 → ℝ) ∘ (sideGluing T s).symm
  have hz' : ∀ b, z' b = 0 ↔ b = (otherSide T s).2 := fun b => by
    simp [z', hx, Equiv.symm_apply_eq, sideGluing_apex]
  -- a step at a point inside a side is the step across that side
  have key : ∀ (r : T.Tet × Fin 4) (z : Fin 4 → ℝ) (p q), (∀ b, z b = 0 ↔ b = r.2) →
      GlueStep T.side T.perm T.ideal p q →
      (P r z p → P (otherSide T r) (z ∘ (sideGluing T r).symm) q) ∧
        (P r z q → P (otherSide T r) (z ∘ (sideGluing T r).symm) p) := by
    rintro r z p q hz ⟨f, hp1, hp0, hq1, hq⟩
    constructor
    · rintro ⟨h1, h2⟩
      have hr : r = T.side (f, false) :=
        Prod.ext (h1.symm.trans hp1) ((hz _).1 (h2 ▸ hp0)).symm
      subst hr
      exact ⟨by simpa using hq1, by simpa [h2] using hq⟩
    · rintro ⟨h1, h2⟩
      have h0 : z (T.side (f, true)).2 = 0 := by
        rw [← h2, hq, Function.comp_apply, ← T.perm_apex f, Equiv.symm_apply_apply, hp0]
      have hr : r = T.side (f, true) := Prod.ext (h1.symm.trans hq1) ((hz _).1 h0).symm
      subst hr
      refine ⟨by simpa using hp1, ?_⟩
      funext b
      simp [← h2, hq]
  let S : (Σ t : T.Tet, TuraevViro.truncatedTetrahedron (T.ideal t)) → Prop := fun c =>
    P s x c ∨ P (otherSide T s) z' c
  have hS : ∀ p q, GlueStep T.side T.perm T.ideal p q → (S p ↔ S q) := by
    intro p q hpq
    have h1 := key s (x : Fin 4 → ℝ) p q hx hpq
    have h2 := key (otherSide T s) z' p q hz' hpq
    have hback : z' ∘ (sideGluing T (otherSide T s)).symm = (x : Fin 4 → ℝ) := by
      funext b
      simp [z']
    rw [otherSide_otherSide, hback] at h2
    exact ⟨fun h => h.elim (Or.inr ∘ h1.1) (Or.inl ∘ h2.1),
      fun h => h.elim (Or.inr ∘ h1.2) (Or.inl ∘ h2.2)⟩
  exact (QuotInvariant.iff_of_mk_eq hS (a := ⟨s.1, x⟩) (b := ⟨u, y⟩) (T.homeo.injective h)).1
    (Or.inl ⟨rfl, rfl⟩)

variable {T}

/-- In a quasi-regular triangulation a point with given coordinates. -/
def simplexPoint (hT : T.IsQuasiRegular) (t : T.Tet) (x : stdSimplex ℝ (Fin 4)) :
    TuraevViro.truncatedTetrahedron (T.ideal t) :=
  ⟨x, x.2, fun a ha => (hT.1 t a ha).elim⟩

/-- The two sides of a face of a quasi-regular triangulation lie in different tetrahedra. -/
theorem otherSide_fst_ne (hT : T.IsQuasiRegular) (s : T.Tet × Fin 4) :
    (otherSide T s).1 ≠ s.1 := by
  intro he
  have hne : (otherSide T s).2 ≠ s.2 := fun h => otherSide_ne T s (Prod.ext he h)
  let z : Fin 4 → ℝ := fun b => if b = s.2 then 0 else 1 / 3
  have hz : z ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun b => by simp only [z]; split_ifs <;> norm_num, by
      simp [z, Finset.sum_ite, Finset.filter_ne']⟩
  have hz' : z ∘ (sideGluing T s).symm ∈ stdSimplex ℝ (Fin 4) :=
    ⟨fun b => hz.1 _, (Equiv.sum_comp (sideGluing T s).symm z).trans hz.2⟩
  have e := tetrahedronMap_sideGluing T s (simplexPoint hT s.1 ⟨z, hz⟩)
    (simplexPoint hT _ ⟨_, hz'⟩) (show z s.2 = 0 from if_pos rfl) rfl
  have hcast : ∀ (u : T.Tet) (hu : u = s.1) (w : stdSimplex ℝ (Fin 4)),
      T.tetrahedronMap u (simplexPoint hT u w) = T.tetrahedronMap s.1 (simplexPoint hT s.1 w) := by
    rintro u rfl w
    rfl
  rw [hcast _ he] at e
  have h0 : z ((sideGluing T s).symm (otherSide T s).2) = z (otherSide T s).2 :=
    congrArg (fun w : TuraevViro.truncatedTetrahedron (T.ideal s.1) =>
      (w : Fin 4 → ℝ) (otherSide T s).2) (hT.2 s.1 e)
  rw [← sideGluing_apex, Equiv.symm_apply_apply, sideGluing_apex] at h0
  simp [z, hne] at h0

end SpineCalculus
