/-
Triangulations of the 3-sphere by glued tetrahedra with labelled vertices.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.SpineCalculus.MoveModels.Sphere
import Canon.Lemmas.TuraevViro.GluedTetrahedra
import Canon.RelativeModular.Spherical.HTriangulation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card

/-!
# Triangulations of the sphere in labelled coordinates

A `SphereChart` is a gluing of tetrahedra whose vertices carry at most five labels, a map of each
tetrahedron to `ℝ⁴` in the labelled coordinates, and the inverse of these maps. It gives a
triangulation of the sphere, and a set of labelled edges which meets every vertex twice makes an
H-triangulation of it.

## Main definitions

* `SpineCalculus.MoveModels.SphereChart.tri`: the triangulation.
* `SpineCalculus.MoveModels.SphereChart.hTri`: the H-triangulation of chosen edges.
-/

noncomputable section

open Set Finset TuraevViro

namespace SpineCalculus.MoveModels

variable {Tet Face : Type}

/-- The neighbour of a side. -/
def neighbourOf (side : Face × Bool ≃ Tet × Fin 4) (t : Tet) (a : Fin 4) : Tet × Fin 4 :=
  side ((side.symm (t, a)).1, !(side.symm (t, a)).2)

/-- The map of vertices across a side. -/
def permOf (side : Face × Bool ≃ Tet × Fin 4) (perm : Face → Equiv.Perm (Fin 4)) (t : Tet)
    (a : Fin 4) : Equiv.Perm (Fin 4) :=
  if (side.symm (t, a)).2 then (perm (side.symm (t, a)).1).symm else perm (side.symm (t, a)).1

/-- Two tetrahedra are joined through at most two faces that contain the labels `S`. -/
def Linked (side : Face × Bool ≃ Tet × Fin 4) (lab : Tet → Fin 4 → Fin 5) (t t' : Tet)
    (S : Finset (Fin 5)) : Prop :=
  t = t' ∨ ∃ a, lab t a ∉ S ∧ ((neighbourOf side t a).1 = t' ∨
    ∃ b, lab (neighbourOf side t a).1 b ∉ S ∧
      (neighbourOf side (neighbourOf side t a).1 b).1 = t')

instance [DecidableEq Tet] (side : Face × Bool ≃ Tet × Fin 4) (lab : Tet → Fin 4 → Fin 5)
    (t t' : Tet) (S : Finset (Fin 5)) : Decidable (Linked side lab t t' S) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The tetrahedron with no vertex cut off. -/
abbrev Tetra : Type := TuraevViro.truncatedTetrahedron fun _ : Fin 4 => False

/-- The point with labelled coordinates given by the barycentric coordinates `x` and labels `l`. -/
def push (l : Fin 4 → Fin 5) (x : Fin 4 → ℝ) (k : Fin 5) : ℝ :=
  ∑ a, if l a = k then x a else 0

/-- A gluing of tetrahedra with labelled vertices and maps to `ℝ⁴` that triangulate the sphere. -/
structure SphereChart (Tet Face : Type) [Fintype Tet] [Fintype Face] where
  /-- The two sides of each face. -/
  side : Face × Bool ≃ Tet × Fin 4
  /-- The gluing maps. -/
  perm : Face → Equiv.Perm (Fin 4)
  perm_apex : ∀ f, perm f (side (f, false)).2 = (side (f, true)).2
  /-- The labels of the vertices. -/
  lab : Tet → Fin 4 → Fin 5
  lab_injective : ∀ t, Function.Injective (lab t)
  lab_perm : ∀ f b, b ≠ (side (f, false)).2 →
    lab (side (f, true)).1 (perm f b) = lab (side (f, false)).1 b
  /-- The map of a tetrahedron in labelled coordinates. -/
  vec : Tet → (Fin 5 → ℝ) → Space
  continuous_vec : ∀ t, Continuous (vec t)
  vec_smul : ∀ t (c : ℝ) y, 0 ≤ c → vec t (c • y) = c • vec t y
  /-- The labelled coordinates of a vector. -/
  coord : Space → Fin 5 → ℝ
  coord_smul : ∀ (c : ℝ) v, 0 ≤ c → coord (c • v) = c • coord v
  coord_vec : ∀ t y, (∀ k, 0 ≤ y k) → (∀ k, (∀ a, lab t a ≠ k) → y k = 0) → coord (vec t y) = y
  vec_face : ∀ f y, (∀ k, 0 ≤ y k) →
    (∀ k, (∀ a, lab (side (f, false)).1 a ≠ k) → y k = 0) →
      y (lab (side (f, false)).1 (side (f, false)).2) = 0 →
        vec (side (f, true)).1 y = vec (side (f, false)).1 y
  exists_tet : ∀ w, ∃ t, (∀ k, 0 ≤ coord w k) ∧ (∀ k, (∀ a, lab t a ≠ k) → coord w k = 0) ∧
    vec t (coord w) = w
  sep : ∀ t t' y, (∀ k, 0 ≤ y k) → (∀ k, (∀ a, lab t a ≠ k) → y k = 0) →
    (∀ k, (∀ a, lab t' a ≠ k) → y k = 0) → vec t y = vec t' y →
      ∀ S : Finset (Fin 5), (∀ k, k ∈ S ↔ y k ≠ 0) → Linked side lab t t' S

/-- The label of a vertex has its weight. -/
theorem push_apply {l : Fin 4 → Fin 5} (hl : Function.Injective l) (x : Fin 4 → ℝ) (a : Fin 4) :
    push l x (l a) = x a := by
  rw [push, Finset.sum_eq_single a (fun b _ hb => if_neg (hl.ne hb))
    (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]

/-- An absent label has weight `0`. -/
theorem push_eq_zero {l : Fin 4 → Fin 5} (x : Fin 4 → ℝ) {k : Fin 5} (h : ∀ a, l a ≠ k) :
    push l x k = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg (h a)

/-- Weights are not negative. -/
theorem push_nonneg {l : Fin 4 → Fin 5} {x : Fin 4 → ℝ} (hx : ∀ a, 0 ≤ x a) (k : Fin 5) :
    0 ≤ push l x k :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> simp [hx a]

/-- The weights add up as before. -/
theorem sum_push {l : Fin 4 → Fin 5} (x : Fin 4 → ℝ) : ∑ k, push l x k = ∑ a, x a := by
  simp_rw [push]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- Supported weights come from the tetrahedron. -/
theorem push_comp {l : Fin 4 → Fin 5} (hl : Function.Injective l) {y : Fin 5 → ℝ}
    (hy : ∀ k, (∀ a, l a ≠ k) → y k = 0) : push l (y ∘ l) = y := by
  funext k
  by_cases h : ∃ a, l a = k
  · obtain ⟨a, rfl⟩ := h
    exact push_apply hl _ a
  · simp only [not_exists] at h
    rw [push_eq_zero _ h, hy k h]

/-- Pushing is continuous. -/
theorem continuous_push (l : Fin 4 → Fin 5) : Continuous (push l) :=
  continuous_pi fun k => continuous_finsetSum _ fun a _ => by
    split_ifs
    exacts [continuous_apply a, continuous_const]

namespace SphereChart

variable [Fintype Tet] [Fintype Face] (C : SphereChart Tet Face)

/-- The origin has labelled coordinates `0`. -/
theorem coord_zero : C.coord 0 = 0 := by
  have := C.coord_smul 0 0 le_rfl
  rwa [zero_smul, zero_smul] at this

/-- A point of a tetrahedron does not go to the origin. -/
theorem vec_ne_zero (t : Tet) {x : Fin 4 → ℝ} (hx : x ∈ stdSimplex ℝ (Fin 4)) :
    C.vec t (push (C.lab t) x) ≠ 0 := fun h => by
  have := C.coord_vec t _ (push_nonneg hx.1) fun k hk => push_eq_zero x hk
  rw [h, C.coord_zero] at this
  have hs : ∑ k, push (C.lab t) x k = 0 := by simp [← this]
  rw [sum_push, hx.2] at hs
  exact one_ne_zero hs

/-- The map of a tetrahedron to the sphere. -/
def point (t : Tet) (x : Tetra) : Sphere :=
  direction (C.vec t (push (C.lab t) x)) (C.vec_ne_zero t x.2.1)

/-- The map of a tetrahedron is continuous. -/
theorem continuous_point (t : Tet) : Continuous (C.point t) :=
  continuous_direction ((C.continuous_vec t).comp
    ((continuous_push _).comp continuous_subtype_val)) _

/-- Glued points have one labelled position. -/
theorem push_glued {f : Face} {x x' : Fin 4 → ℝ} (h0 : x (C.side (f, false)).2 = 0)
    (h : x' = x ∘ (C.perm f).symm) :
    push (C.lab (C.side (f, true)).1) x' = push (C.lab (C.side (f, false)).1) x := by
  subst h
  funext k
  simp only [push]
  refine (Equiv.sum_comp (C.perm f) fun b => if C.lab (C.side (f, true)).1 b = k then
    (x ∘ (C.perm f).symm) b else 0).symm.trans (Finset.sum_congr rfl fun b _ => ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  by_cases hb : b = (C.side (f, false)).2
  · subst hb
    simp [h0]
  · rw [C.lab_perm f b hb]

/-- The map of the glued space to the sphere. -/
def toSphere : GluedSpace C.side C.perm (fun _ _ => False) → Sphere :=
  Quot.lift (fun p => C.point p.1 p.2) fun p q ⟨f, hp, h0, hq, he⟩ => by
    obtain ⟨t, x⟩ := p
    obtain ⟨t', x'⟩ := q
    obtain rfl : t = _ := hp
    obtain rfl : t' = _ := hq
    refine Subtype.ext ?_
    have e := C.push_glued h0 he
    simp only [point, direction, e]
    rw [C.vec_face f _ (push_nonneg x.2.1.1) (fun k hk => push_eq_zero _ hk)
      (by rw [push_apply (C.lab_injective _)]; exact h0)]

/-- A point with a zero weight is glued to a point of the neighbour with the same labelled
position. -/
theorem mk_eq_neighbour (t : Tet) (a : Fin 4) (x : Tetra)
    (h : (x : Fin 4 → ℝ) a = 0) :
    ∃ x' : Tetra,
      push (C.lab (neighbourOf C.side t a).1) x' = push (C.lab t) x ∧
        (Quot.mk _ ⟨t, x⟩ : GluedSpace C.side C.perm fun _ _ => False) =
          Quot.mk _ ⟨(neighbourOf C.side t a).1, x'⟩ := by
  obtain ⟨⟨f, s⟩, hfs⟩ : ∃ p, C.side p = (t, a) := ⟨_, C.side.apply_symm_apply _⟩
  have hn : neighbourOf C.side t a = C.side (f, !s) := by
    rw [neighbourOf, ← hfs, Equiv.symm_apply_apply]
  rw [hn]
  obtain rfl : t = (C.side (f, s)).1 := by rw [hfs]
  obtain rfl : a = (C.side (f, s)).2 := by rw [hfs]
  have mem : ∀ π : Equiv.Perm (Fin 4),
      (x : Fin 4 → ℝ) ∘ π ∈ TuraevViro.truncatedTetrahedron fun _ : Fin 4 => False := fun π =>
    ⟨⟨fun _ => x.2.1.1 _, (Equiv.sum_comp π _).trans x.2.1.2⟩, fun _ h => h.elim⟩
  cases s
  · exact ⟨⟨_, mem (C.perm f).symm⟩, C.push_glued h rfl, Quot.sound ⟨f, rfl, h, rfl, rfl⟩⟩
  · refine ⟨⟨_, mem (C.perm f)⟩, (C.push_glued (x := x.1 ∘ C.perm f) (f := f) ?_ ?_).symm,
      (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩).symm⟩
    all_goals first
      | (show (x : Fin 4 → ℝ) (C.perm f (C.side (f, false)).2) = 0; rw [C.perm_apex]; exact h)
      | exact funext fun b => by simp

/-- Only glued points have one image. -/
theorem injective_toSphere : Function.Injective C.toSphere := by
  classical
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  obtain ⟨c, hc, he⟩ := exists_smul_of_direction_eq (C.vec_ne_zero t' x'.2.1)
    (C.vec_ne_zero t x.2.1) h
  have hy := congrArg C.coord he
  rw [C.coord_smul _ _ hc.le, C.coord_vec _ _ (push_nonneg x.2.1.1) fun k hk => push_eq_zero _ hk,
    C.coord_vec _ _ (push_nonneg x'.2.1.1) fun k hk => push_eq_zero _ hk] at hy
  have hs := congrArg (fun y : Fin 5 → ℝ => ∑ k, y k) hy
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_push, x.2.1.2, x'.2.1.2,
    mul_one] at hs
  subst hs
  rw [one_smul] at hy he
  rw [← hy] at he
  have hsup : ∀ k, (∀ a, C.lab t' a ≠ k) → push (C.lab t) x k = 0 := fun k hk => by
    rw [hy]; exact push_eq_zero _ hk
  have hl := C.sep t t' _ (push_nonneg x.2.1.1) (fun k hk => push_eq_zero _ hk) hsup he
    (Finset.univ.filter fun k => push (C.lab t) x k ≠ 0) (by simp)
  have key : ∀ (u : Tet) (z z' : Tetra),
      push (C.lab u) z = push (C.lab u) z' → z = z' := fun u z z' e => Subtype.ext (funext fun a =>
    by rw [← push_apply (C.lab_injective u) z a, e, push_apply (C.lab_injective u)])
  rcases hl with rfl | ⟨a, ha, hl⟩
  · rw [key _ _ _ hy]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
    push_apply (C.lab_injective t)] at ha
  obtain ⟨z, hz, hze⟩ := C.mk_eq_neighbour t a x ha
  rw [hze]
  rcases hl with rfl | ⟨b, hb, rfl⟩
  · rw [key _ _ _ (hz.trans hy)]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
  rw [← hz, push_apply (C.lab_injective _)] at hb
  obtain ⟨z', hz', hze'⟩ := C.mk_eq_neighbour _ b z hb
  rw [hze', key _ _ _ ((hz'.trans hz).trans hy)]

/-- Every point of the sphere is in a tetrahedron. -/
theorem surjective_toSphere : Function.Surjective C.toSphere := by
  intro p
  obtain ⟨t, hn, hsup, hv⟩ := C.exists_tet p
  set y := C.coord p with hy
  have hs : 0 < ∑ k, y k := by
    refine (Finset.sum_nonneg fun k _ => hn k).lt_of_ne fun h => coe_ne_zero p ?_
    have h0 : y = 0 := funext fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hn k).1 h.symm k (Finset.mem_univ k)
    rw [← hv, h0]
    have := C.vec_smul t 0 0 le_rfl
    rwa [zero_smul, zero_smul] at this
  set c := (∑ k, y k)⁻¹
  have hsup' : ∀ k, (∀ a, C.lab t a ≠ k) → (c • y) k = 0 := fun k hk => by simp [hsup k hk]
  have hx : (c • y) ∘ C.lab t ∈ TuraevViro.truncatedTetrahedron fun _ : Fin 4 => False :=
    ⟨⟨fun a => mul_nonneg (inv_nonneg.2 hs.le) (hn _), by
      rw [← sum_push (l := C.lab t), push_comp (C.lab_injective t) hsup']
      simp [← Finset.mul_sum, c, hs.ne']⟩, fun _ h => h.elim⟩
  refine ⟨Quot.mk _ ⟨t, ⟨_, hx⟩⟩, ?_⟩
  refine (direction_eq_of_smul (coe_ne_zero p) (C.vec_ne_zero t hx.1) (inv_pos.2 hs) ?_).trans
    (direction_coe p)
  show C.vec t (push (C.lab t) _) = _
  rw [push_comp (C.lab_injective t) hsup', C.vec_smul _ _ _ (inv_nonneg.2 hs.le), hv]

/-- The map of the glued space is continuous. -/
theorem continuous_toSphere : Continuous C.toSphere :=
  continuous_quot_lift _ (continuous_sigma fun t => C.continuous_point t)

/-- The glued space is compact. -/
theorem compactSpace_glued : CompactSpace (GluedSpace C.side C.perm fun _ _ => False) := by
  have h : CompactSpace Tetra := by
    rw [← isCompact_iff_compactSpace]
    convert isCompact_stdSimplex ℝ (Fin 4) using 1
    exact Set.ext fun x => ⟨fun hx => hx.1, fun hx => ⟨hx, fun _ h => h.elim⟩⟩
  have hs : CompactSpace (Σ _ : Tet, Tetra) := inferInstance
  exact Quot.compactSpace

/-- The triangulation of the sphere. -/
@[reducible] def tri : GluedTetrahedra Sphere where
  Tet := Tet
  Face := Face
  side := C.side
  perm := C.perm
  perm_apex := C.perm_apex
  ideal _ _ := False
  ideal_perm _ _ _ := Iff.rfl
  homeo :=
    haveI := C.compactSpace_glued
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective C.toSphere ⟨C.injective_toSphere, C.surjective_toSphere⟩)
      C.continuous_toSphere

/-- The map of a tetrahedron is the direction of its vector. -/
theorem tetrahedronMap_eq (t : Tet) (x : Tetra) :
    C.tri.tetrahedronMap t x = C.point t x :=
  rfl

/-- The triangulation is quasi-regular. -/
theorem isQuasiRegular : C.tri.IsQuasiRegular := by
  refine ⟨fun _ _ => id, fun t x x' h => ?_⟩
  obtain ⟨c, hc, he⟩ := exists_smul_of_direction_eq (C.vec_ne_zero t x'.2.1)
    (C.vec_ne_zero t x.2.1) h
  have hy := congrArg C.coord he
  rw [C.coord_smul _ _ hc.le, C.coord_vec _ _ (push_nonneg x.2.1.1) fun k hk => push_eq_zero _ hk,
    C.coord_vec _ _ (push_nonneg x'.2.1.1) fun k hk => push_eq_zero _ hk] at hy
  have hs := congrArg (fun y : Fin 5 → ℝ => ∑ k, y k) hy
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_push, x.2.1.2, x'.2.1.2,
    mul_one] at hs
  subst hs
  rw [one_smul] at hy
  exact Subtype.ext (funext fun a => by
    rw [← push_apply (C.lab_injective t) x a, hy, push_apply (C.lab_injective t)])

variable [DecidableEq Tet]

/-- The edges glued to `p` across one face, and `p`. -/
def grow (S : Finset (Tet × TetEdge)) : Finset (Tet × TetEdge) :=
  S ∪ S.biUnion fun p => (Finset.univ.filter fun a => a ∉ p.2.1).image fun a =>
    ((neighbourOf C.side p.1 a).1,
      ⟨p.2.1.image (permOf C.side C.perm p.1 a),
        (Finset.card_image_of_injective _ (Equiv.injective _)).trans p.2.2⟩)

/-- What is reached by growing has the same edge. -/
theorem edge_eq_of_mem_grow {p q : Tet × TetEdge} :
    ∀ {n : ℕ}, q ∈ (C.grow)^[n] {p} → C.tri.edge q.1 q.2 = C.tri.edge p.1 p.2
  | 0, h => by rw [Finset.mem_singleton.1 h]
  | n + 1, h => by
    rw [Function.iterate_succ_apply', grow, Finset.mem_union, Finset.mem_biUnion] at h
    rcases h with h | ⟨r, hr, h⟩
    · exact edge_eq_of_mem_grow h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    rw [← edge_eq_of_mem_grow hr]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    obtain ⟨⟨f, s⟩, hfs⟩ : ∃ p, C.side p = (r.1, a) := ⟨_, C.side.apply_symm_apply _⟩
    have hsymm : C.side.symm (r.1, a) = (f, s) := by rw [← hfs, Equiv.symm_apply_apply]
    have ht : r.1 = (C.side (f, s)).1 := by rw [hfs]
    have ha' : (C.side (f, s)).2 ∉ r.2.1 := by rw [hfs]; exact ha
    cases s
    · refine (Quot.sound ⟨f, ht, ha', ?_, ?_⟩).symm <;> simp [neighbourOf, permOf, hsymm]
    · refine Quot.sound ⟨f, ?_, ?_, ht, ?_⟩
      · simp [neighbourOf, hsymm]
      · simp only [permOf, hsymm, if_true, Finset.mem_image, not_exists, not_and]
        intro b hb hb'
        exact ha' (by rw [← C.perm_apex f, ← hb', Equiv.apply_symm_apply]; exact hb)
      · simp [permOf, hsymm, Finset.image_image]

/-- An edge glued across a face is reached by growing. -/
theorem mem_grow_of_edgeStep {x y : C.tri.Tet × TetEdge} (h : C.tri.EdgeStep x y) :
    y ∈ C.grow {x} := by
  obtain ⟨f, ht, ha, hu, hs⟩ := h
  have hsymm : C.side.symm (x.1, (C.side (f, false)).2) = (f, false) := by
    rw [Equiv.symm_apply_eq, ht]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, Finset.mem_singleton_self _,
    Finset.mem_image.2 ⟨(C.side (f, false)).2, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, ?_⟩⟩)
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp [neighbourOf, hsymm, hu]
  · simp [permOf, hsymm, hs]

/-- The labels and the sheet of an edge of a tetrahedron. -/
def key (sheet : Tet × TetEdge → Bool) (x : Tet × TetEdge) : Finset (Fin 5) × Bool :=
  (x.2.1.image (C.lab x.1), sheet x)

/-- The sheets tell the edges apart: labels and sheet are the same exactly on one edge. -/
def IsKey (sheet : Tet × TetEdge → Bool) : Prop :=
  (∀ x, ∀ y ∈ C.grow {x}, C.key sheet y = C.key sheet x) ∧
    ∀ x y, C.key sheet x = C.key sheet y → y ∈ (C.grow)^[4] {x}

variable {C} {sheet : Tet × TetEdge → Bool} (hκ : C.IsKey sheet)

include hκ

/-- Edges are equal exactly when their labels and sheets are. -/
theorem edge_eq_iff (x y : Tet × TetEdge) :
    C.tri.edge x.1 x.2 = C.tri.edge y.1 y.2 ↔ C.key sheet x = C.key sheet y :=
  ⟨QuotInvariant.apply_eq_of_mk_eq (r := C.tri.EdgeStep) (f := fun p => C.key sheet p)
    fun _ _ h => (hκ.1 _ _ (C.mem_grow_of_edgeStep h)).symm,
    fun h => (C.edge_eq_of_mem_grow (hκ.2 _ _ h)).symm⟩

omit hκ in
variable (C) in
/-- The points on one side of an edge. -/
def edgePart (x : Tet × TetEdge) : Set Sphere :=
  {p | ∃ z : Tetra, (∀ a ∉ x.2.1, (z : Fin 4 → ℝ) a = 0) ∧ C.point x.1 z = p}

omit hκ [DecidableEq Tet] in
/-- Glued sides of an edge have the same points. -/
theorem edgePart_eq {x y : Tet × TetEdge} (h : C.tri.edge x.1 x.2 = C.tri.edge y.1 y.2) :
    C.edgePart x = C.edgePart y := by
  refine QuotInvariant.apply_eq_of_mk_eq (r := C.tri.EdgeStep) (f := C.edgePart) ?_ h
  rintro ⟨t, s⟩ ⟨u, s'⟩ ⟨f, ht, ha, hu, hs⟩
  obtain rfl : t = _ := ht
  obtain rfl : u = _ := hu
  obtain ⟨s', hs'⟩ := s'
  obtain rfl : s' = _ := hs
  have mem : ∀ (z : Tetra) (π : Equiv.Perm (Fin 4)),
      (z : Fin 4 → ℝ) ∘ π ∈ TuraevViro.truncatedTetrahedron fun _ : Fin 4 => False := fun z π =>
    ⟨⟨fun _ => z.2.1.1 _, (Equiv.sum_comp π _).trans z.2.1.2⟩, fun _ h => h.elim⟩
  have key : ∀ z : Tetra, (z : Fin 4 → ℝ) (C.side (f, false)).2 = 0 →
      C.point (C.side (f, true)).1 ⟨_, mem z (C.perm f).symm⟩ = C.point (C.side (f, false)).1 z :=
    fun z hz => (congrArg C.toSphere (Quot.sound (r := GlueStep C.side C.perm fun _ _ => False)
      (a := ⟨(C.side (f, false)).1, z⟩) (b := ⟨(C.side (f, true)).1, ⟨_, mem z (C.perm f).symm⟩⟩)
      ⟨f, rfl, hz, rfl, rfl⟩)).symm
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨_, mem z (C.perm f).symm⟩, fun a h => hz _ fun hc => h ?_, key z (hz _ ha)⟩
    exact Finset.mem_image.2 ⟨_, hc, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' : ∀ a ∉ s.1, (z : Fin 4 → ℝ) (C.perm f a) = 0 := fun a h => hz _ fun hc => h (by
      simpa using hc)
    refine ⟨⟨_, mem z (C.perm f)⟩, hz', ((key _ (hz' _ ha)).symm.trans ?_)⟩
    exact congrArg (C.point _) (Subtype.ext (funext fun b => by simp))

omit hκ [DecidableEq Tet] in
/-- The points of an edge are those on any of its sides. -/
theorem edgeSet_edge (x : Tet × TetEdge) : C.tri.edgeSet (C.tri.edge x.1 x.2) = C.edgePart x := by
  ext p
  constructor
  · rintro ⟨u, s, z, he, hz, hp⟩
    rw [← edgePart_eq (x := (u, s)) (y := x) he]
    exact ⟨z, hz, hp⟩
  · rintro ⟨z, hz, hp⟩
    exact ⟨x.1, x.2, z, rfl, hz, hp⟩

omit hκ in
variable (C) in
/-- The chosen edges. -/
def chosen (S : Finset (Tet × TetEdge)) : Set C.tri.Edge :=
  {e | ∃ r ∈ S, C.tri.edge r.1 r.2 = e}

omit hκ in
variable (C) in
/-- The union of the chosen edges. -/
def carrier (S : Finset (Tet × TetEdge)) : Set Sphere :=
  ⋃ e ∈ C.chosen S, C.tri.edgeSet e

/-- An edge is chosen exactly when its labels and sheet are those of a chosen one. -/
theorem edge_mem_chosen_iff (S : Finset (Tet × TetEdge)) (x : Tet × TetEdge) :
    C.tri.edge x.1 x.2 ∈ C.chosen S ↔ ∃ r ∈ S, C.key sheet r = C.key sheet x := by
  simp only [chosen, Set.mem_ofPred_eq, edge_eq_iff hκ]

/-- When the vertices with one label coincide and each label of a vertex is at two of the chosen
edges, the chosen edges make an H-triangulation. -/
@[reducible] def hTri (S : Finset (Tet × TetEdge))
    (hvec : ∀ t a u b, C.lab t a = C.lab u b →
      C.vec t (Pi.single (C.lab t a) 1) = C.vec u (Pi.single (C.lab t a) 1))
    (hcard : ∀ t a, ((S.filter fun r => C.lab t a ∈ r.2.1.image (C.lab r.1)).image
      (C.key sheet)).card = 2) :
    HTriangulation Sphere (C.carrier S) where
  tri := C.tri
  quasiRegular := C.isQuasiRegular
  linkEdges := C.chosen S
  union_edges := rfl
  two_edges t a x hx := by
    classical
    have hsingle : ∀ (u : Tet) (b : Fin 4),
        push (C.lab u) (Pi.single b 1) = Pi.single (C.lab u b) 1 := fun u b => by
      funext k
      by_cases h : ∃ c, C.lab u c = k
      · obtain ⟨c, rfl⟩ := h
        rw [push_apply (C.lab_injective u), Pi.single_apply, Pi.single_apply]
        simp [(C.lab_injective u).eq_iff]
      · simp only [not_exists] at h
        rw [push_eq_zero _ h, Pi.single_eq_of_ne (Ne.symm (h b))]
    have hset : {e ∈ C.chosen S | C.tri.tetrahedronMap t x ∈ C.tri.edgeSet e} =
        ↑((S.filter fun r => C.lab t a ∈ r.2.1.image (C.lab r.1)).image
          fun r => C.tri.edge r.1 r.2) := by
      ext e
      simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_filter]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hp⟩
        rw [edgeSet_edge r] at hp
        obtain ⟨z, hz, hp⟩ := hp
        refine ⟨r, ⟨hr, ?_⟩, rfl⟩
        obtain ⟨c, hc0, he⟩ := exists_smul_of_direction_eq (C.vec_ne_zero t x.2.1)
          (C.vec_ne_zero r.1 z.2.1) hp
        have hy := congrFun (congrArg C.coord he) (C.lab t a)
        have hs := congrArg C.coord he
        rw [C.coord_smul _ _ hc0.le, C.coord_vec _ _ (push_nonneg x.2.1.1)
          (fun k hk => push_eq_zero _ hk), C.coord_vec _ _ (push_nonneg z.2.1.1)
          (fun k hk => push_eq_zero _ hk)] at hs hy
        have hc := congrArg (fun y : Fin 5 → ℝ => ∑ k, y k) hs
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_push, x.2.1.2, z.2.1.2,
          mul_one] at hc
        subst hc
        by_contra hmem
        rw [Pi.smul_apply, one_smul, push_apply (C.lab_injective t), hx, Pi.single_eq_same] at hy
        rw [push, Finset.sum_eq_zero fun b _ => ?_] at hy
        · exact zero_ne_one hy
        · split_ifs with hb
          · exact hz b fun hb' => hmem (Finset.mem_image.2 ⟨b, hb', hb⟩)
          · rfl
      · rintro ⟨r, ⟨hr, hk⟩, rfl⟩
        refine ⟨⟨r, hr, rfl⟩, ?_⟩
        rw [edgeSet_edge r]
        obtain ⟨b, hb, hbk⟩ := Finset.mem_image.1 hk
        refine ⟨⟨Pi.single b 1, single_mem_stdSimplex ℝ b, fun _ h => h.elim⟩,
          fun c hc => Pi.single_eq_of_ne (fun h => hc (by rw [h]; exact hb)) _, ?_⟩
        refine Subtype.ext ?_
        simp only [C.tetrahedronMap_eq, point, direction, hx, hsingle]
        rw [hbk, hvec t a r.1 b hbk.symm]
    rw [hset, Set.ncard_coe_finset]
    refine Eq.trans ?_ (hcard t a)
    refine (Finset.card_image_of_injective _ (f := Quot.lift (C.key sheet)
      fun _ _ h => (hκ.1 _ _ (C.mem_grow_of_edgeStep h)).symm) ?_).symm.trans ?_
    · rintro ⟨p⟩ ⟨q⟩ h
      exact (edge_eq_iff hκ p q).2 h
    · refine congrArg Finset.card (Finset.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩)
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hk
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 he
        exact Finset.mem_image_of_mem (C.key sheet) hr
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hk
        exact Finset.mem_image.2 ⟨C.tri.edge r.1 r.2, Finset.mem_image.2 ⟨r, hr, rfl⟩, rfl⟩

end SphereChart

end SpineCalculus.MoveModels
