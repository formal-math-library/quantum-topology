/-
Lifted complexes with planes, their chains modulo a subgroup, and jumps of potentials.
-/
import Canon.Lemmas.TorusTheorem.Cut
import Canon.Lemmas.TorusTheorem.Homology.Algebra
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Lifted complexes with planes

An incidence system is what a triangulated universal covering of a 3-manifold with boundary planes
gives: cells with a free action, their signed faces, a sign on the tetrahedra and the plane of a
triangle. A potential on tetrahedra and planes has a jump, a chain of triangles which need not be
finite; the chains that are invariant under a subgroup and finite modulo it are those of the
orbits.

## Main definitions

* `TorusTheorem.Incidence`: an incidence system.
* `TorusTheorem.Incidence.jump`: the jump of a potential.
* `TorusTheorem.Incidence.IsGood`: what the proof uses of it.
* `TorusTheorem.Incidence.dorb`, `TorusTheorem.Incidence.lift`: chains of the orbits.
-/

open Finsupp

namespace TorusTheorem

/-- Cells with a free action of a group, their signed faces and finitely many cofaces, a sign on
the tetrahedra and a plane for each triangle. -/
structure Incidence (G W : Type) [Group G] [MulAction G W] where
  /-- The cells of each dimension. -/
  Cell : ℕ → Type
  /-- The group moves cells. -/
  action : ∀ k, MulAction G (Cell k)
  /-- The signed faces of a cell. -/
  face : ∀ k, Cell (k + 1) → Cell k →₀ ℚ
  /-- The cells of which a cell is a face. -/
  coface : ∀ k, Cell k → Finset (Cell (k + 1))
  /-- The sign of a tetrahedron. -/
  weight : Cell 3 → ℚ
  /-- The plane of a triangle. -/
  plane : Cell 2 → W
  free : ∀ k (g : G) (x : Cell k), (action k).smul g x = x → g = 1
  face_smul : ∀ k (g : G) (x : Cell (k + 1)),
    face k ((action (k + 1)).smul g x) = (face k x).mapDomain ((action k).smul g)
  face_face : ∀ k (x : Cell (k + 2)), linearCombination ℚ (face k) (face (k + 1) x) = 0
  aug_face : ∀ x : Cell 1, linearCombination ℚ (fun _ : Cell 0 => (1 : ℚ)) (face 0 x) = 0
  mem_coface : ∀ k (y : Cell k) (x : Cell (k + 1)), x ∈ coface k y ↔ face k x y ≠ 0
  weight_smul : ∀ (g : G) (q : Cell 3), weight ((action 3).smul g q) = weight q
  plane_smul : ∀ (g : G) (t : Cell 2), plane ((action 2).smul g t) = g • plane t

namespace Incidence

variable {G W : Type} [Group G] [MulAction G W] (C : Incidence G W)

/-- The group acts on the cells of each dimension. -/
instance cellMulAction (k : ℕ) : MulAction G (C.Cell k) :=
  C.action k

/-- The boundary of finite chains. -/
noncomputable def d (k : ℕ) : (C.Cell (k + 1) →₀ ℚ) →ₗ[ℚ] C.Cell k →₀ ℚ :=
  linearCombination ℚ (C.face k)

/-- The boundary of chains which need not be finite. -/
def dhat (k : ℕ) (f : C.Cell (k + 1) → ℚ) (y : C.Cell k) : ℚ :=
  ∑ x ∈ C.coface k y, f x * C.face k x y

/-- The boundary of all tetrahedra with their signs. -/
def rim : C.Cell 2 → ℚ :=
  C.dhat 2 C.weight

/-- The jump of a potential on tetrahedra and planes. -/
def jump (n : C.Cell 3 → ℚ) (P : W → ℚ) (t : C.Cell 2) : ℚ :=
  C.dhat 2 (fun q => C.weight q * n q) t - C.rim t * P (C.plane t)

/-- What the torus theorem uses of the lifted triangulation of a piece: finitely many cells modulo
the group, no loose triangle between more than two tetrahedra, planes constant round the boundary
edges, potentials of all cycles, exactness in the lowest degrees, and no cut modulo nothing. -/
structure IsGood : Prop where
  finite_orbits : ∀ k, ∃ F : Finset (C.Cell k), ∀ x, ∃ g : G, ∃ r ∈ F, g • r = x
  weight_ne_zero : ∀ q, C.weight q ≠ 0
  pair : ∀ t, ∀ q ∈ C.coface 2 t, ∀ q' ∈ C.coface 2 t, q ≠ q' →
    C.rim t = 0 ∧ ∀ x ∈ C.coface 2 t, x = q ∨ x = q'
  plane_cycle : ∀ P : W → ℚ, C.dhat 1 (fun t => C.rim t * P (C.plane t)) = 0
  connected : ∀ n P, C.jump n P = 0 → ∃ k, (∀ q, n q = k) ∧ ∀ w, P w = k
  exists_potential : ∀ z, C.dhat 1 z = 0 → ∃ n P, C.jump n P = z
  exact_zero : ∀ f, linearCombination ℚ (fun _ : C.Cell 0 => (1 : ℚ)) f = 0 → ∃ u, C.d 0 u = f
  exact_one : ∀ f, C.d 0 f = 0 → ∃ u, C.d 1 u = f
  trivial_cut : ∀ Z : Set W, IsCut (⊥ : Subgroup G) Z → Z = ∅ ∨ Z = Set.univ
  nonempty_plane : Nonempty W
  nonempty_cell : Nonempty (C.Cell 0)

variable {C}

/-- Translations commute with the boundary. -/
theorem d_smul (k : ℕ) (g : G) (f : C.Cell (k + 1) →₀ ℚ) :
    C.d k (push (g • ·) f) = push (g • ·) (C.d k f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp only [map_add, h, h']
  | single x c =>
    simp only [d, Finsupp.lmapDomain_apply, mapDomain_single, linearCombination_single,
      mapDomain_smul]
    exact congrArg (c • ·) (C.face_smul k g x)

/-- The boundary of a boundary is zero. -/
theorem d_d (k : ℕ) (f : C.Cell (k + 2) →₀ ℚ) : C.d k (C.d (k + 1) f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [h, h']
  | single x c => simp [d, C.face_face k x]

/-- The total of the coefficients of a boundary of edges is zero. -/
theorem aug_d (f : C.Cell 1 →₀ ℚ) :
    linearCombination ℚ (fun _ : C.Cell 0 => (1 : ℚ)) (C.d 0 f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp [map_add, h, h']
  | single x c => simp [d, C.aug_face x]

/-- A cell is a coface of a translate exactly when its translate back is one of the cell. -/
theorem face_smul_apply (k : ℕ) (g : G) (x : C.Cell (k + 1)) (y : C.Cell k) :
    C.face k (g • x) (g • y) = C.face k x y := by
  rw [show C.face k (g • x) = (C.face k x).mapDomain (g • ·) from C.face_smul k g x]
  exact mapDomain_apply (MulAction.injective g) (C.face k x) y

/-- The cofaces of a translate are the translates of the cofaces. -/
theorem smul_mem_coface {k : ℕ} {g : G} {x : C.Cell (k + 1)} {y : C.Cell k} :
    g • x ∈ C.coface k (g • y) ↔ x ∈ C.coface k y := by
  rw [C.mem_coface, C.mem_coface, face_smul_apply]

/-- The boundary of a translated chain is the translated boundary. -/
theorem dhat_smul (k : ℕ) (g : G) (f : C.Cell (k + 1) → ℚ) (y : C.Cell k) :
    C.dhat k (fun x => f (g⁻¹ • x)) y = C.dhat k f (g⁻¹ • y) := by
  refine Finset.sum_nbij' (g⁻¹ • ·) (g • ·) ?_ ?_ ?_ ?_ ?_ <;> intro x hx
  · exact smul_mem_coface.2 hx
  · have h := (smul_mem_coface (g := g)).2 hx
    rwa [smul_inv_smul] at h
  · exact smul_inv_smul g x
  · exact inv_smul_smul g x
  · rw [face_smul_apply]

/-- Translations keep the rim. -/
theorem rim_smul (g : G) (t : C.Cell 2) : C.rim (g • t) = C.rim t := by
  have h := dhat_smul 2 g⁻¹ C.weight t
  rw [inv_inv] at h
  rw [rim, ← h]
  exact congrArg (C.dhat 2 · t) (funext fun q => C.weight_smul _ q)

/-- The jump of a translated potential is the translated jump. -/
theorem jump_smul (g : G) (n : C.Cell 3 → ℚ) (P : W → ℚ) (t : C.Cell 2) :
    C.jump (fun q => n (g⁻¹ • q)) (fun w => P (g⁻¹ • w)) t = C.jump n P (g⁻¹ • t) := by
  simp only [jump, show g⁻¹ • C.plane t = C.plane (g⁻¹ • t) from (C.plane_smul _ _).symm,
    rim_smul]
  rw [← dhat_smul 2 g (fun q => C.weight q * n q) t]
  refine congrArg (C.dhat 2 · t - _) (funext fun q => ?_)
  rw [show C.weight (g⁻¹ • q) = C.weight q from C.weight_smul _ q]

/-- The jump is linear in the potential. -/
theorem jump_linear (a b : ℚ) (n n' : C.Cell 3 → ℚ) (P P' : W → ℚ) :
    C.jump (fun q => a * n q + b * n' q) (fun w => a * P w + b * P' w) =
      fun t => a * C.jump n P t + b * C.jump n' P' t := by
  funext t
  simp only [jump, dhat]
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_add_sub_comm,
    ← Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun q _ => by ring
  · ring

/-- A constant potential does not jump. -/
theorem jump_const (k : ℚ) : C.jump (fun _ => k) (fun _ => k) = 0 := by
  funext t
  simp only [jump, rim, dhat, Pi.zero_apply]
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun q _ => by ring

variable (C)

/-- The orbits of a subgroup on cells. -/
abbrev Orb (H : Subgroup G) (k : ℕ) : Type :=
  Quotient (MulAction.orbitRel H (C.Cell k))

/-- The orbit of a cell. -/
def cls (H : Subgroup G) {k : ℕ} (x : C.Cell k) : C.Orb H k :=
  Quotient.mk _ x

variable {C} {H : Subgroup G}

/-- Two cells have one orbit exactly when an element of the subgroup moves one to the other. -/
theorem cls_eq_iff {k : ℕ} {x y : C.Cell k} : C.cls H x = C.cls H y ↔ ∃ h ∈ H, h • x = y := by
  rw [cls, cls, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨⟨h, hh⟩, e⟩ => ⟨h⁻¹, H.inv_mem hh, ?_⟩, fun ⟨h, hh, e⟩ => ⟨⟨h⁻¹, H.inv_mem hh⟩, ?_⟩⟩
  · exact inv_smul_eq_iff.2 e.symm
  · exact inv_smul_eq_iff.2 e.symm

/-- An element of the subgroup keeps the orbit. -/
theorem cls_smul {k : ℕ} {h : G} (hh : h ∈ H) (x : C.Cell k) : C.cls H (h • x) = C.cls H x :=
  (cls_eq_iff.2 ⟨h, hh, rfl⟩).symm

/-- Every orbit is that of a cell. -/
theorem cls_surjective {k : ℕ} : Function.Surjective (C.cls H (k := k)) :=
  Quotient.mk_surjective

/-- Every chain of orbits is the image of one of cells. -/
theorem push_cls_surjective {k : ℕ} : Function.Surjective (push (C.cls H (k := k))) := by
  intro c
  refine ⟨push Quotient.out c, ?_⟩
  simp only [Finsupp.lmapDomain_apply, ← mapDomain_comp]
  rw [show C.cls H ∘ Quotient.out = id from funext Quotient.out_eq, mapDomain_id]

/-- An element of the subgroup does not change the image of a chain. -/
theorem push_cls_push_smul {k : ℕ} {h : G} (hh : h ∈ H) (f : C.Cell k →₀ ℚ) :
    push (C.cls H) (push (h • ·) f) = push (C.cls H) f := by
  simp only [Finsupp.lmapDomain_apply, ← mapDomain_comp]
  exact congrArg (mapDomain · f) (funext fun x => cls_smul hh x)

variable (C) (H) in
/-- The element of the subgroup that moves the representative of the orbit to the cell. -/
noncomputable def shift {k : ℕ} (x : C.Cell k) : G :=
  (cls_eq_iff.1 (Quotient.out_eq (C.cls H x))).choose

/-- The shift lies in the subgroup and moves the representative to the cell. -/
theorem shift_spec {k : ℕ} (x : C.Cell k) :
    C.shift H x ∈ H ∧ C.shift H x • Quotient.out (C.cls H x) = x :=
  (cls_eq_iff.1 (Quotient.out_eq (C.cls H x))).choose_spec

/-- A translate by the subgroup has the translated shift. -/
theorem shift_smul {k : ℕ} {h : G} (hh : h ∈ H) (x : C.Cell k) :
    C.shift H (h • x) = h * C.shift H x := by
  have h1 := (shift_spec (H := H) (h • x)).2
  rw [cls_smul hh] at h1
  have h2 : (h * C.shift H x) • Quotient.out (C.cls H x) = h • x := by
    rw [mul_smul, (shift_spec x).2]
  have key : (h * C.shift H x)⁻¹ * C.shift H (h • x) = 1 := by
    refine C.free k _ (Quotient.out (C.cls H x)) ?_
    show ((h * C.shift H x)⁻¹ * C.shift H (h • x)) • Quotient.out (C.cls H x) =
      Quotient.out (C.cls H x)
    rw [mul_smul, h1, inv_smul_eq_iff, h2]
  exact (inv_mul_eq_one.1 key).symm

variable (C) (H) in
/-- The boundary of the chains of orbits. -/
noncomputable def dorb (k : ℕ) : (C.Orb H (k + 1) →₀ ℚ) →ₗ[ℚ] C.Orb H k →₀ ℚ :=
  linearCombination ℚ fun o => push (C.cls H) (C.face k o.out)

/-- The map to the orbits commutes with the boundary. -/
theorem push_d (k : ℕ) (f : C.Cell (k + 1) →₀ ℚ) :
    push (C.cls H) (C.d k f) = C.dorb H k (push (C.cls H) f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' h h' => simp only [map_add, h, h']
  | single x c =>
    simp only [Finsupp.lmapDomain_apply, d, dorb, mapDomain_single, linearCombination_single,
      mapDomain_smul]
    obtain ⟨hh, hx⟩ := shift_spec (H := H) x
    conv_lhs => rw [← hx, show C.face k (C.shift H x • Quotient.out (C.cls H x)) =
      (C.face k (Quotient.out (C.cls H x))).mapDomain (C.shift H x • ·) from C.face_smul k _ _]
    exact congrArg (c • ·) (push_cls_push_smul hh _)

variable (C) (H) in
/-- The chain, invariant under the subgroup, of a chain of orbits. -/
def lift {k : ℕ} (c : C.Orb H k →₀ ℚ) (x : C.Cell k) : ℚ :=
  c (C.cls H x)

/-- A chain of orbits is told by its invariant chain. -/
theorem lift_injective {k : ℕ} : Function.Injective (C.lift H (k := k)) := fun c c' h =>
  Finsupp.ext fun o => by
    obtain ⟨x, rfl⟩ := cls_surjective o
    exact congrFun h x

/-- **The boundary of an invariant chain is that of the chain of orbits.** -/
theorem dhat_lift (k : ℕ) (c : C.Orb H (k + 1) →₀ ℚ) :
    C.dhat k (C.lift H c) = C.lift H (C.dorb H k c) := by
  classical
  obtain ⟨f, rfl⟩ := push_cls_surjective c
  rw [← push_d]
  induction f using Finsupp.induction_linear with
  | zero => funext y; simp [dhat, lift]
  | add f f' hf hf' =>
    funext y
    have e := congrArg₂ (· + ·) (congrFun hf y) (congrFun hf' y)
    simpa [dhat, lift, add_mul, Finset.sum_add_distrib, mapDomain_add] using e
  | single x a =>
    funext y
    simp only [dhat, lift, Finsupp.lmapDomain_apply, d, mapDomain_single, linearCombination_single,
      mapDomain_smul, Finsupp.smul_apply, smul_eq_mul, single_apply]
    rw [mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.mul_sum]
    simp only [single_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij'
      (fun x' hx' => (cls_eq_iff.1 (Finset.mem_filter.1 hx').2).choose⁻¹ • y)
      (fun y' hy' => (cls_eq_iff.1 (Finset.mem_filter.1 hy').2).choose • x) ?_ ?_ ?_ ?_ ?_
    · intro x' hx'
      obtain ⟨hh, he⟩ := (cls_eq_iff.1 (Finset.mem_filter.1 hx').2).choose_spec
      refine Finset.mem_filter.2 ⟨?_, cls_smul (H.inv_mem hh) y⟩
      have h := (C.mem_coface k y x').1 (Finset.mem_filter.1 hx').1
      rw [Finsupp.mem_support_iff]
      rwa [← face_smul_apply k (cls_eq_iff.1 (Finset.mem_filter.1 hx').2).choose, he, smul_inv_smul]
    · intro y' hy'
      obtain ⟨hh, he⟩ := (cls_eq_iff.1 (Finset.mem_filter.1 hy').2).choose_spec
      refine Finset.mem_filter.2 ⟨?_, (cls_smul hh x).symm⟩
      rw [C.mem_coface]
      generalize hg : (cls_eq_iff.1 (Finset.mem_filter.1 hy').2).choose = g at hh he ⊢
      rw [← he, face_smul_apply]
      exact Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hy').1
    · intro x' hx'
      generalize_proofs p1 p2
      obtain ⟨-, he⟩ := p1.choose_spec
      obtain ⟨-, he'⟩ := p2.choose_spec
      have : p2.choose * p1.choose⁻¹ = 1 := C.free k _ y (by
        show (p2.choose * p1.choose⁻¹) • y = y
        rw [mul_smul, he'])
      rw [mul_inv_eq_one.1 this]
      exact he
    · intro y' hy'
      generalize_proofs p1 p2
      obtain ⟨-, he⟩ := p1.choose_spec
      obtain ⟨-, he'⟩ := p2.choose_spec
      have : p1.choose = p2.choose := inv_mul_eq_one.1 (C.free (k + 1) _ x (by
        show (p1.choose⁻¹ * p2.choose) • x = x
        rw [mul_smul, inv_smul_eq_iff]
        exact he'))
      rw [← this, inv_smul_eq_iff]
      exact he.symm
    · intro x' hx'
      generalize_proofs p1
      obtain ⟨-, he⟩ := p1.choose_spec
      rw [← face_smul_apply k p1.choose x, he, smul_inv_smul]

/-- A function invariant under the subgroup whose support lies in finitely many orbits is the
invariant chain of a chain of orbits. -/
theorem exists_lift_eq {k : ℕ} {z : C.Cell k → ℚ} (hinv : ∀ h ∈ H, ∀ x, z (h • x) = z x)
    (F : Finset (C.Cell k)) (hF : ∀ x, z x ≠ 0 → ∃ h ∈ H, ∃ r ∈ F, h • r = x) :
    ∃ c, C.lift H c = z := by
  classical
  have hout : ∀ x, z (Quotient.out (C.cls H x)) = z x := fun x => by
    obtain ⟨hh, hx⟩ := shift_spec (H := H) x
    conv_rhs => rw [← hx, hinv _ hh]
  refine ⟨Finsupp.onFinset (F.image (C.cls H)) (fun o => z o.out) fun o ho => ?_,
    funext fun x => hout x⟩
  obtain ⟨x, rfl⟩ := cls_surjective o
  rw [hout] at ho
  obtain ⟨h, hh, r, hr, rfl⟩ := hF x ho
  exact Finset.mem_image.2 ⟨r, hr, (cls_smul hh r).symm⟩

end Incidence

end TorusTheorem
