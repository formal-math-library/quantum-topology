import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

/-!
# Dart patterns: triangulated surfaces in combinatorial form

A triangulated surface is recorded by its set `D` of darts (the sides of its triangles, each
read counterclockwise around its triangle), the permutation `nx` that sends a dart to the next
dart of the same triangle, and the involution `tw` that sends a dart to the dart it is glued to;
a dart that is glued to nothing is fixed by `tw` and lies on the boundary.

The corner at the tail of a dart is named by that dart.  The map `rot = nx ∘ tw` sends the corner
of an interior dart to the next corner, clockwise, at the same vertex.  A vertex that lies on the
boundary is a finite chain of corners ending with the corner of a boundary dart, and that
boundary dart names the vertex.

This file holds the definitions used in the proof of Muller's theorem on the cluster algebras of
marked surfaces; none of them is a notion of a source.

## Main definitions

* `Surface.DartPattern`: the structure `(nx, tw)`.
* `Surface.DartPattern.Reach`: the chain of corners from a corner to the boundary dart that ends
  its fan.
* `Surface.DartPattern.NoPuncture`: every corner reaches the boundary, so that no vertex lies in
  the interior.
* `Surface.DartPattern.out`, `Surface.DartPattern.dist`: the boundary dart at the end of the fan
  of a corner, and the number of steps to it.
* `Surface.DartPattern.Conn`, `Surface.DartPattern.TwoBdry`: darts in one component; every
  component has two boundary darts.
* `Surface.DartPattern.FlipFacts`: the six darts of the two triangles at an interior dart are
  distinct.
-/

namespace Surface

/-- A triangulated surface in combinatorial form: `nx` is the next dart of the same triangle,
of order three and without fixed points; `tw` is the gluing of the darts, an involution whose
fixed points are the boundary darts. -/
@[ext]
structure DartPattern (D : Type*) where
  /-- The next dart of the same triangle, counterclockwise. -/
  nx : Equiv.Perm D
  /-- The dart glued to a dart; a boundary dart is glued to itself. -/
  tw : D → D
  /-- Triangles have three sides. -/
  nx_cube : ∀ d, nx (nx (nx d)) = d
  /-- No dart is its own successor. -/
  nx_ne : ∀ d, nx d ≠ d
  /-- The gluing is an involution. -/
  tw_tw : ∀ d, tw (tw d) = d

namespace DartPattern

variable {D : Type*} (P : DartPattern D)

/-- The third dart of a triangle is not the first. -/
theorem nx_nx_ne (d : D) : P.nx (P.nx d) ≠ d := fun h =>
  P.nx_ne d (by simpa [P.nx_cube] using (congrArg P.nx h).symm)

/-- The gluing is injective. -/
theorem tw_injective : Function.Injective P.tw := fun a b h => by
  simpa [P.tw_tw] using congrArg P.tw h

/-- The twin of an interior dart is interior. -/
theorem tw_tw_ne {d : D} (h : P.tw d ≠ d) : P.tw (P.tw d) ≠ P.tw d := by
  rw [P.tw_tw]; exact fun h' => h h'.symm

/-- The corner after the corner of `d`, clockwise at the tail of `d`, when `d` is interior;
for a boundary dart this is the first corner at its head. -/
def rot (d : D) : D := P.nx (P.tw d)

/-- The rotation is injective. -/
theorem rot_injective : Function.Injective P.rot := fun _ _ h =>
  P.tw_injective (P.nx.injective h)

/-- The rotation at the twin of a dart leads to the successor of the dart. -/
theorem rot_tw (d : D) : P.rot (P.tw d) = P.nx d := by
  simp [rot, P.tw_tw]

/-- `P.Reach n d b`: the fan of the corner `d` ends, after `n` rotations, at the boundary
dart `b`. -/
inductive Reach : ℕ → D → D → Prop
  | base {b : D} : P.tw b = b → Reach 0 b b
  | step {n : ℕ} {d b : D} : P.tw d ≠ d → Reach n (P.rot d) b → Reach (n + 1) d b

variable {P}

/-- A fan ends at a boundary dart. -/
theorem Reach.bdry {n : ℕ} {d b : D} (h : P.Reach n d b) : P.tw b = b := by
  induction h with
  | base hb => exact hb
  | step _ _ ih => exact ih

/-- A corner at distance zero is a boundary dart. -/
theorem Reach.zero_iff {d b : D} : P.Reach 0 d b ↔ P.tw d = d ∧ b = d := by
  constructor
  · intro h
    cases h with
    | base hb => exact ⟨hb, rfl⟩
  · rintro ⟨h, rfl⟩
    exact Reach.base h

/-- The end of a fan and its length are determined by the corner. -/
theorem Reach.unique {n n' : ℕ} {d b b' : D} (h : P.Reach n d b) (h' : P.Reach n' d b') :
    n = n' ∧ b = b' := by
  induction h generalizing n' b' with
  | base hb =>
    cases h' with
    | base _ => exact ⟨rfl, rfl⟩
    | step hd _ => exact absurd hb hd
  | step hd _ ih =>
    cases h' with
    | base hb => exact absurd hb hd
    | step _ h'' =>
      obtain ⟨h1, h2⟩ := ih h''
      exact ⟨by rw [h1], h2⟩

variable (P)

/-- No vertex lies in the interior: the fan of every corner ends at a boundary dart. -/
def NoPuncture : Prop := ∀ d, ∃ b n, P.Reach n d b

open Classical in
/-- The boundary dart at the end of the fan of the corner `d`: the name of the vertex at the
tail of `d`.  It is `d` itself when the fan does not end. -/
noncomputable def out (d : D) : D :=
  if h : ∃ b n, P.Reach n d b then Classical.choose h else d

open Classical in
/-- The number of rotations from the corner `d` to the end of its fan, and zero when the fan
does not end. -/
noncomputable def dist (d : D) : ℕ :=
  if h : ∃ b n, P.Reach n d b then Classical.choose (Classical.choose_spec h) else 0

variable {P}

/-- The fan of `d` ends at `P.out d` after `P.dist d` steps. -/
theorem NoPuncture.reach (hP : P.NoPuncture) (d : D) : P.Reach (P.dist d) d (P.out d) := by
  have h := hP d
  simp only [out, dist, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- The end of a fan is `P.out`. -/
theorem Reach.out_eq {n : ℕ} {d b : D} (h : P.Reach n d b) : P.out d = b := by
  have h' : ∃ b n, P.Reach n d b := ⟨b, n, h⟩
  have h2 : P.Reach (Classical.choose (Classical.choose_spec h')) d (P.out d) := by
    simp only [out, dif_pos h']
    exact Classical.choose_spec (Classical.choose_spec h')
  exact (h2.unique h).2

/-- The length of a fan is `P.dist`. -/
theorem Reach.dist_eq {n : ℕ} {d b : D} (h : P.Reach n d b) : P.dist d = n := by
  have h' : ∃ b n, P.Reach n d b := ⟨b, n, h⟩
  have h2 : P.Reach (P.dist d) d (Classical.choose h') := by
    simp only [dist, dif_pos h']
    exact Classical.choose_spec (Classical.choose_spec h')
  exact (h2.unique h).1

/-- A boundary dart names its own tail. -/
theorem out_of_bdry {d : D} (h : P.tw d = d) : P.out d = d := (Reach.base h).out_eq

/-- A boundary dart is at distance zero. -/
theorem dist_of_bdry {d : D} (h : P.tw d = d) : P.dist d = 0 := (Reach.base h).dist_eq

/-- The name of a vertex is a boundary dart. -/
theorem NoPuncture.tw_out (hP : P.NoPuncture) (d : D) : P.tw (P.out d) = P.out d :=
  (hP.reach d).bdry

/-- The rotation of an interior corner lies at the same vertex. -/
theorem NoPuncture.out_rot (hP : P.NoPuncture) {d : D} (h : P.tw d ≠ d) :
    P.out (P.rot d) = P.out d :=
  ((Reach.step h (hP.reach (P.rot d))).out_eq).symm

/-- The rotation of an interior corner is one step nearer to the end of the fan. -/
theorem NoPuncture.dist_rot (hP : P.NoPuncture) {d : D} (h : P.tw d ≠ d) :
    P.dist d = P.dist (P.rot d) + 1 :=
  (Reach.step h (hP.reach (P.rot d))).dist_eq

/-- A corner at distance zero is a boundary dart. -/
theorem NoPuncture.dist_eq_zero_iff (hP : P.NoPuncture) {d : D} : P.dist d = 0 ↔ P.tw d = d := by
  constructor
  · intro h
    have h' := hP.reach d
    rw [h] at h'
    exact (Reach.zero_iff.1 h').1
  · exact dist_of_bdry

/-- The twin of an interior dart has its tail at the head of the dart. -/
theorem NoPuncture.out_tw (hP : P.NoPuncture) {d : D} (h : P.tw d ≠ d) :
    P.out (P.tw d) = P.out (P.nx d) := by
  rw [← hP.out_rot (P.tw_tw_ne h), P.rot_tw]

/-- Induction along fans: a property of boundary darts that passes from the rotation of an
interior corner to the corner holds for every corner. -/
theorem NoPuncture.induction (hP : P.NoPuncture) {C : D → Prop}
    (hb : ∀ d, P.tw d = d → C d) (hs : ∀ d, P.tw d ≠ d → C (P.rot d) → C d) (d : D) : C d := by
  obtain ⟨b, n, h⟩ := hP d
  induction h with
  | base hb' => exact hb _ hb'
  | step hd _ ih => exact hs _ hd ih

/-- An interior corner is not fixed by the rotation. -/
theorem NoPuncture.rot_ne (hP : P.NoPuncture) {d : D} (h : P.tw d ≠ d) : P.rot d ≠ d := by
  intro h'
  have := hP.dist_rot h
  rw [h'] at this
  omega

/-- No triangle is glued to itself along its first two sides. -/
theorem NoPuncture.tw_ne_nx (hP : P.NoPuncture) (d : D) : P.tw d ≠ P.nx d := by
  intro h
  have h1 : P.tw (P.nx d) = d := by rw [← h, P.tw_tw]
  have h2 : P.tw (P.nx d) ≠ P.nx d := by rw [h1]; exact (P.nx_ne d).symm
  exact hP.rot_ne h2 (by rw [rot, h1])

/-- No triangle is glued to itself along its first and third sides. -/
theorem NoPuncture.tw_ne_nx_nx (hP : P.NoPuncture) (d : D) : P.tw d ≠ P.nx (P.nx d) := by
  intro h
  have h2 : P.tw d ≠ d := by rw [h]; exact P.nx_nx_ne d
  exact hP.rot_ne h2 (by rw [rot, h, P.nx_cube])

/-- Two corners at the same vertex and at the same distance from the end of the fan are
equal. -/
theorem NoPuncture.eq_of_out_eq_of_dist_eq (hP : P.NoPuncture) :
    ∀ (n : ℕ) (c c' : D), P.dist c = n → P.dist c' = n → P.out c = P.out c' → c = c' := by
  intro n
  induction n with
  | zero =>
    intro c c' h h' ho
    rw [out_of_bdry (hP.dist_eq_zero_iff.1 h), out_of_bdry (hP.dist_eq_zero_iff.1 h')] at ho
    exact ho
  | succ n ih =>
    intro c c' h h' ho
    have hc : P.tw c ≠ c := fun hc => by rw [dist_of_bdry hc] at h; omega
    have hc' : P.tw c' ≠ c' := fun hc' => by rw [dist_of_bdry hc'] at h'; omega
    have h1 := hP.dist_rot hc
    have h1' := hP.dist_rot hc'
    exact P.rot_injective (ih _ _ (by omega) (by omega) (by rw [hP.out_rot hc, hP.out_rot hc', ho]))

/-- After `k` rotations a corner at distance at least `k` is `k` steps nearer to the end of its
fan, at the same vertex. -/
theorem NoPuncture.iterate_rot (hP : P.NoPuncture) (c : D) :
    ∀ k, k ≤ P.dist c → P.dist (P.rot^[k] c) = P.dist c - k ∧ P.out (P.rot^[k] c) = P.out c := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hc : P.tw (P.rot^[k] c) ≠ P.rot^[k] c := fun hc => by
      rw [dist_of_bdry hc] at h1; omega
    rw [Function.iterate_succ_apply']
    exact ⟨by have := hP.dist_rot hc; omega, by rw [hP.out_rot hc, h2]⟩

/-- At most one boundary dart arrives at a vertex. -/
theorem NoPuncture.eq_of_out_nx_eq (hP : P.NoPuncture) {b₁ b₂ : D} (h₁ : P.tw b₁ = b₁)
    (h₂ : P.tw b₂ = b₂) (h : P.out (P.nx b₁) = P.out (P.nx b₂)) : b₁ = b₂ := by
  have key : ∀ b₁ b₂ : D, P.tw b₁ = b₁ → P.tw b₂ = b₂ → P.out (P.nx b₁) = P.out (P.nx b₂) →
      P.dist (P.nx b₁) ≤ P.dist (P.nx b₂) → b₁ = b₂ := by
    intro b₁ b₂ h₁ h₂ h hle
    have e₁ : P.rot b₁ = P.nx b₁ := by rw [rot, h₁]
    have e₂ : P.rot b₂ = P.nx b₂ := by rw [rot, h₂]
    obtain ⟨k, hk⟩ : ∃ k, P.dist (P.nx b₂) = P.dist (P.nx b₁) + k :=
      ⟨_, (Nat.add_sub_cancel' hle).symm⟩
    obtain ⟨d1, d2⟩ := hP.iterate_rot (P.nx b₂) k (by omega)
    have hc : P.rot^[k] (P.nx b₂) = P.nx b₁ :=
      hP.eq_of_out_eq_of_dist_eq _ _ _ (by rw [d1]; omega) rfl (by rw [d2, h])
    cases k with
    | zero =>
      simp only [Function.iterate_zero, id] at hc
      exact (P.nx.injective hc).symm
    | succ k =>
      rw [Function.iterate_succ_apply', ← e₁] at hc
      have hb := P.rot_injective hc
      obtain ⟨d1', _⟩ := hP.iterate_rot (P.nx b₂) k (by omega)
      rw [hb, dist_of_bdry h₁] at d1'
      omega
  rcases le_total (P.dist (P.nx b₁)) (P.dist (P.nx b₂)) with hle | hle
  · exact key b₁ b₂ h₁ h₂ h hle
  · exact (key b₂ b₁ h₂ h₁ h.symm hle).symm

variable (P) in
/-- Two darts lie in the same component of the surface: they are joined by a chain of steps to
the next dart of a triangle and to the twin dart. -/
def Conn (d e : D) : Prop := Relation.EqvGen (fun d e => e = P.nx d ∨ e = P.tw d) d e

theorem conn_refl (d : D) : P.Conn d d := Relation.EqvGen.refl d

theorem Conn.symm {d e : D} (h : P.Conn d e) : P.Conn e d := Relation.EqvGen.symm _ _ h

theorem Conn.trans {d e f : D} (h : P.Conn d e) (h' : P.Conn e f) : P.Conn d f :=
  Relation.EqvGen.trans _ _ _ h h'

/-- A dart and its successor lie in the same component. -/
theorem conn_nx (d : D) : P.Conn d (P.nx d) := Relation.EqvGen.rel _ _ (Or.inl rfl)

/-- A dart and its twin lie in the same component. -/
theorem conn_tw (d : D) : P.Conn d (P.tw d) := Relation.EqvGen.rel _ _ (Or.inr rfl)

/-- A dart and the third dart of its triangle lie in the same component. -/
theorem conn_nx_nx (d : D) : P.Conn d (P.nx (P.nx d)) := (conn_nx d).trans (conn_nx _)

/-- A set of darts that is closed under the successor and the twin is a union of components. -/
theorem Conn.mem_iff {S : Set D} (hnx : ∀ d ∈ S, P.nx d ∈ S) (htw : ∀ d ∈ S, P.tw d ∈ S)
    {d e : D} (h : P.Conn d e) : d ∈ S ↔ e ∈ S := by
  induction h with
  | rel d e h =>
    rcases h with rfl | rfl
    · exact ⟨hnx d, fun h => by simpa [P.nx_cube] using hnx _ (hnx _ h)⟩
    · exact ⟨htw d, fun h => by simpa [P.tw_tw] using htw _ h⟩
  | refl d => exact Iff.rfl
  | symm d e _ ih => exact ih.symm
  | trans d e f _ _ ih ih' => exact ih.trans ih'

/-- If the steps of one pattern stay inside the components of another, then so do its
components. -/
theorem Conn.mono {Q : DartPattern D} (hnx : ∀ d, Q.Conn d (P.nx d))
    (htw : ∀ d, Q.Conn d (P.tw d)) {d e : D} (h : P.Conn d e) : Q.Conn d e := by
  induction h with
  | rel d e h =>
    rcases h with rfl | rfl
    · exact hnx d
    · exact htw d
  | refl d => exact conn_refl d
  | symm d e _ ih => exact ih.symm
  | trans d e f _ _ ih ih' => exact ih.trans ih'

variable (P) in
/-- Every component of the surface has at least two boundary darts. -/
def TwoBdry : Prop :=
  ∀ d, ∃ b b', b ≠ b' ∧ P.tw b = b ∧ P.tw b' = b' ∧ P.Conn d b ∧ P.Conn d b'

/-- The six darts of the two triangles at an interior dart are distinct: the facts used to
evaluate a flip. -/
structure FlipFacts (P : DartPattern D) (x : D) : Prop where
  x_x' : x ≠ P.tw x
  x_a : x ≠ P.nx x
  x_b : x ≠ P.nx (P.nx x)
  x_c : x ≠ P.nx (P.tw x)
  x_d : x ≠ P.nx (P.nx (P.tw x))
  x'_a : P.tw x ≠ P.nx x
  x'_b : P.tw x ≠ P.nx (P.nx x)
  x'_c : P.tw x ≠ P.nx (P.tw x)
  x'_d : P.tw x ≠ P.nx (P.nx (P.tw x))
  a_b : P.nx x ≠ P.nx (P.nx x)
  a_c : P.nx x ≠ P.nx (P.tw x)
  a_d : P.nx x ≠ P.nx (P.nx (P.tw x))
  b_c : P.nx (P.nx x) ≠ P.nx (P.tw x)
  b_d : P.nx (P.nx x) ≠ P.nx (P.nx (P.tw x))
  c_d : P.nx (P.tw x) ≠ P.nx (P.nx (P.tw x))

/-- In a pattern without interior vertices the six darts at an interior dart are distinct. -/
theorem NoPuncture.flipFacts (hP : P.NoPuncture) {x : D} (hx : P.tw x ≠ x) : FlipFacts P x where
  x_x' := fun h => hx h.symm
  x_a := fun h => P.nx_ne x h.symm
  x_b := fun h => P.nx_nx_ne x h.symm
  x_c := fun h => hP.tw_ne_nx_nx x (by
    have := congrArg (fun y => P.nx (P.nx y)) h
    simp only [P.nx_cube] at this
    exact this.symm)
  x_d := fun h => hP.tw_ne_nx x (by
    have := congrArg P.nx h
    simp only [P.nx_cube] at this
    exact this.symm)
  x'_a := hP.tw_ne_nx x
  x'_b := hP.tw_ne_nx_nx x
  x'_c := fun h => P.nx_ne _ h.symm
  x'_d := fun h => P.nx_nx_ne _ h.symm
  a_b := fun h => P.nx_ne _ h.symm
  a_c := fun h => hx (P.nx.injective h).symm
  a_d := fun h => hP.tw_ne_nx_nx x (by
    have := congrArg (fun y => P.nx (P.nx y)) (P.nx.injective h)
    simp only [P.nx_cube] at this
    exact this.symm)
  b_c := fun h => hP.tw_ne_nx x (P.nx.injective h).symm
  b_d := fun h => hx (P.nx.injective (P.nx.injective h)).symm
  c_d := fun h => P.nx_ne _ h.symm

end DartPattern

end Surface
