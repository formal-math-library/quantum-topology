/-
Surfaces glued from triangles by darts are trivalent combinatorial maps.
-/
import Canon.Lemmas.ThreeDIndex.Homology.DartSurface
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# Dart surfaces and combinatorial maps

A `TuraevViro.DartSurface` is a closed oriented surface glued from triangles, given by the corners
of the triangles.  It is the same as a trivalent `CombinatorialMap` with names for its vertices and
faces: the ribbon graph dual to the triangulation.  The half-edge of a corner crosses the side
opposite to the corner, `rot` turns around the triangle and `opp` goes to the glued side.

* `Published3.Links.toTrivalentMap`: the combinatorial map of a dart surface.
* `Published3.Links.tri_eq_iff_sameCycle`, `Published3.Links.vert_eq_iff_sameCycle`: its vertices
  are the triangles and its faces are the vertices of the dart surface.
* `Published3.Links.dartSurfaceEquiv`: the dart surfaces with a given trivalent map are the ways to
  name the vertices and the faces of the map.
-/

open Equiv TuraevViro

namespace Published3.Links

variable {D : Type} {Δ V : Type*}

/-- The combinatorial map of a dart surface with finitely many darts: the ribbon graph dual to its
triangulation. -/
def toTrivalentMap [Fintype D] [DecidableEq D] (K : DartSurface D Δ V) : CombinatorialMap where
  H := D
  rot := K.next
  opp := Function.Involutive.toPerm K.glue K.glue_glue
  opp_opp := K.glue_glue
  opp_ne := K.glue_ne

section

variable [Fintype D] [DecidableEq D] (K : DartSurface D Δ V)

/-- The map of a dart surface is trivalent: three turns lead back to a half-edge and one does
not. -/
theorem toTrivalentMap_trivalent (h : D) :
    (toTrivalentMap K).rot ((toTrivalentMap K).rot ((toTrivalentMap K).rot h)) = h ∧
      (toTrivalentMap K).rot h ≠ h :=
  ⟨K.next_three h, K.next_ne h⟩

/-- A function that one permutation does not change is constant on its cycles. -/
private theorem eq_of_sameCycle {α β : Type*} {f : Perm α} {u : α → β} (hu : ∀ x, u (f x) = u x)
    {x y : α} (h : f.SameCycle x y) : u x = u y := by
  obtain ⟨n, rfl⟩ := h
  have hu' : ∀ x, u (f⁻¹ x) = u x := fun x => by
    rw [← hu (f⁻¹ x)]; exact congrArg u (f.apply_symm_apply x)
  induction n with
  | zero => rfl
  | succ n ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hu, ← ih]
  | pred n ih => rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, hu', ← ih]

/-- The triangles of a dart surface are the vertices of its combinatorial map. -/
theorem tri_eq_iff_sameCycle (a b : D) :
    K.tri a = K.tri b ↔ (toTrivalentMap K).rot.SameCycle a b := by
  refine ⟨fun h => ?_, eq_of_sameCycle K.tri_next⟩
  rcases K.eq_of_tri_eq a b h with rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The vertices of a dart surface are the faces of its combinatorial map: the vertex at a corner
is the face to the left of the half-edge of the next corner. -/
theorem vert_eq_iff_sameCycle (a b : D) :
    K.vert a = K.vert b ↔ (toTrivalentMap K).facePerm.SameCycle (K.next a) (K.next b) := by
  let f : Perm D := (toTrivalentMap K).facePerm
  have hf (s : D) : f s = K.next (K.next (K.glue s)) :=
    K.next.symm_apply_eq.2 (K.next_three (K.glue s)).symm
  constructor
  · intro h
    have key : ∀ x y, Relation.EqvGen (fun x y => y = K.next (K.next (K.glue (K.next (K.next x)))))
        x y → f.SameCycle (K.next x) (K.next y) := fun x y hxy => by
      induction hxy with
      | rel x y hxy =>
        refine Perm.SameCycle.symm ⟨1, ?_⟩
        rw [zpow_one, hf, hxy, K.next_three, K.glue_glue, K.next_three]
      | refl x => exact Perm.SameCycle.refl _ _
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    exact key a b (K.vert_connected a b h)
  · intro h
    have := eq_of_sameCycle (f := f) (u := fun s => K.vert (K.next (K.next s))) (fun s => ?_) h
    · simpa only [K.next_three] using this
    · simp only [hf, K.next_three]
      rw [← K.vert_glue, K.glue_glue]

end

section

variable (Γ : CombinatorialMap) (hΓ : ∀ h, Γ.rot (Γ.rot (Γ.rot h)) = h ∧ Γ.rot h ≠ h)
include hΓ

/-- In a trivalent map a half-edge has only its two successors in its cycle. -/
private theorem eq_of_sameCycle_rot {a b : Γ.H} (h : Γ.rot.SameCycle a b) :
    b = a ∨ b = Γ.rot a ∨ b = Γ.rot (Γ.rot a) := by
  refine cast (eq_of_sameCycle (u := fun x => x = a ∨ x = Γ.rot a ∨ x = Γ.rot (Γ.rot a))
    (fun x => propext ?_) h) (.inl rfl)
  have h3 : Γ.rot x = a ↔ x = Γ.rot (Γ.rot a) := by
    rw [← Γ.rot.injective.eq_iff (a := x), (hΓ a).1]
  rw [h3, Γ.rot.injective.eq_iff, Γ.rot.injective.eq_iff]
  tauto

/-- The next half-edge around a face of a trivalent map. -/
private theorem facePerm_eq (h : Γ.H) : Γ.facePerm h = Γ.rot (Γ.rot (Γ.opp h)) :=
  Γ.rot.symm_apply_eq.2 (hΓ (Γ.opp h)).1.symm

/-- The dart surface of a trivalent combinatorial map whose vertices and faces have names. -/
private def ofNamings (eΔ : Quotient (Perm.SameCycle.setoid Γ.rot) ≃ Δ)
    (eV : Quotient (Perm.SameCycle.setoid Γ.facePerm) ≃ V) : DartSurface Γ.H Δ V where
  next := Γ.rot
  glue := Γ.opp
  tri h := eΔ (Quotient.mk _ h)
  vert h := eV (Quotient.mk _ (Γ.rot h))
  next_three h := (hΓ h).1
  next_ne h := (hΓ h).2
  glue_glue := Γ.opp_opp
  glue_ne := Γ.opp_ne
  tri_next h := congrArg eΔ (Quotient.sound (Perm.SameCycle.symm ⟨1, rfl⟩))
  tri_surjective := eΔ.surjective.comp Quotient.mk_surjective
  eq_of_tri_eq a b h := eq_of_sameCycle_rot Γ hΓ (Quotient.exact (eΔ.injective h))
  vert_glue h := congrArg eV (Quotient.sound ⟨1, by
    rw [zpow_one, facePerm_eq Γ hΓ, (hΓ _).1, Γ.opp_opp]⟩)
  vert_surjective := eV.surjective.comp (Quotient.mk_surjective.comp Γ.rot.surjective)
  vert_connected a b h := by
    have hc : Γ.facePerm.SameCycle (Γ.rot a) (Γ.rot b) := Quotient.exact (eV.injective h)
    let r (x y : Γ.H) : Prop := y = Γ.rot (Γ.rot (Γ.opp (Γ.rot (Γ.rot x))))
    have hu (x : Γ.H) : Quot.mk r (Γ.rot (Γ.rot (Γ.facePerm x))) = Quot.mk r (Γ.rot (Γ.rot x)) :=
      Quot.sound (by simp only [r, facePerm_eq Γ hΓ, (hΓ _).1, Γ.opp_opp])
    have := eq_of_sameCycle (u := fun x => Quot.mk r (Γ.rot (Γ.rot x))) hu hc
    rw [(hΓ a).1, (hΓ b).1] at this
    exact Quot.eqvGen_exact this

end

/-- Dart surfaces with the same turns, gluings, triangles and vertices are equal. -/
private theorem ext_dartSurface {D Δ V : Type*} {K K' : DartSurface D Δ V} (h₁ : K.next = K'.next)
    (h₂ : K.glue = K'.glue) (h₃ : K.tri = K'.tri) (h₄ : K.vert = K'.vert) : K = K' := by
  cases K
  cases K'
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  rfl

/-- **Dart surfaces are trivalent combinatorial maps.**  For a trivalent combinatorial map, the
dart surfaces with its half-edges as darts, its rotation as turn around the triangles and its
involution as gluing are the ways to name its vertices by `Δ` and its faces by `V`. -/
noncomputable def dartSurfaceEquiv (Γ : CombinatorialMap)
    (hΓ : ∀ h, Γ.rot (Γ.rot (Γ.rot h)) = h ∧ Γ.rot h ≠ h) :
    {K : DartSurface Γ.H Δ V // K.next = Γ.rot ∧ K.glue = Γ.opp} ≃
      (Quotient (Perm.SameCycle.setoid Γ.rot) ≃ Δ) ×
        (Quotient (Perm.SameCycle.setoid Γ.facePerm) ≃ V) where
  toFun K :=
    have hrot : (toTrivalentMap K.1).rot = Γ.rot := K.2.1
    have hface : (toTrivalentMap K.1).facePerm = Γ.facePerm := Equiv.ext fun x => by
      show K.1.next.symm (K.1.glue x) = Γ.rot.symm (Γ.opp x)
      rw [K.2.1, K.2.2]
    have htri (a b : Γ.H) : Γ.rot.SameCycle a b ↔ K.1.tri a = K.1.tri b := by
      rw [tri_eq_iff_sameCycle, hrot]
      exact Iff.rfl
    have hvert (a b : Γ.H) : Γ.facePerm.SameCycle a b ↔
        K.1.vert (Γ.rot (Γ.rot a)) = K.1.vert (Γ.rot (Γ.rot b)) := by
      rw [vert_eq_iff_sameCycle, hface, K.2.1, (hΓ a).1, (hΓ b).1]
      exact Iff.rfl
    (Equiv.ofBijective (Quotient.lift K.1.tri fun a b h => (htri a b).1 h)
      ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact Quotient.sound ((htri a b).2 h),
        fun t => (K.1.tri_surjective t).imp' (Quotient.mk _) fun _ h => h⟩,
      Equiv.ofBijective (Quotient.lift (fun a => K.1.vert (Γ.rot (Γ.rot a)))
        fun a b h => (hvert a b).1 h)
      ⟨by rintro ⟨a⟩ ⟨b⟩ h; exact Quotient.sound ((hvert a b).2 h),
        fun v => (K.1.vert_surjective v).imp' (fun a => Quotient.mk _ (Γ.rot a)) fun a h => by
          rw [Quotient.lift_mk, (hΓ a).1, h]⟩)
  invFun e := ⟨ofNamings Γ hΓ e.1 e.2, rfl, rfl⟩
  left_inv K := Subtype.ext (ext_dartSurface K.2.1.symm K.2.2.symm rfl
    (funext fun a => congrArg K.1.vert (hΓ a).1))
  right_inv e := by
    refine Prod.ext (Equiv.ext ?_) (Equiv.ext ?_)
    · rintro ⟨a⟩
      rfl
    · rintro ⟨a⟩
      exact congrArg e.2 (congrArg (Quotient.mk _) (hΓ a).1)

end Published3.Links
