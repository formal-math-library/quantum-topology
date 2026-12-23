/-
Tests for nodal curves with marked points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Basic.NodalCurve
import Canon.Models.RiemannSphereOnePoint

/-!
# Tests for nodal curves

* In the curve itself the two branches of a node are one point, and nothing else is glued
  (`mk_eq_mk_iff`).  So a point has at most two preimages, and no two of the marked points, which
  are smooth points, are the same (`mk_eq_mk_mark_iff`).
* The stable curves are the nodal curves that are connected, of the right genus and stable
  (`exists_toNodalCurve_eq_iff`).
* Examples are two lines in the plane (`twoLines`), which are one connected curve with two
  components (`connectedSpace_twoLines`), and a nodal cubic (`nodalCubic`), which has genus `1` and
  without marked points is no stable curve (`nodalCubic_spec`).
-/

noncomputable section

namespace Supplements.NodalCurveTest

open Function OnePoint Set StableMappingClass.Moduli
open scoped Manifold Canon.Models.RiemannSphereOnePoint

variable {g n : ℕ}

/-- **Ordinary double points.**  Two points of the normalisation are the same point of the curve
only when they are the two branches of a node. -/
theorem mk_eq_mk_iff (C : NodalCurve n) (x y : C.carrier) :
    (Quot.mk _ x : C.Glued) = Quot.mk _ y ↔ x = y ∨ ∃ k, C.node k = (x, y) ∨ C.node k = (y, x) := by
  have hb (p q : Fin C.nodes × Bool) (h : C.branch p = C.branch q) : p = q := C.injective_branch h
  constructor
  · intro h
    replace h := Quot.eqvGen_exact h
    induction h with
    | rel x y h => exact .inr (h.imp fun _ => .inl)
    | refl x => exact .inl rfl
    | symm x y _ ih => exact ih.imp Eq.symm fun ⟨k, hk⟩ => ⟨k, hk.symm⟩
    | trans x y z _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨k, hk⟩
      · exact ih2
      rcases ih2 with rfl | ⟨l, hl⟩
      · exact .inr ⟨k, hk⟩
      left
      have hk' : ∃ b, C.branch (k, b) = y ∧ C.branch (k, !b) = x := by
        rcases hk with hk | hk
        · exact ⟨true, by simp [NodalCurve.branch, hk], by simp [NodalCurve.branch, hk]⟩
        · exact ⟨false, by simp [NodalCurve.branch, hk], by simp [NodalCurve.branch, hk]⟩
      have hl' : ∃ b, C.branch (l, b) = y ∧ C.branch (l, !b) = z := by
        rcases hl with hl | hl
        · exact ⟨false, by simp [NodalCurve.branch, hl], by simp [NodalCurve.branch, hl]⟩
        · exact ⟨true, by simp [NodalCurve.branch, hl], by simp [NodalCurve.branch, hl]⟩
      obtain ⟨b, hy, rfl⟩ := hk'
      obtain ⟨c, hy', rfl⟩ := hl'
      cases hb _ _ (hy.trans hy'.symm)
      rfl
  · rintro (rfl | ⟨k, h | h⟩)
    · rfl
    · exact Quot.sound ⟨k, h⟩
    · exact (Quot.sound ⟨k, h⟩).symm

/-- **No triple points.**  Three lines through one point of the plane are no nodal curve: a point of
a nodal curve has at most two preimages in the normalisation. -/
theorem not_exists_triplePoint (C : NodalCurve n) : ¬ ∃ x y z : C.carrier, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (Quot.mk _ x : C.Glued) = Quot.mk _ y ∧ (Quot.mk _ x : C.Glued) = Quot.mk _ z := by
  rintro ⟨x, y, z, hxy, hxz, hyz, h1, h2⟩
  obtain ⟨k, hk⟩ := ((mk_eq_mk_iff C x y).1 h1).resolve_left hxy
  obtain ⟨l, hl⟩ := ((mk_eq_mk_iff C x z).1 h2).resolve_left hxz
  obtain ⟨b, hx, hy⟩ : ∃ b, C.branch (k, b) = x ∧ C.branch (k, !b) = y := by
    rcases hk with hk | hk
    · exact ⟨false, by simp [NodalCurve.branch, hk], by simp [NodalCurve.branch, hk]⟩
    · exact ⟨true, by simp [NodalCurve.branch, hk], by simp [NodalCurve.branch, hk]⟩
  obtain ⟨c, hx', hz⟩ : ∃ c, C.branch (l, c) = x ∧ C.branch (l, !c) = z := by
    rcases hl with hl | hl
    · exact ⟨false, by simp [NodalCurve.branch, hl], by simp [NodalCurve.branch, hl]⟩
    · exact ⟨true, by simp [NodalCurve.branch, hl], by simp [NodalCurve.branch, hl]⟩
  cases C.injective_branch (hx.trans hx'.symm : C.branch (k, b) = C.branch (l, c))
  exact hyz (hy.symm.trans hz)

/-- **Marked points are smooth points** of the curve: no other point of the normalisation is glued
to them.  So different marked points are different points of the curve. -/
theorem mk_eq_mk_mark_iff (C : NodalCurve n) (x : C.carrier) (i : Fin n) :
    (Quot.mk _ x : C.Glued) = Quot.mk _ (C.mark i) ↔ x = C.mark i := by
  rw [mk_eq_mk_iff, or_iff_left]
  rintro ⟨k, h | h⟩
  · exact C.mark_ne_branch i (k, true) (by simp [h])
  · exact C.mark_ne_branch i (k, false) (by simp [h])

/-- **The number of points.**  The marked points are `n` points of the curve, off the nodes. -/
theorem ncard_range_mk_mark (C : NodalCurve n) :
    (range fun i => (Quot.mk _ (C.mark i) : C.Glued)).ncard = n := by
  rw [← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  exact fun i j h => C.injective_mark ((mk_eq_mk_mark_iff C _ j).1 h)

/-- **Compactness.**  The curve is compact, and so it has no punctures. -/
theorem compactSpace_glued (C : NodalCurve n) : CompactSpace C.Glued :=
  inferInstance

/-- **The stable curves** of genus `g` are the nodal curves that are connected, of arithmetic genus
`g` and stable: each component of genus `0` has three special points, each of genus `1` has one. -/
theorem exists_toNodalCurve_eq_iff (C : NodalCurve n) :
    (∃ D : StableNodalCurve g n, toNodalCurve D = C) ↔ ConnectedSpace C.Glued ∧
      (∑ᶠ K : ConnectedComponents C.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
          g + Nat.card (ConnectedComponents C.carrier) ∧
      ∀ x : C.carrier, Surface.genus (connectedComponent x) ≤ 1 →
        3 - 2 * Surface.genus (connectedComponent x) ≤
          Nat.card {i // C.mark i ∈ connectedComponent x} +
            Nat.card {p // C.branch p ∈ connectedComponent x} := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.connected, D.genus_eq, D.stable⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨{ carrier := C.carrier
             nodes := C.nodes
             node := C.node
             mark := C.mark
             injective_branch := C.injective_branch
             injective_mark := C.injective_mark
             mark_ne_branch := C.mark_ne_branch
             connected := h1
             genus_eq := h2
             stable := h3 }, rfl⟩

/-! ### Examples -/

/-- Two lines in the plane: two spheres that meet in one point. -/
def twoLines : NodalCurve 0 where
  carrier := OnePoint ℂ ⊕ OnePoint ℂ
  nodes := 1
  node _ := (.inl ∞, .inr ∞)
  mark := Fin.elim0
  injective_branch := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    cases Subsingleton.elim i j
    cases b <;> cases c <;> simp_all
  injective_mark i := i.elim0
  mark_ne_branch i := i.elim0

/-- A nodal cubic in the plane: the sphere with the points `0` and `∞` glued. -/
def nodalCubic : NodalCurve 0 where
  carrier := OnePoint ℂ
  nodes := 1
  node _ := (((0 : ℂ) : OnePoint ℂ), ∞)
  mark := Fin.elim0
  injective_branch := Canon.Models.RiemannSphereOnePoint.nodal_injective_branch
  injective_mark i := i.elim0
  mark_ne_branch i := i.elim0

/-- The two lines are one connected curve, though its normalisation has two components. -/
theorem connectedSpace_twoLines :
    ConnectedSpace twoLines.Glued ∧ ¬ ConnectedSpace twoLines.carrier := by
  have hq : Continuous (Quot.mk _ : twoLines.carrier → twoLines.Glued) := continuous_quot_mk
  have hl : Continuous (Sum.inl : OnePoint ℂ → twoLines.carrier) := continuous_inl
  have hr : Continuous (Sum.inr : OnePoint ℂ → twoLines.carrier) := continuous_inr
  constructor
  · refine connectedSpace_iff_univ.2 ?_
    rw [← eq_univ_of_forall (s := range _ ∪ range _) fun q => Quot.inductionOn q fun a =>
      a.casesOn (fun x => .inl ⟨x, rfl⟩) fun x => .inr ⟨x, rfl⟩]
    exact (isConnected_range (hq.comp hl)).union
      ⟨Quot.mk _ (.inl ∞), ⟨∞, rfl⟩, ∞, (Quot.sound ⟨(0 : Fin 1), rfl⟩).symm⟩
      (isConnected_range (hq.comp hr))
  · intro h
    have h1 : IsClopen (range (Sum.inl : OnePoint ℂ → twoLines.carrier)) := isClopen_range_inl
    have h2 := IsClopen.eq_univ (α := twoLines.carrier) h1 ⟨_, ∞, rfl⟩
    obtain ⟨x, hx⟩ := (h2.symm ▸ mem_univ _ : (.inr ∞ : twoLines.carrier) ∈ range Sum.inl)
    cases hx

/-- The nodal cubic is connected and has arithmetic genus `1`.  Without marked points it is no stable
curve. -/
theorem nodalCubic_spec : ConnectedSpace nodalCubic.Glued ∧
    (∑ᶠ K : ConnectedComponents nodalCubic.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + nodalCubic.nodes + 1 =
        1 + Nat.card (ConnectedComponents nodalCubic.carrier) ∧
    ∀ (g : ℕ) (D : StableNodalCurve g 0), toNodalCurve D ≠ nodalCubic := by
  refine ⟨Canon.Models.RiemannSphereOnePoint.connectedSpace_quot _,
    Canon.Models.RiemannSphereOnePoint.nodal_genus_eq, fun g D h => ?_⟩
  have h1 := ((exists_toNodalCurve_eq_iff (g := g) nodalCubic).1 ⟨D, h⟩).2.2 (∞ : OnePoint ℂ)
  have h2 : Surface.genus (connectedComponent (∞ : OnePoint ℂ)) = 0 := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Canon.Models.RiemannSphereOnePoint.genus_eq_zero_of_homeomorph (Homeomorph.Set.univ _)
  have h3 := Finite.card_subtype_le fun p : Fin nodalCubic.nodes × Bool =>
    nodalCubic.branch p ∈ connectedComponent (∞ : OnePoint ℂ)
  have h4 : Nat.card (Fin nodalCubic.nodes × Bool) = 2 := by simp [nodalCubic]
  have h5 : Nat.card {i // nodalCubic.mark i ∈ connectedComponent (∞ : OnePoint ℂ)} = 0 :=
    Nat.card_of_isEmpty
  have h6 (G M B : ℕ) (hG : G = 0) (hM : M = 0) (hB : B ≤ 2) :
      ¬ (G ≤ 1 → 3 - 2 * G ≤ M + B) := by omega
  exact h6 _ _ _ h2 h5 (h3.trans_eq h4) h1

end Supplements.NodalCurveTest

end
