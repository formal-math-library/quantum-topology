import Canon.BarNatan.ArcDiagram
import Canon.Lemmas.BarNatan.PlanarGenus
import Canon.Other.Proofs.Lemmas.Knot.Tangle.HoleGluing

/-!
# Curves through the holes of an arc diagram

Pieces placed into the holes of an arc diagram are joined to its arcs along the boundaries of the
holes. The proofs of the library follow the curves so formed with `Canon.ArcCode.pathPartner` and
`Canon.ArcCode.loops`; the official composition of wiring diagrams, `BarNatan.ArcDiagram.subst`,
follows them with `BarNatan.through` and `BarNatan.ArcDiagram.SubstLoop`. Both give the same
pairing of the remaining points, and their closed curves correspond. The pieces are arbitrary
pairings, so this covers arc diagrams and tangle diagrams in the holes, planar or not.
-/

namespace Published3.Links.HoleGluing

open Canon.ArcCode BarNatan BarNatan.ArcDiagram Function

universe u v

section Points

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {A : Fin d → Type u} {κ : Fin d → Type v}
  {ls : ∀ i, κ i → ℕ}

/-- The points of a piece, those inside and those on its boundary, as the marked points of a wiring
diagram, `φ` naming the points inside. -/
def piecePoint {A : Type u} {κ : Type v} {ls : κ → ℕ} (m : ℕ) (φ : A ≃ Σ j, Fin (ls j)) :
    A ⊕ Fin m ≃ ArcEnd κ ls m :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _) φ)

/-- The points of an arc diagram and of the pieces in its holes, as places of the official
composition. -/
def placeEquiv (ks : Fin d → ℕ) (k : ℕ) (φ : ∀ i, A i ≃ Σ j, Fin (ls i j)) :
    GluePlace ks k A ≃ SubstEnd (Fin d) ks k κ ls :=
  (Equiv.sumComm _ _).trans
    (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.sigmaCongrRight fun i => piecePoint (ks i) (φ i)))

/-- The points that remain after gluing, as marked points of the official composition. -/
def remainingEquiv (k : ℕ) (φ : ∀ i, A i ≃ Σ j, Fin (ls i j)) :
    Remaining k A ≃ ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaAssoc fun i j => Fin (ls i j)).symm))

variable (φ : ∀ i, A i ≃ Σ j, Fin (ls i j))

/-- Remaining points have the same place among all points. -/
theorem substIncl_remainingEquiv (x : Remaining k A) :
    substIncl (remainingEquiv k φ x) = placeEquiv ks k φ (remainingIncl ks x) := by
  rcases x with ⟨i, a⟩ | o <;> rfl

/-- Crossing the boundary of a hole is the same step. -/
theorem substSeam_placeEquiv (x : GluePlace ks k A) :
    substSeam (placeEquiv ks k φ x) = placeEquiv ks k φ (glueSwap x) := by
  rcases x with ⟨i, a | j⟩ | ⟨i, j⟩ | o <;> rfl

end Points

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {A : Fin d → Type u} {κ : Fin d → Type v}
  {ls : ∀ i, κ i → ℕ} {φ : ∀ i, A i ≃ Σ j, Fin (ls i j)}
  {D : Canon.ArcCode ks k} {e : ∀ i, Equiv.Perm (A i ⊕ Fin (ks i))}
  {D' : ArcDiagram (Fin d) ks k} {E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)}
  (hD : ∀ x, D'.pair x.swap = (D.arc x).swap)
  (hE : ∀ i x, (E i).pair (piecePoint (ks i) (φ i) x) = piecePoint (ks i) (φ i) (e i x))
include hD hE

/-- Following an arc of the diagram or of a piece is the same step. -/
theorem substArc_placeEquiv (x : GluePlace ks k A) :
    substArc D' E (placeEquiv ks k φ x) = placeEquiv ks k φ (D.glueArc e x) := by
  rcases x with ⟨i, x⟩ | x
  · exact congrArg (fun y => (Sum.inr ⟨i, y⟩ : SubstEnd (Fin d) ks k κ ls)) (hE i x)
  · exact congrArg Sum.inl (hD x)

/-- Two points lie on one curve in the one description exactly when they do in the other. -/
theorem curveSetoid_placeEquiv_iff (x y : GluePlace ks k A) :
    curveSetoid (substArc_involutive D' E) substSeam_involutive (placeEquiv ks k φ x)
      (placeEquiv ks k φ y) ↔ D.glueSetoid e x y := by
  have harc := substArc_placeEquiv hD hE
  have hseam := substSeam_placeEquiv (ks := ks) (k := k) φ
  refine (curveSetoid_iff_eqvGen _ _ _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · suffices ∀ z w, Relation.EqvGen (fun u v => v = substArc D' E u ∨ v = substSeam u) z w →
        D.glueSetoid e ((placeEquiv ks k φ).symm z) ((placeEquiv ks k φ).symm w) by
      simpa using this _ _ h
    intro z w h
    induction h with
    | rel z w h =>
      obtain ⟨x, rfl⟩ := (placeEquiv ks k φ).surjective z
      rcases h with rfl | rfl
      · rw [harc, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact .rel _ _ (.inl rfl)
      · rw [hseam, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact .rel _ _ (.inr rfl)
    | refl z => exact .refl _
    | symm z w _ ih => exact .symm _ _ ih
    | trans z w u _ _ ih ih' => exact .trans _ _ _ ih ih'
  · induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      · exact .rel _ _ (.inl (harc x).symm)
      · exact .rel _ _ (.inr (hseam x).symm)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- The points of a closed curve of the official composition are a loop through the holes. -/
theorem curvePoints_mem_loops (he : ∀ i x, e i (e i x) = x) (c : SubstLoop D' E) :
    (open Classical in Finset.univ.filter fun x => Quotient.mk _ (placeEquiv ks k φ x) = c.1) ∈
      D.loops e := by
  classical
  obtain ⟨c, hc⟩ := c
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  obtain ⟨x, rfl⟩ := (placeEquiv ks k φ).surjective z
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x, Finset.mem_univ _, Finset.ext fun y => ?_⟩,
    fun a ha => hc _ (Finset.mem_filter.1 ha).2 ?_⟩
  · rw [D.mem_glueClass_iff he, ← curveSetoid_placeEquiv_iff hD hE, Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, Quotient.sound ((curveSetoid _ _).symm h)⟩,
      fun h => (curveSetoid _ _).symm (Quotient.exact h.2)⟩
  · rw [← substIncl_remainingEquiv, substSeam_substIncl]

/-- **The closed curves.** The curves without an end in the official composition are the loops
through the holes, each as the set of its points. -/
noncomputable def loopEquiv (he : ∀ i x, e i (e i x) = x) :
    SubstLoop D' E ≃ {S // S ∈ D.loops e} :=
  Equiv.ofBijective (fun c => ⟨_, curvePoints_mem_loops (φ := φ) hD hE he c⟩) (by
    classical
    refine ⟨fun c c' h => ?_, fun S => ?_⟩
    · obtain ⟨z, hz⟩ := Quotient.exists_rep c.1
      obtain ⟨x, rfl⟩ := (placeEquiv ks k φ).surjective z
      have hx := (Finset.ext_iff.1 (Subtype.ext_iff.1 h) x).1
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)
      exact Subtype.ext (hz.symm.trans (Finset.mem_filter.1 hx).2)
    · obtain ⟨S, hS⟩ := S
      obtain ⟨hS, hfree⟩ := Finset.mem_filter.1 hS
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hS
      refine ⟨⟨Quotient.mk _ (placeEquiv ks k φ x), fun z hz hfix => ?_⟩, Subtype.ext ?_⟩
      · obtain ⟨y, rfl⟩ := (placeEquiv ks k φ).surjective z
        rw [substSeam_placeEquiv, (placeEquiv ks k φ).apply_eq_iff_eq,
          glueSwap_eq_self_iff] at hfix
        obtain ⟨a, rfl⟩ := hfix
        exact hfree a ((D.mem_glueClass_iff he).2
          ((curveSetoid_placeEquiv_iff hD hE _ _).1 ((curveSetoid _ _).symm (Quotient.exact hz))))
      · ext y
        rw [D.mem_glueClass_iff he, ← curveSetoid_placeEquiv_iff hD hE, Finset.mem_filter]
        exact ⟨fun h => (curveSetoid _ _).symm (Quotient.exact h.2),
          fun h => ⟨Finset.mem_univ _, Quotient.sound ((curveSetoid _ _).symm h)⟩⟩)

/-- A point lies on the loop of a closed curve exactly when the curve passes through it. -/
theorem mem_loopEquiv_iff (he : ∀ i x, e i (e i x) = x) (c : SubstLoop D' E)
    (x : GluePlace ks k A) : x ∈ (loopEquiv hD hE he c).1 ↔
      Quotient.mk _ (placeEquiv ks k φ x) = c.1 := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

variable [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- **The arcs.** The official composition joins two remaining points exactly when the path through
the holes that starts at the one ends at the other. -/
theorem subst_pair_remainingEquiv (he : ∀ i x, e i (e i x) = x) (hne : ∀ i x, e i x ≠ x)
    (x : Remaining k A) : (D'.subst E).pair (remainingEquiv k φ x) =
      remainingEquiv k φ (D.pathPartner he hne x) := by
  obtain ⟨y, hy⟩ := (remainingEquiv k φ).surjective ((D'.subst E).pair (remainingEquiv k φ x))
  rw [← hy, (D.pathPartner_eq_iff he hne).2]
  refine ⟨fun h => (D'.subst E).pair_ne (remainingEquiv k φ x) (by rw [← hy, h]), ?_⟩
  rw [D.mem_glueClass_iff he, ← curveSetoid_placeEquiv_iff hD hE, ← substIncl_remainingEquiv,
    ← substIncl_remainingEquiv, hy, substIncl_subst_pair]
  exact curveSetoid_through _ _ (substSeam_substIncl _)

/-- The official composition and the loops through the holes count the same closed curves. -/
theorem card_substLoop (he : ∀ i x, e i (e i x) = x) :
    Fintype.card (SubstLoop D' E) = (D.loops e).card :=
  (Fintype.card_congr (loopEquiv hD hE he)).trans (Fintype.card_coe _)

end Published3.Links.HoleGluing
