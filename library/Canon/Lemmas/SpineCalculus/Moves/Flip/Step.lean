/-
Flips as steps of linked triangulations.
-/
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.SpineCalculus.Moves.Flip.Back
import Canon.Lemmas.SpineCalculus.Moves.Flip.LinkedCommute
import Canon.Lemmas.SpineCalculus.Moves.Flip.TwoThree
import Canon.Lemmas.SpineCalculus.Moves.Renumber
import Mathlib.Logic.Relation

/-!
# Flip steps

A flip step leads from a linked triangulation to the flip of two of its tetrahedra, up to the
numbering. A flip of three tetrahedra is a flip step read backwards. A flip step keeps the link
and the free vertices, and without free vertices it is a renumbering, a 2–3 H-move and a
renumbering, in either direction.

## Main definitions

* `SpineCalculus.LinkedTriangulation.Carrying.mapSite`: the carried site.
* `SpineCalculus.LinkedTriangulation.IsFlipStep X Y`: a 2–3 flip up to numbering.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.isFlipStep`,
  `SpineCalculus.LinkedTriangulation.FlipSite.isFlipStep_back`: 2–3 and 3–2 flips are flip steps.
* `SpineCalculus.LinkedTriangulation.IsFlipStep.reflTransGen_isHStep`: a flip step as a chain of
  H-steps.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic Relation

namespace SpineCalculus

namespace Flip

/-- Two names are those of the poles after a permutation of the names. -/
theorem exists_perm_mem_iff_isPole {P : Finset (Fin 5)} (h : P.card = 2) :
    ∃ σ : Perm (Fin 5), ∀ v, σ v ∈ P ↔ IsPole v := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h
  refine ⟨Equiv.swap (Equiv.swap 0 a 4) b * Equiv.swap 0 a, fun v => ?_⟩
  have ha : (Equiv.swap (Equiv.swap 0 a 4) b * Equiv.swap 0 a : Perm (Fin 5)) 0 = a := by
    rw [Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hab]
    intro h
    exact absurd ((Equiv.swap (0 : Fin 5) a).injective ((Equiv.swap_apply_left 0 a).trans h))
      (by decide)
  have hb : (Equiv.swap (Equiv.swap 0 a 4) b * Equiv.swap 0 a : Perm (Fin 5)) 4 = b := by
    rw [Perm.mul_apply, Equiv.swap_apply_left]
  simp only [mem_insert, mem_singleton, IsPole]
  constructor <;> rintro (h | h)
  exacts [Or.inl (Equiv.injective _ (h.trans ha.symm)),
    Or.inr (Equiv.injective _ (h.trans hb.symm)),
    Or.inl (h ▸ ha), Or.inr (h ▸ hb)]

end Flip

namespace LinkedTriangulation

open Flip

variable {M : Type*} [TopologicalSpace M] {f : M ≃ₜ M} {X Y : LinkedTriangulation M}
  {P : Finset (Fin 5)}

/-- The site onto which a carrying homeomorphism carries a site, with the same names. -/
@[reducible]
def Carrying.mapSite (C : Carrying f X Y) (s : X.FlipSite P) : Y.FlipSite P where
  toPatch := C.mapPatch s.toPatch
  nonempty := s.nonempty
  nonempty_compl := s.nonempty_compl
  apex_ne h p q hpq he := by
    rw [Carrying.place_mul_inv, Carrying.place_mul_inv] at he
    refine s.apex_ne h p q hpq (f.injective ?_)
    show f (cornerPoint X.quasiRegular _ _) = f (cornerPoint X.quasiRegular _ _)
    rw [C.apply_cornerPoint, C.apply_cornerPoint]
    exact he
  notMem := by
    rintro e he ⟨p, v, w, hvp, hwp, hvw, hsub, rfl⟩
    rw [Carrying.place_mul_inv, Carrying.place_mul_inv] at he
    have hab : place p (s.order p) v ≠ place p (s.order p) w := fun h =>
      hvw (by rw [← name_place (s.order p) hvp, h, name_place _ hwp])
    exact s.notMem _ ((C.link_iff _ _ _ hab).1 he) ⟨p, v, w, hvp, hwp, hvw, hsub, rfl⟩

variable [T2Space M]

/-- Another order of the vertices of the new tetrahedra is only a renumbering. -/
def FlipSite.carryingOrder (s : X.FlipSite P) (ord ord' : ↥Pᶜ → Perm (Fin 4)) :
    Carrying (Homeomorph.refl M) (s.flip ord) (s.flip ord') :=
  Carrying.ofImageCarrier (Equiv.refl _)
    (fun t => t.elim (fun _ => 1) fun q => (ord' q)⁻¹ * ord q)
    (fun t x => by
      rcases t with t | q
      · rfl
      refine congrArg (landing s.order fun p => point X.tri X.quasiRegular.1 (s.tet p))
        (Subtype.ext (congrArg (shift (P := Pᶜ) _) (funext fun v => ?_)))
      obtain rfl | hv := eq_or_ne v (q : Fin 5)
      · rw [weight_self, weight_self]
      · rw [← name_place (ord q) hv, weight_name]
        have h : name (q : Fin 5) (ord q) (place q (ord q) v) =
            name q (ord' q) (((ord' q)⁻¹ * ord q) (place q (ord q) v)) := by
          simp [name]
        rw [h, weight_name]
        exact (congrArg (x : Fin 4 → ℝ) (((ord' q)⁻¹ * ord q).symm_apply_apply _)).symm)
    (by simp only [FlipSite.carrier_flip, Homeomorph.refl_apply, Set.image_id', id_eq])

/-- `Y` is, up to numbering, the flip of two tetrahedra of `X`. -/
def IsFlipStep (X Y : LinkedTriangulation M) : Prop :=
  ∃ (P : Finset (Fin 5)) (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4)),
    P.card = 2 ∧ Nonempty (Carrying (Homeomorph.refl M) (s.flip ord) Y)

/-- A 2–3 flip is a flip step. -/
theorem FlipSite.isFlipStep (s : X.FlipSite P) (h : P.card = 2) (ord : ↥Pᶜ → Perm (Fin 4)) :
    X.IsFlipStep (s.flip ord) :=
  ⟨P, s, ord, h, ⟨Carrying.refl _⟩⟩

/-- A 3–2 flip is a flip step read backwards. -/
theorem FlipSite.isFlipStep_back (s : X.FlipSite P) (h : P.card = 3) (ord : ↥Pᶜ → Perm (Fin 4)) :
    (s.flip ord).IsFlipStep X :=
  ⟨Pᶜ, s.backSite ord, s.backOrder, by rw [card_compl, h]; rfl, ⟨s.carryingBack ord⟩⟩

/-- A flip step keeps the free vertices. -/
theorem IsFlipStep.isFree_iff (h : X.IsFlipStep Y) (p : M) : Y.IsFree p ↔ X.IsFree p := by
  obtain ⟨P, s, ord, h2, ⟨C⟩⟩ := h
  refine (C.isFree_apply_iff p).trans (s.isFree_flip_iff ord ?_ ?_ p) <;>
    simp [card_compl, h2]

/-- A flip step keeps the link. -/
theorem IsFlipStep.carrier_eq (h : X.IsFlipStep Y) : Y.carrier = X.carrier := by
  obtain ⟨P, s, ord, -, ⟨C⟩⟩ := h
  rw [← C.image_carrier, s.carrier_flip ord]
  exact Set.image_id _

/-- A flip step keeps the isotopy class of the link. -/
theorem IsFlipStep.ambientIsotopic (h : X.IsFlipStep Y) :
    Knot.AmbientIsotopic X.carrier Y.carrier := by
  rw [h.carrier_eq]
  exact Knot.AmbientIsotopic.refl _

/-- A flip step without free vertices is, after renumbering, one 2–3 H-move. -/
theorem IsFlipStep.exists_twoThreeHMove (h : X.IsFlipStep Y) (hX : X.level = 0) :
    ∃ (X' Y' : LinkedTriangulation M) (hX' : X'.level = 0) (hY' : Y'.level = 0),
      X.IsIsotopicTo X' ∧ Y'.IsIsotopicTo Y ∧ X'.carrier = X.carrier ∧
        Y'.carrier = X.carrier ∧
          Nonempty (TwoThreeHMove (X'.toHTriangulation hX') (Y'.toHTriangulation hY')) := by
  obtain ⟨P, s, ord, h2, ⟨C⟩⟩ := h
  obtain ⟨σ, hσ⟩ := exists_perm_mem_iff_isPole h2
  let ρ : X.tri.Tet → Perm (Fin 4) :=
    Function.extend s.tet (fun p => stdOrder (σ.symm p) σ (s.order p)) fun _ => 1
  let C₁ := X.carryingRenumber ρ
  let s' := C₁.mapSite s
  let ord' : ↥Pᶜ → Perm (Fin 4) := fun q =>
    (stdOrder (σ.symm q) σ 1)⁻¹ * if σ.symm q = missedNew 1 then Equiv.swap 0 1 else 1
  have h1 : P.card ≠ 1 := by rw [h2]; decide
  have h4 : Pᶜ.card ≠ 1 := by rw [card_compl, h2]; decide
  have hX' : (X.renumber ρ).level = 0 := C₁.level_eq.trans hX
  have hY' : (s'.flip ord').level = 0 := (s'.level_flip ord' h1 h4).trans hX'
  obtain ⟨C₂⟩ := C₁.nonempty_carrying_flip s s' rfl ord
  refine ⟨X.renumber ρ, s'.flip ord', hX', hY', .of_carrying C₁, ?_, ?_, ?_,
    ⟨s'.twoThreeHMove ord' σ hσ hX' hY' (fun j => ?_) fun k => ?_⟩⟩
  · exact (((IsIsotopicTo.of_carrying C₂).trans
      (.of_carrying (s'.carryingOrder ord ord'))).symm).trans (.of_carrying C)
  · exact (C₁.image_carrier.symm.trans (Set.image_id _))
  · rw [s'.carrier_flip ord']
    exact (C₁.image_carrier.symm.trans (Set.image_id _))
  · have hp : ρ (s.tet (FlipSite.oldName σ hσ j)) =
        stdOrder (missedOld j) σ (s.order (FlipSite.oldName σ hσ j)) := by
      refine (s.tet_injective.extend_apply _ _ _).trans ?_
      show stdOrder (σ.symm (σ (missedOld j))) σ _ = _
      rw [Equiv.symm_apply_apply]
    show Perm.sign (stdOrder (missedOld j) σ (s.order _ * (ρ (s.tet _))⁻¹)) = 1
    rw [stdOrder_mul, hp, mul_inv_cancel, map_one]
  · have hq : ord' (FlipSite.newName σ hσ k) =
        (stdOrder (missedNew k) σ 1)⁻¹ * if k = 1 then Equiv.swap 0 1 else 1 := by
      show (stdOrder (σ.symm (σ (missedNew k))) σ 1)⁻¹ *
        (if σ.symm (σ (missedNew k)) = _ then _ else _) = _
      rw [Equiv.symm_apply_apply]
      simp only [missedNew_injective.eq_iff]
    rw [hq, ← one_mul ((stdOrder (missedNew k) σ 1)⁻¹ * _), stdOrder_mul, mul_inv_cancel_left]
    split_ifs
    exacts [Perm.sign_swap (by decide), map_one _]

/-- A flip step without free vertices is a chain of H-steps in both directions. -/
theorem IsFlipStep.reflTransGen_isHStep (h : X.IsFlipStep Y) (hX : X.level = 0)
    (hY : Y.level = 0) {L : Set M} (hL : Knot.AmbientIsotopic L X.carrier) :
    ReflTransGen (IsHStep L) ⟨_, X.toHTriangulation hX⟩ ⟨_, Y.toHTriangulation hY⟩ ∧
      ReflTransGen (IsHStep L) ⟨_, Y.toHTriangulation hY⟩ ⟨_, X.toHTriangulation hX⟩ := by
  obtain ⟨X', Y', hX', hY', hi, hi', hcX, hcY, ⟨m⟩⟩ := h.exists_twoThreeHMove hX
  have hLY : Knot.AmbientIsotopic L Y.carrier := hL.trans h.ambientIsotopic
  have hLX' : Knot.AmbientIsotopic L X'.carrier := by rwa [hcX]
  have hLY' : Knot.AmbientIsotopic L Y'.carrier := by rwa [hcY]
  exact ⟨.head (b := ⟨_, X'.toHTriangulation hX'⟩) ⟨⟨hL, hLX'⟩, .inl (hi.isIsotopic hX hX')⟩
      (.head (b := ⟨_, Y'.toHTriangulation hY'⟩) ⟨⟨hLX', hLY'⟩, .inr (.inl ⟨m⟩)⟩
        (.single ⟨⟨hLY', hLY⟩, .inl (hi'.isIsotopic hY' hY)⟩)),
    .head (b := ⟨_, Y'.toHTriangulation hY'⟩)
      ⟨⟨hLY, hLY'⟩, .inl (hi'.symm.isIsotopic hY hY')⟩
      (.head (b := ⟨_, X'.toHTriangulation hX'⟩) ⟨⟨hLY', hLX'⟩, .inr (.inr (.inl ⟨m⟩))⟩
        (.single ⟨⟨hLX', hL⟩, .inl (hi.symm.isIsotopic hX' hX)⟩))⟩

end LinkedTriangulation

end SpineCalculus

end
