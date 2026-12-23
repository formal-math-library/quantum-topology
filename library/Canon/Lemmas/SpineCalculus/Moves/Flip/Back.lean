/-
Flipping back.
-/
import Canon.Lemmas.SpineCalculus.Moves.Flip.Linked

/-!
# Flipping back

After a flip of a linked triangulation the new tetrahedra form a site at which it can be flipped
back, and flipping back with the old orders of vertices gives the old linked triangulation, up to
a renaming of the tetrahedra.

## Main definitions

* `SpineCalculus.LinkedTriangulation.FlipSite.backSite`: the site of the flip back.
* `SpineCalculus.LinkedTriangulation.FlipSite.carryingBack`: flipping back gives the old one.
-/

noncomputable section

open Finset Equiv TuraevViro QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus.LinkedTriangulation.FlipSite

variable {M : Type*} [TopologicalSpace M] [T2Space M] {X : LinkedTriangulation M}
  {P : Finset (Fin 5)} (s : X.FlipSite P) (ord : ↥Pᶜ → Perm (Fin 4))

/-- The new tetrahedra form a site at which the flip is undone. -/
@[reducible]
def backSite : (s.flip ord).FlipSite Pᶜ where
  toPatch := s.toPatch.reverse ord X.quasiRegular.1 s.nonempty s.nonempty_compl
  nonempty := s.nonempty_compl
  nonempty_compl := by rw [compl_compl]; exact s.nonempty
  apex_ne _ q r hqr := by
    obtain ⟨p, hp⟩ := s.nonempty
    have hq : name q (ord q) (place q (ord q) r) = r :=
      name_place _ (Subtype.coe_injective.ne hqr).symm
    have hr : name r (ord r) (place r (ord r) q) = q :=
      name_place _ (Subtype.coe_injective.ne hqr)
    show cornerPoint (s.isQuasiRegular_flipTri ord) (.inr q) _ ≠
      cornerPoint (s.isQuasiRegular_flipTri ord) (.inr r) _
    rw [s.cornerPoint_inr ord q _ ⟨p, hp⟩ (by rw [hq]; exact Patch.coe_ne _ r),
      s.cornerPoint_inr ord r _ ⟨p, hp⟩ (by rw [hr]; exact Patch.coe_ne _ q), hq, hr]
    intro h
    have h' := congrArg (name p (s.order ⟨p, hp⟩)) (cornerPoint_injective _ _ h)
    rw [name_place _ (Patch.coe_ne ⟨p, hp⟩ r).symm,
      name_place _ (Patch.coe_ne ⟨p, hp⟩ q).symm] at h'
    exact hqr (Subtype.ext h'.symm)
  notMem := by
    rintro e he ⟨q, v, w, hvq, hwq, hvw, hsub, rfl⟩
    exact s.edgeOf_notMem_linkEdges_flip ord q hvw hvq hwq (by simpa using hsub) he

/-- The orders of vertices of the old tetrahedra, for flipping back. -/
def backOrder (p : ↥Pᶜᶜ) : Perm (Fin 4) :=
  s.order ⟨p, by simpa using p.2⟩

/-- The tetrahedron before the flip of a tetrahedron after flipping back. -/
def backTet : (s.backSite ord).toPatch.NewTet → X.tri.Tet
  | .inl ⟨.inl t, _⟩ => t.1
  | .inl ⟨.inr q, h⟩ => absurd ⟨q, rfl⟩ h
  | .inr p => s.tet ⟨p, by simpa using p.2⟩

/-- Flipping back restores the tetrahedra. -/
theorem backTet_bijective : Function.Bijective (s.backTet ord) := by
  constructor
  · rintro (⟨t | q, ht⟩ | p) (⟨t' | q', ht'⟩ | p') h
    all_goals first
      | exact absurd ⟨_, rfl⟩ ht
      | exact absurd ⟨_, rfl⟩ ht'
      | skip
    · exact congrArg Sum.inl (Subtype.ext (congrArg Sum.inl (Subtype.ext h)))
    · exact absurd ⟨_, h.symm⟩ t.2
    · exact absurd ⟨_, h⟩ t'.2
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : ↥P => (z : Fin 5))
        (s.tet_injective h)))
  · intro t
    by_cases ht : t ∈ Set.range s.tet
    · obtain ⟨p, rfl⟩ := ht
      exact ⟨.inr ⟨p, by simp⟩, rfl⟩
    · exact ⟨.inl ⟨.inl ⟨t, ht⟩, by simp⟩, rfl⟩

/-- Flipping back restores the maps. -/
theorem point_backTet (y : (s.backSite ord).toPatch.NewTet) (x : stdSimplex ℝ (Fin 4)) :
    (s.backSite ord).toPatch.flipMap s.backOrder (s.flip ord).quasiRegular.1
        (s.backSite ord).nonempty y x =
      point X.tri X.quasiRegular.1 (s.backTet ord y) x := by
  obtain ⟨t | q, ht⟩ | p := y
  · rfl
  · exact absurd ⟨q, rfl⟩ ht
  · let u : FlipPoint Pᶜ :=
      Patch.backWeights (P := Pᶜ) s.backOrder (s.backSite ord).nonempty p x
    obtain ⟨q, hq, hq0⟩ := u.2.2
    refine (landing_eq ((s.backSite ord).toPatch.agree_point (s.flip ord).quasiRegular.1) u
      ⟨q, hq⟩ hq0).trans ?_
    refine landing_weight (s.toPatch.agree_point X.quasiRegular.1) _ ⟨p, by simpa using p.2⟩ x ?_
    show shift (P := Pᶜ) _ (weight q _ (piece q _ u hq0)) = _
    rw [weight_piece]
    show shift (P := Pᶜ) _ (shift (P := Pᶜᶜ) _ (weight p _ x)) = _
    rw [shift_congr (compl_compl P) _ s.nonempty_compl]
    exact shift_shift s.nonempty_compl _ (isFlipPoint_weight (by simpa using p.2) _ x)

/-- Flipping back gives the old linked triangulation, up to a renaming of the tetrahedra. -/
def carryingBack : Carrying (Homeomorph.refl M) ((s.backSite ord).flip s.backOrder) X :=
  Carrying.ofImageCarrier (Equiv.ofBijective _ (s.backTet_bijective ord)) (fun _ => 1)
    (fun y x => s.point_backTet ord y x)
    (by rw [carrier_flip, carrier_flip]; exact Set.image_id _)

end SpineCalculus.LinkedTriangulation.FlipSite

end
