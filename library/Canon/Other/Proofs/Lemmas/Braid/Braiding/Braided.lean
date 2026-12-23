import Canon.Other.Proofs.Lemmas.Braid.Braiding.Exists
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Far
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Turning
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink
import Canon.Other.Proofs.Lemmas.Knot.GenericProjection
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension

/-!
# Every link is isotopic to a braided one

Alexander's braiding: the pieces of a cutting are pushed across the axis by the tuned family,
whose members are links and whose last one turns anticlockwise everywhere.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon.Braiding

namespace Cutting

variable {L : Link} {ι : Type} [Fintype ι] {C : Cutting L ι} {e ℓ K ρ c R s : ℝ}

/-- The member at time `s` of a tuned family. -/
def Tuned.link (h : C.Tuned ρ c R e ℓ K) (hs : s ∈ Icc (0 : ℝ) 1) : Link where
  numComponents := L.numComponents
  curve := C.moved e ℓ K s
  smooth i := (h.toAdmissible.contDiff_moved (K := K) i).comp (contDiff_prodMk_right s)
  periodic i := moved_periodic i
  deriv_ne_zero i a :=
    h.toAdmissible.deriv_moved_ne_zero (h.no_secant hs i (by simpa using h.margins.ρ_pos.le))
  eq_imp _ _ _ _ hst := h.sameParam_of_moved_eq hs hst

/-- The family joins the link to its last member. -/
theorem Tuned.isIsotopic_link (h : C.Tuned ρ c R e ℓ K) :
    L.IsIsotopic (h.link ⟨zero_le_one, le_rfl⟩) := by
  refine Link.isIsotopic_of_family (H := fun i u => C.moved e ℓ K u i)
    (fun i => h.toAdmissible.contDiff_moved i) (a := 0) (b := 1) (fun u hu => ?_)
    (Equiv.refl _) (fun i => (moved_zero i).symm) (Equiv.refl _) fun i => rfl
  rw [uIcc_of_le zero_le_one] at hu
  exact ⟨h.link hu, Equiv.refl _, fun i => rfl⟩

/-- The last member turns anticlockwise everywhere. -/
theorem Tuned.isBraided_link (h : C.Tuned ρ c R e ℓ K) :
    (h.link (s := 1) ⟨zero_le_one, le_rfl⟩).IsBraided := fun i t => by
  have hshadow : (h.link (s := 1) ⟨zero_le_one, le_rfl⟩).shadow i = C.movedShadow e ℓ 1 i := by
    funext x
    simp [Link.shadow, Tuned.link, moved]
  rw [hshadow]
  exact h.turning i t

theorem Tuned.exists_isBraided (h : C.Tuned ρ c R e ℓ K) :
    ∃ L' : Link, L.IsIsotopic L' ∧ L'.IsBraided :=
  ⟨_, h.isIsotopic_link, h.isBraided_link⟩

end Cutting

end Canon.Braiding

/-- Every link is isotopic, orientations included, to a braided link. -/
theorem Canon.Link.exists_isIsotopic_isBraided (L : Link) :
    ∃ L' : Link, L.IsIsotopic L' ∧ L'.IsBraided := by
  obtain ⟨L₁, h₁, hL₁⟩ := L.exists_isIsotopic_isGeneric
  obtain ⟨L₂, h₂, hL₂, ι, _, ⟨C⟩⟩ := Braiding.exists_cutting L₁ hL₁
  obtain ⟨ρ, c, R, hM⟩ := C.exists_margins hL₂.immersed
  obtain ⟨e, ℓ, K, hT⟩ := hM.exists_tuned
  obtain ⟨L₃, h₃, hL₃⟩ := hT.exists_isBraided
  exact ⟨L₃, (h₁.trans h₂).trans h₃, hL₃⟩
