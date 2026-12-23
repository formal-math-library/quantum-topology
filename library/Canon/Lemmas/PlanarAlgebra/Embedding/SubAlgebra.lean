/-
Subalgebras of subfactor planar algebras.
-/
import Canon.PlanarAlgebra.Shaded.Subfactor
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Planar subalgebras

A family of subspaces which is closed under the operations of all tangles and under the involution
is again acted on by tangles.  A planar ∗-subalgebra of a subfactor planar algebra is a subfactor
planar algebra with the same loop parameter.

## Main definitions

* `PlanarEmbedding.restrictOperations`: the operations on a closed family of subspaces.

## Main results

* `PlanarEmbedding.isSubfactor_restrictOperations`: the axioms are inherited.
-/

namespace PlanarEmbedding

open ShadedPlanar

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable (O : Operations P) (S : ∀ c, Submodule ℂ (P c))
  (hact : ∀ {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y) (x : ∀ i, S (X i)),
    O.act T (fun i => (x i : P (X i))) ∈ S Y)
  (hstar : ∀ {c : Colour}, ∀ x ∈ S c, O.star x ∈ S c)

/-- The operations on a family of subspaces closed under them. -/
def restrictOperations : Operations fun c => S c where
  act T x := ⟨O.act T fun i => (x i : P _), hact T x⟩
  star x := ⟨O.star x.1, hstar x.1 x.2⟩

variable {O S hact hstar}

/-- The restricted operations are the operations on the members of the subspaces. -/
@[simp] theorem val_restrictOperations_act {ι : Type} {X : ι → Colour} {Y : Colour}
    (T : Picture X Y) (x : ∀ i, S (X i)) :
    ((restrictOperations O S hact hstar).act T x : P Y) = O.act T fun i => (x i : P (X i)) :=
  rfl

/-- The product is that of the algebra. -/
theorem val_restrictOperations_mul {s : Bool} {n : ℕ} (x y : S (s, n)) :
    ((restrictOperations O S hact hstar).mul x y : P (s, n)) = O.mul x.1 y.1 :=
  congrArg (O.act (Picture.mul s n)) (funext fun b => by cases b <;> rfl)

/-- The empty diagram is that of the algebra. -/
theorem val_restrictOperations_empty (s : Bool) :
    ((restrictOperations O S hact hstar).empty s : P (s, 0)) = O.empty s :=
  congrArg (O.act (Picture.empty s)) (funext nofun)

variable {δ : ℝ} (h : IsSubfactor O δ)
include h

/-- A planar ∗-algebra restricts to a closed family of subspaces. -/
theorem isPlanarStarAlgebra_restrictOperations :
    IsPlanarStarAlgebra (restrictOperations O S hact hstar) where
  multilinear {ι X Y} T := by
    obtain ⟨f, hf⟩ := h.multilinear T
    refine ⟨(f.compLinearMap fun i => (S (X i)).subtype).codRestrict (S Y) fun x => ?_,
      fun x => Subtype.ext ?_⟩
    · simpa [hf] using hact T x
    · simp [MultilinearMap.codRestrict, hf]
  isotopic hT x := Subtype.ext (h.isotopic hT _)
  act_one {c} x := Subtype.ext (h.act_one fun u => (x u : P c))
  act_relabel {_ _ X _} T e x := Subtype.ext (h.act_relabel T e fun i => (x i : P (X i)))
  act_glue {_ _ X _ _} T U x := Subtype.ext (h.act_glue T U fun q => (x q : P (X q.1 q.2)))
  star_star x := Subtype.ext (h.star_star x.1)
  star_add x y := Subtype.ext (h.star_add x.1 y.1)
  star_smul a x := Subtype.ext (h.star_smul a x.1)
  act_mirror {_ X _} T x := Subtype.ext (h.act_mirror T fun i => (x i : P (X i)))

/-- The number of an element without points is that in the algebra. -/
theorem scalar_restrictOperations (s : Bool) (x : S (s, 0)) :
    (restrictOperations O S hact hstar).scalar s x = O.scalar s x.1 := by
  obtain ⟨c, hc⟩ := h.exists_smul_empty s x.1
  have hu : ∃! d : ℂ, d • O.empty s = x.1 :=
    ⟨c, hc, fun d hd => smul_left_injective ℂ (h.empty_ne_zero s) (hd.trans hc.symm)⟩
  have key : ∀ d : ℂ, d • (restrictOperations O S hact hstar).empty s = x ↔
      d • O.empty s = x.1 := fun d => by
    rw [← val_restrictOperations_empty (hact := hact) (hstar := hstar), ← Submodule.coe_smul]
    exact Subtype.ext_iff
  have hu' : ∃! d : ℂ, d • (restrictOperations O S hact hstar).empty s = x := by
    simpa only [key] using hu
  rw [Operations.scalar, Operations.scalar, dif_pos hu, dif_pos hu']
  exact hu.unique ((key _).1 hu'.exists.choose_spec) hu.exists.choose_spec

/-- A planar ∗-subalgebra of a subfactor planar algebra is one, with the same loop parameter. -/
theorem isSubfactor_restrictOperations : IsSubfactor (restrictOperations O S hact hstar) δ :=
  { toIsPlanarStarAlgebra := isPlanarStarAlgebra_restrictOperations h
    finiteDimensional := fun c => by
      have : FiniteDimensional ℂ (P c) := h.finiteDimensional c
      infer_instance
    empty_ne_zero := fun s h0 => h.empty_ne_zero s <| by
      rw [← val_restrictOperations_empty (hact := hact) (hstar := hstar), h0, Submodule.coe_zero]
    exists_smul_empty := fun s x => by
      obtain ⟨c, hc⟩ := h.exists_smul_empty s x.1
      exact ⟨c, Subtype.ext (by rw [Submodule.coe_smul, val_restrictOperations_empty]; exact hc)⟩
    pos_delta := h.pos_delta
    loop := fun {_ X _} T T' u v p e e' x =>
      Subtype.ext (h.loop T T' u v p e e' fun i => (x i : P (X i)))
    spherical := fun s n x => by
      rw [Operations.leftTrace, Operations.rightTrace, scalar_restrictOperations h,
        scalar_restrictOperations h]
      exact h.spherical s n x.1
    positive := fun n x hx => by
      obtain ⟨r, hr, he⟩ := h.positive n x.1 fun h0 => hx (Subtype.ext h0)
      refine ⟨r, hr, ?_⟩
      rw [Operations.rightTrace, scalar_restrictOperations h, ← he, Operations.rightTrace]
      refine congrArg (fun z => O.scalar false (O.act (Picture.closeRight false n) fun _ => z)) ?_
      exact val_restrictOperations_mul _ x }

end PlanarEmbedding
