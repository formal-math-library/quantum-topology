import Canon.Lemmas.CategoryTheory.Triangulated.DirectSummands
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PowerCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.ExteriorCofibre
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.HookPowers
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.PowerFunctors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.SymmetricCofibre

/-!
# Coordinates in a triangulated monoidal category

In a closed symmetric monoidal triangulated category let `C'` be the cofibre of a map from the unit
to `C`.  For every object `Y` it gives a map, a coordinate, from the internal homomorphisms `[C, Y]`
to `Y`, with fibre `[C', Y]`.  For a finite family of coordinates this file deduces how objects with
bounds on the symmetric and the exterior powers are built from objects killed by a member of the
family.

## Main definitions

* `SatakeTheory.CoarseFunctor.CoordinateFamily`: finite families of coordinates.

## Main results

* `SatakeTheory.CoarseFunctor.CoordinateFamily.prop_of_bounds`: objects with sharp bounds.
* `SatakeTheory.CoarseFunctor.CoordinateFamily.isZero_of_bounds`: bounds that are not sharp.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory Pretriangulated

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]

variable (D) in
/-- Objects `obj I` for the finite sets `I` of coordinates with maps from the unit, one for each
coordinate in `I`.  The cofibre of such a map removes the coordinate. -/
structure CoordinateFamily (ι : Type*) [DecidableEq ι] where
  /-- The objects. -/
  obj : Finset ι → D
  /-- Removing coordinates. -/
  res {I J : Finset ι} (h : I ⊆ J) : obj J ⟶ obj I
  /-- The maps from the unit. -/
  coeff {i : ι} {I : Finset ι} (h : i ∈ I) : 𝟙_ D ⟶ obj I
  coeff_res {i : ι} {I J : Finset ι} (h : I ⊆ J) (hi : i ∈ I) : coeff (h hi) ≫ res h = coeff hi
  exists_distinguished {i : ι} {I : Finset ι} (h : i ∉ I) :
    ∃ δ, Triangle.mk (coeff (Finset.mem_insert_self i I)) (res (Finset.subset_insert i I)) δ ∈
      distTriang D

namespace CoordinateFamily

variable [SymmetricCategory D] [Linear ℚ D] [IsIdempotentComplete D] [MonoidalClosed D]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]
  {ι : Type*} [DecidableEq ι] (F : CoordinateFamily D ι)
  (hF : ∀ {i : ι} {I : Finset ι} (_ : i ∉ I),
    IsSymExact (F.coeff (Finset.mem_insert_self i I)) (F.res (Finset.subset_insert i I)))

variable {F} in
include hF in
/-- A vanishing symmetric power gives coordinates sections. -/
theorem hasSection_ihom {i : ι} {I J : Finset ι} (hIJ : I ⊆ J) (hi : i ∉ I) {n : ℕ} {X : D}
    (hX : IsZero ((ihom (symPow (F.obj I) (n + 1))).obj X)) :
    HasSection (F.coeff (Finset.mem_insert_self i J))
      ((ihom (symPow (F.obj (insert i I)) n)).obj X) :=
  .of_comp ((F.coeff_res (Finset.insert_subset_insert i hIJ) (Finset.mem_insert_self i I)).symm ▸
    (hF hi).hasSection hX)

/-- Internal homomorphisms from a power of a member of the family. -/
abbrev ihomPow (a : (ℤˣ →* ℤˣ) × ℕ × Finset ι) : D ⥤ D :=
  ihom (charPow a.1 (F.obj a.2.2) a.2.1)

variable [IsTriangulated D] [HasCoproducts.{w} D] [MonoidalPreadditive D]
  [∀ M : D, (ihom M).CommShift ℤ] [∀ M : D, (ihom M).IsTriangulated]
  [∀ I, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (ihom (F.obj I))]

include hF

/-- **Bounds that are not sharp**, for two members of the family. -/
theorem isZero_of_subset {I J : Finset ι} (hIJ : I ⊆ J) {r s : ℕ} (hrs : (J \ I).card < r + s)
    {X : D} (hr : IsZero ((ihom (altPow (F.obj J) (r + 1))).obj X))
    (hs : IsZero ((ihom (symPow (F.obj I) (s + 1))).obj X)) :
    IsZero ((ihom (altPow (F.obj J) r)).obj ((ihom (symPow (F.obj I) s)).obj X)) := by
  induction hn : (J \ I).card generalizing I J r s X with
  | zero =>
    obtain rfl : I = J :=
      hIJ.antisymm (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hn))
    exact isZero_ihom_altPow_symPow (by omega) hr hs
  | succ n ih =>
    obtain ⟨i, hi⟩ := Finset.card_pos.1 (n.succ_pos.trans_eq hn.symm)
    obtain ⟨hiJ, hiI⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨J, hiJ₀, rfl⟩ : ∃ J₀, i ∉ J₀ ∧ insert i J₀ = J :=
      ⟨J.erase i, Finset.notMem_erase i J, Finset.insert_erase hiJ⟩
    have hIJ₀ : I ⊆ J := fun j hj =>
      (Finset.mem_insert.1 (hIJ hj)).resolve_left fun h => hiI (h ▸ hj)
    have h₁ : (J \ I).card = n := by
      rw [Finset.insert_sdiff_of_notMem _ hiI, Finset.card_insert_of_notMem
        fun h => hiJ₀ (Finset.mem_sdiff.1 h).1] at hn
      exact Nat.succ_injective hn
    have h₂ : (insert i J \ insert i I).card = n := by
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hiJ₀, h₁]
    have hc {A : D} (B : D) {Y : D} (h : IsZero ((ihom A).obj Y)) :
        IsZero ((ihom A).obj ((ihom B).obj Y)) :=
      ((ihom B).map_isZero h).of_iso ((ihomComm B A).app Y)
    let P : ObjectProperty D := killedBy F.ihomPow [(1, s, I), (MonoidHom.id _, r, insert i J)]
    let R : ObjectProperty D := killedBy F.ihomPow [(MonoidHom.id _, r + 1, insert i J)] ⊓
      killedBy F.ihomPow [(1, s + 1, I)]
    refine prop_of_epi_map (ihom (symPow (F.obj (insert i I)) s)) P (R ⊓ P) R inf_le_right
      inf_le_left (fun Y hY hW => ?_) (fun Y hY => ?_) X ⟨hr, hs⟩
    · obtain _ | s := s
      · exact P.prop_of_isZero (isZero_of_isZero_ihom_charPow_zero hW)
      · exact (hF hiI).isZero_ihom_ihom hW
          (ih (r := r) (Finset.insert_subset_insert i hIJ₀) (by omega) hY.1 hW h₂)
    · obtain ⟨c, h⟩ := (hF hiI).exists_isSplitEpi hY.2
      obtain ⟨δ, hT⟩ := F.exists_distinguished hiJ₀
      have hsec := hasSection_ihom hF hIJ₀ hiI hY.2
      have h₃ := isZero_ihom_altPow_cofibre hT hsec (hc _ hY.1)
      refine ⟨_, c, ⟨⟨hc _ hY.1, hc _ hY.2⟩, ?_⟩, inferInstance⟩
      obtain _ | r := r
      · exact P.prop_of_isZero (isZero_of_isZero_ihom_charPow_zero h₃)
      · exact isZero_ihom_altPow_succ hT (hsec.ihom_obj _)
          (ih (s := s) hIJ₀ (by omega) h₃ (hc _ hY.2) h₁) (hc _ h₃)

variable [Fintype ι] {r s : ℕ} {Y : D}
  (hr : IsZero ((ihom (altPow (F.obj Finset.univ) (r + 1))).obj Y))
  (hs : IsZero ((ihom (symPow (F.obj ∅) (s + 1))).obj Y))

include hr hs

/-- **Sharp bounds.** A triangulated property of the objects killed by a member of the family holds
for the objects killed by an exterior power of the largest and a symmetric power of the smallest
member, if the exponents are small. -/
theorem prop_of_bounds (h : r + s ≤ Fintype.card ι) (U P : ObjectProperty D) [U.IsTriangulated]
    [U.IsClosedUnderIsomorphisms] [U.IsClosedUnderColimitsOfShape (Discrete (ULift.{w} ℕ))]
    (hU : ∀ I X, U X → U ((ihom (F.obj I)).obj X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : ∀ I X, U X → IsZero ((ihom (F.obj I)).obj X) → P X) (hY : U Y) : P Y := by
  have : U.IsStableUnderRetracts := isStableUnderRetracts_of_coproducts.{w} U
  have : ObjectProperty.IsStableUnderRetracts fun G : D ⥤ D => ∀ X, U X → U (G.obj X) :=
    ⟨fun h hG X hX => U.prop_of_retract (h.map ((evaluation _ _).obj X)) (hG X hX)⟩
  refine prop_of_powers (S := fun n I => ihom (symPow (F.obj I) n))
    (L := fun n I => ihom (altPow (F.obj I) n)) (U := U) (fun _ _ _ _ _ => ⟨(ihomComm _ _).app _⟩)
    (fun _ _ _ _ _ => ⟨(ihomComm _ _).app _⟩)
    (fun n I => prop_ihom_charPow (Q := fun G => ∀ X, U X → U (G.obj X)) (fun _ h => h)
      (fun F G hF hG X hX => hG _ (hF X hX)) (hU I) 1 n)
    (fun J X _ => isZero_of_isZero_ihom_charPow_zero) (fun s I i hi X _ hX => ?_)
    (fun r s I J i hIJ hi X _ hX hr => ?_) P
    (fun I X hX hI => hP I X hX (isZero_ihom_of_charPow_one hI)) (I := ∅) (by simpa using h) hY hs
    hr
  · obtain ⟨c, hc⟩ := (hF hi).exists_isSplitEpi hX
    exact ⟨c, inferInstance⟩
  · obtain ⟨δ, hT⟩ := F.exists_distinguished hi
    exact isZero_ihom_altPow_cofibre hT (hasSection_ihom hF hIJ (fun h => hi (hIJ h)) hX) hr

/-- **Bounds that are not sharp** are never attained together. -/
theorem isZero_of_bounds (h : Fintype.card ι < r + s) :
    IsZero ((ihom (altPow (F.obj Finset.univ) r)).obj ((ihom (symPow (F.obj ∅) s)).obj Y)) :=
  F.isZero_of_subset hF (Finset.empty_subset _) (by simpa using h) hr hs

end CoordinateFamily

end SatakeTheory.CoarseFunctor

end
