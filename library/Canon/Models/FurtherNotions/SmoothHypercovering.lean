/-
Examples of smooth hypercoverings with all their levels.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Regular
import Canon.Models.FurtherNotions.CechHypercovering
import Canon.FurtherNotions.DeligneWeight.Hypercovering

/-!
# Examples of smooth hypercoverings

## Main definitions

* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.constant`: the hypercoverings that are the same in
  every level.
* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.puncturedLine`: the projective line over the
  punctured line.
* `ComparisonTheorems.DeligneWeight.SmoothHypercovering.cechNerve`: the Čech nerve of a union of smooth
  varieties.

## Main results

* `ComparisonTheorems.DeligneWeight.exists_cechNerve`: the number of its points over a point.
-/

open FurtherTheory Module Module.Grassmannian FurtherNotions FurtherNotions.ComplexVariety
open FurtherNotions.WeightFiltration Set

noncomputable section

namespace ComparisonTheorems.DeligneWeight

attribute [local instance] Grassmannian.classicalTopology

namespace SmoothHypercovering

/-- A smooth projective variety `P` with a map to the one-point compactification of `X` that is
bijective over `X` is a smooth hypercovering of `X`, the same in each level. -/
def constant {M : Type} [TopologicalSpace M] {X : ComplexVariety M} (P : SmoothProjectiveVariety)
    (ε : C(P.points, OnePoint M)) (hε : X.IsRegularOver ε)
    (hD : IsNormalCrossing (ε ⁻¹' {OnePoint.infty})) (hsurj : ∀ x : M, ∃ y, ε y = x)
    (hinj : ∀ y y', ε y = ε y' → ε y ≠ OnePoint.infty → y = y') : SmoothHypercovering X where
  level _ := P
  face _ _ := .id _
  isRegular_face _ _ := isRegularPairMap_id
  face_face _ _ _ _ _ := rfl
  toBase _ := ε
  isRegularMap_toBase _ := (isRegularMap_ofPair_iff _).2 hε
  toBase_face _ _ _ := rfl
  isNormalCrossing _ := hD
  exists_toBase_eq := hsurj
  exists_face_zero_eq :=
    (CompactifiedHypercovering.constant P ε hε hD hsurj hinj 1).exists_face_zero_eq one_lt_two
  exists_face_succ_eq p := (CompactifiedHypercovering.constant P ε hε hD hsurj hinj
    (p + 2)).exists_face_succ_eq p (Nat.lt_succ_self _)

/-- The projective line with its ends as a smooth hypercovering of the punctured line. -/
def puncturedLine : SmoothHypercovering ComplexVariety.puncturedLine :=
  constant CompactifiedHypercovering.projectiveLine collapse isRegularOver_collapse
    (collapse_preimage_infty ▸ isNormalCrossing_hyperplanes Function.injective_id)
    (fun x => ⟨ComplexVariety.inclusion x, collapse_inclusion x⟩)
    (fun y y' h h0 => by
      obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h0
      rw [← collapse_eq_coe.1 hx.symm, ← collapse_eq_coe.1 (h.symm.trans hx.symm)])

variable {n a m : ℕ} {Z : Fin m → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)}
  {lab : ∀ p : ℕ, (Fin (p + 1) → Fin m) → Grassmannian ℂ (Fin n → ℂ) 1}

/-- The **Čech nerve** of the smooth varieties `Z_1, …, Z_m`, all of whose intersections are smooth,
as a smooth hypercovering of their union. -/
def cechNerve (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hZ' : ∀ (p : ℕ) (I : Fin (p + 1) → Fin m), IsNonsingularPair (⋂ k, Z (I k)))
    (hlab : ∀ p, Function.Injective (lab p)) :
    SmoothHypercovering (ComplexVariety.ofPair (isZariskiClosedPair_iUnion hZ)) :=
  let H (r : ℕ) := CompactifiedHypercovering.ofIsHypercovering (hZ := isZariskiClosedPair_iUnion hZ)
    (isHypercovering_cechNerve hZ hZ' hlab (r + 1))
  { level := fun p => (H p).levels.obj (Fin.last p)
    face := fun p i => ⟨(H (p + 1)).levels.face p (Nat.lt_succ_self _) i,
      (H (p + 1)).levels.continuous_face p _ i⟩
    isRegular_face := fun p => (H (p + 1)).levels.isRegular_face p _
    face_face := fun p => (H (p + 2)).levels.face_face p (Nat.lt_succ_self _)
    toBase := fun p => ⟨(H p).toBase (Fin.last p), (H p).continuous_toBase _⟩
    isRegularMap_toBase := fun p => (H p).isRegularMap_toBase (Fin.last p)
    toBase_face := fun p => (H (p + 1)).toBase_face p (Nat.lt_succ_self _)
    isNormalCrossing := fun p => (H p).isNormalCrossing (Fin.last p)
    exists_toBase_eq := (H 0).exists_toBase_eq
    exists_face_zero_eq := (H 1).exists_face_zero_eq one_lt_two
    exists_face_succ_eq := fun p => (H (p + 2)).exists_face_succ_eq p (Nat.lt_succ_self _) }

end SmoothHypercovering

variable {n a m : ℕ} {Z : Fin m → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)}

/-- **The number of points of the Čech nerve**: over a point that lies in `s` of the varieties there
are `s ^ (p + 1)` points of the level `p`. -/
theorem exists_cechNerve (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hZ' : ∀ (p : ℕ) (I : Fin (p + 1) → Fin m), IsNonsingularPair (⋂ k, Z (I k))) (hn : 2 ≤ n)
    {T : Set _} (hT : ⋃ i, Z i = T) (hT' : IsZariskiClosedPair T) :
    ∃ S : SmoothHypercovering (ComplexVariety.ofPair hT'), ∀ p (x : T),
      Nat.card {y // S.toBase p y = x} = Nat.card {i // x.1 ∈ Z i} ^ (p + 1) := by
  subst hT
  choose lab hlab using fun p : ℕ => exists_labels hn (Fin (p + 1) → Fin m)
  refine ⟨.cechNerve hZ hZ' hlab, fun p x => ?_⟩
  have e : {y // (SmoothHypercovering.cechNerve hZ hZ' hlab).toBase p y = x} ≃
      (Fin (p + 1) → {i // x.1 ∈ Z i}) :=
    (Equiv.subtypeEquivRight fun y => OnePoint.coe_eq_coe).trans
      (cechFibreEquiv hZ hZ' hlab (p + 1) (Fin.last p) x)
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin]

end ComparisonTheorems.DeligneWeight
