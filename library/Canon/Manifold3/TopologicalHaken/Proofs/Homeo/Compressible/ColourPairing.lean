/-
The pairing on a colour of a banded list from the pairings on the classes of its pieces.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.PairingClasses
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.ChainSum
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Compressible.PieceClasses
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The pairing on a colour over the pieces

Homomorphisms of the loops of a colour that kill what is null in the banded space give values of
pairs of labels that are cocycles on all tetrahedra of the banded list.  So their pairing on the
colour is the sum over the pieces of the pairings, on the classes of that colour, of the
homomorphisms with the same values on loops with the same images.

## Main results

* `LowDimensionalTopology.DiscDatum.cupPairing_colour_eq_sum`.
-/

open Set Topology Metric Goldman
open LowDimensionalTopology.ListedGroup LowDimensionalTopology.BoundarySign
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList mem_tetraList mem_sortLabels)
open NormalSurfaces.Conjugacy (walkVal)
open NormalSurfaces.Haken (componentList mem_componentList_iff mem_of_mem_componentList
  sharesLabel_iff)

noncomputable section

namespace LowDimensionalTopology

namespace ListedGroup

variable {n : ℕ} {L L' : List (List ℕ)} {a b : ℕ} {l : List ℕ}

/-- A walk of two lists gives paths with the same points and the values of the walk. -/
theorem exists_walkPaths (h : isWalk (n, L) a b l) (h' : isWalk (n, L') a b l) :
    ∃ (γ : Path (labelVertex (sameMember_left h)) (labelVertex (sameMember_right h)))
      (γ' : Path (labelVertex (sameMember_left h')) (labelVertex (sameMember_right h'))),
      (∀ t, (γ t : Fin (n + 1) → ℝ) = γ' t) ∧
      (∀ {G : Type} [Group G] (τ : PathTransport (tetrahedraSpace (n, L)) G) (val : ℕ → ℕ → G),
        (∀ x y (h : SameMember (n, L) x y), τ.toFun (stepPath h) = val x y) →
          τ.toFun γ = walkVal val l) ∧
      ∀ {G : Type} [Group G] (τ : PathTransport (tetrahedraSpace (n, L')) G) (val : ℕ → ℕ → G),
        (∀ x y (h : SameMember (n, L') x y), τ.toFun (stepPath h) = val x y) →
          τ.toFun γ' = walkVal val l := by
  induction h using walk_induction with
  | base hb => exact ⟨Path.refl _, Path.refl _, fun t => rfl, fun τ val _ => τ.map_refl _,
      fun τ val _ => τ.map_refl _⟩
  | step a x r ha hax hr ih =>
    obtain ⟨-, hax', hr'⟩ := isWalk_cons_cons.1 h'
    obtain ⟨γ, γ', he, hγ, hγ'⟩ := ih hr'
    refine ⟨(stepPath hax).trans γ, (stepPath hax').trans γ', fun t => ?_,
      fun τ val hval => by rw [τ.map_trans, hval _ _ hax, hγ τ val hval, walkVal],
      fun τ val hval => by rw [τ.map_trans, hval _ _ hax', hγ' τ val hval, walkVal]⟩
    simp only [Path.trans_apply]
    split_ifs
    exacts [rfl, he _]

/-- A walk stays one among more pairs. -/
theorem isWalk_mono {c c' : ℕ × List (List ℕ)}
    (hsub : ∀ {x y}, SameMember c x y → SameMember c' x y) (h : isWalk c a b l) :
    isWalk c' a b l := by
  induction h using walk_induction with
  | base hb => exact isWalk_singleton.2 ⟨rfl, rfl, hsub (sameMember_left hb)⟩
  | step a x r ha hax hr ih => exact isWalk_cons_cons.2 ⟨rfl, hsub hax, ih⟩

/-- A label with a member in a class is reached. -/
theorem exists_walk_of_sameMember_classList {v : ℕ}
    (h : SameMember (n, classList n L v) a b) : ∃ l, isWalk (n, L) v a l := by
  obtain ⟨ha, -, m, hm, ham, -⟩ := h
  obtain ⟨hmL, x, hx, l, hl⟩ := mem_classList.1 hm
  exact exists_walk_of_sameMember ⟨(sameMember_right hl).1, ha, m, hmL, hx, ham⟩ ⟨l, hl⟩

/-- Off a class the values on the labels vanish. -/
theorem toAdd_classLabel_eq_zero {v x y : ℕ} {x₀ : classSpace n L v} (q : ∀ p, Path x₀ p)
    (c : FundamentalGroup _ x₀ →* Multiplicative ℤ)
    (h : ¬ SameMember (n, classList n L v) x y) : (c (classLabel q x y)).toAdd = 0 := by
  rw [classLabel, dif_neg h, map_one, toAdd_one]

/-- The values of a homomorphism on the labels of a class are a cocycle of the triangles. -/
theorem isMemberCocycle_classLabel {v : ℕ} {x₀ : classSpace n L v} (q : ∀ p, Path x₀ p)
    (c : FundamentalGroup _ x₀ →* Multiplicative ℤ) :
    IsMemberCocycle (n, L) fun x y => (c (classLabel q x y)).toAdd := by
  intro m hm x hx y hy z hz h1 h2 h3
  by_cases hr : ∃ w ∈ m, ∃ l, isWalk (n, L) v w l
  · have hmc : m ∈ classList n L v := mem_classList.2 ⟨hm, hr⟩
    have h12 : SameMember (n, classList n L v) x y := ⟨h1, h2, m, hmc, hx, hy⟩
    have h23 : SameMember (n, classList n L v) y z := ⟨h2, h3, m, hmc, hy, hz⟩
    have h13 : SameMember (n, classList n L v) x z := ⟨h1, h3, m, hmc, hx, hz⟩
    simp only [classLabel, dif_pos h12, dif_pos h23, dif_pos h13]
    rw [← toAdd_mul]
    exact congrArg Multiplicative.toAdd (toFun_stepPath_mul ((closedUpTransport q).map c)
      h12 h23 h13 ⟨m, hmc, hx, hy, hz⟩)
  · have hne : ∀ p ∈ m, ∀ p', ¬ SameMember (n, classList n L v) p p' := fun p hp p' h =>
      hr ⟨p, hp, exists_walk_of_sameMember_classList h⟩
    show (c (classLabel q x y)).toAdd + (c (classLabel q y z)).toAdd =
      (c (classLabel q x z)).toAdd
    rw [toAdd_classLabel_eq_zero q c (hne x hx y), toAdd_classLabel_eq_zero q c (hne y hy z),
      toAdd_classLabel_eq_zero q c (hne x hx z), add_zero]

/-- The sum of the values on the labels along a walk is the value on its path. -/
theorem ofAdd_walkSum_classLabel {v : ℕ} {x₀ : classSpace n L v} (q : ∀ p, Path x₀ p)
    (c : FundamentalGroup _ x₀ →* Multiplicative ℤ) {x y : tetrahedraSpace (n, classList n L v)}
    {γ : Path x y}
    (hγ : ∀ {G : Type} [Group G] (τ : PathTransport (tetrahedraSpace (n, classList n L v)) G)
      (val : ℕ → ℕ → G), (∀ x y (h : SameMember (n, classList n L v) x y),
        τ.toFun (stepPath h) = val x y) → τ.toFun γ = walkVal val l) :
    Multiplicative.ofAdd (walkSum (fun x y => (c (classLabel q x y)).toAdd) l) =
      ((closedUpTransport q).map c).toFun γ := by
  rw [ofAdd_walkSum]
  refine (hγ _ (fun x y => Multiplicative.ofAdd (c (classLabel q x y)).toAdd) fun x y h => ?_).symm
  simp only [classLabel, dif_pos h]
  rfl

end ListedGroup

namespace BoundarySign

/-- The value of a homomorphism on a loop carried back along a path. -/
theorem apply_mulEquivOfPath {X : Type} [TopologicalSpace X] {x u : X} (q : ∀ p, Path x p)
    (c : FundamentalGroup X x →* Multiplicative ℤ) (δ : Path x u) (L : Path u u) :
    c (fundamentalGroupMulEquivOfPath δ.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L))) =
      (((closedUpTransport q).map c).toFun L)⁻¹ := by
  have hp : fundamentalGroupMulEquivOfPath δ.symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
      FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (δ.symm.symm.trans (L.trans δ.symm))) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
    rfl
  rw [hp, ← DFunLike.congr_fun (loopValueHom_map_closedUpTransport q c)
    (FundamentalGroup.fromPath _), loopValueHom_mk, PathTransport.map_trans,
    PathTransport.map_trans, Path.symm_symm, PathTransport.toFun_symm]
  rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]

/-- Loops with the same image, one carried along a lifted path, have one class along the path. -/
theorem pathHom_eq_of_lifts {X X' M : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace M] (f : C(X, M)) (f' : C(X', M)) {y : M} {z u : X} (γ : Path y (f z))
    (δ' : Path z u) (L' : Path u u) {w : X'} (δ : Path (f z) (f' w)) (L : Path w w)
    (hδ : ∀ t, f (δ' t) = δ t) (hL : ∀ t, f' (L t) = f (L' t)) :
    pathHom f' w (γ.trans δ) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
      pathHom f z γ (fundamentalGroupMulEquivOfPath δ'.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L'))) := by
  suffices h : ∀ {p : M} (δ : Path (f z) p) (A : Path p p), (∀ t, f (δ' t) = δ t) →
      (∀ t, A t = f (L' t)) → (fundamentalGroupMulEquivOfPath (γ.trans δ)).symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk A)) =
      pathHom f z γ (fundamentalGroupMulEquivOfPath δ'.symm
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L'))) from
    h δ (L.map f'.continuous) hδ hL
  intro p δ A hδ hA
  obtain rfl : p = f u := by rw [← δ.target, ← hδ, δ'.target]
  obtain rfl : δ = δ'.map f.continuous := Path.ext (funext fun t => (hδ t).symm)
  obtain rfl : A = L'.map f.continuous := Path.ext (funext hA)
  show _ = (fundamentalGroupMulEquivOfPath γ).symm _
  rw [MulEquiv.symm_apply_eq, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    MulEquiv.apply_symm_apply, FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    ← Path.map_symm]
  have := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply (δ'.map f.continuous).symm
  rw [Path.symm_symm] at this
  exact (this _).symm

/-- A loop carried along a path keeps its value in a commutative group. -/
theorem toFun_conj {X A : Type} [TopologicalSpace X] [CommGroup A] (σ : PathTransport X A)
    {x u : X} (δ : Path x u) (L : Path u u) :
    σ.toFun ((δ.trans L).trans δ.symm) = σ.toFun L := by
  rw [σ.map_trans, σ.map_trans, PathTransport.toFun_symm, mul_inv_cancel_comm]

/-- Paths with homotopic images get one value from a homomorphism that kills null loops. -/
theorem toFun_eq_of_homotopic_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f : C(X, Y)) (γ : Path y (f x)) (q : ∀ p, Path x p)
    {c : FundamentalGroup X x →* Multiplicative ℤ} (hc : ∀ p, pathHom f x γ p = 1 → c p = 1)
    {a b : X} {η η' : Path a b} (h : (η.map f.continuous).Homotopic (η'.map f.continuous)) :
    ((closedUpTransport q).map c).toFun η = ((closedUpTransport q).map c).toFun η' := by
  show c (closedUp q η)⁻¹ = c (closedUp q η')⁻¹
  have hmap : pathHom f x γ (closedUp q η) = pathHom f x γ (closedUp q η') := by
    refine congrArg (fundamentalGroupMulEquivOfPath γ).symm (Quotient.sound ?_)
    show (((q a).trans (η.trans (q b).symm)).map f.continuous).Homotopic
      (((q a).trans (η'.trans (q b).symm)).map f.continuous)
    simp only [Path.map_trans]
    exact (Path.Homotopic.refl _).hcomp (h.hcomp (Path.Homotopic.refl _))
  have h1 := hc (closedUp q η * (closedUp q η')⁻¹)
    (by rw [map_mul, map_inv, hmap, mul_inv_cancel])
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  rw [map_inv, map_inv, h1]

end BoundarySign

namespace DiscDatum

variable {D : DiscDatum}

/-- A side with a label of a colour lies in the component of that colour. -/
theorem mem_colourComponent {u : List ℕ} (hu : u ∈ sideList (bandedList D)) {a : ℕ}
    (ha : a ∈ u) (hle : a ≤ D.1.1) {b : Fin (colourComponents D).length}
    (hb : (colours D).getD a 0 = b) : u ∈ (colourComponents D)[b].2 := by
  obtain ⟨r, hr, he⟩ := exists_componentStart_eq (d := (D.1.1, sideList (bandedList D))) hu
  obtain ⟨j, hj, hja⟩ := List.mem_iff_getElem.1 (List.mem_map_of_mem
    (f := componentList (D.1.1, sideList (bandedList D))) hr)
  have huc : u ∈ ((colourComponents D)[(⟨j, hj⟩ : Fin _)]).2 := by
    refine Eq.mpr (congrArg (fun e => u ∈ Prod.snd e) (hja.trans he)) ?_
    exact (mem_componentList_iff hu).2 .refl
  obtain rfl : (⟨j, hj⟩ : Fin (colourComponents D).length) = b :=
    Fin.ext ((colours_getD_eq hle huc ha).symm.trans hb)
  exact huc

variable (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
include hP hB

/-- Labels of one colour on the sides are joined by a walk. -/
theorem exists_walk_of_colours {v a : ℕ} (hv : SameMember (bandedInput D).sides v v)
    (ha : SameMember (bandedInput D).sides a a) {b : Fin (colourComponents D).length}
    (hvb : (colours D).getD v 0 = b) (hab : (colours D).getD a 0 = b) :
    ∃ l, isWalk (bandedInput D).sides v a l := by
  obtain ⟨r, hr, hbr⟩ := exists_colourComponent b
  have hrS := mem_of_mem_componentStarts hr
  have hle : ∀ u ∈ sideList (bandedList D), u.length = 3 ∧ ∀ w ∈ u, w ≤ D.1.1 := fun u hu =>
    have h := (mem_sideList_iff (isTetrahedronList_bandedList hP hB)).1 hu
    ⟨h.2.1, h.2.2.1⟩
  have key : ∀ u ∈ (componentList (D.1.1, sideList (bandedList D)) r).2,
      ∀ x ∈ r, ∀ z ∈ u, ∃ l, isWalk (bandedInput D).sides x z l := by
    intro u hu
    have hru := (mem_componentList_iff (d := (D.1.1, sideList (bandedList D))) hrS).1 hu
    clear hu
    induction hru with
    | refl => exact fun x hx z hz =>
        ⟨[x, z], isWalk_cons_cons.2 ⟨rfl, ⟨(hle r hrS).2 x hx, (hle r hrS).2 z hz, r, hrS, hx, hz⟩,
          isWalk_singleton.2 ⟨rfl, rfl, (hle r hrS).2 z hz, (hle r hrS).2 z hz, r, hrS, hz, hz⟩⟩⟩
    | @tail b e _ hbe ih =>
      obtain ⟨w, hwb, hwe⟩ := sharesLabel_iff.1 hbe.2
      exact fun x hx z hz => exists_walk_of_sameMember
        ⟨(hle e hbe.1).2 w hwe, (hle e hbe.1).2 z hz, e, hbe.1, hwe, hz⟩ (ih x hx w hwb)
  obtain ⟨hvle, -, u, hu, hvu, -⟩ := id hv
  obtain ⟨hale, -, u', hu', hau, -⟩ := id ha
  have h1 := mem_colourComponent hu hvu hvle hvb
  have h2 := mem_colourComponent hu' hau hale hab
  rw [hbr] at h1 h2
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil r fun h => by simpa [h] using (hle r hrS).1
  obtain ⟨l, hl⟩ := key u h1 x hx v hvu
  obtain ⟨l', hl'⟩ := key u' h2 x hx a hau
  exact ⟨_, (isWalk_append (isWalk_reverse hl).1 hl').1⟩

/-- Labels joined on the sides of the banded list have one colour. -/
theorem colours_eq_of_bandedWalk {x y : ℕ} {l : List ℕ}
    (h : isWalk (bandedInput D).sides x y l) :
    (colours D).getD x 0 = (colours D).getD y 0 := by
  induction h using walk_induction with
  | base hb => rfl
  | step a z w ha haz hw ih =>
    obtain ⟨-, -, u, hu, hau, hzu⟩ := haz
    exact (colours_eq_of_side (isTetrahedronList_bandedList hP hB) hu hau hzu).trans ih

/-- **A path in a colour lifts to the class of a label of the colour.** -/
theorem exists_path_classSpace {v : ℕ} {hv : SameMember (bandedInput D).sides v v}
    {b : Fin (colourComponents D).length} (hvb : (colours D).getD v 0 = b) {w : ℕ}
    (hw : SameMember (D.1.1, classList D.1.1 (sideList (bandedList D)) v) w w)
    {p : tetrahedraSpace (bandedList D)}
    (δ : Path ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv)) p)
    (hδ : ∀ t, δ t ∈ colourSet D b)
    (hp : (p.1 : Fin (D.1.1 + 1) → ℝ) = (labelVertex hw).1) :
    ∃ δ' : Path ((bandedInput D).classVertex hv) (labelVertex hw),
      ∀ t, (bandedInput D).classToSpace v (δ' t) = δ t := by
  have hmem : ∀ t, ((δ t).1 : Fin (D.1.1 + 1) → ℝ) ∈
      classSpace D.1.1 (sideList (bandedList D)) v := fun t => by
    obtain ⟨k, hk, hpk⟩ :=
      (NormalSurfaces.Haken.mem_tetrahedraSpace_iff (d := (D.1.1, sideList (bandedList D)))).1
        (hδ t).1
    obtain ⟨z, hz⟩ := exists_ne_zero_of_mem_closedFace hpk
    have hzk : (z : ℕ) ∈ k := label_mem_of_ne_zero hpk hz
    refine (NormalSurfaces.Haken.mem_tetrahedraSpace_iff
      (d := (D.1.1, classList D.1.1 (sideList (bandedList D)) v))).2
      ⟨k, mem_classList.2 ⟨hk, z, hzk, exists_walk_of_colours hP hB hv
        ⟨Nat.le_of_lt_succ z.2, Nat.le_of_lt_succ z.2, k, hk, hzk, hzk⟩ hvb
        ((hδ t).2 z hz)⟩, hpk⟩
  exact ⟨{ toFun := fun t => ⟨_, hmem t⟩
           continuous_toFun := (continuous_subtype_val.comp δ.continuous).subtype_mk _
           source' := Subtype.ext (congrArg (fun p => p.1) δ.source)
           target' := Subtype.ext ((congrArg (fun p => p.1) δ.target).trans hp) },
    fun t => rfl⟩

omit hB in
/-- A member of a component is in a member of the banded list. -/
theorem exists_banded_superset {r : List ℕ} (hr : r ∈ tetraList D.1) {u : List ℕ}
    (hu : u ∈ sideList (pieceAt D r)) : ∃ M ∈ (bandedList D).2, u ⊆ M := by
  obtain ⟨k, hk, huk⟩ := exists_superset_of_mem_sideList hu
  obtain ⟨M, hM, hmem, -, -⟩ := exists_member_of_mem_tetraList hP
    (mem_of_mem_componentList (d := (D.1.1, tetraList D.1)) hr hk)
  exact ⟨M, List.mem_append_left _ hM, fun x hx => (hmem x).1 (huk hx)⟩

variable {v : ℕ} {hv : SameMember (bandedInput D).sides v v}
  (q : ∀ p, Path ((bandedInput D).classVertex hv) p) {y : tetrahedraSpace (bandedList D)}
  {γ : Path y ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv))}
  {c : FundamentalGroup _ ((bandedInput D).classVertex hv) →* Multiplicative ℤ}
  (hc : ∀ p, pathHom ((bandedInput D).classToSpace v) _ γ p = 1 → c p = 1)
include hc

omit hP hB in
/-- The values on the labels are additive on three labels of one tetrahedron. -/
theorem colourValue_add {M : List ℕ} (hM : M ∈ (bandedList D).2) {a b e : ℕ} (ha : a ∈ M)
    (hb : b ∈ M) (he : e ∈ M) (hab : SameMember (bandedInput D).sides a b)
    (hbe : SameMember (bandedInput D).sides b e) (hae : SameMember (bandedInput D).sides a e) :
    (c (classLabel q a b)).toAdd + (c (classLabel q b e)).toAdd =
      (c (classLabel q a e)).toAdd := by
  by_cases hr : ∃ l, isWalk (bandedInput D).sides v a l
  · have h12 := sameMember_classList hab hr
    have h13 := sameMember_classList hae hr
    have h23 := sameMember_classList hbe (exists_walk_of_sameMember hab hr)
    simp only [classLabel, dif_pos h12, dif_pos h23, dif_pos h13]
    rw [← toAdd_mul]
    refine congrArg Multiplicative.toAdd ?_
    show ((closedUpTransport q).map c).toFun (stepPath h12) *
      ((closedUpTransport q).map c).toFun (stepPath h23) =
        ((closedUpTransport q).map c).toFun (stepPath h13)
    rw [← PathTransport.map_trans]
    refine toFun_eq_of_homotopic_map ((bandedInput D).classToSpace v) γ q hc ?_
    rw [Path.map_trans]
    have k12 : SameMember (bandedList D) a b := ⟨hab.1, hab.2.1, M, hM, ha, hb⟩
    have k23 : SameMember (bandedList D) b e := ⟨hbe.1, hbe.2.1, M, hM, hb, he⟩
    have k13 : SameMember (bandedList D) a e := ⟨hae.1, hae.2.1, M, hM, ha, he⟩
    exact (homotopic_iff_labelTransport.2 (by
      rw [(labelTransport _).map_trans, labelTransport_stepPath, labelTransport_stepPath,
        labelTransport_stepPath]
      exact stepVal_mul hM ha hb he hab.1 hab.2.1 hae.2.1) :
      ((stepPath k12).trans (stepPath k23)).Homotopic (stepPath k13))
  · have hne : ∀ p p', SameMember (bandedInput D).sides a p →
        ¬ SameMember (D.1.1, classList D.1.1 (sideList (bandedList D)) v) p p' :=
      fun p p' hap h => hr (exists_walk_of_sameMember hap.symm
        (exists_walk_of_sameMember_classList h))
    rw [toAdd_classLabel_eq_zero q c (hne a b hab.left), toAdd_classLabel_eq_zero q c (hne b e hab),
      toAdd_classLabel_eq_zero q c (hne a e hab.left), add_zero]

/-- The values on the labels are a cocycle of the prisms. -/
theorem colourValue_prism {s : List ℕ} (hs : s ∈ D.2.1) {M : List ℕ} (hM : M ∈ prism s) {a b e : ℕ}
    (ha : a ∈ M) (hb : b ∈ M) (he : e ∈ M) :
    (c (classLabel q a b)).toAdd + (c (classLabel q b e)).toAdd =
      (c (classLabel q a e)).toAdd := by
  have hmem : M ∈ (bandedList D).2 := List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, hM⟩)
  have hle := ((isTetrahedronList_bandedList hP hB) M hmem).2.2
  have hsame : ∀ x ∈ M, ∀ z ∈ M, SameMember (bandedInput D).sides x z := fun x hx z hz => by
    obtain ⟨u, hu, h⟩ := exists_side_of_prism hP hB hs ⟨M, hM, hx, hz⟩
    exact ⟨(hle x hx).2, (hle z hz).2, u, hu, h⟩
  exact colourValue_add q hc hmem ha hb he (hsame a ha b hb) (hsame b hb e he)
    (hsame a ha e he)

variable {r : List ℕ} (hr : r ∈ tetraList D.1)
include hr

/-- The values on the labels are a cocycle of the sides of a component. -/
theorem isMemberCocycle_colourValue :
    IsMemberCocycle (pieceOf D r).sides fun a b => (c (classLabel q a b)).toAdd := by
  intro m hm a ha b hb e he h1 h2 h3
  obtain ⟨M, hM, hsub⟩ := exists_banded_superset hP hr hm
  exact colourValue_add q hc hM (hsub ha) (hsub hb) (hsub he)
    (sameMember_bandedSides hP hB hr ⟨h1, h2, m, hm, ha, hb⟩)
    (sameMember_bandedSides hP hB hr ⟨h2, h3, m, hm, hb, he⟩)
    (sameMember_bandedSides hP hB hr ⟨h1, h3, m, hm, ha, he⟩)

omit hc in
/-- Off the colour the values vanish along walks of a component. -/
theorem walkSum_eq_zero_of_not_reached {u z : ℕ} {l : List ℕ}
    (hl : isWalk (pieceOf D r).sides u z l) (hu : ¬ ∃ m, isWalk (bandedInput D).sides v u m) :
    walkSum (fun a b => (c (classLabel q a b)).toAdd) l = 0 := by
  refine (walkSum_congr (c := fun _ _ => (0 : ℤ)) hl fun a b hab => ?_).trans (by simp [walkSum])
  rintro ⟨m, hm⟩
  have hnot : ¬ SameMember (D.1.1, classList D.1.1 (sideList (bandedList D)) v) a b := fun h => by
    obtain ⟨m', hm'⟩ := exists_walk_of_sameMember_classList h
    exact hu ⟨_, (isWalk_append hm'
      (isWalk_reverse (isWalk_mono (sameMember_bandedSides hP hB hr) hm)).1).1⟩
  exact toAdd_classLabel_eq_zero q c hnot

/-- A component with simply connected space has no sums along its closed walks. -/
theorem walkSum_eq_zero_of_simplyConnected
    [SimplyConnectedSpace (tetrahedraSpace (pieceAt D r))] {u : ℕ} {l : List ℕ}
    (hl : isWalk (pieceOf D r).sides u u l) :
    walkSum (fun a b => (c (classLabel q a b)).toAdd) l = 0 := by
  by_cases hu : ∃ m, isWalk (bandedInput D).sides v u m
  swap
  · exact walkSum_eq_zero_of_not_reached hP hB q hr hl hu
  have hl' := isWalk_classList (isWalk_mono (sameMember_bandedSides hP hB hr) hl) hu
  obtain ⟨P, P', he, -, hP'⟩ := exists_walkPaths hl hl'
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_zero, ofAdd_walkSum_classLabel q c hP', ← PathTransport.map_refl
    ((closedUpTransport q).map c) (labelVertex (sameMember_left hl'))]
  refine toFun_eq_of_homotopic_map _ γ q hc ?_
  let f := (pieceToBanded hP hr).comp (pieceOf D r).sideInclusion
  have h := (SimplyConnectedSpace.paths_homotopic
    (P.map (pieceOf D r).sideInclusion.continuous) (Path.refl _)).map (pieceToBanded hP hr)
  have h1 : (P.map (pieceOf D r).sideInclusion.continuous).map
      (pieceToBanded hP hr).continuous =
      P'.map ((bandedInput D).classToSpace v).continuous :=
    Path.ext (funext fun t => Subtype.ext (he t))
  refine h1.symm ▸ (h.trans ?_)
  exact Path.Homotopic.refl _

/-- The pairing of the values vanishes on a simply connected component. -/
theorem pairing_colourValue_eq_zero [SimplyConnectedSpace (tetrahedraSpace (pieceAt D r))]
    (hs : isSigned (bandedList D) D.2.2.1 = true)
    {e : FundamentalGroup _ ((bandedInput D).classVertex hv) →* Multiplicative ℤ}
    (he : ∀ p, pathHom ((bandedInput D).classToSpace v) _ γ p = 1 → e p = 1) :
    pairing (tetraList (pieceAt D r)) (signsOn D (pieceAt D r)) (sideList (pieceAt D r))
      (fun a b => (c (classLabel q a b)).toAdd) (fun a b => (e (classLabel q a b)).toAdd) = 0 := by
  have hU : ∀ u ∈ sideList (pieceAt D r), u.length = 3 ∧ ∀ w ∈ u, w ≤ D.1.1 := fun u hu =>
    have h := (mem_sideList_iff (isTetrahedronList_pieceAt hP hr)).1 hu
    ⟨h.2.1, h.2.2.1⟩
  have h0 : IsMemberCocycle (pieceOf D r).sides fun _ _ => 0 := fun _ _ _ _ _ _ _ _ _ _ _ =>
    by simp
  rw [pairing_congr_of_walkSum (n := D.1.1) hU (boundsTest_piece hP hB hs hr) h0
    (isMemberCocycle_colourValue hP hB q hc hr) h0 (isMemberCocycle_colourValue hP hB q he hr)
    (fun u l hl => by
      rw [walkSum_eq_zero_of_simplyConnected hP hB q hc hr hl]
      simp [walkSum])
    (fun u l hl => by
      rw [walkSum_eq_zero_of_simplyConnected hP hB q he hr hl]
      simp [walkSum])]
  simp [pairing, chainEval, cupValue]

omit hc in
/-- On a class of another colour the values vanish. -/
theorem classPart_colourValue_eq_zero {w : ℕ} {b : Fin (colourComponents D).length}
    (hb : (colours D).getD v 0 = b) (hw : (colours D).getD w 0 ≠ b) :
    classPart (pieceOf D r).sides w (fun a b => (c (classLabel q a b)).toAdd) =
      fun _ _ => 0 := by
  funext a a'
  rw [classPart]
  split_ifs with h
  · obtain ⟨-, l, hl⟩ := h
    have hnot : ¬ SameMember (D.1.1, classList D.1.1 (sideList (bandedList D)) v) a a' :=
      fun ha => by
        obtain ⟨m, hm⟩ := exists_walk_of_sameMember_classList ha
        exact hw ((colours_eq_of_isWalk hB hP hr hl).trans
          ((colours_eq_of_bandedWalk hP hB hm).symm.trans hb))
    exact toAdd_classLabel_eq_zero q c hnot
  · rfl

omit hc in
/-- **On a class of the colour** the sums along closed walks are those of a homomorphism with the
same values on loops with the same images. -/
theorem walkSum_classPart_colourValue {w : ℕ} (hw : SameMember (pieceOf D r).sides w w)
    {b : Fin (colourComponents D).length} (hvb : (colours D).getD v 0 = b)
    (hwb : (colours D).getD w 0 = b) (qp : ∀ p, Path ((pieceOf D r).classVertex hw) p)
    (δ : Path ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv))
      (pieceToBanded hP hr ((pieceOf D r).classToSpace w ((pieceOf D r).classVertex hw))))
    (hδ : ∀ t, δ t ∈ colourSet D b)
    {cp : FundamentalGroup _ ((pieceOf D r).classVertex hw) →* Multiplicative ℤ}
    (hcp : ∀ g p, pathHom ((pieceToBanded hP hr).comp ((pieceOf D r).classToSpace w)) _
        (γ.trans δ) g = pathHom ((bandedInput D).classToSpace v) _ γ p → cp g = c p)
    {u : ℕ} {l : List ℕ} (hl : isWalk (pieceOf D r).sides u u l) :
    walkSum (classPart (pieceOf D r).sides w fun a b => (c (classLabel q a b)).toAdd) l =
      walkSum (fun a b => (cp (classLabel qp a b)).toAdd) l := by
  have hmono : ∀ {x z : ℕ}, SameMember (pieceOf D r).sides x z →
      SameMember (bandedInput D).sides x z := sameMember_bandedSides hP hB hr
  by_cases hu : ∃ m, isWalk (pieceOf D r).sides w u m
  swap
  · have hnot : ∀ {a m}, isWalk (pieceOf D r).sides u a m →
        ¬ ∃ m', isWalk (pieceOf D r).sides w a m' := fun {a m} hm ⟨m', hm'⟩ =>
      hu ⟨_, (isWalk_append hm' (isWalk_reverse hm).1).1⟩
    refine (walkSum_congr (c := fun _ _ => (0 : ℤ)) hl fun a a' _ => ?_).trans
      (walkSum_congr (c := fun _ _ => (0 : ℤ)) hl fun a a' _ => ?_).symm
    · rintro ⟨m, hm⟩
      rw [classPart, if_neg fun h => hnot hm h.2]
    · rintro ⟨m, hm⟩
      have : ¬ SameMember (D.1.1, classList D.1.1 (sideList (pieceAt D r)) w) a a' := fun h =>
        hnot hm (exists_walk_of_sameMember_classList h)
      exact toAdd_classLabel_eq_zero qp cp this
  obtain ⟨m, hm⟩ := hu
  refine (walkSum_congr hl fun a a' haa' ⟨m', hm'⟩ => ?_).trans ?_ (b := walkSum
    (fun a b => (c (classLabel q a b)).toAdd) l)
  · rw [classPart, if_pos ⟨haa', _, (isWalk_append hm hm').1⟩]
  -- the class of the label in the colour
  have hwv := exists_walk_of_colours hP hB hv (hmono hw) hvb hwb
  have hw0 : ∃ k, isWalk (pieceOf D r).sides w w k := ⟨_, isWalk_singleton.2 ⟨rfl, rfl, hw⟩⟩
  obtain ⟨P₀, P₀', he₀, -, -⟩ := exists_walkPaths (isWalk_classList hm hw0)
    (isWalk_classList (isWalk_mono hmono hm) hwv)
  obtain ⟨P, P', he, hPv, hP'v⟩ := exists_walkPaths (isWalk_classList hl ⟨m, hm⟩)
    (isWalk_classList (isWalk_mono hmono hl)
      (hwv.elim fun k hk => ⟨_, (isWalk_append hk (isWalk_mono hmono hm)).1⟩))
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_walkSum_classLabel q c hP'v, ofAdd_walkSum_classLabel qp cp hPv]
  let L := (P₀.trans P).trans P₀.symm
  let L' := (P₀'.trans P').trans P₀'.symm
  have heL : ∀ t, (L t : Fin (D.1.1 + 1) → ℝ) = L' t := fun t => by
    simp only [L, L', Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [he₀ _, he _, he₀ _]
  obtain ⟨δ', hδ'⟩ := exists_path_classSpace hP hB hvb (sameMember_classList (hmono hw) hwv) δ hδ
    rfl
  have hkey := hcp _ _ (pathHom_eq_of_lifts ((bandedInput D).classToSpace v)
    ((pieceToBanded hP hr).comp ((pieceOf D r).classToSpace w)) γ δ' L' δ L hδ'
    fun t => Subtype.ext (heL t))
  rw [apply_mulEquivOfPath q c δ' L', ← DFunLike.congr_fun
    (loopValueHom_map_closedUpTransport qp cp) (FundamentalGroup.fromPath _)] at hkey
  replace hkey := inv_injective ((loopValueHom_mk _ L).symm.trans hkey)
  exact ((toFun_conj _ P₀ P).symm.trans (hkey.trans (toFun_conj _ P₀' P'))).symm

end DiscDatum

namespace DiscDatum

variable {D : DiscDatum} (hP : IsTetrahedronList D.1) (hB : isBands D.1 D.2.1 = true)
include hP hB

/-- **The pairing on a colour is the sum over the classes of the pieces of that colour.** -/
theorem cupPairing_colour_eq_sum (hs : isSigned (bandedList D) D.2.2.1 = true)
    (hball : ∀ r ∈ componentStarts (D.1.1, tetraList D.1), isBallLike (pieceAt D r) = true →
      Nonempty (tetrahedraSpace (pieceAt D r) ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {r : Fin (pieceLists D).length → List ℕ} (hrT : ∀ i, r i ∈ tetraList D.1)
    (hr : ∀ i, (pieceLists D)[i] = pieceAt D (r i))
    {k : Fin (pieceLists D).length → ℕ} {w : ∀ i, Fin (k i) → ℕ}
    (hw : ∀ i j, SameMember (pieceOf D (r i)).sides (w i j) (w i j))
    (hall : ∀ i v, SameMember (pieceOf D (r i)).sides v v →
      ∃! j, ∃ l, isWalk (pieceOf D (r i)).sides (w i j) v l)
    {b : Fin (colourComponents D).length} {v : ℕ} (hv : SameMember (bandedInput D).sides v v)
    (hb : (colours D).getD v 0 = b)
    (q : ∀ p, Path ((bandedInput D).classVertex hv) p) {y : tetrahedraSpace (bandedList D)}
    (γ : Path y ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv)))
    (qp : ∀ i j p, Path ((pieceOf D (r i)).classVertex (hw i j)) p)
    (δ : ∀ i j, Path ((bandedInput D).classToSpace v ((bandedInput D).classVertex hv))
      (pieceToBanded hP (hrT i) ((pieceOf D (r i)).classToSpace (w i j)
        ((pieceOf D (r i)).classVertex (hw i j)))))
    (hδ : ∀ i j, (colours D).getD (w i j) 0 = b → ∀ t, δ i j t ∈ colourSet D b)
    {c e : FundamentalGroup _ ((bandedInput D).classVertex hv) →* Multiplicative ℤ}
    (hc : ∀ p, pathHom ((bandedInput D).classToSpace v) _ γ p = 1 → c p = 1)
    (he : ∀ p, pathHom ((bandedInput D).classToSpace v) _ γ p = 1 → e p = 1)
    {cp ep : ∀ i j, FundamentalGroup _ ((pieceOf D (r i)).classVertex (hw i j)) →*
      Multiplicative ℤ}
    (hcp : ∀ i j, (colours D).getD (w i j) 0 = b → ∀ g p,
      pathHom ((pieceToBanded hP (hrT i)).comp ((pieceOf D (r i)).classToSpace (w i j))) _
          (γ.trans (δ i j)) g =
        pathHom ((bandedInput D).classToSpace v) _ γ p → cp i j g = c p)
    (hep : ∀ i j, (colours D).getD (w i j) 0 = b → ∀ g p,
      pathHom ((pieceToBanded hP (hrT i)).comp ((pieceOf D (r i)).classToSpace (w i j))) _
          (γ.trans (δ i j)) g =
        pathHom ((bandedInput D).classToSpace v) _ γ p → ep i j g = e p) :
    cupPairing (tetraList (bandedList D)) D.2.2.1 (sideList (bandedList D)) (classLabel q) c e =
      ∑ i, ∑ j, if (colours D).getD (w i j) 0 = b then
        cupPairing (tetraList (pieceAt D (r i))) (signsOn D (pieceAt D (r i)))
          (sideList (pieceAt D (r i))) (classLabel (qp i j)) (cp i j) (ep i j) else 0 := by
  rw [cupPairing_eq_pairing, pairing_bandedList_eq_sum_pieces hP hB hs
    (C := fun x y => (c (classLabel q x y)).toAdd) (E := fun x y => (e (classLabel q x y)).toAdd)
    (fun s hs M hM a ha b hb e' he' => colourValue_prism hP hB q hc hs hM ha hb he')
    (fun s hs M hM a ha b hb e' he' => colourValue_prism hP hB q he hs hM ha hb he') ?_]
  swap
  · intro r' hr' hb'
    obtain ⟨h⟩ := hball r' hr' hb'
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have : ContractibleSpace (tetrahedraSpace (pieceAt D r')) :=
      h.toHomotopyEquiv.contractibleSpace
    exact pairing_colourValue_eq_zero hP hB q hc (mem_of_mem_componentStarts hr') hs he
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr i]
  have hU : ∀ u ∈ sideList (pieceAt D (r i)), u.length = 3 ∧ ∀ w ∈ u, w ≤ D.1.1 := fun u hu =>
    have h := (mem_sideList_iff (isTetrahedronList_pieceAt hP (hrT i))).1 hu
    ⟨h.2.1, h.2.2.1⟩
  rw [pairing_eq_sum_classPart (n := D.1.1) hU (w i) (hall i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [cupPairing_eq_pairing]
    exact pairing_congr_of_walkSum hU (boundsTest_piece hP hB hs (hrT i))
      (isMemberCocycle_classLabel _ _)
      ((isMemberCocycle_colourValue hP hB q hc (hrT i)).classPart _)
      (isMemberCocycle_classLabel _ _)
      ((isMemberCocycle_colourValue hP hB q he (hrT i)).classPart _)
      (fun u l hl => walkSum_classPart_colourValue hP hB q (hrT i) (hw i j) hb hj (qp i j)
        (δ i j) (hδ i j hj) (hcp i j hj) hl)
      (fun u l hl => walkSum_classPart_colourValue hP hB q (hrT i) (hw i j) hb hj (qp i j)
        (δ i j) (hδ i j hj) (hep i j hj) hl)
  · rw [classPart_colourValue_eq_zero hP hB q (hrT i) hb hj,
      classPart_colourValue_eq_zero hP hB q (hrT i) hb hj]
    simp [pairing, chainEval, cupValue]

end DiscDatum

end LowDimensionalTopology

end
