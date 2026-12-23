/-
The lakes of a part counted by their vertices, darts and regions.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CapEuler
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Part
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.UsefulRestrict

/-!
# The Euler characteristic of the lakes

When the caps are apart and every vertex is one point of the boundary, the Euler characteristic of
the lakes is the number of their vertices, less half that of their darts, plus that of their
regions. For a part of another complex these are counted among the darts of its image.

## Main results

* `PatternedComplex.two_mul_lakeEuler`, `PatternedComplex.two_mul_lakeEuler_of_isPartMap`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable {C : PatternedComplex}

/-- **The Euler characteristic of the lakes from vertices, darts and regions.** -/
theorem two_mul_lakeEuler (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) :
    2 * C.lakeEuler =
      2 * (Nat.card (Quotient (C.vertexSetoid.comap
          (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) : ℤ) -
        Nat.card {d // C.kind d = .lake} +
        2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
          (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) := by
  classical
  have hS := (isFlagSurface_lake (C := C) hsep).1
  have hnext : ∀ d, C.kind d = .lake → C.kind (C.next d) = .lake := fun d h => by
    rw [next_apply, C.kind_next, h]
  let tail : C.LakeFlag → {d // C.kind d = .lake} :=
    fun φ => if φ.2 then ⟨C.next φ.1.1, hnext _ φ.1.2⟩ else φ.1
  have htail : ∀ φ, C.tailDart φ.toBoundary = (tail φ).1 := fun φ => by
    obtain ⟨d, _ | _⟩ := φ <;> rfl
  -- vertices
  have hV : numCircles C.lakeCornerPerm C.lakeMatePerm =
      Nat.card (Quotient (C.vertexSetoid.comap
        (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) := by
    have hto : ∀ φ ψ, circleSetoid C.lakeCornerPerm C.lakeMatePerm φ ψ →
        circleSetoid C.cornerPerm C.matePerm φ.toBoundary ψ.toBoundary := fun φ ψ h =>
      (circleSetoid_le (r := (circleSetoid C.cornerPerm C.matePerm).comap LakeFlag.toBoundary)
        (fun φ => by
          have := circleSetoid_left C.cornerPerm C.matePerm φ.toBoundary
          obtain ⟨d, _ | _⟩ := φ <;> exact this)
        fun φ => by
          have := circleSetoid_right C.cornerPerm C.matePerm φ.toBoundary
          rw [Setoid.comap_rel, lakeMatePerm_apply hsep]
          exact this) h
    refine card_quotient_eq_of_maps tail (fun d => (d, false)) (fun φ ψ h => ?_) (fun d e h => ?_)
      (fun d => Setoid.refl' _ _) fun φ => ?_
    · rw [Setoid.comap_rel, ← htail, ← htail]
      exact vertexSetoid_tailDart (hto _ _ h)
    · exact circleSetoid_lake_of_vertexSetoid hsep hreg h
    · obtain ⟨d, _ | _⟩ := φ
      · exact Setoid.refl' _ _
      · exact Setoid.symm' _ (circleSetoid_left C.lakeCornerPerm C.lakeMatePerm (d, true))
  -- edges
  have hE : 4 * numCircles C.lakeEndPerm C.lakeMatePerm =
      2 * Nat.card {d // C.kind d = .lake} := by
    rw [← hS.card_eq_four_mul, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool),
      Fintype.card_bool, mul_comm]
  -- regions
  have hF : numCircles C.lakeEndPerm C.lakeCornerPerm =
      Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
        (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) := by
    refine card_quotient_eq_of_maps (fun φ => φ.1) (fun d => (d, false)) (fun φ ψ h => ?_)
      (fun d e h => ?_) (fun d => Setoid.refl' _ _) fun φ => ?_
    · refine (circleSetoid_le (α := C.lakeEndPerm) (τ := C.lakeCornerPerm)
        (r := (Perm.SameCycle.setoid C.next).comap fun φ : C.LakeFlag => φ.1.1)
        (fun φ => Perm.SameCycle.refl C.next φ.1.1) (fun φ => ?_)) h
      obtain ⟨d, _ | _⟩ := φ
      · exact ⟨-1, by rw [zpow_neg, zpow_one]; rfl⟩
      · exact (Perm.SameCycle.refl C.next d.1).apply_right
    · obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (h : C.next.SameCycle d.1 e.1)
      clear h
      induction n generalizing e with
      | zero =>
        obtain rfl : d = e := Subtype.ext hn
        exact Setoid.refl' _ _
      | succ n ih =>
        have hk : C.kind ((C.next ^ n) d.1) = .lake := by
          have h' : C.SameRegion d.1 ((C.next ^ n) d.1) := ⟨n, by rw [zpow_natCast]⟩
          rw [C.kind_eq_of_sameRegion h', d.2]
        obtain rfl : (⟨C.next ((C.next ^ n) d.1), hnext _ hk⟩ : {d // C.kind d = .lake}) = e :=
          Subtype.ext (by rw [← hn, pow_succ']; rfl)
        refine Setoid.trans' _ (ih ⟨_, hk⟩ rfl) (Setoid.trans' _
          (circleSetoid_left C.lakeEndPerm C.lakeCornerPerm (⟨_, hk⟩, false)) ?_)
        exact circleSetoid_right C.lakeEndPerm C.lakeCornerPerm (⟨_, hk⟩, true)
    · obtain ⟨d, _ | _⟩ := φ
      · exact Setoid.refl' _ _
      · exact circleSetoid_left C.lakeEndPerm C.lakeCornerPerm (d, false)
  rw [lakeEuler, eulerChar, hV, hF]
  omega

variable {X : PatternedComplex} {f : Fin X.size → Fin C.size}

/-- Regions correspond along a part map. -/
theorem IsPartMap.sameRegion_iff (hf : IsPartMap f) (i j : Fin X.size) :
    C.SameRegion (f i) (f j) ↔ X.SameRegion i j := by
  have key : ∀ n : ℕ, (C.next ^ n) (f i) = f ((X.next ^ n) i) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, ih, hf.next]; rfl
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq h
    exact ⟨n, by rw [zpow_natCast]; exact hf.injective ((key n).symm.trans hn)⟩
  · intro h
    obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
    exact ⟨n, by rw [zpow_natCast, key]⟩

/-- Vertices correspond along a part map. -/
theorem IsPartMap.vertexSetoid_iff (hf : IsPartMap f) (i j : Fin X.size) :
    C.vertexSetoid (f i) (f j) ↔ X.vertexSetoid i j := by
  refine eqvGen_iff_of_saturated f hf.injective ?_ ?_ ?_ i j
  · rintro a b (rfl | ⟨hk, rfl⟩)
    · exact Or.inl (hf.rot a).symm
    · exact Or.inr ⟨(hf.kind a).trans hk, by rw [← hf.next, hf.glue]⟩
  · rintro a v (rfl | ⟨hk, rfl⟩)
    · exact ⟨_, (hf.rot a).symm, Or.inl rfl⟩
    · exact ⟨_, by rw [← hf.next, hf.glue], Or.inr ⟨(hf.kind a).symm.trans hk, rfl⟩⟩
  · rintro u b (e | ⟨hk, e⟩)
    · have hu : u = f (X.rot (X.rot b)) := by rw [← hf.rot, ← hf.rot, e, C.rot_rot_rot]
      subst hu
      exact ⟨_, rfl, Or.inl (X.rot_rot_rot b).symm⟩
    · have hu : u = f (X.glue (X.next.symm b)) := by
        rw [← hf.glue]
        refine (C.glue_glue u).symm.trans (congrArg C.glue (C.next.injective ?_))
        rw [← e, hf.next, Equiv.apply_symm_apply]
      subst hu
      exact ⟨_, rfl, Or.inr ⟨(hf.kind _).symm.trans hk, by
        rw [X.glue_glue, Equiv.apply_symm_apply]⟩⟩

/-- **The count along a part map**, among the darts of its image. -/
theorem two_mul_lakeEuler_of_isPartMap (hf : IsPartMap f) {N : Finset (Fin C.size)}
    (hN : ∀ d, d ∈ N ↔ ∃ x, f x = d) (hsep : X.HasSeparateCaps) (hreg : X.HasRegularVertices) :
    2 * X.lakeEuler =
      2 * (Nat.card (Quotient (C.vertexSetoid.comap
          (Subtype.val : {d // d ∈ N ∧ C.kind d = .lake} → Fin C.size))) : ℤ) -
        Nat.card {d // d ∈ N ∧ C.kind d = .lake} +
        2 * Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
          (Subtype.val : {d // d ∈ N ∧ C.kind d = .lake} → Fin C.size))) := by
  rw [two_mul_lakeEuler hsep hreg]
  let g : {i // X.kind i = .lake} → {d // d ∈ N ∧ C.kind d = .lake} :=
    fun i => ⟨f i.1, (hN _).2 ⟨i.1, rfl⟩, (hf.kind i.1).trans i.2⟩
  have hg : Function.Bijective g := ⟨fun i j e =>
    Subtype.ext (hf.injective (congrArg Subtype.val e)), fun d => by
      obtain ⟨i, hi⟩ := (hN _).1 d.2.1
      exact ⟨⟨i, by rw [← hf.kind, hi]; exact d.2.2⟩, Subtype.ext hi⟩⟩
  rw [Nat.card_eq_of_bijective g hg,
    Nat.card_congr (Quotient.congr (ra := X.vertexSetoid.comap Subtype.val)
      (rb := C.vertexSetoid.comap Subtype.val) (Equiv.ofBijective g hg)
      fun i j => (hf.vertexSetoid_iff i.1 j.1).symm),
    Nat.card_congr (Quotient.congr
      (ra := (Perm.SameCycle.setoid X.next).comap Subtype.val)
      (rb := (Perm.SameCycle.setoid C.next).comap Subtype.val) (Equiv.ofBijective g hg)
      fun i j => (hf.sameRegion_iff i.1 j.1).symm)]

end NormalSurfaces.Knottedness.PatternedComplex
