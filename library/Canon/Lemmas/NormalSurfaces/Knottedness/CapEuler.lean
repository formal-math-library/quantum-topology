/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Cap
import Canon.Lemmas.NormalSurfaces.Knottedness.CutSphere

/-!
# The faces of a cap by its marks

The lakes of a part whose caps are apart are a closed surface. Cutting it along marks that meet at
most in threes adds half a face for each of their branch points, so the Euler characteristic that
the test of a cap asks for follows from that of the surface and the branch points.

## Main definitions

* `PatternedComplex.lakeMatePerm`: changing the lake across any edge.
* `PatternedComplex.lakeEuler`: the Euler characteristic of the lakes sewn along all their edges.

## Main results

* `PatternedComplex.six_mul_slitEuler_of_join`, `PatternedComplex.six_mul_slitEuler`: the count.
* `PatternedComplex.slitEuler_of_branches`: on a sphere the value that the test asks for.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

variable (C : PatternedComplex)

/-- Changing the lake across an edge. -/
noncomputable def lakeMatePerm : Perm C.LakeFlag :=
  let g : C.LakeFlag → C.LakeFlag := fun φ =>
    if h : C.kind (C.boundaryMate φ.1.1) = .lake then (⟨C.boundaryMate φ.1.1, h⟩, !φ.2) else φ
  have hg : Function.Involutive g := fun φ => by
    by_cases h : C.kind (C.boundaryMate φ.1.1) = .lake
    · simp [g, h, boundaryMate_boundaryMate, φ.1.2]
    · simp [g, h]
  hg.toPerm g

/-- The Euler characteristic of the lakes sewn along all their edges. -/
noncomputable def lakeEuler : ℤ :=
  eulerChar C.lakeEndPerm C.lakeCornerPerm C.lakeMatePerm

variable {C}

/-- The mate of a flag of a lake when the caps are apart. -/
theorem lakeMatePerm_apply (hsep : C.HasSeparateCaps) (φ : C.LakeFlag) :
    C.lakeMatePerm φ = (⟨C.boundaryMate φ.1.1, hsep _ φ.1.2⟩, !φ.2) :=
  dif_pos (hsep _ φ.1.2)

/-- With the caps apart the lakes are a closed surface, and cut along marks one with boundary. -/
theorem isFlagSurface_lake (hsep : C.HasSeparateCaps) :
    IsFlagSurface C.lakeEndPerm C.lakeCornerPerm C.lakeMatePerm ∧
      IsBorderedSurface C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm := by
  have hne : ∀ φ : C.LakeFlag, C.kind φ.1.1 ≠ .glued := fun φ => by rw [φ.1.2]; decide
  have h₀ : ∀ φ : C.LakeFlag, C.lakeEndPerm φ = (φ.1, !φ.2) := fun _ => rfl
  have h₀i : ∀ φ, C.lakeEndPerm (C.lakeEndPerm φ) = φ := fun φ => by simp [h₀]
  have h₁i : ∀ φ, C.lakeCornerPerm (C.lakeCornerPerm φ) = φ := fun φ => by
    obtain ⟨d, _ | _⟩ := φ <;>
      simp [lakeCornerPerm, Function.Involutive.toPerm, -next_apply]
  have h₁n : ∀ φ, C.lakeCornerPerm φ ≠ φ := fun φ e => by
    obtain ⟨d, _ | _⟩ := φ <;> exact Bool.noConfusion (congrArg Prod.snd e)
  have hpos : ∀ (φ : C.LakeFlag)
      (h : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake),
      C.slitMatePerm φ = (⟨C.boundaryMate φ.1.1, h.2⟩, !φ.2) := fun φ h => dif_pos h
  have hneg : ∀ φ : C.LakeFlag,
      ¬ (C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake) →
        C.slitMatePerm φ = φ := fun φ h => dif_neg h
  refine ⟨⟨h₀i, h₁i, fun φ => ?_, fun φ e => ?_, h₁n, fun φ e => ?_, fun φ => ?_, fun φ e => ?_⟩,
    ⟨h₀i, h₁i, fun φ => ?_, fun φ e => ?_, h₁n, fun φ => ?_, fun φ e => ?_⟩⟩
  · exact Prod.ext (Subtype.ext (by simp [lakeMatePerm_apply hsep, boundaryMate_boundaryMate]))
      (by simp [lakeMatePerm_apply hsep])
  · exact absurd (congrArg Prod.snd e) (by simp [h₀])
  · exact boundaryMate_ne (hne φ)
      (congrArg (fun ψ : C.LakeFlag => ψ.1.1) ((lakeMatePerm_apply hsep φ).symm.trans e))
  · simp [h₀, lakeMatePerm_apply hsep]
  · rw [h₀, lakeMatePerm_apply hsep] at e
    exact boundaryMate_ne (hne φ) (congrArg (fun ψ : C.LakeFlag => ψ.1.1) e).symm
  · by_cases h : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake
    · rw [hpos φ h, hpos _ ⟨(mark_boundaryMate _).trans h.1, by
        rw [boundaryMate_boundaryMate, φ.1.2]⟩]
      simp [boundaryMate_boundaryMate]
    · rw [hneg φ h, hneg φ h]
  · exact absurd (congrArg Prod.snd e) (by simp [h₀])
  · by_cases h : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake
    · rw [hpos φ h, h₀, h₀, hpos (φ.1, !φ.2) h]
    · rw [hneg φ h, h₀, hneg (φ.1, !φ.2) h]
  · rw [h₀] at e
    by_cases h : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake
    · rw [hpos φ h] at e
      exact boundaryMate_ne (hne φ) (congrArg (fun ψ : C.LakeFlag => ψ.1.1) e).symm
    · rw [hneg φ h] at e
      exact absurd (congrArg Prod.snd e) (by simp)

/-- A lake flag in the boundary. -/
def LakeFlag.toBoundary (φ : C.LakeFlag) : C.BoundaryFlag :=
  (⟨φ.1.1, by rw [φ.1.2]; decide⟩, φ.2)

/-- Flags of lakes at one vertex are at one point of the lakes. -/
theorem circleSetoid_lake_of_vertexSetoid (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    {φ ψ : C.LakeFlag}
    (h : C.vertexSetoid (C.tailDart φ.toBoundary) (C.tailDart ψ.toBoundary)) :
    circleSetoid C.lakeCornerPerm C.lakeMatePerm φ ψ := by
  let R : C.BoundaryFlag → C.BoundaryFlag → Prop := fun x y =>
    ∀ (hx : C.kind x.1.1 = .lake) (hy : C.kind y.1.1 = .lake),
      circleSetoid C.lakeCornerPerm C.lakeMatePerm (⟨x.1.1, hx⟩, x.2) (⟨y.1.1, hy⟩, y.2)
  suffices key : ∀ x y, circleSetoid C.cornerPerm C.matePerm x y →
      (C.kind x.1.1 = .lake ↔ C.kind y.1.1 = .lake) ∧ R x y from
    (key _ _ (hreg _ _ h)).2 φ.1.2 ψ.1.2
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · obtain ⟨⟨d, hd⟩, _ | _⟩ := x
      · refine ⟨?_, fun hx hy => ?_⟩
        · rw [cornerPerm_tail]
          show _ ↔ C.kind (C.next.symm d) = .lake
          rw [← C.kind_next (C.next.symm d), ← next_apply, Equiv.apply_symm_apply]
        · exact circleSetoid_left C.lakeCornerPerm C.lakeMatePerm (⟨d, hx⟩, false)
      · refine ⟨?_, fun hx hy => ?_⟩
        · rw [cornerPerm_head]
          show _ ↔ C.kind (C.next d) = .lake
          rw [next_apply, C.kind_next]
        · exact circleSetoid_left C.lakeCornerPerm C.lakeMatePerm (⟨d, hx⟩, true)
    · refine ⟨⟨fun hx => hsep _ hx, fun hy => ?_⟩, fun hx hy => ?_⟩
      · have := hsep _ hy
        rwa [matePerm_apply, boundaryMate_boundaryMate] at this
      · have := circleSetoid_right C.lakeCornerPerm C.lakeMatePerm (⟨x.1.1, hx⟩, x.2)
        rw [lakeMatePerm_apply hsep] at this
        exact this
  | refl x => exact ⟨Iff.rfl, fun _ _ => Setoid.refl' _ _⟩
  | symm x y _ ih => exact ⟨ih.1.symm, fun hy hx => Setoid.symm' _ (ih.2 hx hy)⟩
  | trans x y z _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hx hz =>
      Setoid.trans' _ (ih.2 hx (ih.1.1 hx)) (ih'.2 (ih.1.1 hx) hz)⟩

open scoped Classical in
/-- **The marked flags fall in fours by their edges.** -/
theorem card_markedFlags (hsep : C.HasSeparateCaps) :
    Nat.card {φ : C.LakeFlag | C.mark φ.1.1 = true} = 4 *
      Nat.card (MeetingClasses C.lakeEndPerm C.lakeMatePerm
        {φ : C.LakeFlag | C.mark φ.1.1 = true}) := by
  obtain ⟨hS, -⟩ := isFlagSurface_lake hsep
  set M : Set C.LakeFlag := {φ | C.mark φ.1.1 = true}
  have hmarkM : ∀ φ ψ, circleSetoid C.lakeEndPerm C.lakeMatePerm φ ψ → (φ ∈ M ↔ ψ ∈ M) := by
    intro φ ψ h
    refine iff_of_eq ((circleSetoid_le (α := C.lakeEndPerm) (τ := C.lakeMatePerm)
      (r := Setoid.ker fun φ => φ ∈ M) (fun φ => rfl) (fun φ => ?_)) h)
    show (C.mark φ.1.1 = true) = (C.mark (C.lakeMatePerm φ).1.1 = true)
    rw [lakeMatePerm_apply hsep, mark_boundaryMate]
  have : Fintype M := Fintype.ofFinite _
  have : Fintype (MeetingClasses C.lakeEndPerm C.lakeMatePerm M) := Fintype.ofFinite _
  let g : M → MeetingClasses C.lakeEndPerm C.lakeMatePerm M :=
    fun φ => ⟨Quotient.mk _ φ.1, φ.1, φ.2, rfl⟩
  have hfib : ∀ q, (Finset.univ.filter fun φ => g φ = q).card = 4 := by
    rintro ⟨q, φ, hφ, rfl⟩
    let a := C.lakeEndPerm
    let b := C.lakeMatePerm
    have hset : (Finset.univ.filter fun ψ => g ψ = ⟨Quotient.mk _ φ, φ, hφ, rfl⟩).map
        (Function.Embedding.subtype fun x => x ∈ M) = {φ, a φ, b φ, a (b φ)} := by
      ext ψ
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.subtype_apply, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨χ, hχ, rfl⟩
        exact (hS.circleSetoid₀₂_iff φ χ.1).1
          (Setoid.symm' _ (Quotient.exact (congrArg Subtype.val hχ)))
      · intro e
        have hc := (hS.circleSetoid₀₂_iff φ ψ).2 e
        exact ⟨⟨ψ, (hmarkM φ ψ hc).1 hφ⟩,
          Subtype.ext (Quotient.sound (Setoid.symm' _ hc)), rfl⟩
    refine (Finset.card_map (Function.Embedding.subtype fun x => x ∈ M)).symm.trans ?_
    rw [hset]
    have h1 := hS.ne₀ φ
    have h2 := hS.ne₂ φ
    have h3 := hS.ne₀₂ φ
    have h4 : a (b φ) ≠ φ := fun e => h3 ((congrArg a e).symm.trans (hS.invol₀ _))
    have h5 : a (b φ) ≠ a φ := fun e => h2 (a.injective e)
    have h6 : a (b φ) ≠ b φ := hS.ne₀ _
    exact Finset.card_eq_four.2 ⟨φ, a φ, b φ, a (b φ), h1.symm, h2.symm, h4.symm, h3, h5.symm,
      h6.symm, rfl⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    mul_comm]

/-- A surjection whose fibres have two or three points, counted by the fibres of three. -/
theorem six_mul_card_add_of_fibres {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (f : ι → κ) (hf : Function.Surjective f)
    (h23 : ∀ i, (Finset.univ.filter fun j => f j = f i).card = 2 ∨
      (Finset.univ.filter fun j => f j = f i).card = 3) :
    6 * Fintype.card κ +
      (Finset.univ.filter fun i => (Finset.univ.filter fun j => f j = f i).card = 3).card =
      3 * Fintype.card ι := by
  rw [← Finset.card_univ, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (s := Finset.univ (α := ι)) (f := f) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _,
    Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.card_eq_sum_ones (Finset.univ (α := κ)), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨i, rfl⟩ := hf q
  rw [Finset.filter_filter]
  rcases h23 i with e | e
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hj => by
      rw [hj.2, e] at hj; exact absurd hj.1 (by decide)), e]
    rfl
  · rw [Finset.filter_congr (q := fun j => f j = f i) fun j _ =>
      ⟨fun hj => hj.2, fun hj => ⟨hj.symm ▸ e, hj⟩⟩, e]
    rfl

open scoped Classical in
/-- **Cutting along marks that meet at most in threes.** It is enough that marks at one vertex are
at one point of the lakes. -/
theorem six_mul_slitEuler_of_join (hsep : C.HasSeparateCaps)
    (hjoin : ∀ φ ψ : C.LakeFlag, C.mark φ.1.1 = true → C.mark ψ.1.1 = true → φ.2 = false →
      ψ.2 = false → C.vertexSetoid φ.1.1 ψ.1.1 →
      circleSetoid C.lakeCornerPerm C.lakeMatePerm φ ψ)
    (hdeg : ∀ d, C.kind d = .lake → C.markDegree d ∈ ({0, 2, 3} : Finset ℕ)) :
    6 * C.slitEuler = 6 * C.lakeEuler +
      {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard := by
  obtain ⟨hS, hB⟩ := isFlagSurface_lake hsep
  set M : Set C.LakeFlag := {φ | C.mark φ.1.1 = true}
  have hcut := eulerChar_cut_eq hS hB (M := M)
    (fun φ hφ => dif_neg fun h => by
      have hφ' : C.mark φ.1.1 = true := hφ
      simp [hφ'] at h)
    fun φ hφ => by
      have hφ' : C.mark φ.1.1 = false := by simpa [M] using hφ
      exact (dif_pos ⟨hφ', hsep _ φ.1.2⟩).trans (lakeMatePerm_apply hsep φ).symm
  have hslit : eulerChar C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm = C.slitEuler := rfl
  rw [hslit, show eulerChar C.lakeEndPerm C.lakeCornerPerm C.lakeMatePerm = C.lakeEuler from rfl]
    at hcut
  -- marked darts of lakes
  let D : Finset (Fin C.size) := Finset.univ.filter fun d => C.kind d = .lake ∧ C.mark d = true
  have hM : Nat.card M = 2 * D.card := by
    rw [← Nat.card_eq_finsetCard, ← Nat.card_congr (Equiv.refl (D : Finset _)), mul_comm]
    rw [show 2 = Nat.card Bool by simp, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun φ => (⟨φ.1.1.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, φ.1.1.2, φ.2⟩⟩, φ.1.2)
        invFun := fun x => ⟨(⟨x.1.1, (Finset.mem_filter.1 x.1.2).2.1⟩, x.2),
          (Finset.mem_filter.1 x.1.2).2.2⟩
        left_inv := fun φ => rfl
        right_inv := fun x => rfl }
  have hE : Nat.card M = 4 * Nat.card (MeetingClasses C.lakeEndPerm C.lakeMatePerm M) :=
    card_markedFlags hsep
  -- the marked vertices
  let V := MeetingClasses C.lakeCornerPerm C.lakeMatePerm M
  have : Fintype V := Fintype.ofFinite _
  let vert : D → V := fun d =>
    ⟨Quotient.mk _ ((⟨d.1, (Finset.mem_filter.1 d.2).2.1⟩, false) : C.LakeFlag), _,
      (Finset.mem_filter.1 d.2).2.2, rfl⟩
  have hvert : ∀ d e : D, vert d = vert e ↔ C.vertexSetoid d.1 e.1 := by
    intro d e
    constructor
    · intro h₁
      have h : circleSetoid C.lakeCornerPerm C.lakeMatePerm
          ((⟨d.1, (Finset.mem_filter.1 d.2).2.1⟩, false) : C.LakeFlag)
          (⟨e.1, (Finset.mem_filter.1 e.2).2.1⟩, false) := Quotient.exact (congrArg Subtype.val h₁)
      have h' : ∀ x y, circleSetoid C.lakeCornerPerm C.lakeMatePerm x y →
          circleSetoid C.cornerPerm C.matePerm x.toBoundary y.toBoundary := fun x y h =>
        (circleSetoid_le (r := (circleSetoid C.cornerPerm C.matePerm).comap LakeFlag.toBoundary)
          (fun φ => by
            have := circleSetoid_left C.cornerPerm C.matePerm φ.toBoundary
            obtain ⟨d, _ | _⟩ := φ <;> exact this)
          fun φ => by
            have := circleSetoid_right C.cornerPerm C.matePerm φ.toBoundary
            rw [Setoid.comap_rel, lakeMatePerm_apply hsep]
            exact this) h
      exact vertexSetoid_tailDart (h' _ _ h)
    · exact fun h => Subtype.ext (Quotient.sound (hjoin
        (⟨d.1, (Finset.mem_filter.1 d.2).2.1⟩, false) (⟨e.1, (Finset.mem_filter.1 e.2).2.1⟩, false)
        (Finset.mem_filter.1 d.2).2.2 (Finset.mem_filter.1 e.2).2.2 rfl rfl h))
  have hsurj : Function.Surjective vert := by
    rintro ⟨q, φ, hφ, rfl⟩
    obtain ⟨⟨d, hd⟩, b⟩ := φ
    cases b with
    | false => exact ⟨⟨d, Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hφ⟩⟩, rfl⟩
    | true =>
      refine ⟨⟨C.boundaryMate d, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hsep _ hd, (mark_boundaryMate d).trans hφ⟩⟩, Subtype.ext ?_⟩
      have := circleSetoid_right C.lakeCornerPerm C.lakeMatePerm ((⟨d, hd⟩, true) : C.LakeFlag)
      rw [lakeMatePerm_apply hsep] at this
      exact Quotient.sound (Setoid.symm' _ this)
  have hdegree : ∀ d : D, (Finset.univ.filter fun e => vert e = vert d).card = C.markDegree d := by
    intro d
    rw [markDegree, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, ← Set.ncard_coe_finset]
    congr 1
    ext e
    simp only [Finset.coe_map, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq, hvert, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(Finset.mem_filter.1 x.2).2.1, (Finset.mem_filter.1 x.2).2.2, Setoid.symm' _ hx⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁, h₂⟩⟩, Setoid.symm' _ h₃, rfl⟩
  have htwo : ∀ d : D, C.markDegree d = 2 ∨ C.markDegree d = 3 := fun d => by
    have h := hdeg d (Finset.mem_filter.1 d.2).2.1
    have h0 : C.markDegree d ≠ 0 := by
      rw [← hdegree d]
      exact Finset.card_ne_zero.2 ⟨d, by simp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hbranch : {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard =
      (Finset.univ.filter fun d : D =>
        (Finset.univ.filter fun e => vert e = vert d).card = 3).card := by
    rw [Finset.filter_congr (q := fun d : D => C.markDegree d = 3) fun d _ => by rw [hdegree d],
      ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, ← Set.ncard_coe_finset]
    congr 1
    ext d
    simp [D]
    tauto
  have hsum : 6 * Nat.card V + {d | C.kind d = .lake ∧ C.mark d = true ∧
      C.markDegree d = 3}.ncard = 3 * D.card := by
    rw [hbranch, Nat.card_eq_fintype_card, ← Fintype.card_coe D]
    exact six_mul_card_add_of_fibres vert hsurj fun d => by rw [hdegree]; exact htwo d
  change C.slitEuler + (Nat.card V : ℤ) = _ at hcut
  omega

/-- **Cutting along marks that meet at most in threes** when vertices are regular. -/
theorem six_mul_slitEuler (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hdeg : ∀ d, C.kind d = .lake → C.markDegree d ∈ ({0, 2, 3} : Finset ℕ)) :
    6 * C.slitEuler = 6 * C.lakeEuler +
      {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard :=
  six_mul_slitEuler_of_join hsep (fun φ ψ _ _ hφ hψ h => by
    obtain ⟨d, b⟩ := φ
    obtain ⟨e, b'⟩ := ψ
    subst hφ hψ
    exact circleSetoid_lake_of_vertexSetoid hsep hreg h) hdeg

/-- **On a sphere the faces of a cap count as on the plate.** -/
theorem slitEuler_of_branches (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices)
    (hdeg : ∀ d, C.kind d = .lake → C.markDegree d ∈ ({0, 2, 3} : Finset ℕ))
    (hsphere : C.lakeEuler = 2) {lakes : Fin 3}
    (hbranch : {d | C.kind d = .lake ∧ C.mark d = true ∧ C.markDegree d = 3}.ncard =
      (![0, 12, 18] : Fin 3 → ℕ) lakes) :
    C.slitEuler = (![2, 4, 5] : Fin 3 → ℤ) lakes := by
  have h := six_mul_slitEuler hsep hreg hdeg
  rw [hsphere, hbranch] at h
  fin_cases lakes <;> simp at h ⊢ <;> omega

end NormalSurfaces.Knottedness.PatternedComplex
