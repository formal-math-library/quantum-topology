/-
Surfaces with potentials are discs.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.CapDiscs
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.PlateShape
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two

/-!
# Surfaces with potentials

When every value mod 2 at the sides of a surface with boundary, agreeing from both polygons, is
a difference of values at the points, the components are no more than the Euler characteristic.
So this is a converse of the potentials on discs, and the faces of a complex off a chain are as
many as their Euler characteristic when they have potentials of the universal values.

## Main definitions

* `PatternedComplex.HasFacePotentials`: the potentials on the faces off a chain.

## Main results

* `Knottedness.IsBorderedSurface.card_le_eulerChar_of_exists_potential`.
* `PatternedComplex.eulerChar_offChain_eq`: the count.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles FlagSurface

variable {Φ : Type*} {r₀ r₁ r₂ : Perm Φ}

namespace IsBorderedSurface

open scoped Classical in
/-- An inner side has four flags, and the flags fixed across the edges are further ones. -/
private theorem card_innerSides_le [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂) :
    Nat.card {q : Quotient (circleSetoid r₀ r₂) // ¬ ∃ x, r₂ x = x ∧ Quotient.mk _ x = q} * 4 +
      Nat.card {x // r₂ x = x} ≤ Nat.card Φ := by
  let sE := circleSetoid r₀ r₂
  let Ei := {q : Quotient sE // ¬ ∃ x, r₂ x = x ∧ Quotient.mk _ x = q}
  classical
  rw [← Nat.card_fin 4, ← Nat.card_prod, ← Nat.card_sum]
  refine Nat.card_le_card_of_injective (Sum.elim
    (fun u => ![u.1.1.out, r₀ u.1.1.out, r₂ u.1.1.out, r₀ (r₂ u.1.1.out)] u.2)
    Subtype.val) ?_
  have hclass : ∀ (e : Ei) (i : Fin 4), Quotient.mk sE
      (![e.1.out, r₀ e.1.out, r₂ e.1.out, r₀ (r₂ e.1.out)] i) = e.1 := fun e i => by
    refine (Quotient.sound ?_).trans e.1.out_eq
    fin_cases i
    · exact Setoid.refl' _ _
    · exact Setoid.symm' _ (circleSetoid_left r₀ r₂ _)
    · exact Setoid.symm' _ (circleSetoid_right r₀ r₂ _)
    · exact Setoid.symm' _ (Setoid.trans' _ (circleSetoid_right r₀ r₂ _)
        (circleSetoid_left r₀ r₂ _))
  refine Function.Injective.sumElim ?_ Subtype.val_injective fun u v e => ?_
  · rintro ⟨e, i⟩ ⟨e', i'⟩ eq
    obtain rfl : e = e' := Subtype.ext ((hclass e i).symm.trans
      ((congrArg (Quotient.mk sE) eq).trans (hclass e' i')))
    refine Prod.ext rfl ?_
    have hp : r₂ e.1.out ≠ e.1.out := fun hp => e.2 ⟨_, hp, e.1.out_eq⟩
    have h2 := h.ne₀ e.1.out
    have h3 := h.ne₀₂ e.1.out
    have h4 : r₀ (r₂ e.1.out) ≠ r₂ e.1.out := h.ne₀ _
    have h5 : r₀ (r₂ e.1.out) ≠ r₀ e.1.out := fun he => hp (r₀.injective he)
    have h6 : r₀ (r₂ e.1.out) ≠ e.1.out := fun he =>
      h3 ((congrArg r₀ he).symm.trans (h.invol₀ _))
    fin_cases i <;> fin_cases i' <;>
      simp [h2, h2.symm, h3, h3.symm, h4, h4.symm, h5, h5.symm, h6, h6.symm, hp,
        Ne.symm hp] at eq ⊢
  · exact u.1.2 ⟨v.1, v.2, e ▸ hclass u.1 u.2⟩

/-- A value at the flags that is a difference along the edges is a sum of one of the points and
one of the polygons. -/
private theorem exists_sum_of_potential {ψ φ : Φ → ZMod 2} (hψ : ∀ p, ψ (r₁ p) = ψ p)
    (hφ₁ : ∀ p, φ (r₁ p) = φ p) (hφ₂ : ∀ p, φ (r₂ p) = φ p)
    (hφ₀ : ∀ p, φ p + φ (r₀ p) = ψ p + ψ (r₀ p)) :
    ∃ (g : Quotient (circleSetoid r₁ r₂) → ZMod 2) (k : Quotient (circleSetoid r₀ r₁) → ZMod 2),
      ∀ p, g (Quotient.mk _ p) + k (Quotient.mk _ p) = ψ p := by
  let sV := circleSetoid r₁ r₂
  let sF := circleSetoid r₀ r₁
  let g : Quotient sV → ZMod 2 := Quotient.lift φ fun a b e =>
    circleSetoid_le (r := Setoid.ker φ) (fun x => (hφ₁ x).symm) (fun x => (hφ₂ x).symm) e
  let k : Quotient sF → ZMod 2 := Quotient.lift (fun p => ψ p + φ p) fun a b e =>
    circleSetoid_le (r := Setoid.ker fun p => ψ p + φ p)
      (fun x => show ψ x + φ x = ψ (r₀ x) + φ (r₀ x) by
        have := hφ₀ x
        revert this
        generalize ψ x = a, φ x = b, ψ (r₀ x) = c, φ (r₀ x) = d
        revert a b c d
        decide)
      (fun x => show ψ x + φ x = ψ (r₁ x) + φ (r₁ x) by rw [hψ, hφ₁]) e
  refine ⟨g, k, fun p => ?_⟩
  change φ p + (ψ p + φ p) = ψ p
  generalize φ p = a, ψ p = b
  revert a b
  decide

/-- **A surface with potentials is made of discs at most.** -/
theorem card_le_eulerChar_of_exists_potential [Finite Φ] (h : IsBorderedSurface r₀ r₁ r₂)
    (hpot : ∀ ψ : Φ → ZMod 2, (∀ p, ψ (r₁ p) = ψ p) →
      (∀ p, ψ (r₂ p) + ψ (r₀ (r₂ p)) = ψ p + ψ (r₀ p)) →
      ∃ φ : Φ → ZMod 2, (∀ p, φ (r₁ p) = φ p) ∧ (∀ p, φ (r₂ p) = φ p) ∧
        ∀ p, φ p + φ (r₀ p) = ψ p + ψ (r₀ p)) :
    (Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) : ℤ) ≤ eulerChar r₀ r₁ r₂ := by
  let sQ := circleSetoid r₁ (1 : Perm Φ)
  let sV := circleSetoid r₁ r₂
  let sF := circleSetoid r₀ r₁
  let sE := circleSetoid r₀ r₂
  let sC := flagSetoid r₀ r₁ r₂
  let Ei := {q : Quotient sE // ¬ ∃ x, r₂ x = x ∧ Quotient.mk _ x = q}
  have : Fintype (Quotient sQ) := Fintype.ofFinite _
  have : Fintype (Quotient sV) := Fintype.ofFinite _
  have : Fintype (Quotient sF) := Fintype.ofFinite _
  have : Fintype (Quotient sC) := Fintype.ofFinite _
  have : Fintype Ei := Fintype.ofFinite _
  let pr : Φ → (Quotient sQ → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    fun p => LinearMap.proj (Quotient.mk sQ p)
  let δ : (Quotient sQ → ZMod 2) →ₗ[ZMod 2] (Ei → ZMod 2) :=
    LinearMap.pi fun e =>
      pr e.1.out + pr (r₀ e.1.out) + (pr (r₂ e.1.out) + pr (r₀ (r₂ e.1.out)))
  let ι : (Quotient sQ → ZMod 2) →ₗ[ZMod 2] (Φ → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.mk sQ)
  let L : (Quotient sV → ZMod 2) × (Quotient sF → ZMod 2) →ₗ[ZMod 2] (Φ → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.mk sV)).coprod
      (LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.mk sF))
  classical
  have hι : Function.Injective ι :=
    LinearMap.funLeft_injective_of_surjective _ _ _ Quotient.mk_surjective
  have hle : (LinearMap.ker δ).map ι ≤ LinearMap.range L := by
    rintro _ ⟨z, hz, rfl⟩
    let ψ : Φ → ZMod 2 := fun p => z (Quotient.mk sQ p)
    have hψ : ∀ p, ψ (r₁ p) = ψ p := fun p =>
      congrArg z (Quotient.sound (circleSetoid_left r₁ (1 : Perm Φ) p)).symm
    obtain ⟨φ, hφ₁, hφ₂, hφ₀⟩ := hpot ψ hψ fun p => by
      by_cases hp : r₂ p = p
      · rw [hp]
      have hE : ¬ ∃ x, r₂ x = x ∧ Quotient.mk sE x = Quotient.mk sE p := by
        rintro ⟨x, hx, e⟩
        refine hp ?_
        rcases h.eq_of_circleSetoid₀₂ (Setoid.symm' _ (Quotient.exact e)) with
          rfl | rfl | rfl | rfl
        · exact hx
        · exact r₀.injective (by rw [h.comm, hx])
        · exact (r₂.injective hx)
        · rw [← h.comm, h.invol₂] at hx
          exact (r₀.injective hx).symm
      have hzero := congrFun (LinearMap.mem_ker.1 hz) ⟨Quotient.mk sE p, hE⟩
      simp only [δ, pr, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.proj_apply,
        Pi.zero_apply] at hzero
      have key : ψ p + ψ (r₀ p) + (ψ (r₂ p) + ψ (r₀ (r₂ p))) = 0 := by
        rcases h.eq_of_circleSetoid₀₂
            (Setoid.symm' _ (Quotient.mk_out (s := sE) p)) with e | e | e | e <;>
          rw [e] at hzero <;>
          (try simp only [h.invol₀, h.invol₂, ← h.comm] at hzero) <;>
          simp only [ψ] <;> linear_combination hzero
      exact (CharTwo.add_eq_zero.1 key).symm
    obtain ⟨g, k, hgk⟩ := exists_sum_of_potential hψ hφ₁ hφ₂ hφ₀
    exact ⟨(g, k), funext hgk⟩
  let j : (Quotient sC → ZMod 2) →ₗ[ZMod 2] LinearMap.ker L :=
    LinearMap.codRestrict _
      ((LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.map' id fun _ _ e =>
          (le_sup_right : sV ≤ sC) e)).prod
        (LinearMap.funLeft (ZMod 2) (ZMod 2) (Quotient.map' id fun _ _ e =>
          (le_sup_left : sF ≤ sC) e))) fun m => LinearMap.mem_ker.2 (funext fun p => by
        change m (Quotient.mk sC p) + m (Quotient.mk sC p) = 0
        exact CharTwo.add_self_eq_zero _)
  have hj : Function.Injective j := fun m m' e => funext fun q => by
    induction q using Quotient.ind with
    | _ p => exact congrFun (congrArg (fun u => u.1.1) e) (Quotient.mk sV p)
  have hker := LinearMap.finrank_le_finrank_of_injective hj
  have h₁ := LinearMap.finrank_range_add_finrank_ker δ
  have h₀ := LinearMap.finrank_range_add_finrank_ker L
  have hrange := Submodule.finrank_le (LinearMap.range δ)
  have hdim := Submodule.finrank_mono hle
  rw [← ((LinearMap.ker δ).equivMapOfInjective ι hι).finrank_eq] at hdim
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    at hker h₀ h₁ hrange
  -- the corners are half of the flags, and a side has four flags or two
  have hQ := two_mul_card_fixed_classes h.invol₁ h.ne₁ (b := (1 : Perm Φ)) fun _ => rfl
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ⟨q.out, rfl, q.out_eq⟩),
    Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun x : Φ => (1 : Perm Φ) x = x) fun x => rfl)]
    at hQ
  have hEb := two_mul_card_fixed_classes h.invol₀ h.ne₀ h.invol₂
  have hsplit : numCircles r₀ r₂ =
      Nat.card {q : Quotient sE // ∃ x, r₂ x = x ∧ Quotient.mk _ x = q} + Nat.card Ei := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun q => ∃ x, r₂ x = x ∧ Quotient.mk _ x = q).symm
  have hflags : Nat.card Ei * 4 + Nat.card {x // r₂ x = x} ≤ Nat.card Φ := h.card_innerSides_le
  have hV : numCircles r₁ r₂ = Nat.card (Quotient sV) := rfl
  have hF : numCircles r₀ r₁ = Nat.card (Quotient sF) := rfl
  simp only [eulerChar]
  dsimp only [sQ, sC, sV, sF, sE, Ei] at *
  omega

end IsBorderedSurface

namespace PatternedComplex

/-- **The faces off a chain have potentials** of the values at the corners of faces. -/
def HasFacePotentials (C : PatternedComplex) (out : List (Fin C.size)) : Prop :=
  ∃ pot : Fin C.size → C.FacePi, (∀ d, C.IsOffChain out d → pot (C.next d) = pot d) ∧
    ∀ d, C.IsOffChain out d → C.mark d = false →
      pot d * C.crossing C.faceCorner d * (pot (C.boundaryMate d))⁻¹ = 1

variable {C : PatternedComplex} {out : List (Fin C.size)} {lakes : Fin 3}

/-- A cap has potentials on its faces. -/
theorem IsCap.hasFacePotentials (h : C.IsCap out lakes) : C.HasFacePotentials out := by
  obtain ⟨pot, hnext, hcross⟩ := h.exists_facePotential (c := C.faceCorner) fun d hd _ hu =>
    C.faceCochain.crossing_mate d (by rw [hd]; exact nofun) hu
  exact ⟨pot, fun d hd => hnext d hd.1 hd.2, fun d hd => hcross d hd.1 hd.2⟩

/-- One class of flags is one face. -/
theorem faceSetoid_of_flagSetoid {φ ψ : C.LakeFlag}
    (h : flagSetoid C.lakeEndPerm C.lakeCornerPerm C.slitMatePerm φ ψ) :
    C.faceSetoid φ.1.1 ψ.1.1 := by
  refine flagSetoid_le (r := C.faceSetoid.comap fun φ : C.LakeFlag => φ.1.1)
    (fun φ => Setoid.refl' C.faceSetoid φ.1.1) (fun φ => ?_) (fun φ => ?_) h
  · obtain ⟨d, _ | _⟩ := φ
    · refine Setoid.symm' _ ?_
      have := faceSetoid_next (C := C) (x := C.next.symm d.1) (by
        rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, d.2])
      rwa [Equiv.apply_symm_apply] at this
    · exact faceSetoid_next d.2
  · by_cases hu : C.mark φ.1.1 = false ∧ C.kind (C.boundaryMate φ.1.1) = .lake
    · change C.faceSetoid φ.1.1 (C.slitMatePerm φ).1.1
      rw [slitMatePerm_of_not_mark hu.1 hu.2]
      exact faceSetoid_boundaryMate φ.1.2 hu.2 hu.1
    · change C.faceSetoid φ.1.1 (C.slitMatePerm φ).1.1
      rw [show C.slitMatePerm φ = φ from dif_neg hu]

/-- **The faces off a chain are as many as the names**, when these are apart and all. -/
theorem IsOuterChain.card_offChain_eq (h : C.IsOuterChain out (decide (lakes = 0)))
    (hml : ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake) {a z : Fin C.size}
    (ha : a ∈ out.head?) (hz : z ∈ out.getLast?)
    (hpw : (C.capFaces a z lakes).Pairwise fun x y => ¬ C.faceSetoid x y)
    (hall : ∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d) :
    let r₀ := C.lakeEndPerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.1
    let r₁ := C.lakeCornerPerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.1
    let r₂ := C.slitMatePerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.2
    Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) = (C.capFaces a z lakes).tail.length := by
  intro r₀ r₁ r₂
  classical
  let K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  obtain ⟨-, hlt⟩ := h.exists_boundary_and_card_lt hml ha hz hall
  have hle := hlt.trans_le ((List.toFinset_card_le _).trans_eq (List.length_map _))
  have hcons : C.capFaces a z lakes = a :: (C.capFaces a z lakes).tail := rfl
  rw [hcons, List.length_cons] at hle
  rw [hcons, List.pairwise_cons] at hpw
  have hk : ∀ x ∈ (C.capFaces a z lakes).tail, C.kind x = .lake ∧ x ∉ C.quadDarts out :=
    fun x hx => ⟨(h.mark_of_mem_capFaces hml ha hz hx).1,
      fun hq => hpw.1 x hx (h.faceSetoid_head ha hq)⟩
  refine le_antisymm (Nat.lt_succ_iff.1 hle) ?_
  refine (Nat.card_fin _).symm.le.trans (Nat.card_le_card_of_injective
    (fun i : Fin (C.capFaces a z lakes).tail.length => Quotient.mk (flagSetoid r₀ r₁ r₂)
      (⟨(⟨(C.capFaces a z lakes).tail[i.1], (hk _ (List.getElem_mem i.2)).1⟩, false),
        (hk _ (List.getElem_mem i.2)).2⟩ : K)) fun i j e => ?_)
  have hf := faceSetoid_of_flagSetoid
    ((FlagMove.flagSetoid_subtypePerm (K := K) h.apply_mem_iff.1 h.apply_mem_iff.2.1
      h.apply_mem_iff.2.2).le (Quotient.exact e))
  rcases lt_trichotomy i j with hij | hij | hij
  · exact absurd hf ((List.pairwise_iff_getElem.1 hpw.2) _ _ i.2 j.2 hij)
  · exact hij
  · exact absurd (Setoid.symm' _ hf) ((List.pairwise_iff_getElem.1 hpw.2) _ _ j.2 i.2 hij)

/-- Values mod 2 at the sides of the faces off a chain are a cochain on the faces. -/
private theorem IsOuterChain.exists_offChain_cochain (h : C.IsOuterChain out (decide (lakes = 0)))
    (hml : ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake)
    (ψ : {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out} → ZMod 2)
    (hψ : ∀ p, ψ (C.lakeCornerPerm.subtypePerm
      (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.1 p) = ψ p)
    (hside : ∀ p,
      ψ (C.slitMatePerm.subtypePerm
        (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.2 p) +
      ψ (C.lakeEndPerm.subtypePerm
        (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.1
        (C.slitMatePerm.subtypePerm
          (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.2 p)) =
      ψ p + ψ (C.lakeEndPerm.subtypePerm
        (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.1 p)) :
    ∃ c : C.FaceCochain (Multiplicative (ZMod 2)),
      (∀ d (hd : C.kind d = .lake) (hq : d ∉ C.quadDarts out),
        Multiplicative.toAdd (c.corner d) = ψ ⟨(⟨d, hd⟩, false), hq⟩ ∧
          Multiplicative.toAdd (c.corner (C.next d)) = ψ ⟨(⟨d, hd⟩, true), hq⟩) ∧
      ∀ d, C.mark d = false →
        (C.kind (C.boundaryMate d) = .lake ∧ C.boundaryMate d ∉ C.quadDarts out ↔
          C.kind d = .lake ∧ d ∉ C.quadDarts out) := by
  classical
  -- values mod 2 as a cochain on the faces
  let c : Fin C.size → Multiplicative (ZMod 2) := fun d =>
    if hd : C.kind d = .lake ∧ d ∉ C.quadDarts out then
      Multiplicative.ofAdd (ψ ⟨(⟨d, hd.1⟩, false), hd.2⟩)
    else 1
  have htrue : ∀ d (hd : C.kind d = .lake) (hq : d ∉ C.quadDarts out),
      c (C.next d) = Multiplicative.ofAdd (ψ ⟨(⟨d, hd⟩, true), hq⟩) := fun d hd hq => by
    have := hψ ⟨(⟨d, hd⟩, true), hq⟩
    simp only [Perm.subtypePerm_apply, lakeCornerPerm_head] at this
    have hn : C.kind (C.next d) = .lake := by rw [next_apply, C.kind_next, hd]
    rw [← this]
    exact dif_pos ⟨hn, h.next_mem_quadDarts_iff.not.2 hq⟩
  have hmate : ∀ d, C.mark d = false →
      (C.kind (C.boundaryMate d) = .lake ∧ C.boundaryMate d ∉ C.quadDarts out ↔
        C.kind d = .lake ∧ d ∉ C.quadDarts out) := fun d hu => by
    constructor
    · rintro ⟨hk, hq⟩
      have hk' := hml _ hk
      rw [boundaryMate_boundaryMate] at hk'
      exact ⟨hk', fun e => hq (h.boundaryMate_mem_quadDarts e hu)⟩
    · rintro ⟨hk, hq⟩
      refine ⟨hml _ hk, fun e => hq ?_⟩
      have := h.boundaryMate_mem_quadDarts e (by rw [mark_boundaryMate, hu])
      rwa [boundaryMate_boundaryMate] at this
  let c' : C.FaceCochain (Multiplicative (ZMod 2)) :=
    { corner := c
      crossing_mate := fun d _ hu => by
        by_cases hd : C.kind d = .lake ∧ d ∉ C.quadDarts out
        · obtain ⟨hm, hmq⟩ := (hmate d hu).2 hd
          have := hside ⟨(⟨d, hd.1⟩, false), hd.2⟩
          simp only [Perm.subtypePerm_apply, lakeEndPerm_apply, Bool.not_false, Bool.not_true,
            slitMatePerm_of_not_mark (φ := (⟨d, hd.1⟩, false)) hu hm] at this
          rw [crossing, crossing, turn_apply, turn_apply, boundaryMate_boundaryMate,
            htrue d hd.1 hd.2, htrue _ hm hmq, show c d = _ from dif_pos hd,
            show c (C.boundaryMate d) = _ from dif_pos ⟨hm, hmq⟩]
          refine Multiplicative.toAdd.injective ?_
          simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one]
          exact (by decide : ∀ w x y z : ZMod 2, w + x = y + z → x + -z + (y + -w) = 0) _ _ _ _
            this
        · have h₁ : ∀ x, ¬ (C.kind x = .lake ∧ x ∉ C.quadDarts out) → c x = 1 :=
            fun x hx => dif_neg hx
          have h₂ : ∀ x, ¬ (C.kind x = .lake ∧ x ∉ C.quadDarts out) → c (C.next x) = 1 :=
            fun x hx => h₁ _ fun e => hx
              ⟨by rw [← C.kind_next, ← next_apply, e.1],
                fun e' => e.2 (h.next_mem_quadDarts_iff.2 e')⟩
          have hm := (hmate d hu).not.2 hd
          simp only [crossing, turn_apply, boundaryMate_boundaryMate, h₁ _ hd, h₁ _ hm, h₂ _ hd,
            h₂ _ hm, inv_one, mul_one] }
  refine ⟨c', fun d hd hq => ⟨?_, by rw [show c'.corner = c from rfl, htrue d hd hq, toAdd_ofAdd]⟩,
    hmate⟩
  rw [show c'.corner d = _ from dif_pos ⟨hd, hq⟩, toAdd_ofAdd]

/-- **Faces with potentials off a chain are discs**: their Euler characteristic is their
number. -/
theorem eulerChar_offChain_eq (h : C.IsOuterChain out (decide (lakes = 0)))
    (hml : ∀ d, C.kind d = .lake → C.kind (C.boundaryMate d) = .lake) {a z : Fin C.size}
    (ha : a ∈ out.head?) (hz : z ∈ out.getLast?)
    (hpw : (C.capFaces a z lakes).Pairwise fun x y => ¬ C.faceSetoid x y)
    (hall : ∀ d, C.kind d = .lake → ∃ x ∈ C.capFaces a z lakes, C.faceSetoid x d)
    (hpot : C.HasFacePotentials out) :
    eulerChar
      (C.lakeEndPerm.subtypePerm
        (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.1)
      (C.lakeCornerPerm.subtypePerm
        (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.1)
      (C.slitMatePerm.subtypePerm
        (p := (· ∈ {φ : C.LakeFlag | φ.1.1 ∉ C.quadDarts out})) h.apply_mem_iff.2.2) =
      ((C.capFaces a z lakes).tail.length : ℤ) := by
  classical
  let K : Set C.LakeFlag := {φ | φ.1.1 ∉ C.quadDarts out}
  obtain ⟨hb, -⟩ := h.exists_boundary_and_card_lt hml ha hz hall
  have hcard := h.card_offChain_eq hml ha hz hpw hall
  have hB := (isFlagSurface_lake hml).2.subtypePerm (K := K) h.apply_mem_iff.1
    h.apply_mem_iff.2.1 h.apply_mem_iff.2.2
  rw [← hcard]
  refine le_antisymm (hB.eulerChar_le_card hb) (hB.card_le_eulerChar_of_exists_potential ?_)
  intro ψ hψ hside
  obtain ⟨c', hcv, hmate⟩ := h.exists_offChain_cochain hml ψ hψ hside
  let c : Fin C.size → Multiplicative (ZMod 2) := c'.corner
  obtain ⟨pot, hnext, hcross⟩ := hpot
  let φ : K → ZMod 2 := fun p =>
    Multiplicative.toAdd (c'.hom (pot p.1.1.1) * c (bif p.1.2 then C.next p.1.1.1 else p.1.1.1))
  refine ⟨φ, fun p => ?_, fun p => ?_, fun p => ?_⟩
  · obtain ⟨⟨⟨d, hd⟩, _ | _⟩, hp⟩ := p
    · have hd' : C.kind (C.next.symm d) = .lake := by
        rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hd]
      have hq : C.next.symm d ∉ C.quadDarts out := fun e =>
        hp (by simpa [-next_apply] using h.next_mem_quadDarts_iff.2 e)
      have := hnext _ ⟨hd', hq⟩
      simp only [Equiv.apply_symm_apply] at this
      simp [φ, lakeCornerPerm_tail, Perm.subtypePerm_apply, this, -next_apply]
    · simp [φ, lakeCornerPerm_head, Perm.subtypePerm_apply, hnext d ⟨hd, hp⟩, -next_apply]
  · obtain ⟨⟨⟨d, hd⟩, b⟩, hp⟩ := p
    cases hu : C.mark d
    swap
    · simp only [Perm.subtypePerm_apply, slitMatePerm_of_mark (φ := (⟨d, hd⟩, b)) hu]
    have key : ∀ x, C.IsOffChain out x → C.mark x = false →
        c'.hom (pot x) * c x = c'.hom (pot (C.boundaryMate x)) * c (C.next (C.boundaryMate x)) := by
      intro x hx hxu
      have := congrArg c'.hom (hcross x hx hxu)
      simp only [map_mul, map_inv, map_one, crossing, faceCorner, FaceCochain.hom_corner,
        turn_apply, ← mul_assoc] at this
      rw [show c'.corner = c from rfl] at this
      rw [← mul_inv_eq_one.1 this]
      group
    have hm := (hmate d hu).2 ⟨hd, hp⟩
    cases b
    · simp only [φ, Perm.subtypePerm_apply,
        slitMatePerm_of_not_mark (φ := (⟨d, hd⟩, false)) hu hm.1, cond_false, cond_true,
        Bool.not_false]
      rw [key d ⟨hd, hp⟩ hu]
    · simp only [φ, Perm.subtypePerm_apply,
        slitMatePerm_of_not_mark (φ := (⟨d, hd⟩, true)) hu hm.1, cond_false, cond_true,
        Bool.not_true]
      have := key _ hm (by rw [mark_boundaryMate, hu])
      rw [boundaryMate_boundaryMate] at this
      rw [this]
  · obtain ⟨⟨⟨d, hd⟩, b⟩, hp⟩ := p
    obtain ⟨hF, hT⟩ := hcv d hd hp
    cases b <;>
      simp only [φ, c, Perm.subtypePerm_apply, lakeEndPerm_apply, Bool.not_false, Bool.not_true,
        cond_false, cond_true, toAdd_mul, hF, hT] <;>
      rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]

end PatternedComplex

end NormalSurfaces.Knottedness
