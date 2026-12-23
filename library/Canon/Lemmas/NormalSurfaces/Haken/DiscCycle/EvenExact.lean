/-
A flag surface that is exact modulo two is exact.
-/
import Canon.Lemmas.Combinatorics.FlagSurface
import Canon.Lemmas.NormalSurfaces.Haken.ExactSurface
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel

/-!
# Exactness modulo two suffices

Let every cocycle of a flag surface with values in a group of exponent two have a potential.
Make a cocycle trivial on a spanning tree of the points and sides.  Modulo two a side off the
tree is the boundary, up to the tree, of finitely many polygons.  Such a finite set with one side
off the tree on its boundary is split by every other side off the tree at a polygon on the first
side, so by induction the cocycle is trivial on those and, round the polygon, on the first one.

## Main results

* `NormalSurfaces.Haken.isExactSurface_of_exponent_two`.
-/

open Equiv FlagSurface

namespace NormalSurfaces.Haken

variable {Φ : Type} (r₀ r₁ r₂ : Perm Φ)

/-- The four flags of the side of a flag. -/
private def OnSide (φ ψ : Φ) : Prop :=
  ψ = φ ∨ ψ = r₀ φ ∨ ψ = r₂ φ ∨ ψ = r₀ (r₂ φ)

/-- The flags reached from the first in the given number of flips. -/
private def Reached (b : Φ) : ℕ → Φ → Prop
  | 0, φ => φ = b
  | n + 1, φ => ∃ ψ, Reached b n ψ ∧ (φ = r₀ ψ ∨ φ = r₁ ψ ∨ φ = r₂ ψ)

variable {r₀ r₁ r₂} (h : IsFlagSurface r₀ r₁ r₂)
include h

private theorem onSide_r₀ {φ ψ : Φ} : OnSide r₀ r₂ φ (r₀ ψ) ↔ OnSide r₀ r₂ φ ψ := by
  suffices ∀ χ, OnSide r₀ r₂ φ χ → OnSide r₀ r₂ φ (r₀ χ) from
    ⟨fun e => h.invol₀ ψ ▸ this _ e, this ψ⟩
  rintro χ (rfl | rfl | rfl | rfl) <;> simp [OnSide, h.invol₀]

private theorem onSide_r₂ {φ ψ : Φ} : OnSide r₀ r₂ φ (r₂ ψ) ↔ OnSide r₀ r₂ φ ψ := by
  suffices ∀ χ, OnSide r₀ r₂ φ χ → OnSide r₀ r₂ φ (r₂ χ) from
    ⟨fun e => h.invol₂ ψ ▸ this _ e, this ψ⟩
  rintro χ (rfl | rfl | rfl | rfl) <;> simp [OnSide, h.invol₂, ← h.comm]

private theorem onSide_r₂_left {φ ψ : Φ} : OnSide r₀ r₂ (r₂ φ) ψ ↔ OnSide r₀ r₂ φ ψ := by
  constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp [OnSide, h.invol₂]

/-- Going round a polygon never leads to the other end of the first side. -/
private theorem iterate_ne : ∀ n x, (⇑r₁ ∘ ⇑r₀)^[n] x ≠ r₀ x
  | 0, x => (h.ne₀ x).symm
  | 1, x => h.ne₁ (r₀ x)
  | n + 2, x => fun e => iterate_ne n (r₁ (r₀ x)) <| by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at e
      simpa [h.invol₀, h.invol₁] using congrArg (fun y => r₀ (r₁ y)) e

/-- The flags of one point. -/
private def pointSetoid (_ : IsFlagSurface r₀ r₁ r₂) : Setoid Φ :=
  Relation.EqvGen.setoid fun φ ψ => ψ = r₁ φ ∨ ψ = r₂ φ

private theorem pointSetoid_flips (φ : Φ) :
    pointSetoid h (r₁ φ) φ ∧ pointSetoid h (r₂ φ) φ :=
  ⟨.symm _ _ (.rel _ _ (.inl rfl)), .symm _ _ (.rel _ _ (.inr rfl))⟩

/-- **Sides down to a root**: every component has a root, and every point off the root a side to
a point nearer to it. -/
private theorem exists_treeParents :
    ∃ (D : Φ → ℕ) (root : Φ → Φ) (par : Quotient (pointSetoid h) → Φ),
      (∀ φ ψ, pointSetoid h φ ψ → D φ = D ψ ∧ root φ = root ψ) ∧
      (∀ φ, root (r₀ φ) = root φ) ∧ (∀ φ, D φ = 0 → pointSetoid h (root φ) φ) ∧
      ∀ v, 0 < D v.out → pointSetoid h (r₀ (par v)) v.out ∧ D (par v) < D v.out := by
  classical
  let S : Setoid Φ :=
    Relation.EqvGen.setoid fun φ ψ => ψ = r₀ φ ∨ ψ = r₁ φ ∨ ψ = r₂ φ
  let base : Φ → Φ := fun φ => (Quotient.mk S φ).out
  have hback : ∀ b φ ψ, (ψ = r₀ φ ∨ ψ = r₁ φ ∨ ψ = r₂ φ) →
      (∃ n, Reached r₀ r₁ r₂ b n φ) → ∃ n, Reached r₀ r₁ r₂ b n ψ :=
    fun b φ ψ e ⟨n, hn⟩ => ⟨n + 1, φ, hn, e⟩
  have hiff : ∀ φ ψ, S φ ψ → ∀ b,
      (∃ n, Reached r₀ r₁ r₂ b n φ) ↔ ∃ n, Reached r₀ r₁ r₂ b n ψ := by
    intro φ ψ hs
    induction hs with
    | rel φ ψ e =>
      refine fun b => ⟨hback b φ ψ e, hback b ψ φ ?_⟩
      rcases e with rfl | rfl | rfl <;> simp [h.invol₀, h.invol₁, h.invol₂]
    | refl φ => exact fun b => Iff.rfl
    | symm φ ψ _ ih => exact fun b => (ih b).symm
    | trans φ ψ χ _ _ ih ih' => exact fun b => (ih b).trans (ih' b)
  have hex : ∀ φ, ∃ n ψ, pointSetoid h ψ φ ∧ Reached r₀ r₁ r₂ (base φ) n ψ := fun φ => by
    obtain ⟨n, hn⟩ := (hiff _ φ (Quotient.mk_out (s := S) φ) (base φ)).1 ⟨0, rfl⟩
    exact ⟨n, φ, Setoid.refl' _ φ, hn⟩
  let D : Φ → ℕ := fun φ => Nat.find (hex φ)
  have hbase : ∀ φ ψ, pointSetoid h φ ψ → base φ = base ψ := fun φ ψ e =>
    congrArg Quotient.out <| Quotient.sound <| by
      induction e with
      | rel φ ψ e => exact .rel _ _ (.inr e)
      | refl φ => exact .refl _
      | symm φ ψ _ ih => exact .symm _ _ ih
      | trans φ ψ χ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hDV : ∀ φ ψ, pointSetoid h φ ψ → D ψ ≤ D φ := fun φ ψ e => by
    obtain ⟨χ, hχ, hr⟩ := Nat.find_spec (hex φ)
    exact Nat.find_min' (hex ψ) ⟨χ, Setoid.trans' _ hχ e, hbase φ ψ e ▸ hr⟩
  -- a side down from each point off the base
  have hpar : ∀ v : Quotient (pointSetoid h),
      ∃ p : Φ, 0 < D v.out → pointSetoid h (r₀ p) v.out ∧ D p < D v.out := by
    intro v
    by_cases hv : 0 < D v.out
    · obtain ⟨χ, hχ, hr⟩ := Nat.find_spec (hex v.out)
      obtain ⟨m, hm⟩ : ∃ m, D v.out = m + 1 := ⟨D v.out - 1, by omega⟩
      change Reached r₀ r₁ r₂ (base v.out) (D v.out) χ at hr
      rw [hm] at hr
      obtain ⟨p, hp, e⟩ := hr
      refine ⟨p, fun _ => ?_⟩
      have hlt : ∀ φ, pointSetoid h p φ → base φ = base v.out → D φ < D v.out := fun φ e' hb =>
        (Nat.find_min' (hex φ) ⟨p, e', hb ▸ hp⟩).trans_lt (by omega)
      have hb : ∀ φ, S φ χ → base φ = base v.out := fun φ e' =>
        (congrArg Quotient.out (Quotient.sound e')).trans (hbase χ _ hχ)
      rcases e with rfl | rfl | rfl
      · exact ⟨hχ, hlt p (Setoid.refl' _ p) (hb p (.rel _ _ (.inl rfl)))⟩
      · refine absurd (hlt v.out ?_ rfl) (lt_irrefl _)
        exact Setoid.trans' _ (Setoid.symm' _ (pointSetoid_flips h p).1) hχ
      · refine absurd (hlt v.out ?_ rfl) (lt_irrefl _)
        exact Setoid.trans' _ (Setoid.symm' _ (pointSetoid_flips h p).2) hχ
    · exact ⟨v.out, fun e => absurd e hv⟩
  choose par hpar using hpar
  refine ⟨D, base, par, fun φ ψ e => ⟨le_antisymm (hDV ψ φ (Setoid.symm' _ e)) (hDV φ ψ e),
    hbase φ ψ e⟩, fun φ => congrArg Quotient.out
      (Quotient.sound (s := S) (.symm _ _ (.rel _ _ (.inl rfl)))), fun φ hφ => ?_, hpar⟩
  obtain ⟨χ, hχ, hr⟩ := Nat.find_spec (hex φ)
  change Reached r₀ r₁ r₂ (base φ) (D φ) χ at hr
  rw [hφ] at hr
  exact (show χ = base φ from hr) ▸ hχ

/-- **A function that does not change along the sides down to the roots is constant along all
sides.** -/
private theorem eq_of_parents {D : Φ → ℕ} {root : Φ → Φ} {par : Quotient (pointSetoid h) → Φ}
    (hD : ∀ φ ψ, pointSetoid h φ ψ → D φ = D ψ ∧ root φ = root ψ)
    (hroot : ∀ φ, root (r₀ φ) = root φ) (hzero : ∀ φ, D φ = 0 → pointSetoid h (root φ) φ)
    (hpar : ∀ v, 0 < D v.out → pointSetoid h (r₀ (par v)) v.out ∧ D (par v) < D v.out)
    {α : Type} (P : Φ → α) (h₁ : ∀ φ, P (r₁ φ) = P φ) (h₂ : ∀ φ, P (r₂ φ) = P φ)
    (hT : ∀ v, 0 < D v.out → P (r₀ (par v)) = P (par v)) (φ : Φ) : P (r₀ φ) = P φ := by
  have hPV : ∀ φ ψ, pointSetoid h φ ψ → P φ = P ψ := by
    intro φ ψ e
    induction e with
    | rel φ ψ e => rcases e with rfl | rfl <;> simp [h₁, h₂]
    | refl φ => rfl
    | symm φ ψ _ ih => exact ih.symm
    | trans φ ψ χ _ _ ih ih' => exact ih.trans ih'
  have key : ∀ n φ, D φ = n → P φ = P (root φ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro φ hn
      let v : Quotient (pointSetoid h) := Quotient.mk _ φ
      have hv : pointSetoid h v.out φ := Quotient.mk_out (s := pointSetoid h) φ
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact (hPV _ _ (hzero φ hn)).symm
      · have hv' : 0 < D v.out := by rw [(hD _ _ hv).1, hn]; exact hpos
        obtain ⟨h1, h2⟩ := hpar v hv'
        have h3 : root (par v) = root φ :=
          (hroot _).symm.trans (hD _ _ (Setoid.trans' _ h1 hv)).2
        rw [← hPV _ _ (Setoid.trans' _ h1 hv), hT v hv',
          ih (D (par v)) (by rw [← hn, ← (hD _ _ hv).1]; exact h2) _ rfl, h3]
  rw [key _ _ rfl, key _ φ rfl, hroot]

/-- **Prescribed differences along the sides down to the roots have a potential.** -/
private theorem exists_parentPotential {D : Φ → ℕ} {par : Quotient (pointSetoid h) → Φ}
    (hD : ∀ φ ψ, pointSetoid h φ ψ → D φ = D ψ)
    (hpar : ∀ v, 0 < D v.out → pointSetoid h (r₀ (par v)) v.out ∧ D (par v) < D v.out)
    {H : Type} [Group H] (u : Φ → H) :
    ∃ P : Φ → H, (∀ φ, P (r₁ φ) = P φ) ∧ (∀ φ, P (r₂ φ) = P φ) ∧
      ∀ v, 0 < D v.out → P (r₀ (par v)) = P (par v) * u (par v) := by
  classical
  let Pn : ℕ → Quotient (pointSetoid h) → H := Nat.rec (fun _ => 1) fun _ Q v =>
    if 0 < D v.out then Q (Quotient.mk _ (par v)) * u (par v) else 1
  have hD' : ∀ v, D ((Quotient.mk (pointSetoid h) (par v)).out) = D (par v) := fun v =>
    hD _ _ (Quotient.mk_out (s := pointSetoid h) (par v))
  have hstab : ∀ n v, D v.out ≤ n → Pn n v = Pn (D v.out) v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn
      rcases hn.eq_or_lt with e | hlt
      · rw [e]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      show (if 0 < D v.out then Pn m (Quotient.mk _ (par v)) * u (par v) else 1) = _
      split_ifs with hv
      · obtain ⟨k, hk⟩ : ∃ k, D v.out = k + 1 := ⟨D v.out - 1, by omega⟩
        rw [hk]
        show _ = if 0 < D v.out then Pn k (Quotient.mk _ (par v)) * u (par v) else 1
        have hp := (hpar v hv).2
        rw [if_pos hv, ih m (by omega) _ (by rw [hD']; omega),
          ih k (by omega) _ (by rw [hD']; omega)]
      · rw [show D v.out = 0 by omega]; rfl
  refine ⟨fun φ => Pn (D (Quotient.mk (pointSetoid h) φ).out) (Quotient.mk _ φ),
    fun φ => congrArg (fun v : Quotient (pointSetoid h) => Pn (D v.out) v)
      (Quotient.sound (pointSetoid_flips h φ).1),
    fun φ => congrArg (fun v : Quotient (pointSetoid h) => Pn (D v.out) v)
      (Quotient.sound (pointSetoid_flips h φ).2), fun v hv => ?_⟩
  have hp := hpar v hv
  show Pn (D (Quotient.mk (pointSetoid h) (r₀ (par v))).out) (Quotient.mk _ (r₀ (par v))) = _
  rw [show Quotient.mk (pointSetoid h) (r₀ (par v)) = v from
    (Quotient.sound hp.1).trans (Quotient.out_eq v)]
  obtain ⟨k, hk⟩ : ∃ k, D v.out = k + 1 := ⟨D v.out - 1, by omega⟩
  rw [hk]
  show (if 0 < D v.out then Pn k (Quotient.mk _ (par v)) * u (par v) else 1) = _
  rw [if_pos hv, hstab k _ (by rw [hD']; omega)]

/-- **A spanning tree of the points and sides**: a function of the points that does not change
along the tree is constant along all sides, and every cocycle is a difference on the tree. -/
private theorem exists_spanningTree :
    ∃ T : Φ → Prop, (∀ φ, T (r₀ φ) ↔ T φ) ∧ (∀ φ, T (r₂ φ) ↔ T φ) ∧
      (∀ {α : Type} (P : Φ → α), (∀ φ, P (r₁ φ) = P φ) → (∀ φ, P (r₂ φ) = P φ) →
        (∀ φ, T φ → P (r₀ φ) = P φ) → ∀ φ, P (r₀ φ) = P φ) ∧
      ∀ {H : Type} [Group H] (u : Φ → H), (∀ φ, u (r₀ φ) = (u φ)⁻¹) → (∀ φ, u (r₂ φ) = u φ) →
        ∃ P : Φ → H, (∀ φ, P (r₁ φ) = P φ) ∧ (∀ φ, P (r₂ φ) = P φ) ∧
          ∀ φ, T φ → P (r₀ φ) = P φ * u φ := by
  obtain ⟨D, root, par, hD, hroot, hzero, hpar⟩ := exists_treeParents h
  refine ⟨fun φ => ∃ v, 0 < D v.out ∧ OnSide r₀ r₂ (par v) φ,
    fun φ => exists_congr fun v => and_congr_right fun _ => onSide_r₀ h,
    fun φ => exists_congr fun v => and_congr_right fun _ => onSide_r₂ h,
    fun P h₁ h₂ hT => eq_of_parents h hD hroot hzero hpar P h₁ h₂
      fun v hv => hT _ ⟨v, hv, .inl rfl⟩, fun {H} _ u hu₀ hu₂ => ?_⟩
  obtain ⟨P, hP₁, hP₂, hP⟩ := exists_parentPotential h (fun φ ψ e => (hD φ ψ e).1) hpar u
  refine ⟨P, hP₁, hP₂, ?_⟩
  rintro φ ⟨v, hv, rfl | rfl | rfl | rfl⟩
  · exact hP v hv
  · simp [h.invol₀, hu₀, hP v hv]
  · simp [h.comm, hP₂, hu₂, hP v hv]
  · simp [h.invol₀, h.comm, hP₂, hu₂, hu₀, hP v hv]

omit h in
/-- A value at one flag, read at a flip. -/
private theorem single_flip (e : Perm Φ) (he : ∀ b, e (e b) = b) (b ψ : Φ) :
    (Finsupp.single b 1 : Φ →₀ ZMod 2) (e ψ) = (Finsupp.single (e b) 1 : Φ →₀ ZMod 2) ψ := by
  classical
  simp only [Finsupp.single_apply]
  exact if_congr ⟨fun x => by simp [x, he], fun x => by simp [← x, he]⟩ rfl rfl

/-- The relations among the flags: those of a point are equal, those of a side of the tree too,
and the four of a side sum to zero. -/
private def boundRelations (_ : IsFlagSurface r₀ r₁ r₂) (T : Φ → Prop) : Set (Φ →₀ ZMod 2) :=
  {c | (∃ a, c = Finsupp.single a 1 + Finsupp.single (r₁ a) 1) ∨
      (∃ a, T a ∧ c = Finsupp.single a 1 + Finsupp.single (r₀ a) 1) ∨
      ∃ a, c = Finsupp.single a 1 + Finsupp.single (r₀ a) 1 + Finsupp.single (r₂ a) 1 +
        Finsupp.single (r₀ (r₂ a)) 1}

/-- **A sum of relations is, off the tree, a boundary of polygons.** -/
private theorem exists_boundaryCount {T : Φ → Prop} (hT₀ : ∀ φ, T (r₀ φ) ↔ T φ)
    (hT₂ : ∀ φ, T (r₂ φ) ↔ T φ) {c : Φ →₀ ZMod 2}
    (hc : c ∈ AddSubgroup.closure (boundRelations h T)) :
    ∃ n : Φ →₀ ZMod 2, (∀ ψ, n (r₁ ψ) = n ψ) ∧ (∀ ψ, c (r₀ ψ) + n (r₀ ψ) = c ψ + n ψ) ∧
      ∀ ψ, ¬ T ψ → c (r₂ ψ) + n (r₂ ψ) = c ψ + n ψ := by
  classical
  have hi : ∀ (e : Perm Φ), (∀ b, e (e b) = b) → ∀ b ψ : Φ,
      (Finsupp.single b 1 : Φ →₀ ZMod 2) (e ψ) = (Finsupp.single (e b) 1 : Φ →₀ ZMod 2) ψ :=
    single_flip
  induction hc using AddSubgroup.closure_induction with
  | zero => exact ⟨0, fun ψ => rfl, fun ψ => rfl, fun ψ _ => rfl⟩
  | add c d _ _ ihc ihd =>
    obtain ⟨m, m1, m0, m2⟩ := ihc
    obtain ⟨k, k1, k0, k2⟩ := ihd
    refine ⟨m + k, fun ψ => ?_, fun ψ => ?_, fun ψ hψ => ?_⟩
    · simp only [Finsupp.add_apply, m1, k1]
    · simp only [Finsupp.add_apply]
      rw [add_add_add_comm, m0, k0, add_add_add_comm]
    · simp only [Finsupp.add_apply]
      rw [add_add_add_comm, m2 ψ hψ, k2 ψ hψ, add_add_add_comm]
  | neg c _ ih =>
    obtain ⟨m, m1, m0, m2⟩ := ih
    exact ⟨-m, fun ψ => by simp only [Finsupp.neg_apply, m1],
      fun ψ => by simp only [Finsupp.neg_apply, ← neg_add, m0],
      fun ψ hψ => by simp only [Finsupp.neg_apply, ← neg_add, m2 ψ hψ]⟩
  | mem c hc =>
    rcases hc with ⟨a, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨Finsupp.single a 1 + Finsupp.single (r₁ a) 1, fun ψ => by
          simp only [Finsupp.add_apply, hi r₁ h.invol₁, h.invol₁]
          exact add_comm _ _,
        fun ψ => by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero],
        fun ψ _ => by rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]⟩
    · refine ⟨0, fun ψ => rfl, fun ψ => ?_, fun ψ hψ => ?_⟩
      · simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, Finsupp.add_apply,
          hi r₀ h.invol₀, h.invol₀]
        rw [add_comm]
      · have hz : ∀ χ, ¬ T χ → (Finsupp.single a (1 : ZMod 2) +
            Finsupp.single (r₀ a) 1 : Φ →₀ ZMod 2) χ = 0 := fun χ hχ => by
          rw [Finsupp.add_apply,
            Finsupp.single_eq_of_ne (fun e : χ = a => hχ (e ▸ ha)),
            Finsupp.single_eq_of_ne (fun e : χ = r₀ a => hχ (e ▸ (hT₀ a).2 ha)), add_zero]
        rw [hz _ (fun e => hψ ((hT₂ ψ).1 e)), hz _ hψ]
        rfl
    · refine ⟨0, fun ψ => rfl, fun ψ => ?_, fun ψ _ => ?_⟩
      · simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, Finsupp.add_apply,
          hi r₀ h.invol₀, h.invol₀]
        abel
      · simp only [Finsupp.coe_zero, Pi.zero_apply, add_zero, Finsupp.add_apply,
          hi r₂ h.invol₂, h.invol₂, ← h.comm]
        abel

/-- Two numbers that differ by the flags of one side of `φ` across a side off the tree differ
exactly when it is the side of `φ`. -/
private theorem eq_iff_not_onSide {φ ψ : Φ} {p q : ZMod 2}
    (e : (Finsupp.single φ 1 + Finsupp.single (r₀ φ) 1 : Φ →₀ ZMod 2) (r₂ ψ) + p =
      (Finsupp.single φ 1 + Finsupp.single (r₀ φ) 1 : Φ →₀ ZMod 2) ψ + q) :
    (p = 1 ↔ q = 1) ↔ ¬ OnSide r₀ r₂ φ ψ := by
  classical
  have hval : ∀ χ, (Finsupp.single φ (1 : ZMod 2) + Finsupp.single (r₀ φ) 1 : Φ →₀ ZMod 2) χ =
      if χ = φ ∨ χ = r₀ φ then 1 else 0 := fun χ => by
    rw [Finsupp.add_apply]
    by_cases h₁ : χ = φ
    · rw [if_pos (.inl h₁), h₁, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (h.ne₀ φ).symm, add_zero]
    by_cases h₂ : χ = r₀ φ
    · rw [if_pos (.inr h₂), h₂, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (h.ne₀ φ), zero_add]
    rw [if_neg (by simp [h₁, h₂]), Finsupp.single_eq_of_ne h₁, Finsupp.single_eq_of_ne h₂,
      add_zero]
  simp only [hval] at e
  have hA : OnSide r₀ r₂ φ ψ ↔ (ψ = φ ∨ ψ = r₀ φ) ∨ (r₂ ψ = φ ∨ r₂ ψ = r₀ φ) := by
    simp only [OnSide, or_assoc]
    refine or_congr_right (or_congr_right (or_congr ?_ ?_))
    · exact ⟨fun x => by simp [x, h.invol₂], fun x => by simp [← x, h.invol₂]⟩
    · exact ⟨fun x => by simp [x, ← h.comm, h.invol₂], fun x => by
        simp [h.comm, ← x, h.invol₂]⟩
  have hnot : (ψ = φ ∨ ψ = r₀ φ) → ¬ (r₂ ψ = φ ∨ r₂ ψ = r₀ φ) := by
    rintro (rfl | rfl) (e | e)
    · exact h.ne₂ _ e
    · exact h.ne₀₂ _ e.symm
    · rw [← h.comm] at e
      exact h.ne₀₂ φ (by rw [← h.invol₀ (r₂ φ), e])
    · exact h.ne₂ _ e
  rw [hA]
  revert e
  by_cases hA' : ψ = φ ∨ ψ = r₀ φ
  · rw [if_pos hA', if_neg (hnot hA')]
    simp only [hA', true_or, not_true, iff_false]
    revert p q
    decide
  by_cases hB : r₂ ψ = φ ∨ r₂ ψ = r₀ φ
  · rw [if_pos hB, if_neg hA']
    simp only [hA', hB, or_true, not_true, iff_false]
    revert p q
    decide
  · rw [if_neg hB, if_neg hA']
    simp only [hA', hB, or_self, not_false_iff, iff_true]
    revert p q
    decide

/-- **Off the tree a side is a boundary**: there is a finite set of polygons such that of the
sides off the tree exactly the given one is on its boundary. -/
private theorem exists_bound
    (hex : ∀ (H : Type) [CommGroup H], (∀ a : H, a * a = 1) →
      ∀ F : Φ → H, (∀ φ, F (r₁ φ) = F φ) →
        (∀ φ, (F (r₂ φ))⁻¹ * F (r₀ (r₂ φ)) = (F φ)⁻¹ * F (r₀ φ)) →
          ∃ P : Φ → H, (∀ φ, P (r₁ φ) = P φ) ∧ (∀ φ, P (r₂ φ) = P φ) ∧
            ∀ φ, (P φ)⁻¹ * P (r₀ φ) = (F φ)⁻¹ * F (r₀ φ))
    {T : Φ → Prop} (hT₀ : ∀ φ, T (r₀ φ) ↔ T φ) (hT₂ : ∀ φ, T (r₂ φ) ↔ T φ)
    (hspan : ∀ {α : Type} (P : Φ → α), (∀ φ, P (r₁ φ) = P φ) → (∀ φ, P (r₂ φ) = P φ) →
      (∀ φ, T φ → P (r₀ φ) = P φ) → ∀ φ, P (r₀ φ) = P φ)
    (φ : Φ) :
    ∃ D : Finset Φ, (∀ ψ, r₁ ψ ∈ D ↔ ψ ∈ D) ∧ (∀ ψ, r₀ ψ ∈ D ↔ ψ ∈ D) ∧
      ∀ ψ, ¬ T ψ → ((r₂ ψ ∈ D ↔ ψ ∈ D) ↔ ¬ OnSide r₀ r₂ φ ψ) := by
  classical
  let rel : Set (Φ →₀ ZMod 2) := boundRelations h T
  let Q := (Φ →₀ ZMod 2) ⧸ AddSubgroup.closure rel
  let : AddCommGroup Q := QuotientAddGroup.Quotient.addCommGroup _
  let g : Φ → Q := fun a => ((Finsupp.single a 1 : Φ →₀ ZMod 2) : Q)
  have htwo : ∀ q : Q, q + q = 0 := fun q => by
    induction q using QuotientAddGroup.induction_on with
    | _ c => rw [← QuotientAddGroup.mk_add, show c + c = 0 from
        Finsupp.ext fun a => CharTwo.add_self_eq_zero _]; rfl
  have heq : ∀ {p q : Q}, p + q = 0 → p = q := fun {p q} e =>
    add_right_cancel (e.trans (htwo q).symm)
  have hrel : ∀ c ∈ rel, (c : Q) = 0 := fun c hc =>
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure hc)
  have h1 : ∀ a, g (r₁ a) = g a := fun a => (heq (hrel _ (.inl ⟨a, rfl⟩))).symm
  have h0 : ∀ a, T a → g (r₀ a) = g a := fun a ha =>
    (heq (hrel _ (.inr (.inl ⟨a, ha, rfl⟩)))).symm
  have h2 : ∀ a, g (r₂ a) + g (r₀ (r₂ a)) = g a + g (r₀ a) := fun a => by
    refine (heq ?_).symm
    rw [← add_assoc]
    exact hrel _ (.inr (.inr ⟨a, rfl⟩))
  have hneg : ∀ q : Q, -q = q := fun q => neg_eq_of_add_eq_zero_left (htwo q)
  obtain ⟨P, hP₁, hP₂, hP⟩ := hex (Multiplicative Q) (fun a => htwo a.toAdd)
    (fun a => Multiplicative.ofAdd (g a)) (fun a => by simp [h1]) fun a => by
      simp only [← ofAdd_neg, ← ofAdd_add, hneg, h2]
  have hflat := hspan P hP₁ hP₂ (fun a ha => by
    have := hP a
    simp only [h0 a ha, inv_mul_cancel] at this
    exact (inv_mul_eq_one.1 this).symm) φ
  have hzero : ((Finsupp.single φ 1 + Finsupp.single (r₀ φ) 1 : Φ →₀ ZMod 2) : Q) = 0 := by
    have := hP φ
    rw [hflat, inv_mul_cancel, ← ofAdd_neg, ← ofAdd_add, hneg] at this
    exact (congrArg Multiplicative.toAdd this).symm
  have hi : ∀ (e : Perm Φ), (∀ b, e (e b) = b) → ∀ b ψ : Φ,
      (Finsupp.single b 1 : Φ →₀ ZMod 2) (e ψ) = (Finsupp.single (e b) 1 : Φ →₀ ZMod 2) ψ :=
    single_flip
  obtain ⟨n, hn₁, hn₀, hn₂⟩ :=
    exists_boundaryCount h hT₀ hT₂ ((QuotientAddGroup.eq_zero_iff _).1 hzero)
  have hx₀ : ∀ ψ, n (r₀ ψ) = n ψ := fun ψ => by
    have e := hn₀ ψ
    simp only [Finsupp.add_apply, hi r₀ h.invol₀, h.invol₀] at e
    rw [add_comm ((Finsupp.single (r₀ φ) 1 : Φ →₀ ZMod 2) ψ)] at e
    exact add_left_cancel e
  refine ⟨n.support, fun ψ => by simp [hn₁], fun ψ => by simp [hx₀], fun ψ hψ => ?_⟩
  have e := hn₂ ψ hψ
  have hmem : ∀ χ, (χ ∈ n.support ↔ n χ = 1) := fun χ => by
    rw [Finsupp.mem_support_iff]
    generalize n χ = z
    revert z
    decide
  rw [hmem, hmem]
  exact eq_iff_not_onSide h e

omit h in
/-- An orbit of an injective function inside a finite set closes up. -/
private theorem exists_iterate_eq_self {f : Φ → Φ} (hf : Function.Injective f) {D : Finset Φ}
    {φ : Φ} (hD : ∀ m, f^[m] φ ∈ D) : ∃ m, 0 < m ∧ f^[m] φ = φ := by
  classical
  obtain ⟨a, -, b, -, hab, e⟩ :=
    (Finset.range (D.card + 1)).exists_ne_map_eq_of_card_lt_of_maps_to
    (t := D) (by simp) (f := fun m => f^[m] φ) fun m _ => hD m
  rcases hab.lt_or_gt with hlt | hlt
  · exact ⟨b - a, by omega, Function.iterate_cancel hf e.symm⟩
  · exact ⟨a - b, by omega, Function.iterate_cancel hf e⟩

/-- **A function is equal at the ends of a side off the tree** when it is so on the tree, for a
side that alone, of those off the tree, is on the boundary of a finite set of polygons. -/
private theorem eq_of_bound {α : Type*} {T : Φ → Prop} (hT₂ : ∀ φ, T (r₂ φ) ↔ T φ)
    (hbound : ∀ φ, ¬ T φ → ∃ D : Finset Φ, (∀ ψ, r₁ ψ ∈ D ↔ ψ ∈ D) ∧
      (∀ ψ, r₀ ψ ∈ D ↔ ψ ∈ D) ∧
      ∀ ψ, ¬ T ψ → ((r₂ ψ ∈ D ↔ ψ ∈ D) ↔ ¬ OnSide r₀ r₂ φ ψ))
    (F' : Φ → α) (hF'₁ : ∀ φ, F' (r₁ φ) = F' φ) (hF'T : ∀ φ, T φ → F' (r₀ φ) = F' φ)
    (hmove : ∀ φ, F' (r₀ (r₂ φ)) = F' (r₂ φ) → F' (r₀ φ) = F' φ) :
    ∀ D : Finset Φ, (∀ ψ, r₁ ψ ∈ D ↔ ψ ∈ D) → (∀ ψ, r₀ ψ ∈ D ↔ ψ ∈ D) → ∀ φ ∈ D, ¬ T φ →
      (∀ ψ, ¬ T ψ → ((r₂ ψ ∈ D ↔ ψ ∈ D) ↔ ¬ OnSide r₀ r₂ φ ψ)) → F' (r₀ φ) = F' φ := by
  classical
  intro D h₁ h₀ φ hφ hφT hcross
  obtain ⟨k, hk⟩ : ∃ k, D.card = k := ⟨_, rfl⟩
  induction k using Nat.strong_induction_on generalizing D φ with
  | _ k ih =>
    set f : Φ → Φ := ⇑r₁ ∘ ⇑r₀ with hf
    have hfD : ∀ m (E : Finset Φ), (∀ ψ, r₁ ψ ∈ E ↔ ψ ∈ E) → (∀ ψ, r₀ ψ ∈ E ↔ ψ ∈ E) →
        (f^[m] φ ∈ E ↔ φ ∈ E) := fun m E e₁ e₀ => by
      induction m with
      | zero => rfl
      | succ m ihm =>
        rw [Function.iterate_succ_apply', hf, Function.comp_apply, e₁, e₀]
        exact ihm
    -- the polygon of the side closes up
    have hper : ∃ m, 0 < m ∧ f^[m] φ = φ := exists_iterate_eq_self
      (r₁.injective.comp r₀.injective) fun m => (hfD m D h₁ h₀).2 hφ
    have hfirst : ∃ m, 0 < m ∧ (f^[m] φ = φ ∨ f^[m] φ = r₀ φ) :=
      hper.imp fun m hm => ⟨hm.1, .inl hm.2⟩
    have hstep : ∀ m, 0 < m → m < Nat.find hfirst → F' (r₀ (f^[m] φ)) = F' (f^[m] φ) := by
      intro m hm hlt
      set ψ := f^[m] φ with hψ
      have hψD : ψ ∈ D := (hfD m D h₁ h₀).2 hφ
      by_cases hψT : T ψ
      · exact hF'T ψ hψT
      have hout : ¬ OnSide r₀ r₂ φ ψ := by
        have h2φ : r₂ φ ∉ D := fun e => ((hcross φ hφT).1 (iff_of_true e hφ)) (.inl rfl)
        rintro (e | e | e | e)
        · exact Nat.find_min hfirst hlt ⟨hm, .inl e⟩
        · exact Nat.find_min hfirst hlt ⟨hm, .inr e⟩
        · exact h2φ (e ▸ hψD)
        · exact h2φ ((h₀ _).1 (e ▸ hψD))
      have h2ψ : r₂ ψ ∈ D := ((hcross ψ hψT).2 hout).2 hψD
      obtain ⟨E, e₁, e₀, hE⟩ := hbound ψ hψT
      let D' : Finset Φ := D.filter fun χ => ¬ (χ ∈ E ↔ ψ ∈ E)
      have hD' : ∀ χ, χ ∈ D' ↔ χ ∈ D ∧ ¬ (χ ∈ E ↔ ψ ∈ E) := fun χ => Finset.mem_filter
      have hEψ : ψ ∈ E ↔ φ ∈ E := hfD m E e₁ e₀
      refine hmove ψ (ih D'.card ?_ D' (fun χ => by simp [hD', h₁, e₁])
        (fun χ => by simp [hD', h₀, e₀]) (r₂ ψ) ?_ (fun e => hψT ((hT₂ ψ).1 e)) ?_ rfl)
      · exact hk ▸ Finset.card_lt_card (Finset.filter_ssubset.2 ⟨φ, hφ, by simp [hEψ]⟩)
      · refine (hD' _).2 ⟨h2ψ, fun e => ?_⟩
        exact ((hE ψ hψT).1 e) (.inl rfl)
      intro χ hχT
      rw [onSide_r₂_left h]
      by_cases hχ : OnSide r₀ r₂ φ χ
      · have hno : ¬ OnSide r₀ r₂ ψ χ := fun hχψ => hout <| by
          rcases hχψ with rfl | rfl | rfl | rfl
          exacts [hχ, (onSide_r₀ h).1 hχ, (onSide_r₂ h).1 hχ,
            (onSide_r₂ h).1 ((onSide_r₀ h).1 hχ)]
        refine iff_of_true ?_ hno
        have hφ' : φ ∉ D' ∧ r₀ φ ∉ D' := ⟨fun e => ((hD' _).1 e).2 hEψ.symm,
          fun e => ((hD' _).1 e).2 ((e₀ φ).trans hEψ.symm)⟩
        have h2φ : r₂ φ ∉ D := fun e => ((hcross φ hφT).1 (iff_of_true e hφ)) (.inl rfl)
        have h2φ' : r₂ φ ∉ D' ∧ r₀ (r₂ φ) ∉ D' := ⟨fun e => h2φ ((hD' _).1 e).1,
          fun e => h2φ ((h₀ _).1 ((hD' _).1 e).1)⟩
        rcases hχ with rfl | rfl | rfl | rfl
        · exact iff_of_false h2φ'.1 hφ'.1
        · exact iff_of_false (h.comm φ ▸ h2φ'.2) hφ'.2
        · exact iff_of_false (by rw [h.invol₂]; exact hφ'.1) h2φ'.1
        · exact iff_of_false (by rw [← h.comm, h.invol₂]; exact hφ'.2) h2φ'.2
      have hD₂ := (hcross χ hχT).2 hχ
      rw [hD', hD', hD₂, ← hE χ hχT]
      by_cases hχD : χ ∈ D
      · simp only [hχD, true_and]
        have : ∀ a b c : Prop, ((¬ (a ↔ c)) ↔ ¬ (b ↔ c)) ↔ (a ↔ b) := fun a b c => by
          by_cases a <;> by_cases b <;> by_cases c <;> simp [*]
        exact this _ _ _
      · have hno : r₂ χ ∈ E ↔ χ ∈ E := (hE χ hχT).2 fun hχψ => hχD <| by
          rcases hχψ with rfl | rfl | rfl | rfl
          exacts [hψD, (h₀ _).2 hψD, h2ψ, (h₀ _).2 h2ψ]
        simp [hχD, hno]
    -- so the cocycle is trivial round the polygon
    obtain ⟨hpos, hend⟩ := Nat.find_spec hfirst
    have hwalk : ∀ m, 0 < m → m ≤ Nat.find hfirst → F' (f^[m] φ) = F' (r₀ φ) := by
      intro m
      induction m with
      | zero => intro hm; omega
      | succ m ihm =>
        intro _ hle
        rw [Function.iterate_succ_apply', hf, Function.comp_apply, hF'₁, ← hf]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rfl
        · rw [hstep m hm (by omega), ihm hm (by omega)]
    rcases hend with e | e
    · rw [← hwalk _ hpos le_rfl, e]
    · exact absurd e (iterate_ne h _ _)

/-- **Exactness modulo two suffices.** A flag surface on which every cocycle with values in a
commutative group of exponent two has a potential is exact. -/
theorem isExactSurface_of_exponent_two
    (hex : ∀ (H : Type) [CommGroup H], (∀ a : H, a * a = 1) →
      ∀ F : Φ → H, (∀ φ, F (r₁ φ) = F φ) →
        (∀ φ, (F (r₂ φ))⁻¹ * F (r₀ (r₂ φ)) = (F φ)⁻¹ * F (r₀ φ)) →
          ∃ P : Φ → H, (∀ φ, P (r₁ φ) = P φ) ∧ (∀ φ, P (r₂ φ) = P φ) ∧
            ∀ φ, (P φ)⁻¹ * P (r₀ φ) = (F φ)⁻¹ * F (r₀ φ)) :
    IsExactSurface r₀ r₁ r₂ := by
  classical
  obtain ⟨T, hT₀, hT₂, hspan, hgauge⟩ := exists_spanningTree h
  have hbound := fun φ (_ : ¬ T φ) => exists_bound h hex hT₀ hT₂ hspan φ
  intro H _ F hF₁ hF₂
  let u : Φ → H := fun φ => (F φ)⁻¹ * F (r₀ φ)
  obtain ⟨P, hP₁, hP₂, hP⟩ := hgauge u (fun φ => by simp [u, h.invol₀]) hF₂
  let F' : Φ → H := fun φ => F φ * (P φ)⁻¹
  have hiffu : ∀ φ, F' (r₀ φ) = F' φ ↔ P (r₀ φ) = P φ * u φ := fun φ => by
    simp only [F', u]
    rw [mul_inv_eq_iff_eq_mul, ← inv_mul_eq_iff_eq_mul, mul_inv_rev, inv_inv, mul_assoc, eq_comm]
  have hF'₁ : ∀ φ, F' (r₁ φ) = F' φ := fun φ => by simp [F', hF₁, hP₁]
  have hmove : ∀ φ, F' (r₀ (r₂ φ)) = F' (r₂ φ) → F' (r₀ φ) = F' φ := fun φ e => by
    rw [hiffu] at e ⊢
    rwa [h.comm, hP₂, hP₂, show u (r₂ φ) = u φ from hF₂ φ] at e
  have key := eq_of_bound h hT₂ hbound F' hF'₁ (fun φ hφ => (hiffu φ).2 (hP φ hφ)) hmove
  refine ⟨P, hP₁, hP₂, fun φ => inv_mul_eq_iff_eq_mul.2 ((hiffu φ).1 ?_)⟩
  by_cases hφ : T φ
  · exact (hiffu φ).2 (hP φ hφ)
  obtain ⟨D, h₁, h₀, hcross⟩ := hbound φ hφ
  by_cases hm : φ ∈ D
  · exact key D h₁ h₀ φ hm hφ hcross
  · have h2 : r₂ φ ∈ D := by_contra fun e => ((hcross φ hφ).1 (iff_of_false e hm)) (.inl rfl)
    refine hmove φ (key D h₁ h₀ _ h2 (fun e => hφ ((hT₂ φ).1 e)) fun ψ hψ => ?_)
    rw [hcross ψ hψ, onSide_r₂_left h]

end NormalSurfaces.Haken
