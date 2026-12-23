/-
Every datum of an open-closed surface is built from the elementary data.
-/
import Canon.Lemmas.OpenClosedTFT.Data.SingleCycle
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Option

/-!
# Generation of surface data

Every datum of an open-closed surface arises from the empty datum, the disc, the pair of pants,
the annulus of the zipper, the half-disc and the open pair of pants by renaming, disjoint union
and gluing, so a property stable under these operations that holds for the six data holds for
all.

## Main definitions

* `OpenClosedTFT.SurfaceDatum.connected`: the datum of a connected surface.
* `OpenClosedTFT.SurfaceDatum.IsGluingClosed`: the hypotheses on a property.

## Main statements

* `OpenClosedTFT.SurfaceDatum.IsGluingClosed.of_finite`: such a property holds for every datum.
-/

open Equiv

namespace OpenClosedTFT.SurfaceDatum

variable {γ γ' α α' : Type}

/-- The datum of a connected surface with successor `σ`, `w` windows and genus `g`. -/
abbrev connected (γ : Type) (σ : Perm α) (w g : ℕ) : SurfaceDatum.{0, 0, 0} γ α where
  Comp := Unit
  circ _ := ()
  intv _ := ()
  succ := σ
  intv_succ _ := rfl
  windows _ := w
  genus _ := g

/-- The datum of the empty surface. -/
abbrev emptyDatum : SurfaceDatum.{0, 0, 0} Empty Empty where
  Comp := Empty
  circ := id
  intv := id
  succ := 1
  intv_succ := Empty.rec
  windows := Empty.elim
  genus := Empty.elim

/-- A datum with a single component is the connected datum of its numbers. -/
def isoConnected (d : SurfaceDatum.{0, 0, 0} γ α) (p : d.Comp) (hp : ∀ q, q = p) :
    Iso (connected γ d.succ (d.windows p) (d.genus p)) d where
  compEquiv := ⟨fun _ => p, fun _ => (), fun _ => rfl, fun q => (hp q).symm⟩
  circ_eq _ := (hp _).symm
  intv_eq _ := (hp _).symm
  succ_eq := rfl
  windows_eq _ := rfl
  genus_eq _ := rfl

/-- A property of data over finite types which holds for the elementary data and is stable under
isomorphism, renaming, disjoint union and gluing. -/
structure IsGluingClosed (P : ∀ ⦃γ α : Type⦄, SurfaceDatum.{0, 0, 0} γ α → Prop) : Prop where
  /-- Stable under isomorphism. -/
  iso : ∀ ⦃γ α : Type⦄ [Finite γ] [Finite α] ⦃d e : SurfaceDatum.{0, 0, 0} γ α⦄,
    Iso d e → P d → P e
  /-- Stable under renaming. -/
  relabel : ∀ ⦃γ α γ' α' : Type⦄ [Finite γ] [Finite α] ⦃d : SurfaceDatum.{0, 0, 0} γ α⦄
    (e : γ ≃ γ') (f : α ≃ α'), P d → P (d.relabel e f)
  /-- Stable under disjoint union. -/
  union : ∀ ⦃γ α γ' α' : Type⦄ [Finite γ] [Finite α] [Finite γ'] [Finite α']
    ⦃d : SurfaceDatum.{0, 0, 0} γ α⦄ ⦃e : SurfaceDatum.{0, 0, 0} γ' α'⦄,
    P d → P e → P (d.disjointUnion e)
  /-- Stable under gluing two circles. -/
  glueCircles : ∀ ⦃γ α : Type⦄ [Finite γ] [Finite α] ⦃d : SurfaceDatum.{0, 0, 0} γ α⦄ ⦃c c' : γ⦄,
    c ≠ c' → P d → P (d.glueCircles c c')
  /-- Stable under gluing two intervals. -/
  glueIntervals : ∀ ⦃γ α : Type⦄ [Finite γ] [Finite α] ⦃d : SurfaceDatum.{0, 0, 0} γ α⦄
    ⦃a b : α⦄, a ≠ b → P d → P (d.glueIntervals a b)
  /-- The empty surface. -/
  empty : P emptyDatum
  /-- The disc. -/
  disc : P (connected Unit (1 : Perm Empty) 0 0)
  /-- The pair of pants. -/
  pants : P (connected (Fin 3) (1 : Perm Empty) 0 0)
  /-- The annulus with one interval. -/
  zipper : P (connected Unit (1 : Perm Unit) 0 0)
  /-- The half-disc. -/
  halfDisc : P (connected Empty (1 : Perm Unit) 0 0)
  /-- The open pair of pants. -/
  openPants : P (connected Empty (finRotate 3) 0 0)

section Glued

variable {γ α : Type} (d : SurfaceDatum.{0, 0, 0} γ α)

/-- Gluing circles of two components adds their windows. -/
theorem glueCircles_windows {c c' : γ} (h : d.circ c ≠ d.circ c') :
    (d.glueCircles c c').windows ⟨d.circ c, Or.inl rfl⟩ =
      d.windows (d.circ c) + d.windows (d.circ c') := by
  simp [glueCircles, mergeCount, h]

/-- Gluing circles of two components adds their genera. -/
theorem glueCircles_genus {c c' : γ} (h : d.circ c ≠ d.circ c') :
    (d.glueCircles c c').genus ⟨d.circ c, Or.inl rfl⟩ =
      d.genus (d.circ c) + d.genus (d.circ c') := by
  simp [glueCircles, mergeCount, h]

/-- Gluing circles of one component keeps its windows. -/
theorem glueCircles_windows_self {c c' : γ} (h : d.circ c = d.circ c') :
    (d.glueCircles c c').windows ⟨d.circ c, Or.inl rfl⟩ = d.windows (d.circ c) := by
  simp [glueCircles, mergeCount, h]

/-- Gluing circles of one component adds a handle. -/
theorem glueCircles_genus_self {c c' : γ} (h : d.circ c = d.circ c') :
    (d.glueCircles c c').genus ⟨d.circ c, Or.inl rfl⟩ = d.genus (d.circ c) + 1 := by
  simp [glueCircles, mergeCount, h]

/-- Gluing intervals of two components adds their windows and the new ones. -/
theorem glueIntervals_windows [DecidableEq α] {a b : α} (h : d.intv a ≠ d.intv b) :
    (d.glueIntervals a b).windows ⟨d.intv a, Or.inl rfl⟩ =
      d.windows (d.intv a) + d.windows (d.intv b) + newWindows d.succ a b := by
  simp only [glueIntervals, mergeCount, if_pos, ne_eq, h, not_false_eq_true, and_self]
  congr!

/-- Gluing intervals of two components adds their genera. -/
theorem glueIntervals_genus {a b : α} (h : d.intv a ≠ d.intv b) :
    (d.glueIntervals a b).genus ⟨d.intv a, Or.inl rfl⟩ =
      d.genus (d.intv a) + d.genus (d.intv b) := by
  simp [glueIntervals, mergeCount, h]

/-- The successor after gluing intervals is `gluedSucc`. -/
theorem glueIntervals_succ_apply [DecidableEq α] {a b : α} (x : {x : α // x ≠ a ∧ x ≠ b}) :
    ((d.glueIntervals a b).succ x : α) = gluedSucc d.succ a b x := by
  simp only [glueIntervals, Perm.subtypePerm_apply]
  congr!

end Glued

/-- Leaving out the two `none`s of a sum of two `Option`s. -/
def sumOptionEquiv (X Y : Type) :
    X ⊕ Y ≃ {x : Option X ⊕ Option Y // x ≠ Sum.inl none ∧ x ≠ Sum.inr none} where
  toFun := Sum.elim (fun x => ⟨Sum.inl (some x), by simp⟩) (fun y => ⟨Sum.inr (some y), by simp⟩)
  invFun
    | ⟨Sum.inl (some x), _⟩ => Sum.inl x
    | ⟨Sum.inr (some y), _⟩ => Sum.inr y
    | ⟨Sum.inl none, h⟩ => absurd rfl h.1
    | ⟨Sum.inr none, h⟩ => absurd rfl h.2
  left_inv := by rintro (x | y) <;> rfl
  right_inv := by
    rintro ⟨(_ | x) | (_ | y), h₁, h₂⟩
    exacts [absurd rfl h₁, rfl, absurd rfl h₂, rfl]

/-- Leaving out the two new points of a double `Option`. -/
def optionOptionEquiv (X : Type) :
    X ≃ {x : Option (Option X) // x ≠ none ∧ x ≠ some none} where
  toFun x := ⟨some (some x), by simp⟩
  invFun
    | ⟨some (some x), _⟩ => x
    | ⟨none, h⟩ => absurd rfl h.1
    | ⟨some none, h⟩ => absurd rfl h.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨_ | _ | x, h₁, h₂⟩
    exacts [absurd rfl h₁, absurd rfl h₂, rfl]

/-- The part of a datum on a set of components. -/
def restrict (d : SurfaceDatum.{0, 0, 0} γ α) (s : d.Comp → Prop) :
    SurfaceDatum.{0, 0, 0} {c : γ // s (d.circ c)} {a : α // s (d.intv a)} where
  Comp := {p // s p}
  circ c := ⟨d.circ c, c.2⟩
  intv a := ⟨d.intv a, a.2⟩
  succ := d.succ.subtypePerm fun a => by rw [d.intv_succ]
  intv_succ a := Subtype.ext (d.intv_succ a)
  windows p := d.windows p
  genus p := d.genus p

namespace IsGluingClosed

variable {P : ∀ ⦃γ α : Type⦄, SurfaceDatum.{0, 0, 0} γ α → Prop} (h : IsGluingClosed P)
include h

/-- Renaming the pieces of a connected datum. -/
theorem congr [Finite γ] [Finite α] {σ : Perm α} {σ' : Perm α'} {w g : ℕ} (e : γ ≃ γ')
    (f : α ≃ α') (hσ : ∀ x, f (σ x) = σ' (f x)) (hP : P (connected γ σ w g)) :
    P (connected γ' σ' w g) := by
  have : σ' = f.permCongr σ := Equiv.ext fun x => by simp [hσ]
  subst this
  exact h.relabel e f hP

/-- Renaming the circles of a connected datum. -/
theorem congrCircles [Finite γ] [Finite α] {σ : Perm α} {w g : ℕ} (e : γ ≃ γ')
    (hP : P (connected γ σ w g)) : P (connected γ' σ w g) :=
  h.congr e (Equiv.refl α) (fun _ => rfl) hP

/-- A datum with a single component gives the connected datum of its numbers. -/
theorem of_single [Finite γ] [Finite α] {d : SurfaceDatum.{0, 0, 0} γ α} (hd : P d) {σ : Perm α}
    {w g : ℕ} (p : d.Comp) (hp : ∀ q, q = p) (hσ : d.succ = σ) (hw : d.windows p = w)
    (hg : d.genus p = g) : P (connected γ σ w g) := by
  subst hσ hw hg
  exact h.iso (isoConnected d p hp).symm hd

/-- Two connected surfaces glued along a circle. -/
theorem joinCircles [Finite γ] [Finite γ'] [Finite α] [Finite α'] {σ : Perm α} {σ' : Perm α'}
    {w g w' g' : ℕ} (h₁ : P (connected (Option γ) σ w g))
    (h₂ : P (connected (Option γ') σ' w' g')) :
    P (connected (γ ⊕ γ') (Perm.sumCongr σ σ') (w + w') (g + g')) := by
  classical
  refine h.congrCircles (sumOptionEquiv γ γ').symm ?_
  have hd := h.glueCircles (c := Sum.inl none) (c' := Sum.inr none) Sum.inl_ne_inr (h.union h₁ h₂)
  refine h.of_single hd ⟨Sum.inl (), Or.inl rfl⟩ ?_ rfl
    (glueCircles_windows _ Sum.inl_ne_inr) (glueCircles_genus _ Sum.inl_ne_inr)
  rintro ⟨(⟨⟩ | ⟨⟩), hr⟩
  · rfl
  · exact absurd hr (by simp [disjointUnion])

/-- A connected surface glued to itself along two circles. -/
theorem addGenus [Finite γ] [Finite α] {σ : Perm α} {w g : ℕ}
    (h₁ : P (connected (Option (Option γ)) σ w g)) : P (connected γ σ w (g + 1)) := by
  classical
  refine h.congrCircles (optionOptionEquiv γ).symm ?_
  have hd := h.glueCircles (c := none) (c' := some none) nofun h₁
  refine h.of_single hd ⟨(), Or.inl rfl⟩ ?_ rfl (glueCircles_windows_self _ rfl)
    (glueCircles_genus_self _ rfl)
  rintro ⟨⟨⟩, hr⟩
  rfl

/-- Two single boundary cycles glued along intervals. -/
theorem joinCycles [Finite γ] [Finite γ'] [Finite α] [Finite α'] {σ : Perm (Option α)}
    {σ' : Perm (Option α')} {g g' : ℕ} (hσ : ∀ u, σ.SameCycle u none)
    (hσ' : ∀ v, σ'.SameCycle v none) (h₁ : P (connected γ σ 0 g))
    (h₂ : P (connected γ' σ' 0 g')) :
    ∃ (τ : Perm (α ⊕ α')) (w : ℕ), (∀ x y, τ.SameCycle x y) ∧
      (Nonempty (α ⊕ α') → w = 0) ∧ (IsEmpty (α ⊕ α') → w = 1) ∧
      P (connected (γ ⊕ γ') τ w (g + g')) := by
  classical
  let π : Perm {x : Option α ⊕ Option α' // x ≠ Sum.inl none ∧ x ≠ Sum.inr none} :=
    (gluedSucc (Perm.sumCongr σ σ') (Sum.inl none) (Sum.inr none)).subtypePerm
    fun x => gluedSucc_mem_iff (Perm.sumCongr σ σ') (Sum.inl none) (Sum.inr none) x
  let e := sumOptionEquiv α α'
  refine ⟨e.symm.permCongr π, newWindows (Perm.sumCongr σ σ') (Sum.inl none) (Sum.inr none),
    fun x y => ?_, fun hne => ?_, fun he => ?_, ?_⟩
  · have hπ : π.SameCycle (e x) (e y) :=
      (Perm.sameCycle_subtypePerm (p := fun x => x ≠ Sum.inl none ∧ x ≠ Sum.inr none)).2
        (sameCycle_gluedSucc_sum σ σ' none none hσ hσ' (e x).2 (e y).2)
    obtain ⟨i, hi⟩ := hπ.exists_nat_pow_eq
    refine ⟨i, ?_⟩
    rw [zpow_natCast, ← Equiv.permCongrHom_coe, ← map_pow, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply, Equiv.symm_symm, hi, Equiv.symm_apply_apply]
  · obtain ⟨x | x⟩ := hne
    · refine newWindows_sum_eq_zero σ σ' none none (Or.inl fun he => ?_)
      exact nomatch ((hσ (some x)).symm.eq_of_left he)
    · refine newWindows_sum_eq_zero σ σ' none none (Or.inr fun he => ?_)
      exact nomatch ((hσ' (some x)).symm.eq_of_left he)
  · obtain ⟨hα, hα'⟩ := isEmpty_sum.1 he
    convert newWindows_sum_eq_one σ σ' none none (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · refine h.congr (Equiv.refl _) e.symm (σ := π) (fun x => by simp) ?_
    have hd := h.glueIntervals (a := Sum.inl none) (b := Sum.inr none) Sum.inl_ne_inr
      (h.union h₁ h₂)
    refine h.of_single hd ⟨Sum.inl (), Or.inl rfl⟩ ?_
      (Equiv.ext fun x => Subtype.ext (glueIntervals_succ_apply _ x))
      ((glueIntervals_windows _ Sum.inl_ne_inr).trans (zero_add _))
      (glueIntervals_genus _ Sum.inl_ne_inr)
    rintro ⟨(⟨⟩ | ⟨⟩), hr⟩
    · rfl
    · exact absurd hr (by simp [disjointUnion])

/-- The spheres with holes. -/
theorem sphere : ∀ n : ℕ, P (connected (Fin n) (1 : Perm Empty) 0 0) := by
  have e : Perm.sumCongr (1 : Perm Empty) (1 : Perm Empty) = 1 := Perm.sumCongr_one
  have hj : ∀ {γ₁ γ₂ : Type} [Finite γ₁] [Finite γ₂] (m : ℕ),
      γ₁ ⊕ γ₂ ≃ Fin m → P (connected (Option γ₁) (1 : Perm Empty) 0 0) →
      P (connected (Option γ₂) (1 : Perm Empty) 0 0) → P (connected (Fin m) (1 : Perm Empty) 0 0) :=
    fun m q h₁ h₂ => h.congr q (Equiv.equivEmpty _) (fun x => isEmptyElim x) (h.joinCircles h₁ h₂)
  have h1 : P (connected (Option Empty) (1 : Perm Empty) 0 0) :=
    h.congrCircles (Equiv.ofUnique _ _) h.disc
  have h3 : P (connected (Option (Fin 2)) (1 : Perm Empty) 0 0) :=
    h.congrCircles (finSuccEquiv 2) h.pants
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  match n with
  | 0 => exact hj 0 (Equiv.equivOfIsEmpty _ _) h1 h1
  | 1 => exact h.congrCircles (Equiv.ofUnique _ _) h.disc
  | 2 => exact hj 2 (Equiv.sumEmpty _ _) h3 h1
  | 3 => exact h.pants
  | n + 4 =>
    exact hj (n + 4) (finSumFinEquiv (m := n + 2) (n := 2))
      (h.congrCircles (finSuccEquiv (n + 2)) (ih (n + 3) (by omega))) h3

/-- A single boundary cycle. -/
theorem polygon : ∀ {α : Type} [Finite α] [Nonempty α] (σ : Perm α), (∀ x y, σ.SameCycle x y) →
    P (connected Empty σ 0 0) := by
  suffices hrot : ∀ n, P (connected Empty (finRotate (n + 1)) 0 0) by
    intro α _ _ σ hσ
    obtain ⟨f, hf⟩ := exists_finRotate_conj σ hσ
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := α)).ne'
    revert f
    rw [hm]
    intro f hf
    subst hf
    exact h.congr (Equiv.refl _) f (σ := finRotate (m + 1)) (fun x => by simp) (hrot m)
  have hrs : ∀ (n : ℕ) (x y : Fin (n + 1)), (finRotate (n + 1)).SameCycle x y := by
    intro n x y
    match n with
    | 0 => exact ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
    | n + 1 =>
      exact isCycle_finRotate.sameCycle
        (by simp [finRotate_apply]) (by simp [finRotate_apply])
  have hopt : ∀ (n : ℕ), P (connected Empty (finRotate (n + 1)) 0 0) →
      ∃ σ : Perm (Option (Fin n)), (∀ x y, σ.SameCycle x y) ∧ P (connected Empty σ 0 0) := by
    intro n hn
    let f : Fin (n + 1) ≃ Option (Fin n) := finSuccEquiv n
    refine ⟨f.permCongr (finRotate _), fun x y => ?_,
      h.congr (Equiv.refl _) f (fun x => by simp) hn⟩
    obtain ⟨i, hi⟩ := (hrs n (f.symm x) (f.symm y)).exists_nat_pow_eq
    exact ⟨i, by rw [zpow_natCast, ← Equiv.permCongrHom_coe, ← map_pow, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]⟩
  have hj : ∀ (m₁ m₂ m : ℕ), m₁ + m₂ = m + 1 → P (connected Empty (finRotate (m₁ + 1)) 0 0) →
      P (connected Empty (finRotate (m₂ + 1)) 0 0) →
      P (connected Empty (finRotate (m + 1)) 0 0) := by
    intro m₁ m₂ m hm h₁ h₂
    obtain ⟨σ₁, hσ₁, h₁⟩ := hopt m₁ h₁
    obtain ⟨σ₂, hσ₂, h₂⟩ := hopt m₂ h₂
    obtain ⟨τ, w, hτ, hw, -, hP⟩ := h.joinCycles (fun u => hσ₁ u none) (fun v => hσ₂ v none) h₁ h₂
    have : Nonempty (Fin m₁ ⊕ Fin m₂) := ⟨(finSumFinEquiv.trans (finCongr hm)).symm 0⟩
    rw [hw this, add_zero] at hP
    obtain ⟨f, hf⟩ := exists_finRotate_conj τ hτ
    have hc : Nat.card (Fin m₁ ⊕ Fin m₂) = m + 1 := by simp [hm]
    revert f
    rw [hc]
    intro f hf
    subst hf
    exact h.congr (Equiv.sumEmpty _ _) f.symm (fun x => by simp) hP
  have h1 : P (connected Empty (finRotate 1) 0 0) :=
    h.congr (Equiv.refl _) (Equiv.ofUnique _ _) (fun _ => Subsingleton.elim _ _) h.halfDisc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h1
    | 1 => exact hj 2 0 1 rfl h.openPants h1
    | 2 => exact h.openPants
    | n + 3 => exact hj (n + 2) 2 (n + 3) rfl (ih _ (by omega)) h.openPants

/-- An annulus with a window. -/
theorem window : P (connected Unit (1 : Perm Empty) 1 0) := by
  have hO : ∀ (σ : Perm (Option Empty)) u, σ.SameCycle u none := fun σ u =>
    ⟨0, Subsingleton.elim _ _⟩
  have ho : Unit ≃ Option Empty := Equiv.ofUnique _ _
  have h1 : P (connected Unit (1 : Perm (Option Empty)) 0 0) :=
    h.congr (Equiv.refl _) ho (fun _ => Subsingleton.elim _ _) h.zipper
  have h2 : P (connected Empty (1 : Perm (Option Empty)) 0 0) :=
    h.congr (Equiv.refl _) ho (fun _ => Subsingleton.elim _ _) h.halfDisc
  obtain ⟨τ, w, -, -, hw, hP⟩ := h.joinCycles (hO 1) (hO 1) h1 h2
  rw [hw inferInstance] at hP
  exact h.congr (Equiv.sumEmpty _ _) (Equiv.equivEmpty _) (fun x => isEmptyElim x) hP

/-- An annulus with a boundary cycle. -/
theorem crown {α : Type} [Finite α] [Nonempty α] (σ : Perm α) (hσ : ∀ x y, σ.SameCycle x y) :
    P (connected Unit σ 0 0) := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := α)).ne'
  have hrot : ∀ x y : Fin (n + 2), (finRotate (n + 2)).SameCycle x y := fun x y =>
    isCycle_finRotate.sameCycle (by simp [finRotate_apply]) (by simp [finRotate_apply])
  let f : Fin (n + 2) ≃ Option (Fin (n + 1)) := finSuccEquiv (n + 1)
  have hf : ∀ u, (f.permCongr (finRotate (n + 2))).SameCycle u none := fun u => by
    obtain ⟨i, hi⟩ := (hrot (f.symm u) (f.symm none)).exists_nat_pow_eq
    exact ⟨i, by rw [zpow_natCast, ← Equiv.permCongrHom_coe, ← map_pow, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply, hi, Equiv.apply_symm_apply]⟩
  obtain ⟨τ, w, hτ, hw, -, hP⟩ := h.joinCycles
    (σ := (1 : Perm (Option Empty))) (fun _ => ⟨0, Subsingleton.elim _ _⟩) hf
    (h.congr (Equiv.refl _) (Equiv.ofUnique _ _) (fun _ => Subsingleton.elim _ _) h.zipper)
    (h.congr (Equiv.refl _) f (fun x => by simp) (h.polygon _ hrot))
  rw [hw ⟨Sum.inr 0⟩, add_zero] at hP
  obtain ⟨g₁, hg₁⟩ := exists_finRotate_conj τ hτ
  obtain ⟨g₂, hg₂⟩ := exists_finRotate_conj σ hσ
  have hc : Nat.card (Empty ⊕ Fin (n + 1)) = Nat.card α := by simp [hn]
  revert g₁
  rw [hc]
  intro g₁ hg₁
  subst hg₁ hg₂
  exact h.congr (Equiv.sumEmpty _ _) (g₁.symm.trans g₂) (fun x => by simp) hP

/-- A connected surface without intervals. -/
theorem closedPieces : ∀ (w g : ℕ) (γ : Type) [Finite γ],
    P (connected γ (1 : Perm Empty) w g) := by
  have hg : ∀ (g : ℕ) (γ : Type) [Finite γ], P (connected γ (1 : Perm Empty) 0 g) := by
    intro g
    induction g with
    | zero => exact fun γ _ => h.congrCircles (Finite.equivFin γ).symm (h.sphere (Nat.card γ))
    | succ g ih => exact fun γ _ => h.addGenus (ih _)
  intro w g
  induction w with
  | zero => exact hg g
  | succ w ih =>
    intro γ _
    exact h.congr (Equiv.sumEmpty γ Empty) (Equiv.equivEmpty _) (fun x => isEmptyElim x)
      (h.joinCircles (ih (Option γ)) (h.congrCircles (Equiv.ofUnique Unit (Option Empty)) h.window))

/-- Every connected datum. -/
theorem connected_of_finite [Finite γ] [Finite α] (σ : Perm α) (w g : ℕ) :
    P (connected γ σ w g) := by
  induction hn : Nat.card α using Nat.strong_induction_on generalizing α γ σ with
  | _ n ih =>
    classical
    rcases isEmpty_or_nonempty α with hα | hα
    · exact h.congr (Equiv.refl _) (Equiv.equivEmpty α).symm (fun x => isEmptyElim x)
        (h.closedPieces w g γ)
    obtain ⟨a⟩ := hα
    have hS : ∀ x, σ.SameCycle a (σ x) ↔ σ.SameCycle a x := fun x => Perm.sameCycle_apply_right
    have : Nonempty {x // σ.SameCycle a x} := ⟨⟨a, Perm.SameCycle.refl σ a⟩⟩
    have hlt : Nat.card {x // ¬ σ.SameCycle a x} < n :=
      hn ▸ Finite.card_subtype_lt (x := a) (fun hne => hne (Perm.SameCycle.refl σ a))
    have hc : P (connected Unit (σ.subtypePerm hS) 0 0) :=
      h.crown _ fun x y => Perm.sameCycle_subtypePerm.2 (x.2.symm.trans y.2)
    have hr : P (connected (Option γ) (σ.subtypePerm fun x => not_congr (hS x)) w g) :=
      ih _ hlt _ rfl
    refine h.congr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty γ Empty))
      (Equiv.sumCompl fun x => σ.SameCycle a x) ?_
      (show P (connected (Empty ⊕ γ) (Perm.sumCongr (σ.subtypePerm hS)
          (σ.subtypePerm fun x => not_congr (hS x))) w g) from ?_)
    · rintro (x | x) <;> simp
    · have hj := h.joinCircles (h.congrCircles (Equiv.ofUnique Unit (Option Empty)) hc) hr
      rwa [Nat.zero_add, Nat.zero_add] at hj

/-- A property stable under the operations and true of the elementary data holds for every
datum over finite types. -/
theorem of_finite [Finite γ] [Finite α] (d : SurfaceDatum.{0, 0, 0} γ α) : P d := by
  induction hn : Nat.card d.Comp using Nat.strong_induction_on generalizing γ α with
  | _ n ih =>
    classical
    rcases isEmpty_or_nonempty d.Comp with hc | hc
    · have : IsEmpty γ := d.circ.isEmpty
      have : IsEmpty α := d.intv.isEmpty
      refine h.iso ?_ (h.relabel (Equiv.equivEmpty γ).symm (Equiv.equivEmpty α).symm h.empty)
      exact ⟨(Equiv.equivEmpty d.Comp).symm, fun c => isEmptyElim c, fun a => isEmptyElim a,
        Equiv.ext fun a => isEmptyElim a, fun p => Empty.elim p, fun p => Empty.elim p⟩
    obtain ⟨p⟩ := hc
    by_cases hone : ∀ q, q = p
    · exact h.iso (isoConnected d p hone) (h.connected_of_finite d.succ _ _)
    obtain ⟨q, hq⟩ := not_forall.1 hone
    have h₁ := ih _ (hn ▸ Finite.card_subtype_lt (p := (· = p)) hq) (restrict d (· = p)) rfl
    have h₂ := ih _ (hn ▸ Finite.card_subtype_lt (p := (¬ · = p)) (x := p) (not_not.2 rfl))
      (restrict d (¬ · = p)) rfl
    refine h.iso ?_ (h.relabel (Equiv.sumCompl fun c => d.circ c = p)
      (Equiv.sumCompl fun a => d.intv a = p) (h.union h₁ h₂))
    refine ⟨Equiv.sumCompl (· = p), fun c => ?_, fun a => ?_, Equiv.ext fun a => ?_, ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := (Equiv.sumCompl fun c => d.circ c = p).surjective c
      show Equiv.sumCompl _ (Sum.map _ _ ((Equiv.sumCompl _).symm _)) = _
      rw [Equiv.symm_apply_apply]
      rcases x with x | x <;> rfl
    · obtain ⟨x, rfl⟩ := (Equiv.sumCompl fun a => d.intv a = p).surjective a
      show Equiv.sumCompl _ (Sum.map _ _ ((Equiv.sumCompl _).symm _)) = _
      rw [Equiv.symm_apply_apply]
      rcases x with x | x <;> rfl
    · obtain ⟨x, rfl⟩ := (Equiv.sumCompl fun a => d.intv a = p).surjective a
      show Equiv.sumCompl _ (Perm.sumCongr _ _ ((Equiv.sumCompl _).symm _)) = _
      rw [Equiv.symm_apply_apply]
      rcases x with x | x <;> rfl
    · rintro (x | x) <;> rfl
    · rintro (x | x) <;> rfl

end IsGluingClosed

end OpenClosedTFT.SurfaceDatum
