import Canon.Lemmas.StableHomotopy.LevelHomotopy
import Canon.Lemmas.StableHomotopy.LevelwiseEquivalence
import Canon.Lemmas.StableHomotopy.LoopSuspensionAdjunction

/-!
# Maps between smash products of a spectrum with spaces

For a spectrum `X` a map of pairs `(Z, A) → (Z', A')` gives a map `X ∧ (Z/A) → X ∧ (Z'/A')`, and a
map `S¹ ∧ Z → Z'` of pointed spaces gives a map `X ∧ Z → Ω (X ∧ Z')`. Homotopic maps give maps that
agree on homotopy groups.

## Main definitions

* `SequentialSpectrum.smashMap X g hg`: the map `X ∧ (Z/A) → X ∧ (Z'/A')`.
* `SequentialSpectrum.smashLoop X κ hκ`: the map `X ∧ Z → Ω (X ∧ Z')`.
* `SequentialSpectrum.smashAssoc X`: the map `X ∧ (Z/A ∧ S¹) → (X ∧ Z/A) ∧ S¹`.
-/

universe u v

open CategoryTheory GenLoop
open scoped unitInterval

noncomputable section

namespace SequentialSpectrum

variable (X : SequentialSpectrum.{u}) {Z Z' : Type v} [TopologicalSpace Z] [TopologicalSpace Z']
  {P : Type*} [TopologicalSpace P] {A : Set Z} {A' : Set Z'} {z₀ : Z} {z₀' : Z'}

/-- The family of maps `X_n ∧ (Z/A) → X_n ∧ (Z'/A')` of a family of maps of pairs. -/
def smashFamily [LocallyCompactSpace P] (κ : C(P × Z, Z')) (hκ : ∀ p, ∀ z ∈ A, κ (p, z) ∈ A')
    (n : ℕ) : C(X.SmashSpace Z A n × P, X.SmashSpace Z' A' n) where
  toFun q := Quot.map (fun r : X.space n × Z => (r.1, κ (q.2, r.2)))
    (fun _ _ h => ⟨h.1.imp id (hκ q.2 _), h.2.imp id (hκ q.2 _)⟩) q.1
  continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_left
    (continuous_quot_mk.comp (by fun_prop))

/-- The map `X ∧ (Z/A) → X ∧ (Z'/A')` of a map of pairs. -/
def smashMap (g : C(Z, Z')) (hg : Set.MapsTo g A A') :
    X.smashPair Z A z₀ ⟶ X.smashPair Z' A' z₀' where
  app n := ⟨Quot.map (fun r : X.space n × Z => (r.1, g r.2))
      fun _ _ h => ⟨h.1.imp id (hg ·), h.2.imp id (hg ·)⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))⟩
  app_base _ := X.smashSpace_eq_base z₀' (Or.inl rfl)
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- Homotopic maps of pairs give maps of smash products that agree on homotopy groups. -/
theorem homotopyGroupMap_smashMap_eq {g g' : C(Z, Z')} (hg : Set.MapsTo g A A')
    (hg' : Set.MapsTo g' A A') (K : C(I × Z, Z')) (hK : ∀ s, ∀ z ∈ A, K (s, z) ∈ A')
    (h0 : ∀ z, K (0, z) = g z) (h1 : ∀ z, K (1, z) = g' z) (n : ℤ) :
    (X.smashMap g hg : X.smashPair Z A z₀ ⟶ X.smashPair Z' A' z₀').homotopyGroupMap n =
      (X.smashMap g' hg' : X.smashPair Z A z₀ ⟶ X.smashPair Z' A' z₀').homotopyGroupMap n :=
  homotopyGroupMap_eq_of_levelHomotopy (X.smashFamily K hK)
    (fun k => Quot.ind fun r =>
      congrArg (fun z => (Quot.mk _ (r.1, z) : X.SmashSpace Z' A' k)) (h0 r.2))
    (fun k => Quot.ind fun r =>
      congrArg (fun z => (Quot.mk _ (r.1, z) : X.SmashSpace Z' A' k)) (h1 r.2))
    (fun _ _ => X.smashSpace_eq_base z₀' (Or.inl rfl)) n

/-- A map of pairs homotopic to the identity gives a weak equivalence. -/
theorem weakEquivalences_smashMap {g : C(Z, Z)} (hg : Set.MapsTo g A A) (K : C(I × Z, Z))
    (hK : ∀ s, ∀ z ∈ A, K (s, z) ∈ A) (h0 : ∀ z, K (0, z) = z) (h1 : ∀ z, K (1, z) = g z) :
    weakEquivalences (X.smashMap g hg : X.smashPair Z A z₀ ⟶ X.smashPair Z A z₀) := by
  intro n
  rw [← X.homotopyGroupMap_smashMap_eq (g := .id Z) (fun _ h => h) hg K hK h0 h1]
  have : (X.smashMap (.id Z) (fun _ h => h) : X.smashPair Z A z₀ ⟶ X.smashPair Z A z₀) = 𝟙 _ :=
    hom_ext fun _ => Quot.ind fun _ => rfl
  exact this ▸ weakEquivalences.id_mem _ n

/-- The map `X ∧ ((Z/A) ∧ S¹) → (X ∧ Z/A) ∧ S¹`, `[x, (z, t)] ↦ [[x, z], t]`. -/
def smashAssoc : X.smashPair (Z × I) {p | p.1 ∈ A ∨ p.2 ∈ ({0, 1} : Set I)} (z₀, 0) ⟶
    (X.smashPair Z A z₀).suspension where
  app n := ⟨Quot.lift (fun r : X.space n × (Z × I) =>
        (X.smashPair Z A z₀).suspensionMk n (Quot.mk _ (r.1, r.2.1), r.2.2))
      (fun r r' h => by
        have key (r : X.space n × (Z × I))
            (hr : r.1 = X.base n ∨ r.2.1 ∈ A ∨ r.2.2 ∈ ({0, 1} : Set I)) :
            (X.smashPair Z A z₀).suspensionMk n (Quot.mk _ (r.1, r.2.1), r.2.2) =
              (X.smashPair Z A z₀).suspension.base n :=
          suspensionMk_eq_base _ (hr.elim (fun h => Or.inl (X.smashSpace_eq_base z₀ (Or.inl h)))
            fun h => h.imp (fun h => X.smashSpace_eq_base z₀ (Or.inr h)) id)
        exact (key r h.1).trans (key r' h.2).symm),
    continuous_quot_lift _ ((ContinuousMap.continuous _).comp
      ((continuous_quot_mk.comp (by fun_prop)).prodMk (by fun_prop)))⟩
  app_base _ := rfl
  app_structMap _ _ := Quot.ind fun _ => rfl

section Loop

variable {Z Z' : Type} [TopologicalSpace Z] [TopologicalSpace Z'] {z₀ : Z} {z₀' : Z'}

variable {X} in
theorem smashFamily_eq_base {κ : C(I × Z, Z')} (hκ : ∀ p ∈ collar z₀, κ p = z₀') {t : I}
    (ht : t = 0 ∨ t = 1) {n : ℕ} (y : X.SmashSpace Z {z₀} n) :
    X.smashFamily κ (fun t z h => hκ (t, z) (Or.inr (Or.inr h))) n (y, t) =
      (X.smash Z' z₀').base n := by
  induction y using Quot.ind with
  | _ r => exact X.smashSpace_eq_base z₀' (Or.inr (hκ (t, r.2) (ht.imp id Or.inl)))

/-- The map `X ∧ Z → Ω (X ∧ Z')`, `[x, z] ↦ (t ↦ [x, κ (t, z)])`, of a map `κ : S¹ ∧ Z → Z'` of
pointed spaces. -/
def smashLoop (κ : C(I × Z, Z')) (hκ : ∀ p ∈ collar z₀, κ p = z₀') :
    X.smash Z z₀ ⟶ (X.smash Z' z₀').loop where
  app n :=
    { toFun := fun y =>
        { toFun := fun t => X.smashFamily κ (fun t z h => hκ (t, z) (Or.inr (Or.inr h))) n (y, t)
          continuous_toFun := (ContinuousMap.continuous _).comp
            (continuous_const.prodMk continuous_id)
          source' := smashFamily_eq_base hκ (Or.inl rfl) y
          target' := smashFamily_eq_base hκ (Or.inr rfl) y }
      continuous_toFun := Path.continuous_uncurry_iff.1
        (X.smashFamily κ (fun t z h => hκ (t, z) (Or.inr (Or.inr h))) n).continuous }
  app_base _ := Path.ext (funext fun _ => X.smashSpace_eq_base z₀' (Or.inl rfl))
  app_structMap _ _ := Quot.ind fun _ => rfl

/-- Homotopic maps `S¹ ∧ Z → Z'` give maps `X ∧ Z → Ω (X ∧ Z')` that agree on homotopy groups. -/
theorem homotopyGroupMap_smashLoop_eq {κ κ' : C(I × Z, Z')} (hκ : ∀ p ∈ collar z₀, κ p = z₀')
    (hκ' : ∀ p ∈ collar z₀, κ' p = z₀') (h : κ.HomotopicRel κ' (collar z₀)) (n : ℤ) :
    (X.smashLoop κ hκ).homotopyGroupMap n = (X.smashLoop κ' hκ').homotopyGroupMap n := by
  obtain ⟨K⟩ := h
  have hK (s : I) (p) (hp : p ∈ collar z₀) : K (s, p) = z₀' := (K.eq_fst s hp).trans (hκ p hp)
  let K' : C((I × I) × Z, Z') := ⟨fun p => K (p.1.1, (p.1.2, p.2)), by fun_prop⟩
  have hb (p : I × I) (z) (hz : z ∈ ({z₀} : Set Z)) : K' (p, z) ∈ ({z₀'} : Set Z') :=
    hK p.1 (p.2, z) (Or.inr (Or.inr hz))
  have hp (k : ℕ) (y : X.SmashSpace Z {z₀} k) (s t : I) (ht : t = 0 ∨ t = 1) :
      X.smashFamily K' hb k (y, (s, t)) = (X.smash Z' z₀').base k := by
    induction y using Quot.ind with
    | _ r => exact X.smashSpace_eq_base z₀' (Or.inr (hK s (t, r.2) (ht.imp id Or.inl)))
  let H (k : ℕ) : C((X.smash Z z₀).space k × I, (X.smash Z' z₀').loop.space k) :=
    { toFun := fun q =>
        { toFun := fun t => X.smashFamily K' hb k (q.1, (q.2, t))
          continuous_toFun := (ContinuousMap.continuous _).comp (by fun_prop)
          source' := hp k q.1 q.2 0 (Or.inl rfl)
          target' := hp k q.1 q.2 1 (Or.inr rfl) }
      continuous_toFun := Path.continuous_uncurry_iff.1 ((X.smashFamily K' hb k).continuous.comp
        (by fun_prop : Continuous fun q : (X.SmashSpace Z {z₀} k × I) × I =>
          (q.1.1, (q.1.2, q.2)))) }
  exact homotopyGroupMap_eq_of_levelHomotopy (f := X.smashLoop κ hκ) (g := X.smashLoop κ' hκ') H
    (fun k => Quot.ind fun r => Path.ext (funext fun t =>
      congrArg (fun z => (Quot.mk _ (r.1, z) : X.SmashSpace Z' {z₀'} k)) (K.apply_zero (t, r.2))))
    (fun k => Quot.ind fun r => Path.ext (funext fun t =>
      congrArg (fun z => (Quot.mk _ (r.1, z) : X.SmashSpace Z' {z₀'} k)) (K.apply_one (t, r.2))))
    (fun _ _ => Path.ext (funext fun _ => X.smashSpace_eq_base z₀' (Or.inl rfl))) n

end Loop

end SequentialSpectrum
