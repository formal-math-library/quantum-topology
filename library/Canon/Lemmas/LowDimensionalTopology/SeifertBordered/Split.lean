/-
The invariants of bordered Seifert groups over small bases.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Realisation
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Translations

/-!
# Splitting a boundary circle

The last boundary circle of a base becomes the product of two.  A marked isomorphism extends to
the groups with the circle split, with the same twists in sum and the same characters.  Two
splittings make every base large, so the invariants are determined over every base.

## Main definitions

* `LowDimensionalTopology.SeifertBordered.split`: the map to the group with the last circle split.

## Main results

* `LowDimensionalTopology.SeifertBordered.IsMarked.exists_split`: the extension.
* `LowDimensionalTopology.SeifertBordered.IsMarked.exists_invariants_of_bordered`: the invariants over
  every base with boundary.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.SeifertBordered

variable {ε ε' : Bool} {g g' r r' m : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ}

/-- Elements that keep the orientation commute with the fibre. -/
theorem commute_fibre_of_sign {n : ℕ} {x : BorderedGroup ε g n α β} (h : sign x = 1) :
    Commute x fibre := by
  have h1 := conj_fibre_bordered x
  rw [h, Units.val_one, zpow_one] at h1
  exact mul_inv_eq_iff_eq_mul.1 h1

/-- The word of the surface sees only the generators of the surface. -/
theorem lift_surfaceWord_congr {G : Type*} [Group G] {l l' : ℕ} (f : Gen ε g l → G)
    (f' : Gen ε g l' → G) (h : ∀ p, f (Sum.inr p) = f' (Sum.inr p)) :
    FreeGroup.lift f (surfaceWord ε g l) = FreeGroup.lift f' (surfaceWord ε g l') := by
  rw [surfaceWord_eq, surfaceWord_eq, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
  cases ε <;> simp [handleWord, h]

/-- The value of the relator of the base, by cones, circles and surface. -/
theorem lift_baseWord_bordered {G : Type*} [Group G] {n : ℕ} (f : Option (Gen ε g (r + n)) → G) :
    FreeGroup.lift f (liftWord (baseWord ε g (r + n))) =
      (List.ofFn fun i => f (some (cone (Fin.castAdd n i)))).prod *
        (List.ofFn fun j => f (some (cone (Fin.natAdd r j)))).prod *
        FreeGroup.lift (fun a => f (some a)) (surfaceWord ε g (r + n)) := by
  have hlift : ∀ W, FreeGroup.lift f (liftWord W) = FreeGroup.lift (fun a => f (some a)) W :=
    fun W => DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp liftWord) _
      fun a => by simp [liftWord]) W
  rw [hlift, baseWord_eq, map_mul, map_list_prod, List.map_ofFn,
    show (FreeGroup.lift fun a => f (some a)) ∘ coneGen ε g =
      Fin.append (fun i => f (some (cone (Fin.castAdd n i))))
        (fun j => f (some (cone (Fin.natAdd r j)))) from
      funext fun l => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp [coneGen],
    List.ofFn_fin_append, List.prod_append]

/-- The values of the generators with the last circle split. -/
def splitValue (ε : Bool) (g m : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) :
    Option (Gen ε g (r + (m + 1))) → BorderedGroup ε g (m + 2) α β :=
  fun a => a.elim fibre (Sum.elim
    (Fin.addCases (fun i => PresentedGroup.of (some (cone (Fin.castAdd (m + 2) i))))
      (Fin.lastCases (periph (Fin.last m).castSucc * periph (Fin.last (m + 1)))
        fun j => periph j.castSucc.castSucc))
    fun x => PresentedGroup.of (some (Sum.inr x)))

/-- The relators hold with the last circle split. -/
theorem lift_splitValue_eq_one :
    ∀ W ∈ borderedRels ε g (m + 1) α β, FreeGroup.lift (splitValue ε g m α β) W = 1 := by
  have hh : FreeGroup.lift (splitValue ε g m α β) fibreGen = fibre := by
    simp [-Fin.natAdd_last, fibreGen, splitValue]
  rintro W (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
  · rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of]
    have h := conj_fibre_bordered (splitValue ε g m α β (some a))
    rw [show sign (splitValue ε g m α β (some a)) = baseSign a by
      rcases a with l | x
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
        · simp [-Fin.natAdd_last, splitValue, sign_of, baseSign]
        · cases j using Fin.lastCases <;>
            simp [-Fin.natAdd_last, splitValue, sign_periph, baseSign]
      · simp only [splitValue, Option.elim_some, Sum.elim_inr, sign_of]
        rfl] at h
    rw [h, ← zpow_add, add_neg_cancel, zpow_zero]
  · have e := PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 2) α β)
      (Or.inr (Set.mem_insert _ _))
    have e' : FreeGroup.lift (fun a => (PresentedGroup.of a : BorderedGroup ε g (m + 2) α β))
        (liftWord (baseWord ε g (r + (m + 2)))) = 1 :=
      (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift PresentedGroup.of)
        (PresentedGroup.mk _) fun _ => FreeGroup.lift_apply_of) _).trans e
    rw [lift_baseWord_bordered, List.ofFn_succ', List.ofFn_succ'] at e'
    rw [lift_baseWord_bordered, List.ofFn_succ',
      lift_surfaceWord_congr (fun a => splitValue ε g m α β (some a))
        (fun a => PresentedGroup.of (some a)) fun p => rfl]
    simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, splitValue,
      Option.elim_some, Sum.elim_inl, Fin.addCases_left, Fin.addCases_right,
      Fin.lastCases_last, Fin.lastCases_castSucc, mul_assoc, periph] at e' ⊢
    exact e'
  · have e := PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 2) α β)
      (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    rw [map_mul, map_pow, map_zpow, hh, FreeGroup.lift_apply_of]
    simpa [-Fin.natAdd_last, splitValue, fibre, PresentedGroup.of, fibreGen] using e

/-- **The map to the group with the last circle split.** -/
def split : BorderedGroup ε g (m + 1) α β →* BorderedGroup ε g (m + 2) α β :=
  PresentedGroup.toGroup lift_splitValue_eq_one

/-- The fibre with the circle split. -/
theorem split_fibre : split (fibre : BorderedGroup ε g (m + 1) α β) = fibre :=
  PresentedGroup.toGroup.of _

/-- The last circle is split. -/
theorem split_periph_last :
    split (periph (Fin.last m) : BorderedGroup ε g (m + 1) α β) =
      periph (Fin.last m).castSucc * periph (Fin.last (m + 1)) :=
  (PresentedGroup.toGroup.of _).trans (by simp [-Fin.natAdd_last, splitValue])

/-- The other circles are kept. -/
theorem split_periph_castSucc (j : Fin m) :
    split (periph j.castSucc : BorderedGroup ε g (m + 1) α β) = periph j.castSucc.castSucc :=
  (PresentedGroup.toGroup.of _).trans (by simp [-Fin.natAdd_last, splitValue])

/-- Splitting keeps the character. -/
theorem sign_split (x : BorderedGroup ε g (m + 1) α β) : sign (split x) = sign x := by
  refine DFunLike.congr_fun (PresentedGroup.ext (φ := sign.comp split) (ψ := sign) fun a => ?_) x
  rw [MonoidHom.comp_apply, split, PresentedGroup.toGroup.of]
  rcases a with _ | l | y
  · exact sign_fibre.trans sign_fibre.symm
  · rw [sign_of]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simp [-Fin.natAdd_last, splitValue, sign_of, baseSign]
    · cases j using Fin.lastCases <;> simp [-Fin.natAdd_last, splitValue, sign_periph, baseSign]
  · simp only [splitValue, Option.elim_some, Sum.elim_inr, sign_of]
    rfl

variable {G : Type*} [Group G]

/-- A homomorphism of the group with the circle split is known on the old group and on one half
of the circle. -/
theorem split_hom_ext {E E' : BorderedGroup ε g (m + 2) α β →* G}
    (h : E.comp split = E'.comp split)
    (hp : E (periph (Fin.last m).castSucc) = E' (periph (Fin.last m).castSucc)) : E = E' := by
  have h0 : ∀ a, E (splitValue ε g m α β a) = E' (splitValue ε g m α β a) := fun a => by
    have := DFunLike.congr_fun h (PresentedGroup.of a)
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, split, PresentedGroup.toGroup.of] at this
  refine PresentedGroup.ext fun a => ?_
  rcases a with _ | l | x
  · exact h0 none
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simpa [-Fin.natAdd_last, splitValue] using h0 (some (cone (Fin.castAdd (m + 1) i)))
    · induction j using Fin.lastCases with
      | last =>
        have := h0 (some (cone (Fin.natAdd r (Fin.last m))))
        simp [-Fin.natAdd_last, splitValue, periph] at this
        simp only [periph] at hp
        rw [hp] at this
        exact mul_left_cancel this
      | cast j =>
        induction j using Fin.lastCases with
        | last => exact hp
        | cast j =>
          simpa [-Fin.natAdd_last, splitValue, periph] using
            h0 (some (cone (Fin.natAdd r j.castSucc)))
  · simpa [-Fin.natAdd_last, splitValue] using h0 (some (Sum.inr x))

/-- **Homomorphisms extend to the group with the circle split**, with any value at one half that
commutes with the value of the fibre. -/
theorem exists_splitExtend (F : BorderedGroup ε g (m + 1) α β →* G) (p : G)
    (hp : Commute p (F fibre)) :
    ∃ E : BorderedGroup ε g (m + 2) α β →* G, E.comp split = F ∧
      E (periph (Fin.last m).castSucc) = p ∧
      E (periph (Fin.last (m + 1))) = p⁻¹ * F (periph (Fin.last m)) := by
  set q := p⁻¹ * F (periph (Fin.last m))
  let f : Option (Gen ε g (r + (m + 2))) → G := fun a => a.elim (F fibre) (Sum.elim
    (Fin.addCases (fun i => F (PresentedGroup.of (some (cone (Fin.castAdd (m + 1) i)))))
      (Fin.lastCases q (Fin.lastCases p fun j => F (periph j.castSucc))))
    fun x => F (PresentedGroup.of (some (Sum.inr x))))
  have hh : FreeGroup.lift f fibreGen = F fibre := by simp [-Fin.natAdd_last, fibreGen, f]
  have hrels : ∀ W ∈ borderedRels ε g (m + 2) α β, FreeGroup.lift f W = 1 := by
    rintro W (⟨a, rfl⟩ | rfl | ⟨i, rfl⟩)
    · rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of]
      have hconj : ∀ x : BorderedGroup ε g (m + 1) α β,
          F x * F fibre * (F x)⁻¹ * F fibre ^ (-((sign x : ℤˣ) : ℤ)) = 1 := fun x => by
        rw [← map_zpow, ← map_inv, ← map_mul, ← map_mul, ← map_mul, conj_fibre_bordered,
          ← zpow_add, add_neg_cancel, zpow_zero, map_one]
      have hcomm : ∀ x, Commute x (F fibre) →
          x * F fibre * x⁻¹ * F fibre ^ (-((1 : ℤˣ) : ℤ)) = 1 := fun x hx => by
        rw [hx.eq, mul_inv_cancel_right, Units.val_one, zpow_neg, zpow_one, mul_inv_cancel]
      have hq : Commute q (F fibre) :=
        hp.inv_left.mul_left ((commute_periph_fibre _).map F)
      rcases a with l | x
      · induction l using Fin.addCases with
        | left i =>
          simpa [-Fin.natAdd_last, f, baseSign, sign_of] using
            hconj (PresentedGroup.of (some (cone (Fin.castAdd (m + 1) i))))
        | right j =>
          induction j using Fin.lastCases with
          | last => simpa [-Fin.natAdd_last, f, baseSign] using hcomm q hq
          | cast j =>
            induction j using Fin.lastCases with
            | last => simpa [-Fin.natAdd_last, f, baseSign] using hcomm p hp
            | cast j =>
              simpa [-Fin.natAdd_last, f, baseSign, sign_periph] using
                hconj (periph j.castSucc)
      · simpa [-Fin.natAdd_last, f, baseSign, sign_of] using
          hconj (PresentedGroup.of (some (Sum.inr x)))
    · have e := congrArg F (PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 1) α β)
        (Or.inr (Set.mem_insert _ _)))
      have e' : FreeGroup.lift (fun a => F (PresentedGroup.of a))
          (liftWord (baseWord ε g (r + (m + 1)))) = 1 :=
        (DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift fun a => F (PresentedGroup.of a))
          (F.comp (PresentedGroup.mk _)) fun _ => FreeGroup.lift_apply_of) _).trans
            (e.trans (map_one F))
      rw [lift_baseWord_bordered, List.ofFn_succ'] at e'
      rw [lift_baseWord_bordered, List.ofFn_succ', List.ofFn_succ',
        lift_surfaceWord_congr (fun a => f (some a))
          (fun a => F (PresentedGroup.of (some a))) fun x => rfl]
      simp only [List.concat_eq_append, List.prod_append, List.prod_singleton, f, q,
        Option.elim_some, Sum.elim_inl, Fin.addCases_left, Fin.addCases_right,
        Fin.lastCases_last, Fin.lastCases_castSucc, mul_assoc, mul_inv_cancel_left, periph]
        at e' ⊢
      exact e'
    · have e := congrArg F (PresentedGroup.one_of_mem (rels := borderedRels ε g (m + 1) α β)
        (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)))
      rw [map_mul, map_pow, map_zpow, hh, FreeGroup.lift_apply_of]
      simpa [-Fin.natAdd_last, f, fibre, PresentedGroup.of, fibreGen] using e
  refine ⟨PresentedGroup.toGroup hrels, PresentedGroup.ext fun a => ?_,
    (PresentedGroup.toGroup.of _).trans (by simp [-Fin.natAdd_last, f]),
    (PresentedGroup.toGroup.of _).trans (by simp [-Fin.natAdd_last, f])⟩
  rw [MonoidHom.comp_apply, split, PresentedGroup.toGroup.of]
  rcases a with _ | l | x
  · exact PresentedGroup.toGroup.of _
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l
    · simp [-Fin.natAdd_last, splitValue, f]
    · induction j using Fin.lastCases with
      | last => simp [-Fin.natAdd_last, splitValue, periph, f, q]
      | cast j => simp [-Fin.natAdd_last, splitValue, periph, f]
  · simp [-Fin.natAdd_last, splitValue, f]

variable {n : ℕ} {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n α' β'}
  {σ : Fin n ≃ Fin n} {a : Fin n → ℤˣ} {k : Fin n → ℤ}
  {y : Fin n → BorderedGroup ε' g' n α' β'} {s : ℤˣ}

/-- A marked isomorphism followed by a permutation of the circles. -/
theorem IsMarked.exists_permute (h : IsMarked φ σ a k y s) (hα' : ∀ i, α' i ≠ 0)
    (hε' : ε' = false → 0 < g') (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ∃ (φ' : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n α' β')
      (y' : Fin n → BorderedGroup ε' g' n α' β'),
      IsMarked φ' (σ.trans π) a k y' s ∧ ∀ j, sign (y' j) = sign (y j) := by
  obtain ⟨ρ, z, hρ, hz⟩ := exists_isMarked_of_invariants (ε := ε') (g := g') (α := α') (β := β')
    (A := α') (B := β') hε' hα' π (Equiv.refl _) 1 1 1 (fun _ _ => rfl) 0 (fun _ => rfl)
    (fun i => by simp) (by simp)
  have hfib : ρ fibre = fibre := by simpa using hρ.map_fibre
  have hsign : ∀ x, sign (ρ x) = sign x := fun x => by
    have h1 := congrArg ρ (conj_fibre_bordered x)
    rw [map_mul, map_mul, map_inv, map_zpow, hfib, conj_fibre_bordered] at h1
    have h2 := fibre_zpow_eq_one hα' hn
      (show (fibre : BorderedGroup ε' g' n α' β') ^ (((sign (ρ x) : ℤˣ) : ℤ) - (sign x : ℤˣ)) = 1
        by rw [zpow_sub, h1, mul_inv_cancel])
    exact Units.ext (by omega)
  refine ⟨φ.trans ρ, fun j => ρ (y j) * z (σ j), ⟨?_, fun j => ?_⟩,
    fun j => by rw [map_mul, hsign, hz, Pi.one_apply, mul_one]⟩
  · rw [MulEquiv.trans_apply, h.map_fibre, map_zpow, hfib]
  · have hc : Commute (z (σ j)) (fibre ^ k j) := (commute_fibre_of_sign (hz _)).zpow_right _
    rw [MulEquiv.trans_apply, h.map_periph, map_mul, map_mul, map_mul, map_inv, map_zpow, map_zpow,
      hfib, hρ.map_periph]
    simp only [Pi.one_apply, mul_one, Pi.zero_apply, zpow_zero, Units.val_one, zpow_one,
      Equiv.trans_apply]
    rw [conj_zpow, mul_assoc (z (σ j) * _), hc.inv_left.eq]
    group

/-- **A marked isomorphism extends to the groups with one circle split.** -/
theorem IsMarked.exists_split {φ : BorderedGroup ε g (m + 1) α β ≃*
      BorderedGroup ε' g' (m + 1) α' β'}
    {σ : Fin (m + 1) ≃ Fin (m + 1)} {a : Fin (m + 1) → ℤˣ} {k : Fin (m + 1) → ℤ}
    {y : Fin (m + 1) → BorderedGroup ε' g' (m + 1) α' β'} (h₀ : IsMarked φ σ a k y s)
    (hα' : ∀ i, α' i ≠ 0) (hε' : ε' = false → 0 < g') :
    ∃ (φ₂ : BorderedGroup ε g (m + 2) α β ≃* BorderedGroup ε' g' (m + 2) α' β')
      (σ₂ : Fin (m + 2) ≃ Fin (m + 2)) (a₂ : Fin (m + 2) → ℤˣ) (k₂ : Fin (m + 2) → ℤ)
      (y₂ : Fin (m + 2) → BorderedGroup ε' g' (m + 2) α' β'),
      IsMarked φ₂ σ₂ a₂ k₂ y₂ s ∧
      (∀ d, (∀ j, a₂ j * sign (y₂ j) = d) → ∀ j, a j * sign (y j) = d) ∧
      ∑ j, ((sign (y₂ j) : ℤˣ) : ℤ) * k₂ j = ∑ j, ((sign (y j) : ℤˣ) : ℤ) * k j := by
  obtain ⟨φ', y', h, hy'⟩ := h₀.exists_permute hα' hε' (Nat.succ_pos _)
    (Equiv.swap (σ (Fin.last m)) (Fin.last m))
  set π := σ.trans (Equiv.swap (σ (Fin.last m)) (Fin.last m))
  have hπ : π (Fin.last m) = Fin.last m := by simp [π]
  simp only [← hy']
  clear_value π
  clear hy' h₀
  set c := periph (Fin.last m).castSucc (ε := ε') (g := g') (α := α') (β := β')
  set c' := periph (Fin.last (m + 1)) (ε := ε') (g := g') (α := α') (β := β')
  set b := periph (Fin.last m).castSucc (ε := ε) (g := g) (α := α) (β := β)
  set b' := periph (Fin.last (m + 1)) (ε := ε) (g := g) (α := α) (β := β)
  set Y := split (y' (Fin.last m))
  set Z := split (φ'.symm (y' (Fin.last m)))
  have hfib : φ'.symm fibre = (fibre : BorderedGroup ε g (m + 1) α β) ^ (s : ℤ) :=
    φ'.injective (by
      rw [φ'.apply_symm_apply, map_zpow, h.map_fibre, ← zpow_mul, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, zpow_one])
  let φ₀ : BorderedGroup ε g (m + 1) α β →* BorderedGroup ε' g' (m + 2) α' β' :=
    split.comp φ'.toMonoidHom
  let ψ₀ : BorderedGroup ε' g' (m + 1) α' β' →* BorderedGroup ε g (m + 2) α β :=
    split.comp φ'.symm.toMonoidHom
  have hφ₀ : φ₀ fibre = fibre ^ (s : ℤ) := by simp [φ₀, h.map_fibre, split_fibre]
  have hψ₀ : ψ₀ fibre = fibre ^ (s : ℤ) := by simp [ψ₀, hfib, split_fibre]
  have hlast : φ₀ (periph (Fin.last m)) =
      Y * ((c * c') ^ (a (Fin.last m) : ℤ) * fibre ^ k (Fin.last m)) * Y⁻¹ := by
    simp [φ₀, h.map_periph, hπ, split_fibre, split_periph_last, c, c', Y]
  -- the values at the half
  let p := Y * (if a (Fin.last m) = 1 then c else c'⁻¹) * Y⁻¹
  let p' := if a (Fin.last m) = 1 then Z⁻¹ * b * Z
    else ψ₀ (periph (Fin.last m)) * (Z⁻¹ * b * Z)
  have hp : Commute p (φ₀ fibre) := by
    rw [hφ₀]
    refine (commute_fibre_of_sign ?_).zpow_right _
    simp only [p]
    split_ifs <;> simp [sign_periph, c, c']
  have hp' : Commute p' (ψ₀ fibre) := by
    have hb : Commute (Z⁻¹ * b * Z) fibre :=
      commute_fibre_of_sign (by simp [sign_periph, b])
    rw [hψ₀]
    refine Commute.zpow_right ?_ _
    simp only [p']
    split_ifs
    · exact hb
    · refine (commute_fibre_of_sign ?_).mul_left hb
      simp only [ψ₀, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, sign_split]
      have h1 := congrArg φ'.symm ((commute_periph_fibre (ε := ε') (g := g') (α := α')
        (β := β') (Fin.last m)).eq)
      rw [map_mul, map_mul, hfib] at h1
      have h2 := conj_fibre_bordered (φ'.symm (periph (Fin.last m)))
      by_contra hne
      have h3 : sign (φ'.symm (periph (Fin.last m))) = -1 :=
        (Int.units_eq_one_or _).resolve_left hne
      rw [h3] at h2
      have h4 : φ'.symm (periph (Fin.last m)) * fibre ^ (s : ℤ) *
          (φ'.symm (periph (Fin.last m)))⁻¹ =
            (fibre : BorderedGroup ε g (m + 1) α β) ^ (s : ℤ) := by
        rw [h1, mul_inv_cancel_right]
      rw [← conj_zpow, h2, ← zpow_mul] at h4
      have h5 := congrArg φ' h4
      simp only [map_zpow, h.map_fibre, ← zpow_mul] at h5
      have h6 := fibre_zpow_eq_one hα' (Nat.succ_pos m)
        (show (fibre : BorderedGroup ε' g' (m + 1) α' β') ^
          ((s : ℤ) * (((-1 : ℤˣ) : ℤ) * s) - (s : ℤ) * s) = 1 by
            rw [zpow_sub, h5, mul_inv_cancel])
      rcases Int.units_eq_one_or s with e | e <;> simp [e] at h6
  obtain ⟨F, hF, hFb, hFb'⟩ := exists_splitExtend φ₀ p hp
  obtain ⟨G, hG, hGc, hGc'⟩ := exists_splitExtend ψ₀ p' hp'
  have hFS : ∀ x, F (split x) = φ₀ x := DFunLike.congr_fun hF
  have hGS : ∀ x, G (split x) = ψ₀ x := DFunLike.congr_fun hG
  have hGY : G Y = Z := by simp [Y, Z, hGS, ψ₀]
  have hFZ : F Z = Y := by simp [Y, Z, hFS, φ₀]
  have hinv₁ : G.comp F = MonoidHom.id _ := by
    refine split_hom_ext (MonoidHom.ext fun x => ?_) ?_
    · simp [hFS, φ₀, hGS, ψ₀]
    · rw [MonoidHom.comp_apply, hFb, MonoidHom.id_apply]
      simp only [p]
      rcases Int.units_eq_one_or (a (Fin.last m)) with e | e
      · simp only [e, if_true, map_mul, map_inv, hGY, hGc, c, p', b]
        group
      · simp only [e, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), map_mul, map_inv, hGY, hGc', c', p',
          b]
        group
  have hinv₂ : F.comp G = MonoidHom.id _ := by
    refine split_hom_ext (MonoidHom.ext fun x => ?_) ?_
    · simp [hFS, φ₀, hGS, ψ₀]
    · rw [MonoidHom.comp_apply, hGc, MonoidHom.id_apply]
      simp only [p']
      rcases Int.units_eq_one_or (a (Fin.last m)) with e | e
      · simp only [e, if_true, map_mul, map_inv, hFZ, hFb, b, p]
        group
        rfl
      · simp only [e, if_neg (show (-1 : ℤˣ) ≠ 1 by decide), map_mul, map_inv, hFZ, hFb, b, p]
        have e1 : F (ψ₀ (periph (Fin.last m))) = c * c' := by
          simp [ψ₀, hFS, φ₀, split_periph_last, c, c']
        rw [e1]
        group
        rfl
  -- the data
  let σ₁ : Fin (m + 2) ≃ Fin (m + 2) :=
    finSuccEquivLast.trans (π.optionCongr.trans finSuccEquivLast.symm)
  let σ₂ := if a (Fin.last m) = 1 then σ₁
    else σ₁.trans (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))
  have hσ₂ : ∀ j : Fin m, σ₂ j.castSucc.castSucc = (π j.castSucc).castSucc := fun j => by
    have hj : π j.castSucc ≠ Fin.last m := fun e =>
      (Fin.castSucc_lt_last j).ne (π.injective (e.trans hπ.symm))
    have h1 : σ₁ j.castSucc.castSucc = (π j.castSucc).castSucc := by simp [σ₁]
    simp only [σ₂]
    split_ifs
    · exact h1
    · rw [Equiv.trans_apply, h1, Equiv.swap_apply_of_ne_of_ne
        (fun e => hj (Fin.castSucc_injective _ e)) (Fin.castSucc_lt_last _).ne]
  refine ⟨F.toMulEquiv G hinv₁ hinv₂, σ₂,
    Fin.lastCases (a (Fin.last m)) a,
    Fin.lastCases (k (Fin.last m)) (Fin.lastCases 0 fun j => k j.castSucc),
    Fin.lastCases Y fun j => split (y' j), ⟨?_, fun j => ?_⟩, fun d hd j => ?_, ?_⟩
  · rw [MonoidHom.toMulEquiv_apply, ← split_fibre (ε := ε), hFS, hφ₀]
  · rw [MonoidHom.toMulEquiv_apply]
    induction j using Fin.lastCases with
    | last =>
      rw [hFb', hlast]
      simp only [Fin.lastCases_last, σ₂, p]
      rcases Int.units_eq_one_or (a (Fin.last m)) with e | e <;>
        simp [e, σ₁, c, c'] <;> group
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        rw [hFb]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, σ₂, p]
        rcases Int.units_eq_one_or (a (Fin.last m)) with e | e <;>
          simp [e, σ₁, hπ, c, c', Y]
      | cast j =>
        rw [← split_periph_castSucc, hFS, hσ₂]
        have hj : π j.castSucc ≠ Fin.last m := fun e =>
          (Fin.castSucc_lt_last j).ne (π.injective (e.trans hπ.symm))
        obtain ⟨l, hl⟩ := Fin.exists_castSucc_eq.2 hj
        simp [φ₀, h.map_periph, split_fibre, ← hl, split_periph_castSucc]
  · have h2 := hd j.castSucc
    simpa [sign_split] using h2
  · simp [Fin.sum_univ_castSucc, Y, sign_split]

/-- **Invariants over every base with boundary.** -/
theorem IsMarked.exists_invariants_of_bordered {n n' : ℕ}
    {φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β'} {σ : Fin n ≃ Fin n'}
    {a : Fin n → ℤˣ} {k : Fin n → ℤ} {y : Fin n → BorderedGroup ε' g' n' α' β'}
    (h : IsMarked φ σ a k y s) (hn : 0 < n) (hα : ∀ i, 2 ≤ α i) (hα' : ∀ i, 2 ≤ α' i)
    (hε : ε = false → 0 < g) (hε' : ε' = false → 0 < g') :
    ε = ε' ∧ g = g' ∧ ∃ d : ℤˣ, (∀ j, a j * sign (y j) = d) ∧
      (∃ τ : Fin r ≃ Fin r', ∀ i, α' (τ i) = α i ∧
        (α i : ℤ) ∣ (d : ℤ) * β' (τ i) - (s : ℤ) * β i) ∧
      ((s : ℤ) : ℚ) * (∑ i, (β i : ℚ) / α i) = ((d : ℤ) : ℚ) * (∑ i, (β' i : ℚ) / α' i) +
        ∑ j, ((((sign (y j) : ℤˣ) : ℤ) * k j : ℤ) : ℚ) := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hα₀ : ∀ i, α' i ≠ 0 := fun i => by have := hα' i; omega
  obtain ⟨φ₂, σ₂, a₂, k₂, y₂, h₂, hd₂, hs₂⟩ := h.exists_split hα₀ hε'
  obtain ⟨φ₃, σ₃, a₃, k₃, y₃, h₃, hd₃, hs₃⟩ := h₂.exists_split hα₀ hε'
  have hL : IsLarge ε g (m + 3) α :=
    ⟨by omega, hα, hε, fun _ _ => by omega, fun _ _ => by omega, fun _ _ e => by omega⟩
  have hL' : IsLarge ε' g' (m + 3) α' :=
    ⟨by omega, hα', hε', fun _ _ => by omega, fun _ _ => by omega, fun _ _ e => by omega⟩
  obtain ⟨he, hg, d, hd, hτ, heul⟩ := h₃.exists_invariants hL hL'
  refine ⟨he, hg, d, hd₂ d (hd₃ d hd), hτ, ?_⟩
  rw [heul, ← Int.cast_sum, hs₃, hs₂, Int.cast_sum]

end LowDimensionalTopology.SeifertBordered
