import Canon.Other.Proofs.Category.FusionSymbols.Rigid
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Braiding
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Symbols
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Braiding
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.PointedCocycle
import Canon.Other.Proofs.Lemmas.Category.TambaraYamagami.UnitSymbols
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Pointed categories with four simple objects

An abelian cocycle on the pairs of parities gives 6j-symbols and braiding scalars, and any bases
of the fusion spaces with these fusion rules give an abelian cocycle. For an eighth root of unity
`θ` we give the cocycle whose diagonal is `1` at the unit, `-1` at the fermion and `θ` at the two
odd labels.
-/

open CategoryTheory MonoidalCategory

namespace Canon.PointedCocycle

/-- The fusion rule of the group law. -/
abbrev fusion (e : Bool) (x y : Bool × Bool) : Finset (Bool × Bool) :=
  {op e x y}

theorem op_unit_left (e : Bool) (x : Bool × Bool) : op e (false, false) x = x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> cases e <;> rfl

theorem op_unit_right (e : Bool) (x : Bool × Bool) : op e x (false, false) = x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> cases e <;> rfl

theorem op_assoc (e : Bool) (x y z : Bool × Bool) : op e (op e x y) z = op e x (op e y z) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;>
    rcases z with ⟨_ | _, _ | _⟩ <;> cases e <;> rfl

theorem op_comm (e : Bool) (x y : Bool × Bool) : op e x y = op e y x := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> cases e <;> rfl

/-- The inverse of a label. -/
abbrev inverse (e : Bool) (x : Bool × Bool) : Bool × Bool :=
  (xor x.1 (e && x.2), x.2)

theorem op_inverse (e : Bool) (x : Bool × Bool) : op e x (inverse e x) = (false, false) := by
  rcases x with ⟨_ | _, _ | _⟩ <;> cases e <;> rfl

variable {e : Bool} {w : Bool × Bool → Bool × Bool → Bool × Bool → ℂˣ}
  {c : Bool × Bool → Bool × Bool → ℂˣ}

/-- The 6j-symbols of an abelian cocycle. -/
@[simps unit fusion]
noncomputable def symbols (h : IsAbelianCocycle e w c) : FusionSymbols ℂ (Bool × Bool) where
  unit := (false, false)
  fusion := fusion e
  unit_fusion x := congrArg singleton (op_unit_left e x)
  fusion_unit x := congrArg singleton (op_unit_right e x)
  F x y z w' p q :=
    if p = op e x y ∧ q = op e y z ∧ w' = op e x (op e y z) then (w x y z : ℂ) else 0
  F_eq_zero x y z w' p q hn := if_neg fun ⟨hp, hq, hw⟩ => hn <| by
    subst hp hq hw
    simp [op_assoc]
  F_unit x z w' hw := by
    rw [Finset.mem_singleton] at hw
    rw [if_pos ⟨(op_unit_right e x).symm, (op_unit_left e z).symm, by rw [op_unit_left, hw]⟩,
      h.unit_mid, Units.val_one]
  exists_inverse x y z w' :=
    ⟨fun _ _ => ((w x y z)⁻¹ : ℂˣ).val, fun p p' hp hw hp' _ => by
      rw [Finset.mem_singleton] at hp hw hp'
      subst hp hp' hw
      rw [Finset.sum_singleton, if_pos rfl, if_pos ⟨rfl, rfl, op_assoc e x y z⟩,
        ← Units.val_mul, mul_inv_cancel, Units.val_one],
    fun q q' hq hw hq' _ => by
      rw [Finset.mem_singleton] at hq hw hq'
      subst hq hq' hw
      rw [Finset.sum_singleton, if_pos rfl, if_pos ⟨rfl, rfl, rfl⟩, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]⟩
  pentagon x y z u w' p r t s := by
    rw [Finset.sum_singleton]
    have hpen := congrArg Units.val (h.pentagon x y z u)
    simp only [Units.val_mul] at hpen
    by_cases hh : p = op e x y ∧ r = op e p z ∧ t = op e z u ∧ s = op e y t ∧ w' = op e x s
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh
      rw [if_pos ⟨rfl, rfl, op_assoc e x y _ ▸ rfl⟩, if_pos ⟨rfl, rfl, rfl⟩,
        if_pos ⟨rfl, rfl, op_assoc e x y z⟩,
        if_pos ⟨op_assoc e x y z, (op_assoc e y z u).symm, by simp only [op_assoc]⟩,
        if_pos ⟨rfl, rfl, rfl⟩]
      exact hpen
    · split_ifs <;> simp_all [op_assoc]

theorem symbols_F (h : IsAbelianCocycle e w c) {x y z w' p q : Bool × Bool} (hp : p = op e x y)
    (hq : q = op e y z) (hw : w' = op e x (op e y z)) :
    (symbols h).F x y z w' p q = w x y z :=
  if_pos ⟨hp, hq, hw⟩

/-- Scalars on the labels as scalars on the fusion rules. -/
abbrev braiding (c : Bool × Bool → Bool × Bool → ℂˣ) :
    Bool × Bool → Bool × Bool → Bool × Bool → ℂˣ :=
  fun x y _ => c x y

theorem hexagon (h : IsAbelianCocycle e w c) : (symbols h).Hexagon (braiding c) := by
  intro x y z w' p q hp hw hq _
  simp only [symbols_fusion, Finset.mem_singleton] at hp hw hq ⊢
  subst hp hw hq
  rw [Finset.sum_singleton]
  have hx := congrArg Units.val (h.hexagon x y z)
  simp only [Units.val_mul] at hx
  have hxyz := op_assoc e x y z
  have hrot : op e (op e x y) z = op e y (op e z x) := by
    rw [op_comm e x y, op_assoc, op_comm e x z]
  rw [symbols_F h rfl rfl hxyz, symbols_F h rfl rfl hrot,
    symbols_F h (op_comm e x y) (op_comm e z x) (hrot.trans (by rw [op_comm e z x]))]
  exact hx

theorem hexagon_inv (h : IsAbelianCocycle e w c) :
    (symbols h).Hexagon fun x y z => (braiding c y x z)⁻¹ := by
  intro x y z w' p q hp hw hq _
  simp only [symbols_fusion, Finset.mem_singleton] at hp hw hq ⊢
  subst hp hw hq
  rw [Finset.sum_singleton]
  have hx := congrArg Units.val (h.hexagon_inv x y z)
  simp only [Units.val_mul] at hx
  have hxyz := op_assoc e x y z
  have hrot : op e (op e x y) z = op e y (op e z x) := by
    rw [op_comm e x y, op_assoc, op_comm e x z]
  rw [symbols_F h rfl rfl hxyz, symbols_F h rfl rfl hrot,
    symbols_F h (op_comm e x y) (op_comm e z x) (hrot.trans (by rw [op_comm e z x]))]
  exact hx

theorem isDualPair (h : IsAbelianCocycle e w c) (x : Bool × Bool) :
    (symbols h).IsDualPair x (inverse e x) := by
  set d := inverse e x
  have hxd : op e x d = (false, false) := op_inverse e x
  have hdx : op e d x = (false, false) := (op_comm e d x).trans hxd
  have hw : w x d x * w d x d = 1 := by
    have := h.pentagon x d x d
    rw [hxd, hdx, h.unit_left, h.unit_mid, h.unit_right, mul_one, mul_one] at this
    exact this.symm
  have h1 : (symbols h).F x d x x (false, false) (false, false) = w x d x :=
    if_pos ⟨hxd.symm, hdx.symm, by rw [hdx, op_unit_right]⟩
  have h2 : (symbols h).F d x d d (false, false) (false, false) = w d x d :=
    if_pos ⟨hdx.symm, hxd.symm, by rw [hxd, op_unit_right]⟩
  refine ⟨Finset.mem_singleton.2 hxd.symm, Finset.mem_singleton.2 hdx.symm, (w d x d : ℂ), ?_, ?_⟩
  · rw [show (symbols h).unit = (false, false) from rfl, h1, ← Units.val_mul, hw, Units.val_one]
  · rw [show (symbols h).unit = (false, false) from rfl,
      (symbols h).Finv_eq_of_sum (w := d) (fun _ _ => ((w d x d)⁻¹ : ℂˣ).val) ?_
      (Finset.mem_singleton.2 hxd.symm) (Finset.mem_singleton.2 (by simp [op_unit_right]))
      (Finset.mem_singleton.2 hdx.symm) (Finset.mem_singleton.2 (by simp [op_unit_left]))]
    · simp
    · intro p p' hp _ hp' _
      obtain rfl : p = (false, false) := (Finset.mem_singleton.1 hp).trans hdx
      obtain rfl : p' = (false, false) := (Finset.mem_singleton.1 hp').trans hdx
      rw [symbols_fusion, Finset.sum_singleton, hxd, h2, if_pos rfl, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]

section Bases

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]
  {B : FusionBases ℂ C (fusion e) (false, false)}
  {R : Bool × Bool → Bool × Bool → Bool × Bool → ℂˣ}

/-- The 6j-symbols and braiding scalars of bases with these fusion rules form an abelian
cocycle. -/
theorem exists_cocycle (hR : B.HasBraiding R) :
    ∃ (w : Bool × Bool → Bool × Bool → Bool × Bool → ℂˣ) (c : Bool × Bool → Bool × Bool → ℂˣ)
      (h : IsAbelianCocycle e w c),
      (∀ x y z w' p q, B.symbol x y z w' p q = (symbols h).F x y z w' p q) ∧
        B.HasBraiding (braiding c) := by
  let S : FusionSymbols ℂ (Bool × Bool) :=
    B.fusionSymbols (fun x => congrArg singleton (op_unit_left e x))
      fun x => congrArg singleton (op_unit_right e x)
  have hne : ∀ x y z, B.symbol x y z (op e x (op e y z)) (op e x y) (op e y z) ≠ 0 :=
    fun x y z => S.F_ne_zero_of_unique (by simp [S]) (by simp [S, op_assoc]) (by simp [S])
      fun q hq _ => by simpa [S] using hq
  let w := fun x y z => Units.mk0 _ (hne x y z)
  let c := fun x y => R x y (op e x y)
  have hc : B.HasBraiding (braiding c) := fun x y z hz => by
    rw [Finset.mem_singleton] at hz
    subst hz
    exact hR x y (op e x y) (Finset.mem_singleton_self _)
  have hu : ∀ x y, B.symbol (false, false) x y (op e x y) x (op e x y) = 1 := fun x y =>
    S.F_unit_first (by simp [S])
  have hm : ∀ x y, B.symbol x (false, false) y (op e x y) x y = 1 := fun x y =>
    S.F_unit _ _ _ (by simp [S])
  have hl : ∀ x y, B.symbol x y (false, false) (op e x y) (op e x y) y = 1 := fun x y =>
    S.F_unit_last (by simp [S])
  have hpen : ∀ x y z t,
      w (op e x y) z t * w x y (op e z t) = w x y z * w x (op e y z) t * w y z t :=
    fun x y z t => Units.ext <| by
      have := B.pentagon x y z t (op e x (op e y (op e z t))) (op e x y) (op e (op e x y) z)
        (op e z t) (op e y (op e z t))
      simpa [w, op_assoc] using this
  have hex : ∀ (c : Bool × Bool → Bool × Bool → ℂˣ), S.Hexagon (braiding c) → ∀ x y z,
      w x y z * c x (op e y z) * w y z x = c x y * w y x z * c x z := fun c hS x y z =>
    Units.ext <| by
      have hrot : op e x (op e y z) = op e y (op e z x) := by
        rw [op_comm e x, op_assoc]
      have := hS x y z (op e x (op e y z)) (op e x y) (op e z x) (by simp [S])
        (by simp [S, op_assoc]) (by simp [S]) (by simp [S, hrot])
      simp [S] at this
      simp only [Units.val_mul, w, Units.val_mk0]
      have h₂ : op e y (op e z x) = op e x (op e y z) := hrot.symm
      rw [h₂, op_comm e x z, op_comm e y x, show op e y (op e z x) = _ from h₂]
      exact this
  have hR₁ : ∀ x, c x (false, false) = 1 ∧ c (false, false) x = 1 := fun x => by
    have k₁ : B.symbol x (false, false) (false, false) x x (false, false) = 1 := by
      simpa [op_unit_right] using hm x (false, false)
    have k₂ : B.symbol (false, false) (false, false) x x (false, false) x = 1 := by
      simpa [op_unit_left] using hu (false, false) x
    have k₃ : B.symbol (false, false) x (false, false) x x x = 1 := by
      simpa [op_unit_right] using hu x (false, false)
    refine ⟨?_, ?_⟩
    · have := hex c (hc.hexagon rfl fun _ _ _ _ _ _ => rfl) x (false, false) (false, false)
      ext
      have := congrArg Units.val this
      simp [w, op_unit_left, op_unit_right, k₁, k₂, k₃] at this
      simpa using this
    · have := hex (fun x y => (c y x)⁻¹) (hc.hexagon_inv rfl fun _ _ _ _ _ _ => rfl)
        x (false, false) (false, false)
      ext
      have := congrArg Units.val this
      simp [w, op_unit_left, op_unit_right, k₁, k₂, k₃] at this
      simpa using this
  have h : IsAbelianCocycle e w c :=
    { unit_left := fun x y => Units.ext (by simp [w, op_unit_left, hu])
      unit_mid := fun x y => Units.ext (by simp [w, op_unit_left, op_unit_right, hm])
      unit_right := fun x y => Units.ext (by simp [w, op_unit_right, hl])
      c_left := fun x => (hR₁ x).2
      c_right := fun x => (hR₁ x).1
      pentagon := hpen
      hexagon := hex c (hc.hexagon rfl fun _ _ _ _ _ _ => rfl)
      hexagon_inv := hex (fun x y => (c y x)⁻¹) (hc.hexagon_inv rfl fun _ _ _ _ _ _ => rfl) }
  refine ⟨w, c, h, fun x y z w' p q => ?_, hc⟩
  by_cases hh : p = op e x y ∧ q = op e y z ∧ w' = op e x (op e y z)
  · obtain ⟨rfl, rfl, rfl⟩ := hh
    rw [symbols_F h rfl rfl rfl]
    rfl
  · rw [B.symbol_eq_zero _ _ _ _ _ _ fun hm => hh
      ⟨Finset.mem_singleton.1 hm.1, Finset.mem_singleton.1 hm.2.2.1, ?_⟩]
    · exact (if_neg hh).symm
    · obtain ⟨-, -, hq, hw⟩ := hm
      rw [Finset.mem_singleton] at hq hw
      rw [hw, hq]

/-- Bases can be rescaled to have the 6j-symbols and braiding scalars of any abelian cocycle with
the same diagonal. -/
theorem exists_bases (hR : B.HasBraiding R) (h : IsAbelianCocycle e w c)
    (hd : ∀ x, R x x (op e x x) = c x x) :
    ∃ B' : FusionBases ℂ C (fusion e) (false, false), B'.obj = B.obj ∧
      (∀ x y z w' p q, B'.symbol x y z w' p q = (symbols h).F x y z w' p q) ∧
        B'.HasBraiding (braiding c) := by
  obtain ⟨w₁, c₁, h₁, hs₁, hc₁⟩ := exists_cocycle hR
  obtain ⟨g, hgl, hgr, n₀, n₁, n₂, n₃, n₄, n₅⟩ := exists_gauge e w₁ w c₁ c
  let B' := B.rescale (fun x y _ => g x y) (fun x => hgl x) (fun x => hgr x)
  have hB' : B'.HasBraiding fun x y _ => gaugeBraiding g c₁ x y :=
    hc₁.rescale (fun x y _ => g x y) (fun x => hgl x) fun x => hgr x
  obtain ⟨w₂, c₂, h₂, hs₂, hc₂⟩ := exists_cocycle hB'
  have hw₂ : ∀ x y z, w₂ x y z = gaugeSymbol e g w₁ x y z := fun x y z => Units.ext <| by
    rw [← symbols_F h₂ rfl rfl rfl, ← hs₂, FusionBases.symbol_rescale, hs₁,
      symbols_F h₁ rfl rfl rfl]
    simp [gaugeSymbol]
  have hc₂' : ∀ x y, c₂ x y = gaugeBraiding g c₁ x y := fun x y =>
    hc₂.eq hB' (Finset.mem_singleton_self (op e x y))
  have hdiag : ∀ x, c₂ x x = c x x := fun x => by
    rw [hc₂', gaugeBraiding, mul_inv_cancel, one_mul, ← hd x]
    exact hc₁.eq hR (Finset.mem_singleton_self (op e x x))
  obtain ⟨hw, hcc⟩ := h₂.ext h (hdiag f) (hdiag a) (hdiag b) ((hw₂ _ _ _).trans n₀)
    ((hc₂' _ _).trans n₁) ((hc₂' _ _).trans n₂) ((hw₂ _ _ _).trans n₃) ((hw₂ _ _ _).trans n₄)
    ((hw₂ _ _ _).trans n₅)
  refine ⟨B', rfl, fun x y z w' p q => ?_, ?_⟩
  · rw [hs₂]
    simp [symbols, hw]
  · rwa [show c = c₂ from funext₂ fun x y => (hcc x y).symm]

end Bases

section Standard

/-- The exponents of `-1` and of `θ` in the standard braiding scalars. -/
abbrev braidingExponent (x y : Bool × Bool) : ZMod 2 × ZMod 8 :=
  (if xor x.1 x.2 && y.1 then 1 else 0, if x.2 && y.2 then 1 else 0)

/-- The exponents of `-1` and of `θ` in the standard 6j-symbols. -/
abbrev symbolExponent (e : Bool) (x y z : Bool × Bool) : ZMod 2 × ZMod 8 :=
  if y.2 && z.2 then (if e && xor x.1 x.2 then 1 else 0, if x.2 then 2 else 0) else 0

/-- The monomial in `-1` and `θ` with given exponents. -/
abbrev monomial (θ : ℂˣ) (u : ZMod 2 × ZMod 8) : ℂˣ :=
  (-1) ^ u.1.val * θ ^ u.2.val

/-- The standard braiding scalars with odd twist `θ`. -/
abbrev standardBraiding (θ : ℂˣ) (x y : Bool × Bool) : ℂˣ :=
  monomial θ (braidingExponent x y)

/-- The standard 6j-symbols with odd twist `θ`. -/
abbrev standardSymbol (e : Bool) (θ : ℂˣ) (x y z : Bool × Bool) : ℂˣ :=
  monomial θ (symbolExponent e x y z)

variable {θ : ℂˣ}

/-- Monomials agree when their exponents differ by a multiple of those of `θ ^ 4`. -/
theorem monomial_eq (hθ : θ ^ 4 = if e then -1 else 1) {u v : ZMod 2 × ZMod 8}
    (h : u = v ∨ u = v + (if e then 1 else 0, 4)) : monomial θ u = monomial θ v := by
  have h8 : θ ^ 8 = 1 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul, hθ]
    cases e <;> simp
  rcases h with rfl | rfl
  · rfl
  · simp only [monomial, Prod.fst_add, Prod.snd_add, ZMod.val_add]
    rw [← pow_eq_pow_mod _ (neg_one_sq (R := ℂˣ)), ← pow_eq_pow_mod _ h8, pow_add, pow_add,
      show (4 : ZMod 8).val = 4 from rfl, hθ]
    cases e <;> simp [show (1 : ZMod 2).val = 1 from rfl]

theorem monomial_zero : monomial θ 0 = 1 := by
  simp [monomial]

theorem monomial_add (hθ : θ ^ 4 = if e then -1 else 1) (u v : ZMod 2 × ZMod 8) :
    monomial θ (u + v) = monomial θ u * monomial θ v := by
  have h8 : θ ^ 8 = 1 := by
    rw [show 8 = 4 * 2 from rfl, pow_mul, hθ]
    cases e <;> simp
  simp only [monomial, Prod.fst_add, Prod.snd_add, ZMod.val_add]
  rw [← pow_eq_pow_mod _ (neg_one_sq (R := ℂˣ)), ← pow_eq_pow_mod _ h8, pow_add, pow_add,
    mul_mul_mul_comm]

theorem monomial_neg (hθ : θ ^ 4 = if e then -1 else 1) (u : ZMod 2 × ZMod 8) :
    monomial θ (-u) = (monomial θ u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← monomial_add hθ, neg_add_cancel]; exact monomial_zero)

theorem exists_exponent (e : Bool) : ∀ x y z : Bool × Bool,
    ((∀ u, symbolExponent e (op e x y) z u + symbolExponent e x y (op e z u) =
        symbolExponent e x y z + symbolExponent e x (op e y z) u + symbolExponent e y z u ∨
      symbolExponent e (op e x y) z u + symbolExponent e x y (op e z u) =
        symbolExponent e x y z + symbolExponent e x (op e y z) u + symbolExponent e y z u +
          (if e then 1 else 0, 4))) ∧
    (symbolExponent e x y z + braidingExponent x (op e y z) + symbolExponent e y z x =
        braidingExponent x y + symbolExponent e y x z + braidingExponent x z ∨
      symbolExponent e x y z + braidingExponent x (op e y z) + symbolExponent e y z x =
        braidingExponent x y + symbolExponent e y x z + braidingExponent x z +
          (if e then 1 else 0, 4)) ∧
    (symbolExponent e x y z + -braidingExponent (op e y z) x + symbolExponent e y z x =
        -braidingExponent y x + symbolExponent e y x z + -braidingExponent z x ∨
      symbolExponent e x y z + -braidingExponent (op e y z) x + symbolExponent e y z x =
        -braidingExponent y x + symbolExponent e y x z + -braidingExponent z x +
          (if e then 1 else 0, 4)) := by
  cases e <;> decide

/-- The standard symbols and scalars form an abelian cocycle. -/
theorem isAbelianCocycle_standard (hθ : θ ^ 4 = if e then -1 else 1) :
    IsAbelianCocycle e (standardSymbol e θ) (standardBraiding θ) where
  unit_left y z := by
    rw [standardSymbol, show symbolExponent e (false, false) y z = 0 by
      rcases y with ⟨_ | _, _ | _⟩ <;> rcases z with ⟨_ | _, _ | _⟩ <;> cases e <;> decide]
    exact monomial_zero
  unit_mid x z := by
    rw [standardSymbol, show symbolExponent e x (false, false) z = 0 by simp [symbolExponent]]
    exact monomial_zero
  unit_right x y := by
    rw [standardSymbol, show symbolExponent e x y (false, false) = 0 by simp [symbolExponent]]
    exact monomial_zero
  c_left x := by
    rw [standardBraiding, show braidingExponent (false, false) x = 0 by simp [braidingExponent]]
    exact monomial_zero
  c_right x := by
    rw [standardBraiding, show braidingExponent x (false, false) = 0 by simp [braidingExponent]]
    exact monomial_zero
  pentagon x y z u := by
    simp only [standardSymbol, ← monomial_add hθ]
    exact monomial_eq hθ ((exists_exponent e x y z).1 u)
  hexagon x y z := by
    simp only [standardSymbol, standardBraiding, ← monomial_add hθ]
    exact monomial_eq hθ (exists_exponent e x y z).2.1
  hexagon_inv x y z := by
    simp only [standardSymbol, standardBraiding, ← monomial_neg hθ, ← monomial_add hθ]
    exact monomial_eq hθ (exists_exponent e x y z).2.2

/-- The diagonal of the standard scalars satisfies the balancing equation. -/
theorem standardBraiding_balancing (hθ : θ ^ 4 = if e then -1 else 1) (x y : Bool × Bool) :
    standardBraiding θ (op e x y) (op e x y) =
      standardBraiding θ x y * standardBraiding θ y x *
        (standardBraiding θ x x * standardBraiding θ y y) := by
  simp only [standardBraiding, ← monomial_add hθ]
  refine monomial_eq hθ ?_
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> cases e <;> decide

theorem standardBraiding_fermion : standardBraiding θ f f = -1 := by
  simp [standardBraiding, monomial, show (1 : ZMod 2).val = 1 from rfl]

theorem standardBraiding_odd (x : Bool × Bool) (hx : x.2 = true) :
    standardBraiding θ x x = θ := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp_all [standardBraiding, monomial,
    show (1 : ZMod 8).val = 1 from rfl]

theorem standardBraiding_inverse (x y : Bool × Bool) (h : op e x y = (false, false)) :
    standardBraiding θ x x = standardBraiding θ y y := by
  rcases x with ⟨_ | _, _ | _⟩ <;> rcases y with ⟨_ | _, _ | _⟩ <;> cases e <;>
    simp_all [standardBraiding, braidingExponent]

end Standard

end Canon.PointedCocycle
