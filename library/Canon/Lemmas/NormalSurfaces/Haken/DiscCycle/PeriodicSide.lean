/-
Sets of regions of a lift that are finite up to the powers of one translation.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.FiniteSide
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceKinds

/-!
# Periodic sides

Up to the powers of one translation of a lift, a set of flags has finitely many orbits or
infinitely many.  A periodic side is a set of regions, whole patches, kept by the translation,
with finitely many orbits of flags and with given traces for boundary.  A set with finitely many
orbits of one translation that is kept by another has finitely many orbits of a power of the
other, so what is told of periodic sides holds for both.

## Main definitions

* `NormalSurfaces.Haken.orbitSetoid`: flags up to the powers of a translation.
* `NormalSurfaces.Haken.orbitPerm`: the three flips on the orbits.
* `NormalSurfaces.Haken.HasFiniteOrbits`: a set of flags with finitely many orbits.
* `NormalSurfaces.Haken.Naming.IsPeriodicSide`: periodic sets of regions bounded by given traces.

## Main results

* `NormalSurfaces.Haken.HasFiniteOrbits.zpow`: a power has finitely many orbits too.
* `NormalSurfaces.Haken.HasFiniteOrbits.exists_zpow_eq`: two translations with a common power.
* `NormalSurfaces.Haken.card_period_at_flag`: a shifted line at a flag is one period at its orbit.
* `NormalSurfaces.Haken.Naming.eq_on_component`: a value unchanged across traces is one.
-/

open Equiv NormalSurface TetrahedralGluing FlagSurface

namespace NormalSurfaces.Haken

variable {τ G : Type} [Group G] {g : TetrahedralGluing τ} {κ : τ × Fin 4 → G}
  {x : τ × Fin 10 → ℕ} {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}

/-- The change of the end commutes with translations. -/
theorem translate_endFlip (k : G) (ψ : CellFlag (liftCoordinates G x)) :
    (translate k ψ).endFlip = translate k ψ.endFlip :=
  rfl

/-- Flags up to the powers of a translation. -/
def orbitSetoid (k : G) : Setoid (CellFlag (liftCoordinates G x)) where
  r ψ ψ' := ∃ j : ℤ, translate (k ^ j) ψ = ψ'
  iseqv :=
    ⟨fun ψ => ⟨0, by rw [zpow_zero, translate_one]⟩,
      fun {ψ ψ'} ⟨j, h⟩ => ⟨-j, by rw [zpow_neg, ← h, translate_inv_translate]⟩,
      fun {ψ ψ' ψ''} ⟨i, h⟩ ⟨j, h'⟩ => ⟨j + i, by rw [zpow_add, translate_mul, h, h']⟩⟩

/-- The three flips on the orbits of a translation. -/
def orbitPerm (hκ : ∀ f, κ f * κ (g.partner f) = 1)
    (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)) (k : G) (i : Fin 3) :
    Perm (Quotient (orbitSetoid (x := x) k)) :=
  Function.Involutive.toPerm
    (Quotient.map (Naming.flips (liftGluing g κ hκ) (lift_matching hκ hx) i) fun ψ ψ' ⟨j, h⟩ =>
      ⟨j, by rw [← Naming.flips_translate hκ (hx := hx), h]⟩)
    fun o => by
      induction o using Quotient.inductionOn with
      | h ψ =>
        refine congrArg (Quotient.mk _) ?_
        fin_cases i
        exacts [((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₀ ψ,
          ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₁ ψ,
          ((liftGluing g κ hκ).isFlagSurface (lift_matching hκ hx)).invol₂ ψ]

/-- A set of flags with finitely many orbits of a translation. -/
def HasFiniteOrbits (k : G) (T : Set (CellFlag (liftCoordinates G x))) : Prop :=
  (Quotient.mk (orbitSetoid k) '' T).Finite

namespace HasFiniteOrbits

variable {k : G} {T T' : Set (CellFlag (liftCoordinates G x))}

theorem mono (h : HasFiniteOrbits k T) (hT : T' ⊆ T) : HasFiniteOrbits k T' :=
  h.subset (Set.image_mono hT)

theorem union (h : HasFiniteOrbits k T) (h' : HasFiniteOrbits k T') :
    HasFiniteOrbits k (T ∪ T') := by
  unfold HasFiniteOrbits
  rw [Set.image_union]
  exact Set.Finite.union h h'

/-- Finitely many flags meet all orbits. -/
theorem exists_finite (h : HasFiniteOrbits k T) : ∃ R : Set (CellFlag (liftCoordinates G x)),
    R.Finite ∧ ∀ ψ ∈ T, ∃ r ∈ R, ∃ j : ℤ, translate (k ^ j) r = ψ :=
  ⟨Quotient.out '' (Quotient.mk (orbitSetoid k) '' T), h.image _, fun ψ hψ =>
    ⟨_, ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩, Quotient.mk_out (s := orbitSetoid k) ψ⟩⟩

/-- Finitely many flags meeting all orbits make them finitely many. -/
theorem of_finite {R : Set (CellFlag (liftCoordinates G x))} (hR : R.Finite)
    (h : ∀ ψ ∈ T, ∃ r ∈ R, ∃ j : ℤ, translate (k ^ j) r = ψ) : HasFiniteOrbits k T :=
  (hR.image _).subset (by
    rintro o ⟨ψ, hψ, rfl⟩
    obtain ⟨r, hr, hj⟩ := h ψ hψ
    exact ⟨r, hr, Quotient.sound (s := orbitSetoid k) hj⟩)

/-- A power has finitely many orbits too. -/
theorem zpow (h : HasFiniteOrbits k T) {i : ℤ} (hi : i ≠ 0) : HasFiniteOrbits (k ^ i) T := by
  obtain ⟨R, hR, hall⟩ := h.exists_finite
  refine of_finite ((Set.finite_Ico (0 : ℤ) |i|).biUnion fun a _ =>
    hR.image (translate (k ^ a))) fun ψ hψ => ?_
  obtain ⟨r, hr, j, rfl⟩ := hall ψ hψ
  have hj : j % i ∈ Set.Ico (0 : ℤ) |i| := ⟨Int.emod_nonneg j hi, Int.emod_lt_abs j hi⟩
  refine ⟨translate (k ^ (j % i)) r, Set.mem_biUnion hj ⟨r, hr, rfl⟩, j / i, ?_⟩
  rw [← translate_mul, ← zpow_mul, ← zpow_add, add_comm (i * (j / i)),
    Int.emod_add_mul_ediv j i]

/-- Finitely many orbits of a power are finitely many orbits. -/
theorem of_zpow {i : ℤ} (h : HasFiniteOrbits (k ^ i) T) : HasFiniteOrbits k T := by
  obtain ⟨R, hR, hall⟩ := h.exists_finite
  refine of_finite hR fun ψ hψ => ?_
  obtain ⟨r, hr, j, hj⟩ := hall ψ hψ
  exact ⟨r, hr, i * j, by rw [zpow_mul, hj]⟩

/-- A translated set has finitely many orbits of the conjugate. -/
theorem translate_image (h : HasFiniteOrbits k T) (a : G) :
    HasFiniteOrbits (a * k * a⁻¹) (translate a '' T) := by
  obtain ⟨R, hR, hall⟩ := h.exists_finite
  refine of_finite (hR.image (translate a)) ?_
  rintro ψ ⟨φ, hφ, rfl⟩
  obtain ⟨r, hr, j, rfl⟩ := hall φ hφ
  refine ⟨translate a r, ⟨r, hr, rfl⟩, j, ?_⟩
  rw [← translate_mul, ← translate_mul, conj_zpow, inv_mul_cancel_right]

/-- **A translation that keeps a set with finitely many orbits of another has a power in common
with it.** -/
theorem exists_zpow_eq {a : G} (h : HasFiniteOrbits k T) (ha : ∀ i : ℤ, i ≠ 0 → a ^ i ≠ 1)
    (hT : ∀ ψ ∈ T, ∀ j : ℤ, translate (a ^ j) ψ ∈ T) (hne : T.Nonempty) :
    ∃ i m : ℤ, i ≠ 0 ∧ m ≠ 0 ∧ a ^ i = k ^ m := by
  obtain ⟨ψ, hψ⟩ := hne
  obtain ⟨i, -, i', -, hii, he⟩ :=
    (Set.infinite_univ (α := ℤ)).exists_ne_map_eq_of_mapsTo
      (f := fun j => Quotient.mk (orbitSetoid k) (translate (a ^ j) ψ))
      (t := Quotient.mk (orbitSetoid k) '' T) (fun j _ => Set.mem_image_of_mem _ (hT ψ hψ j)) h
  obtain ⟨m, hm⟩ := Quotient.exact he
  rw [← translate_mul] at hm
  have hc : k ^ m * a ^ i = a ^ i' :=
    mul_right_cancel (congrArg (fun φ : CellFlag (liftCoordinates G x) => φ.tetrahedron.2) hm :)
  have hpow : a ^ (i' - i) = k ^ m := by rw [zpow_sub, ← hc, mul_inv_cancel_right]
  refine ⟨i' - i, m, sub_ne_zero.2 (Ne.symm hii), ?_, hpow⟩
  rintro rfl
  exact ha _ (sub_ne_zero.2 (Ne.symm hii)) (hpow.trans (zpow_zero k))

end HasFiniteOrbits

/-- A value kept by a translation is kept by its powers. -/
theorem apply_translateRegion_zpow {α : Type*} {F : CellFlag (liftCoordinates G x) × ℕ → α}
    {k : G} (h : ∀ p, F (translateRegion k p) = F p) (j : ℤ)
    (p : CellFlag (liftCoordinates G x) × ℕ) : F (translateRegion (k ^ j) p) = F p := by
  induction j using Int.induction_on generalizing p with
  | zero => rw [zpow_zero, translateRegion_one]
  | succ j ih => rw [zpow_add_one, ← translateRegion_mul, ih, h]
  | pred j ih =>
    rw [zpow_sub_one, ← translateRegion_mul, ih]
    conv_rhs => rw [← translateRegion_one p, ← mul_inv_cancel k, ← translateRegion_mul, h]

/-- A shift along a line gives the shifts by the powers. -/
theorem translateRegion_zpow_shift {k : G} {n : ℤ}
    {f : ℤ → CellFlag (liftCoordinates G x) × ℕ}
    (hshift : ∀ i, translateRegion k (f i) = f (i + n)) (m i : ℤ) :
    translateRegion (k ^ m) (f i) = f (i + m * n) := by
  induction m using Int.induction_on generalizing i with
  | zero => rw [zpow_zero, translateRegion_one, zero_mul, add_zero]
  | succ m ih =>
    rw [zpow_add_one, ← translateRegion_mul, hshift, ih]
    congr 1
    ring
  | pred m ih =>
    have e : translateRegion k⁻¹ (f i) = f (i - n) := by
      conv_lhs => rw [← sub_add_cancel i n, ← hshift]
      exact translateRegion_inv_translateRegion k _
    rw [zpow_sub_one, ← translateRegion_mul, e, ih]
    congr 1
    ring

section

variable {k : G} {n : ℕ} {f : ℤ → CellFlag (liftCoordinates G x) × ℕ} (hn : 0 < n)
  (hshift : ∀ i, translateRegion k (f i) = f (i + n))
include hn hshift

/-- Every flag of a shifted line is in the orbit of a flag of one period. -/
theorem exists_mk_period (i : ℤ) :
    ∃ j < n, Quotient.mk (orbitSetoid k) (f (j : ℕ)).1 = Quotient.mk (orbitSetoid k) (f i).1 := by
  have h₀ := Int.emod_nonneg i (show (n : ℤ) ≠ 0 by omega)
  have h₁ := Int.emod_lt_of_pos i (show (0 : ℤ) < n by omega)
  refine ⟨(i % n).toNat, by omega, Quotient.sound ⟨i / n, ?_⟩⟩
  have e := translateRegion_zpow_shift hshift (i / n) (i % n)
  rw [mul_comm, Int.emod_add_mul_ediv] at e
  rw [Int.toNat_of_nonneg h₀]
  exact congrArg Prod.fst e

open scoped Classical in
/-- **One period at an orbit**: the traces of a shifted line at a flag with a property that the
translation keeps are as many as those of one period at the orbit of the flag. -/
theorem card_period_at_flag (hf : Function.Injective f)
    {P : CellFlag (liftCoordinates G x) × ℕ → Prop}
    (hP : ∀ (m : ℤ) p, P (translateRegion (k ^ m) p) ↔ P p)
    (ψ : CellFlag (liftCoordinates G x)) {B : ℕ} (hB : ∀ v, P (ψ, v) → v < B) :
    ((Finset.range n).filter fun i : ℕ =>
        Quotient.mk (orbitSetoid k) (f i).1 = Quotient.mk (orbitSetoid k) ψ ∧ P (f i)).card =
      ((Finset.range B).filter fun v => (ψ, v) ∈ Set.range f ∧ P (ψ, v)).card := by
  have hpow := translateRegion_zpow_shift hshift
  refine Finset.card_bij (fun i _ => (f (i : ℕ)).2) (fun i hi => ?_) (fun a ha b hb e => ?_)
    fun v hv => ?_
  · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    obtain ⟨-, ho, hc⟩ := hi
    obtain ⟨j, hj⟩ := Quotient.exact ho
    have e : translateRegion (k ^ j) (f i) = (ψ, (f i).2) := Prod.ext hj rfl
    rw [← hP j, e] at hc
    exact ⟨hB _ hc, ⟨_, (hpow j i).symm.trans e⟩, hc⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    obtain ⟨j, hj⟩ := Quotient.exact (ha.2.1.trans hb.2.1.symm)
    have := hf ((hpow j a).symm.trans (show translateRegion (k ^ j) (f a) = f b from
      Prod.ext hj e))
    rcases lt_trichotomy j 0 with hj0 | rfl | hj0
    · have : j * (n : ℤ) ≤ -1 * n := by gcongr; omega
      omega
    · omega
    · have : 1 * (n : ℤ) ≤ j * n := by gcongr; omega
      omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
    obtain ⟨-, ⟨m, hm⟩, hc⟩ := hv
    have hm₀ := Int.emod_nonneg m (show (n : ℤ) ≠ 0 by omega)
    have hm₁ := Int.emod_lt_of_pos m (show (0 : ℤ) < n by omega)
    have e : translateRegion (k ^ (m / n)) (f ((m % n).toNat : ℕ)) = (ψ, v) := by
      rw [hpow, ← hm, Int.toNat_of_nonneg hm₀, mul_comm, Int.emod_add_mul_ediv]
    rw [← e, hP] at hc
    exact ⟨(m % n).toNat, ⟨by omega, Quotient.sound ⟨m / n, congrArg Prod.fst e⟩, hc⟩,
      congrArg Prod.snd e⟩

end

namespace Naming

/-- **A value of the regions that is kept along patches and across the traces of a component is
one on the component.** -/
theorem eq_on_component {σ : Type} {y : σ × Fin 10 → ℕ} {g' : TetrahedralGluing σ}
    {hy : ∀ f b, arcSum y f b = arcSum y (g'.partner f) (g'.vertexMap f b)} {M : Naming g' hy}
    {α : Type*} {F : CellFlag y × ℕ → α} (hpatch : ∀ p q, M.patchSetoid p q → F p = F q)
    {φ₀ : CellFlag y}
    (htrace : ∀ φ v, flagSetoid (endPerm y) (sidePerm y) (g'.sheetPerm hy) φ₀ φ →
      M.IsTrace φ v → F (φ, v) = F (φ, v + 1))
    {p q : CellFlag y × ℕ} (hp : M.IsRegion p.1 p.2) (hq : M.IsRegion q.1 q.2)
    (hφp : flagSetoid (endPerm y) (sidePerm y) (g'.sheetPerm hy) φ₀ p.1)
    (hφq : flagSetoid (endPerm y) (sidePerm y) (g'.sheetPerm hy) φ₀ q.1) : F p = F q := by
  classical
  let W := flagSetoid (endPerm y) (sidePerm y) (g'.sheetPerm hy)
  have hflag : ∀ φ v, W φ₀ φ → M.IsRegion φ v →
      F (φ, v) = F (φ, flagHeight (M.names 0) φ) := fun φ v hφ hv =>
    eq_of_forall_trace (fun v => F (φ, v)) hv (M.isRegion_flagHeight 0 φ)
      fun w _ _ hw => htrace φ w hφ hw
  let P : CellFlag y → Option α := fun φ =>
    if W φ₀ φ then some (F (φ, flagHeight (M.names 0) φ)) else none
  have hiff : ∀ {φ χ}, W φ χ → (W φ₀ φ ↔ W φ₀ χ) := fun h =>
    ⟨fun h' => Setoid.trans' _ h' h, fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
  have key : W ≤ Setoid.ker P := by
    have hmk : ∀ {φ χ}, W φ χ →
        (W φ₀ φ → F (φ, flagHeight (M.names 0) φ) = F (χ, flagHeight (M.names 0) χ)) →
        P φ = P χ := fun {φ χ} h he => by
      by_cases hφ : W φ₀ φ
      · simp only [P, hφ, (hiff h).1 hφ, if_true, he hφ]
      · simp only [P, hφ, mt (hiff h).2 hφ, if_false]
    refine flagSetoid_le (fun φ => ?_) (fun φ => ?_) (fun φ => ?_)
    · refine hmk (flagSetoid_apply₀ _ _ _ φ) fun _ => ?_
      refine Eq.trans ?_ (congrArg (fun v => F (φ.endFlip, v))
        (M.flagHeight_piece_endFlip φ).1.symm)
      exact hpatch _ _ (.rel _ _ (Or.inl ⟨(surrounds_self φ M.piece M.arc).1, rfl⟩))
    · refine hmk (flagSetoid_apply₁ _ _ _ φ) fun _ => ?_
      refine Eq.trans ?_ (congrArg (fun v => F (φ.sideFlip, v))
        (M.flagHeight_piece_sideFlip φ).1.symm)
      exact hpatch _ _ (.rel _ _ (Or.inr (Or.inl ⟨(surrounds_self φ M.piece M.point).1, rfl⟩)))
    · refine hmk (flagSetoid_apply₂ _ _ _ φ) fun hφ => ?_
      have hχ : W φ₀ (g'.sheetFlip hy φ) := (hiff (flagSetoid_apply₂ _ _ _ φ)).1 hφ
      rw [sheetPerm_apply, ← hflag φ _ hφ (M.isRegion_flagHeight 1 φ),
        ← hflag (g'.sheetFlip hy φ) _ hχ (M.isRegion_flagHeight 1 _)]
      refine Eq.trans ?_ (congrArg (fun v => F (g'.sheetFlip hy φ, v))
        (M.flagHeight_arc_sheetFlip φ).1.symm)
      exact hpatch _ _ (.rel _ _ (Or.inr (Or.inr ⟨(surrounds_self φ M.arc M.point).1, rfl⟩)))
  have h : P p.1 = P q.1 := key (Setoid.trans' _ (Setoid.symm' _ hφp) hφq)
  simp only [P, show W φ₀ p.1 from hφp, show W φ₀ q.1 from hφq, if_true, Option.some.injEq] at h
  exact ((hflag p.1 p.2 hφp hp).trans h).trans (hflag q.1 q.2 hφq hq).symm

variable (N : Naming g hx) (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- Regions, whole patches, kept by the translation `k`, with finitely many orbits of flags and
with boundary the set `E` of traces. -/
structure IsPeriodicSide (k : G) (E : Set (CellFlag (liftCoordinates G x) × ℕ))
    (f : CellFlag (liftCoordinates G x) × ℕ → Bool) : Prop where
  /-- A patch is chosen as a whole. -/
  patch : ∀ p q, (N.lift hκ).patchSetoid p q → f p = f q
  /-- Only regions are chosen. -/
  region : ∀ p, f p = true → (N.lift hκ).IsRegion p.1 p.2
  /-- The translation keeps the choice. -/
  periodic : ∀ p, f (translateRegion k p) = f p
  /-- The flags have finitely many orbits. -/
  finite : HasFiniteOrbits k (Prod.fst '' {p | f p = true})
  /-- The choice changes across the traces of `E` alone. -/
  jump : ∀ φ v, (N.lift hκ).IsTrace φ v → (f (φ, v) ≠ f (φ, v + 1) ↔ (φ, v) ∈ E)

namespace IsPeriodicSide

variable {N hκ} {k : G} {E E' : Set (CellFlag (liftCoordinates G x) × ℕ)}
  {f : CellFlag (liftCoordinates G x) × ℕ → Bool}

/-- The boundary matters only at traces. -/
theorem congr (hf : N.IsPeriodicSide hκ k E f)
    (h : ∀ φ v, (N.lift hκ).IsTrace φ v → ((φ, v) ∈ E ↔ (φ, v) ∈ E')) :
    N.IsPeriodicSide hκ k E' f where
  patch := hf.patch
  region := hf.region
  periodic := hf.periodic
  finite := hf.finite
  jump φ v hv := (hf.jump φ v hv).trans (h φ v hv)

end IsPeriodicSide

end Naming

end NormalSurfaces.Haken
