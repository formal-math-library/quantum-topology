import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.Tactic.Ring

/-!
# Powers of endomorphisms of some degree

A map from an object to its shift by `m` is an endomorphism of degree `m`.  Its powers are maps to
the shifts by the multiples of `m`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.shiftedPow`: the powers.
* `SatakeTheory.MainEquivalence.map_shiftedPow`: functors that commute with shifts keep powers.
* `SatakeTheory.MainEquivalence.exists_shiftedPow_eq_zero_of_faithful`: criteria for nilpotence along
  fully faithful functors.
-/

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits

section

variable {C : Type*} [Category* C] [HasShift C ℤ] {X : C} {m : ℤ} (φ : ShiftedHom X X m)

/-- The powers of an endomorphism of degree `m`. -/
noncomputable def shiftedPow : ∀ n : ℕ, ShiftedHom X X (n * m)
  | 0 => .mk₀ _ (by simp) (𝟙 X)
  | n + 1 => (shiftedPow n).comp φ (by push_cast; ring)

/-- Powers of a sum. -/
theorem shiftedPow_comp (a b : ℕ) : (shiftedPow φ a).comp (shiftedPow φ b)
    (show (b : ℤ) * m + a * m = (a + b : ℕ) * m by push_cast; ring) = shiftedPow φ (a + b) := by
  induction b with
  | zero => exact ShiftedHom.comp_mk₀_id _ _ _
  | succ b ih =>
    change _ = ShiftedHom.comp (shiftedPow φ (a + b)) φ _
    rw [← ih]
    exact (ShiftedHom.comp_assoc _ _ _ _ _ (by push_cast; ring)).symm

/-- The next power, with the new factor first. -/
theorem shiftedPow_succ' (n : ℕ) : shiftedPow φ (n + 1) =
    φ.comp (shiftedPow φ n) (show (n : ℤ) * m + m = (n + 1 : ℕ) * m by push_cast; ring) := by
  induction n with
  | zero =>
    have key : ∀ (b c : ℤ) (hb : b = 0) (h : m + b = c) (h' : b + m = c),
        (ShiftedHom.mk₀ b hb (𝟙 X)).comp φ h = φ.comp (ShiftedHom.mk₀ b hb (𝟙 X)) h' := by
      rintro b c rfl h h'
      obtain rfl : m = c := by simpa using h
      rw [ShiftedHom.mk₀_id_comp, ShiftedHom.comp_mk₀_id]
    exact key _ _ _ _ _
  | succ n ih =>
    refine (congrArg (ShiftedHom.comp · φ _) ih).trans ?_
    exact ShiftedHom.comp_assoc _ _ _ _ _ (by push_cast; ring)

variable {φ} in
/-- A map that intertwines two endomorphisms of some degree intertwines their powers. -/
theorem shiftedPow_comp_map {Y : C} {ψ : ShiftedHom Y Y m} {i : X ⟶ Y} (h : φ ≫ i⟦m⟧' = i ≫ ψ)
    (n : ℕ) : shiftedPow φ n ≫ i⟦n * m⟧' = i ≫ shiftedPow ψ n := by
  induction n with
  | zero =>
    have := (shiftFunctorZero' C (((0 : ℕ) : ℤ) * m) (by simp)).inv.naturality i
    simpa [shiftedPow, ShiftedHom.mk₀] using this.symm
  | succ n ih =>
    have := (shiftFunctorAdd' C m (n * m) ((n + 1 : ℕ) * m) (by push_cast; ring)).inv.naturality i
    simp only [Functor.comp_map] at this
    simp only [shiftedPow, ShiftedHom.comp, Category.assoc]
    rw [← this, ← reassoc_of% ih, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc]

/-- **Functors that commute with shifts keep powers.** -/
theorem map_shiftedPow {D : Type*} [Category* D] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    (n : ℕ) : (shiftedPow φ n).map F = shiftedPow (φ.map F) n := by
  induction n with
  | zero => exact (ShiftedHom.map_mk₀ _ _ _ F).trans (congrArg _ (F.map_id X))
  | succ n ih => exact (ShiftedHom.map_comp _ _ _ F).trans (congrArg (ShiftedHom.comp · _ _) ih)

/-- Later powers of a nilpotent endomorphism vanish. -/
theorem shiftedPow_eq_zero_of_le [HasZeroMorphisms C] {a b : ℕ} (h : a ≤ b)
    (ha : shiftedPow φ a = 0) : shiftedPow φ b = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← shiftedPow_comp, ha, ShiftedHom.comp, zero_comp]

end

section

variable {C D E : Type*} [Category* C] [HasShift C ℤ] [Category* D] [HasShift D ℤ] [Category* E]
  [HasZeroMorphisms E] (F : C ⥤ D) [F.CommShift ℤ] (H : D ⥤ E)

/-- A functor kills the image of a map between shifts if it kills its value. -/
theorem map_shiftedHom_eq_zero_iff {X Y : C} {a : ℤ} (f : ShiftedHom X Y a) :
    H.map (f.map F) = 0 ↔ H.map (F.map f) = 0 := by
  rw [ShiftedHom.map, H.map_comp]
  exact ⟨fun h => (cancel_mono (H.map ((F.commShiftIso a).hom.app Y))).1 (h.trans zero_comp.symm),
    fun h => by rw [h, zero_comp]⟩

end

variable {A B S : Type*} [Category* A] [HasShift A ℤ] [HasZeroMorphisms A] [Category* B]
  [HasShift B ℤ] [HasZeroMorphisms B] [Category* S] [HasShift S ℤ] [HasZeroMorphisms S]
  {ι : Type*} {D D' : ι → Type*} [∀ i, Category* (D i)] [∀ i, HasZeroMorphisms (D i)]
  [∀ i, Category* (D' i)] [∀ i, HasZeroMorphisms (D' i)] (I : A ⥤ B) [I.CommShift ℤ]
  [I.PreservesZeroMorphisms] [I.Full] (T : A ⥤ S) [T.CommShift ℤ] [T.PreservesZeroMorphisms]
  [T.Faithful] (G : ∀ i, B ⥤ D i) (E : ∀ i, S ⥤ D' i)

/-- A criterion for nilpotence passes from the target of a faithful functor to that of a full
one. -/
theorem exists_shiftedPow_eq_zero_of_faithful
    (hGE : ∀ i ⦃X Y : A⦄ (f : X ⟶ Y), (G i).map (I.map f) = 0 → (E i).map (T.map f) = 0)
    {X : A} {m : ℤ} (hX : ∀ ψ : ShiftedHom (T.obj X) (T.obj X) m,
      (∀ i, ∃ n, (E i).map (shiftedPow ψ n) = 0) → ∃ n, shiftedPow ψ n = 0)
    (φ : ShiftedHom (I.obj X) (I.obj X) m) (h : ∀ i, ∃ n, (G i).map (shiftedPow φ n) = 0) :
    ∃ n, shiftedPow φ n = 0 := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : ShiftedHom X X m, ψ.map I = φ :=
    ⟨I.preimage (φ ≫ (I.commShiftIso m).inv.app X), by simp [ShiftedHom.map]⟩
  obtain ⟨n, hn⟩ := hX (ψ.map T) fun i => by
    obtain ⟨n, hn⟩ := h i
    refine ⟨n, ?_⟩
    rw [← map_shiftedPow, map_shiftedHom_eq_zero_iff] at hn ⊢
    exact hGE i _ hn
  refine ⟨n, ?_⟩
  rw [← map_shiftedPow] at hn ⊢
  have h₁ := (map_shiftedHom_eq_zero_iff T (𝟭 S) _).1 hn
  exact (map_shiftedHom_eq_zero_iff I (𝟭 B) _).2 (by
    rw [T.map_injective (h₁.trans (T.map_zero _ _).symm), I.map_zero, Functor.map_zero])

end SatakeTheory.MainEquivalence
