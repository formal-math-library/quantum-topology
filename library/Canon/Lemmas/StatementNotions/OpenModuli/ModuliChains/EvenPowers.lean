/-
Even powers of the determinant lines.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.DetSystem

/-!
# Even powers of the determinant lines

The coordinates of an element of an even power of a determinant line do not depend on the bases, so
the even powers of the local system of determinant lines are trivial.

## Main results

* `StatementNotions.OpenModuli.exists_trivialisation`: the sections as numbers.
-/

open CategoryTheory ChainFactorization Function Module Opposite

universe u v w

noncomputable section

namespace StatementNotions.OpenModuli

namespace linePower

variable {K : Type v} [CommRing K] {d : ℤ} {V W V' W' : Type w} [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup V'] [AddCommGroup W'] {m n : ℕ}

open Classical in
/-- The coordinate of an element of a line at some bases. -/
def value : linePower K d V W →ₗ[K] K :=
  if h : ∃ m n, Nonempty (Basis (Fin m) ℤ V × Basis (Fin n) ℤ W) then
    { toFun s := s.1 _ _ h.choose_spec.choose_spec.some.1 h.choose_spec.choose_spec.some.2
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  else 0

theorem value_eq (hd : Even d) (s : linePower K d V W) (b : Basis (Fin m) ℤ V)
    (c : Basis (Fin n) ℤ W) : s.value = s.1 m n b c := by
  have h : ∃ m n, Nonempty (Basis (Fin m) ℤ V × Basis (Fin n) ℤ W) := ⟨m, n, ⟨b, c⟩⟩
  have key : ∀ m' n' (b' : Basis (Fin m') ℤ V) (c' : Basis (Fin n') ℤ W),
      s.1 m' n' b' c' = s.1 m n b c := fun m' n' b' c' => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨b'.indexEquiv b⟩
    obtain rfl := Fin.equiv_iff_eq.1 ⟨c'.indexEquiv c⟩
    obtain ⟨k, rfl⟩ := hd
    rw [s.2 _ _ b b' c c', zpow_add, Int.units_mul_self, one_smul]
  rw [value, dif_pos h]
  exact key _ _ _ _

theorem value_map (hd : Even d) (e : V' ≃ₗ[ℤ] V) (f : W' ≃ₗ[ℤ] W) (s : linePower K d V W) :
    (map e f s).value = s.value := by
  by_cases h : ∃ m n, Nonempty (Basis (Fin m) ℤ V' × Basis (Fin n) ℤ W')
  · obtain ⟨m, n, ⟨b, c⟩⟩ := h
    rw [value_eq hd _ b c, value_eq hd s (b.map e) (c.map f)]
    rfl
  · have h' : ¬ ∃ m n, Nonempty (Basis (Fin m) ℤ V × Basis (Fin n) ℤ W) :=
      fun ⟨m, n, ⟨b, c⟩⟩ => h ⟨m, n, ⟨b.map e.symm, c.map f.symm⟩⟩
    rw [value, value, dif_neg h, dif_neg h']
    rfl

theorem eq_zero_of_value_eq_zero (hd : Even d) {s : linePower K d V W} (h : s.value = 0) : s = 0 :=
  Subtype.ext (funext fun _ => funext fun _ => funext fun b => funext fun c =>
    (value_eq hd s b c).symm.trans h)

end linePower

/-- The even powers of the local system of determinant lines are trivial. -/
theorem exists_trivialisation {L : Type u} (K : Type u) [CommRing K] {d : ℤ} (hd : Even d)
    (α β : OpenClosedBoundary L) :
    ∃ φ : ∀ (X : ModuliSimplex α β) (e : ℤ), (detSystem K d α β).obj (op X) e →ₗ[K] K,
      (∀ {X Y : ModuliSimplex α β} (f : X ⟶ Y) (e : ℤ) (s : (detSystem K d α β).obj (op Y) e),
        φ X e ((detSystem K d α β).map f.op e s) = φ Y e s) ∧
      ∀ (X : ModuliSimplex α β) (e : ℤ) (s : (detSystem K d α β).obj (op X) e),
        φ X e s = 0 → s = 0 :=
  ⟨fun X e => linePower.value ∘ₗ (X.2.detSections K d e).subtype,
    fun _ _ _ => linePower.value_map hd _ _ _,
    fun _ _ _ h => Subtype.ext (linePower.eq_zero_of_value_eq_zero hd h)⟩

end StatementNotions.OpenModuli
