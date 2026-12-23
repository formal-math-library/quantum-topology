import Canon.Published5.TowerBimodule

/-!
# Lemmas on bimodules over a tower algebra

## Main results

* `Published5.towerBimodule.injective_of`: if tensoring with the further objects is faithful, then
  `Hom (P n, P n ⊗ U)` embeds in the bimodule of `U`.
* `Published5.towerBimodule.unitMap_bijective`: the bimodule of the unit object is the tower
  algebra.
-/

namespace Published5

open CategoryTheory MonoidalCategory MulOpposite

open scoped TensorProduct

universe w v u

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

namespace Tower

theorem whiskerHom_rightUnitor_inv (Z Y : C) :
    whiskerHom k Z Y (𝟙_ C) (ρ_ Y).inv = (ρ_ (Z ⊗ Y)).inv := by
  simp [whiskerHom]

theorem homMap_rightUnitor_inv (X : ℕ → C) (i j : ℕ) (h : i ≤ j) :
    homMap k X (𝟙_ C) i j h (ρ_ (towerObj X i)).inv = (ρ_ (towerObj X j)).inv := by
  induction j, h using Nat.le_induction with
  | base => simp only [homMap_self]
  | succ n hn ih =>
    rw [homMap_succ k X _ _ _ hn, ih]
    exact whiskerHom_rightUnitor_inv k _ _

end Tower

variable {k} {X : ℕ → C} {U : C}

namespace towerBimodule

theorem exists_homMap_eq_zero {n : ℕ} {f : towerObj X n ⟶ towerObj X n ⊗ U}
    (h : of k X U n f = 0) : ∃ (N : ℕ) (hN : n ≤ N), Tower.homMap k X U n N hN f = 0 := by
  obtain ⟨N, hN, hN', h⟩ := Quotient.exact (h.trans (map_zero (of k X U n)).symm)
  exact ⟨N, hN, h.trans (map_zero _)⟩

theorem of_whiskerLeft (n : ℕ) (f : towerObj X n ⟶ towerObj X n ⊗ U) :
    of k X U (n + 1) (X n ◁ f ≫ (α_ (X n) (towerObj X n) U).inv : X n ⊗ towerObj X n ⟶ _) =
      of k X U n f := by
  rw [← of_homMap n (n + 1) n.le_succ f, Tower.homMap_succ k X U n n le_rfl, Tower.homMap_self]
  rfl

/-- If tensoring with the further objects is faithful, then `Hom (P n, P n ⊗ U)` embeds in the
bimodule of `U`. -/
theorem injective_of (n : ℕ) (h : ∀ m ≥ n, (tensorLeft (X m)).Faithful) :
    Function.Injective (of k X U n) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨N, hN, hf⟩ := exists_homMap_eq_zero hf
  induction N, hN using Nat.le_induction with
  | base => rwa [Tower.homMap_self] at hf
  | succ m hm ih =>
    have := h m hm
    rw [Tower.homMap_succ k X U n m hm] at hf
    refine ih ((tensorLeft (X m)).map_injective ?_)
    exact ((cancel_mono (α_ (X m) (towerObj X m) U).inv).1 (hf.trans Limits.zero_comp.symm)).trans
      MonoidalPreadditive.whiskerLeft_zero.symm

variable (k X) in
/-- The map from the tower algebra to the bimodule of the unit object that sends an endomorphism
`a` of `P n` to `a`, seen as a morphism from `P n` to `P n ⊗ 𝟙`. -/
def unitMap : TowerAlgebra k X → towerBimodule k X (𝟙_ C) :=
  DirectLimit.map (Tower.endMap k X) (Tower.homMap k X (𝟙_ C))
    (fun n a => a ≫ (ρ_ (towerObj X n)).inv) fun i j h a => by
      rw [Tower.homMap_comp_left, Tower.homMap_rightUnitor_inv]

theorem unitMap_of (n : ℕ) (a : End (towerObj X n)) :
    unitMap k X (TowerAlgebra.of k X n a) = of k X (𝟙_ C) n (a ≫ (ρ_ (towerObj X n)).inv) :=
  rfl

theorem unitMap_add (a b : TowerAlgebra k X) :
    unitMap k X (a + b) = unitMap k X a + unitMap k X b := by
  obtain ⟨n, ⟨a, rfl⟩, b, rfl⟩ := (a.eventually.and b.eventually).exists
  rw [← map_add, unitMap_of, unitMap_of, unitMap_of, ← map_add, ← Preadditive.add_comp]

theorem unitMap_mul_mul (a x b : TowerAlgebra k X) :
    unitMap k X (a * x * b) = (a ⊗ₜ[k] op b) • unitMap k X x := by
  obtain ⟨n, ⟨⟨a, rfl⟩, b, rfl⟩, x, rfl⟩ :=
    ((a.eventually.and b.eventually).and x.eventually).exists
  rw [← map_mul, ← map_mul, unitMap_of, unitMap_of, smul_of]
  simp [End.mul_def]

theorem unitMap_bijective : Function.Bijective (unitMap k X) := by
  refine ⟨(injective_iff_map_eq_zero (AddMonoidHom.mk' (unitMap k X) unitMap_add)).2 fun a ha => ?_,
    fun x => ?_⟩
  · obtain ⟨n, a, rfl⟩ := a.eventually.exists
    obtain ⟨N, hN, h⟩ := exists_homMap_eq_zero ha
    rw [Tower.homMap_comp_left, Tower.homMap_rightUnitor_inv] at h
    rw [← TowerAlgebra.of_endMap n N hN, (cancel_mono _).1 (h.trans Limits.zero_comp.symm),
      map_zero]
  · obtain ⟨n, x, rfl⟩ := (eventually x).exists
    exact ⟨.of k X n (x ≫ (ρ_ _).hom), (unitMap_of n _).trans (by simp)⟩

end towerBimodule

end Published5
