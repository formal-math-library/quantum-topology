import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy

/-!
# Weak equivalences of spectra: first properties and two criteria

The homomorphisms `π_n X → π_n Y` of maps of spectra are functorial, so the weak equivalences
contain the isomorphisms, are closed under composition and satisfy two out of three.  Two
criteria for a map of spectra to be a weak equivalence are proved: bijectivity on the homotopy
groups of every level, and the existence of maps `π_m (Y_k) → π_{m+1} (X_{k+1})` interleaving the
suspension homomorphisms of `X` and `Y`.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

namespace SequentialSpectrum

variable {X Y Z : SequentialSpectrum.{u}}

/-- Every element of `π_n X` is the class of an element of some stage of the colimit. -/
theorem exists_homotopyGroupOf (n : ℤ) (z : X.homotopyGroup n) :
    ∃ (j : ℕ) (x : X.Stage n.toNat ((-n).toNat + 2) j), X.homotopyGroupOf n j x = z := by
  induction z using DirectLimit.induction with
  | _ j x => exact ⟨j, x, rfl⟩

/-- Two elements of stages have the same class in `π_n X` if and only if their images in some
later stage agree. -/
theorem homotopyGroupOf_eq_iff (n : ℤ) {i j : ℕ} (x : X.Stage n.toNat ((-n).toNat + 2) i)
    (y : X.Stage n.toNat ((-n).toNat + 2) j) :
    X.homotopyGroupOf n i x = X.homotopyGroupOf n j y ↔
      ∃ (l : ℕ) (hi : i ≤ l) (hj : j ≤ l), X.bonding n.toNat ((-n).toNat + 2) i l hi x =
        X.bonding n.toNat ((-n).toNat + 2) j l hj y := by
  constructor
  · intro h
    obtain ⟨l, hi, hj, e⟩ := Quotient.exact h
    exact ⟨l, hi, hj, e⟩
  · rintro ⟨l, hi, hj, e⟩
    rw [← X.homotopyGroupOf_bonding n hi x, ← X.homotopyGroupOf_bonding n hj y, e]

/-- The class of an element of a stage is the class of its suspension in the next stage. -/
theorem homotopyGroupOf_suspension (n : ℤ) (j : ℕ) (x : X.Stage n.toNat ((-n).toNat + 2) j) :
    X.homotopyGroupOf n (j + 1) (X.suspensionHom ((-n).toNat + 2 + j) (n.toNat + 2 + j) x) =
      X.homotopyGroupOf n j x := by
  have h := X.homotopyGroupOf_bonding n (Nat.le_succ j) x
  rwa [X.bonding_succ n.toNat ((-n).toNat + 2) le_rfl x, X.bonding_self] at h

theorem Hom.mapLoop_id (k : ℕ) {m : ℕ} (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    Hom.mapLoop (𝟙 X) k γ = γ :=
  GenLoop.ext _ _ fun _ => rfl

theorem Hom.mapLoop_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) {m : ℕ}
    (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
    Hom.mapLoop (f ≫ g) k γ = g.mapLoop k (f.mapLoop k γ) :=
  GenLoop.ext _ _ fun _ => rfl

/-- The identity map of a spectrum induces the identity on the homotopy groups of its levels. -/
theorem Hom.mapHomotopyGroup_id (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    Hom.mapHomotopyGroup (𝟙 X) k m x = x := by
  induction x using Quotient.inductionOn with
  | _ γ => exact congrArg Quotient.mk' (Hom.mapLoop_id k γ)

/-- The homomorphisms on the homotopy groups of the levels are compatible with composition. -/
theorem Hom.mapHomotopyGroup_comp (f : X ⟶ Y) (g : Y ⟶ Z) (k m : ℕ) [Nonempty (Fin m)]
    (x : HomotopyGroup (Fin m) (X.space k) (X.base k)) :
    Hom.mapHomotopyGroup (f ≫ g) k m x = g.mapHomotopyGroup k m (f.mapHomotopyGroup k m x) := by
  induction x using Quotient.inductionOn with
  | _ γ => exact congrArg Quotient.mk' (Hom.mapLoop_comp f g k γ)

/-- The identity map of a spectrum induces the identity of `π_n`. -/
theorem Hom.homotopyGroupMap_id (n : ℤ) (z : X.homotopyGroup n) :
    Hom.homotopyGroupMap (𝟙 X) n z = z := by
  obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
  rw [Hom.homotopyGroupMap_of, Hom.mapHomotopyGroup_id]

/-- The homomorphisms `π_n X → π_n Y` are compatible with composition. -/
theorem Hom.homotopyGroupMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℤ) (z : X.homotopyGroup n) :
    Hom.homotopyGroupMap (f ≫ g) n z = g.homotopyGroupMap n (f.homotopyGroupMap n z) := by
  obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
  rw [Hom.homotopyGroupMap_of, Hom.homotopyGroupMap_of, Hom.homotopyGroupMap_of,
    Hom.mapHomotopyGroup_comp]

/-- An isomorphism of spectra is a weak equivalence. -/
theorem weakEquivalences_of_isIso (f : X ⟶ Y) [IsIso f] : weakEquivalences f := fun n =>
  Function.bijective_iff_has_inverse.2 ⟨Hom.homotopyGroupMap (inv f) n,
    fun z => by rw [← Hom.homotopyGroupMap_comp, IsIso.hom_inv_id, Hom.homotopyGroupMap_id],
    fun z => by rw [← Hom.homotopyGroupMap_comp, IsIso.inv_hom_id, Hom.homotopyGroupMap_id]⟩

instance : weakEquivalences.{u}.IsMultiplicative where
  id_mem X := weakEquivalences_of_isIso (𝟙 X)
  comp_mem f g hf hg n := by
    have h : ⇑(Hom.homotopyGroupMap (f ≫ g) n) =
        ⇑(Hom.homotopyGroupMap g n) ∘ ⇑(Hom.homotopyGroupMap f n) :=
      funext fun z => Hom.homotopyGroupMap_comp f g n z
    rw [h]
    exact (hg n).comp (hf n)

instance : weakEquivalences.{u}.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg n := by
    have h : ⇑(Hom.homotopyGroupMap (f ≫ g) n) =
        ⇑(Hom.homotopyGroupMap g n) ∘ ⇑(Hom.homotopyGroupMap f n) :=
      funext fun z => Hom.homotopyGroupMap_comp f g n z
    have h2 := hfg n
    rw [h] at h2
    exact (Function.Bijective.of_comp_iff' (hg n) _).1 h2
  of_precomp f g hf hfg n := by
    have h : ⇑(Hom.homotopyGroupMap (f ≫ g) n) =
        ⇑(Hom.homotopyGroupMap g n) ∘ ⇑(Hom.homotopyGroupMap f n) :=
      funext fun z => Hom.homotopyGroupMap_comp f g n z
    have h2 := hfg n
    rw [h] at h2
    exact (Function.Bijective.of_comp_iff _ (hf n)).1 h2

instance : weakEquivalences.{u}.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) =>
    weakEquivalences_of_isIso f

/-- A map of spectra that induces bijections on all homotopy groups `π_m`, `m ≥ 1`, of all
levels is a weak equivalence. -/
theorem weakEquivalences_of_bijective (f : X ⟶ Y)
    (h : ∀ (k m : ℕ) [Nonempty (Fin m)], Function.Bijective (f.mapHomotopyGroup k m)) :
    weakEquivalences f := by
  intro n
  constructor
  · intro z w hzw
    obtain ⟨i, x, rfl⟩ := exists_homotopyGroupOf n z
    obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
    rw [Hom.homotopyGroupMap_of, Hom.homotopyGroupMap_of, homotopyGroupOf_eq_iff] at hzw
    obtain ⟨l, hi, hj, e⟩ := hzw
    rw [← f.mapHomotopyGroup_bonding, ← f.mapHomotopyGroup_bonding] at e
    exact (homotopyGroupOf_eq_iff n x y).2 ⟨l, hi, hj, (h _ _).1 e⟩
  · intro w
    obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
    obtain ⟨x, rfl⟩ := (h _ _).2 y
    exact ⟨X.homotopyGroupOf n j x, rfl⟩

/-- A map of spectra that induces bijections on the homotopy groups `π_m`, `m ≥ 2`, of all levels
from some level `N` on is a weak equivalence. -/
theorem weakEquivalences_of_bijective_of_le (f : X ⟶ Y) (N : ℕ)
    (h : ∀ (k m : ℕ) [Nonempty (Fin m)], N ≤ k → 2 ≤ m →
      Function.Bijective (f.mapHomotopyGroup k m)) :
    weakEquivalences f := by
  intro n
  constructor
  · intro z w hzw
    obtain ⟨i, x, rfl⟩ := exists_homotopyGroupOf n z
    obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
    rw [Hom.homotopyGroupMap_of, Hom.homotopyGroupMap_of, homotopyGroupOf_eq_iff] at hzw
    obtain ⟨l, hi, hj, e⟩ := hzw
    have e' := congrArg (Y.bonding n.toNat ((-n).toNat + 2) l (l + N) (Nat.le_add_right l N)) e
    rw [DirectedSystem.map_map (f := fun _ _ h => Y.bonding n.toNat ((-n).toNat + 2) _ _ h),
      DirectedSystem.map_map (f := fun _ _ h => Y.bonding n.toNat ((-n).toNat + 2) _ _ h),
      ← f.mapHomotopyGroup_bonding, ← f.mapHomotopyGroup_bonding] at e'
    exact (homotopyGroupOf_eq_iff n x y).2 ⟨l + N, hi.trans (Nat.le_add_right l N),
      hj.trans (Nat.le_add_right l N), (h _ _ (by omega) (by omega)).1 e'⟩
  · intro w
    obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
    obtain ⟨x, hx⟩ := (h ((-n).toNat + 2 + (j + N)) (n.toNat + 2 + (j + N)) (by omega)
      (by omega)).2 (Y.bonding n.toNat ((-n).toNat + 2) j (j + N) (Nat.le_add_right j N) y)
    refine ⟨X.homotopyGroupOf n (j + N) x, ?_⟩
    rw [Hom.homotopyGroupMap_of, hx, Y.homotopyGroupOf_bonding]

/-- A map of spectra `f : X → Y` is a weak equivalence as soon as there are maps
`b : π_m (Y_k) → π_{m+1} (X_{k+1})` such that `b ∘ f_*` is the suspension homomorphism of `X` and
`f_* ∘ b` is the suspension homomorphism of `Y`. -/
theorem weakEquivalences_of_interleaving (f : X ⟶ Y)
    (b : ∀ (k m : ℕ) [Nonempty (Fin m)], HomotopyGroup (Fin m) (Y.space k) (Y.base k) →
      HomotopyGroup (Fin (m + 1)) (X.space (k + 1)) (X.base (k + 1)))
    (hba : ∀ (k m : ℕ) [Nonempty (Fin m)] (x : HomotopyGroup (Fin m) (X.space k) (X.base k)),
      b k m (f.mapHomotopyGroup k m x) = X.suspensionHom k m x)
    (hab : ∀ (k m : ℕ) [Nonempty (Fin m)] (y : HomotopyGroup (Fin m) (Y.space k) (Y.base k)),
      f.mapHomotopyGroup (k + 1) (m + 1) (b k m y) = Y.suspensionHom k m y) :
    weakEquivalences f := by
  intro n
  constructor
  · intro z w hzw
    obtain ⟨i, x, rfl⟩ := exists_homotopyGroupOf n z
    obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
    rw [Hom.homotopyGroupMap_of, Hom.homotopyGroupMap_of, homotopyGroupOf_eq_iff] at hzw
    obtain ⟨l, hi, hj, e⟩ := hzw
    rw [← f.mapHomotopyGroup_bonding, ← f.mapHomotopyGroup_bonding] at e
    have e' := congrArg (b ((-n).toNat + 2 + l) (n.toNat + 2 + l)) e
    rw [hba, hba] at e'
    refine (homotopyGroupOf_eq_iff n x y).2 ⟨l + 1, hi.trans (Nat.le_succ l),
      hj.trans (Nat.le_succ l), ?_⟩
    rw [X.bonding_succ _ _ hi, X.bonding_succ _ _ hj]
    exact e'
  · intro w
    obtain ⟨j, y, rfl⟩ := exists_homotopyGroupOf n w
    refine ⟨X.homotopyGroupOf n (j + 1) (b ((-n).toNat + 2 + j) (n.toNat + 2 + j) y), ?_⟩
    rw [Hom.homotopyGroupMap_of]
    rw [← Y.homotopyGroupOf_suspension n j y]
    exact congrArg (Y.homotopyGroupOf n (j + 1)) (hab ((-n).toNat + 2 + j) (n.toNat + 2 + j) y)

end SequentialSpectrum
