import Canon.Lemmas.MainEquivalence.ConstantRank.Fibres
import Canon.Lemmas.MainEquivalence.ConstantRank.JetModule
import Canon.Lemmas.MainEquivalence.ConstantRank.TorsionFree
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Constant rank along a curve

Let `R` be the ring of a smooth affine curve over an algebraically closed field, with a function `t`
and a derivation `δ` such that `δ t = 1`.  Let an exact functor carry the modules over `R` to a
triangulated category, and let `Y` be an object such that the maps from the shifts of `Y` to the
image of `R` are finite over `R`.  If the classes of first-order deformations along derivations act
by zero on the maps from `Y`, then the maps from `Y` to the images of the points have constant rank.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_comp_of_jetSequence`: torsion is divisible.
* `SatakeTheory.MainEquivalence.nonempty_equiv_fun_finrank`: constant rank.
-/

universe v u

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

section Divisible

variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive D]

/-- If the image of `d ≫ v⟦1⟧` kills a map, then so does the composite of the images. -/
theorem comp_map_comp_eq_zero (F : C ⥤ D) [F.CommShift ℤ] {X Q : C} {Z : D} {d : Q ⟶ X⟦(1 : ℤ)⟧}
    {v : X ⟶ Q} {g : Z ⟶ F.obj Q} (h : g ≫ F.map (d ≫ v⟦(1 : ℤ)⟧' ) = 0) :
    g ≫ (F.map d ≫ (F.commShiftIso (1 : ℤ)).hom.app X) ≫ (F.map v)⟦(1 : ℤ)⟧' = 0 := by
  rw [Category.assoc, ← F.commShiftIso_hom_naturality, ← Category.assoc (F.map d), ← F.map_comp,
    ← Category.assoc, h, zero_comp]

variable [Preadditive C] [HasZeroObject C] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
  {k : Type*} {R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]

/-- **Divisible torsion.**  Let `R` carry a function `t` and a derivation `δ` with `δ t = 1`, and
let `Φ` embed the modules over `R` into a triangulated category.  If the maps from the shifts of `Y`
to the images of the quotients of `R` are killed by the classes of the deformations of these
quotients along derivations, then the maps from `Y` to the image of `R` that a power of `t` kills
are divisible by `t`. -/
theorem exists_eq_comp_of_jetSequence {t : R} (ht : t ∈ nonZeroDivisors R)
    {δ : Derivation k R R} (hδ : δ t = 1) (Φ : ModuleCat.{u} R ⥤ C)
    (h₀ : ∀ (M : ModuleCat.{u} R) (f : (Φ.obj (ModuleCat.of R R))⟦(1 : ℤ)⟧ ⟶ Φ.obj M), f = 0)
    (hΦ : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      ∃ d, Triangle.mk (Φ.map S.f) (Φ.map S.g) d ∈ distTriang C)
    (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] {Y : D}
    (h : ∀ (δ : Derivation k R R) (I : Ideal R) (e), Triangle.mk (Φ.map (jetSequence δ I).f)
      (Φ.map (jetSequence δ I).g) e ∈ distTriang C →
      ∀ (i : ℤ) (g : Y⟦i⟧ ⟶ F.obj (Φ.obj (ModuleCat.of R (R ⧸ I)))), g ≫ F.map e = 0)
    (i : ℤ) (a : ℕ) (x : Y⟦i⟧ ⟶ F.obj (Φ.obj (ModuleCat.of R R)))
    (hx : x ≫ F.map (Φ.map (ModuleCat.ofHom (LinearMap.mulLeft R (t ^ a)))) = 0) :
    ∃ z : Y⟦i⟧ ⟶ F.obj (Φ.obj (ModuleCat.of R R)),
      x = z ≫ F.map (Φ.map (ModuleCat.ofHom (LinearMap.mulLeft R t))) := by
  let ρ : R →* End (F.obj (Φ.obj (ModuleCat.of R R))) :=
    { toFun r := F.map (Φ.map (ModuleCat.ofHom (LinearMap.mulLeft R r)))
      map_one' := by
        rw [LinearMap.mulLeft_one]
        exact (congrArg F.map (Φ.map_id _)).trans (F.map_id _)
      map_mul' r s := by
        rw [LinearMap.mulLeft_mul, ModuleCat.ofHom_comp, Φ.map_comp, F.map_comp]
        rfl }
  have hδ' (a : ℕ) : (((a + 1 : ℕ) : k)⁻¹ • δ) (t ^ (a + 1)) = t ^ a := by
    rw [Derivation.smul_apply, Derivation.leibniz_pow, hδ, Nat.add_sub_cancel, smul_eq_mul, mul_one,
      ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ (Nat.cast_ne_zero.mpr a.succ_ne_zero)]
  choose d hd using fun a : ℕ ↦ hΦ _ (shortExact_mulLeft_mkQ (pow_mem ht (a + 1)))
  refine exists_eq_comp_of_comp_pow_eq_zero (ρ t)
    (q := fun a ↦ F.map (Φ.map (ModuleCat.ofHom (Ideal.span {t ^ (a + 1)}).mkQ)))
    (d := fun a ↦ F.map (d a) ≫ (F.commShiftIso (1 : ℤ)).hom.app _)
    (fun a ↦ ?_) (fun a g ↦ ?_) a x ?_
  · rw [← map_pow]
    exact F.map_distinguished _ (hd a)
  · obtain ⟨e, he⟩ := hΦ _ (shortExact_jetSequence
      (((a + 1 : ℕ) : k)⁻¹ • δ) (Ideal.span {t ^ (a + 1)}))
    have h₁ : g ≫ F.map e = 0 := (cancel_epi ((shiftFunctorAdd D i 1).hom.app Y)).mp
      ((Category.assoc _ _ _).symm.trans ((h _ _ e he (i + 1) _).trans comp_zero.symm))
    rw [connecting_jetSequence _ Φ h₀ (hd a) he, hδ'] at h₁
    rw [← map_pow]
    convert! comp_map_comp_eq_zero F h₁ using 4
    exact (F.map_comp _ _).symm.trans (congrArg F.map (Φ.map_comp _ _).symm)
  · rw [← map_pow]
    exact hx

end Divisible

section Rank

variable {K : Type*} {R : Type u} [Field K] [IsAlgClosed K] [CommRing R] [Algebra K R]
  [Algebra.FiniteType K R]

variable {C D : Type*} [Category* C] [Category.{v} D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [Preadditive D] [HasZeroObject C] [HasZeroObject D] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]

/-- **Constant rank along a curve.**  Let `R` be the ring of a smooth affine curve over `K` with a
derivation `δ` and a function `t` with `δ t = 1`, and let `F` carry the modules over `R` to a
triangulated category.  If the classes of the deformations along derivations act by zero on the maps
from the shifts of `Y`, and the maps from `Y⟦i⟧` to the image of `R` are finite over `R` for each
`i`, then their rank is that of the maps from `Y⟦i⟧` to the image of each point. -/
theorem nonempty_equiv_fun_finrank [CharZero K] [IsDedekindDomain R] {t : R}
    {δ : Derivation K R R} (hδ : δ t = 1) (Φ : ModuleCat.{u} R ⥤ C) [Φ.Additive]
    (h₀ : ∀ (M : ModuleCat.{u} R) (f : (Φ.obj (ModuleCat.of R R))⟦(1 : ℤ)⟧ ⟶ Φ.obj M), f = 0)
    (hΦ : ∀ S : ShortComplex (ModuleCat.{u} R), S.ShortExact →
      ∃ d, Triangle.mk (Φ.map S.f) (Φ.map S.g) d ∈ distTriang C)
    (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] [F.IsTriangulated] {Y : D}
    (h : ∀ (δ : Derivation K R R) (I : Ideal R) (e), Triangle.mk (Φ.map (jetSequence δ I).f)
      (Φ.map (jetSequence δ I).g) e ∈ distTriang C →
      ∀ (i : ℤ) (g : Y⟦i⟧ ⟶ F.obj (Φ.obj (ModuleCat.of R (R ⧸ I)))), g ≫ F.map e = 0)
    (hfin : ∀ i : ℤ, Module.Finite R ((homFunctor R (Φ ⋙ F) (Y⟦i⟧)).obj (ModuleCat.of R R)))
    (i : ℤ) (m : Ideal R) [m.IsMaximal] :
    Nonempty ((homFunctor R (Φ ⋙ F) (Y⟦i⟧)).obj (ModuleCat.of R (R ⧸ m)) ≃ₗ[R]
      (Fin (Module.finrank R ((homFunctor R (Φ ⋙ F) (Y⟦i⟧)).obj (ModuleCat.of R R))) → R ⧸ m)) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing K R
  have h₁ (c : K) : t - algebraMap K R c ≠ 0 := fun h₂ ↦ by
    have h₃ := congrArg δ h₂
    rw [map_sub, hδ, δ.map_algebraMap, sub_zero, map_zero] at h₃
    exact one_ne_zero h₃
  have h₂ (j : ℤ) : Module.IsTorsionFree R
      ((homFunctor R (Φ ⋙ F) (Y⟦j⟧)).obj (ModuleCat.of R R)) :=
    isTorsionFree_of_sub_smul (K := K) (t := t) fun c x hx ↦ eq_zero_of_divisible
      (exists_eq_comp_of_jetSequence (mem_nonZeroDivisors_of_ne_zero (h₁ c))
        (by rw [map_sub, hδ, δ.map_algebraMap, sub_zero]) Φ h₀ hΦ F h j) hx
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem (K := K) t m
  obtain ⟨e₁⟩ := nonempty_fibre_equiv (Φ ⋙ F) Y (fun S hS ↦ by
    obtain ⟨d, hd⟩ := hΦ S hS
    exact ⟨_, F.map_distinguished _ hd⟩) j (I := m) (by
      rintro rfl
      exact h₁ c hc)
  obtain ⟨e₂⟩ := nonempty_equiv_fun (N := (homFunctor R (Φ ⋙ F) (Y⟦j + 1⟧)).obj (ModuleCat.of R R))
    m
  exact ⟨e₁.symm ≪≫ₗ e₂⟩

end Rank

end SatakeTheory.MainEquivalence
