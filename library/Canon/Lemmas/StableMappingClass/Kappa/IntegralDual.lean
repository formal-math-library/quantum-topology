/-
Surjectivity on integral homology gives injectivity on rational cohomology.
-/
import Canon.Lemmas.StableMappingClass.Closing.Rows
import Canon.Lemmas.StableMappingClass.FibreIntegral.Basic
import Canon.Lemmas.StableMappingClass.Kappa.FiniteIndex
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Rational cohomology against integral homology

A rational cocycle that vanishes on the integral cycles is a coboundary, as `ℚ` is divisible.  So a
homomorphism of groups that is onto in integral homology of a degree is injective in rational
cohomology of that degree.

## Main results

* `StableMappingClass.exists_eq_d_of_forall_cycle`: the cocycles vanishing on cycles.
* `StableMappingClass.injective_map_of_surjective_trivialMap`: the injectivity.
-/

open Finsupp groupCohomology CategoryTheory

noncomputable section

namespace StableMappingClass

open Closing

variable {G L : Type} [Group G] [Group L]

/-- The value of a rational cochain on integral chains. -/
def intEval {n : ℕ} (a : (Fin n → G) → ℚ) : TrivDeg G n →ₗ[ℤ] ℚ :=
  linearCombination ℤ a

omit [Group G] in
/-- The value on a generator. -/
@[simp]
theorem intEval_single {n : ℕ} (a : (Fin n → G) → ℚ) (t : Fin n → G) (r : ℤ) :
    intEval a (single t r) = r * a t := by
  simp [intEval]

/-- The value of a coboundary is the value on the boundary. -/
theorem intEval_d {n : ℕ} (b : (Fin n → G) → ℚ) (v : TrivDeg G (n + 1)) :
    intEval (inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) n b) v =
      intEval b (bdry (trivCx G) n v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single t r =>
    rw [bdry_triv_single, intEval_single, inhomogeneousCochains.d_hom_apply]
    simp only [map_add, map_sum, map_zsmul, intEval_single]
    simp [mul_add, Finset.mul_sum, zsmul_eq_mul, mul_left_comm]

/-- **A cochain vanishing on the cycles is a coboundary**, as `ℚ` is injective over `ℤ`. -/
theorem exists_eq_d_of_forall_cycle {n : ℕ} (a : (Fin (n + 1) → G) → ℚ)
    (h : ∀ v, bdry (trivCx G) n v = 0 → intEval a v = 0) :
    ∃ b, inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) n b = a := by
  let T : TrivDeg G (n + 1) →ₗ[ℤ] TrivDeg G n := (bdry (trivCx G) n).toIntLinearMap
  let L₀ : LinearMap.range T →ₗ[ℤ] ℚ :=
    (Submodule.liftQ _ (intEval a) (fun v hv => h v hv : LinearMap.ker T ≤ _)) ∘ₗ
      T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℚ).extension_property (LinearMap.range T).subtype
    (Submodule.subtype_injective _) L₀
  have key : ∀ v, φ (T v) = intEval a v := fun v => by
    refine (LinearMap.congr_fun hφ ⟨T v, LinearMap.mem_range_self T v⟩).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  refine ⟨fun s => φ (single s 1), funext fun t => ?_⟩
  have hb : ∀ u : TrivDeg G n, intEval (fun s => φ (single s 1)) u = φ u := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single s r => rw [intEval_single, ← smul_single_one s r, map_zsmul, zsmul_eq_mul]
  have h1 := intEval_d (fun s => φ (single s 1)) (single t 1)
  rw [hb, show bdry (trivCx G) n (single t 1) = T (single t 1) from rfl, key, intEval_single,
    intEval_single] at h1
  simpa using h1

omit [Group G] [Group L] in
/-- The value of a pulled back cochain. -/
theorem intEval_comp (f : L → G) {n : ℕ} (a : (Fin n → G) → ℚ) (v : TrivDeg L n) :
    intEval (fun x => a (f ∘ x)) v = intEval a (mapDomain (f ∘ ·) v) := by
  rw [intEval, intEval, linearCombination_mapDomain]
  rfl

/-- **Onto in integral homology, injective in rational cohomology.** -/
theorem injective_map_of_surjective_trivialMap (f : L →* G) {m : ℕ}
    (h : Function.Surjective (GroupStability.trivialMap f m)) :
    Function.Injective
      (groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  induction x using groupCohomology_induction_on with
  | h z =>
  rw [show groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m
      (π (Rep.trivial ℚ G ℚ) m z) =
        π (Rep.trivial ℚ L ℚ) m
          (cocyclesMap (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m z) from
    ConcreteCategory.congr_hom (π_map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m)
      z] at hx
  cases m with
  | zero =>
    rw [TrivialCup.π_eq_zero_iff] at hx
    obtain ⟨c, hc⟩ := hx
    have hi : iCocycles (Rep.trivial ℚ L ℚ) 0
        (cocyclesMap (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) 0 z) = 0 := by
      rw [← hc]
      refine (ConcreteCategory.congr_hom
        ((inhomogeneousCochains (Rep.trivial ℚ L ℚ)).toCycles_i _ 0) c).trans ?_
      rw [HomologicalComplex.shape _ _ 0 (by simp)]
      rfl
    have hz : iCocycles (Rep.trivial ℚ G ℚ) 0 z = 0 := funext fun t => by
      rw [Subsingleton.elim t (f ∘ Fin.elim0)]
      exact (iCocycles_restrict f z Fin.elim0).symm.trans (congrFun hi Fin.elim0)
    rw [show z = 0 from (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
      (hz.trans (map_zero _).symm), map_zero]
  | succ n =>
    set z' := cocyclesMap (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) (n + 1) z
    obtain ⟨b, hb⟩ := exists_eq_add_d (f := z') (f' := 0) (hx.trans (map_zero _).symm)
    rw [map_zero, zero_add] at hb
    have hcoc : inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) (n + 1)
        (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) z) = 0 := by
      rw [← inhomogeneousCochains.d_def]
      exact ConcreteCategory.congr_hom
        ((inhomogeneousCochains (Rep.trivial ℚ G ℚ)).iCycles_d (n + 1) (n + 2)) z
    have hval : ∀ v, bdry (trivCx G) n v = 0 →
        intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) z) v = 0 := fun v hv => by
      obtain ⟨u, hu, w, hw⟩ := exists_isBdry_sub_of_surjective h ((isCyc_succ_iff v).2 hv)
      rw [sub_eq_iff_eq_add.1 hw.symm, map_add, ← intEval_d, hcoc]
      have hu' : intEval (iCocycles (Rep.trivial ℚ G ℚ) (n + 1) z) (trivDegMap f (n + 1) u) =
          intEval (iCocycles (Rep.trivial ℚ L ℚ) (n + 1) z') u := by
        rw [show iCocycles (Rep.trivial ℚ L ℚ) (n + 1) z' =
          fun x => iCocycles (Rep.trivial ℚ G ℚ) (n + 1) z (f ∘ x) from
            funext fun x => iCocycles_restrict f z x, intEval_comp]
        clear hu hw
        induction u using Finsupp.induction_linear with
        | zero => simp
        | add p q hp hq => simp only [map_add, mapDomain_add, hp, hq]
        | single t r => simp [trivDegMap, chainMapDeg_single]
      rw [hu', hb, intEval_d, (isCyc_succ_iff u).1 hu, map_zero, add_zero]
      simp [intEval]
    obtain ⟨c, hc⟩ := exists_eq_d_of_forall_cycle _ hval
    rw [← map_zero (π (Rep.trivial ℚ G ℚ) (n + 1)).hom]
    exact π_eq_of_sub_eq_d c (by rw [map_zero, sub_zero, hc])

end StableMappingClass
