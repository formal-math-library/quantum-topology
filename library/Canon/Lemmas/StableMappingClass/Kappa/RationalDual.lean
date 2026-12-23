/-
Injectivity on integral homology gives surjectivity on rational cohomology.
-/
import Canon.Lemmas.StableMappingClass.Kappa.IntegralDual

/-!
# Rational cohomology of a homomorphism bijective on integral homology

As `ℚ` is divisible, a functional on the cycles of a group that vanishes on the boundaries extends
along a homomorphism injective on integral homology.  So such a homomorphism is onto in rational
cohomology, and one bijective on integral homology is bijective there.

## Main results

* `StableMappingClass.surjective_map_of_injective_trivialMap`: the surjectivity.
* `StableMappingClass.bijective_map_of_bijective_trivialMap`: the bijectivity.
-/

open Finsupp groupCohomology CategoryTheory

noncomputable section

namespace StableMappingClass

open Closing GroupStability

variable {G L : Type} [Group G] [Group L]

/-- **Into in integral homology, onto in rational cohomology.** -/
theorem surjective_map_of_injective_trivialMap (f : L →* G) {m : ℕ}
    (h : Function.Injective (trivialMap f m)) :
    Function.Surjective
      (groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m) := by
  intro x
  induction x using groupCohomology_induction_on with
  | h z' =>
  have hπ : ∀ z, groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m
      (π (Rep.trivial ℚ G ℚ) m z) = π (Rep.trivial ℚ L ℚ) m
        (cocyclesMap (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m z) :=
    fun z => ConcreteCategory.congr_hom
      (π_map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m) z
  cases m with
  | zero =>
    let r := iCocycles (Rep.trivial ℚ L ℚ) 0 z' ![]
    refine ⟨π _ 0 (cocyclesMk (A := Rep.trivial ℚ G ℚ) (fun _ => r) (TrivialCup.d_const ℚ G r)),
      (hπ _).trans (congrArg _ ?_)⟩
    apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
    funext t
    refine (iCocycles_restrict f _ t).trans ((congrFun (iCocycles_mk _ _) (f ∘ t)).trans ?_)
    change r = _
    rw [Subsingleton.elim t ![]]
  | succ n =>
  set a' := iCocycles (Rep.trivial ℚ L ℚ) (n + 1) z'
  have hd' : inhomogeneousCochains.d (Rep.trivial ℚ L ℚ) (n + 1) a' = 0 := by
    rw [← inhomogeneousCochains.d_def]
    exact ConcreteCategory.congr_hom
      ((inhomogeneousCochains (Rep.trivial ℚ L ℚ)).iCycles_d (n + 1) (n + 2)) z'
  let Z : Submodule ℤ (TrivDeg L (n + 1)) := LinearMap.ker (bdry (trivCx L) n).toIntLinearMap
  let Λ : Z × TrivDeg G (n + 2) →ₗ[ℤ] TrivDeg G (n + 1) :=
    ((trivDegMap f (n + 1)).toIntLinearMap ∘ₗ Z.subtype).coprod
      (bdry (trivCx G) (n + 1)).toIntLinearMap
  let F : Z × TrivDeg G (n + 2) →ₗ[ℤ] ℚ := (intEval a' ∘ₗ Z.subtype) ∘ₗ LinearMap.fst ℤ _ _
  have hker : LinearMap.ker Λ ≤ LinearMap.ker F := fun p hp => by
    obtain ⟨⟨u, hu⟩, w⟩ := p
    have hp' : trivDegMap f (n + 1) u + bdry (trivCx G) (n + 1) w = 0 := hp
    obtain ⟨v, hv⟩ := isBdry_of_injective h ((isCyc_succ_iff u).2 hu)
      ⟨-w, by rw [map_neg, neg_eq_of_add_eq_zero_left hp']⟩
    change intEval a' u = 0
    rw [← hv, ← intEval_d, hd']
    simp [intEval]
  let L₀ : LinearMap.range Λ →ₗ[ℤ] ℚ :=
    (Submodule.liftQ _ F hker) ∘ₗ Λ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℚ).extension_property (LinearMap.range Λ).subtype
    (Submodule.subtype_injective _) L₀
  have key : ∀ p, φ (Λ p) = F p := fun p => by
    refine (LinearMap.congr_fun hφ ⟨Λ p, LinearMap.mem_range_self Λ p⟩).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  let a : (Fin (n + 1) → G) → ℚ := fun t => φ (single t 1)
  have ha : ∀ v, intEval a v = φ v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single s r => rw [intEval_single, ← smul_single_one s r, map_zsmul, zsmul_eq_mul]
  have hd : inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) (n + 1) a = 0 := funext fun t => by
    have h1 := intEval_d a (single t 1)
    rw [intEval_single, Int.cast_one, one_mul, ha] at h1
    refine h1.trans ?_
    have h2 := key (0, single t 1)
    exact (by simpa [Λ, F] using h2 : φ _ = 0)
  let z := cocyclesMk (A := Rep.trivial ℚ G ℚ) a hd
  refine ⟨π _ (n + 1) z, (hπ z).trans ?_⟩
  suffices hv : ∀ v, bdry (trivCx L) n v = 0 → intEval (iCocycles (Rep.trivial ℚ L ℚ) (n + 1)
      (cocyclesMap (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) (n + 1) z) - a') v =
      0 by
    obtain ⟨b, hb⟩ := exists_eq_d_of_forall_cycle _ hv
    exact π_eq_of_sub_eq_d b hb.symm
  intro v hv
  have hsub : ∀ (p q : (Fin (n + 1) → L) → ℚ) u,
      intEval (p - q) u = intEval p u - intEval q u := fun p q u => by
    simp [intEval, Finsupp.linearCombination_apply, Finsupp.sum_sub, smul_sub]
  rw [hsub, show iCocycles (Rep.trivial ℚ L ℚ) (n + 1)
      (cocyclesMap (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) (n + 1) z) =
    fun x => a (f ∘ x) from funext fun x =>
      (iCocycles_restrict f z x).trans
          (congrFun (iCocycles_mk (A := Rep.trivial ℚ G ℚ) a hd) (f ∘ x)),
    intEval_comp, ha, sub_eq_zero]
  have h2 := key (⟨v, hv⟩, 0)
  refine Eq.trans ?_ (h2.trans rfl)
  refine congrArg φ ?_
  simp only [Λ, LinearMap.coprod_apply, map_zero, add_zero]
  change mapDomain (f ∘ ·) v = trivDegMap f (n + 1) v
  clear hv h2
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, mapDomain_add, hp, hq]
  | single t r => simp [trivDegMap, chainMapDeg_single]

/-- **Bijective in integral homology, bijective in rational cohomology.** -/
theorem bijective_map_of_bijective_trivialMap (f : L →* G) {m : ℕ}
    (h : Function.Bijective (trivialMap f m)) :
    Function.Bijective
      (groupCohomology.map (A := Rep.trivial ℚ G ℚ) (B := Rep.trivial ℚ L ℚ) f (𝟙 _) m) :=
  ⟨injective_map_of_surjective_trivialMap f h.2, surjective_map_of_injective_trivialMap f h.1⟩

end StableMappingClass
