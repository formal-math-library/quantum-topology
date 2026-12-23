import Canon.Lemmas.Checks.CompactGroupComplexification
import Canon.Lie.Complexification
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for representative functions and complexifications

The complexification of the circle is the multiplicative group, with Laurent polynomials for its
functions; the trivial group is no complexification of the circle. On any group the representative
functions are the continuous matrix coefficients of finite-dimensional representations, such as the
powers of two on the integers; a Dirac function on the integers and a non-constant function on an
indiscrete group are not representative.  Every compact Lie group has a complexification, unique up
to a unique isomorphism over the group, and its algebra is of finite type.
-/

noncomputable section

open MeasureTheory

namespace ComplexificationSanity

/-- The functions on the multiplicative group. -/
abbrev Laurent : Type := AddMonoidAlgebra ℂ ℤ

/-- The characters `z ↦ z ^ n` of the circle. -/
def character (n : ℤ) : Circle →* ℂ where
  toFun z := (z : ℂ) ^ n
  map_one' := by simp
  map_mul' z w := by simp [mul_zpow]

/-- Evaluation of Laurent polynomials on the circle. -/
def eval (z : Circle) : Laurent →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ
    { toFun := fun n => (z : ℂ) ^ Multiplicative.toAdd n
      map_one' := by simp
      map_mul' := fun a b => by simp [zpow_add₀ (Circle.coe_ne_zero z)] }

@[simp] theorem eval_single (z : Circle) (n : ℤ) (c : ℂ) :
    eval z (AddMonoidAlgebra.single n c) = c * (z : ℂ) ^ n := by
  rw [eval, AddMonoidAlgebra.lift_single]
  rfl

/-- The inclusion of the circle in the multiplicative group. -/
def toPoints : Circle →* WithConv (Laurent →ₐ[ℂ] ℂ) where
  toFun z := WithConv.toConv (eval z)
  map_one' := by
    refine WithConv.ofConv_injective (AlgHom.ext fun p => ?_)
    show eval 1 p = _
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c => simp [AlgHom.convOne_apply, -LaurentPolynomial.single_eq_C_mul_T]
  map_mul' z w := by
    refine WithConv.ofConv_injective (AlgHom.ext fun p => ?_)
    show eval (z * w) p = _
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | single n c =>
      simp [AlgHom.convMul_apply, AddMonoidAlgebra.comul_single, mul_zpow, mul_left_comm,
        -LaurentPolynomial.single_eq_C_mul_T]

theorem toPoints_apply (p : Laurent) (z : Circle) :
    (toPoints z).ofConv p = p.coeff.sum fun n c => c * character n z := by
  show eval z p = _
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index'] <;> simp [add_mul]
  | single n c =>
    rw [eval_single, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
    rfl

theorem character_injective : Function.Injective character := fun m n h => by
  by_contra hmn
  have h1 : ∀ t : ℝ, (Circle.exp t : ℂ) ^ m = (Circle.exp t : ℂ) ^ n := fun t =>
    congrArg (fun χ : Circle →* ℂ => χ (Circle.exp t)) h
  have hd : ((m - n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmn
  have h2 := h1 (Real.pi / ((m - n : ℤ) : ℝ))
  have h3 : (Circle.exp (Real.pi / ((m - n : ℤ) : ℝ)) : ℂ) ^ (m - n) = 1 := by
    rw [zpow_sub₀ (Circle.coe_ne_zero _), h2, div_self (zpow_ne_zero _ (Circle.coe_ne_zero _))]
  rw [Circle.coe_exp, ← Complex.exp_int_mul,
    show ((m - n : ℤ) : ℂ) * (((Real.pi / ((m - n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) =
      (Real.pi : ℂ) * Complex.I by
        have hd' : ((m - n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hmn
        push_cast at hd' ⊢
        field_simp, Complex.exp_pi_mul_I] at h3
  norm_num at h3

theorem linearIndependent_character :
    LinearIndependent ℂ fun n : ℤ => (character n : Circle → ℂ) :=
  (linearIndependent_monoidHom Circle ℂ).comp character character_injective

theorem toPoints_injective : Function.Injective fun (p : Laurent) z => (toPoints z).ofConv p := by
  intro p q h
  have e : ∀ r : Laurent, (fun z => (toPoints z).ofConv r) =
      Finsupp.linearCombination ℂ (fun n : ℤ => (character n : Circle → ℂ)) r.coeff := fun r => by
    funext z
    rw [toPoints_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum, Finset.sum_apply]
  exact AddMonoidAlgebra.coeff_inj.mp
    (linearIndependent_character ((e p).symm.trans (h.trans (e q))))

/-- Laurent polynomials are representative functions on the circle. -/
theorem isRepresentativeFunction_eval (p : Laurent) :
    IsRepresentativeFunction fun z => (toPoints z).ofConv p := by
  simp only [toPoints_apply]
  refine ⟨continuous_finsetSum _ fun n _ => continuous_const.mul
    (continuous_subtype_val.zpow₀ n fun z => Or.inl (Circle.coe_ne_zero z)), ?_⟩
  have : FiniteDimensional ℂ
      (Submodule.span ℂ ((fun n : ℤ => (character n : Circle → ℂ)) '' p.coeff.support)) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (p.coeff.support.finite_toSet.image _))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ
    ((fun n : ℤ => (character n : Circle → ℂ)) '' p.coeff.support)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨t, rfl⟩
  have he : (fun x => p.coeff.sum fun n c => c * character n (x * t)) =
      ∑ n ∈ p.coeff.support, (p.coeff n * character n t) • (character n : Circle → ℂ) := by
    funext x
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  show (fun x => p.coeff.sum fun n c => c * character n (x * t)) ∈ _
  rw [he]
  exact Submodule.sum_mem _ fun n hn =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)

/-- A continuous function on the circle read on `ℝ / ℤ`. -/
def periodic (f : Circle → ℂ) (hf : Continuous f) : C(AddCircle (1 : ℝ), ℂ) :=
  ⟨fun x => f (AddCircle.toCircle x), hf.comp AddCircle.continuous_toCircle⟩

/-- Every representative function on the circle is a Laurent polynomial. -/
theorem exists_eval_eq {f : Circle → ℂ} (hf : IsRepresentativeFunction f) :
    ∃ p : Laurent, (fun z => (toPoints z).ofConv p) = f := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  let T : AddCircle (1 : ℝ) → Circle → ℂ := fun t x => f (x * AddCircle.toCircle t)
  let W := Submodule.span ℂ (Set.range fun g : Circle => fun x : Circle => f (x * g))
  have : FiniteDimensional ℂ W := hf.2
  have hW : ∀ w ∈ W, Continuous w := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨g, rfl⟩ := hw; exact hf.1.comp (continuous_id.mul continuous_const)
    | zero => exact continuous_const
    | add u v _ _ hu hv => exact hu.add hv
    | smul c u _ hu => exact hu.const_smul c
  have hint : ∀ (w : W) (n : ℤ), Integrable
      (fun x : AddCircle (1 : ℝ) => fourier (-n) x • w.1 (AddCircle.toCircle x))
      AddCircle.haarAddCircle := fun w n =>
    (((fourier (-n)).continuous).smul ((hW w.1 w.2).comp AddCircle.continuous_toCircle)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let coeff (n : ℤ) : W →ₗ[ℂ] ℂ :=
    { toFun := fun w => fourierCoeff (fun x : AddCircle (1 : ℝ) => w.1 (AddCircle.toCircle x)) n
      map_add' := fun v w => by
        simp only [fourierCoeff, Submodule.coe_add, Pi.add_apply, smul_add]
        exact integral_add (hint v n) (hint w n)
      map_smul' := fun c w => by
        simp only [fourierCoeff, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun x => smul_comm _ _ _) }
  let F := periodic f hf.1
  have hT : ∀ (n : ℤ) (t : AddCircle (1 : ℝ)),
      coeff n ⟨T t, Submodule.subset_span ⟨AddCircle.toCircle t, rfl⟩⟩ =
        fourierCoeff F n * character n (AddCircle.toCircle t) := by
    intro n t
    show ∫ x, fourier (-n) x • f (AddCircle.toCircle x * AddCircle.toCircle t)
      ∂AddCircle.haarAddCircle = (∫ x, fourier (-n) x • F x ∂AddCircle.haarAddCircle) * _
    rw [← integral_mul_const, ← integral_add_right_eq_self (fun x => fourier (-n) x • F x *
      character n (AddCircle.toCircle t)) t]
    refine integral_congr_ae (.of_forall fun x => ?_)
    show fourier (-n) x • f (AddCircle.toCircle x * AddCircle.toCircle t) =
      fourier (-n) (x + t) • f (AddCircle.toCircle (x + t)) * _
    simp only [fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul, smul_eq_mul,
      AddCircle.toCircle_zsmul, character, MonoidHom.coe_mk, OneHom.coe_mk, zpow_neg]
    push_cast
    field_simp [Circle.coe_ne_zero]
  let s : Set ℤ := {n | fourierCoeff F n ≠ 0}
  have hli : LinearIndependent ℂ fun n : s => coeff n.1 := by
    rw [linearIndependent_iff']
    intro u a ha i hi
    have key : ∑ n ∈ u, (a n * fourierCoeff F n.1) • (character n.1 : Circle → ℂ) = 0 := by
      funext z
      obtain ⟨t, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective z
      have h := LinearMap.congr_fun ha ⟨T t, Submodule.subset_span ⟨AddCircle.toCircle t, rfl⟩⟩
      simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, hT, smul_eq_mul,
        LinearMap.zero_apply] at h
      simpa [mul_assoc, AddCircle.homeomorphCircle_apply] using h
    exact (mul_eq_zero.mp ((linearIndependent_iff'.mp
      (linearIndependent_character.comp _ Subtype.val_injective) u _ key) i hi)).resolve_right i.2
  have : Finite s := hli.finite
  have hs : s.Finite := Set.toFinite s
  refine ⟨∑ n ∈ hs.toFinset, AddMonoidAlgebra.single n (fourierCoeff F n), funext fun z => ?_⟩
  obtain ⟨t, rfl⟩ := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).surjective z
  have h0 : ∀ n ∉ hs.toFinset, fourierCoeff F n = 0 := fun n hn => by simpa [s] using hn
  have h1 := has_pointwise_sum_fourier_series_of_summable (f := F) (summable_of_ne_finset_zero h0) t
  have h2 := h1.unique (hasSum_sum_of_ne_finset_zero (s := hs.toFinset)
    fun n hn => by simp [h0 n hn])
  show eval _ _ = _
  rw [map_sum]
  refine Eq.trans ?_ (h2.symm.trans (congrArg f (AddCircle.homeomorphCircle_apply
    (one_ne_zero (α := ℝ)) t).symm))
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_single, fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, smul_eq_mul,
    AddCircle.homeomorphCircle_apply]

/-- The multiplicative group is the complexification of the circle. -/
theorem isComplexification_circle : HopfAlgebra.IsComplexification toPoints :=
  ⟨toPoints_injective, Set.eq_of_subset_of_subset
    (Set.range_subset_iff.mpr isRepresentativeFunction_eval) fun _ hf => exists_eval_eq hf⟩

/-- The trivial group is no complexification of the circle. -/
theorem not_isComplexification_trivial :
    ¬ HopfAlgebra.IsComplexification (1 : Circle →* WithConv (ℂ →ₐ[ℂ] ℂ)) := fun h => by
  obtain ⟨c, hc⟩ := h.range_eq.symm ▸ (show (fun z : Circle => (toPoints z).ofConv
    (AddMonoidAlgebra.single (1 : ℤ) 1)) ∈ {f | IsRepresentativeFunction f} from
      isRepresentativeFunction_eval _)
  have h1 := congrFun hc (Circle.exp Real.pi)
  have h2 := congrFun hc 1
  replace h1 : (1 : WithConv (ℂ →ₐ[ℂ] ℂ)).ofConv c =
    eval (Circle.exp Real.pi) (AddMonoidAlgebra.single 1 1) := h1
  replace h2 : (1 : WithConv (ℂ →ₐ[ℂ] ℂ)).ofConv c = eval 1 (AddMonoidAlgebra.single 1 1) := h2
  rw [eval_single, h2, eval_single, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h1
  norm_num at h1

/-- The multiplicative group is no complexification of the trivial group. -/
theorem not_isComplexification_point :
    ¬ HopfAlgebra.IsComplexification (1 : PUnit.{1} →* WithConv (Laurent →ₐ[ℂ] ℂ)) := fun h => by
  have h1 := congrArg (fun p : Laurent => p.coeff (1 : ℤ)) (h.injective
    (show (fun g => ((1 : PUnit.{1} →* WithConv (Laurent →ₐ[ℂ] ℂ)) g).ofConv
        (AddMonoidAlgebra.single (1 : ℤ) 1)) = fun g =>
      ((1 : PUnit.{1} →* WithConv (Laurent →ₐ[ℂ] ℂ)) g).ofConv (AddMonoidAlgebra.single 0 1) from
      funext fun g => by simp [AlgHom.convOne_apply,
        -LaurentPolynomial.single_eq_C_mul_T]))
  simp [-LaurentPolynomial.single_eq_C_mul_T] at h1

/-- Between two complexifications of a group there is exactly one isomorphism over the group. -/
theorem existsUnique_bialgEquiv {G H K : Type*} [Group G] [TopologicalSpace G] [CommRing H]
    [HopfAlgebra ℂ H] [CommRing K] [HopfAlgebra ℂ K] {ι : G →* WithConv (H →ₐ[ℂ] ℂ)}
    {κ : G →* WithConv (K →ₐ[ℂ] ℂ)} (hι : HopfAlgebra.IsComplexification ι)
    (hκ : HopfAlgebra.IsComplexification κ) :
    ∃! e : H ≃ₐc[ℂ] K, ∀ f g, (κ g).ofConv (e f) = (ι g).ofConv f :=
  Checks.Complexification.existsUnique_bialgEquiv hι hκ

/-- A compact Lie group has a complexification, and the algebra of every one is of finite type. -/
theorem exists_isComplexification_and_finiteType {G : Type*} [Group G] [TopologicalSpace G]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E G]
    [LieGroup (modelWithCornersSelf ℝ E) (⊤ : ℕ∞) G] [CompactSpace G] [T2Space G] :
    (∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A) (ι : G →* WithConv (A →ₐ[ℂ] ℂ)),
      HopfAlgebra.IsComplexification ι) ∧
    ∀ {H : Type*} [CommRing H] [HopfAlgebra ℂ H] {ι : G →* WithConv (H →ₐ[ℂ] ℂ)},
      HopfAlgebra.IsComplexification ι → Algebra.FiniteType ℂ H :=
  ⟨let ⟨A, i, j, _, ι, h⟩ := Checks.Complexification.exists_isComplexification G E; ⟨A, i, j, ι, h⟩,
    fun h => Checks.Complexification.finiteType E h⟩

/-- The representative functions are the continuous matrix coefficients of finite-dimensional
representations. -/
theorem isRepresentativeFunction_iff_exists_matrixCoeff.{u} {G : Type u} [Group G]
    [TopologicalSpace G] (f : G → ℂ) : IsRepresentativeFunction f ↔ Continuous f ∧
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
        (ρ : G →* (V →ₗ[ℂ] V)) (φ : V →ₗ[ℂ] ℂ) (v : V), ∀ x, f x = φ (ρ x v) := by
  refine ⟨fun h => ⟨h.1, ?_⟩, ?_⟩
  · let W := Submodule.span ℂ (Set.range fun g : G => fun x : G => f (x * g))
    have hW : ∀ (g : G), ∀ w ∈ W, (fun x => w (x * g)) ∈ W := fun g w hw => by
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨t, rfl⟩ := hw
        exact Submodule.subset_span ⟨g * t, funext fun x => by simp only [mul_assoc]⟩
      | zero => exact W.zero_mem
      | add u v _ _ hu hv => exact W.add_mem hu hv
      | smul c u _ hu => exact W.smul_mem c hu
    refine ⟨W, inferInstance, inferInstance, h.2,
      { toFun := fun g =>
          { toFun := fun w => ⟨fun x => w.1 (x * g), hW g w.1 w.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        map_one' := LinearMap.ext fun w => Subtype.ext (funext fun x => congrArg w.1 (mul_one x))
        map_mul' := fun g t => LinearMap.ext fun w =>
          Subtype.ext (funext fun x => congrArg w.1 (mul_assoc x g t).symm) },
      (LinearMap.proj 1).comp W.subtype, ⟨f, Submodule.subset_span ⟨1, by simp⟩⟩, fun x => ?_⟩
    exact congrArg f (one_mul x).symm
  · rintro ⟨hf, V, _, _, _, ρ, φ, v, h⟩
    refine ⟨hf, Submodule.finiteDimensional_of_le (S₂ := LinearMap.range
      (LinearMap.pi fun x => φ ∘ₗ ρ x : V →ₗ[ℂ] G → ℂ)) (Submodule.span_le.mpr ?_)⟩
    rintro _ ⟨g, rfl⟩
    exact ⟨ρ g v, funext fun x => by simp [h, map_mul]⟩

/-- The powers of two are a representative function on the integers: infinitely many translates,
all multiples of each other. -/
theorem isRepresentativeFunction_two_zpow :
    IsRepresentativeFunction fun n : Multiplicative ℤ => (2 : ℂ) ^ Multiplicative.toAdd n := by
  refine ⟨continuous_of_discreteTopology, Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ {fun n : Multiplicative ℤ => (2 : ℂ) ^ Multiplicative.toAdd n})
    (Submodule.span_le.mpr ?_)⟩
  rintro _ ⟨g, rfl⟩
  refine Submodule.mem_span_singleton.mpr ⟨2 ^ Multiplicative.toAdd g, funext fun x => ?_⟩
  simp [zpow_add₀, mul_comm]

/-- Translates of a Dirac function on the integers span an infinite-dimensional space. -/
theorem not_isRepresentativeFunction_dirac :
    ¬ IsRepresentativeFunction fun n : Multiplicative ℤ => if n = 1 then (1 : ℂ) else 0 := by
  intro h
  have := h.2
  let f : Multiplicative ℤ → ℂ := fun n => if n = 1 then 1 else 0
  let W := Submodule.span ℂ (Set.range fun g : Multiplicative ℤ => fun x => f (x * g))
  let v : Multiplicative ℤ → W := fun g =>
    ⟨fun x => f (x * g), Submodule.subset_span ⟨g, rfl⟩⟩
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro u a ha i hi
    have h1 := congrArg (fun w : W => w.1 i⁻¹) ha
    simpa [v, f, Finset.sum_apply, inv_mul_eq_one, eq_comm, hi] using h1
  exact not_finite_iff_infinite.mpr inferInstance hv.finite

/-- On an indiscrete group only constants are continuous, so a sign is not representative. -/
theorem not_isRepresentativeFunction_indiscrete :
    ¬ @IsRepresentativeFunction (Multiplicative (ZMod 2)) _ ⊤ (fun n => if n = 1 then 1 else 0) :=
  fun h => by
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊤
    have h1 := IsOpen.preimage h.1 (isOpen_ne (x := (0 : ℂ)))
    rcases (TopologicalSpace.isOpen_top_iff _).mp h1 with e | e
    · have h2 : (1 : Multiplicative (ZMod 2)) ∈ (∅ : Set (Multiplicative (ZMod 2))) := by
        rw [← e]; simp
      exact h2
    · have h2 : Multiplicative.ofAdd (1 : ZMod 2) ∈ (Set.univ : Set (Multiplicative (ZMod 2))) :=
        trivial
      rw [← e] at h2
      simp at h2

end ComplexificationSanity

end
