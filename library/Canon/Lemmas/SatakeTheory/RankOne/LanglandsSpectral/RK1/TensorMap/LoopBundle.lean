import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.LoopDescent
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChart.SubalgebraDescent
import Canon.Lemmas.SatakeTheory.RankOne.RingTheory.UnitCocycle.Loop

/-!
# A bundle on a curve over the loop algebra with given monodromy

A bundle on two charts over `R` extended to `R[X]`, with an automorphism of the bundle over `R`,
gives a bundle over the polynomials with equal values at `0` and `1`, inside the extended one,
whose value at `1` is the image under the automorphism of that at `0`.

See more: Swan, *On seminormality*, J. Algebra 67 (1980), 210–229.

## Main results

* `LanglandsSpectral.mem_range_paramMap_loop`: functions with equal ends are over the loop algebra.
* `LanglandsSpectral.exists_loopBundle`.
-/

universe u

open Polynomial
open scoped TensorProduct
open ClassicalLanglands.Picard ClassicalLanglands.Picard.TwoChartCurve
  SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCurve

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- The inclusion of the loop algebra. -/
abbrev loopVal (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    UnitCocycle.loopAlgebra R →ₐ[k] R[X] :=
  (UnitCocycle.loopAlgebra R).val.restrictScalars k

/-- The inclusion of constants. -/
abbrev constMap (k R : Type u) [Field k] [CommRing R] [Algebra k R] : R →ₐ[k] R[X] :=
  IsScalarTower.toAlgHom k R R[X]

/-- The value at a point of `R`. -/
abbrev evalMap (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R] (r : R) :
    R[X] →ₐ[k] R :=
  (aeval r).restrictScalars k

variable (A : Type u) [CommRing A] [Algebra k A]

/-- The values of a constant function are the function. -/
theorem paramMap_eval_const (r : R) (z : R ⊗[k] A) :
    paramMap (evalMap k r) A (paramMap (constMap k R) A z) = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a => simp

/-- The values of a function over the loop algebra agree. -/
theorem paramMap_eval_loop (z : UnitCocycle.loopAlgebra R ⊗[k] A) :
    paramMap (evalMap k (0 : R)) A (paramMap (loopVal k R) A z) =
      paramMap (evalMap k (1 : R)) A (paramMap (loopVal k R) A z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f a =>
    have := UnitCocycle.mem_loopAlgebra.1 f.2
    simp [this]

/-- **Functions whose values at the ends agree are over the loop algebra.** -/
theorem mem_range_paramMap_loop (z : R[X] ⊗[k] A)
    (hz : paramMap (evalMap k (0 : R)) A z = paramMap (evalMap k (1 : R)) A z) :
    z ∈ Set.range (paramMap (loopVal k R) A) := by
  have key : ∀ z : R[X] ⊗[k] A, ∃ w, z = paramMap (loopVal k R) A w +
      ((X : R[X]) ⊗ₜ[k] (1 : A)) * paramMap (constMap k R) A
        (paramMap (evalMap k (1 : R)) A z - paramMap (evalMap k (0 : R)) A z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hy
      refine ⟨w + w', ?_⟩
      conv_lhs => rw [hw, hw']
      simp only [map_add, map_sub]
      ring
    | tmul f a =>
      refine ⟨⟨f - C (f.eval 1 - f.eval 0) * X, UnitCocycle.mem_loopAlgebra.2 (by simp)⟩ ⊗ₜ a, ?_⟩
      simp only [map_sub, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        AlgHom.coe_restrictScalars', Subalgebra.coe_val, coe_aeval_eq_eval, mul_sub,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, IsScalarTower.coe_toAlgHom',
        Polynomial.algebraMap_eq, ← TensorProduct.sub_tmul, ← TensorProduct.add_tmul]
      congr 1
      ring
  obtain ⟨w, hw⟩ := key z
  refine ⟨w, ?_⟩
  rw [hw, hz, sub_self, map_zero, mul_zero, add_zero]

variable {A} {C : TwoChartCurve k} {L₀ : C.Bundle R} {L₁ : C.Bundle R[X]}

/-- **A bundle over the loop algebra with given monodromy.** -/
theorem exists_loopBundle (I : Bundle.SemilinearMap (constMap k R) L₀ L₁)
    (E₀ : Bundle.SemilinearMap (evalMap k (0 : R)) L₁ L₀)
    (E₁ : Bundle.SemilinearMap (evalMap k (1 : R)) L₁ L₀)
    (hI₀ : ∀ x, E₀.map (I.map x) = x) (hI₁ : ∀ x, E₁.map (I.map x) = x)
    (a : Bundle.Iso L₀ L₀) :
    ∃ (L : C.Bundle (UnitCocycle.loopAlgebra R)) (G : Bundle.SemilinearMap (loopVal k R) L L₁),
      ∀ x, E₁.map (G.map x) = a.equiv (E₀.map (G.map x)) := by
  have hval : Function.Injective (loopVal k R) := Subtype.val_injective
  have ht : ∀ (A : Type u) [CommRing A] [Algebra k A],
      paramMap (evalMap k (0 : R)) A ((X : R[X]) ⊗ₜ[k] (1 : A)) = 0 ∧
        paramMap (evalMap k (1 : R)) A ((X : R[X]) ⊗ₜ[k] (1 : A)) = 1 := fun A _ _ => by
    simp [Algebra.TensorProduct.one_def]
  have h0 : ∀ (E : Bundle.SemilinearMap (evalMap k (0 : R)) L₁ L₀), (∀ x, E.map (I.map x) = x) →
      (∀ x, E.map₀ (I.map₀ x) = x) ∧ (∀ x, E.map₁ (I.map₁ x) = x) := fun E h =>
    ⟨fun x => L₀.injective₀ (by rw [← E.map_ι₀, ← I.map_ι₀, h]),
      fun x => L₀.injective₁ (by rw [← E.map_ι₁, ← I.map_ι₁, h])⟩
  have h1 : ∀ (E : Bundle.SemilinearMap (evalMap k (1 : R)) L₁ L₀), (∀ x, E.map (I.map x) = x) →
      (∀ x, E.map₀ (I.map₀ x) = x) ∧ (∀ x, E.map₁ (I.map₁ x) = x) := fun E h =>
    ⟨fun x => L₀.injective₀ (by rw [← E.map_ι₀, ← I.map_ι₀, h]),
      fun x => L₀.injective₁ (by rw [← E.map_ι₁, ← I.map_ι₁, h])⟩
  let N₀ := monodromyElements E₀.map₀ E₁.map₀ a.equiv₀.toAddMonoidHom
  let N₁ := monodromyElements E₀.map₁ E₁.map₁ a.equiv₁.toAddMonoidHom
  let N := monodromyElements E₀.map E₁.map a.equiv.toAddMonoidHom
  have closed : ∀ (A : Type u) [CommRing A] [Algebra k A] {M P : Type u} [AddCommGroup M]
      [Module (R[X] ⊗[k] A) M] [AddCommGroup P] [Module (R ⊗[k] A) P] (f₀ f₁ : M →+ P)
      (hf₀ : ∀ z m, f₀ (z • m) = paramMap (evalMap k (0 : R)) A z • f₀ m)
      (hf₁ : ∀ z m, f₁ (z • m) = paramMap (evalMap k (1 : R)) A z • f₁ m)
      (b : P ≃ₗ[R ⊗[k] A] P) (d : UnitCocycle.loopAlgebra R ⊗[k] A)
      (m : M), m ∈ monodromyElements f₀ f₁ b.toAddMonoidHom →
        paramMap (loopVal k R) A d • m ∈ monodromyElements f₀ f₁ b.toAddMonoidHom := by
    intro A _ _ M P _ _ _ _ f₀ f₁ hf₀ hf₁ b d m hm
    have hm' : f₁ m = b (f₀ m) := mem_monodromyElements.1 hm
    refine mem_monodromyElements.2 ?_
    change f₁ _ = b (f₀ _)
    rw [hf₀, hf₁, map_smul, ← paramMap_eval_loop, hm']
  let _ : Module (UnitCocycle.loopAlgebra R ⊗[k] C.A₀) L₁.M₀ :=
    Module.compHom L₁.M₀ (paramMap (loopVal k R) C.A₀).toRingHom
  let _ : Module (UnitCocycle.loopAlgebra R ⊗[k] C.A₁) L₁.M₁ :=
    Module.compHom L₁.M₁ (paramMap (loopVal k R) C.A₁).toRingHom
  let _ : Module (UnitCocycle.loopAlgebra R ⊗[k] C.A) L₁.M :=
    Module.compHom L₁.M (paramMap (loopVal k R) C.A).toRingHom
  let S₀ : Submodule (UnitCocycle.loopAlgebra R ⊗[k] C.A₀) L₁.M₀ :=
    { N₀ with smul_mem' := fun d m hm =>
        closed _ _ _ E₀.map_smul₀ E₁.map_smul₀ a.equiv₀ d m hm }
  let S₁ : Submodule (UnitCocycle.loopAlgebra R ⊗[k] C.A₁) L₁.M₁ :=
    { N₁ with smul_mem' := fun d m hm =>
        closed _ _ _ E₀.map_smul₁ E₁.map_smul₁ a.equiv₁ d m hm }
  let S : Submodule (UnitCocycle.loopAlgebra R ⊗[k] C.A) L₁.M :=
    { N with smul_mem' := fun d m hm =>
        closed _ _ _ E₀.map_smul E₁.map_smul a.equiv d m hm }
  let _ : Module (UnitCocycle.loopAlgebra R ⊗[k] C.A₀) N₀ := S₀.module
  let _ : Module (UnitCocycle.loopAlgebra R ⊗[k] C.A₁) N₁ := S₁.module
  let _ : Module (UnitCocycle.loopAlgebra R ⊗[k] C.A) N := S.module
  let _ := Module.compHom N₀ (algebraMap (UnitCocycle.loopAlgebra R)
    (UnitCocycle.loopAlgebra R ⊗[k] C.A₀))
  let _ := Module.compHom N₁ (algebraMap (UnitCocycle.loopAlgebra R)
    (UnitCocycle.loopAlgebra R ⊗[k] C.A₁))
  let _ := Module.compHom N (algebraMap (UnitCocycle.loopAlgebra R)
    (UnitCocycle.loopAlgebra R ⊗[k] C.A))
  have : IsScalarTower (UnitCocycle.loopAlgebra R) (UnitCocycle.loopAlgebra R ⊗[k] C.A₀) N₀ :=
    ⟨fun r a x => by rw [Algebra.smul_def r a, mul_smul]; rfl⟩
  have : IsScalarTower (UnitCocycle.loopAlgebra R) (UnitCocycle.loopAlgebra R ⊗[k] C.A₁) N₁ :=
    ⟨fun r a x => by rw [Algebra.smul_def r a, mul_smul]; rfl⟩
  have : IsScalarTower (UnitCocycle.loopAlgebra R) (UnitCocycle.loopAlgebra R ⊗[k] C.A) N :=
    ⟨fun r a x => by rw [Algebra.smul_def r a, mul_smul]; rfl⟩
  obtain ⟨inv₀, span₀⟩ := invertible_monodromyElements (i :=
      (paramMap (constMap k R) C.A₀).toRingHom)
    (e₀ := (paramMap (evalMap k (0 : R)) C.A₀).toRingHom)
    (e₁ := (paramMap (evalMap k (1 : R)) C.A₀).toRingHom)
    (paramMap_eval_const C.A₀ 0) (paramMap_eval_const C.A₀ 1) (ht C.A₀).1 (ht C.A₀).2
    I.map_smul₀ I.span₀ E₀.map_smul₀ E₁.map_smul₀ (h0 E₀ hI₀).1 (h1 E₁ hI₁).1 a.equiv₀
    (j := (paramMap (loopVal k R) C.A₀).toRingHom)
    (ClassicalLanglands.BunG.map_id_injective C.A₀ _ hval) (mem_range_paramMap_loop C.A₀)
    (fun _ _ => rfl)
  obtain ⟨inv₁, span₁⟩ := invertible_monodromyElements (i :=
      (paramMap (constMap k R) C.A₁).toRingHom)
    (e₀ := (paramMap (evalMap k (0 : R)) C.A₁).toRingHom)
    (e₁ := (paramMap (evalMap k (1 : R)) C.A₁).toRingHom)
    (paramMap_eval_const C.A₁ 0) (paramMap_eval_const C.A₁ 1) (ht C.A₁).1 (ht C.A₁).2
    I.map_smul₁ I.span₁ E₀.map_smul₁ E₁.map_smul₁ (h0 E₀ hI₀).2 (h1 E₁ hI₁).2 a.equiv₁
    (j := (paramMap (loopVal k R) C.A₁).toRingHom)
    (ClassicalLanglands.BunG.map_id_injective C.A₁ _ hval) (mem_range_paramMap_loop C.A₁)
    (fun _ _ => rfl)
  obtain ⟨inv, -⟩ := invertible_monodromyElements (i := (paramMap (constMap k R) C.A).toRingHom)
    (e₀ := (paramMap (evalMap k (0 : R)) C.A).toRingHom)
    (e₁ := (paramMap (evalMap k (1 : R)) C.A).toRingHom)
    (paramMap_eval_const C.A 0) (paramMap_eval_const C.A 1) (ht C.A).1 (ht C.A).2
    I.map_smul I.span_range E₀.map_smul E₁.map_smul hI₀ hI₁ a.equiv
    (j := (paramMap (loopVal k R) C.A).toRingHom)
    (ClassicalLanglands.BunG.map_id_injective C.A _ hval) (mem_range_paramMap_loop C.A)
    (fun _ _ => rfl)
  have mem₀ : ∀ p : L₁.M₀, L₁.ι₀ p ∈ N ↔ p ∈ N₀ := fun p => by
    simp only [N, N₀, mem_monodromyElements, E₀.map_ι₀, E₁.map_ι₀]
    change L₀.ι₀ _ = a.equiv _ ↔ _ = a.equiv₀ _
    rw [a.equiv_ι₀, L₀.injective₀.eq_iff]
  have mem₁ : ∀ p : L₁.M₁, L₁.ι₁ p ∈ N ↔ p ∈ N₁ := fun p => by
    simp only [N, N₁, mem_monodromyElements, E₀.map_ι₁, E₁.map_ι₁]
    change L₀.ι₁ _ = a.equiv _ ↔ _ = a.equiv₁ _
    rw [a.equiv_ι₁, L₀.injective₁.eq_iff]
  have res₀ : ∀ (z : UnitCocycle.loopAlgebra R ⊗[k] C.A₀) (p : L₁.M₀),
      L₁.ι₀ (paramMap (loopVal k R) C.A₀ z • p) =
        paramMap (loopVal k R) C.A (C.res₀ _ z) • L₁.ι₀ p := fun z p => by
    rw [L₁.map_smul₀, paramMap_res₀]
  have res₁ : ∀ (z : UnitCocycle.loopAlgebra R ⊗[k] C.A₁) (p : L₁.M₁),
      L₁.ι₁ (paramMap (loopVal k R) C.A₁ z • p) =
        paramMap (loopVal k R) C.A (C.res₁ _ z) • L₁.ι₁ p := fun z p => by
    rw [L₁.map_smul₁, paramMap_res₁]
  let L : C.Bundle (UnitCocycle.loopAlgebra R) :=
    { M₀ := N₀
      M₁ := N₁
      M := N
      invertible₀ := inv₀
      invertible₁ := inv₁
      invertible := inv
      ι₀ :=
        { toFun := fun p => ⟨L₁.ι₀ p.1, (mem₀ _).2 p.2⟩
          map_add' := fun p q => Subtype.ext (map_add L₁.ι₀ _ _)
          map_smul' := fun r p => Subtype.ext ((res₀ _ _).trans
            (congrArg (fun t => paramMap (loopVal k R) C.A t • L₁.ι₀ p.1)
              ((C.res₀ _).commutes r))) }
      ι₁ :=
        { toFun := fun p => ⟨L₁.ι₁ p.1, (mem₁ _).2 p.2⟩
          map_add' := fun p q => Subtype.ext (map_add L₁.ι₁ _ _)
          map_smul' := fun r p => Subtype.ext ((res₁ _ _).trans
            (congrArg (fun t => paramMap (loopVal k R) C.A t • L₁.ι₁ p.1)
              ((C.res₁ _).commutes r))) }
      map_smul₀ := fun z p => Subtype.ext (res₀ z p.1)
      map_smul₁ := fun z p => Subtype.ext (res₁ z p.1)
      injective₀ := fun p q h => Subtype.ext (L₁.injective₀ (congrArg Subtype.val h))
      injective₁ := fun p q h => Subtype.ext (L₁.injective₁ (congrArg Subtype.val h))
      exists_pow₀ := fun m => by
        obtain ⟨n, p, hp⟩ := L₁.exists_pow₀ m.1
        have e : paramMap (loopVal k R) C.A ((C.coord (UnitCocycle.loopAlgebra R) :
            UnitCocycle.loopAlgebra R ⊗[k] C.A) ^ n) =
            (C.coord R[X] : R[X] ⊗[k] C.A) ^ n := by simp [coord]
        have hp' : L₁.ι₀ p = ((C.coord (UnitCocycle.loopAlgebra R) : UnitCocycle.loopAlgebra R ⊗[k]
            C.A) ^ n • m : N).1 :=
          hp.trans (congrArg (· • m.1) e.symm)
        exact ⟨n, ⟨p, (mem₀ p).1 (hp'.symm ▸ Subtype.property _)⟩, Subtype.ext hp'⟩
      exists_pow₁ := fun m => by
        obtain ⟨n, p, hp⟩ := L₁.exists_pow₁ m.1
        have e : paramMap (loopVal k R) C.A ((↑(C.coord (UnitCocycle.loopAlgebra R))⁻¹ :
            UnitCocycle.loopAlgebra R ⊗[k] C.A) ^ n) =
            (↑(C.coord R[X])⁻¹ : R[X] ⊗[k] C.A) ^ n := by simp [coord]
        have hp' : L₁.ι₁ p =
            ((↑(C.coord (UnitCocycle.loopAlgebra R))⁻¹ : UnitCocycle.loopAlgebra R ⊗[k] C.A) ^ n •
                m : N).1 :=
          hp.trans (congrArg (· • m.1) e.symm)
        exact ⟨n, ⟨p, (mem₁ p).1 (hp'.symm ▸ Subtype.property _)⟩, Subtype.ext hp'⟩ }
  refine ⟨L,
    { map₀ := N₀.subtype
      map₁ := N₁.subtype
      map := N.subtype
      map_smul₀ := fun _ _ => rfl
      map_smul₁ := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_ι₀ := fun _ => rfl
      map_ι₁ := fun _ => rfl
      span₀ := by
        refine Eq.trans (congrArg _ ?_) span₀
        exact Subtype.range_coe
      span₁ := by
        refine Eq.trans (congrArg _ ?_) span₁
        exact Subtype.range_coe },
    fun x => mem_monodromyElements.1 x.2⟩

end SatakeTheory.RankOne.LanglandsSpectral

end
