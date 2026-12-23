/-
Determinant lines in terms of exterior powers.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Coordinates
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Determinant lines and exterior powers

## Main statements

* `StatementNotions.OpenModuli.linePower.exists_exteriorEquiv`: the elements of `det V ⊗ (det W)⁻¹`
  are the maps from the top exterior power of `W` to that of `V`.
-/

open Module
open scoped TensorProduct

universe v w

noncomputable section

namespace StatementNotions.OpenModuli

variable {V W : Type w} [AddCommGroup V] [AddCommGroup W]

/-- Alternating maps in a full number of variables are determined by their value at a basis. -/
theorem alternatingMap_eq {N : Type*} [AddCommGroup N] {m : ℕ} (b : Basis (Fin m) ℤ V)
    (f : V [⋀^Fin m]→ₗ[ℤ] N) (v : Fin m → V) : f v = b.det v • f b := by
  have h : f = (LinearMap.toSpanSingleton ℤ N (f b)).compAlternatingMap b.det := by
    refine Basis.ext_alternating b fun i hi => ?_
    let σ : Equiv.Perm (Fin m) := .ofBijective i (Finite.injective_iff_bijective.1 hi)
    have hσ : (fun j => b (i j)) = b ∘ σ := rfl
    rw [hσ, LinearMap.compAlternatingMap_apply, f.map_perm, b.det.map_perm, b.det_self]
    simp
  exact congrArg (fun g => g v) h

/-- The top exterior power of a free group. -/
theorem exists_topEquiv {m : ℕ} (b : Basis (Fin m) ℤ V) :
    ∃ e : ⋀[ℤ]^m V ≃ₗ[ℤ] ℤ, e.symm 1 = exteriorPower.ιMulti ℤ m b := by
  refine ⟨.ofLinearMap (exteriorPower.alternatingMapLinearEquiv b.det)
    (LinearMap.toSpanSingleton ℤ _ (exteriorPower.ιMulti ℤ m b)) (LinearMap.ext_ring ?_)
      (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)), by simp⟩
  · simp [b.det_self]
  · simpa using (alternatingMap_eq b (exteriorPower.ιMulti ℤ m) v).symm

/-- Maps from the top exterior power of a free group are equal if their values at a basis are. -/
theorem exteriorPower_hom_ext {N : Type*} [AddCommGroup N] {n : ℕ} (c : Basis (Fin n) ℤ W)
    {f g : ⋀[ℤ]^n W →ₗ[ℤ] N}
    (h : f (exteriorPower.ιMulti ℤ n c) = g (exteriorPower.ιMulti ℤ n c)) : f = g :=
  exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by
    rw [alternatingMap_eq c, alternatingMap_eq c (g.compAlternatingMap _)]
    exact congrArg _ h)

variable (K : Type v) [CommRing K]

/-- Maps from the top exterior power of a free group are given by their value at a basis. -/
theorem exists_topHomEquiv {n : ℕ} (c : Basis (Fin n) ℤ W) (N : Type*) [AddCommGroup N]
    [Module K N] : ∃ e : N ≃ₗ[K] (⋀[ℤ]^n W →ₗ[ℤ] N), ∀ x v,
      e x (exteriorPower.ιMulti ℤ n v) = c.det v • x := by
  refine ⟨{
    toFun x := exteriorPower.alternatingMapLinearEquiv
      ((LinearMap.toSpanSingleton ℤ N x).compAlternatingMap c.det)
    map_add' x y := exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by simp)
    map_smul' r x := exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by
      simpa using smul_comm _ _ _)
    invFun f := f (exteriorPower.ιMulti ℤ n c)
    left_inv x := by simp [c.det_self]
    right_inv f := exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by
      simpa using (alternatingMap_eq c (f.compAlternatingMap (exteriorPower.ιMulti ℤ n)) v).symm) },
    fun x v => by simp⟩

/-- For `d = 1` the line `linePower K d V W` is `det V ⊗ (det W)⁻¹`, which consists of the maps from
the top exterior power of `W` to that of `V`. -/
theorem linePower.exists_exteriorEquiv {m n : ℕ} (b₀ : Basis (Fin m) ℤ V) (c₀ : Basis (Fin n) ℤ W) :
    ∃ e : linePower K 1 V W ≃ₗ[K] (⋀[ℤ]^n W →ₗ[ℤ] K ⊗[ℤ] ⋀[ℤ]^m V),
      ∀ s (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W),
        e s (exteriorPower.ιMulti ℤ n c) = s.1 m n b c ⊗ₜ exteriorPower.ιMulti ℤ m b := by
  obtain ⟨f, hf⟩ := exists_coordEquiv K 1 b₀ c₀
  obtain ⟨g, hg⟩ := exists_topEquiv b₀
  obtain ⟨h, hh⟩ := exists_topHomEquiv K c₀ (K ⊗[ℤ] ⋀[ℤ]^m V)
  refine ⟨(f.trans ((TensorProduct.AlgebraTensorModule.rid ℤ K K).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (.refl K K) g.symm))).trans h, fun s b c => ?_⟩
  have hu : (((b₀.isUnit_det b).unit : ℤ) * (b₀.isUnit_det b).unit : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [IsUnit.unit_spec] at hu
  rw [alternatingMap_eq b₀ (exteriorPower.ιMulti ℤ m) b, s.2 m n b₀ b c₀ c, zpow_one,
    TensorProduct.tmul_smul, Units.smul_def, Units.val_mul, IsUnit.unit_spec, IsUnit.unit_spec,
    ← TensorProduct.smul_tmul', smul_smul, ← mul_assoc, hu, one_mul]
  simp [hh, hf, hg]

variable {K}

/-- An isomorphism with a line of exterior powers is given by coordinates, for an isomorphism `j` of
`V` with another group. -/
def IsExterior {m n : ℕ} {U : Type w} [AddCommGroup U] (j : V ≃ₗ[ℤ] U)
    (e : linePower K 1 V W →ₗ[K] (⋀[ℤ]^n W →ₗ[ℤ] K ⊗[ℤ] ⋀[ℤ]^m U)) : Prop :=
  ∀ s (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W),
    e s (exteriorPower.ιMulti ℤ n c) = s.1 m n b c ⊗ₜ exteriorPower.ιMulti ℤ m (b.map j)

theorem exists_isExterior {m n : ℕ} {U : Type w} [AddCommGroup U] (j : V ≃ₗ[ℤ] U)
    (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W) :
    ∃ e : linePower K 1 V W ≃ₗ[K] (⋀[ℤ]^n W →ₗ[ℤ] K ⊗[ℤ] ⋀[ℤ]^m U),
      IsExterior j e.toLinearMap := by
  obtain ⟨e, he⟩ := linePower.exists_exteriorEquiv K (b.map j) c
  refine ⟨(LinearEquiv.ofBijective _ (linePower.bijective_map j.symm (.refl ℤ _))).trans e,
    fun s b c => (he _ (b.map j) c).trans ?_⟩
  exact congrArg (· ⊗ₜ _) (congrArg₂ (s.1 _ _) (Basis.eq_of_apply_eq fun _ => by simp)
    (Basis.eq_of_apply_eq fun _ => rfl))

/-- The isomorphisms with lines of exterior powers are natural. -/
theorem IsExterior.map {m n : ℕ} {U V' W' U' : Type w} [AddCommGroup U] [AddCommGroup V']
    [AddCommGroup W'] [AddCommGroup U'] {j : V ≃ₗ[ℤ] U} {j' : V' ≃ₗ[ℤ] U'}
    {e : linePower K 1 V W →ₗ[K] (⋀[ℤ]^n W →ₗ[ℤ] K ⊗[ℤ] ⋀[ℤ]^m U)}
    {e' : linePower K 1 V' W' →ₗ[K] (⋀[ℤ]^n W' →ₗ[ℤ] K ⊗[ℤ] ⋀[ℤ]^m U')} (he : IsExterior j e)
    (he' : IsExterior j' e') (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W) (f : V ≃ₗ[ℤ] V')
    (g : W ≃ₗ[ℤ] W') (φ : U →ₗ[ℤ] U') (hφ : ∀ v, φ (j v) = j' (f v)) (s : linePower K 1 V W)
    (w : ⋀[ℤ]^n W) : e' (linePower.map f.symm g.symm s) (exteriorPower.map n g.toLinearMap w) =
      (exteriorPower.map m φ).baseChange K (e s w) := by
  refine LinearMap.congr_fun (exteriorPower_hom_ext c
    (f := e' (linePower.map f.symm g.symm s) ∘ₗ exteriorPower.map n g.toLinearMap)
    (g := ((exteriorPower.map m φ).baseChange K).restrictScalars ℤ ∘ₗ e s) ?_) w
  have h₁ := he' (linePower.map f.symm g.symm s) (b.map f) (c.map g)
  have h₂ : (linePower.map f.symm g.symm s).1 m n (b.map f) (c.map g) = s.1 m n b c :=
    congrArg₂ (s.1 _ _) (Basis.eq_of_apply_eq fun _ => by simp)
      (Basis.eq_of_apply_eq fun _ => by simp)
  have h₃ : ⇑((b.map f).map j') = φ ∘ b.map j := funext fun i => by simp [hφ]
  rw [h₂, h₃, ← exteriorPower.map_apply_ιMulti] at h₁
  refine (congrArg (e' _) (exteriorPower.map_apply_ιMulti g.toLinearMap c)).trans (h₁.trans ?_)
  exact (congrArg ((exteriorPower.map m φ).baseChange K) (he s b c)).symm

/-- The product of elements of two powers of a line. -/
def linePower.mul (K : Type v) [CommRing K] (d d' : ℤ) (V W : Type w) [AddCommGroup V]
    [AddCommGroup W] : linePower K d V W →ₗ[K] linePower K d' V W →ₗ[K] linePower K (d + d') V W :=
  LinearMap.mk₂ K (fun s t => ⟨fun m n b c => s.1 m n b c * t.1 m n b c, fun m n b b' c c' =>
      (congrArg₂ (· * ·) (s.2 m n b b' c c') (t.2 m n b b' c c')).trans (by
        rw [smul_mul_smul_comm, ← zpow_add])⟩)
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      add_mul _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      mul_add _ _ _))
    fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      mul_left_comm _ _ _)

/-- The tensor product of two powers of a line is a power of the line. -/
theorem linePower.bijective_lift_mul {m n : ℕ} (b : Basis (Fin m) ℤ V) (c : Basis (Fin n) ℤ W)
    (d d' : ℤ) : Function.Bijective (TensorProduct.lift (mul K d d' V W)) := by
  obtain ⟨e, he⟩ := exists_coordEquiv K d b c
  obtain ⟨e', he'⟩ := exists_coordEquiv K d' b c
  obtain ⟨f, hf⟩ := exists_coordEquiv K (d + d') b c
  have h : TensorProduct.lift (mul K d d' V W) =
      (((TensorProduct.congr e e').trans (TensorProduct.lid K K)).trans f.symm).toLinearMap :=
    TensorProduct.ext' fun s t => f.injective (by
      rw [LinearEquiv.coe_coe, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, hf,
        LinearEquiv.trans_apply, TensorProduct.congr_tmul, he, he']
      rfl)
  rw [h]
  exact LinearEquiv.bijective _

theorem bijective_lift_of_equiv {R M N P M' N' P' : Type*} [CommRing R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid M'] [AddCommMonoid N'] [AddCommMonoid P']
    [Module R M] [Module R N] [Module R P] [Module R M'] [Module R N'] [Module R P']
    {f : M →ₗ[R] N →ₗ[R] P} {f' : M' →ₗ[R] N' →ₗ[R] P'} (a : M ≃ₗ[R] M') (b : N ≃ₗ[R] N')
    (c : P ≃ₗ[R] P') (h : ∀ x y, c (f x y) = f' (a x) (b y))
    (hf : Function.Bijective (TensorProduct.lift f')) :
    Function.Bijective (TensorProduct.lift f) := by
  have e : c.toLinearMap ∘ₗ TensorProduct.lift f =
      TensorProduct.lift f' ∘ₗ (TensorProduct.congr a b).toLinearMap :=
    TensorProduct.ext' h
  refine (c.bijective.of_comp_iff' _).1 ?_
  exact (congrArg (fun g : M ⊗[R] N →ₗ[R] P' => Function.Bijective g) e).mpr
    (hf.comp (TensorProduct.congr a b).bijective)

end StatementNotions.OpenModuli

end
