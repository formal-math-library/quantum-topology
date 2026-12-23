import Canon.Lemmas.MatrixFactorization.EquivariantTensor
import Canon.Lemmas.MatrixFactorization.ScalarForms
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.IsTensorProduct

/-!
# Descent along a free action

Let a group `G` with an algebra `E` of functions act on a ring `R`, and let `c : E → R` be an
equivariant map of algebras: a `G`-equivariant map to `G` of the space whose functions are `R`.
Then the `R`-modules with a semilinear action of `G` are the modules over the fixed ring.

## Main definitions

* `MatrixFactorization.FreeDescent.retract`: the element `m` moved by the inverse of the point `c`,
  which `G` fixes.

## Main results

* `MatrixFactorization.FreeDescent.span_fixed`: the fixed elements generate the module.
* `MatrixFactorization.FreeDescent.isBaseChange`: the module is the base change of its fixed part.
-/

noncomputable section

open TensorProduct

namespace MatrixFactorization.FreeDescent

/-! ### Values at a point with coordinates in a ring -/

section Value

variable {Z : Type*} {E : Subalgebra ℂ (Z → ℂ)} {R : Type*} [CommRing R] [Algebra ℂ R]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
  {M' : Type*} [AddCommGroup M'] [Module ℂ M'] [Module R M'] [IsScalarTower ℂ R M']
  (c : E →ₐ[ℂ] R)

/-- The value of the regular map `∑ fᵢ mᵢ` at the point `c`: `∑ c fᵢ • mᵢ`. -/
def value : regularMaps E M →ₗ[ℂ] M :=
  TensorProduct.lift ((Algebra.lsmul ℂ ℂ M : R →ₐ[ℂ] Module.End ℂ M).toLinearMap ∘ₗ
    c.toLinearMap) ∘ₗ (regularMapsEquiv E M).symm.toLinearMap

theorem value_smul_vec (f : E) (m : M) :
    value c ⟨fun z => (f : Z → ℂ) z • m, smul_vec_mem_regularMaps f.2 m⟩ = c f • m := by
  have h : (regularMapsEquiv E M).symm
      ⟨fun z => (f : Z → ℂ) z • m, smul_vec_mem_regularMaps f.2 m⟩ = f ⊗ₜ m :=
    (LinearEquiv.symm_apply_eq _).2 (Subtype.ext rfl)
  rw [value, LinearMap.comp_apply, LinearEquiv.coe_coe, h]
  rfl

/-- Induction on regular maps. -/
theorem regular_induction {P : regularMaps E M → Prop}
    (smul_vec : ∀ (f : E) (m : M),
      P ⟨fun z => (f : Z → ℂ) z • m, smul_vec_mem_regularMaps f.2 m⟩)
    (add : ∀ F F', P F → P F' → P (F + F')) (F : regularMaps E M) : P F := by
  obtain ⟨F, hF⟩ := F
  obtain ⟨h, hP⟩ := regularMaps_induction (P := fun F => ∃ h : F ∈ regularMaps E M, P ⟨F, h⟩) hF
    (fun a ha v => ⟨_, smul_vec ⟨a, ha⟩ v⟩)
    (fun f g ⟨hf, hf'⟩ ⟨hg, hg'⟩ => ⟨add_mem hf hg, add _ _ hf' hg'⟩)
  exact hP

/-- A map with the pointwise form `f z • m` has the value `c f • m`. -/
theorem value_eq_smul (F : regularMaps E M) (f : E) (m : M)
    (h : ∀ z, F.1 z = (f : Z → ℂ) z • m) : value c F = c f • m :=
  (congrArg (value c) (Subtype.ext (funext h))).trans (value_smul_vec c f m)

theorem value_const (F : regularMaps E M) (m : M) (h : ∀ z, F.1 z = m) : value c F = m := by
  rw [value_eq_smul c F 1 m fun z => (h z).trans (one_smul ℂ m).symm, map_one, one_smul]

theorem value_eq_add (F F₁ F₂ : regularMaps E M) (h : ∀ z, F.1 z = F₁.1 z + F₂.1 z) :
    value c F = value c F₁ + value c F₂ :=
  (congrArg (value c) (Subtype.ext (funext h))).trans (map_add (value c) F₁ F₂)

/-- The value of a product is the product of the values. -/
theorem value_smul (F : regularMaps E R) (F' : regularMaps E M) {H : regularMaps E M}
    (h : ∀ z, H.1 z = F.1 z • F'.1 z) : value c H = value c F • value c F' := by
  have hmem (F : regularMaps E R) (F' : regularMaps E M) :
      (fun z => F.1 z • F'.1 z) ∈ regularMaps E M :=
    bilinear_mem_regularMaps (Algebra.lsmul ℂ ℂ M : R →ₐ[ℂ] Module.End ℂ M).toLinearMap F.2 F'.2
  obtain rfl : H = ⟨_, hmem F F'⟩ := Subtype.ext (funext h)
  clear h
  induction F using regular_induction with
  | smul_vec f r =>
    induction F' using regular_induction with
    | smul_vec f' m =>
      rw [value_smul_vec, value_smul_vec, value_eq_smul c _ (f * f') (r • m) fun z => ?_, map_mul,
        smul_smul, smul_smul, smul_eq_mul]
      · congr 1
        ring
      · show ((f : Z → ℂ) z • r) • ((f' : Z → ℂ) z • m) = ((f : Z → ℂ) z * (f' : Z → ℂ) z) • r • m
        rw [smul_assoc, smul_comm r, smul_smul]
    | add F₁ F₂ h₁ h₂ =>
      rw [map_add, smul_add, ← h₁, ← h₂]
      exact value_eq_add c _ _ _ fun z => smul_add _ _ _
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, add_smul, ← h₁, ← h₂]
    exact value_eq_add c _ _ _ fun z => add_smul _ _ _

/-- Values are natural for linear maps. -/
theorem map_value (φ : M →ₗ[R] M') (F : regularMaps E M) {H : regularMaps E M'}
    (h : ∀ z, H.1 z = φ (F.1 z)) : φ (value c F) = value c H := by
  obtain rfl : H = ⟨_, linearMap_comp_mem_regularMaps (φ.restrictScalars ℂ) F.2⟩ :=
    Subtype.ext (funext h)
  clear h
  induction F using regular_induction with
  | smul_vec f m =>
    rw [value_smul_vec, map_smul]
    exact (value_eq_smul c _ f (φ m) fun z => map_smul (φ.restrictScalars ℂ) _ _).symm
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]
    exact (value_eq_add c _ _ _ fun z => map_add φ _ _).symm

end Value

/-! ### The fixed elements -/

section Fixed

variable {G : Type*} [Group G] {E : Subalgebra ℂ (G → ℂ)} {R : Type*} [CommRing R] [Algebra ℂ R]
  {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]
  {M' : Type*} [AddCommGroup M'] [Module ℂ M'] [Module R M'] [IsScalarTower ℂ R M']

/-- A semilinear action on a module over a ring on which the group acts, with regular orbits. -/
structure IsSemilinear (E : Subalgebra ℂ (G → ℂ)) (τ : Representation ℂ G R)
    (ρ : Representation ℂ G M) : Prop where
  regular : ∀ m, (fun g => ρ g m) ∈ regularMaps E M
  rep_smul : ∀ g (r : R) m, ρ g (r • m) = τ g r • ρ g m

/-- The coordinates `c` of a point of the group with values in a ring `R` on which the group acts,
such that the action on `R` translates the point. -/
structure IsEquivariantPoint (τ : Representation ℂ G R) (c : E →ₐ[ℂ] R) : Prop where
  inv_mem : ∀ f ∈ E, (fun h => f h⁻¹) ∈ E
  mul_left_mem : ∀ f ∈ E, ∀ g, (fun h => f (g * h)) ∈ E
  rep_apply : ∀ g (f f' : E), (∀ h, (f' : G → ℂ) h = (f : G → ℂ) (g⁻¹ * h)) → τ g (c f) = c f'

variable {τ : Representation ℂ G R} {c : E →ₐ[ℂ] R} (hc : IsEquivariantPoint τ c)
  {ρ : Representation ℂ G M} (hρ : IsSemilinear E τ ρ)
  {ρ' : Representation ℂ G M'} (hρ' : IsSemilinear E τ ρ')

include hc hρ in
/-- The action on a value. -/
theorem rep_value (g : G) (F : regularMaps E M) {H : regularMaps E M}
    (h : ∀ x, H.1 x = ρ g (F.1 (g⁻¹ * x))) : ρ g (value c F) = value c H := by
  have hmem (F : regularMaps E M) : (fun x => ρ g (F.1 (g⁻¹ * x))) ∈ regularMaps E M :=
    linearMap_comp_mem_regularMaps (ρ g)
      (comp_mem_regularMaps (g⁻¹ * ·) (fun a ha => hc.mul_left_mem a ha g⁻¹) F.2)
  obtain rfl : H = ⟨_, hmem F⟩ := Subtype.ext (funext h)
  clear h
  induction F using regular_induction with
  | smul_vec f m =>
    rw [value_smul_vec, hρ.rep_smul,
      hc.rep_apply g f ⟨_, hc.mul_left_mem f f.2 g⁻¹⟩ fun _ => rfl]
    exact (value_eq_smul c _ _ (ρ g m) fun z => map_smul (ρ g) _ _).symm
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]
    exact (value_eq_add c _ _ _ fun z => map_add (ρ g) _ _).symm

/-- The orbit map of an element. -/
def orbit : M →ₗ[ℂ] regularMaps E M where
  toFun m := ⟨fun g => ρ g m, hρ.regular m⟩
  map_add' _ _ := Subtype.ext (funext fun g => map_add (ρ g) _ _)
  map_smul' _ _ := Subtype.ext (funext fun g => map_smul (ρ g) _ _)

variable (c) in
/-- The projection to the fixed elements: `m` moved by the point `c`. -/
def retract : M →ₗ[ℂ] M :=
  value c ∘ₗ orbit hρ

include hc in
/-- The projection has fixed values. -/
theorem rep_retract (g : G) (m : M) : ρ g (retract c hρ m) = retract c hρ m :=
  rep_value hc hρ g _ fun x => by
    show ρ x m = ρ g (ρ (g⁻¹ * x) m)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

theorem retract_of_fixed {m : M} (hm : ∀ g, ρ g m = m) : retract c hρ m = m :=
  value_const c _ m hm

theorem retract_smul (hτ : IsSemilinear E τ τ) (r : R) (m : M) :
    retract c hρ (r • m) = retract c hτ r • retract c hρ m :=
  value_smul c _ _ fun g => hρ.rep_smul g r m

theorem map_retract (φ : M →ₗ[R] M') (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m)) (m : M) :
    φ (retract c hρ m) = retract c hρ' (φ m) :=
  map_value c φ _ fun g => (hφ g m).symm

include hc hρ in
/-- **The fixed elements generate the module.** -/
theorem span_fixed : Submodule.span R {m : M | ∀ g, ρ g m = m} = ⊤ := by
  have hmem (F : regularMaps E M) : (fun x => ρ x (F.1 x⁻¹)) ∈ regularMaps E M := by
    induction F using regular_induction with
    | smul_vec f m =>
      convert smul_mem_regularMaps (hc.inv_mem f f.2) (hρ.regular m) using 2 with x
      exact map_smul (ρ x) _ _
    | add F₁ F₂ h₁ h₂ =>
      convert add_mem h₁ h₂ using 1
      exact funext fun x => map_add (ρ x) _ _
  have key (F : regularMaps E M) :
      value c ⟨_, hmem F⟩ ∈ Submodule.span R {m : M | ∀ g, ρ g m = m} := by
    induction F using regular_induction with
    | smul_vec f m =>
      rw [value_smul c ⟨_, smul_vec_mem_regularMaps (hc.inv_mem f f.2) (1 : R)⟩ (orbit hρ m)
        fun x => ?_]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span fun g => rep_retract hc hρ g m)
      · show ρ x ((f : G → ℂ) x⁻¹ • m) = ((f : G → ℂ) x⁻¹ • (1 : R)) • ρ x m
        rw [map_smul, smul_assoc, one_smul]
    | add F₁ F₂ h₁ h₂ =>
      rw [value_eq_add c _ ⟨_, hmem F₁⟩ ⟨_, hmem F₂⟩ fun x => map_add (ρ x) _ _]
      exact add_mem h₁ h₂
  refine eq_top_iff.2 fun m _ => ?_
  have := key (orbit hρ m)
  rwa [value_const c _ m fun x => ?_] at this
  show ρ x (ρ x⁻¹ m) = m
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

include hc hρ in
/-- A module whose fixed elements vanish is zero. -/
theorem eq_zero_of_fixed (h : ∀ m, (∀ g, ρ g m = m) → m = 0) (m : M) : m = 0 := by
  have hm : m ∈ Submodule.span R {m : M | ∀ g, ρ g m = m} := span_fixed hc hρ ▸ Submodule.mem_top
  have h0 : Submodule.span R {m : M | ∀ g, ρ g m = m} ≤ ⊥ := Submodule.span_le.2 fun x hx => h x hx
  exact (Submodule.mem_bot R).1 (h0 hm)

omit [IsScalarTower ℂ R M'] in
include hc hρ in
/-- An equivariant map is injective if it is on the fixed elements. -/
theorem injective_of_fixed (φ : M →ₗ[R] M') (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))
    (h : ∀ m, (∀ g, ρ g m = m) → φ m = 0 → m = 0) : Function.Injective φ := by
  have hstable (g : G) (m : LinearMap.ker φ) : ρ g m ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, hφ, LinearMap.mem_ker.1 m.2, map_zero]
  let κ : Representation ℂ G (LinearMap.ker φ) :=
    { toFun := fun g =>
        { toFun := fun m => ⟨ρ g m, hstable g m⟩
          map_add' := fun _ _ => Subtype.ext (map_add (ρ g) _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul (ρ g) _ _) }
      map_one' := LinearMap.ext fun m => Subtype.ext (by simp)
      map_mul' := fun g h => LinearMap.ext fun m => Subtype.ext (by simp) }
  have hκ : IsSemilinear E τ κ :=
    ⟨fun m => codRestrict_mem_regularMaps (U := (LinearMap.ker φ).restrictScalars ℂ)
      (hρ.regular m) fun g => hstable g m, fun g r m => Subtype.ext (hρ.rep_smul g r m)⟩
  refine (injective_iff_map_eq_zero φ).2 fun m hm => ?_
  exact congrArg Subtype.val (eq_zero_of_fixed hc hκ
    (fun x hx => Subtype.ext (h x (fun g => congrArg Subtype.val (hx g)) x.2)) ⟨m, hm⟩)

omit [Module ℂ M] [IsScalarTower ℂ R M] in
include hc hρ' in
/-- A linear map is surjective if its values include the fixed elements. -/
theorem surjective_of_fixed (φ : M →ₗ[R] M')
    (h : ∀ m', (∀ g, ρ' g m' = m') → ∃ m, φ m = m') : Function.Surjective φ := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)
  rw [← span_fixed hc hρ']
  exact Submodule.span_le.2 fun m' hm' => h m' hm'

end Fixed

/-! ### Base change from the fixed ring -/

section BaseChange

variable {G : Type*} [Group G] {E : Subalgebra ℂ (G → ℂ)} {A R : Type*} [CommRing A] [Algebra ℂ A]
  [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R]
  {N : Type*} [AddCommGroup N] [Module A N]
  {τ : Representation ℂ G R} {c : E →ₐ[ℂ] R} (hc : IsEquivariantPoint τ c)
  (hτ : IsSemilinear E τ τ)

include hc hτ in
/-- The fixed elements of the base change of a module over the fixed functions come from it. -/
theorem exists_tmul_eq_of_fixed (hA : ∀ r : R, (∀ g, τ g r = r) → r ∈ Set.range (algebraMap A R))
    {κ : Representation ℂ G (R ⊗[A] N)} (hκ : IsSemilinear E τ κ)
    (h : ∀ g (r : R) (x : N), κ g (r ⊗ₜ x) = τ g r ⊗ₜ x) {t : R ⊗[A] N} (ht : ∀ g, κ g t = t) :
    ∃ x : N, (1 : R) ⊗ₜ[A] x = t := by
  rw [← retract_of_fixed (c := c) hκ ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.tmul_zero, map_zero]⟩
  | tmul r x =>
    obtain ⟨a, ha⟩ := hA _ fun g => rep_retract hc hτ g r
    have hφ (s : R) : LinearMap.toSpanSingleton R (R ⊗[A] N) (1 ⊗ₜ x) s = s ⊗ₜ x := by
      rw [LinearMap.toSpanSingleton_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    refine ⟨a • x, ?_⟩
    rw [← hφ r, ← map_retract hτ hκ _ fun g s => ?_, ← ha, hφ, ← TensorProduct.smul_tmul,
      Algebra.smul_def, mul_one]
    rw [hφ, hφ, h]
  | add s t hs ht =>
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := ht
    exact ⟨x + y, by rw [TensorProduct.tmul_add, hx, hy, map_add]⟩

omit [Algebra ℂ A] [IsScalarTower ℂ A R] in
include hc hτ in
/-- A module over the fixed functions embeds in its base change. -/
theorem injective_one_tmul (hA : ∀ r : R, (∀ g, τ g r = r) ↔ r ∈ Set.range (algebraMap A R))
    (hinj : Function.Injective (algebraMap A R)) :
    Function.Injective fun x : N => (1 : R) ⊗ₜ[A] x := by
  choose p hp using fun r : R => (hA _).1 fun g => rep_retract hc hτ g r
  let P : R →ₗ[A] A :=
    { toFun := p
      map_add' := fun r s => hinj (by rw [map_add, hp, hp, hp, map_add])
      map_smul' := fun a r => hinj (by
        rw [hp, Algebra.smul_def, ← smul_eq_mul, retract_smul hτ hτ,
          retract_of_fixed hτ ((hA _).2 ⟨a, rfl⟩), RingHom.id_apply, smul_eq_mul, smul_eq_mul,
          map_mul, hp]) }
  have h1 : P 1 = 1 := hinj ((hp 1).trans
    ((retract_of_fixed hτ ((hA 1).2 ⟨1, map_one _⟩)).trans (map_one _).symm))
  intro x y hxy
  have h := congrArg (fun t => TensorProduct.lid A N (P.rTensor N t)) hxy
  simpa [h1] using h

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M] [Module A M]
  [IsScalarTower A R M] {ρ : Representation ℂ G M} (hρ : IsSemilinear E τ ρ)

include hc hτ hρ in
/-- **Descent.** A module with a semilinear action is the base change of its fixed part. -/
theorem isBaseChange (hA : ∀ r : R, (∀ g, τ g r = r) ↔ r ∈ Set.range (algebraMap A R))
    {ι : N →ₗ[A] M} (hι : Function.Injective ι) (hN : ∀ m, (∀ g, ρ g m = m) ↔ m ∈ Set.range ι) :
    IsBaseChange R ι := by
  let : Module ℂ N := Module.compHom N (algebraMap ℂ A)
  have : IsScalarTower ℂ A N := ⟨fun z a x => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let κ : Representation ℂ G (R ⊗[A] N) :=
    EquivariantTensor.rep (ρ := τ) (τ := (1 : Representation ℂ G N)) (α := fun _ a => a)
      (fun g a r => by
        rw [Algebra.smul_def, ← smul_eq_mul, hτ.rep_smul, (hA _).2 ⟨a, rfl⟩ g, smul_eq_mul,
          ← Algebra.smul_def]) fun _ _ _ => rfl
  have hκ : IsSemilinear E τ κ :=
    ⟨EquivariantTensor.rep_mem_regularMaps _ _ hτ.regular fun x => const_mem_regularMaps x,
      EquivariantTensor.rep_smul _ _ fun g r s => hτ.rep_smul g r s⟩
  have hκ' (g : G) (r : R) (x : N) : κ g (r ⊗ₜ x) = τ g r ⊗ₜ x := rfl
  suffices h : Function.Bijective (ι.liftBaseChange R) from
    IsBaseChange.of_equiv (LinearEquiv.ofBijective _ h) fun x => one_smul R (ι x)
  constructor
  · refine injective_of_fixed hc hκ (ρ' := ρ) _ (fun g t => ?_) fun t ht h0 => ?_
    · induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        rw [hκ', LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, hρ.rep_smul,
          (hN _).2 ⟨x, rfl⟩ g]
      | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]
    · obtain ⟨x, rfl⟩ := exists_tmul_eq_of_fixed hc hτ (fun r => (hA r).1) hκ hκ' ht
      rw [LinearMap.liftBaseChange_tmul, one_smul] at h0
      rw [hι (h0.trans (map_zero ι).symm), TensorProduct.tmul_zero]
  · refine surjective_of_fixed hc hρ _ fun m hm => ?_
    obtain ⟨x, rfl⟩ := (hN m).1 hm
    exact ⟨1 ⊗ₜ x, by rw [LinearMap.liftBaseChange_tmul, one_smul]⟩

variable {M' : Type*} [AddCommGroup M'] [Module ℂ M'] [Module R M'] [IsScalarTower ℂ R M']
  [Module A M'] [IsScalarTower A R M'] {ρ' : Representation ℂ G M'} (hρ' : IsSemilinear E τ ρ')
  {N' : Type*} [AddCommGroup N'] [Module A N']

omit [Algebra ℂ A] [IsScalarTower ℂ A R] in
include hc hρ hρ' in
/-- The fixed part of a localisation at fixed functions is the localisation of the fixed part. -/
theorem isLocalizedModule_fixed (hA : ∀ g (a : A), τ g (algebraMap A R a) = algebraMap A R a)
    {ι : N →ₗ[A] M} (hN : ∀ m, (∀ g, ρ g m = m) ↔ m ∈ Set.range ι) (hι : Function.Injective ι)
    {ι' : N' →ₗ[A] M'} (hN' : ∀ m, (∀ g, ρ' g m = m) ↔ m ∈ Set.range ι')
    (hι' : Function.Injective ι') (S : Submonoid A) (φ : M →ₗ[R] M')
    (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m)) [IsLocalizedModule (S.map (algebraMap A R)) φ]
    {ψ : N →ₗ[A] N'} (hψ : ∀ x, ι' (ψ x) = φ (ι x)) : IsLocalizedModule S ψ := by
  have hs (s : S) : algebraMap A R s ∈ S.map (algebraMap A R) := ⟨s, s.2, rfl⟩
  have hb (s : S) : Function.Bijective fun m : M' => (s : A) • m := by
    have h := (Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units φ ⟨_, hs s⟩)
    rwa [show (fun m : M' => (s : A) • m) = algebraMap R (Module.End R M') (algebraMap A R s) from
      funext fun m => (algebraMap_smul R (s : A) m).symm]
  have hrep (g : G) (a : A) (m : M') : ρ' g (a • m) = a • ρ' g m := by
    rw [← algebraMap_smul R, hρ'.rep_smul, hA, algebraMap_smul]
  refine ⟨fun s => (Module.End.isUnit_iff _).2 ⟨fun x y h => ?_, fun x => ?_⟩, fun x => ?_,
    fun {x y} h => ?_⟩
  · refine hι' ((hb s).1 ?_)
    simpa using congrArg ι' h
  · obtain ⟨m, hm : (s : A) • m = ι' x⟩ := (hb s).2 (ι' x)
    obtain ⟨y, rfl⟩ := (hN' m).1 fun g => (hb s).1 (by
      show (s : A) • ρ' g m = (s : A) • m
      rw [← hrep, hm, (hN' _).2 ⟨x, rfl⟩ g])
    exact ⟨y, hι' (by simpa using hm)⟩
  · obtain ⟨⟨m, ⟨_, s, hs', rfl⟩⟩, hm⟩ := IsLocalizedModule.surj (S.map (algebraMap A R)) φ (ι' x)
    obtain ⟨y, hy⟩ := (hN _).1 fun g => rep_retract hc hρ g m
    refine ⟨⟨y, ⟨s, hs'⟩⟩, hι' ?_⟩
    have hm : algebraMap A R s • ι' x = φ m := hm
    rw [hψ, hy, map_retract hρ hρ' φ hφ, ← hm, retract_of_fixed hρ' fun g => ?_]
    · exact (map_smul ι' s x).trans (algebraMap_smul R s _).symm
    · rw [algebraMap_smul, hrep, (hN' _).2 ⟨x, rfl⟩ g]
  · obtain ⟨⟨_, s, hs', rfl⟩, h⟩ := IsLocalizedModule.exists_of_eq (S := S.map (algebraMap A R))
      (f := φ) (x₁ := ι x) (x₂ := ι y) (by rw [← hψ, ← hψ, h])
    have h : algebraMap A R s • ι x = algebraMap A R s • ι y := h
    refine ⟨⟨s, hs'⟩, hι ?_⟩
    rw [algebraMap_smul, algebraMap_smul] at h
    exact (map_smul ι s x).trans (h.trans (map_smul ι s y).symm)

end BaseChange

end MatrixFactorization.FreeDescent
