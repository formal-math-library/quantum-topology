import Canon.Lemmas.RingTheory.GradedBimodCat.FinitelyGenerated
import Canon.RepresentationTheory.Soergel.GradedBimodule
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Graded bimodules as graded modules over `R ⊗ Rᵐᵒᵖ`

For a commutative algebra `R` over a commutative ring `k`, graded by submodules, a graded
module over `R ⊗ Rᵐᵒᵖ`, the tensor product over `k`, is a graded bimodule: `r` acts on the left
as `r ⊗ 1` and on the right as `1 ⊗ r`. This is a full and faithful functor from
`GradedBimodule 𝒜` to `GradedBimodCat 𝒜`, whose image consists of the graded bimodules on which
the elements of `k` act in the same way on the two sides, up to isomorphism; it matches the
finitely generated graded bimodules with the finitely generated modules over `R ⊗ Rᵐᵒᵖ`.
-/

open CategoryTheory MulOpposite TensorProduct

namespace GradedBimodCat

universe u

variable {k : Type*} {R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- An additive map between modules over `R ⊗ Rᵐᵒᵖ` that commutes with the elements `r ⊗ 1` and
`1 ⊗ r` commutes with all elements. -/
theorem map_tensor_smul {N₁ N₂ : Type*} [AddCommGroup N₁] [Module (R ⊗[k] Rᵐᵒᵖ) N₁]
    [AddCommGroup N₂] [Module (R ⊗[k] Rᵐᵒᵖ) N₂] (φ : N₁ →+ N₂)
    (h₁ : ∀ (r : R) m, φ ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • m) = (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • φ m)
    (h₂ : ∀ (r : R) m, φ (((1 : R) ⊗ₜ[k] op r) • m) = ((1 : R) ⊗ₜ[k] op r) • φ m)
    (t : R ⊗[k] Rᵐᵒᵖ) (m : N₁) : φ (t • m) = t • φ m := by
  induction t using TensorProduct.induction_on with
  | zero => rw [zero_smul (R ⊗[k] Rᵐᵒᵖ) m, zero_smul (R ⊗[k] Rᵐᵒᵖ) (φ m), map_zero]
  | tmul a b =>
    have e : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[k] op b.unop) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_unop]
    rw [e, mul_smul, mul_smul, h₁, h₂]
  | add x y hx hy => rw [add_smul, add_smul, map_add, hx, hy]

/-- A module over `R ⊗ Rᵐᵒᵖ` is finitely generated exactly when some finite set of its elements
lies in no proper additive subgroup stable under the elements `r ⊗ 1` and `1 ⊗ r`. -/
theorem finite_tensor_iff {N : Type*} [AddCommGroup N] [Module (R ⊗[k] Rᵐᵒᵖ) N] :
    Module.Finite (R ⊗[k] Rᵐᵒᵖ) N ↔ ∃ S : Finset N, ∀ K : AddSubgroup N, (∀ s ∈ S, s ∈ K) →
      (∀ (r : R), ∀ x ∈ K, (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • x ∈ K) →
      (∀ (r : R), ∀ x ∈ K, ((1 : R) ⊗ₜ[k] op r) • x ∈ K) → K = ⊤ := by
  constructor
  · rintro ⟨⟨S, hS⟩⟩
    refine ⟨S, fun K h₀ h₁ h₂ => ?_⟩
    let K' : Submodule (R ⊗[k] Rᵐᵒᵖ) N :=
      { K with
        smul_mem' := fun t x hx => by
          change t • x ∈ K
          induction t using TensorProduct.induction_on with
          | zero => rw [zero_smul (R ⊗[k] Rᵐᵒᵖ) x]; exact zero_mem K
          | tmul a b =>
            have e : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[k] op b.unop) := by
              rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_unop]
            rw [e, mul_smul]
            exact h₁ a _ (h₂ b.unop _ hx)
          | add y z hy hz => rw [add_smul]; exact add_mem hy hz }
    have h : K' = ⊤ := top_le_iff.1 (hS ▸ Submodule.span_le.2 fun s hs => h₀ s hs)
    exact (AddSubgroup.eq_top_iff' K).2 fun x => (h ▸ Submodule.mem_top : x ∈ K')
  · rintro ⟨S, hS⟩
    refine ⟨⟨S, ?_⟩⟩
    have h := hS (Submodule.span (R ⊗[k] Rᵐᵒᵖ) (S : Set N)).toAddSubgroup
      (fun s hs => Submodule.subset_span hs) (fun r x hx => Submodule.smul_mem _ _ hx)
      (fun r x hx => Submodule.smul_mem _ _ hx)
    exact Submodule.toAddSubgroup_injective (h.trans Submodule.top_toAddSubgroup.symm)

/-- For a finitely generated commutative algebra `R` over a Noetherian ring `k`, the ring
`R ⊗ Rᵐᵒᵖ` is Noetherian. -/
theorem isNoetherianRing_tensor_op [IsNoetherianRing k] [Algebra.FiniteType k R] :
    IsNoetherianRing (R ⊗[k] Rᵐᵒᵖ) := by
  have : Algebra.FiniteType k Rᵐᵒᵖ := Algebra.FiniteType.equiv ‹_› (AlgEquiv.toOpposite k R)
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  exact Algebra.FiniteType.isNoetherianRing R (R ⊗[k] Rᵐᵒᵖ)

/-- The symmetric algebra of a finitely generated free module is a finitely generated algebra. -/
theorem finiteType_symmetricAlgebra (k V : Type*) [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] : Algebra.FiniteType k (SymmetricAlgebra k V) :=
  Algebra.FiniteType.equiv inferInstance
    (SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis k V)).symm

variable {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜]

/-- A graded module over `R ⊗ Rᵐᵒᵖ` as a graded bimodule: `r` acts on the left as `r ⊗ 1` and
on the right as `1 ⊗ r`, with the same pieces. -/
def ofGradedBimodule (M : GradedBimodule.{u, u} 𝒜) : GradedBimodCat 𝒜 :=
  letI : Module R M.bimod :=
    Module.compHom M.bimod (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] Rᵐᵒᵖ)
  letI : Module Rᵐᵒᵖ M.bimod :=
    Module.compHom M.bimod (Algebra.TensorProduct.includeRight : Rᵐᵒᵖ →ₐ[k] R ⊗[k] Rᵐᵒᵖ).toRingHom
  { carrier := M.bimod
    smulCommClass := ⟨fun r s m => by
      change (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • ((1 : R) ⊗ₜ[k] s) • m =
        ((1 : R) ⊗ₜ[k] s) • (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • m
      rw [smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, mul_one, one_mul]⟩
    piece := M.grading
    isGrading := ⟨M.isGrading.isInternal, fun hr hm => M.isGrading.left_mem hr hm,
      fun {i j r m} hr hm => by
        rw [add_comm]
        exact M.isGrading.right_mem hr hm⟩ }

/-- The elements of a graded module over `R ⊗ Rᵐᵒᵖ` as elements of its graded bimodule. -/
def ofGradedBimoduleEquiv (M : GradedBimodule.{u, u} 𝒜) :
    M.bimod ≃+ (ofGradedBimodule M).carrier :=
  AddEquiv.refl _

/-- On the graded bimodule of a graded module over `R ⊗ Rᵐᵒᵖ`, `r` acts on the left as
`r ⊗ 1`. -/
theorem smul_ofGradedBimoduleEquiv (M : GradedBimodule.{u, u} 𝒜) (r : R) (x : M.bimod) :
    r • ofGradedBimoduleEquiv M x = ofGradedBimoduleEquiv M ((r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • x) :=
  rfl

/-- On the graded bimodule of a graded module over `R ⊗ Rᵐᵒᵖ`, `r` acts on the right as
`1 ⊗ r`. -/
theorem op_smul_ofGradedBimoduleEquiv (M : GradedBimodule.{u, u} 𝒜) (r : R) (x : M.bimod) :
    op r • ofGradedBimoduleEquiv M x = ofGradedBimoduleEquiv M (((1 : R) ⊗ₜ[k] op r) • x) :=
  rfl

/-- The graded bimodule of a graded module over `R ⊗ Rᵐᵒᵖ` has the same pieces. -/
theorem ofGradedBimoduleEquiv_mem_piece_iff (M : GradedBimodule.{u, u} 𝒜) (d : ℤ)
    (x : M.bimod) : ofGradedBimoduleEquiv M x ∈ (ofGradedBimodule M).piece d ↔ x ∈ M.grading d :=
  Iff.rfl

/-- The elements of `k` act in the same way on the two sides of a graded module over
`R ⊗ Rᵐᵒᵖ`. -/
theorem ofGradedBimodule_central (M : GradedBimodule.{u, u} 𝒜) (c : k)
    (x : (ofGradedBimodule M).carrier) :
    algebraMap k R c • x = op (algebraMap k R c) • x := by
  obtain ⟨x, rfl⟩ := (ofGradedBimoduleEquiv M).surjective x
  rw [smul_ofGradedBimoduleEquiv, op_smul_ofGradedBimoduleEquiv]
  have h : algebraMap k R c ⊗ₜ[k] (1 : Rᵐᵒᵖ) = (1 : R) ⊗ₜ[k] op (algebraMap k R c) := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rfl
  rw [h]

/-- A morphism of graded modules over `R ⊗ Rᵐᵒᵖ` as a morphism of graded bimodules. -/
def ofGradedBimoduleMap {M N : GradedBimodule.{u, u} 𝒜} (f : M ⟶ N) :
    ofGradedBimodule M ⟶ ofGradedBimodule N :=
  ⟨f.hom.hom.toAddMonoidHom, fun r (m : M.bimod) => map_smul f.hom.hom (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) m,
    fun r (m : M.bimod) => map_smul f.hom.hom ((1 : R) ⊗ₜ[k] op r) m, fun _ _ hm => f.map_mem hm⟩

variable (𝒜)

/-- The functor from the graded modules over `R ⊗ Rᵐᵒᵖ` to the graded bimodules. -/
def ofGradedBimoduleFunctor : GradedBimodule.{u, u} 𝒜 ⥤ GradedBimodCat 𝒜 where
  obj M := ofGradedBimodule M
  map f := ofGradedBimoduleMap f

instance : (ofGradedBimoduleFunctor 𝒜).Faithful :=
  ⟨fun {M N} _ _ h => GradedBimodule.Hom.ext (ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun t : ofGradedBimodule M ⟶ ofGradedBimodule N => t.1 x) h))⟩

instance : (ofGradedBimoduleFunctor 𝒜).Full :=
  ⟨fun {M N} g => ⟨⟨ModuleCat.ofHom
    { toFun := g.1
      map_add' := map_add g.1
      map_smul' := map_tensor_smul (N₁ := M.bimod) (N₂ := N.bimod) g.1 g.2.1 g.2.2.1 },
    fun {i m} hm => g.2.2.2 i m hm⟩, rfl⟩⟩

variable {𝒜}

/-- A graded bimodule on which the elements of `k` act in the same way on the two sides is a
module over `R ⊗ Rᵐᵒᵖ`, on which `r ⊗ 1` acts as `r` on the left and `1 ⊗ r` as `r` on the
right. -/
theorem exists_module_tensor (X : GradedBimodCat 𝒜)
    (hX : ∀ (c : k) (x : X.carrier), algebraMap k R c • x = op (algebraMap k R c) • x) :
    ∃ _ : Module (R ⊗[k] Rᵐᵒᵖ) X.carrier,
      (∀ (r : R) (x : X.carrier), (r ⊗ₜ[k] (1 : Rᵐᵒᵖ)) • x = r • x) ∧
      ∀ (r : R) (x : X.carrier), ((1 : R) ⊗ₜ[k] op r) • x = op r • x := by
  let _ : Module k X.carrier := Module.compHom X.carrier (algebraMap k R)
  have : IsScalarTower k R X.carrier := ⟨fun c r x => by
    change (c • r) • x = algebraMap k R c • r • x
    rw [Algebra.smul_def, mul_smul]⟩
  have : IsScalarTower k Rᵐᵒᵖ X.carrier := ⟨fun c b x => by
    change (c • b) • x = algebraMap k R c • b • x
    have e : c • b = op (algebraMap k R c) * b := by
      rw [Algebra.smul_def]
      rfl
    rw [e, mul_smul, hX]⟩
  exact ⟨TensorProduct.Algebra.module, fun r x => by
    rw [TensorProduct.Algebra.smul_def, one_smul], fun r x => by
    rw [TensorProduct.Algebra.smul_def, one_smul]⟩

/-- A graded bimodule on which the elements of `k` act in the same way on the two sides is, up
to isomorphism, a graded module over `R ⊗ Rᵐᵒᵖ`. -/
theorem exists_iso_ofGradedBimodule (X : GradedBimodCat 𝒜)
    (hX : ∀ (c : k) (x : X.carrier), algebraMap k R c • x = op (algebraMap k R c) • x) :
    ∃ M : GradedBimodule.{u, u} 𝒜, Nonempty (ofGradedBimodule M ≅ X) := by
  obtain ⟨_, hl, hr⟩ := exists_module_tensor X hX
  refine ⟨⟨ModuleCat.of (R ⊗[k] Rᵐᵒᵖ) X.carrier, X.piece, ⟨X.isGrading.1, fun hr' hm => ?_,
    fun {i j r m} hr' hm => ?_⟩⟩, ⟨isoOfAddEquiv (AddEquiv.refl X.carrier) (fun r y => hl r y)
      (fun r y => hr r y) fun d y => Iff.rfl⟩⟩
  · rw [hl]
    exact X.isGrading.2.1 hr' hm
  · rw [hr, add_comm]
    exact X.isGrading.2.2 hr' hm

/-- When `R ⊗ Rᵐᵒᵖ` is a Noetherian ring, the graded sub-bimodules of a finitely generated
graded bimodule on which the elements of `k` act in the same way on the two sides are finitely
generated. -/
theorem finitelyGenerated_sub_of_isNoetherianRing [IsNoetherianRing (R ⊗[k] Rᵐᵒᵖ)]
    (X : GradedBimodCat 𝒜)
    (hc : ∀ (c : k) (x : X.carrier), algebraMap k R c • x = op (algebraMap k R c) • x)
    (hX : X.FinitelyGenerated) (K : AddSubgroup X.carrier)
    (h₁ : ∀ (r : R), ∀ x ∈ K, r • x ∈ K) (h₂ : ∀ (r : R), ∀ x ∈ K, op r • x ∈ K)
    (h₃ : ∀ i, ∀ x ∈ K, X.proj i x ∈ K) : (X.sub K h₁ h₂ h₃).FinitelyGenerated := by
  obtain ⟨_, hl, hr⟩ := exists_module_tensor X hc
  have hfin : Module.Finite (R ⊗[k] Rᵐᵒᵖ) X.carrier := finite_tensor_iff.2 (by
    obtain ⟨S, hS⟩ := hX
    exact ⟨S, fun K' h₀ h₁' h₂' => hS K' h₀ (fun r x hx => hl r x ▸ h₁' r x hx)
      (fun r x hx => hr r x ▸ h₂' r x hx)⟩)
  have hN : IsNoetherian (R ⊗[k] Rᵐᵒᵖ) X.carrier := isNoetherian_of_isNoetherianRing_of_finite _ _
  have stab : ∀ K' : AddSubgroup X.carrier, (∀ (r : R), ∀ x ∈ K', r • x ∈ K') →
      (∀ (r : R), ∀ x ∈ K', op r • x ∈ K') → ∀ (t : R ⊗[k] Rᵐᵒᵖ), ∀ x ∈ K', t • x ∈ K' := by
    intro K' h₁' h₂' t x hx
    induction t using TensorProduct.induction_on with
    | zero => rw [zero_smul (R ⊗[k] Rᵐᵒᵖ) x]; exact zero_mem K'
    | tmul a b =>
      have e : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1 : Rᵐᵒᵖ)) * ((1 : R) ⊗ₜ[k] op b.unop) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_unop]
      rw [e, mul_smul, hl, hr]
      exact h₁' a _ (h₂' b.unop _ hx)
    | add y z hy hz => rw [add_smul]; exact add_mem hy hz
  let K₀ : Submodule (R ⊗[k] Rᵐᵒᵖ) X.carrier :=
    { K with smul_mem' := fun t x hx => stab K h₁ h₂ t x hx }
  obtain ⟨S, hS⟩ : K₀.FG := IsNoetherian.noetherian K₀
  refine finitelyGenerated_sub X K h₁ h₂ h₃ S (fun s hs => ?_) (fun K' h₀ h₁' h₂' => ?_)
  · have h : s ∈ K₀ := hS ▸ Submodule.subset_span hs
    exact h
  · let K₀' : Submodule (R ⊗[k] Rᵐᵒᵖ) X.carrier :=
      { K' with smul_mem' := fun t x hx => stab K' h₁' h₂' t x hx }
    have h : K₀ ≤ K₀' := hS ▸ Submodule.span_le.2 fun s hs => h₀ s hs
    exact fun x hx => h hx

/-- The graded bimodules that are, up to isomorphism, graded modules over `R ⊗ Rᵐᵒᵖ` are those
on which the elements of `k` act in the same way on the two sides. -/
theorem essImage_ofGradedBimoduleFunctor_iff (X : GradedBimodCat 𝒜) :
    (ofGradedBimoduleFunctor 𝒜).essImage X ↔
      ∀ (c : k) (x : X.carrier), algebraMap k R c • x = op (algebraMap k R c) • x := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩ c x
    have hx : e.hom.1 (e.inv.1 x) = x := congrArg (fun t : X ⟶ X => t.1 x) e.inv_hom_id
    rw [← hx, ← e.hom.2.1, ← e.hom.2.2.1]
    exact congrArg e.hom.1 (ofGradedBimodule_central M c (e.inv.1 x))
  · intro hX
    obtain ⟨M, ⟨e⟩⟩ := exists_iso_ofGradedBimodule X hX
    exact ⟨M, ⟨e⟩⟩

/-- Over the integers every graded bimodule is a graded module over `R ⊗ Rᵐᵒᵖ`. -/
instance essSurj_ofGradedBimoduleFunctor_int {R : Type u} [CommRing R] (𝒜 : ℤ → Submodule ℤ R)
    [GradedAlgebra 𝒜] : (ofGradedBimoduleFunctor 𝒜).EssSurj :=
  ⟨fun X => (essImage_ofGradedBimoduleFunctor_iff X).2 fun c x => by
    rw [eq_intCast, op_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]⟩

/-- A graded module over `R ⊗ Rᵐᵒᵖ` is finitely generated as a graded bimodule exactly when it
is a finitely generated module. -/
theorem finitelyGenerated_ofGradedBimodule_iff (M : GradedBimodule.{u, u} 𝒜) :
    (ofGradedBimodule M).FinitelyGenerated ↔ Module.Finite (R ⊗[k] Rᵐᵒᵖ) M.bimod :=
  (finite_tensor_iff (N := M.bimod)).symm

end GradedBimodCat
