import Canon.Lemmas.ComplementaryLemmas.FakeMotive.UnitLattice
import Canon.NumberTheory.Motive.FakeMotive
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Complex.Determinant

set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory TensorProduct IsDedekindDomain AlgebraicGroup
open scoped Isocrystal

noncomputable section

namespace ComplementaryLemmas.FakeMotive

section Morphisms

variable {F L : Type u} [Field F] [Field L] [Algebra F L] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
  {E : GaloisGroupExtension L G} {V : Type u} [AddCommGroup V] [Module F V]

/-- `σ(g v) = σ(g) σ(v)` for `g ∈ GL(V)(L)`, `v ∈ V(L)` and `σ ∈ Aut_F(L)`. -/
theorem rTensor_glAction (σ : L ≃ₐ[F] L) (g : (generalLinear (F := F) V).obj (.of F L))
    (x : L ⊗[F] V) : σ.toLinearMap.rTensor V (glAction V L g x) =
      glAction V L (galoisAut L (generalLinear (F := F) V) σ g) (σ.toLinearMap.rTensor V x) := by
  suffices h : ∀ (a : Module.End F V ⊗[F] L), σ.toLinearMap.rTensor V
      (LinearMap.tensorProductEnd F L V (Algebra.TensorProduct.comm F (Module.End F V) L a) x) =
      LinearMap.tensorProductEnd F L V (Algebra.TensorProduct.comm F (Module.End F V) L
        (Algebra.TensorProduct.map (AlgHom.id F _) σ.toAlgHom a)) (σ.toLinearMap.rTensor V x) from
    h g.1
  intro a
  induction a with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul f a =>
    induction x with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b v => exact congrArg (· ⊗ₜ[F] f v) (map_mul σ a b)

/-- `E` acts on `V(L)`: `(e e') · x = e · (e' · x)`. -/
theorem act_mul (ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension) (e e' : E.E)
    (x : L ⊗[F] V) : act ρ (e * e') x = act ρ e (act ρ e' x) := by
  let a : (generalLinear (F := F) V).obj (.of F L) ⋊[galoisAut L (generalLinear V)] (L ≃ₐ[F] L) :=
    ρ.toMonoidHom e
  let b : (generalLinear (F := F) V).obj (.of F L) ⋊[galoisAut L (generalLinear V)] (L ≃ₐ[F] L) :=
    ρ.toMonoidHom e'
  have h : ρ.toMonoidHom (e * e') = a * b := map_mul _ e e'
  change glAction V L (SemidirectProduct.left (ρ.toMonoidHom (e * e')))
    ((SemidirectProduct.right (ρ.toMonoidHom (e * e'))).toLinearMap.rTensor V x) =
    glAction V L a.left (a.right.toLinearMap.rTensor V (glAction V L b.left
      (b.right.toLinearMap.rTensor V x)))
  have h2 : (a * b).right.toLinearMap.rTensor V x =
      a.right.toLinearMap.rTensor V (b.right.toLinearMap.rTensor V x) :=
    (LinearMap.rTensor_comp_apply V a.right.toLinearMap b.right.toLinearMap x)
  rw [h, rTensor_glAction, h2, SemidirectProduct.mul_left, map_mul]
  rfl

/-- An isomorphism of homomorphisms `ρ → ρ'`, `ρ'(e) = g ρ(e) g⁻¹`, is a morphism of
representations. -/
theorem glAction_mem_morphisms {ρ ρ' : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension}
    (t : GaloisGroupExtension.Hom.TwoCell ρ ρ') :
    (glAction V L t.g).toLinearMap ∈ morphisms ρ ρ' := by
  intro e x
  let a : (generalLinear (F := F) V).obj (.of F L) ⋊[galoisAut L (generalLinear V)] (L ≃ₐ[F] L) :=
    ρ.toMonoidHom e
  let b : (generalLinear (F := F) V).obj (.of F L) ⋊[galoisAut L (generalLinear V)] (L ≃ₐ[F] L) :=
    ρ'.toMonoidHom e
  have h : b = SemidirectProduct.inl t.g * a * (SemidirectProduct.inl t.g)⁻¹ := t.conj e
  have h1 : b.left = t.g * a.left * galoisAut L (generalLinear V) a.right t.g⁻¹ := by
    simp [h]
  have h2 : b.right = a.right := by
    simp [h]
  change glAction V L t.g (glAction V L a.left (a.right.toLinearMap.rTensor V x)) =
    glAction V L b.left (b.right.toLinearMap.rTensor V (glAction V L t.g x))
  have h3 : galoisAut L (generalLinear V) a.right t.g⁻¹ *
      galoisAut L (generalLinear V) a.right t.g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [h1, h2, rTensor_glAction, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, ← map_mul,
    ← map_mul, mul_assoc (t.g * a.left), h3, mul_one]

end Morphisms

end ComplementaryLemmas.FakeMotive

namespace FakeMotive

section Ladic

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]
  {F' L' : Type u} [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
  [IsScalarTower F F' L']

/-- `Γ` fixes the scalars `F ⊆ GL(V)(L')`. -/
lemma galoisAut_scalar (σ : L' ≃ₐ[F] L') (c : Fˣ) :
    galoisAut L' (generalLinear (F := F) V) σ
      (Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom c) =
      Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom c := by
  apply Units.ext
  change Algebra.TensorProduct.map (AlgHom.id F (Module.End F V)) σ.toAlgHom
    (algebraMap F _ (c : F)) = algebraMap F _ (c : F)
  exact AlgHom.commutes _ _

/-- The section `τ ↦ (χ(τ), τ)` of `E_V(ℓ)` by scalars, for a character `χ : Γ' → Fˣ`. -/
def scalarSection (χ : (L' ≃ₐ[F'] L') →* Fˣ) :
    (L' ≃ₐ[F'] L') →* localSplitGL (F := F) V F' L' where
  toFun τ := ⟨Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom (χ τ), τ⟩
  map_one' := SemidirectProduct.ext ((congrArg (Units.map _) (map_one χ)).trans (map_one _)) rfl
  map_mul' σ τ := SemidirectProduct.ext
    (((congrArg (Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom)
      (map_mul χ σ τ)).trans (map_mul _ _ _)).trans (congrArg
        (Units.map (algebraMap F (Module.End F V ⊗[F] L')).toMonoidHom (χ σ) * ·)
        (galoisAut_scalar V (AlgEquiv.restrictScalarsHom F σ) (χ τ)).symm)) rfl

/-- The character `det : Aut_ℝ(ℂ) → ℝˣ`, `det c = -1`. -/
def detChar : (ℂ ≃ₐ[ℝ] ℂ) →* ℝˣ :=
  (LinearMap.det.comp (AlgEquiv.toLinearMapHom ℝ ℂ)).toHomUnits

/-- `det c = -1` for complex conjugation `c`. -/
theorem detChar_conjAe : detChar Complex.conjAe = -1 := by
  ext
  simp only [detChar, MonoidHom.coe_toHomUnits, MonoidHom.coe_comp, Function.comp_apply,
    Units.val_neg, Units.val_one]
  exact Complex.det_conjAe

end Ladic

section Isocrystal

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]
  (p : ℕ) [Fact p.Prime] (k : Type u) [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
  [Algebra F K(p, k)] (hσ : ∀ c : F, WittVector.FractionRing.frobenius p k
    (algebraMap F K(p, k) c) = algebraMap F K(p, k) c)

omit [IsDomain k] in
/-- The Frobenius of `D(ρ)` on `1 ⊗ v` is `b (1 ⊗ v)`: `b` is applied after `σ ⊗ 1`, and is `b`
itself (not `b⁻¹`).
Catalogue: nt-con-isocrystal-d-attached-to-a-fake-motive. -/
theorem isocrystal_frob_one_tmul (b : (generalLinear (F := F) V).obj (.of F K(p, k))) (v : V) :
    WittVector.Isocrystal.frob (self := isocrystal V p k hσ b) (1 ⊗ₜ v) =
      glAction V K(p, k) b (1 ⊗ₜ v) := by
  show glAction V K(p, k) b (frobeniusTensor V p k hσ (1 ⊗ₜ v)) = _
  rw [frobeniusTensor_tmul, map_one]

omit [IsDomain k] in
/-- For `b = 1`, `D(ρ)` is `K₀ ⊗ V` with Frobenius `σ ⊗ 1` (the unit-root isocrystal).
Catalogue: nt-con-isocrystal-d-attached-to-a-fake-motive. -/
theorem isocrystal_one_frob_tmul (c : K(p, k)) (v : V) :
    WittVector.Isocrystal.frob (self := isocrystal V p k hσ 1) (c ⊗ₜ v) =
      WittVector.FractionRing.frobenius p k c ⊗ₜ v := by
  show glAction V K(p, k) 1 (frobeniusTensor V p k hσ (c ⊗ₜ v)) = _
  simp only [frobeniusTensor_tmul, map_one, LinearEquiv.coe_one, id_eq]

end Isocrystal

section Adelic

/-- An element of `𝔸_f^p` is integral at all but finitely many primes `ℓ ≠ p`.
Catalogue: nt-con-prime-to-p-adelic-module-v-f-p-of-a-fake-motive. -/
theorem primeToFiniteAdeleRing_eventually_mem (p : HeightOneSpectrum ℤ)
    (x : PrimeToFiniteAdeleRing ℤ ℚ p) :
    ∀ᶠ v in Filter.cofinite, x v ∈ v.1.adicCompletionIntegers ℚ :=
  x.2

/-- `𝔸_f^p` itself is `V_f^p` of the family `ℚ_ℓ` (the unit motive), through
`ℚ_ℓ ⊗_{𝔸_f^p} 𝔸_f^p ≅ ℚ_ℓ`.
Catalogue: nt-con-prime-to-p-adelic-module-v-f-p-of-a-fake-motive. -/
theorem nonempty_primeToAdelicModule_self (p : HeightOneSpectrum ℤ) :
    Nonempty (PrimeToAdelicModule p (PrimeToFiniteAdeleRing ℤ ℚ p)
      (fun v => v.1.adicCompletion ℚ)) :=
  ⟨{ free := Module.Free.self _
     finite := Module.Finite.self _
     baseChange := fun v =>
      letI := (RestrictedProduct.evalRingHom _ v :
        PrimeToFiniteAdeleRing ℤ ℚ p →+* v.1.adicCompletion ℚ).toAlgebra
      AlgebraTensorModule.rid _ _ _ }⟩

/-- The prime `(n)` of `ℤ`, for a prime number `n`, as a height-one prime. -/
def heightOneSpectrumOfPrime (n : ℕ) (hn : n.Prime) : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(n : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hn.ne_zero)).2
    (Nat.prime_iff_prime_int.1 hn), by
      simp only [ne_eq, Ideal.span_singleton_eq_bot, Nat.cast_eq_zero, hn.ne_zero,
        not_false_eq_true]⟩

/-- Every prime `P` of `ℤ` has a prime `v ≠ P` beside it (`(2)` or `(3)`). -/
theorem exists_heightOneSpectrum_ne (P : HeightOneSpectrum ℤ) :
    ∃ v : HeightOneSpectrum ℤ, v ≠ P := by
  by_cases h : heightOneSpectrumOfPrime 2 Nat.prime_two = P
  · refine ⟨heightOneSpectrumOfPrime 3 Nat.prime_three, fun h3 => ?_⟩
    have := congrArg HeightOneSpectrum.asIdeal (h3.trans h.symm)
    simp only [heightOneSpectrumOfPrime, Nat.cast_ofNat, Ideal.span_singleton_eq_span_singleton,
      Int.associated_iff] at this
    omega
  · exact ⟨_, h⟩

/-- The zero module is not `V_f^p` of the unit family `W_ℓ = ℚ_ℓ`: `ℚ_ℓ ⊗_{𝔸_f^p} 0 = 0` is not
isomorphic to `ℚ_ℓ` at any `ℓ ≠ p`.
Catalogue: nt-con-prime-to-p-adelic-module-v-f-p-of-a-fake-motive. -/
theorem isEmpty_primeToAdelicModule_punit (P : HeightOneSpectrum ℤ) :
    IsEmpty (PrimeToAdelicModule P PUnit (fun v => v.1.adicCompletion ℚ)) := by
  refine ⟨fun A => ?_⟩
  obtain ⟨v, hv⟩ := exists_heightOneSpectrum_ne P
  let w : {v : HeightOneSpectrum ℤ // v ≠ P} := ⟨v, hv⟩
  exact one_ne_zero ((A.baseChange w).symm.injective (Subsingleton.elim _ _))

end Adelic

section Integral

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p]
  [PerfectRing k p] {P : HeightOneSpectrum ℤ} {M M' M'' : Type*}
  [AddCommGroup M] [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M]
  [AddCommGroup M'] [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M']
  [AddCommGroup M''] [Module (PrimeToFiniteAdeleRing ℤ ℚ P) M'']
  {W W' W'' : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*}
  [∀ v, AddCommGroup (W v)] [∀ v, Module (v.1.adicCompletion ℚ) (W v)]
  [∀ v, AddCommGroup (W' v)] [∀ v, Module (v.1.adicCompletion ℚ) (W' v)]
  [∀ v, AddCommGroup (W'' v)] [∀ v, Module (v.1.adicCompletion ℚ) (W'' v)]
  {A : PrimeToAdelicModule P M W} {A' : PrimeToAdelicModule P M' W'}
  {A'' : PrimeToAdelicModule P M'' W''}
  {D D' D'' : Type*} [AddCommGroup D] [WittVector.Isocrystal p k D] [AddCommGroup D']
  [WittVector.Isocrystal p k D'] [AddCommGroup D''] [WittVector.Isocrystal p k D'']

/-- `p M ⊆ F M` for a Dieudonné lattice (from `V M ⊆ M`, `V = p F⁻¹`).
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
theorem IntegralStructure.exists_frobenius_eq_p_smul (S : IntegralStructure p k P M W A D) {x : D}
    (hx : x ∈ S.dieudonne) : ∃ y ∈ S.dieudonne, Φ(p, k) y = (p : K(p, k)) • x :=
  ⟨_, S.p_smul_symm_mem x hx, by
    rw [LinearEquiv.map_smulₛₗ, LinearEquiv.apply_symm_apply, map_natCast]⟩

/-- The Tate data is indexed away from the Witt prime only: a prime `P ≠ (p)` of `ℤ` carries no
integral structure (no Dieudonné lattice at `p` beside ℓ-adic data at `ℓ = p`).
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
theorem IntegralStructure.isEmpty_of_asIdeal_ne (h : P.asIdeal ≠ Ideal.span {(p : ℤ)}) :
    IsEmpty (IntegralStructure p k P M W A D) :=
  ⟨fun S => h S.asIdeal_eq⟩

section Hom

variable {L : Type} [Field L] [Algebra ℚ L] {Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*}
  [∀ v, Field (Ωl v)] [∀ v, Algebra L (Ωl v)] [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)]
  {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra K(p, k) Ω] {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
  {E : GaloisGroupExtension L G} {V V' V'' : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup V'] [Module ℚ V'] [AddCommGroup V''] [Module ℚ V'']
  {ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension}
  {ρ' : E.Hom (AffineExtension.splitGL L V').toGaloisGroupExtension}
  {ρ'' : E.Hom (AffineExtension.splitGL L V'').toGaloisGroupExtension}
  {s : ComplementaryLemmas.FakeMotive.LocalSections p k E Ωl Ω}

/-- The identity is a morphism of the integral category.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
theorem IntegralStructure.id_mem_hom (S : IntegralStructure p k P M W A D)
    (c : ComplementaryLemmas.FakeMotive.Comparison s ρ W D) : LinearMap.id ∈ S.hom S c c :=
  show _ ∧ _ ∧ _ from ⟨fun _ _ => rfl,
    fun v x hx => ⟨x, hx, by rw [LinearMap.baseChange_id, LinearMap.id_apply]⟩,
    fun x hx => ⟨x, hx, by rw [LinearMap.baseChange_id, LinearMap.id_apply]⟩⟩

/-- Morphisms of the integral category compose.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
theorem IntegralStructure.comp_mem_hom (S : IntegralStructure p k P M W A D)
    (S' : IntegralStructure p k P M' W' A' D') (S'' : IntegralStructure p k P M'' W'' A'' D'')
    {c : ComplementaryLemmas.FakeMotive.Comparison s ρ W D}
    {c' : ComplementaryLemmas.FakeMotive.Comparison s ρ' W' D'}
    {c'' : ComplementaryLemmas.FakeMotive.Comparison s ρ'' W'' D''}
    {f : L ⊗[ℚ] V →ₗ[L] L ⊗[ℚ] V'} {g : L ⊗[ℚ] V' →ₗ[L] L ⊗[ℚ] V''}
    (hf : f ∈ S.hom S' c c') (hg : g ∈ S'.hom S'' c' c'') : g ∘ₗ f ∈ S.hom S'' c c'' := by
  refine (show _ ∧ _ ∧ _ from ⟨fun e x => ?_, fun v x hx => ?_, fun x hx => ?_⟩)
  · rw [LinearMap.comp_apply, hf.1 e x, hg.1 e, LinearMap.comp_apply]
  · obtain ⟨y, hy, h⟩ := hf.2.1 v x hx
    obtain ⟨z, hz, h'⟩ := hg.2.1 v y hy
    exact ⟨z, hz, by rw [h', h, LinearMap.baseChange_comp, LinearMap.comp_apply]⟩
  · obtain ⟨y, hy, h⟩ := hf.2.2 x hx
    obtain ⟨z, hz, h'⟩ := hg.2.2 y hy
    exact ⟨z, hz, by rw [h', h, LinearMap.baseChange_comp, LinearMap.comp_apply]⟩

end Hom

/-- Each Tate lattice `Λ_ℓ` spans `W_ℓ` over `ℚ_ℓ` (from `Λ` spanning `V_f^p` over `𝔸_f^p` and
`ℚ_ℓ ⊗_{𝔸_f^p} V_f^p ≅ W_ℓ`).
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
theorem IntegralStructure.span_tateLattice (S : IntegralStructure p k P M W A D) (v) :
    Submodule.span (v.1.adicCompletion ℚ) (S.tateLattice v : Set (W v)) = ⊤ := by
  let := (RestrictedProduct.evalRingHom _ v :
    PrimeToFiniteAdeleRing ℤ ℚ P →+* v.1.adicCompletion ℚ).toAlgebra
  have h := Submodule.baseChange_span (R := PrimeToFiniteAdeleRing ℤ ℚ P)
    (v.1.adicCompletion ℚ) (S.tate : Set M)
  rw [S.span_tate, Submodule.baseChange_top] at h
  rw [IntegralStructure.tateLattice, Submodule.span_span_of_tower,
    show (fun x : M => A.baseChange v ((1 : v.1.adicCompletion ℚ) ⊗ₜ x)) = A.baseChange v ∘
        TensorProduct.mk (PrimeToFiniteAdeleRing ℤ ℚ P) (v.1.adicCompletion ℚ) M 1 from rfl,
    Set.image_comp, ← LinearEquiv.coe_toLinearMap, ← Submodule.map_span, ← h,
    Submodule.map_top, LinearEquiv.range]

end Integral

section CM

variable {F : Type u} [Field F] (L : Type u) [Field L] [Algebra F L] (E : Type u) [Field E]
  [Algebra F E] (V : Type u) [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- `e ⊗ 1 ∈ T(A)` acts on `V ⊗ A` as `(e ·) ⊗ 1`: `T` acts on `V = H₁(A, ℚ)` covariantly,
through its `E`-module structure (not contragrediently, as on `H¹`).
Catalogue: nt-con-the-fake-abelian-variety-attached-to-an-abelian-variety-of-c. -/
theorem weilRestrictionGmRep_app_includeLeft (A : CommAlgCat.{u} F) (e : Eˣ) :
    Units.val (α := Module.End F V ⊗[F] A) (((weilRestrictionGmRep E V).app A).hom
      (Units.map (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] A).toMonoidHom e)) =
      Algebra.lsmul F F V (e : E) ⊗ₜ 1 :=
  rfl

/-- For a split `φ = splitMap r`, `ofCM` sends `(g, σ)` to `(ρ_V (r g), σ)`: `ρ_V` is applied to the
kernel component after `r`, and the Galois component is kept.
Catalogue: nt-con-the-fake-abelian-variety-attached-to-an-abelian-variety-of-c. -/
theorem ofCM_splitMap_apply {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}
    (r : G ⟶ AlgebraicTorus.weilRestrictionGm E ⋙ forget₂ CommGrpCat GrpCat)
    (g : G.obj (.of F L)) (σ : L ≃ₐ[F] L) :
    (ofCM L E V (P := (AffineExtension.split L G).toGaloisGroupExtension)
      (splitMap L r)).toMonoidHom ⟨g, σ⟩ =
      ⟨((weilRestrictionGmRep E V).app (.of F L)).hom ((r.app (.of F L)).hom g), σ⟩ :=
  rfl

/-- On the kernel, the fake abelian variety `ρ_V ∘ φ` is `ρ_V` applied to the kernel part of `φ`.
Catalogue: nt-con-the-fake-abelian-variety-attached-to-an-abelian-variety-of-c. -/
theorem ofCM_inl {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {P : GaloisGroupExtension L G}
    (φ : P.Hom (AffineExtension.split L
      (AlgebraicTorus.weilRestrictionGm E ⋙ forget₂ CommGrpCat GrpCat)).toGaloisGroupExtension)
    (t : G.obj (.of F L)) :
    (ofCM L E V φ).toMonoidHom (P.seq.inl t) =
      SemidirectProduct.inl (((weilRestrictionGmRep E V).app (.of F L)).hom (φ.kerHom L t)) :=
  (ofCM L E V φ).comm_inl t

end CM

end FakeMotive

namespace FakeMotive

section LocalSectionHelpers

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]
  {F' L' : Type u} [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
  [IsScalarTower F F' L']

/-- The scalar section `τ ↦ (χ(τ), τ)` is a section: its right component is `τ`. -/
theorem rightHom_comp_scalarSection (χ : (L' ≃ₐ[F'] L') →* Fˣ) :
    SemidirectProduct.rightHom.comp (scalarSection V χ) = MonoidHom.id _ :=
  MonoidHom.ext fun _ => rfl

end LocalSectionHelpers

section LocalSectionRows

variable {F : Type u} [Field F] (V : Type u) [AddCommGroup V] [Module F V]
  {F' L' : Type u} [Field F'] [Field L'] [Algebra F F'] [Algebra F' L'] [Algebra F L']
  [IsScalarTower F F' L']

/-- No section of `E_V(ℓ)` over `ℂ/ℝ`, `V = ℝ²`, takes a value `(e, 1)` at complex conjugation
`c`: a homomorphism such as `c ↦ (J ⊗ i, 1)` (`J² = -1`, so `(J ⊗ i)² = 1`) is no `LocalSection`,
while the input type of `ladicSpace` before the section condition admitted it
(not proved here).
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
theorem localSection_conjAe_ne_mk_one (s : LocalSection (F := ℝ) (Fin 2 → ℝ) ℝ ℂ)
    (e : (generalLinear (F := ℝ) (Fin 2 → ℝ)).obj (.of ℝ ℂ)) :
    s.1 Complex.conjAe ≠ ⟨e, 1⟩ := by
  intro h
  have hr := DFunLike.congr_fun s.2 Complex.conjAe
  rw [MonoidHom.comp_apply, h, MonoidHom.id_apply] at hr
  change (1 : ℂ ≃ₐ[ℝ] ℂ) = Complex.conjAe at hr
  have hI := congrArg (fun σ : ℂ ≃ₐ[ℝ] ℂ => (σ Complex.I).im) hr
  norm_num [Complex.conjAe_coe] at hI

/-- For the trivial section `τ ↦ (1, τ)`, every `F`-rational vector `1 ⊗ v` lies in `V_ℓ`. The
statement is posed over `LocalSection`, with the section proof `rightHom ∘ inr = id`.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
theorem one_tmul_mem_ladicSpace_inr_section (v : V) :
    (1 : L') ⊗ₜ[F] v ∈ ladicSpace (F := F) V F' L'
      ⟨SemidirectProduct.inr, SemidirectProduct.rightHom_comp_inr⟩ := by
  simp only [ladicSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus]
  intro τ
  simp only [SemidirectProduct.left_inr, map_one, LinearEquiv.coe_toLinearMap_one,
    LinearMap.restrictScalars_id, LinearMap.id_comp, AlgebraTensorModule.rTensor_tmul,
    AlgEquiv.toLinearMap_apply, LinearMap.id_coe, id_eq]

/-- For the trivial section on `ℂ/ℝ`, `i ⊗ 1 ∉ V_ℓ`: `V_ℓ` is cut out by the Galois twist
(`c(i) = -i`), not only by the cocycle. This follows an example in the source, restated over
`LocalSection` with the section proof `rightHom ∘ inr = id`: complex conjugation moves
`i ⊗ 1` to `-i ⊗ 1`.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
theorem I_tmul_not_mem_ladicSpace_inr_section :
    Complex.I ⊗ₜ[ℝ] (1 : ℝ) ∉ ladicSpace (F := ℝ) ℝ ℝ ℂ
      ⟨SemidirectProduct.inr, SemidirectProduct.rightHom_comp_inr⟩ := by
  simp only [ladicSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus, not_forall]
  refine ⟨Complex.conjAe, fun h => ?_⟩
  simp only [SemidirectProduct.left_inr, map_one, LinearEquiv.coe_toLinearMap_one,
    LinearMap.restrictScalars_id, LinearMap.id_comp, AlgebraTensorModule.rTensor_tmul,
    AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, Complex.conj_I, LinearMap.id_coe,
    id_eq] at h
  have := congrArg (TensorProduct.rid ℝ ℂ) h
  simp only [rid_tmul, one_smul, Complex.ext_iff, Complex.neg_re, Complex.I_re, Complex.neg_im,
    Complex.I_im, neg_zero, true_and] at this
  norm_num1 at this

/-- For the section `τ ↦ (det τ, τ)` on `ℂ/ℝ` (`e_c = -1`), `1 ⊗ 1 ∉ V_ℓ`: the cocycle `e_τ`
twists the Galois invariants. This follows an example in the source, restated over
`LocalSection` with the section proof `rightHom_comp_scalarSection`: complex conjugation
acts on `1 ⊗ 1` through the sign `e_c = -1`.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
theorem one_tmul_not_mem_ladicSpace_det_section :
    (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) ∉ ladicSpace (F := ℝ) ℝ ℝ ℂ
      ⟨scalarSection ℝ detChar, rightHom_comp_scalarSection ℝ detChar⟩ := by
  simp only [ladicSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus, not_forall]
  refine ⟨Complex.conjAe, fun h => ?_⟩
  change LinearMap.tensorProductEnd ℝ ℂ ℝ (Algebra.TensorProduct.comm ℝ (Module.End ℝ ℝ) ℂ
      (algebraMap ℝ _ ((detChar Complex.conjAe : ℝˣ) : ℝ)))
    (Complex.conjAe (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) = (1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ) at h
  rw [AlgEquiv.commutes, detChar_conjAe, Units.val_neg, Units.val_one, map_one] at h
  have h2 := congrArg (TensorProduct.rid ℝ ℂ) h
  rw [map_neg, map_one, map_neg] at h2
  rw [Algebra.TensorProduct.one_def] at h2
  simp only [LinearMap.tensorProductEnd_apply, liftAux_tmul, LinearMap.coe_restrictScalars,
    LinearMap.coe_mk, AddHom.coe_mk, one_smul, LinearMap.baseChangeHom_apply,
    LinearMap.baseChange_one, LinearMap.neg_apply, Module.End.one_apply, map_neg, rid_tmul,
    Complex.ext_iff, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, neg_zero,
    and_true] at h2
  norm_num1 at h2

/-- For the trivial section on `ℂ/ℝ` (`V = ℝ`), `V_ℓ` is the line `ℝ · (1 ⊗ 1)`: the `ℝ`-rational
vectors of `ℂ ⊗_ℝ ℝ ≅ ℂ`.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
theorem ladicSpace_inr_section_eq_span :
    ladicSpace (F := ℝ) ℝ ℝ ℂ ⟨SemidirectProduct.inr, SemidirectProduct.rightHom_comp_inr⟩ =
      Submodule.span ℝ {(1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)} := by
  apply le_antisymm
  · intro v hv
    simp only [ladicSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus] at hv
    have hc := hv Complex.conjAe
    simp only [SemidirectProduct.left_inr, map_one, LinearEquiv.coe_toLinearMap_one,
      LinearMap.restrictScalars_id, LinearMap.id_comp, LinearMap.id_coe, id_eq] at hc
    have hrid : ∀ x : ℂ ⊗[ℝ] ℝ, TensorProduct.rid ℝ ℂ
        (AlgebraTensorModule.rTensor ℝ ℝ Complex.conjAe.toLinearMap x) =
          (starRingEnd ℂ) (TensorProduct.rid ℝ ℂ x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a r =>
        simp [AlgebraTensorModule.rTensor_tmul, Complex.conjAe_coe, Complex.real_smul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    have hconj := (hrid v).symm.trans (congrArg (TensorProduct.rid ℝ ℂ) hc)
    have him : (TensorProduct.rid ℝ ℂ v).im = 0 := by
      have := congrArg Complex.im hconj
      simp only [Complex.conj_im] at this
      linarith
    have hv' : v = (TensorProduct.rid ℝ ℂ v).re • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℝ)) := by
      apply (TensorProduct.rid ℝ ℂ).injective
      rw [map_smul, rid_tmul, one_smul, Complex.real_smul, mul_one]
      exact (Complex.ext (by simp) (by simp [him])).symm
    rw [hv']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, ladicSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus]
    intro τ
    simp only [SemidirectProduct.left_inr, map_one, LinearEquiv.coe_toLinearMap_one,
      LinearMap.restrictScalars_id, LinearMap.id_comp, AlgebraTensorModule.rTensor_tmul,
      AlgEquiv.toLinearMap_apply, LinearMap.id_coe, id_eq]

/-- For the section `τ ↦ (det τ, τ)` on `ℂ/ℝ` (`V = ℝ`, `e_c = -1`), `V_ℓ` is the line
`ℝ · (i ⊗ 1)`: the cocycle turns the `ℝ`-rational line of the trivial section into the imaginary
one.
Catalogue: nt-con-q-vector-space-v-attached-to-a-fake-motive. -/
theorem ladicSpace_det_section_eq_span :
    ladicSpace (F := ℝ) ℝ ℝ ℂ ⟨scalarSection ℝ detChar, rightHom_comp_scalarSection ℝ detChar⟩ =
      Submodule.span ℝ {Complex.I ⊗ₜ[ℝ] (1 : ℝ)} := by
  have hrid : ∀ x : ℂ ⊗[ℝ] ℝ, TensorProduct.rid ℝ ℂ
      (AlgebraTensorModule.rTensor ℝ ℝ Complex.conjAe.toLinearMap x) =
        (starRingEnd ℂ) (TensorProduct.rid ℝ ℂ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a r =>
      simp [AlgebraTensorModule.rTensor_tmul, Complex.conjAe_coe, Complex.real_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  apply le_antisymm
  · intro v hv
    simp only [ladicSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus] at hv
    have hc := hv Complex.conjAe
    change LinearMap.tensorProductEnd ℝ ℂ ℝ (Algebra.TensorProduct.comm ℝ (Module.End ℝ ℝ) ℂ
        (algebraMap ℝ _ ((detChar Complex.conjAe : ℝˣ) : ℝ)))
      (AlgebraTensorModule.rTensor ℝ ℝ Complex.conjAe.toLinearMap v) = v at hc
    rw [AlgEquiv.commutes, detChar_conjAe, Units.val_neg, Units.val_one, map_neg, map_one,
      map_neg, Algebra.TensorProduct.one_def] at hc
    simp only [LinearMap.neg_apply, LinearMap.tensorProductEnd_apply, liftAux_tmul,
      LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
      LinearMap.baseChangeHom_apply, LinearMap.baseChange_one, Module.End.one_apply] at hc
    have hconj := congrArg (TensorProduct.rid ℝ ℂ) hc
    rw [map_neg, hrid] at hconj
    have hre : (TensorProduct.rid ℝ ℂ v).re = 0 := by
      have := congrArg Complex.re hconj
      simp only [Complex.neg_re, Complex.conj_re] at this
      linarith
    have hv' : v = (TensorProduct.rid ℝ ℂ v).im • (Complex.I ⊗ₜ[ℝ] (1 : ℝ)) := by
      apply (TensorProduct.rid ℝ ℂ).injective
      rw [map_smul, rid_tmul, one_smul, Complex.real_smul, mul_comm]
      exact (Complex.ext (by simp [hre]) (by simp)).symm
    rw [hv']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    simp only [SetLike.mem_coe, ladicSpace, Submodule.mem_iInf, LinearMap.mem_eqLocus]
    intro τ
    rcases Complex.real_algHom_eq_id_or_conj τ.toAlgHom with hτ | hτ
    · obtain rfl : τ = 1 := AlgEquiv.ext fun z => AlgHom.congr_fun hτ z
      simp
    · obtain rfl : τ = Complex.conjAe := AlgEquiv.ext fun z => AlgHom.congr_fun hτ z
      apply (TensorProduct.rid ℝ ℂ).injective
      change TensorProduct.rid ℝ ℂ (LinearMap.tensorProductEnd ℝ ℂ ℝ
        (Algebra.TensorProduct.comm ℝ (Module.End ℝ ℝ) ℂ
          (algebraMap ℝ _ ((detChar Complex.conjAe : ℝˣ) : ℝ)))
        (AlgebraTensorModule.rTensor ℝ ℝ Complex.conjAe.toLinearMap
          (Complex.I ⊗ₜ[ℝ] (1 : ℝ)))) = _
      rw [AlgEquiv.commutes, detChar_conjAe, Units.val_neg, Units.val_one, map_neg, map_one,
        map_neg, Algebra.TensorProduct.one_def]
      simp only [LinearMap.neg_apply, LinearMap.tensorProductEnd_apply, liftAux_tmul,
        LinearMap.coe_restrictScalars, LinearMap.coe_mk, AddHom.coe_mk, one_smul,
        LinearMap.baseChangeHom_apply, LinearMap.baseChange_one, Module.End.one_apply]
      rw [map_neg, hrid]
      simp

end LocalSectionRows

end FakeMotive

namespace ComplementaryLemmas.FakeMotive

open WittVector
open _root_.FakeMotive (PrimeToAdelicModule IntegralStructure)

section Trivial

variable {F L : Type u} [Field F] [Field L] [Algebra F L] {G : CommAlgCat.{u} F ⥤ GrpCat.{u}}

/-- The trivial representation of an extension of the Galois group on a vector space. -/
def trivialHom (E : GaloisGroupExtension L G) (V : Type u) [AddCommGroup V] [Module F V] :
    E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension where
  toMonoidHom := SemidirectProduct.inr.comp E.seq.rightHom
  kerHom _ _ _ _ _ := 1
  kerHom_natural _ _ _ _ _ _ _ _ _ _ _ _ := (map_one _).symm
  comm_inl g := (congrArg SemidirectProduct.inr (E.seq.rightHom_inl g)).trans
    ((map_one _).trans (map_one (AffineExtension.splitGL L V).seq.inl).symm)
  comm_rightHom _ := rfl

theorem act_trivialHom (E : GaloisGroupExtension L G) (V : Type u) [AddCommGroup V] [Module F V]
    (e : E.E) (x : L ⊗[F] V) :
    act (trivialHom E V) e x = (E.seq.rightHom e).toLinearMap.rTensor V x := by
  change glAction V L 1 _ = _
  rw [map_one]
  rfl

/-- An endomorphism of the unit object is the multiplication by an element of the base field. -/
theorem exists_eq_smul [IsGalois F L] (E : GaloisGroupExtension L G) {f : L ⊗[F] F →ₗ[L] L ⊗[F] F}
    (hf : f ∈ morphisms (trivialHom E F) (trivialHom E F)) : ∃ q : F, f = q • LinearMap.id := by
  have h1 : f (1 ⊗ₜ 1) = TensorProduct.rid F L (f (1 ⊗ₜ 1)) ⊗ₜ 1 :=
    ((TensorProduct.rid F L).symm_apply_apply _).symm
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := F)
    (TensorProduct.rid F L (f (1 ⊗ₜ 1)))).2 fun σ => by
      obtain ⟨e, rfl, -⟩ := E.natural σ
      have h2 := hf e (1 ⊗ₜ 1)
      rw [act_trivialHom, act_trivialHom, h1, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        AlgEquiv.toLinearMap_apply, map_one, AlgEquiv.toLinearMap_apply] at h2
      have h3 := congrArg (TensorProduct.rid F L) h2
      rw [TensorProduct.rid_tmul, one_smul] at h3
      exact h3.symm)
  refine ⟨q, AlgebraTensorModule.curry_injective (LinearMap.ext_ring (LinearMap.ext_ring ?_))⟩
  change f (1 ⊗ₜ 1) = q • (1 ⊗ₜ 1)
  rw [h1, ← hq, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

end Trivial

/-- A trivial representation acts on the multiples of a rational vector through the coefficients. -/
theorem actExt_trivialHom {F L : Type u} [Field F] [Field L] [Algebra F L]
    {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {E : GaloisGroupExtension L G} {V : Type u} [AddCommGroup V]
    [Module F V] {Ω K : Type*} [Field Ω] [Algebra L Ω] [Field K] [Algebra K Ω] (τ : Ω ≃+* Ω)
    (e : E.E) (h) (c : K) (v : V) :
    actExt (trivialHom E V) τ e h (c • (1 : Ω) ⊗ₜ (1 ⊗ₜ v)) =
      τ (algebraMap K Ω c) ⊗ₜ (1 ⊗ₜ v) := by
  rw [smul_tmul', Algebra.smul_def, mul_one]
  change τ (algebraMap K Ω c) ⊗ₜ act (trivialHom E V) e (1 ⊗ₜ v) = _
  rw [act_trivialHom, LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, map_one]

/-- The realisations of the unit object. -/
def unitComparison {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [IsDomain k] [CharP k p]
    [PerfectRing k p] {P : HeightOneSpectrum ℤ} {L : Type} [Field L] [Algebra ℚ L]
    {Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type} [∀ v, Field (Ωl v)] [∀ v, Algebra L (Ωl v)]
    [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)] {Ω : Type} [Field Ω] [Algebra L Ω]
    [Algebra K(p, k) Ω] {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {E : GaloisGroupExtension L G}
    (s : LocalSections p k E Ωl Ω) : Comparison s (trivialHom E ℚ) (fun v => v.1.adicCompletion ℚ)
      (StandardOneDimIsocrystal p k 0) where
  ladic _ := LinearMap.toSpanSingleton _ _ (1 ⊗ₜ (1 ⊗ₜ 1))
  isBaseChange_ladic v := isBaseChange_toSpanSingleton ℚ L (v.1.adicCompletion ℚ) (Ωl v)
  act_ladic v τ x := by
    rw [LinearMap.toSpanSingleton_apply, actExt_trivialHom, smul_tmul', Algebra.smul_def, mul_one]
    exact congrArg (· ⊗ₜ _) (τ.commutes x)
  crystalline := LinearMap.toSpanSingleton K(p, k) _ (1 ⊗ₜ (1 ⊗ₜ 1))
  isBaseChange_crystalline := isBaseChange_toSpanSingleton ℚ L K(p, k) Ω
  act_crystalline τ x := by
    have h (c : K(p, k)) : c • (1 : Ω) ⊗ₜ[L] (1 ⊗ₜ[ℚ] 1 : L ⊗[ℚ] ℚ) =
        algebraMap K(p, k) Ω c ⊗ₜ (1 ⊗ₜ 1) := by
      rw [smul_tmul', Algebra.smul_def, mul_one]
    rw [StandardOneDimIsocrystal.frobenius_apply, zpow_zero, one_smul]
    exact (actExt_trivialHom (K := K(p, k)) τ.1 _ _ x 1).trans
      ((congrArg (· ⊗ₜ _) (τ.2 x)).trans (h _).symm)

/-- The prime-to-`p` adelic module of the unit object: the finite adeles away from `p`. -/
def unitAdelicModule (P : HeightOneSpectrum ℤ) :
    PrimeToAdelicModule P (PrimeToFiniteAdeleRing ℤ ℚ P) fun v => v.1.adicCompletion ℚ where
  free := Module.Free.self _
  finite := Module.Finite.self _
  baseChange v :=
    letI := (RestrictedProduct.evalRingHom _ v :
      PrimeToFiniteAdeleRing ℤ ℚ P →+* v.1.adicCompletion ℚ).toAlgebra
    AlgebraTensorModule.rid _ _ _

/-- The standard integral structure of the unit object. -/
def unitStructure (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k] [CharP k p]
    [PerfectRing k p] (P : HeightOneSpectrum ℤ) (hP : P.asIdeal = Ideal.span {(p : ℤ)}) :
    IntegralStructure p k P _ _ (unitAdelicModule P) (StandardOneDimIsocrystal p k 0) where
  asIdeal_eq := hP
  tate := Submodule.span _ {1}
  fg_tate := Submodule.fg_span_singleton _
  span_tate := (Ideal.eq_top_iff_one _).2
    (Submodule.subset_span (Submodule.mem_span_singleton_self _))
  dieudonne := unitLattice p k
  fg_dieudonne := Submodule.fg_span_singleton _
  span_dieudonne := span_unitLattice
  frobenius_mem _ := frobenius_mem_unitLattice.2
  p_smul_symm_mem x hx := by
    obtain ⟨y, rfl⟩ := (Φ(p, k)).surjective x
    rw [LinearEquiv.symm_apply_apply]
    exact (unitLattice p k).smul_mem ⟨_, p, map_natCast _ p⟩ (frobenius_mem_unitLattice.1 hx)

theorem baseChange_unitAdelicModule {P : HeightOneSpectrum ℤ}
    {v : {v : HeightOneSpectrum ℤ // v ≠ P}} (x : PrimeToFiniteAdeleRing ℤ ℚ P) :
    letI := (RestrictedProduct.evalRingHom _ v :
      PrimeToFiniteAdeleRing ℤ ℚ P →+* v.1.adicCompletion ℚ).toAlgebra
    (unitAdelicModule P).baseChange v ((1 : v.1.adicCompletion ℚ) ⊗ₜ x) = x v :=
  mul_one _

section

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
  {P : HeightOneSpectrum ℤ} (hP : P.asIdeal = Ideal.span {(p : ℤ)})
  {v : {v : HeightOneSpectrum ℤ // v ≠ P}}

theorem one_mem_tateLattice :
    (1 : v.1.adicCompletion ℚ) ∈ (unitStructure p k P hP).tateLattice v :=
  Submodule.subset_span ⟨1, Submodule.mem_span_singleton_self _, baseChange_unitAdelicModule 1⟩

/-- The lattices of the unit object consist of integers. -/
theorem mem_adicCompletionIntegers {y : v.1.adicCompletion ℚ}
    (hy : y ∈ (unitStructure p k P hP).tateLattice v) : y ∈ v.1.adicCompletionIntegers ℚ := by
  rw [IntegralStructure.tateLattice] at hy
  induction hy using Submodule.span_induction with
  | zero => exact zero_mem _
  | add _ _ _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact mul_mem a.2 hx
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    beta_reduce
    rw [baseChange_unitAdelicModule]
    exact mul_mem (r.2 v) (one_mem _)

end

section Endomorphisms

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
  {P : HeightOneSpectrum ℤ} (hP : P.asIdeal = Ideal.span {(p : ℤ)}) {L : Type} [Field L]
  [Algebra ℚ L] [IsGalois ℚ L] {Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type} [∀ v, Field (Ωl v)]
  [∀ v, Algebra L (Ωl v)] [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)] {Ω : Type} [Field Ω]
  [Algebra L Ω] [Algebra K(p, k) Ω] {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
  {E : GaloisGroupExtension L G} (s : LocalSections p k E Ωl Ω)

/-- An endomorphism of the unit object is the multiplication by an integer. -/
theorem exists_eq_intCast_smul {f : L ⊗[ℚ] ℚ →ₗ[L] L ⊗[ℚ] ℚ}
    (hf : f ∈ (unitStructure p k P hP).hom (unitStructure p k P hP) (unitComparison s)
      (unitComparison s)) : ∃ n : ℤ, n • LinearMap.id = f := by
  obtain ⟨q, rfl⟩ := exists_eq_smul E hf.1
  obtain ⟨y, hy, h⟩ := hf.2.2 (unitVector p k 0) (mem_unitLattice.2 ⟨1, map_one _⟩)
  obtain ⟨w, rfl⟩ := mem_unitLattice.1 hy
  have h1 (v : HeightOneSpectrum ℤ) (hv : v ≠ P) : ∃ y ∈ v.adicCompletionIntegers ℚ,
      (q.den : v.adicCompletion ℚ) * y = q.num := by
    obtain ⟨y, hy, h⟩ := hf.2.1 ⟨v, hv⟩ 1 (one_mem_tateLattice hP)
    have h1 := mem_adicCompletionIntegers hP hy
    have h2 := den_mul_eq_num h
    exact ⟨y, h1, h2⟩
  have h2 : q.den * w = q.num := by
    refine IsFractionRing.injective (WittVector p k) K(p, k) ?_
    rw [map_mul, map_natCast, map_intCast]
    exact den_mul_eq_num h
  obtain ⟨n, rfl⟩ := exists_intCast_eq hP h1 h2
  refine ⟨n, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]

/-- **The endomorphism ring of the unit object is `ℤ`.** -/
def homEquivInt : (unitStructure p k P hP).hom (unitStructure p k P hP) (unitComparison s)
    (unitComparison s) ≃+ ℤ :=
  (AddEquiv.ofBijective (zmultiplesHom _ ⟨LinearMap.id, IntegralStructure.id_mem_hom _ _⟩) ⟨by
    rw [injective_iff_map_eq_zero]
    intro n hn
    have h1 : n • (1 ⊗ₜ 1 : L ⊗[ℚ] ℚ) = 0 :=
      LinearMap.congr_fun (congrArg Subtype.val hn) (1 ⊗ₜ 1)
    have h2 := congrArg (TensorProduct.rid ℚ L) h1
    have := algebraRat.charZero L
    rwa [map_zsmul, TensorProduct.rid_tmul, one_smul, map_zero, zsmul_one, Int.cast_eq_zero] at h2,
    fun f => by
    obtain ⟨n, hn⟩ := exists_eq_intCast_smul hP s f.2
    exact ⟨n, Subtype.ext hn⟩⟩).symm

end Endomorphisms

/-- The unit object, with its standard lattices, has the endomorphism ring `ℤ`: a morphism is one
map `f`, and its realisations at all primes come from it.
Catalogue: nt-con-an-integral-z-linear-category-of-fake-abelian-varieties. -/
theorem exists_hom_equiv_int (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [IsDomain k] [CharP k p]
    [PerfectRing k p] (P : HeightOneSpectrum ℤ) (hP : P.asIdeal = Ideal.span {(p : ℤ)})
    (L : Type) [Field L] [Algebra ℚ L] [IsGalois ℚ L]
    (Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type) [∀ v, Field (Ωl v)] [∀ v, Algebra L (Ωl v)]
    [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)] (Ω : Type) [Field Ω] [Algebra L Ω]
    [Algebra K(p, k) Ω] (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}) (E : GaloisGroupExtension L G)
    (s : LocalSections p k E Ωl Ω) :
    ∃ (A : PrimeToAdelicModule P (PrimeToFiniteAdeleRing ℤ ℚ P) fun v => v.1.adicCompletion ℚ)
      (S : IntegralStructure p k P _ _ A (StandardOneDimIsocrystal p k 0))
      (ρ : E.Hom (AffineExtension.splitGL L ℚ).toGaloisGroupExtension)
      (c : Comparison s ρ _ (StandardOneDimIsocrystal p k 0)), Nonempty (S.hom S c c ≃+ ℤ) :=
  ⟨_, unitStructure p k P hP, trivialHom E ℚ, unitComparison s, ⟨homEquivInt hP s⟩⟩

section Determined

/-- An automorphism of an extension of a normal field restricts to this field. -/
theorem exists_restriction {L Ω : Type*} [Field L] [Algebra ℚ L] [Normal ℚ L] [Field Ω]
    [Algebra L Ω] (τ : Ω ≃+* Ω) :
    ∃ σ : L ≃ₐ[ℚ] L, ∀ c, τ (algebraMap L Ω c) = algebraMap L Ω (σ c) := by
  let : Algebra ℚ Ω := ((algebraMap L Ω).comp (algebraMap ℚ L)).toAlgebra
  have : IsScalarTower ℚ L Ω := .of_algebraMap_eq fun _ => rfl
  let τ' : Ω ≃ₐ[ℚ] Ω := AlgEquiv.ofRingEquiv (f := τ) fun q => by
    rw [eq_ratCast, map_ratCast]
  exact ⟨τ'.restrictNormal L, fun c => (τ'.restrictNormal_commutes L c).symm⟩

/-- A split extension has local sections. -/
theorem nonempty_localSections {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k]
    [CharP k p] [PerfectRing k p] {P : HeightOneSpectrum ℤ} {L : Type} [Field L] [Algebra ℚ L]
    [Normal ℚ L] (G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0})
    {Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*} [∀ v, Field (Ωl v)] [∀ v, Algebra L (Ωl v)]
    [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)] {Ω : Type*} [Field Ω] [Algebra L Ω]
    [Algebra K(p, k) Ω] :
    Nonempty (LocalSections p k (AffineExtension.split L G).toGaloisGroupExtension Ωl Ω) := by
  choose r hr using fun v (τ : Ωl v ≃ₐ[v.1.adicCompletion ℚ] Ωl v) =>
    exists_restriction (L := L) τ.toRingEquiv
  choose r' hr' using fun τ : Ω ≃+* Ω => exists_restriction (L := L) τ
  have h (v) {σ σ' : L ≃ₐ[ℚ] L} (h : ∀ c, algebraMap L (Ωl v) (σ c) = algebraMap L (Ωl v) (σ' c)) :
      σ = σ' := AlgEquiv.ext fun c => (algebraMap L (Ωl v)).injective (h c)
  exact ⟨{
    ladic v := SemidirectProduct.inr.comp
      { toFun := r v
        map_one' := h v fun c => (hr v 1 c).symm
        map_mul' τ τ' := h v fun c => by
          rw [← hr, AlgEquiv.mul_apply, ← hr, ← hr]
          rfl }
    ladic_comm v τ c := hr v τ c
    crystalline τ := SemidirectProduct.inr (r' τ.1)
    crystalline_comm τ c := hr' τ.1 c }⟩
/-- What all automorphisms of a Galois extension fix in `Ω ⊗ W` lies in `W`. -/
theorem exists_one_tmul_eq {K Ω W : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [AddCommGroup W] [Module K W] {y : Ω ⊗[K] W}
    (h : ∀ τ : Ω ≃ₐ[K] Ω, τ.toLinearMap.rTensor W y = y) : ∃ w, 1 ⊗ₜ w = y := by
  let B := Algebra.TensorProduct.basis Ω (Module.Basis.ofVectorSpace K W)
  have h1 (τ : Ω ≃ₐ[K] Ω) (i) (z) : B.repr (τ.toLinearMap.rTensor W z) i = τ (B.repr z i) := by
    induction z with
    | zero => simp
    | add z z' hz hz' => simp [hz, hz']
    | tmul ω w => simp [B]
  choose c hc using fun i => IntermediateField.mem_bot.1
    ((InfiniteGalois.mem_bot_iff_fixed (k := K) (B.repr y i)).2 fun τ => by rw [← h1, h])
  refine ⟨∑ i ∈ (B.repr y).support, c i • Module.Basis.ofVectorSpace K W i, ?_⟩
  conv_rhs => rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hc, algebraMap_smul, Algebra.TensorProduct.basis_apply, tmul_smul]

/-- The action on `V(Ω)` is semilinear. -/
theorem actExt_smul {F L : Type u} [Field F] [Field L] [Algebra F L]
    {G : CommAlgCat.{u} F ⥤ GrpCat.{u}} {E : GaloisGroupExtension L G} {V : Type u} [AddCommGroup V]
    [Module F V] {Ω : Type*} [Field Ω] [Algebra L Ω]
    (ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension) (τ : Ω ≃+* Ω) (e : E.E) (h)
    (ω : Ω) (x : Ω ⊗[L] (L ⊗[F] V)) : actExt ρ τ e h (ω • x) = τ ω • actExt ρ τ e h x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul a x => exact congrArg (· ⊗ₜ[L] act ρ e x) (map_mul τ ω a)

variable {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k] [IsDomain k] [CharP k p] [PerfectRing k p]
  {P : HeightOneSpectrum ℤ} {L : Type} [Field L] [Algebra ℚ L] {G : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}}
  {E : GaloisGroupExtension L G} {Ωl : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*}
  [∀ v, Field (Ωl v)] [∀ v, Algebra L (Ωl v)] [∀ v, Algebra (v.1.adicCompletion ℚ) (Ωl v)]
  {Ω : Type*} [Field Ω] [Algebra L Ω] [Algebra K(p, k) Ω] {V : Type} [AddCommGroup V] [Module ℚ V]
  {s : LocalSections p k E Ωl Ω} {ρ : E.Hom (AffineExtension.splitGL L V).toGaloisGroupExtension}
  {W : {v : HeightOneSpectrum ℤ // v ≠ P} → Type*} [∀ v, AddCommGroup (W v)]
  [∀ v, Module (v.1.adicCompletion ℚ) (W v)] {D : Type*} [AddCommGroup D]
  [WittVector.Isocrystal p k D]

omit [IsDomain k] in
/-- **The `ℓ`-adic realisation is determined by the fake motive** and the section `σ_ℓ`: it consists
of the vectors of `V(Ω_ℓ)` that all `τ` over `ℚ_ℓ` fix. -/
theorem range_ladic (c : Comparison s ρ W D) (v) [IsGalois (v.1.adicCompletion ℚ) (Ωl v)] :
    Set.range (c.ladic v) = {x | ∀ τ : Ωl v ≃ₐ[v.1.adicCompletion ℚ] Ωl v,
      actExt ρ τ.toRingEquiv (s.ladic v τ) (s.ladic_comm v τ) x = x} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun w τ => c.act_ladic v τ w) fun x hx => ?_
  let e := (c.isBaseChange_ladic v).equiv
  have h (τ : Ωl v ≃ₐ[v.1.adicCompletion ℚ] Ωl v) (y) : e (τ.toLinearMap.rTensor (W v) y) =
      actExt ρ τ.toRingEquiv (s.ladic v τ) (s.ladic_comm v τ) (e y) := by
    induction y with
    | zero => simp
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul ω w =>
      rw [LinearMap.rTensor_tmul, IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, actExt_smul,
        c.act_ladic]
      rfl
  obtain ⟨w, hw⟩ := exists_one_tmul_eq (y := e.symm x) fun τ => e.injective <| by
    rw [h, e.apply_symm_apply, hx]
  refine ⟨w, ?_⟩
  rw [← e.apply_symm_apply x, ← hw, IsBaseChange.equiv_tmul, one_smul]

end Determined

end ComplementaryLemmas.FakeMotive
