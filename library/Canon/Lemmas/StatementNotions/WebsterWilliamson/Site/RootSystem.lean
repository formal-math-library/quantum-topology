import Canon.Lemmas.StatementNotions.WebsterWilliamson.Etale.RootFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseScheme
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.FunctionSheaf
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Etale.Field

/-!
# The `ℓ`-adic sheaf of the roots of unity

The roots of unity of the orders `ℓ ^ m` are a projective system of sheaves on the schemes over a
quotient stack. The base field need not contain them.

## Main definitions

* `WebsterWilliamson.QuotientStack.LisseEtale.rootSheaf S F n`: the sheaf of the `n`-th roots of
  unity.
* `WebsterWilliamson.QuotientStack.LisseEtale.rootSystem S F ℓ`: the projective system of the roots
  of unity of the orders `ℓ ^ m`.
-/

open AlgebraicGeometry CategoryTheory Opposite Polynomial TensorProduct

noncomputable section

namespace WebsterWilliamson.rootsOfUnity

variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}

/-- Two roots of unity agree modulo an ideal, if their quotient is one there. -/
theorem sub_one_mem_iff {u v : Additive (rootsOfUnity n A)} {I : Ideal A} :
    (((u - v).toMul : Aˣ) : A) - 1 ∈ I ↔ ((u.toMul : Aˣ) : A) - (v.toMul : Aˣ) ∈ I := by
  have h : (((u - v).toMul : Aˣ) : A) - 1 =
      (((u.toMul : Aˣ) : A) - (v.toMul : Aˣ)) * ((v.toMul : Aˣ)⁻¹ : Aˣ) := by
    rw [sub_mul, Units.mul_inv]
    rfl
  rw [h]
  exact Ideal.mul_unit_mem_iff_mem I (Units.isUnit _)

variable (A) in
/-- The powers of roots of unity. -/
def power {a b : ℕ} (h : n = a * b) : rootsOfUnity n A →* rootsOfUnity a A :=
  ((powMonoidHom b).comp (rootsOfUnity n A).subtype).codRestrict _ fun u ↦
    (pow_mul' u.1 a b).symm.trans (h ▸ u.2)

variable {F : Type*} [Field F] [NeZero n] (hF : (primitiveRoots n F).Nonempty)

include hF in
/-- In a field with all `n`-th roots of unity, one with trivial power is a power of another one. -/
theorem exists_nsmul_eq {a b : ℕ} (h : n = a * b) {ξ : Additive (rootsOfUnity n F)}
    (hξ : a • ξ = 0) : ∃ η : Additive (rootsOfUnity n F), b • η = ξ := by
  obtain ⟨ζ, hζ⟩ := hF
  have hζ := (mem_primitiveRoots (NeZero.pos n)).1 hζ
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (congrArg Units.val ξ.toMul.2)
  have ha : ((ξ.toMul : Fˣ) : F) ^ a = 1 := congrArg
    (fun u : Additive (rootsOfUnity n F) ↦ ((u.toMul : Fˣ) : F)) hξ
  rw [← hi, ← pow_mul, hζ.pow_eq_one_iff_dvd, h, mul_comm a] at ha
  obtain ⟨j, rfl⟩ := Nat.dvd_of_mul_dvd_mul_right
    (Nat.pos_of_ne_zero fun h₀ ↦ NeZero.ne n (by rw [h, h₀, zero_mul])) ha
  refine ⟨.ofMul (rootsOfUnity.mkOfPowEq (ζ ^ j) (by rw [pow_right_comm, hζ.pow_eq_one, one_pow])),
    Additive.toMul.injective (Subtype.ext (Units.ext ?_))⟩
  exact (pow_mul' ζ b j).symm.trans hi

variable (ι : F →+* A)

/-- The values of the image of a root of unity. -/
theorem toFunction_restrict (g : A →+* B) (u : Additive (rootsOfUnity n A)) (P : PrimeSpectrum B) :
    toFunction hF (g.comp ι) ((restrictRootsOfUnity g n).toAdditive u) P =
      toFunction hF ι u (P.comap g) := by
  have h : g _ ∈ P.asIdeal := (toFunction_apply_eq_iff hF ι (u := u) (P := P.comap g)).1 rfl
  rw [map_sub] at h
  exact (toFunction_apply_eq_iff hF _).2 h

/-- The roots of unity of the field are constant functions. -/
theorem toFunction_restrict_apply (ξ : Additive (rootsOfUnity n F)) (P : PrimeSpectrum A) :
    toFunction hF ι ((restrictRootsOfUnity ι n).toAdditive ξ) P = ξ :=
  (toFunction_apply_eq_iff hF ι).2 ((sub_self (ι (ξ.toMul : Fˣ))).symm ▸ zero_mem P.asIdeal)

end WebsterWilliamson.rootsOfUnity

namespace WebsterWilliamson.QuotientStack.LisseEtale

section

variable {n : ℕ} [NeZero n] {A B : CommRingCat.{0}}

variable (n A) in
/-- The `n`-th roots of unity of a ring are the maps to a scheme. -/
def rootEquiv : (Spec A ⟶ Spec (.of (AdjoinRoot (X ^ n - 1 : ℤ[X])))) ≃ rootsOfUnity n A :=
  Spec.homEquiv.trans
    { toFun φ := rootsOfUnity.mkOfPowEq (φ.hom (AdjoinRoot.root _)) (by
        have h := AdjoinRoot.eval₂_root (X ^ n - 1 : ℤ[X])
        rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, sub_eq_zero] at h
        rw [← map_pow, h, map_one])
      invFun u := CommRingCat.ofHom (AdjoinRoot.lift (Int.castRingHom A) (u : Aˣ) (by
        have h := congrArg Units.val u.2
        simpa [sub_eq_zero] using h))
      left_inv φ := CommRingCat.hom_ext (AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) (by simp))
      right_inv u := Subtype.ext (Units.ext (by simp)) }

theorem rootEquiv_map (f : A ⟶ B) (g : Spec A ⟶ Spec (.of (AdjoinRoot (X ^ n - 1 : ℤ[X])))) :
    rootEquiv n B (Spec.map f ≫ g) = restrictRootsOfUnity f.hom n (rootEquiv n A g) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp]
  exact Subtype.ext (Units.ext (by simp [rootEquiv, Spec.homEquiv]))

end

variable {k : Type} [Field k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

/-- The `n`-th roots of unity on the schemes over a quotient stack, as a presheaf. -/
def rootPresheaf (n : ℕ) : (LisseEtale S F)ᵒᵖ ⥤ ModuleCat.{0} ℤ where
  obj p := .of ℤ (Additive (rootsOfUnity n p.unop.ring))
  map f := ModuleCat.ofHom (restrictRootsOfUnity f.unop.algHom n).toAdditive.toIntLinearMap

/-- The sheaf of the `n`-th roots of unity on the schemes over a quotient stack. -/
def rootSheaf (n : ℕ) [NeZero n] : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} ℤ) :=
  ⟨rootPresheaf S F n, by
    let e (p : (LisseEtale S F)ᵒᵖ) : ((scheme S F).op ⋙ yoneda.obj
        (Spec (.of (AdjoinRoot (X ^ n - 1 : ℤ[X]))))).obj p ≅
          (rootPresheaf S F n ⋙ forget (ModuleCat ℤ)).obj p :=
      (rootEquiv n (.of p.unop.ring)).toIso
    refine isSheaf_of_isSheaf_forget (Presieve.isSheaf_iso _ (NatIso.ofComponents e fun f ↦ ?_)
      ((isSheaf_iff_isSheaf_of_type _ _).1 (isSheaf_yoneda S F _)))
    ext g
    exact rootEquiv_map ((functions S F).map f) g⟩

/-- The powers of roots of unity, as a map of sheaves. -/
def rootPower {n a b : ℕ} [NeZero n] [NeZero a] (h : n = a * b) :
    rootSheaf S F n ⟶ rootSheaf S F a :=
  ⟨{ app p := ModuleCat.ofHom (rootsOfUnity.power p.unop.ring h).toAdditive.toIntLinearMap
     naturality p _ f := ModuleCat.hom_ext <| LinearMap.ext
      fun u : Additive (rootsOfUnity n p.unop.ring) ↦ Additive.toMul.injective
        (Subtype.ext (map_pow (Units.map f.unop.algHom.toMonoidHom) u.toMul.1 b).symm) }⟩

/-- The projective system of the roots of unity of the orders `ℓ ^ m`. The maps raise them to the
power `ℓ`. -/
def rootSystem (ℓ : ℕ) [NeZero ℓ] : ℕᵒᵖ ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} ℤ) :=
  Functor.ofOpSequence (X := fun m ↦ rootSheaf S F (ℓ ^ m)) fun m ↦ rootPower S F (pow_succ ℓ m)

variable {S F}

/-- If `n` is invertible in the base field, there are all `n`-th roots of unity on an étale
covering. -/
theorem exists_isEtale_primitiveRoots (n : ℕ) [NeZero n] [NeZero (n : k)] (p : LisseEtale S F) :
    ∃ (q : LisseEtale S F) (f : q ⟶ p) (L : Type) (_ : Field L), IsEtale f ∧
      Function.Surjective (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        (primitiveRoots n L).Nonempty ∧ Nonempty (L →+* q.ring) := by
  let L := CyclotomicField n k
  have : Algebra.IsSeparable k L := IsCyclotomicExtension.isSeparable {n} k L
  have : FiniteDimensional k L := IsCyclotomicExtension.finiteDimensional {n} k L
  have : Algebra.Etale k L := ⟨.of_isSeparable k L, .of_finiteType.1 inferInstance⟩
  exact ⟨_, p.ofEtaleMap (p.ring ⊗[k] L), L, inferInstance, p.isEtale_ofEtaleMap _,
    PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := p.ring) (B := p.ring ⊗[k] L),
    ⟨_, (mem_primitiveRoots (NeZero.pos n)).2 (IsCyclotomicExtension.zeta_spec n k L)⟩,
    ⟨(Algebra.TensorProduct.includeRight : L →ₐ[k] p.ring ⊗[k] L).toRingHom⟩⟩

/-- If the base field has no primitive `n`-th root of unity, then there is an `n`-th root of unity
on an étale covering of the point that nowhere comes from the point. -/
theorem exists_rootSheaf_map_ne {n : ℕ} [NeZero n] [NeZero (n : k)]
    (h : ∀ ζ : k, ¬ IsPrimitiveRoot ζ n) :
    ∃ (q : LisseEtale (basePoint k) k) (f : q ⟶ base k k) (z : (rootSheaf _ k n).obj.obj (op q)),
      IsEtale f ∧ Function.Surjective (PrimeSpectrum.comap f.algHom.toRingHom) ∧
        ∀ {r : LisseEtale (basePoint k) k} (g : r ⟶ q) (_ : PrimeSpectrum r.ring)
          (u : (rootSheaf _ k n).obj.obj (op (base k k))),
            (rootSheaf _ k n).obj.map g.op z ≠ (rootSheaf _ k n).obj.map (g ≫ f).op u := by
  obtain ⟨q, f, L, _, hf, hf', ⟨ζ, hζ⟩, ⟨ι⟩⟩ := exists_isEtale_primitiveRoots n (base k k)
  have hζ := (mem_primitiveRoots (NeZero.pos n)).1 hζ
  refine ⟨q, f, (restrictRootsOfUnity ι n).toAdditive (.ofMul hζ.toRootsOfUnity), hf, hf',
    fun {r} g T (u : Additive (rootsOfUnity n k)) hu ↦ h ((u.toMul : kˣ) : k) ?_⟩
  have : Nontrivial r.ring := T.nontrivial
  let ι' : L →+* r.ring := g.algHom.toRingHom.comp ι
  let j : k →+* r.ring := (g ≫ f).algHom.toRingHom
  have hu : ι' ζ = j ((u.toMul : kˣ) : k) :=
    congrArg (fun u : Additive (rootsOfUnity n r.ring) ↦ ((u.toMul : r.ringˣ) : r.ring)) hu
  exact .of_map_of_injective (f := j) (hu ▸ hζ.map_of_injective ι'.injective) j.injective

end WebsterWilliamson.QuotientStack.LisseEtale
