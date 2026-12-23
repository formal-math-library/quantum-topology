import Canon.NumberTheory.GaloisRepresentation.FundamentalGroup
import Canon.AlgebraicGeometry.FundamentalGroup.Arithmetic.Sanity

open CategoryTheory Limits Polynomial

universe u

namespace AlgebraicGeometry.Sanity

open Scheme Scheme.EtaleFundamentalGroup

/-- `π₁` of equal morphisms agree, up to the equation of base points. -/
theorem map_heq_of_eq {X S : Scheme.{u}} {f g : X ⟶ S} (h : f = g) (x : X.GeometricPoint)
    (σ : EtaleFundamentalGroup X x) : HEq (map f x σ) (map g x σ) := by
  cases h; exact HEq.rfl

/-- `π₁` of a morphism equal to the identity is the identity, up to base points. -/
theorem map_heq_self_of_eq_id {X : Scheme.{u}} {f : X ⟶ X} (h : f = 𝟙 X) (x : X.GeometricPoint)
    (σ : EtaleFundamentalGroup X x) : HEq (map f x σ) σ := by
  subst h; exact heq_of_eq (etaleFundamentalGroup_map_id_apply x σ)

set_option backward.isDefEq.respectTransparency false in
/-- Equal composites `f ≫ g = f' ≫ g'` induce the same composite on `π₁`, up to the
equation of base points. -/
theorem map_map_heq_of_comp_eq {X S S' Z : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ Z} {f' : X ⟶ S'}
    {g' : S' ⟶ Z} (h : f ≫ g = f' ≫ g') (x : X.GeometricPoint) (σ : EtaleFundamentalGroup X x) :
    HEq (map g (x.map f) (map f x σ)) (map g' (x.map f') (map f' x σ)) :=
  (heq_of_eq (etaleFundamentalGroup_map_comp_apply f g x σ).symm).trans
    ((map_heq_of_eq h x σ).trans (heq_of_eq (etaleFundamentalGroup_map_comp_apply f' g' x σ)))

/-- An element of `π₁` at one base point transports to an equal base point, compatibly
with every map out of it. -/
theorem exists_heq_map_heq_of_eq {Y : Scheme.{u}} {y y' : Y.GeometricPoint} (h : y' = y)
    (τ : EtaleFundamentalGroup Y y) :
    ∃ τ' : EtaleFundamentalGroup Y y', HEq τ' τ ∧
      ∀ {Z : Scheme.{u}} (g : Y ⟶ Z), HEq (map g y' τ') (map g y τ) := by
  subst h; exact ⟨τ, HEq.rfl, fun _ => HEq.rfl⟩

/-- Equal composites `g ≫ g' = h ≫ h'` move a geometric point to the same point. -/
theorem map_map_eq_of_comp_eq {X S S' Y : Scheme.{u}} {g : X ⟶ S} {g' : S ⟶ Y} {h : X ⟶ S'}
    {h' : S' ⟶ Y} (e : g ≫ g' = h ≫ h') (x : X.GeometricPoint) :
    (x.map g).map g' = (x.map h).map h' := by
  show x.map (g ≫ g') = x.map (h ≫ h')
  rw [e]

/-- The geometric group maps into the arithmetic one, and composing with the structure map to
`π₁(Spec k) = Gal(k̄/k)` gives the same result as passing through `π₁(Spec k̄)`.
Catalogue: rt-def-arithmetic-fundamental-group. -/
theorem arithmeticFundamentalGroup_map_geometric_heq {k : Type u} [Field k] {X₀ : Scheme.{u}}
    (p : X₀ ⟶ Spec (.of k))
    (x : (pullback p
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).GeometricPoint)
    (σ : geometricFundamentalGroup p x) :
    HEq (map p _ (map (pullback.fst _ _) x σ : arithmeticFundamentalGroup p x))
      (map (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) _
        (map (pullback.snd _ _) x σ)) :=
  map_map_heq_of_comp_eq pullback.condition x σ

/-- For `X₀ = Spec k`, the structure map is a bijection from the arithmetic fundamental group
onto `π₁(Spec k, x̄)` (the étale fundamental group of `Spec k` at the image of `x̄`).
Catalogue: rt-def-arithmetic-fundamental-group. -/
theorem arithmeticFundamentalGroup_spec_bijective {k : Type u} [Field k]
    (x : (pullback (𝟙 (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).GeometricPoint) :
    Function.Bijective (⇑(map (𝟙 (Spec (.of k))) (x.map (pullback.fst _ _)) :
      arithmeticFundamentalGroup (𝟙 (Spec (.of k))) x →* _)) :=
  ⟨etaleFundamentalGroup_map_id_injective _, fun τ => ⟨τ, etaleFundamentalGroup_map_id_apply _ τ⟩⟩

/-- Naturality over `Spec k`: a morphism `f : X₀ ⟶ Y₀` over `k` sends the arithmetic fundamental
group of `X₀` at `x̄` into that of `Y₀` at the base-changed point `(f ⊗ k̄)(x̄)`, and composing
with the structure map of `Y₀` gives the structure map of `X₀`.
Catalogue: rt-def-arithmetic-fundamental-group. -/
theorem arithmeticFundamentalGroup_map_naturality {k : Type u} [Field k] {X₀ Y₀ : Scheme.{u}}
    (p : X₀ ⟶ Spec (.of k)) (q : Y₀ ⟶ Spec (.of k)) (f : X₀ ⟶ Y₀) (hf : f ≫ q = p)
    (x : (pullback p
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).GeometricPoint)
    (σ : arithmeticFundamentalGroup p x) :
    ∃ τ : arithmeticFundamentalGroup q (x.map (pullback.map p
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) q
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) f (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hf]) (by simp))),
      HEq τ (map f _ σ) ∧ HEq (map q _ τ) (map p _ σ) := by
  refine (exists_heq_map_heq_of_eq ?_ (map f _ σ)).imp fun τ ⟨hτ, hmap⟩ => ⟨hτ, (hmap q).trans
    ((heq_of_eq (etaleFundamentalGroup_map_comp_apply f q _ σ).symm).trans
      (map_heq_of_eq hf _ σ))⟩
  exact map_map_eq_of_comp_eq (pullback.lift_fst _ _ _) x

/-- For `X₀ = Spec k`, the geometric fundamental group embeds into `π₁(Spec k̄)` via the
projection `Spec k ⊗_k k̄ ⟶ Spec k̄`.
Catalogue: rt-def-geometric-fundamental-group. -/
theorem geometricFundamentalGroup_spec_injective {k : Type u} [Field k]
    (x : (pullback (𝟙 (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).GeometricPoint) :
    Function.Injective (⇑(map (pullback.snd _ _) x :
      geometricFundamentalGroup (𝟙 (Spec (.of k))) x →* _)) := by
  intro σ τ h
  have h1 : map (pullback.snd _ _ ≫ inv (pullback.snd (𝟙 (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))) x σ =
      map (pullback.snd _ _ ≫ inv (pullback.snd (𝟙 (Spec (.of k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))) x τ := by
    rw [etaleFundamentalGroup_map_comp_apply, etaleFundamentalGroup_map_comp_apply]
    exact congrArg _ h
  exact eq_of_heq ((map_heq_self_of_eq_id (IsIso.hom_inv_id _) x σ).symm.trans
    ((heq_of_eq h1).trans (map_heq_self_of_eq_id (IsIso.hom_inv_id _) x τ)))

/-- Degenerate case: an empty `X₀` has no geometric point over `k̄`, hence no geometric
fundamental group.
Catalogue: rt-def-geometric-fundamental-group. -/
theorem geometricFundamentalGroup_isEmpty {k : Type u} [Field k] {X₀ : Scheme.{u}} [IsEmpty X₀]
    (p : X₀ ⟶ Spec (.of k)) :
    IsEmpty (Σ x : (pullback p
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).GeometricPoint,
      geometricFundamentalGroup p x) :=
  ⟨fun ⟨x, _⟩ => IsEmpty.false
    ((x.hom ≫ pullback.fst _ _).base (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum x.field))⟩

end AlgebraicGeometry.Sanity

namespace Representation.Sanity

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- In any basis of `Q̄_ℓ` over itself, the diagonal coefficients of multiplication by
`c` are `c`. -/
theorem toMatrix_smul_one_apply {d : ℕ} (b : Module.Basis (Fin d) (PadicAlgCl ℓ) (PadicAlgCl ℓ))
    (c : PadicAlgCl ℓ) (i : Fin d) :
    LinearMap.toMatrix b b (c • (1 : Module.End (PadicAlgCl ℓ) (PadicAlgCl ℓ))) i i = c := by
  rw [map_smul, LinearMap.toMatrix_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]

/-- A basis of `Q̄_ℓ` over itself has exactly one element. -/
theorem basis_index_eq_one {d : ℕ} (b : Module.Basis (Fin d) (PadicAlgCl ℓ) (PadicAlgCl ℓ)) :
    d = 1 := by
  have := Module.finrank_eq_card_basis b
  rwa [Module.finrank_self, Fintype.card_fin, eq_comm] at this

/-- The trivial representation `π → GL_1(Q̄_ℓ)` is ℓ-adic, with `E = Q_ℓ`.
Catalogue: rt-def-adic-representation. -/
theorem isLAdic_trivial (G : Type*) [Group G] [TopologicalSpace G] :
    (Representation.trivial (PadicAlgCl ℓ) G (PadicAlgCl ℓ)).IsLAdic := by
  have h : ∀ g : G, Representation.trivial (PadicAlgCl ℓ) G (PadicAlgCl ℓ) g = 1 := fun _ =>
    rfl
  refine ⟨⊥, inferInstance, 1, Module.Basis.singleton (Fin 1) (PadicAlgCl ℓ), fun g i j => ?_, ?_⟩
  · rw [h, LinearMap.toMatrix_one]
    by_cases hij : i = j
    · rw [hij, Matrix.one_apply_eq]; exact one_mem _
    · rw [Matrix.one_apply_ne hij]; exact zero_mem _
  · simp_rw [h]
    exact continuous_const

/-- Helper group: `ℤ` (multiplicatively) with the indiscrete topology. -/
def IndiscreteInt : Type := Multiplicative ℤ

instance : Group IndiscreteInt := inferInstanceAs (Group (Multiplicative ℤ))

instance : TopologicalSpace IndiscreteInt := ⊤

instance : IndiscreteTopology IndiscreteInt := ⟨rfl⟩

/-- The character `n ↦ 2 ^ n` of `ℤ` on `Q̄_ℓ`. -/
noncomputable def powTwoRep : Representation (PadicAlgCl ℓ) IndiscreteInt (PadicAlgCl ℓ) :=
  (Algebra.lsmul (PadicAlgCl ℓ) (PadicAlgCl ℓ) (PadicAlgCl ℓ)).toMonoidHom.comp
    ((Units.coeHom (PadicAlgCl ℓ)).comp
      (zpowersHom (PadicAlgCl ℓ)ˣ (Units.mk0 2 two_ne_zero) : Multiplicative ℤ →* _))

/-- Non-instance: the character `n ↦ 2 ^ n` of `ℤ` with the indiscrete topology has values in
`Q_ℓ` but is not continuous, so it is not ℓ-adic.
Catalogue: rt-def-adic-representation. -/
theorem not_isLAdic_powTwoRep : ¬ (powTwoRep ℓ).IsLAdic := by
  rintro ⟨E, _, d, b, -, hc⟩
  obtain rfl := basis_index_eq_one ℓ b
  have hval : ∀ n : IndiscreteInt, LinearMap.toMatrix b b (powTwoRep ℓ n) 0 0 =
      ((Units.mk0 (2 : PadicAlgCl ℓ) two_ne_zero ^ (Multiplicative.toAdd n) : (PadicAlgCl ℓ)ˣ) :
        PadicAlgCl ℓ) := fun n => toMatrix_smul_one_apply ℓ b _ 0
  have hcont := hc.matrix_elem 0 0
  have hins := Inseparable.all (α := IndiscreteInt) (Multiplicative.ofAdd (1 : ℤ))
    (Multiplicative.ofAdd (0 : ℤ))
  have heq := (hval _).symm.trans ((hins.map hcont).eq.trans (hval _))
  simp at heq

/-- No finite extension of `Q_ℓ` inside `Q̄_ℓ` contains every element of `Q̄_ℓ`. -/
theorem exists_not_mem (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E] :
    ∃ α : PadicAlgCl ℓ, α ≠ 0 ∧ α ∉ E := by
  obtain ⟨r, hrle, hr⟩ := Nat.exists_infinite_primes (Module.finrank ℚ_[ℓ] E + 1)
  have hnot : ∀ y : ℚ_[ℓ], y ^ r ≠ (ℓ : ℚ_[ℓ]) := by
    intro y hy
    have hv := congrArg Padic.valuation hy
    rw [Padic.valuation_pow, Padic.valuation_p] at hv
    have hd : ((r : ℤ) ∣ 1) := ⟨_, hv.symm⟩
    rw [Int.natCast_dvd] at hd
    exact hr.one_lt.ne' (Nat.dvd_one.mp hd)
  have hirr := X_pow_sub_C_irreducible_of_prime hr hnot
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl ℓ)
    (X ^ r - C (ℓ : ℚ_[ℓ])) (by rw [degree_X_pow_sub_C hr.pos]; exact_mod_cast hr.ne_zero)
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hα (monic_X_pow_sub_C _ hr.ne_zero)
  refine ⟨α, ?_, fun hαE => ?_⟩
  · rintro rfl
    have h0 : ((ℓ : ℚ_[ℓ]) : ℚ_[ℓ]) = 0 := by
      simpa [hr.ne_zero] using hα
    exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) h0
  · have hle := minpoly.natDegree_le (A := ℚ_[ℓ]) (⟨α, hαE⟩ : E)
    rw [← minpoly.algebraMap_eq (algebraMap E (PadicAlgCl ℓ)).injective] at hle
    change (minpoly ℚ_[ℓ] α).natDegree ≤ _ at hle
    rw [← hmin, natDegree_X_pow_sub_C] at hle
    omega

/-- The scalar action of `Q̄_ℓ^×` on `Q̄_ℓ`. -/
noncomputable def scalarRep :
    Representation (PadicAlgCl ℓ) (PadicAlgCl ℓ)ˣ (PadicAlgCl ℓ) :=
  (Algebra.lsmul (PadicAlgCl ℓ) (PadicAlgCl ℓ) (PadicAlgCl ℓ)).toMonoidHom.comp
    (Units.coeHom (PadicAlgCl ℓ))

/-- Non-instance: the scalar action of `Q̄_ℓ^×` on `Q̄_ℓ` is continuous, but its coefficients lie
in no finite extension of `Q_ℓ`, so it is not ℓ-adic.
Catalogue: rt-def-adic-representation. -/
theorem not_isLAdic_scalarRep : ¬ (scalarRep ℓ).IsLAdic := by
  rintro ⟨E, _, d, b, hE, -⟩
  obtain rfl := basis_index_eq_one ℓ b
  obtain ⟨α, hα0, hαE⟩ := exists_not_mem ℓ E
  have h := hE (Units.mk0 α hα0) 0 0
  rw [show scalarRep ℓ (Units.mk0 α hα0) = α • 1 from rfl, toMatrix_smul_one_apply] at h
  exact hαE h

end Representation.Sanity

namespace FunctionField.Sanity

variable {k F Fs : Type*} [Field k] [Field F] [Algebra k F] [Field Fs] [Algebra F Fs]
  [IsSepClosure F Fs]

/-- Normalisation: the inverse `i_K(a)⁻¹ = i_K(a⁻¹)` of the image of a uniformiser idèle at `x`
is represented by an arithmetic Frobenius at `x`, acting on a valuation ring over `x` modulo
its maximal ideal as `b ↦ b ^ q_x`.
Catalogue: rt-def-global-reciprocity-map. -/
theorem globalReciprocityMap_inv_arithmeticFrobenius (r : GlobalReciprocityMap k F Fs)
    (x : Place k F) (a : (AdeleRing k F)ˣ) (π : x.integers) (hπ : x.IsUniformizer π)
    (hax : (a : AdeleRing k F) x = π) (ha : ∀ y : Place k F, y ≠ x → (a : AdeleRing k F) y = 1) :
    ∃ (τ : Field.absoluteGaloisGroupOf F Fs) (B : ValuationSubring Fs),
      (QuotientGroup.mk τ : TopologicalAbelianization (Field.absoluteGaloisGroupOf F Fs)) =
        r.toMonoidHom a⁻¹ ∧ (∀ f : F, algebraMap F Fs f ∈ B ↔ f ∈ x.1) ∧
      ∀ b ∈ B, τ b ∈ B ∧ B.valuation (τ b - b ^ x.residueCard) < 1 := by
  obtain ⟨σ, B, hσ, hB, hfr⟩ := r.geometricFrobenius x a π hπ hax ha
  exact ⟨σ⁻¹, B, by rw [map_inv, ← hσ, QuotientGroup.mk_inv], hB, hfr⟩

/-- `i_K` identifies two idèles exactly when they differ by a principal idèle: it factors through
the idèle class group `A_K^× / K^×` and is injective there.
Catalogue: rt-def-global-reciprocity-map. -/
theorem globalReciprocityMap_eq_iff (r : GlobalReciprocityMap k F Fs) (a b : (AdeleRing k F)ˣ) :
    r.toMonoidHom a = r.toMonoidHom b ↔
      ∃ f : Fˣ, ∀ x : Place k F,
        (a : AdeleRing k F) x = ((f : F) : x.Completion) * (b : AdeleRing k F) x := by
  have hb : ∀ x : Place k F,
      ((b⁻¹ : (AdeleRing k F)ˣ) : AdeleRing k F) x * (b : AdeleRing k F) x = 1 := fun x => by
    rw [← RestrictedProduct.mul_apply, Units.inv_mul, RestrictedProduct.one_apply]
  have hab : ∀ x : Place k F, ((a * b⁻¹ : (AdeleRing k F)ˣ) : AdeleRing k F) x =
      (a : AdeleRing k F) x * ((b⁻¹ : (AdeleRing k F)ˣ) : AdeleRing k F) x := fun x => by
    rw [Units.val_mul, RestrictedProduct.mul_apply]
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := r.principal_of_eq_one _ h
    refine ⟨f, fun x => ?_⟩
    rw [← hf x, hab, mul_assoc, hb, mul_one]
  · rintro ⟨f, hf⟩
    refine r.map_principal f _ fun x => ?_
    rw [hab, hf x, mul_assoc, mul_comm ((b : AdeleRing k F) x), hb, mul_one]

/-- Degenerate case: over a separably closed field `k`, the trivial extension `k / k` has no
places, trivial idèles and trivial `G_k^ab`, so the constant map is a global reciprocity map. The
laws of the structure are jointly satisfiable.
Catalogue: rt-def-global-reciprocity-map. -/
theorem nonempty_globalReciprocityMap_self (k : Type*) [Field k] [IsSepClosed k] :
    Nonempty (GlobalReciprocityMap k k k) := by
  have hP : IsEmpty (Place k k) :=
    ⟨fun x => x.2.1 (top_unique fun c _ => by simpa using x.2.2 c)⟩
  have : Subsingleton (Field.absoluteGaloisGroupOf k k) :=
    inferInstanceAs (Subsingleton (k ≃ₐ[k] k))
  have : Subsingleton (TopologicalAbelianization (Field.absoluteGaloisGroupOf k k)) :=
    Quotient.instSubsingletonQuotient _
  exact ⟨{
    toMonoidHom := 1
    continuous := continuous_const
    denseRange := fun y => by
      rw [Subsingleton.elim y 1]; exact subset_closure ⟨1, rfl⟩
    map_principal := fun _ _ _ => rfl
    principal_of_eq_one := fun _ _ => ⟨1, fun x => isEmptyElim x⟩
    geometricFrobenius := fun x => isEmptyElim x }⟩

end FunctionField.Sanity
