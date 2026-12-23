import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence

/-!
# Integral summands of an extension of scalars

Let `C` be a category that is linear over a ring `R`, and `A` a field that is algebraic over `R`. An
object `K` of the idempotent completion of the extension of scalars of `C` to `A` is the image of an
idempotent endomorphism with coefficients in a finite extension of the fraction field of `R`. So it
is a direct summand of the image `K'` of a matrix of maps of `C`, up to a denominator. If `C` is
triangulated, then the sum of `K'` and of a shift of `K'` comes from an object of `C`.

## Main results

* `WebsterWilliamson.ScalarExtension.exists_integral_summand`: the object `K'`.
* `WebsterWilliamson.ScalarExtension.exists_lattice`: if the values of a family of functors on `K`
  are direct summands of objects with a property, then `K` is a direct summand of an object of `C`
  whose values are such direct summands.
-/

open CategoryTheory Idempotents Limits Pretriangulated TensorProduct Module Basis

noncomputable section

namespace WebsterWilliamson

/-- Finitely many algebraic elements `a` over `R` have a common denominator `N` and matrices over
`R` with a common left eigenvector `b` and a common right eigenvector `c` for the eigenvalues `N a`.
The elements of `b` are linearly independent. -/
theorem exists_matrix_smul_eq_of_dual (R : Type*) {A : Type*} [CommRing R] [Field A] [CharZero A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A] (S : Finset A) :
    ∃ (n : ℕ) (N : R) (b c : Fin n → A) (φ : Fin n → A →ₗ[R] A), algebraMap R A N ≠ 0 ∧
      ∑ j, b j * c j = 1 ∧ (∀ i j, φ i (b j) = if i = j then 1 else 0) ∧
      ∀ a ∈ S, ∃ M : Fin n → Fin n → R, (∀ l, ∑ j, M j l • b j = N • (a * b l)) ∧
        ∀ j, ∑ l, M j l • c l = N • (a * c j) := by
  have := IsDomain.of_faithfulSMul R A
  let K := FractionRing R
  let : Algebra K A := FractionRing.liftAlgebra R A
  have : CharZero K := (algebraMap K A).charZero
  have : Algebra.IsAlgebraic K A :=
    IsFractionRing.comap_isAlgebraic_iff.1 ‹Algebra.IsAlgebraic R A›
  let L := IntermediateField.adjoin K (S : Set A)
  have : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis K L
  obtain ⟨p, hp⟩ := L.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    fun x : S × Fin (finrank K L) × Fin (finrank K L) ↦
      Algebra.trace K L (⟨x.1, IntermediateField.subset_adjoin K _ x.1.2⟩ * b x.2.2 *
        b.traceDual x.2.1)
  refine ⟨finrank K L, N, fun j ↦ b j, fun j ↦ b.traceDual j, fun i ↦
    ((Algebra.linearMap K A) ∘ₗ b.coord i ∘ₗ p).restrictScalars R, ?_, ?_, fun i j ↦ ?_,
      fun a ha ↦ ?_⟩
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R A)).2
      (nonZeroDivisors.coe_ne_zero N)
  · have := congrArg L.val (sum_mul_traceDual b)
    rwa [map_sum, map_one] at this
  · have h : p (b j) = b j := LinearMap.congr_fun hp (b j)
    simp [h, Finsupp.single_apply, eq_comm]
  choose M hM using fun j l ↦ hN (⟨a, ha⟩, j, l)
  have h (j l) (x : A) : M j l • x = N.1 • Algebra.trace K L
      (⟨a, IntermediateField.subset_adjoin K _ ha⟩ * b l * b.traceDual j) • x := by
    rw [← algebraMap_smul K (M j l), hM, smul_assoc]
  refine ⟨M, fun l ↦ ?_, fun j ↦ ?_⟩
  · have := congrArg L.val (sum_trace_smul b ⟨a, IntermediateField.subset_adjoin K _ ha⟩ l)
    rw [map_sum] at this
    simp_rw [h, ← Finset.smul_sum]
    exact congrArg _ this
  · have := congrArg L.val
      (sum_trace_smul_traceDual b ⟨a, IntermediateField.subset_adjoin K _ ha⟩ j)
    rw [map_sum] at this
    simp_rw [h, ← Finset.smul_sum]
    exact congrArg _ this

namespace ScalarExtension

section

variable {R A D : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* D] [Preadditive D]
  [Linear R D]

/-- The map of the extension of scalars whose coefficients are the values of a linear form on the
coefficients of another map. -/
def coeff (φ : A →ₗ[R] A) {X Y : ScalarExtension R A D} : (X ⟶ Y) →+ (X ⟶ Y) :=
  (φ.rTensor (X.obj ⟶ Y.obj)).toAddMonoidHom

theorem coeff_homMk (φ : A →ₗ[R] A) {X Y : ScalarExtension R A D} (a : A) (f : X.obj ⟶ Y.obj) :
    coeff φ (homMk a f) = homMk (φ a) f := rfl

theorem coeff_of_comp (φ : A →ₗ[R] A) {X Y : D} {Z : ScalarExtension R A D}
    (f : X ⟶ Y) (g : (of R A D).obj Y ⟶ Z) :
    coeff φ ((of R A D).map f ≫ g) = (of R A D).map f ≫ coeff φ g := by
  induction g using hom_induction with
  | add g g' hg hg' => rw [Preadditive.comp_add, map_add, hg, hg', map_add, Preadditive.comp_add]
  | homMk a g =>
    change coeff φ (homMk (1 * a) (f ≫ g)) = homMk (1 * φ a) (f ≫ g)
    rw [one_mul, one_mul]
    rfl

/-- A map of the extension of scalars factors through an object of the category with the property
`P`. -/
def FactorsThrough (P : ObjectProperty D) {X Y : ScalarExtension R A D} (h : X ⟶ Y) : Prop :=
  ∃ V, P V ∧ ∃ (f : X ⟶ (of R A D).obj V) (g : (of R A D).obj V ⟶ Y), f ≫ g = h

namespace FactorsThrough

variable {P : ObjectProperty D} {X Y Z : ScalarExtension R A D}

theorem comp_left {h : Y ⟶ Z} (hh : FactorsThrough P h) (f : X ⟶ Y) : FactorsThrough P (f ≫ h) := by
  obtain ⟨V, hV, g, g', rfl⟩ := hh
  exact ⟨V, hV, f ≫ g, g', Category.assoc _ _ _⟩

theorem comp_right {h : X ⟶ Y} (hh : FactorsThrough P h) (f : Y ⟶ Z) :
    FactorsThrough P (h ≫ f) := by
  obtain ⟨V, hV, g, g', rfl⟩ := hh
  exact ⟨V, hV, g, g' ≫ f, (Category.assoc _ _ _).symm⟩

theorem smul {h : X ⟶ Y} (hh : FactorsThrough P h) (a : A) : FactorsThrough P (a • h) := by
  obtain ⟨V, hV, g, g', rfl⟩ := hh
  exact ⟨V, hV, a • g, g', Linear.smul_comp _ _ _ _ _ _⟩

variable [HasBinaryBiproducts D] (hP : ∀ V W, P V → P W → P (V ⊞ W))

include hP

theorem add {h h' : X ⟶ Y} (hh : FactorsThrough P h) (hh' : FactorsThrough P h') :
    FactorsThrough P (h + h') := by
  obtain ⟨V, hV, f, g, rfl⟩ := hh
  obtain ⟨W, hW, f', g', rfl⟩ := hh'
  have h₁ : (of R A D).map (biprod.inl : V ⟶ V ⊞ W) ≫ (of R A D).map biprod.fst = 𝟙 _ := by
    rw [← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
  have h₂ : (of R A D).map (biprod.inr : W ⟶ V ⊞ W) ≫ (of R A D).map biprod.snd = 𝟙 _ := by
    rw [← Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]
  have h₃ : (of R A D).map (biprod.inl : V ⟶ V ⊞ W) ≫ (of R A D).map biprod.snd = 0 := by
    rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero]
  have h₄ : (of R A D).map (biprod.inr : W ⟶ V ⊞ W) ≫ (of R A D).map biprod.fst = 0 := by
    rw [← Functor.map_comp, biprod.inr_fst, Functor.map_zero]
  refine ⟨V ⊞ W, hP V W hV hW, f ≫ (of R A D).map biprod.inl + f' ≫ (of R A D).map biprod.inr,
    (of R A D).map biprod.fst ≫ g + (of R A D).map biprod.snd ≫ g', ?_⟩
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% h₁,
    reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, zero_comp, comp_zero, add_zero, zero_add]

theorem sum {ι : Type*} (s : Finset ι) (h₀ : FactorsThrough P (0 : X ⟶ Y)) {h : ι → (X ⟶ Y)}
    (hh : ∀ i ∈ s, FactorsThrough P (h i)) : FactorsThrough P (∑ i ∈ s, h i) :=
  Finset.sum_induction h (FactorsThrough P) (fun _ _ ↦ add hP) h₀ hh

theorem coeff {h : X ⟶ Y} (hh : FactorsThrough P h) (φ : A →ₗ[R] A) :
    FactorsThrough P (ScalarExtension.coeff φ h) := by
  obtain ⟨V, hV, f, g, rfl⟩ := hh
  induction f using hom_induction with
  | add f f' hf hf' =>
    rw [Preadditive.add_comp, map_add]
    exact add hP hf hf'
  | homMk a f =>
    induction g using hom_induction with
    | add g g' hg hg' =>
      rw [Preadditive.comp_add, map_add]
      exact add hP hg hg'
    | homMk b g =>
      refine ⟨V, hV, homMk (φ (a * b)) f, homMk 1 g, ?_⟩
      change homMk (φ (a * b) * 1) (f ≫ g) = homMk (φ (a * b)) (f ≫ g)
      rw [mul_one]

end FactorsThrough

end

/-- An endomorphism of the extension of scalars is a direct summand of an integral matrix, up to a
denominator. -/
theorem exists_matrix {R A C : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A]
    [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C]
    [HasFiniteBiproducts C] {X : ScalarExtension R A C} (e : X ⟶ X) :
    ∃ (n : ℕ) (N : R) (b c : Fin n → A) (φ : Fin n → A →ₗ[R] A)
      (g : (⨁ fun _ : Fin n ↦ X.obj) ⟶ ⨁ fun _ : Fin n ↦ X.obj), algebraMap R A N ≠ 0 ∧
      (∀ i j, φ i (b j) = if i = j then 1 else 0) ∧ vecι X c ≫ vecπ X b = 𝟙 X ∧
      vecι X c ≫ (of R A C).map g = (algebraMap R A N • e) ≫ vecι X c ∧
      (of R A C).map g ≫ vecπ X b = vecπ X b ≫ (algebraMap R A N • e) := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset e
  obtain ⟨n, N, b, c, φ, hN, hbc, hφ, h⟩ := exists_matrix_smul_eq_of_dual R (S.image Prod.fst)
  choose M hM₁ hM₂ using fun x : S ↦ h x.1.1 (Finset.mem_image_of_mem _ x.2)
  have hf : ∑ x : S, homMk (algebraMap R A N * x.1.1) x.1.2 = algebraMap R A N • e := by
    simp_rw [← smul_homMk, ← Finset.smul_sum]
    exact congrArg _ ((Finset.sum_coe_sort S fun x ↦ x.1 ⊗ₜ x.2).trans hS.symm)
  let g := ∑ x, matrixMap (M x) x.1.2
  have hg : (of R A C).map g = ∑ x, (of R A C).map (matrixMap (M x) x.1.2) :=
    Functor.map_sum _ _ _
  refine ⟨n, N, b, c, φ, g, hN, hφ, ?_, ?_, ?_⟩
  · simp_rw [vecι_comp_vecπ, mul_comm, hbc, one_smul]
  · rw [hg, Preadditive.comp_sum, ← hf, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ vecι_comp_matrixMap c (M x) x.1.2 _ fun j ↦ ?_
    rw [hM₂, Algebra.smul_def, mul_assoc]
  · rw [hg, Preadditive.sum_comp, ← hf, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun x _ ↦ matrixMap_comp_vecπ b (M x) x.1.2 _ fun j ↦ ?_
    rw [hM₁, Algebra.smul_def, mul_assoc]

theorem coeff_map {R A C D : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C]
    [Preadditive C] [Linear R C] [Category* D] [Preadditive D] [Linear R D] (G : C ⥤ D) [G.Additive]
    [G.Linear R] (φ : A →ₗ[R] A) {Y Z : ScalarExtension R A C} (f : Y ⟶ Z) :
    coeff φ ((map R A G).map f) = (map R A G).map (coeff φ f) := by
  induction f using hom_induction with
  | add f f' hf hf' =>
    rw [CategoryTheory.Functor.map_add, map_add, hf, hf', map_add, CategoryTheory.Functor.map_add]
  | homMk a f => rfl

section

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [Category* C] [Preadditive C]
  [Linear R C] [HasFiniteBiproducts C] {X : ScalarExtension R A C} {n : ℕ} {b : Fin n → A}
  {φ : Fin n → A →ₗ[R] A} (hφ : ∀ i j, φ i (b j) = if i = j then 1 else 0)

include hφ

theorem coeff_vecπ (i : Fin n) :
    coeff (φ i) (vecπ X b) = (of R A C).map (biproduct.π (fun _ : Fin n ↦ X.obj) i) := by
  rw [vecπ, map_sum, Finset.sum_eq_single i]
  · rw [coeff_homMk, hφ, if_pos rfl]
    rfl
  · intro j _ hj
    rw [coeff_homMk, hφ, if_neg hj.symm]
    exact TensorProduct.zero_tmul _ _
  · exact fun h ↦ (h (Finset.mem_univ i)).elim

theorem of_map_eq_of_comp_vecπ {Z : C} {f g : Z ⟶ ⨁ fun _ : Fin n ↦ X.obj}
    (h : (of R A C).map f ≫ vecπ X b = (of R A C).map g ≫ vecπ X b) :
    (of R A C).map f = (of R A C).map g := by
  have key (i : Fin n) : (of R A C).map (f ≫ biproduct.π _ i) =
      (of R A C).map (g ≫ biproduct.π _ i) := by
    have := congrArg (coeff (φ i)) h
    rw [coeff_of_comp, coeff_of_comp, coeff_vecπ hφ] at this
    exact ((of R A C).map_comp _ _).trans (this.trans ((of R A C).map_comp _ _).symm)
  have h (f : Z ⟶ ⨁ fun _ : Fin n ↦ X.obj) : (of R A C).map f =
      ∑ i, (of R A C).map (f ≫ biproduct.π _ i) ≫
        (of R A C).map (biproduct.ι (fun _ : Fin n ↦ X.obj) i) := by
    simp_rw [← Functor.map_comp, ← Functor.map_sum, Category.assoc, ← Preadditive.comp_sum,
      biproduct.total, Category.comp_id]
  rw [h f, h g]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (· ≫ _) (key i)

/-- Let the value of a functor on an endomorphism factor through objects with a property. Then so
does the value on the integral matrix of the endomorphism. -/
theorem factorsThrough_map {D : Type*} [Category* D] [Preadditive D] [Linear R D]
    [HasBinaryBiproducts D] {P : ObjectProperty D} (hP : ∀ V W, P V → P W → P (V ⊞ W)) (G : C ⥤ D)
    [G.Additive] [G.Linear R] {e : X ⟶ X} {N : A}
    {g : (⨁ fun _ : Fin n ↦ X.obj) ⟶ ⨁ fun _ : Fin n ↦ X.obj}
    (hg : (of R A C).map g ≫ vecπ X b = vecπ X b ≫ (N • e))
    (he : FactorsThrough P ((map R A G).map e)) :
    FactorsThrough P ((map R A G).map ((of R A C).map g)) := by
  have key (i : Fin n) : FactorsThrough P ((map R A G).map
      ((of R A C).map g ≫ (of R A C).map (biproduct.π _ i))) := by
    rw [← coeff_vecπ hφ, ← coeff_of_comp, hg, ← coeff_map, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_smul]
    exact ((he.smul N).comp_left _).coeff hP _
  have h : (of R A C).map g = ∑ i, ((of R A C).map g ≫ (of R A C).map (biproduct.π _ i)) ≫
      (of R A C).map (biproduct.ι (fun _ : Fin n ↦ X.obj) i) := by
    simp_rw [← CategoryTheory.Functor.map_comp, ← Functor.map_sum, Category.assoc,
      ← Preadditive.comp_sum, biproduct.total, Category.comp_id]
  rw [h, Functor.map_sum]
  refine FactorsThrough.sum hP _ ?_ fun i _ ↦ ?_
  · simpa using (he.comp_left 0).comp_right 0
  · rw [CategoryTheory.Functor.map_comp]
    exact (key i).comp_right _

end

/-- Let `K` be an object of the idempotent completion of an extension of scalars. It is a direct
summand of an object `K'` that is the image of an integral idempotent, up to a denominator. If the
value of a functor on `K` is a direct summand of an object of the original category with a property
that is closed under sums, then so is the value on `K'`. -/
theorem exists_integral_summand.{u', v'} {R A C : Type*} [CommRing R] [Field A] [CharZero A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C]
    [Linear R C] [HasFiniteBiproducts C] (K : Karoubi (ScalarExtension R A C)) :
    ∃ (L : C) (N : R) (g : L ⟶ L) (K' : Karoubi (ScalarExtension R A C))
      (u : K' ⟶ (of R A C ⋙ toKaroubi _).obj L) (v : (of R A C ⋙ toKaroubi _).obj L ⟶ K'),
      algebraMap R A N ≠ 0 ∧ u ≫ v = 𝟙 K' ∧
      (of R A C ⋙ toKaroubi _).map g = algebraMap R A N • (v ≫ u) ∧ Nonempty (Retract K K') ∧
      ∀ {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear R D] [HasBinaryBiproducts D]
        (G : C ⥤ D) [G.Additive] [G.Linear R] {P : ObjectProperty D},
        (∀ V W, P V → P W → P (V ⊞ W)) → ∀ V, P V →
          Nonempty (Retract ((mapKaroubi R A G).obj K) ((of R A D ⋙ toKaroubi _).obj V)) →
            ∃ W, P W ∧
              Nonempty (Retract ((mapKaroubi R A G).obj K') ((of R A D ⋙ toKaroubi _).obj W)) := by
  obtain ⟨X, e, he⟩ := K
  obtain ⟨n, N, b, c, φ, g, hN, hφ, hcb, h₁, h₂⟩ := exists_matrix e
  let a := algebraMap R A N
  let q : (of R A C).obj (⨁ fun _ : Fin n ↦ X.obj) ⟶ (of R A C).obj (⨁ fun _ : Fin n ↦ X.obj) :=
    a⁻¹ • (of R A C).map g
  replace h₁ : vecι X c ≫ (of R A C).map g = a • (e ≫ vecι X c) := h₁.trans (Linear.smul_comp ..)
  replace h₂ : (of R A C).map g ≫ vecπ X b = a • (vecπ X b ≫ e) := h₂.trans (Linear.comp_smul ..)
  have hgg : (of R A C).map g ≫ (of R A C).map g = a • (of R A C).map g := by
    rw [← CategoryTheory.Functor.map_comp, ← of_map_smul]
    refine of_map_eq_of_comp_vecπ hφ ?_
    rw [CategoryTheory.Functor.map_comp, Category.assoc, h₂, of_map_smul, Linear.smul_comp, h₂,
      Linear.comp_smul, ← Category.assoc, h₂, Linear.smul_comp, Category.assoc, he]
  have hq : q ≫ q = q := by
    rw [Linear.smul_comp, Linear.comp_smul, hgg, smul_smul a⁻¹ a, inv_mul_cancel₀ hN, one_smul]
  have hq₁ : vecι X c ≫ q = e ≫ vecι X c := by
    rw [Linear.comp_smul, h₁, smul_smul, inv_mul_cancel₀ hN, one_smul]
  let K' : Karoubi (ScalarExtension R A C) := ⟨_, q, hq⟩
  refine ⟨_, N, g, K', K'.decompId_i, K'.decompId_p, hN, K'.decompId.symm, ?_, ⟨?_⟩, ?_⟩
  · refine Karoubi.hom_ext _ _ (.trans ?_ (congrArg (a • Karoubi.Hom.f ·) K'.decomp_p))
    change _ = a • a⁻¹ • (of R A C).map g
    rw [smul_smul, mul_inv_cancel₀ hN, one_smul]
    rfl
  · have hq₂ : q ≫ vecπ X b = vecπ X b ≫ e := by
      rw [Linear.smul_comp, h₂, smul_smul, inv_mul_cancel₀ hN, one_smul]
    exact ⟨⟨e ≫ vecι X c, (congrArg (e ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (e ≫ ·) hq₁))).trans (by rw [reassoc_of% he, reassoc_of% he])⟩,
      ⟨vecπ X b ≫ e, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) hq₂)))).trans
          (by rw [Category.assoc, Category.assoc, he, he])⟩,
      Karoubi.hom_ext _ _ ((Category.assoc _ _ _).trans (by
        rw [reassoc_of% hcb]
        exact he))⟩
  · intro D _ _ _ _ G _ _ P hP V hV ⟨r⟩
    obtain ⟨W, hW, f, f', hf⟩ := factorsThrough_map hφ hP G (e := e) (N := a) (g := g)
      (h₂.trans (Linear.comp_smul ..).symm)
      ⟨V, hV, r.i.f, r.r.f, congrArg Karoubi.Hom.f r.retract⟩
    let Q := (map R A G).map q
    have hQ : Q ≫ Q = Q := by rw [← CategoryTheory.Functor.map_comp, hq]
    have hQf : f ≫ (a⁻¹ • f') = Q := by
      rw [Linear.comp_smul, hf, ← CategoryTheory.Functor.map_smul]
    have hQ' : (Q ≫ f) ≫ (a⁻¹ • f') ≫ Q = Q := by rw [Category.assoc, reassoc_of% hQf, hQ, hQ]
    exact ⟨W, hW, ⟨⟨Q ≫ f, (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) hQ)))⟩, ⟨(a⁻¹ • f') ≫ Q,
        (Category.id_comp _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hQ))⟩,
      Karoubi.hom_ext _ _ hQ'⟩⟩

end ScalarExtension

/-- Let the second map of a distinguished triangle be zero on a direct summand `K` and an
isomorphism on its complement. Then the first object is a direct summand of a sum of shifts of `K`,
and `K` is a direct summand of it. -/
theorem nonempty_retract_of_distinguished {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {L P K : C} {a : L ⟶ P} {γ z : P ⟶ P} {d : P ⟶ L⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a γ d ∈ distTriang C) {u : K ⟶ P} {v : P ⟶ K} (huv : u ≫ v = 𝟙 K)
    (hu : u ≫ γ = 0) (h₁ : γ ≫ z = 𝟙 P - v ≫ u) (h₂ : z ≫ γ = 𝟙 P - v ≫ u) :
    Nonempty (Retract K L) ∧ Nonempty (Retract L (K ⊞ K⟦(-1 : ℤ)⟧)) := by
  obtain ⟨i, hi⟩ : ∃ i : K ⟶ L, u = i ≫ a := Triangle.coyoneda_exact₂ _ hT u hu
  have ha : a ≫ γ = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hd : γ ≫ d = 0 := comp_distTriang_mor_zero₂₃ _ hT
  replace hi : i ≫ a = u := hi.symm
  refine ⟨⟨i, a ≫ v, by rw [reassoc_of% hi, huv]⟩, ?_⟩
  have h₃ : a ≫ v ≫ u = a := by
    have := congrArg (a ≫ ·) h₁
    simp only [reassoc_of% ha, zero_comp, Preadditive.comp_sub, Category.comp_id] at this
    exact (sub_eq_zero.1 this.symm).symm
  have ht : (𝟙 L - a ≫ v ≫ i) ≫ a = 0 := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, Category.assoc, hi, h₃, sub_self]
  let δ : P⟦(-1 : ℤ)⟧ ⟶ L := (Triangle.mk a γ d).invRotate.mor₁
  obtain ⟨s, hs⟩ : ∃ s : L ⟶ P⟦(-1 : ℤ)⟧, 𝟙 L - a ≫ v ≫ i = s ≫ δ :=
    Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) _ ht
  have hd' : γ⟦(-1 : ℤ)⟧' ≫ d⟦(-1 : ℤ)⟧' = 0 := by
    rw [← Functor.map_comp, hd, Functor.map_zero]
  have hδ : γ⟦(-1 : ℤ)⟧' ≫ δ = 0 :=
    (Preadditive.comp_neg _ _).trans (neg_eq_zero.2 ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (shiftEquiv C (1 : ℤ)).unitIso.inv.app L) hd').trans zero_comp)))
  have h₄ : (v ≫ u)⟦(-1 : ℤ)⟧' ≫ δ = δ := by
    have := congrArg (·⟦(-1 : ℤ)⟧' ≫ δ) h₂
    simp only [Functor.map_comp, Category.assoc, hδ, comp_zero, Functor.map_sub,
      Preadditive.sub_comp, CategoryTheory.Functor.map_id, Category.id_comp] at this
    rw [Functor.map_comp, Category.assoc]
    exact (sub_eq_zero.1 this.symm).symm
  refine ⟨⟨biprod.lift (a ≫ v) (s ≫ v⟦(-1 : ℤ)⟧' ), biprod.desc i (u⟦(-1 : ℤ)⟧' ≫ δ), ?_⟩⟩
  rw [biprod.lift_desc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc, h₄, ← hs,
    add_sub_cancel]

/-- The value of an additive functor on a sum is a direct summand of a sum. -/
theorem nonempty_retract_biprod {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E] (F : C ⥤ E) [F.Additive] (T : D ⥤ E)
    [T.Additive] {X Y : C} [HasBinaryBiproduct X Y] {V W : D} [HasBinaryBiproduct V W]
    (r : Retract (F.obj X) (T.obj V)) (s : Retract (F.obj Y) (T.obj W)) :
    Nonempty (Retract (F.obj (X ⊞ Y)) (T.obj (V ⊞ W))) := by
  have h₁ : T.map (biprod.inl : V ⟶ V ⊞ W) ≫ T.map biprod.fst = 𝟙 _ := by
    rw [← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
  have h₂ : T.map (biprod.inr : W ⟶ V ⊞ W) ≫ T.map biprod.snd = 𝟙 _ := by
    rw [← Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]
  have h₃ : T.map (biprod.inl : V ⟶ V ⊞ W) ≫ T.map biprod.snd = 0 := by
    rw [← Functor.map_comp, biprod.inl_snd, Functor.map_zero]
  have h₄ : T.map (biprod.inr : W ⟶ V ⊞ W) ≫ T.map biprod.fst = 0 := by
    rw [← Functor.map_comp, biprod.inr_fst, Functor.map_zero]
  refine ⟨⟨F.map biprod.fst ≫ r.i ≫ T.map biprod.inl + F.map biprod.snd ≫ s.i ≫ T.map biprod.inr,
    T.map biprod.fst ≫ r.r ≫ F.map biprod.inl + T.map biprod.snd ≫ s.r ≫ F.map biprod.inr, ?_⟩⟩
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, reassoc_of% h₁,
    reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, zero_comp, comp_zero, add_zero, zero_add,
    r.retract_assoc, s.retract_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, biprod.total,
    CategoryTheory.Functor.map_id]

namespace ScalarExtension

variable {R A C : Type*} [CommRing R] [Field A] [CharZero A] [Algebra R A] [FaithfulSMul R A]
  [Algebra.IsAlgebraic R A] [Category* C] [Preadditive C] [Linear R C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear R]
  [Pretriangulated C]

/-- Let `K'` be the image of an integral idempotent, up to a denominator. Then the sum of `K'` and
of a shift of `K'` comes from an object of the category. -/
theorem exists_retract_shift {Q : C} {N : R} {g : Q ⟶ Q} {K' : Karoubi (ScalarExtension R A C)}
    {u : K' ⟶ (of R A C ⋙ toKaroubi _).obj Q} {v : (of R A C ⋙ toKaroubi _).obj Q ⟶ K'}
    (hN : algebraMap R A N ≠ 0) (huv : u ≫ v = 𝟙 K')
    (hg : (of R A C ⋙ toKaroubi _).map g = algebraMap R A N • (v ≫ u)) :
    ∃ L : C, Nonempty (Retract K' ((of R A C ⋙ toKaroubi _).obj L)) ∧
      Nonempty (Retract K' ((of R A C ⋙ toKaroubi _).obj (L⟦(1 : ℤ)⟧))) ∧
        Nonempty (Retract ((of R A C ⋙ toKaroubi _).obj L) (K' ⊞ K'⟦(-1 : ℤ)⟧)) := by
  obtain ⟨L, a, d, hL⟩ := distinguished_cocone_triangle₁ (N • 𝟙 Q - g)
  let T := of R A C ⋙ toKaroubi _
  let c := algebraMap R A N
  have hT : Triangle.mk (T.map a) (T.map (N • 𝟙 Q - g))
      (T.map d ≫ (T.commShiftIso (1 : ℤ)).hom.app L) ∈ distTriang _ := T.map_distinguished _ hL
  have hγ : T.map (N • 𝟙 Q - g) = c • (𝟙 _ - v ≫ u) := by
    rw [Functor.map_sub, hg, smul_sub]
    exact congrArg (· - _) (Karoubi.hom_ext _ _ ((of_map_smul N (𝟙 Q)).trans
      (congrArg (c • ·) ((of R A C).map_id Q))))
  have hu : u ≫ T.map (N • 𝟙 Q - g) = 0 := by
    rw [hγ, Linear.comp_smul, Preadditive.comp_sub, Category.comp_id, reassoc_of% huv, sub_self,
      smul_zero]
  have hv : T.map (N • 𝟙 Q - g) ≫ v = 0 := by
    rw [hγ, Linear.smul_comp, Preadditive.sub_comp, Category.id_comp, Category.assoc, huv,
      Category.comp_id, sub_self, smul_zero]
  obtain ⟨h₁, h₂⟩ := nonempty_retract_of_distinguished hT huv hu (z := c⁻¹ • 𝟙 (T.obj Q))
    (by rw [hγ, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hN, one_smul])
    (by rw [hγ, Linear.smul_comp, Category.id_comp, smul_smul, inv_mul_cancel₀ hN, one_smul])
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₃ _ hT v hv
  exact ⟨L, h₁, ⟨⟨u ≫ T.map d, (T.commShiftIso (1 : ℤ)).hom.app L ≫ φ, (Category.assoc _ _ _).trans
    ((congrArg (u ≫ ·) ((Category.assoc _ _ _).symm.trans hφ.symm)).trans huv)⟩⟩, h₂⟩

variable {D : Type*} [Category* D] [Preadditive D] [Linear R D] [HasBinaryBiproducts D]

/-- Let `H` be a family of functors on a triangulated category that the shift permutes. If the
values on an object `K` of the idempotent completion of an extension of scalars are direct summands
of objects with the properties `P j`, then `K` is a direct summand of an object `L` of the category
whose values are such direct summands. -/
theorem exists_lattice (H : ℤ → C ⥤ D) [∀ j, (H j).Additive] [∀ j, (H j).Linear R]
    (i : ∀ j, shiftFunctor C (-1 : ℤ) ⋙ H j ≅ H (-1 + j)) {P : ℤ → ObjectProperty D}
    (hP : ∀ j V W, P j V → P j W → P j (V ⊞ W)) (hP' : ∀ j V, P (-1 + j) V → P j V)
    (K : Karoubi (ScalarExtension R A C)) (hK : ∀ j, ∃ V, P j V ∧
      Nonempty (Retract ((mapKaroubi R A (H j)).obj K) ((of R A D ⋙ toKaroubi _).obj V))) :
    ∃ L : C, Nonempty (Retract K ((of R A C ⋙ toKaroubi _).obj L)) ∧ ∀ j, ∃ V, P j V ∧
      Nonempty (Retract ((of R A D ⋙ toKaroubi _).obj ((H j).obj L))
        ((of R A D ⋙ toKaroubi _).obj V)) := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨_, _, _, K', _, _, hN, huv, hg, ⟨r⟩, h⟩ := exists_integral_summand K
  obtain ⟨L, ⟨r₁⟩, -, ⟨r₂⟩⟩ := exists_retract_shift hN huv hg
  refine ⟨L, ⟨r.trans r₁⟩, fun j ↦ ?_⟩
  obtain ⟨V, hV, hr⟩ := hK j
  obtain ⟨V', hV', ⟨s⟩⟩ := h (H j) (hP j) V hV hr
  obtain ⟨W, hW, hr⟩ := hK (-1 + j)
  obtain ⟨W', hW', ⟨t⟩⟩ := h (H (-1 + j)) (hP (-1 + j)) W hW hr
  have e := karoubiShiftIso (ofKaroubiIso (R := R) A (H j))
    (ofKaroubiIso (R := R) A (H (-1 + j))) (n := -1)
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (i j) _)
  obtain ⟨r₃⟩ := nonempty_retract_biprod (mapKaroubi R A (H j)) (of R A D ⋙ toKaroubi _) s
    ((Retract.ofIso (e.app K')).trans t)
  exact ⟨_, hP j _ _ hV' (hP' j _ hW'), ⟨(Retract.ofIso
    ((ofKaroubiIso (R := R) A (H j)).symm.app L)).trans ((r₂.map _).trans r₃)⟩⟩

variable [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Linear R]

/-- Let the value of a functor that commutes with shifts on an object `K` of the idempotent
completion of an extension of scalars be a direct summand of an object with a property that is
closed under sums and shifts. Then `K` is a direct summand of an object of the category whose value
is such a direct summand. -/
theorem exists_lattice_of_commShift (T : C ⥤ D) [T.Additive] [T.Linear R] [T.CommShift ℤ]
    {P : ObjectProperty D} (hP : ∀ V W, P V → P W → P (V ⊞ W))
    (hP' : ∀ V, P V → P (V⟦(1 : ℤ)⟧)) {K : Karoubi (ScalarExtension R A C)} {V : D} (hV : P V)
    (r : Retract ((mapKaroubi R A T).obj K) ((of R A D ⋙ toKaroubi _).obj V)) :
    ∃ (L : C) (W : D), P W ∧ Nonempty (Retract K ((of R A C ⋙ toKaroubi _).obj L)) ∧
      Nonempty (Retract ((of R A D ⋙ toKaroubi _).obj (T.obj L))
        ((of R A D ⋙ toKaroubi _).obj W)) := by
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteProducts
  obtain ⟨_, _, _, K', _, _, hN, huv, hg, ⟨r₀⟩, h⟩ := exists_integral_summand K
  obtain ⟨L, -, ⟨r₁⟩, ⟨r₂⟩⟩ := exists_retract_shift hN huv hg
  obtain ⟨W, hW, ⟨s⟩⟩ := h T hP V hV ⟨r⟩
  let G := mapKaroubi R A T ⋙ shiftFunctor _ (1 : ℤ)
  obtain ⟨r₃⟩ := nonempty_retract_biprod G (of R A D ⋙ toKaroubi _) (X := K') (Y := K'⟦(-1 : ℤ)⟧)
    (V := W⟦(1 : ℤ)⟧) (W := W) ((s.map (shiftFunctor _ (1 : ℤ))).trans (.ofIso
      (((of R A D ⋙ toKaroubi _).commShiftIso (1 : ℤ)).symm.app W))) ((Retract.ofIso
        ((shiftFunctor _ (1 : ℤ)).mapIso (((mapKaroubi R A T).commShiftIso (-1 : ℤ)).app K') ≪≫
          shiftNegShift _ _)).trans s)
  exact ⟨L⟦(1 : ℤ)⟧, _, hP _ _ (hP' W hW) hW, ⟨r₀.trans r₁⟩, ⟨(Retract.ofIso
    ((ofKaroubiIso A T).symm.app _ ≪≫ (mapKaroubi R A T).mapIso
      (((of R A C ⋙ toKaroubi _).commShiftIso (1 : ℤ)).app L) ≪≫
        ((mapKaroubi R A T).commShiftIso (1 : ℤ)).app _)).trans ((r₂.map G).trans r₃)⟩⟩

end ScalarExtension

end WebsterWilliamson
