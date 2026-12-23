import Canon.Other.Proofs.Lemmas.Category.GradedProjective.TensorLocal
import Canon.Other.Proofs.Lemmas.Category.GradedProjective.Factor
import Canon.Other.Proofs.Lemmas.Category.GradedProjective

/-!
# Local modules induced along a map of graded algebras

A multiplicative linear map `φ : B → C` that keeps degrees sends projectives over `B` to
projectives over `C`. Suppose that the corner of `φ 1` is the image of `φ` up to the ideal of an
idempotent `e`. Then a module with local endomorphism ring that is a summand of the image of an
absolutely local module, and does not lie in the ideal of `e`, is absolutely local.

## Main definitions

* `Canon.GradedProjective.mapFunctor`: induction along `φ`.

## Main statements

* `Canon.GradedProjective.exists_idem_mem_factorIdeal`: locals lie in the ideal of one summand
  of one.
* `Canon.GradedProjective.exists_retract`: modules in the ideal of an idempotent are retracts of
  shifts of its summand.
* `Canon.GradedProjective.isAbsolutelyLocal_of_retract_map`: the criterion, with the class.
-/

noncomputable section

namespace Canon

open CategoryTheory Limits TensorProduct

open scoped Classical

section

variable {k C : Type*} [CommRing k] [Category C] [Preadditive C] [Linear k C]

/-- Conjugating by a retraction commutes with powers of the difference from a scalar. -/
lemma comp_pow_sub_algebraMap {Y L : C} {s : Y ⟶ L} {r : L ⟶ Y} (h : s ≫ r = 𝟙 Y) (f : Y ⟶ Y)
    (c : k) (m : ℕ) :
    s ≫ ((End.of (r ≫ f ≫ s) - algebraMap k (End L) c) ^ m) =
      ((End.of f - algebraMap k (End Y) c) ^ m) ≫ s := by
  induction m with
  | zero => exact (Category.comp_id s).trans (Category.id_comp s).symm
  | succ m ih =>
    have h1 : s ≫ (End.of (r ≫ f ≫ s) - algebraMap k (End L) c) =
        (End.of f - algebraMap k (End Y) c) ≫ s := by
      simp only [Algebra.algebraMap_eq_smul_one]
      show s ≫ (r ≫ f ≫ s - c • 𝟙 L) = (f - c • 𝟙 Y) ≫ s
      rw [Preadditive.comp_sub, Preadditive.sub_comp, Linear.comp_smul, Linear.smul_comp,
        Category.comp_id, Category.id_comp, reassoc_of% h]
    rw [pow_succ, pow_succ, End.mul_def, End.mul_def, reassoc_of% h1, ih, Category.assoc]

end

namespace GradedProjective

section

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] {X Y : GradedProjective 𝒜} {e : A}

lemma comp_mem_factorIdeal {W Z : GradedProjective 𝒜} (u : W ⟶ X) {g : X ⟶ Y} (v : Y ⟶ Z)
    (hg : ∀ i j, matrix g i j ∈ factorIdeal k e) (i : W.index) (j : Z.index) :
    matrix (u ≫ g ≫ v) i j ∈ factorIdeal k e := by
  rw [matrix_comp, matrix_comp, ← Matrix.mul_assoc]
  exact mul_matrix_mul_mem_factorIdeal hg _ _ i j

omit [SetLike.GradedMonoid 𝒜] in
lemma eq_zero_of_mem_factorIdeal_zero {a : A} (h : a ∈ factorIdeal k (0 : A)) : a = 0 := by
  have h0 : factorIdeal k (0 : A) ≤ ⊥ := Submodule.span_le.2 (by rintro _ ⟨a, b, rfl⟩; simp)
  exact (Submodule.mem_bot k).1 (h0 h)

variable (X e) in
/-- The endomorphisms with entries in the ideal of `e`. -/
def factorEnd : Submodule k (End X) where
  carrier := {f | ∀ i j, matrix f i j ∈ factorIdeal k e}
  add_mem' hf hg i j := add_mem (hf i j) (hg i j)
  zero_mem' _ _ := zero_mem _
  smul_mem' c _ hf i j := Submodule.smul_mem _ c (hf i j)

lemma mul_mem_factorEnd {f : End X} (hf : f ∈ factorEnd X e) (g : End X) :
    f * g ∈ factorEnd X e ∧ g * f ∈ factorEnd X e :=
  ⟨fun i j => by
      have h := comp_mem_factorIdeal g (𝟙 X) hf i j
      rwa [Category.comp_id] at h,
    fun i j => by
      have h := comp_mem_factorIdeal (𝟙 X) g hf i j
      rwa [Category.id_comp] at h⟩

/-- A module with local endomorphism ring whose idempotent lies in the ideal of `e` is a retract
of a shift of the summand of `e`. -/
lemma exists_retract (hind : iSupIndep 𝒜) (htop : ⨆ n, 𝒜 n = ⊤) [IsLocalRing (End X)]
    (he : e ∈ 𝒜 0) (hee : e * e = e) (hX : ∀ i j, X.idem i j ∈ factorIdeal k e) :
    ∃ (c : ℤ) (s : X ⟶ (shift c).obj (ofIdempotent 0 e he hee))
      (r : (shift c).obj (ofIdempotent 0 e he hee) ⟶ X), s ≫ r = 𝟙 X := by
  obtain ⟨g, ⟨c, u, v, rfl⟩, hu⟩ :=
    exists_isUnit_of_mem_span (X := X) (mem_span_factor hind htop he hee (𝟙 X) hX)
  obtain ⟨w, hw⟩ := hu.exists_left_inv
  exact ⟨c, u, v ≫ w, by rw [← Category.assoc]; exact hw⟩

omit [SetLike.GradedMonoid 𝒜] in
lemma factorIdeal_le_of_mem {e' : A} (h : e' ∈ factorIdeal k e) :
    factorIdeal k e' ≤ factorIdeal k e :=
  Submodule.span_le.2 (by rintro _ ⟨a, b, rfl⟩; exact mul_mul_mem_factorIdeal h a b)

/-- When degree zero elements add up to one, every module with local endomorphism ring lies in
the ideal of one of them. -/
lemma exists_idem_mem_factorIdeal {ι : Type*} [Fintype ι] (f : ι → A) (hf : ∀ t, f t ∈ 𝒜 0)
    (hsum : ∑ t, f t = 1) [IsLocalRing (End Y)] :
    ∃ t, ∀ p q, Y.idem p q ∈ factorIdeal k (f t) := by
  let M (t : ι) : End Y := homMk (Y.idem * Matrix.diagonal (fun _ => f t) * Y.idem)
    (fun p q => by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
      refine sum_mem fun a _ => ?_
      have := SetLike.GradedMul.mul_mem
        (SetLike.GradedMul.mul_mem (Y.idem_mem p a) (hf t)) (Y.idem_mem a q)
      rwa [add_zero, sub_add_sub_cancel] at this)
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Y.idem_mul_idem])
    (by rw [Matrix.mul_assoc, Y.idem_mul_idem])
  have e1 : ∑ t : ι, Matrix.diagonal (fun _ : Y.index => f t) = 1 := by
    rw [← Matrix.diagonal_one, ← hsum]
    exact (map_sum (Matrix.diagonalAddMonoidHom Y.index A) (fun t => fun _ => f t)
      Finset.univ).symm.trans (congrArg Matrix.diagonal (funext fun _ => Finset.sum_apply _ _ _))
  have e : (1 : End Y) = ∑ t, M t := by
    refine hom_ext ?_
    show Y.idem = matrixHom Y Y (∑ t, M t)
    rw [map_sum]
    show _ = ∑ t, Y.idem * Matrix.diagonal (fun _ => f t) * Y.idem
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, e1, Matrix.mul_one, Y.idem_mul_idem]
  have h1 : (1 : End Y) ∈ Submodule.span k (Set.range M) :=
    e ▸ sum_mem fun t _ => Submodule.subset_span ⟨t, rfl⟩
  obtain ⟨_, ⟨t, rfl⟩, hu⟩ := exists_isUnit_of_mem_span h1
  refine ⟨t, fun p q => ?_⟩
  have hM : M t ∈ factorEnd Y (f t) := fun p q =>
    mul_matrix_mul_mem_factorIdeal (M := Matrix.diagonal fun _ => f t) (fun a b => by
      rcases eq_or_ne a b with rfl | hab
      · rw [Matrix.diagonal_apply_eq]
        exact self_mem_factorIdeal (f t)
      · rw [Matrix.diagonal_apply_ne _ hab]; exact zero_mem _) _ _ p q
  obtain ⟨w, hw⟩ := hu.exists_right_inv
  have := (mul_mem_factorEnd hM w).1 p q
  rw [hw] at this
  exact this

/-- A module with local endomorphism ring that is a retract of a sum is a retract of a term. -/
lemma exists_retract_of_sum {ι : Type*} [Fintype ι] [IsLocalRing (End Y)] {s : Y ⟶ X}
    {r : X ⟶ Y} (h : s ≫ r = 𝟙 Y) {Z : ι → GradedProjective 𝒜} (σ : ∀ t, Z t ⟶ X)
    (ρ : ∀ t, X ⟶ Z t) (hsum : ∑ t, ρ t ≫ σ t = 𝟙 X) :
    ∃ (t : ι) (s' : Y ⟶ Z t) (r' : Z t ⟶ Y), s' ≫ r' = 𝟙 Y := by
  obtain ⟨t, -, ht⟩ := exists_isUnit_of_sum_eq_id Finset.univ (fun t => s ≫ ρ t)
    (fun t => σ t ≫ r) (by
      simp only [Category.assoc]
      rw [← Preadditive.comp_sum]
      simp only [← Category.assoc (ρ _)]
      rw [← Preadditive.sum_comp, hsum, Category.id_comp, h])
  exact ⟨t, s ≫ ρ t, (σ t ≫ r) ≫ CategoryTheory.inv ((s ≫ ρ t) ≫ σ t ≫ r),
    by rw [← Category.assoc, IsIso.hom_inv_id]⟩

section map

variable {B C : Type*} [Ring B] [Algebra k B] [Ring C] [Algebra k C] {ℬ : ℤ → Submodule k B}
  {𝒞 : ℤ → Submodule k C} [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞]
  (φ : B →ₙₐ[k] C) (hφ : ∀ ⦃n : ℤ⦄ ⦃b : B⦄, b ∈ ℬ n → φ b ∈ 𝒞 n)

omit [Algebra k B] [Algebra k C] in
lemma matrix_map_mul {ι ι' ι'' : Type*} [Fintype ι'] {F : Type*} [FunLike F B C]
    [AddMonoidHomClass F B C] [MulHomClass F B C] (φ : F) (M : Matrix ι ι' B)
    (N : Matrix ι' ι'' B) : (M * N).map φ = M.map φ * N.map φ := by
  ext p q
  simp [Matrix.mul_apply, map_sum, map_mul]

/-- The module induced along `φ`. -/
@[simps index deg idem]
def mapObj (L : GradedProjective ℬ) : GradedProjective 𝒞 where
  index := L.index
  deg := L.deg
  idem := L.idem.map φ
  idem_mem i j := hφ (L.idem_mem i j)
  idem_mul_idem := by rw [← matrix_map_mul, L.idem_mul_idem]

/-- Induction along `φ`: apply it to the entries. -/
@[simps obj]
def mapFunctor : GradedProjective ℬ ⥤ GradedProjective 𝒞 where
  obj := mapObj φ hφ
  map {L L'} f := homMk ((matrix f).map φ) (fun i j => hφ (matrix_mem f i j))
    ((matrix_map_mul φ L.idem (matrix f)).symm.trans
      (congrArg (fun M => M.map φ) (idem_mul_matrix f)))
    ((matrix_map_mul φ (matrix f) L'.idem).symm.trans
      (congrArg (fun M => M.map φ) (matrix_mul_idem f)))
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext (matrix_map_mul φ _ _)

instance : (mapFunctor φ hφ).Additive where
  map_add {_ _ _ _} := hom_ext (Matrix.ext fun _ _ => map_add φ _ _)

/-- Induction along `φ` of endomorphisms. -/
def mapEnd (L : GradedProjective ℬ) : End L →ₐ[k] End (mapObj φ hφ L) where
  toFun f := (mapFunctor φ hφ).map f
  map_one' := (mapFunctor φ hφ).map_id L
  map_mul' _ _ := (mapFunctor φ hφ).map_comp _ _
  map_zero' := (mapFunctor φ hφ).map_zero L L
  map_add' _ _ := (mapFunctor φ hφ).map_add
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one]
    exact hom_ext <| Matrix.ext fun _ _ => map_smul φ c _

omit [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞] in
/-- A grading of two factors gives one of their tensor product. -/
lemma iSup_tensorPiece {A' : Type*} [Ring A'] [Algebra k A'] {𝒜' : ℤ → Submodule k A'}
    (hA : ⨆ n, 𝒜' n = ⊤) (hB : ⨆ n, ℬ n = ⊤) : ⨆ n, tensorPiece 𝒜' ℬ n = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
  | tmul a b =>
    have ha : a ∈ ⨆ n, 𝒜' n := hA ▸ Submodule.mem_top
    have hb : b ∈ ⨆ n, ℬ n := hB ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun a => a ⊗ₜ[k] b ∈ ⨆ n, tensorPiece 𝒜' ℬ n) ha
      (fun d a ha => ?_) (by simp) fun y z hy hz => by rw [add_tmul]; exact add_mem hy hz
    refine Submodule.iSup_induction _ (motive := fun b => a ⊗ₜ[k] b ∈ ⨆ n, tensorPiece 𝒜' ℬ n) hb
      (fun d' b hb => ?_) (by simp) fun y z hy hz => by rw [tmul_add]; exact add_mem hy hz
    exact Submodule.mem_iSup_of_mem (d + d') (tmul_mem_tensorPiece ha hb)

omit [SetLike.GradedMonoid ℬ] [SetLike.GradedMonoid 𝒞] in
lemma map_mem_of_mem_tensorPiece {A' : Type*} [Ring A'] [Algebra k A'] {𝒜' : ℤ → Submodule k A'}
    (ψ : A' ⊗[k] B →ₙₐ[k] C)
    (hψ : ∀ ⦃i j : ℤ⦄ ⦃a : A'⦄ ⦃b : B⦄, a ∈ 𝒜' i → b ∈ ℬ j → ψ (a ⊗ₜ b) ∈ 𝒞 (i + j))
    ⦃d : ℤ⦄ ⦃z : A' ⊗[k] B⦄ (hz : z ∈ tensorPiece 𝒜' ℬ d) : ψ z ∈ 𝒞 d := by
  refine (tensorPiece_le (S := (𝒞 d).comap (ψ : A' ⊗[k] B →ₗ[k] C)) fun j a b ha hb => ?_) hz
  have h := hψ ha hb
  rwa [add_sub_cancel] at h

/-- The corner of `φ 1` is the image of `φ` up to the ideal of the idempotent `e`, and the
gradings are such that this holds degree by degree. -/
structure SplitsModulo (φ : B →ₙₐ[k] C) (ℬ : ℤ → Submodule k B) (𝒞 : ℤ → Submodule k C) (e : C) :
    Prop where
  mem : ∀ y, φ 1 * y * φ 1 ∈ LinearMap.range (φ : B →ₗ[k] C) ⊔ factorIdeal k e
  indep : iSupIndep 𝒞
  iSup_eq_top : ⨆ n, 𝒞 n = ⊤
  iSup_eq_top' : ⨆ n, ℬ n = ⊤
  mem_zero : e ∈ 𝒞 0

variable {φ} {e : C}

omit [SetLike.GradedMonoid ℬ] in
/-- An element of the corner splits degree by degree. -/
lemma SplitsModulo.exists_split (h : SplitsModulo φ ℬ 𝒞 e)
    (hφ : ∀ ⦃n : ℤ⦄ ⦃b : B⦄, b ∈ ℬ n → φ b ∈ 𝒞 n) {d : ℤ} {y : C} (hy : y ∈ 𝒞 d)
    (hc : φ 1 * y * φ 1 = y) : ∃ z ∈ ℬ d, y - φ z ∈ factorIdeal k e := by
  have hle : LinearMap.range (φ : B →ₗ[k] C) ⊔ factorIdeal k e ≤
      ⨆ d, (ℬ d).map (φ : B →ₗ[k] C) ⊔ gradedFactor 𝒞 e d := by
    refine sup_le ?_ ((factorIdeal_le h.iSup_eq_top _).trans (iSup_mono fun _ => le_sup_right))
    rw [LinearMap.range_eq_map, ← h.iSup_eq_top', Submodule.map_iSup]
    exact iSup_mono fun _ => le_sup_left
  obtain ⟨_, ⟨z, hz, rfl⟩, u, hu, hzu⟩ := Submodule.mem_sup.1
    (mem_of_mem_iSup h.indep (fun d => sup_le
      (by rintro _ ⟨b, hb, rfl⟩; exact hφ hb) (gradedFactor_le h.mem_zero d)) hy
      (hle (hc ▸ h.mem y)))
  refine ⟨z, hz, ?_⟩
  rw [← hzu]
  show φ z + u - φ z ∈ _
  rw [add_sub_cancel_left]
  refine Submodule.span_le.2 ?_ hu
  rintro _ ⟨j, a, b, -, -, rfl⟩
  exact mul_mem_factorIdeal _ a b

/-- Modulo the ideal, endomorphisms of an induced module are induced. -/
lemma exists_sub_mapEnd_mem (h : SplitsModulo φ ℬ 𝒞 e) {L : GradedProjective ℬ}
    (f : End (mapObj φ hφ L)) :
    ∃ F, f - mapEnd φ hφ L F ∈ factorEnd (mapObj φ hφ L) e := by
  let f' : Matrix L.index L.index C := matrix f
  have hf : f' = L.idem.map φ * f' * L.idem.map φ :=
    ((congrArg (fun M => M * _) (idem_mul_matrix f)).trans (matrix_mul_idem f)).symm
  have hl : ∀ p q, φ 1 * L.idem.map φ p q = L.idem.map φ p q := fun p q => by
    rw [Matrix.map_apply, ← map_mul, one_mul]
  have hr : ∀ p q, L.idem.map φ p q * φ 1 = L.idem.map φ p q := fun p q => by
    rw [Matrix.map_apply, ← map_mul, mul_one]
  have h1 : ∀ p q, φ 1 * f' p q * φ 1 = f' p q := fun p q => by
    rw [hf]
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  choose z hz hzf using fun p q => h.exists_split hφ (matrix_mem f p q) (h1 p q)
  let Z : Matrix L.index L.index B := Matrix.of z
  refine ⟨homMk (L.idem * Z * L.idem) (fun p q => ?_)
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, L.idem_mul_idem])
    (by rw [Matrix.mul_assoc, L.idem_mul_idem]), fun p q => ?_⟩
  · simp only [Matrix.mul_apply, Finset.sum_mul]
    refine sum_mem fun b _ => sum_mem fun a _ => ?_
    have := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem (L.idem_mem p a) (hz a b))
      (L.idem_mem b q)
    have e : L.deg p - L.deg a + (L.deg a - L.deg b) + (L.deg b - L.deg q) = L.deg p - L.deg q := by
      ring
    exact e ▸ this
  · show (f' - (L.idem * Z * L.idem).map φ) p q ∈ _
    rw [matrix_map_mul, matrix_map_mul, hf, ← Matrix.sub_mul, ← Matrix.mul_sub]
    exact mul_matrix_mul_mem_factorIdeal hzf _ _ p q

end map

end

section field

variable {k B C : Type*} [Field k] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
  {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C} [SetLike.GradedMonoid ℬ]
  [SetLike.GradedMonoid 𝒞] (φ : B →ₙₐ[k] C) (hφ : ∀ ⦃n : ℤ⦄ ⦃b : B⦄, b ∈ ℬ n → φ b ∈ 𝒞 n)
  {e : C} (hspl : SplitsModulo φ ℬ 𝒞 e)

include hspl in
/-- Modulo the ideal, an endomorphism of a shift of an induced absolutely local module is a
scalar plus a nilpotent. -/
lemma exists_pow_sub_mem {L : GradedProjective ℬ} (hL : IsAbsolutelyLocal L) (c : ℤ)
    (f : End ((shift c).obj (mapObj φ hφ L))) :
    ∃ (a : k) (t : ℕ), (f - algebraMap k _ a) ^ t ∈
      factorEnd ((shift c).obj (mapObj φ hφ L)) e := by
  let X := mapObj φ hφ L
  let g : End X := homMk (matrix (X := (shift c).obj X) (Y := (shift c).obj X) f)
    (fun p q => (add_sub_add_right_eq_sub (X.deg p) (X.deg q) c) ▸
      matrix_mem (X := (shift c).obj X) (Y := (shift c).obj X) f p q)
    (idem_mul_matrix (X := (shift c).obj X) f) (matrix_mul_idem (Y := (shift c).obj X) f)
  obtain ⟨F, hF⟩ := exists_sub_mapEnd_mem hφ hspl g
  obtain ⟨a, t, ht⟩ := hL.2 F
  refine ⟨a, t, ?_⟩
  set N := factorEnd X e
  have h0 : g - algebraMap k (End X) a - mapEnd φ hφ L (F - algebraMap k _ a) ∈ N := by
    convert hF using 1
    rw [map_sub, AlgHom.commutes]
    abel
  have key : ∀ m, (g - algebraMap k (End X) a) ^ m -
      mapEnd φ hφ L (F - algebraMap k _ a) ^ m ∈ N := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, sub_self]; exact zero_mem _
    | succ m ih =>
      rw [pow_succ, pow_succ]
      have e : ∀ x y x' y' : End X, x * y - x' * y' = (x - x') * y + x' * (y - y') :=
        fun _ _ _ _ => by rw [sub_mul, mul_sub]; abel
      rw [e]
      exact add_mem (mul_mem_factorEnd ih _).1 (mul_mem_factorEnd h0 _).2
  have h := key t
  rw [← map_pow, ht, map_zero, sub_zero] at h
  rw [show f - algebraMap k _ a = (shift c).mapEnd X (g - algebraMap k (End X) a) from hom_ext rfl,
    ← map_pow]
  exact h

lemma IsAbsolutelyLocal.of_retract {Y L : GradedProjective 𝒞} (hL : IsAbsolutelyLocal L)
    (hY : 𝟙 Y ≠ 0) (s : Y ⟶ L) (r : L ⟶ Y) (h : s ≫ r = 𝟙 Y) : IsAbsolutelyLocal Y := by
  refine ⟨hY, fun f => ?_⟩
  obtain ⟨c, t, ht⟩ := hL.2 (End.of (r ≫ f ≫ s))
  refine ⟨c, t, ?_⟩
  have key := comp_pow_sub_algebraMap (k := k) h f c
  have h2 := key t
  rw [ht, comp_zero] at h2
  calc (f - algebraMap k (End Y) c) ^ t = (((f - algebraMap k (End Y) c) ^ t) ≫ s) ≫ r := by
        rw [Category.assoc, h, Category.comp_id]
    _ = 0 := by rw [← h2, zero_comp]

variable {φ}

include hspl in
/-- A module with local endomorphism ring that is a retract of a shift of an induced absolutely
local module and is outside the ideal is absolutely local, and its class is that of the induced
module up to classes of modules in the ideal. -/
theorem isAbsolutelyLocal_of_retract_map (hfin : ∀ n, (𝒞 n).FG)
    (S : Submodule (LaurentPolynomial ℤ) (K0 𝒞)) {L : GradedProjective ℬ}
    (hL : IsAbsolutelyLocal L) (hX : K0.of (mapObj φ hφ L) ∈ S)
    (hrest : ∀ Y : GradedProjective 𝒞, IsLocalRing (End Y) →
      (∀ p q, Y.idem p q ∈ factorIdeal k e) → K0.of Y ∈ S)
    {Y : GradedProjective 𝒞} [IsLocalRing (End Y)]
    (hY : ¬∀ p q, Y.idem p q ∈ factorIdeal k e) {c : ℤ}
    (s : Y ⟶ (shift c).obj (mapObj φ hφ L))
    (r : (shift c).obj (mapObj φ hφ L) ⟶ Y) (h : s ≫ r = 𝟙 Y) :
    IsAbsolutelyLocal Y ∧ K0.of Y ∈ S := by
  let X := (shift c).obj (mapObj φ hφ L)
  have h0 : 𝟙 Y ≠ 0 := fun e => one_ne_zero (α := End Y) e
  have hunit : ∀ {W : GradedProjective 𝒞} (_ : ¬∀ p q, W.idem p q ∈ factorIdeal k e)
      {a : k}, a • End.of (𝟙 W) ∈ factorEnd W e → a = 0 := fun {W} hW {a} ha => by
    by_contra hne
    refine hW fun p q => ?_
    have := Submodule.smul_mem _ a⁻¹ ha
    rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    exact this p q
  constructor
  · refine ⟨h0, fun f => ?_⟩
    obtain ⟨a, t, ht⟩ := exists_pow_sub_mem φ hφ hspl hL c (End.of (r ≫ f ≫ s))
    refine ⟨a, ?_⟩
    have key := comp_pow_sub_algebraMap (k := k) h f a
    have hmem : (f - algebraMap k (End Y) a) ^ t ∈ factorEnd Y e := fun p q => by
      have := comp_mem_factorIdeal s r ht p q
      rw [← Category.assoc, key t, Category.assoc, h, Category.comp_id] at this
      exact this
    have hloc : IsUnit (f - algebraMap k (End Y) a) ∨ IsNilpotent (f - algebraMap k (End Y) a) := by
      have := finiteDimensional_hom hfin Y Y
      have : FiniteDimensional k (End Y) := this
      refine isUnit_or_isNilpotent (k := k) (fun e he => ?_) _
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel e 1) with hu | hu
      · exact .inr (hu.mul_eq_left.1 he)
      · exact .inl (hu.mul_right_eq_zero.1 (by rw [sub_mul, one_mul, he.eq, sub_self]))
    refine hloc.resolve_left fun hu => hY fun p q => ?_
    obtain ⟨w, hw⟩ := (hu.pow t).exists_right_inv
    have := (mul_mem_factorEnd hmem w).1 p q
    rw [hw] at this
    exact this
  · obtain ⟨N, Z, σ, ρ, hσρ, horth, hsum, hloc, hK⟩ :=
      exists_local_decomposition hfin X
    obtain ⟨t₀, -, ht₀⟩ := exists_isUnit_of_sum_eq_id Finset.univ
      (fun t => s ≫ ρ t) (fun t => σ t ≫ r) (by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum]
        simp only [← Category.assoc (ρ _)]
        rw [← Preadditive.sum_comp, hsum, Category.id_comp, h])
    have := hloc t₀
    obtain ⟨ι⟩ := nonempty_iso_of_retract (s ≫ ρ t₀)
      ((σ t₀ ≫ r) ≫ CategoryTheory.inv ((s ≫ ρ t₀) ≫ σ t₀ ≫ r))
      (by rw [← Category.assoc, IsIso.hom_inv_id]) h0
    have hZ₀ : ¬∀ p q, (Z t₀).idem p q ∈ factorIdeal k e := fun hz => hY fun p q => by
      have := comp_mem_factorIdeal ι.hom (g := 𝟙 (Z t₀)) ι.inv hz p q
      rw [Category.id_comp, ι.hom_inv_id] at this
      exact this
    have hothers : ∀ t ≠ t₀, K0.of (Z t) ∈ S := fun t ht => by
      refine hrest _ (hloc t) ?_
      by_contra hzt
      obtain ⟨a, m, ha⟩ := exists_pow_sub_mem φ hφ hspl hL c (End.of (ρ t ≫ σ t))
      have key : ∀ (t' : Fin N) (b : k), σ t' ≫ ρ t ≫ σ t = b • σ t' → ∀ j : ℕ,
          σ t' ≫ ((End.of (ρ t ≫ σ t) - algebraMap k (End X) a) ^ j) =
            (b - a) ^ j • σ t' := by
        intro t' b hb j
        induction j with
        | zero =>
          rw [pow_zero, pow_zero, one_smul]
          exact Category.comp_id _
        | succ j ih =>
          rw [pow_succ, End.mul_def, Algebra.algebraMap_eq_smul_one]
          show σ t' ≫ (ρ t ≫ σ t - a • 𝟙 X) ≫ _ = _
          rw [← Category.assoc, Preadditive.comp_sub, hb, Linear.comp_smul, Category.comp_id,
            ← sub_smul, Linear.smul_comp, ← Algebra.algebraMap_eq_smul_one (R := k), ih, smul_smul,
            pow_succ']
      have h1 : (1 - a) ^ m = 0 := hunit hzt fun p q => by
        have := comp_mem_factorIdeal (σ t) (ρ t) ha p q
        rw [← Category.assoc, key t 1 (by rw [reassoc_of% hσρ t, one_smul]) m,
          Linear.smul_comp, hσρ] at this
        exact this
      have h2 : (0 - a) ^ m = 0 := hunit hZ₀ fun p q => by
        have := comp_mem_factorIdeal (σ t₀) (ρ t₀) ha p q
        rw [← Category.assoc, key t₀ 0
          (by rw [reassoc_of% horth t₀ t ht.symm, zero_comp, zero_smul]) m,
          Linear.smul_comp, hσρ] at this
        exact this
      have e1 := pow_eq_zero_iff'.1 h1
      have e2 := pow_eq_zero_iff'.1 h2
      exact one_ne_zero (α := k) (by linear_combination e1.1 - e2.1)
    have hsum' : K0.of X = ∑ t, K0.of (Z t) := hK
    rw [K0.of_eq_of_iso ι, eq_sub_of_add_eq' (show ∑ t ∈ Finset.univ.erase t₀, K0.of (Z t) +
      K0.of (Z t₀) = K0.of X by rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), hsum'])]
    refine S.sub_mem ?_ (S.sum_mem fun t ht => hothers t (Finset.ne_of_mem_erase ht))
    rw [← K0.T_smul_of]
    exact S.smul_mem _ hX

end field

end GradedProjective

end Canon

end
