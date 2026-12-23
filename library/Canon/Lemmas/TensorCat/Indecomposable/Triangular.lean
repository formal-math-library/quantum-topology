/-
The modules over the upper triangular matrices, as a bimodule category over vector spaces.
-/
import Canon.Lemmas.TensorCat.FiniteModules.Semisimple
import Canon.Lemmas.TensorCat.FiniteModules.VectAction
import Canon.TensorCat.TC.Vect
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Modules over the upper triangular matrices

The algebra of the upper triangular matrices of size two has two simple modules, which are linked by
an extension.  Its modules are a bimodule category over vector spaces that is not semisimple.

* `TensorCat.TriangularModules.modules k`: this bimodule category.
* `killedBy a`: the modules on which `a` acts as zero; `linked`: the modules in which the nilpotent
  matrix unit is injective on the image of the second diagonal one.
* `exists_split`, `hom_eq_zero`: every module is the sum of one killed by the first diagonal matrix
  unit and a linked one, and there is no morphism from the first kind to the second.
* `isZero_or_isZero`, `eq_zero_or_eq_one`: a decomposition without morphisms in either direction has
  a summand zero, because the algebra has no central idempotents but `0` and `1`.
-/

noncomputable section

namespace TensorCat.TriangularModules

open CategoryTheory CategoryTheory.Limits TensorProduct FiniteModules ModuleCat

universe w

variable (k : Type w) [Field k]

/-- The algebra of the upper triangular matrices of size two. -/
def triangular : Subalgebra k (Matrix (Fin 2) (Fin 2) k) where
  carrier := {x | x 1 0 = 0}
  mul_mem' {x y} hx hy := by simp_all [Matrix.mul_apply, Fin.sum_univ_two]
  add_mem' {x y} hx hy := by simp_all
  algebraMap_mem' r := by simp [Matrix.algebraMap_matrix_apply]

/-- The modules over the upper triangular matrices, as a bimodule category over vector spaces. -/
def modules : FinBimodCat k (FinTensorCat.vect k) (FinTensorCat.vect k) where
  carrier := FGModuleCat.{w} (triangular k)
  leftAction := vectLeftAction k (triangular k)
  rightAction := vectRightAction k (triangular k)
  bimodule := vectBimoduleCategory k (triangular k)
  isFiniteAbelian := isFiniteAbelian k (triangular k)
  leftAction_bilinear := isRightExactBilinear_vectLeftAction k (triangular k)
  rightAction_bilinear := isRightExactBilinear_vectRightAction k (triangular k)

/-- The matrix with the given entries. -/
def mat (a b c : k) : triangular k := ⟨!![a, b; 0, c], by simp [triangular]⟩

variable {k}

theorem exists_eq_mat (x : triangular k) : ∃ a b c, x = mat k a b c :=
  ⟨x.1 0 0, x.1 0 1, x.1 1 1, Subtype.ext (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat]
    exact x.2)⟩

theorem mat_mul_mat (a b c a' b' c' : k) :
    mat k a b c * mat k a' b' c' = mat k (a * a') (a * b' + b * c') (c * c') :=
  Subtype.ext (by simp [mat])

theorem one_eq_mat : (1 : triangular k) = mat k 1 0 1 :=
  Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [mat])

/-- The modules on which the element `a` acts as zero. -/
def killedBy (a : triangular k) : ObjectProperty (FGModuleCat.{w} (triangular k)) :=
  fun m => ∀ x : m, a • x = 0

variable (k) in
/-- The modules on which the action of the second diagonal matrix unit factors through that of the
nilpotent one. -/
def linked : ObjectProperty (FGModuleCat.{w} (triangular k)) :=
  fun m => ∃ g : m →ₗ[k] m, ∀ x : m, mat k 0 0 1 • x = g (mat k 0 1 0 • x)

theorem killedBy_actObj {a : triangular k} {m : FGModuleCat.{w} (triangular k)}
    (V : FGModuleCat.{w} k) (h : killedBy a m) : killedBy a (actObj k m V) := fun z => by
  obtain ⟨z', rfl⟩ : ∃ z' : TensorProduct k m V, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero => exact smul_zero (A := TensorProduct k m V) _
  | tmul x v => exact (congrArg (fun y => TensorProduct.tmul k y v) (h x)).trans (zero_tmul _ v)
  | add z z' hz hz' =>
    exact (smul_add a _ _).trans ((congrArg₂ (· + ·) hz hz').trans (add_zero 0))

theorem linked_actObj {m : FGModuleCat.{w} (triangular k)} (V : FGModuleCat.{w} k)
    (h : linked k m) : linked k (actObj k m V) := by
  obtain ⟨g, hg⟩ := h
  let g' : TensorProduct k m V →ₗ[k] TensorProduct k m V := g.rTensor V
  refine ⟨g', fun z => ?_⟩
  obtain ⟨z', rfl⟩ : ∃ z' : TensorProduct k m V, z' = z := ⟨z, rfl⟩
  induction z' using TensorProduct.induction_on with
  | zero =>
    exact (smul_zero (A := TensorProduct k m V) _).trans ((map_zero g').symm.trans
      (congrArg g' (smul_zero (A := TensorProduct k m V) _).symm))
  | tmul x v => exact congrArg (fun y => TensorProduct.tmul k y v) (hg x)
  | add z z' hz hz' =>
    exact (smul_add (mat k 0 0 1) _ _).trans ((congrArg₂ (· + ·) hz hz').trans
      ((map_add g' _ _).symm.trans (congrArg g' (smul_add (mat k 0 1 0) _ _).symm)))

/-- There is no morphism from a module killed by the first diagonal matrix unit to a linked one. -/
theorem hom_eq_zero {p q : FGModuleCat.{w} (triangular k)} (hp : killedBy (mat k 1 0 0) p)
    (hq : linked k q)
    (f : p ⟶ q) : f = 0 := by
  obtain ⟨g, hg⟩ := hq
  apply FGModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h₁ : mat k 0 1 0 • x = 0 := by
    rw [← hp (mat k 0 1 0 • x), smul_smul, mat_mul_mat]
    simp
  have h₂ : mat k 0 0 1 • x = x := by
    have h := congrArg (· • x) (one_eq_mat (k := k))
    have e : mat k 1 0 1 = mat k 1 0 0 + mat k 0 0 1 := Subtype.ext (by simp [mat])
    rw [e] at h
    simpa [add_smul, hp x] using h.symm
  calc f.hom.hom x = f.hom.hom (mat k 0 0 1 • x) := by rw [h₂]
    _ = mat k 0 0 1 • f.hom.hom x := map_smul _ _ _
    _ = g (f.hom.hom (mat k 0 1 0 • x)) :=
      (hg _).trans (congrArg g (map_smul f.hom.hom _ _).symm)
    _ = 0 := by rw [h₁, map_zero, map_zero]

theorem exists_projection (m : FGModuleCat.{w} (triangular k)) :
    ∃ f : m →ₗ[triangular k] m, (∀ x, f (f x) = f x) ∧ (∀ x, mat k 1 0 0 • f x = 0) ∧
      ∃ g : m →ₗ[k] m, ∀ x, f x = 0 → mat k 0 0 1 • x = g (mat k 0 1 0 • x) := by
  let N : m →ₗ[k] m := Algebra.lsmul k k m (mat k 0 1 0)
  obtain ⟨s, hs⟩ := N.rangeRestrict.exists_rightInverse_of_surjective N.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  have hN (x : m) : mat k 0 1 0 • g (mat k 0 1 0 • x) = mat k 0 1 0 • x := by
    have h₁ : g (N x) = s (N.rangeRestrict x) := LinearMap.congr_fun hg (N.rangeRestrict x)
    have h₂ := congrArg Subtype.val (LinearMap.congr_fun hs (N.rangeRestrict x))
    exact (congrArg N h₁).trans h₂
  have hy (x : m) : mat k 0 1 0 • (x - g (mat k 0 1 0 • x)) = 0 := by rw [smul_sub, hN, sub_self]
  have hc (c : k) (x : m) : mat k 0 c 0 • x = c • mat k 0 1 0 • x ∧
      mat k 0 0 c • x = c • mat k 0 0 1 • x := by
    constructor <;> rw [← smul_assoc] <;> congr 1 <;> exact Subtype.ext (by simp [mat])
  let f : m →ₗ[triangular k] m :=
    { toFun := fun x => mat k 0 0 1 • (x - g (mat k 0 1 0 • x))
      map_add' := fun x y => by
        rw [smul_add, map_add, ← smul_add]
        congr 1
        abel
      map_smul' := fun r x => by
        obtain ⟨a, b, c, rfl⟩ := exists_eq_mat r
        have h₁ (y : m) : mat k a b c • mat k 0 0 1 • y = b • mat k 0 1 0 • y +
            c • mat k 0 0 1 • y := by
          rw [← (hc b y).1, ← (hc c y).2, smul_smul, mat_mul_mat, ← add_smul]
          congr 1
          exact Subtype.ext (by simp [mat])
        have h₂ : mat k 0 1 0 • mat k a b c • x = c • mat k 0 1 0 • x := by
          rw [← (hc c x).1, smul_smul, mat_mul_mat]
          simp
        have h₃ : mat k 0 0 1 • mat k a b c • x = c • mat k 0 0 1 • x := by
          rw [← (hc c x).2, smul_smul, mat_mul_mat]
          simp
        rw [RingHom.id_apply, h₁, hy, smul_zero, zero_add, h₂, map_smul, smul_sub, h₃, smul_sub,
          smul_sub, smul_comm (mat k 0 0 1) c] }
  have hf (x : m) : f x = mat k 0 0 1 • (x - g (mat k 0 1 0 • x)) := rfl
  refine ⟨f, fun x => ?_, fun x => ?_, (Algebra.lsmul k k m (mat k 0 0 1)) ∘ₗ g, fun x hx => ?_⟩
  · have h₁ : mat k 0 1 0 * mat k 0 0 1 = mat k 0 1 0 := by rw [mat_mul_mat]; simp
    have h₂ : mat k 0 0 1 * mat k 0 0 1 = mat k 0 0 1 := by rw [mat_mul_mat]; simp
    rw [hf, hf x, smul_smul (mat k 0 1 0), h₁, hy, map_zero, sub_zero, smul_smul, h₂]
  · have h₁ : mat k 1 0 0 * mat k 0 0 1 = 0 := by
      rw [mat_mul_mat]
      exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [mat])
    rw [hf, smul_smul, h₁, zero_smul]
  · exact sub_eq_zero.1 ((smul_sub _ _ _).symm.trans hx)

/-- Every module is the direct sum of a module killed by the first diagonal matrix unit and a linked
one. -/
theorem exists_split (m : FGModuleCat.{w} (triangular k)) :
    ∃ (p q : FGModuleCat.{w} (triangular k)) (b : BinaryBicone p q),
      killedBy (mat k 1 0 0) p ∧ linked k q ∧ Nonempty b.IsBilimit ∧ Nonempty (m ≅ b.pt) := by
  obtain ⟨f, hf, hf', g, hg⟩ := exists_projection m
  let f' : m →ₗ[triangular k] m := LinearMap.id - f
  have h (x : m) : f (f' x) = 0 := by simp [f', hf]
  let p : FGModuleCat.{w} (triangular k) := FGModuleCat.of _ (LinearMap.range f)
  let q : FGModuleCat.{w} (triangular k) := FGModuleCat.of _ (LinearMap.range f')
  let b : BinaryBicone p q :=
    { pt := m
      fst := FGModuleCat.ofHom f.rangeRestrict
      snd := FGModuleCat.ofHom f'.rangeRestrict
      inl := FGModuleCat.ofHom (LinearMap.range f).subtype
      inr := FGModuleCat.ofHom (LinearMap.range f').subtype
      inl_fst := FGModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        obtain ⟨_, y, rfl⟩ := x
        exact hf y))
      inl_snd := FGModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        obtain ⟨_, y, rfl⟩ := x
        exact sub_eq_zero.2 (hf y).symm))
      inr_fst := FGModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        obtain ⟨_, y, rfl⟩ := x
        exact h y))
      inr_snd := FGModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
        obtain ⟨_, y, rfl⟩ := x
        exact (congrArg (f' y - ·) (h y)).trans (sub_zero _))) }
  refine ⟨p, q, b, ?_, ?_, ⟨isBinaryBilimitOfTotal b ?_⟩, ⟨Iso.refl m⟩⟩
  · rintro ⟨_, y, rfl⟩
    exact Subtype.ext (hf' y)
  · refine ⟨(f'.rangeRestrict.restrictScalars k) ∘ₗ g ∘ₗ
      ((LinearMap.range f').subtype.restrictScalars k), ?_⟩
    rintro ⟨_, y, rfl⟩
    refine Subtype.ext ?_
    change mat k 0 0 1 • f' y = f' (g (mat k 0 1 0 • f' y))
    rw [← hg _ (h y), map_smul]
    exact congrArg _ ((congrArg (f' y - ·) (h y)).trans (sub_zero _)).symm
  · apply FGModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact add_sub_cancel (f x) x

/-- A diagonal entry, as a ring homomorphism. -/
def entry (i : Fin 2) : triangular k →+* k where
  toFun x := x.1 i i
  map_one' := by simp
  map_mul' x y := by
    have hx : x.1 1 0 = 0 := x.2
    have hy : y.1 1 0 = 0 := y.2
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  map_zero' := rfl
  map_add' _ _ := rfl

/-- If a diagonal entry of `a` is zero, there is a module that is not zero and is killed by `a`. -/
theorem exists_killedBy_not_isZero {a : triangular k} {i : Fin 2} (ha : entry i a = 0) :
    ∃ m : FGModuleCat.{w} (triangular k), killedBy a m ∧ ¬ IsZero m := by
  refine ⟨FGModuleCat.of _ (triangular k ⧸ RingHom.ker (entry (k := k) i)), fun x => ?_,
    fun h => ?_⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 (RingHom.mem_ker.2 ((map_mul _ a y).trans
      (by rw [ha, zero_mul])))
  · have h₁ := (isZero_iff_subsingleton _).1 h
    have h₂ : (Submodule.Quotient.mk 1 : triangular k ⧸ RingHom.ker (entry (k := k) i)) = 0 :=
      h₁.elim _ _
    simpa [RingHom.mem_ker] using (Submodule.Quotient.mk_eq_zero _).1 h₂

variable (k) in
/-- There is a linked module that is not zero, the algebra itself. -/
theorem exists_linked_not_isZero :
    ∃ m : FGModuleCat.{w} (triangular k), linked k m ∧ ¬ IsZero m := by
  obtain ⟨m, ⟨e⟩⟩ : ∃ m : FGModuleCat.{w} (triangular k),
      Nonempty (m ≃ₗ[triangular k] triangular k) := ⟨FGModuleCat.of _ (triangular k), ⟨.refl _ _⟩⟩
  let t (x : triangular k) : triangular k := mat k 0 0 (x.1 0 1)
  have ht (a b c : k) : t (mat k a b c) = mat k 0 0 b := rfl
  have hadd (x y : triangular k) : t (x + y) = t x + t y := Subtype.ext (by simp [t, mat])
  have hmul (c : k) (x : triangular k) : t (mat k c 0 c * x) = mat k c 0 c * t x := by
    obtain ⟨a, b, d, rfl⟩ := exists_eq_mat x
    rw [mat_mul_mat, ht, ht, mat_mul_mat]
    simp
  have hc (c : k) : algebraMap k (triangular k) c = mat k c 0 c := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mat, Matrix.algebraMap_matrix_apply])
  let g : m →ₗ[k] m :=
    { toFun := fun x => e.symm (t (e x))
      map_add' := fun x y => by rw [map_add, hadd, map_add]
      map_smul' := fun c x => by
        rw [RingHom.id_apply, ← algebraMap_smul (triangular k) c x,
          ← algebraMap_smul (triangular k) c, hc, e.map_smul, smul_eq_mul, hmul, ← smul_eq_mul,
          e.symm.map_smul] }
  refine ⟨m, ⟨g, fun x => e.injective ?_⟩, fun h => ?_⟩
  · change _ = e (e.symm _)
    obtain ⟨a, b, c, h⟩ := exists_eq_mat (e x)
    rw [e.apply_symm_apply, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, mat_mul_mat,
      mat_mul_mat, ht]
    simp
  · exact one_ne_zero (e.symm.injective (((isZero_iff_subsingleton _).1 h).elim _ (e.symm 0)))

section Connected

variable {A : Type w} [Ring A]

/-- Let the modules over a ring without central idempotents other than `0` and `1` be decomposed
into two classes without morphisms between them.  Then one of the two classes is zero. -/
theorem isZero_or_isZero (hA : ∀ e : A, e * e = e → (∀ x, e * x = x * e) → e = 0 ∨ e = 1)
    {P Q : ObjectProperty (FGModuleCat.{w} A)}
    (hdec : ∃ (p q : FGModuleCat.{w} A) (b : BinaryBicone p q),
      P p ∧ Q q ∧ Nonempty b.IsBilimit ∧ Nonempty (FGModuleCat.of A A ≅ b.pt))
    (h : ∀ p q, P p → Q q → ∀ f : p ⟶ q, f = 0) (h' : ∀ p q, P p → Q q → ∀ f : q ⟶ p, f = 0) :
    (∀ m, P m → IsZero m) ∨ ∀ m, Q m → IsZero m := by
  obtain ⟨p, q, b, hp, hq, ⟨hb⟩, ⟨i⟩⟩ := hdec
  -- the map out of the ring that an element determines
  let r (m : FGModuleCat.{w} A) (x : m) : FGModuleCat.of A A ⟶ m :=
    FGModuleCat.ofHom (LinearMap.toSpanSingleton A m x)
  have hr (m : FGModuleCat.{w} A) (x : m) (a : A) : (r m x).hom.hom a = a • x := rfl
  let π₁ : FGModuleCat.of A A ⟶ FGModuleCat.of A A := i.hom ≫ b.fst ≫ b.inl ≫ i.inv
  let π₂ : FGModuleCat.of A A ⟶ FGModuleCat.of A A := i.hom ≫ b.snd ≫ b.inr ≫ i.inv
  have hsum : π₁ + π₂ = 𝟙 _ := by
    calc π₁ + π₂ = i.hom ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ i.inv := by simp [π₁, π₂]
      _ = 𝟙 _ := by simp [IsBilimit.binary_total hb]
  have hπ (π : FGModuleCat.of A A ⟶ FGModuleCat.of A A) (a : A) :
      π.hom.hom a = (a * π.hom.hom (1 : A) : A) := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h₁₁ : π₁ ≫ π₁ = π₁ := by simp [π₁]
  have h₁₂ (f : FGModuleCat.of A A ⟶ FGModuleCat.of A A) : π₁ ≫ f ≫ π₂ = 0 := by
    have := h p q hp hq (b.inl ≫ i.inv ≫ f ≫ i.hom ≫ b.snd)
    simp only [π₁, π₂, Category.assoc]
    rw [reassoc_of% this]
    simp
  have h₂₁ (f : FGModuleCat.of A A ⟶ FGModuleCat.of A A) : π₂ ≫ f ≫ π₁ = 0 := by
    have := h' p q hp hq (b.inr ≫ i.inv ≫ f ≫ i.hom ≫ b.fst)
    simp only [π₁, π₂, Category.assoc]
    rw [reassoc_of% this]
    simp
  let e : A := π₁.hom.hom (1 : A)
  have he : π₂.hom.hom (1 : A) = (1 - e : A) := by
    have := congrArg (fun f => f.hom.hom (1 : A)) hsum
    exact eq_sub_of_add_eq' this
  have hee : e * e = e := by
    have := congrArg (fun f => f.hom.hom (1 : A)) h₁₁
    exact (hπ π₁ e).symm.trans this
  have hex (x : A) : e * x = x * e := by
    have h₁ : e * x * (1 - e) = 0 := by
      have := congrArg (fun f => f.hom.hom (1 : A)) (h₁₂ (r _ x))
      rw [← he]
      exact (hπ π₂ (e * x)).symm.trans this
    have h₂ : (1 - e) * x * e = 0 := by
      have := congrArg (fun f => f.hom.hom (1 : A)) (h₂₁ (r _ x))
      rw [← he]
      exact (hπ π₁ (π₂.hom.hom (1 : A) * x)).symm.trans this
    rw [mul_sub, mul_one, sub_eq_zero] at h₁
    rw [sub_mul, sub_mul, one_mul, sub_eq_zero] at h₂
    rw [h₁, h₂]
  rcases hA e hee hex with h0 | h1
  · refine Or.inl fun m hm => (isZero_iff_subsingleton m).2 ⟨fun x y => ?_⟩
    have hz (x : m) : x = 0 := by
      have h₃ : π₂ ≫ r m x = 0 := by
        have := h' m q hm hq (b.inr ≫ i.inv ≫ r m x)
        simp only [π₂, Category.assoc, this, comp_zero]
      have := congrArg (fun f => f.hom.hom (1 : A)) h₃
      rw [h0, sub_zero] at he
      exact (one_smul A x).symm.trans ((congrArg (· • x) he).symm.trans this)
    rw [hz x, hz y]
  · refine Or.inr fun m hm => (isZero_iff_subsingleton m).2 ⟨fun x y => ?_⟩
    have hz (x : m) : x = 0 := by
      have h₃ : π₁ ≫ r m x = 0 := by
        have := h p m hp hm (b.inl ≫ i.inv ≫ r m x)
        simp only [π₁, Category.assoc, this, comp_zero]
      have := congrArg (fun f => f.hom.hom (1 : A)) h₃
      exact (one_smul A x).symm.trans ((congrArg (· • x) h1).symm.trans this)
    rw [hz x, hz y]

end Connected

variable (k : Type w) [Field k]

/-- The only central idempotents among the upper triangular matrices are `0` and `1`. -/
theorem eq_zero_or_eq_one (e : triangular k) (he : e * e = e) (h : ∀ x, e * x = x * e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨a, b, c, rfl⟩ := exists_eq_mat e
  have h₁ := congrArg (fun x : triangular k => x.1 0 1) (h (mat k 0 1 0))
  have h₂ := congrArg (fun x : triangular k => (x.1 0 0, x.1 0 1)) he
  rw [mat_mul_mat] at h₂
  rw [mat_mul_mat, mat_mul_mat] at h₁
  simp only [mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.mk.injEq]
    at h₁ h₂
  obtain rfl : a = c := by simpa using h₁
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 h₂.1 with rfl | rfl
  · obtain rfl : b = 0 := by simpa using h₂.2.symm
    exact Or.inl (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [mat]))
  · obtain rfl : b = 0 := by simpa using h₂.2
    exact Or.inr one_eq_mat.symm

end TensorCat.TriangularModules

end
