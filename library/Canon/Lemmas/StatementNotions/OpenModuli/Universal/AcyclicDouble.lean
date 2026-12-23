/-
Families of complexes made acyclic by adjoining an element with boundary one.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.GradedComplex

/-!
# Acyclic doubles

The double of a complex `M` is `M ⊗ K[ε]` with `ε² = 0` and `dε = 1`: it contains `M` and is
contractible. Functors that act on a family of complexes act on the doubles, and any map between
products of doubles is an isomorphism in homology, so that no comparison maps are needed.

## Main definitions

* `StatementNotions.OpenModuli.double`: the doubles of a family of complexes.

## Main results

* `StatementNotions.OpenModuli.isHomologyIso_zero_double`: zero is a quasi-isomorphism between
  doubles.
-/

universe w v u

noncomputable section

namespace StatementNotions.OpenModuli

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open scoped TensorProduct DirectSum

variable {R : Type w} [CommRing R] {ι : Type u} (M : ComplexFamily.{w, v} R ι)

/-- The elements of degree `n` of the double: `x + y ε` with `x` of degree `n` and `y` of degree
`n - 1`. -/
def doubleDeg (a : ι) (n : ℤ) : Submodule R (M.obj a × M.obj a) :=
  (M.deg a n).prod (M.deg a (n - 1))

/-- The part `x` of degree `n` of the double. -/
def firstPart (a : ι) (n : ℤ) : M.deg a n →ₗ[R] doubleDeg M a n :=
  LinearMap.codRestrict _ (LinearMap.inl R _ _ ∘ₗ (M.deg a n).subtype) fun x => ⟨x.2, zero_mem _⟩

/-- The part `y ε` of degree `n + 1` of the double. -/
def secondPart (a : ι) (n : ℤ) : M.deg a n →ₗ[R] doubleDeg M a (n + 1) :=
  LinearMap.codRestrict _ (LinearMap.inr R _ _ ∘ₗ (M.deg a n).subtype)
    fun x => ⟨zero_mem _, by simp⟩

/-- Every element of the double is uniquely a sum of homogeneous ones. -/
@[instance_reducible]
def doubleDecomposition (a : ι) : DirectSum.Decomposition (doubleDeg M a) :=
  let P := (GComplex.ofFamily M a).parts
  let I := fun n => DirectSum.lof R ℤ (fun n => doubleDeg M a n) n
  decompositionOfLinearMap ((DirectSum.toModule R ℤ _ (fun n => I n ∘ₗ firstPart M a n) ∘ₗ P).coprod
      (DirectSum.toModule R ℤ _ (fun n => I (n + 1) ∘ₗ secondPart M a n) ∘ₗ P))
    (fun x => by
      have h₁ : DirectSum.coeLinearMap (doubleDeg M a) ∘ₗ
          DirectSum.toModule R ℤ _ (fun n => I n ∘ₗ firstPart M a n) =
          LinearMap.inl R _ _ ∘ₗ DirectSum.coeLinearMap (M.deg a) :=
        DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => by
          simp [I, DirectSum.toModule_lof, DirectSum.coeLinearMap_lof]
          rfl
      have h₂ : DirectSum.coeLinearMap (doubleDeg M a) ∘ₗ
          DirectSum.toModule R ℤ _ (fun n => I (n + 1) ∘ₗ secondPart M a n) =
          LinearMap.inr R _ _ ∘ₗ DirectSum.coeLinearMap (M.deg a) :=
        DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => by
          simp [I, DirectSum.toModule_lof, DirectSum.coeLinearMap_lof]
          rfl
      refine (map_add (DirectSum.coeLinearMap (doubleDeg M a)) _ _).trans ?_
      refine (congrArg₂ (· + ·) (LinearMap.congr_fun h₁ (P x.1))
        (LinearMap.congr_fun h₂ (P x.2))).trans ?_
      refine (congrArg₂ (fun y z : M.obj a => ((y, 0) + (0, z) : M.obj a × M.obj a))
        ((GComplex.ofFamily M a).coe_parts x.1) ((GComplex.ofFamily M a).coe_parts x.2)).trans ?_
      simp)
    (fun n ⟨x, hx⟩ => by
      have h : ∀ {m : ℤ} (_ : m + 1 = n) (hy : x.2 ∈ M.deg a m),
          I (m + 1) (secondPart M a m ⟨x.2, hy⟩) = I n ⟨(0, x.2), zero_mem _, hx.2⟩ := by
        rintro m rfl hy
        rfl
      refine (congrArg₂ (fun u v : ⨁ n, doubleDeg M a n => u + v)
        ((congrArg (DirectSum.toModule R ℤ _ fun n => I n ∘ₗ firstPart M a n)
          ((GComplex.ofFamily M a).parts_of_mem hx.1)).trans (DirectSum.toModule_lof ..))
        (((congrArg (DirectSum.toModule R ℤ _ fun n => I (n + 1) ∘ₗ secondPart M a n)
          ((GComplex.ofFamily M a).parts_of_mem hx.2)).trans (DirectSum.toModule_lof ..)).trans
            (h (sub_add_cancel n 1) hx.2))).trans ?_
      refine (map_add (I n) _ _).symm.trans (congrArg (I n) (Subtype.ext ?_))
      exact Prod.ext (add_zero _) (zero_add _))

/-- The sign map anticommutes with the differential. -/
theorem d_degreeSign {a : ι} (x : M.obj a) :
    M.d a (degreeSign M a x) + degreeSign M a (M.d a x) = 0 :=
  (GComplex.ofFamily M a).induction (P := fun x => M.d a (degreeSign M a x) +
    degreeSign M a (M.d a x) = 0) (by simp) (fun {n x} hx => by
      rw [degreeSign_apply M hx, degreeSign_apply M (M.d_mem hx), Int.negOnePow_sub,
        Int.negOnePow_one, Units.smul_def, Units.smul_def, map_zsmul]
      simp)
    (fun x y hx hy => by
      simp only [map_add]
      rw [add_add_add_comm, hx, hy, add_zero]) x

/-- The sign map is its own inverse. -/
theorem degreeSign_degreeSign {a : ι} (x : M.obj a) : degreeSign M a (degreeSign M a x) = x :=
  (GComplex.ofFamily M a).induction (P := fun x => degreeSign M a (degreeSign M a x) = x) (by simp)
    (fun {n x} hx => by
      rw [degreeSign_apply M hx, Units.smul_def, map_zsmul, degreeSign_apply M hx, Units.smul_def,
        smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul])
    (fun x y hx hy => by rw [map_add, map_add, hx, hy]) x

/-- The doubles of a family of complexes: `d (x + y ε) = d x + (-1) ^ |y| y + (d y) ε`. -/
@[reducible]
def double : ComplexFamily.{w, v} R ι where
  obj a := ModuleCat.of R (M.obj a × M.obj a)
  deg := doubleDeg M
  decomposition := doubleDecomposition M
  d a := (M.d a ∘ₗ LinearMap.fst R _ _ + degreeSign M a ∘ₗ LinearMap.snd R _ _).prod
    (M.d a ∘ₗ LinearMap.snd R _ _)
  d_mem {a n x} hx := by
    refine ⟨add_mem (M.d_mem hx.1) ?_, M.d_mem hx.2⟩
    show degreeSign M a x.2 ∈ _
    rw [degreeSign_apply M hx.2, Units.smul_def]
    exact zsmul_mem hx.2 _
  d_d {a} x := by
    have h : M.d a (degreeSign M a x.2) + degreeSign M a (M.d a x.2) = 0 := d_degreeSign M x.2
    refine Prod.ext ?_ (M.d_d x.2)
    show M.d a (M.d a x.1 + degreeSign M a x.2) + degreeSign M a (M.d a x.2) = 0
    rw [map_add, M.d_d, zero_add, h]

/-- The contraction of the double: `x + y ε` goes to `(-1) ^ |x| x ε`. -/
def doubleContraction (a : ι) : (double M).obj a →ₗ[R] (double M).obj a :=
  LinearMap.inr R _ _ ∘ₗ degreeSign M a ∘ₗ LinearMap.fst R _ _

theorem d_doubleContraction (a : ι) (x : (double M).obj a) :
    (double M).d a (doubleContraction M a x) + doubleContraction M a ((double M).d a x) = x := by
  refine Prod.ext ?_ ?_
  · show M.d a 0 + degreeSign M a (degreeSign M a x.1) + 0 = x.1
    rw [degreeSign_degreeSign, map_zero, zero_add, add_zero]
  · show M.d a (degreeSign M a x.1) + degreeSign M a (M.d a x.1 + degreeSign M a x.2) = x.2
    rw [map_add, degreeSign_degreeSign, ← add_assoc, d_degreeSign, zero_add]

/-- The contraction has degree one. -/
theorem doubleContraction_mem {a : ι} {n : ℤ} {x : (double M).obj a} (hx : x ∈ (double M).deg a n) :
    doubleContraction M a x ∈ (double M).deg a (n + 1) := by
  refine ⟨zero_mem _, ?_⟩
  show degreeSign M a x.1 ∈ _
  rw [degreeSign_apply M hx.1, Units.smul_def, add_sub_cancel_right]
  exact zsmul_mem hx.1 _

/-- The contraction of the first factor contracts a product. -/
theorem tensorD_doubleContraction {a b : ι} (x : (double M).obj a) (y : (double M).obj b) :
    tensorD (double M) (double M) a b (doubleContraction M a x ⊗ₜ y) +
      TensorProduct.map (doubleContraction M a) LinearMap.id
        (tensorD (double M) (double M) a b (x ⊗ₜ y)) = x ⊗ₜ y := by
  refine (GComplex.ofFamily (double M) a).induction (P := fun x =>
    tensorD (double M) (double M) a b (doubleContraction M a x ⊗ₜ y) +
      TensorProduct.map (doubleContraction M a) LinearMap.id
        (tensorD (double M) (double M) a b (x ⊗ₜ y)) = x ⊗ₜ y) (by simp) (fun {n x} hx => ?_)
    (fun x x' hx hx' => ?_) x
  · rw [tensorD_tmul _ _ (doubleContraction_mem M hx), tensorD_tmul _ _ hx, map_add,
      TensorProduct.map_tmul, LinearMap.id_apply, Units.smul_def, Units.smul_def, map_zsmul,
      TensorProduct.map_tmul, LinearMap.id_apply, Int.negOnePow_succ, Units.val_neg, neg_smul,
      add_add_add_comm, neg_add_cancel, add_zero, ← TensorProduct.add_tmul, d_doubleContraction]
  · rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, map_add, map_add,
      add_add_add_comm, hx, hx']

variable {κ : Type*} (N : ComplexFamily.{w, v} R κ)

/-- Zero is a quasi-isomorphism from a product of doubles to a double. -/
theorem isHomologyIso_zero_double (a b : ι) (c : κ) :
    IsHomologyIso (tensorD (double M) (double M) a b) ((double N).d c) 0 := by
  refine ⟨by simp, fun x hx _ => ⟨TensorProduct.map (doubleContraction M a) LinearMap.id x, ?_⟩,
    fun z hz => ⟨0, map_zero _, doubleContraction N c z, ?_⟩⟩
  · have h : tensorD (double M) (double M) a b ∘ₗ
        TensorProduct.map (doubleContraction M a) LinearMap.id +
        TensorProduct.map (doubleContraction M a) LinearMap.id ∘ₗ
          tensorD (double M) (double M) a b = LinearMap.id :=
      TensorProduct.ext' fun x y => tensorD_doubleContraction M x y
    have := LinearMap.congr_fun h x
    rwa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx, map_zero,
      add_zero] at this
  · have := d_doubleContraction N c z
    rw [hz, map_zero, add_zero] at this
    simpa using this

end StatementNotions.OpenModuli

end
