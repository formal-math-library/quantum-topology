/-
The complexification of a real supermanifold.
-/
import Canon.Lemmas.Published5.ComplexTensor
import Canon.Supergeometry.Supermanifold

/-!
# The complexification of a real supermanifold

A real supermanifold gives one over `ℂ`, on the same space, whose functions are the complex
combinations of functions on the real supermanifold.

## Main definitions

* `Published5.Complexification.algebra A`: the superalgebra `ℂ ⊗ A`.
* `Published5.Complexification.grassmannEquiv p q V`: on superdomains the complexified functions are
  the functions with complex coefficients.
* `Published5.Complexification.complexification M`: the complexification of `M`.
-/

open TopologicalSpace TensorProduct
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Published5.Complexification

open ComplexTensor

/-- The complexification of a real superalgebra. -/
def algebra (A : SuperCommAlgebra.{u}) : SuperCommAlgebra.{u} where
  carrier := ℂ ⊗[ℝ] A
  parity := Algebra.TensorProduct.congr AlgEquiv.refl A.parity
  parity_parity z := ComplexTensor.ext
    ((re_map A.parity.toAlgHom _).trans ((congrArg A.parity (re_map A.parity.toAlgHom z)).trans
      (A.parity_parity _)))
    ((im_map A.parity.toAlgHom _).trans ((congrArg A.parity (im_map A.parity.toAlgHom z)).trans
      (A.parity_parity _)))
  even_comm z w h := by
    have h1 : A.parity (re z) = re z := (re_map A.parity.toAlgHom z).symm.trans (congrArg re h)
    have h2 : A.parity (im z) = im z := (im_map A.parity.toAlgHom z).symm.trans (congrArg im h)
    induction w with
    | zero => simp
    | tmul c a =>
      rw [eq_re_add_im z]
      simp [add_mul, mul_add, A.even_comm _ a h1, A.even_comm _ a h2, mul_comm]
    | add w w' hw hw' => rw [mul_add, add_mul, hw, hw']
  odd_comm z w h := by
    have h1 : A.parity (re z) = -re z :=
      (re_map A.parity.toAlgHom z).symm.trans ((congrArg re h).trans (map_neg re z))
    have h2 : A.parity (im z) = -im z :=
      (im_map A.parity.toAlgHom z).symm.trans ((congrArg im h).trans (map_neg im z))
    induction w with
    | zero => simp
    | tmul c a =>
      rw [eq_re_add_im z]
      simp [add_mul, mul_add, A.odd_comm _ a h1, A.odd_comm _ a h2, mul_comm]
    | add w w' hw hw' => rw [mul_add, map_add, add_mul, hw, hw']

/-- The complexification of a homomorphism. -/
def hom {A B : SuperCommAlgebra.{u}} (f : SuperCommAlgebra.Hom A B) :
    SuperCommAlgebra.Hom (algebra A) (algebra B) where
  toAlgHom := Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f.toAlgHom
  map_parity z := by
    refine ComplexTensor.ext ?_ ?_
    · refine (re_map f.toAlgHom _).trans ((congrArg f (re_map A.parity.toAlgHom z)).trans ?_)
      refine (f.map_parity _).trans ?_
      exact ((re_map B.parity.toAlgHom _).trans (congrArg B.parity (re_map f.toAlgHom z))).symm
    · refine (im_map f.toAlgHom _).trans ((congrArg f (im_map A.parity.toAlgHom z)).trans ?_)
      refine (f.map_parity _).trans ?_
      exact ((im_map B.parity.toAlgHom _).trans (congrArg B.parity (im_map f.toAlgHom z))).symm

section Grassmann

open Supermanifold

variable {p q : ℕ}

/-- The basis of the exterior algebra of `𝕜^q` by the products of distinct generators. -/
abbrev basis (𝕜 : Type) [RCLike 𝕜] (q : ℕ) :
    Module.Basis (Finset (Fin q)) 𝕜 (ExteriorAlgebra 𝕜 (Fin q → 𝕜)) :=
  (Pi.basisFun 𝕜 (Fin q)).ExteriorAlgebra

/-- The real exterior algebra inside the complex one. -/
def ofRealExterior (q : ℕ) :
    ExteriorAlgebra ℝ (Fin q → ℝ) →ₐ[ℝ] ExteriorAlgebra ℂ (Fin q → ℂ) :=
  ExteriorAlgebra.lift ℝ ⟨(ExteriorAlgebra.ι ℂ).restrictScalars ℝ ∘ₗ
    Complex.ofRealCLM.toLinearMap.compLeft (Fin q), fun _ => ExteriorAlgebra.ι_sq_zero _⟩

theorem ofRealExterior_ι (v : Fin q → ℝ) :
    ofRealExterior q (ExteriorAlgebra.ι ℝ v) = ExteriorAlgebra.ι ℂ fun j => (v j : ℂ) :=
  ExteriorAlgebra.lift_ι_apply ℝ _ _ v

theorem ofRealExterior_basis (s : Finset (Fin q)) :
    ofRealExterior q (basis ℝ q s) = basis ℂ q s := by
  rw [basis, basis, ExteriorAlgebra.basis_apply, ExteriorAlgebra.basis_apply]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, map_list_prod,
    List.map_ofFn]
  congr 2
  funext i
  refine (ofRealExterior_ι _).trans (congrArg _ (funext fun j => ?_))
  simp only [Function.comp_apply, Pi.basisFun_apply, Pi.single_apply]
  split_ifs <;> simp

theorem repr_ofRealExterior (w : ExteriorAlgebra ℝ (Fin q → ℝ)) (s : Finset (Fin q)) :
    (basis ℂ q).repr (ofRealExterior q w) s = ((basis ℝ q).repr w s : ℂ) := by
  have h : ofRealExterior q w = ∑ t, ((basis ℝ q).repr w t : ℂ) • basis ℂ q t := by
    conv_lhs => rw [← (basis ℝ q).sum_repr w]
    refine (map_sum (ofRealExterior q) _ _).trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [map_smul, ofRealExterior_basis]
    rfl
  rw [h, Module.Basis.repr_sum_self]

theorem involute_ofRealExterior (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    CliffordAlgebra.involute (ofRealExterior q w) =
      ofRealExterior q (CliffordAlgebra.involute w) := by
  have h : ((CliffordAlgebra.involute : ExteriorAlgebra ℂ (Fin q → ℂ) →ₐ[ℂ] _).restrictScalars
      ℝ).comp (ofRealExterior q) = (ofRealExterior q).comp CliffordAlgebra.involute :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun v => by
      change CliffordAlgebra.involute (ofRealExterior q (ExteriorAlgebra.ι ℝ v)) =
        ofRealExterior q (CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v))
      refine ((congrArg _ (ofRealExterior_ι v)).trans (CliffordAlgebra.involute_ι _)).trans ?_
      refine Eq.trans ?_ (congrArg (ofRealExterior q) (CliffordAlgebra.involute_ι v)).symm
      rw [map_neg]
      exact congrArg _ (ofRealExterior_ι v).symm)
  exact DFunLike.congr_fun h w

variable {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The real functions on a superdomain as complex functions. -/
def ofRealFunctions (p q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) :
    grassmannFunctions p q V →ₐ[ℝ] grassmannFunctions p q V ℂ where
  toFun f := ⟨fun x => ofRealExterior q (f.1 x), fun s => by
    simp only [repr_ofRealExterior]
    exact Complex.ofRealCLM.contDiff.comp_contMDiff (f.2 s)⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' f g := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' f g := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' r := Subtype.ext (funext fun _ => AlgHom.commutes _ r)

/-- The complexification of the functions on a real superdomain. -/
def grassmannHom (p q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) :
    ℂ ⊗[ℝ] grassmannFunctions p q V →ₐ[ℂ] grassmannFunctions p q V ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _) (ofRealFunctions p q V)
    fun c _ => Algebra.commutes c _

theorem grassmannHom_tmul (c : ℂ) (f : grassmannFunctions p q V) (x : V) :
    (grassmannHom p q V (c ⊗ₜ f)).1 x = c • ofRealExterior q (f.1 x) :=
  (congrFun (congrArg Subtype.val (Algebra.TensorProduct.lift_tmul _ _ _ c f)) x).trans
    (Algebra.smul_def c _).symm

theorem grassmannHom_apply (z : ℂ ⊗[ℝ] grassmannFunctions p q V) (x : V) :
    (grassmannHom p q V z).1 x = ofRealExterior q ((re z).1 x) +
      Complex.I • ofRealExterior q ((im z).1 x) := by
  conv_lhs => rw [eq_re_add_im z, map_add]
  refine (congrArg₂ (· + ·) (grassmannHom_tmul 1 (re z) x) (grassmannHom_tmul _ (im z) x)).trans ?_
  rw [one_smul]

theorem repr_grassmannHom (z : ℂ ⊗[ℝ] grassmannFunctions p q V) (x : V) (s : Finset (Fin q)) :
    (basis ℂ q).repr ((grassmannHom p q V z).1 x) s =
      ⟨(basis ℝ q).repr ((re z).1 x) s, (basis ℝ q).repr ((im z).1 x) s⟩ := by
  rw [grassmannHom_apply, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
    repr_ofRealExterior, repr_ofRealExterior]
  apply Complex.ext <;> simp

/-- A real linear form applied to the coefficients of a complex function on a superdomain. -/
def coefficients (L : ℂ →L[ℝ] ℝ) (f : grassmannFunctions p q V ℂ) : grassmannFunctions p q V :=
  ⟨fun x => ∑ s, L ((basis ℂ q).repr (f.1 x) s) • basis ℝ q s, fun s => by
    simp only [Module.Basis.repr_sum_self]
    exact L.contDiff.comp_contMDiff (f.2 s)⟩

theorem grassmannHom_bijective : Function.Bijective (grassmannHom p q V) := by
  refine ⟨fun z w h => ?_, fun f => ⟨1 ⊗ₜ coefficients Complex.reCLM f +
    Complex.I ⊗ₜ coefficients Complex.imCLM f, Subtype.ext (funext fun x =>
      (basis ℂ q).repr.injective (Finsupp.ext fun s => ?_))⟩⟩
  · have key : ∀ x s, (⟨(basis ℝ q).repr ((re z).1 x) s, (basis ℝ q).repr ((im z).1 x) s⟩ : ℂ) =
          ⟨(basis ℝ q).repr ((re w).1 x) s, (basis ℝ q).repr ((im w).1 x) s⟩ :=
      fun x s => by rw [← repr_grassmannHom, ← repr_grassmannHom, h]
    exact ComplexTensor.ext
      (Subtype.ext (funext fun x => (basis ℝ q).repr.injective (Finsupp.ext fun s =>
        congrArg Complex.re (key x s))))
      (Subtype.ext (funext fun x => (basis ℝ q).repr.injective (Finsupp.ext fun s =>
        congrArg Complex.im (key x s))))
  · have hre : re ((1 : ℂ) ⊗ₜ[ℝ] coefficients Complex.reCLM f +
        Complex.I ⊗ₜ coefficients Complex.imCLM f) = coefficients Complex.reCLM f := by simp
    have him : im ((1 : ℂ) ⊗ₜ[ℝ] coefficients Complex.reCLM f +
        Complex.I ⊗ₜ coefficients Complex.imCLM f) = coefficients Complex.imCLM f := by simp
    rw [repr_grassmannHom, hre, him]
    simp only [coefficients, Module.Basis.repr_sum_self]
    rfl

/-- **On a superdomain the complexified functions are the functions with complex coefficients.** -/
def grassmannEquiv (p q : ℕ) (V : Opens (EuclideanSpace ℝ (Fin p))) :
    ℂ ⊗[ℝ] grassmannFunctions p q V ≃ₐ[ℂ] grassmannFunctions p q V ℂ :=
  AlgEquiv.ofBijective (grassmannHom p q V) grassmannHom_bijective

end Grassmann

open Supermanifold in
/-- **The complexification of a real supermanifold**: the same space, with the complexified
functions. -/
def complexification (M : Supermanifold.{u}) : Supermanifold.{u} ℂ where
  space := M.space
  evenDim := M.evenDim
  oddDim := M.oddDim
  functions U := algebra (M.functions U)
  constants := Algebra.TensorProduct.includeLeft
  restrict h := hom (M.restrict h)
  restrict_refl U z := ComplexTensor.ext
    ((re_map (M.restrict (le_refl U)).toAlgHom z).trans (M.restrict_refl U _))
    ((im_map (M.restrict (le_refl U)).toAlgHom z).trans (M.restrict_refl U _))
  restrict_restrict h h' z := ComplexTensor.ext
    ((re_map (M.restrict h).toAlgHom _).trans <|
      (congrArg (M.restrict h) (re_map (M.restrict h').toAlgHom z)).trans <|
        (M.restrict_restrict h h' _).trans (re_map (M.restrict _).toAlgHom z).symm)
    ((im_map (M.restrict h).toAlgHom _).trans <|
      (congrArg (M.restrict h) (im_map (M.restrict h').toAlgHom z)).trans <|
        (M.restrict_restrict h h' _).trans (im_map (M.restrict _).toAlgHom z).symm)
  glue {ι} U s hs := by
    obtain ⟨a, ha, hau⟩ := M.glue U (fun i => re (s i)) fun i j =>
      (re_map (M.restrict _).toAlgHom (s i)).symm.trans
        ((congrArg re (hs i j)).trans (re_map (M.restrict _).toAlgHom (s j)))
    obtain ⟨b, hb, hbu⟩ := M.glue U (fun i => im (s i)) fun i j =>
      (im_map (M.restrict _).toAlgHom (s i)).symm.trans
        ((congrArg im (hs i j)).trans (im_map (M.restrict _).toAlgHom (s j)))
    refine ⟨(1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b, fun i => ComplexTensor.ext ?_ ?_,
      fun z hz => ComplexTensor.ext ?_ ?_⟩
    · refine (re_map (M.restrict _).toAlgHom _).trans (Eq.trans ?_ (ha i))
      exact congrArg (M.restrict _) (by simp)
    · refine (im_map (M.restrict _).toAlgHom _).trans (Eq.trans ?_ (hb i))
      exact congrArg (M.restrict _) (by simp)
    · refine (hau _ fun i => ?_).trans (by simp)
      exact (re_map (M.restrict _).toAlgHom z).symm.trans (congrArg re (hz i))
    · refine (hbu _ fun i => ?_).trans (by simp)
      exact (im_map (M.restrict _).toAlgHom z).symm.trans (congrArg im (hz i))
  locallyTrivial x := by
    obtain ⟨U, W, e, hx, φ, hc, h, h'⟩ := M.locallyTrivial x
    let ψ : ∀ V (_ : V ≤ W), M.functions (chartPreimage e V) ≃ₐ[ℝ] grassmannFunctions _ _ V :=
      fun V hV => AlgEquiv.ofRingEquiv (f := φ V hV) fun r => by
        rw [← hc V hV r, show M.constants r = algebraMap ℝ _ r from M.constants.commutes r]
        exact congrArg _ ((M.restrict _).commutes r).symm
    have key : ∀ V (hV : V ≤ W) (z : ℂ ⊗[ℝ] M.functions (chartPreimage e V)) (y : V),
        (grassmannEquiv _ _ V (Algebra.TensorProduct.congr AlgEquiv.refl (ψ V hV) z)).1 y =
          ofRealExterior _ ((φ V hV (re z)).1 y) +
            Complex.I • ofRealExterior _ ((φ V hV (im z)).1 y) := fun V hV z y =>
      (grassmannHom_apply _ y).trans (congrArg₂
        (fun a b => ofRealExterior M.oddDim (a.1 y) + Complex.I • ofRealExterior M.oddDim (b.1 y))
        (re_map (ψ V hV).toAlgHom z) (im_map (ψ V hV).toAlgHom z))
    refine ⟨U, W, e, hx, fun V hV => ((Algebra.TensorProduct.congr AlgEquiv.refl (ψ V hV)).trans
      (grassmannEquiv _ _ V)).toRingEquiv, fun V hV c => ?_, fun V hV z => funext fun y => ?_,
      fun V V' hV hV' z y => ?_⟩
    · have hr := map_one (M.restrict (le_top : chartPreimage e V ≤ ⊤)).toAlgHom
      exact (congrArg (fun a => grassmannEquiv _ _ V (Algebra.TensorProduct.congr AlgEquiv.refl
        (ψ V hV) (c ⊗ₜ[ℝ] a))) hr).trans (AlgEquiv.commutes ((Algebra.TensorProduct.congr
          AlgEquiv.refl (ψ V hV)).trans (grassmannEquiv _ _ V)) c)
    · have hp : ∀ a, ofRealExterior M.oddDim ((φ V hV ((M.functions _).parity a)).1 y) =
          CliffordAlgebra.involute (ofRealExterior M.oddDim ((φ V hV a).1 y)) := fun a =>
        (congrArg _ (congrFun (h V hV a) y)).trans (involute_ofRealExterior _).symm
      refine (key V hV _ y).trans (Eq.trans ?_ (congrArg _ (key V hV z y)).symm)
      refine (congrArg₂ (fun a b => ofRealExterior M.oddDim ((φ V hV a).1 y) +
        Complex.I • ofRealExterior M.oddDim ((φ V hV b).1 y))
        (re_map (M.functions _).parity.toAlgHom z)
        (im_map (M.functions _).parity.toAlgHom z)).trans ?_
      refine (congrArg₂ (fun a b => a + Complex.I • b) (hp (re z)) (hp (im z))).trans ?_
      rw [map_add, map_smul]
    · refine (key V _ _ y).trans (Eq.trans ?_ (key V' _ z _).symm)
      refine (congrArg₂ (fun a b => ofRealExterior M.oddDim ((φ V _ a).1 y) +
        Complex.I • ofRealExterior M.oddDim ((φ V _ b).1 y))
        (re_map (M.restrict _).toAlgHom z) (im_map (M.restrict _).toAlgHom z)).trans ?_
      exact congrArg₂ (fun a b => ofRealExterior M.oddDim a + Complex.I • ofRealExterior M.oddDim b)
        (h' V V' hV hV' (re z) y) (h' V V' hV hV' (im z) y)

end Published5.Complexification
