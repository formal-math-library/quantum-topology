import Canon.Lemmas.Algebra.Homology.TensorElements
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedModules
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.FibreMaps

/-!
# Elements of a tensor product of two complexes

The elements of a cochain complex of modules are those of its dg module.  The tensor product of two
complexes has as elements the tensor product of the elements; on pairs the differential follows
the rule of Leibniz, the braiding exchanges the members with the Koszul sign, and the associator
and the unitors are those of modules.

## Main definitions and results

* `RefinedNotions.ConstantModules.Elements`, `RefinedNotions.ConstantModules.pair`;
* `RefinedNotions.ConstantModules.bijective_lift_pair`.
-/

universe u

open CategoryTheory MonoidalCategory DirectSum TensorProduct HomologicalComplex DerivedGeometry
  ComplementaryLemmas.TensorComplexes

noncomputable section

namespace RefinedNotions.ConstantModules

attribute [local instance] complexSymmetric

variable {A : Type u} [CommRing A]

/-- The elements of a complex of `A`-modules: the carrier of `DGModule.ofComplex k K`. -/
abbrev Elements (K : CochainComplex (ModuleCat.{u} A) ℤ) : Type u := ⨁ n : ℤ, K.X (-n)

/-- An element of degree `n`, that is of cochain degree `-n`. -/
abbrev elem (K : CochainComplex (ModuleCat.{u} A) ℤ) (n : ℤ) : K.X (-n) →ₗ[A] Elements K :=
  DirectSum.lof A ℤ (fun n => K.X (-n)) n

variable {K K' L L' M : CochainComplex (ModuleCat.{u} A) ℤ}

/-- A map of complexes on the elements. -/
def onElements (f : K ⟶ L) : Elements K →ₗ[A] Elements L :=
  DirectSum.lmap fun n => (f.f (-n)).hom

variable (K L) in
/-- The tensor products of the elements of degree `m` and those of degree `n`. -/
def pairTerm (m n : ℤ) : K.X (-m) →ₗ[A] L.X (-n) →ₗ[A] Elements (K ⊗ L) :=
  TensorProduct.curry ((elem (K ⊗ L) (m + n)).comp
    (ιTensorObj K L (-m) (-n) (-(m + n)) (by omega)).hom)

variable (K L) in
/-- The tensor product of two elements. -/
def pair : Elements K →ₗ[A] Elements L →ₗ[A] Elements (K ⊗ L) :=
  DirectSum.toModule A ℤ _ fun m =>
    LinearMap.flip (DirectSum.toModule A ℤ _ fun n => LinearMap.flip (pairTerm K L m n))

/-- The tensor product of two homogeneous elements. -/
theorem pair_elem (m n : ℤ) (x : K.X (-m)) (y : L.X (-n)) :
    pair K L (elem K m x) (elem L n y) = elem (K ⊗ L) (m + n)
      ((ιTensorObj K L (-m) (-n) (-(m + n)) (by omega)).hom (x ⊗ₜ y)) := by
  rw [pair, toModule_lof, LinearMap.flip_apply, toModule_lof, LinearMap.flip_apply]
  rfl

/-- The tensor product of two elements of given cochain degrees. -/
theorem pair_inclAt {m n p q j r : ℤ} (hp : -m = p) (hq : -n = q) (hr : -j = r) (h : p + q = r)
    (x : K.X p) (y : L.X q) :
    pair K L (DGModule.inclAt K m p hp x) (DGModule.inclAt L n q hq y) =
      DGModule.inclAt (K ⊗ L) j r hr ((ιTensorObj K L p q r h).hom (x ⊗ₜ y)) := by
  subst hp hq hr
  obtain rfl : j = m + n := by omega
  exact pair_elem m n x y

/-- The differential of a tensor product of two elements. -/
theorem d_ιTensorObj {p q n : ℤ} (h : p + q = n) (x : K.X p) (y : L.X q) :
    ((K ⊗ L).d n (n + 1)).hom ((ιTensorObj K L p q n h).hom (x ⊗ₜ y)) =
      (ιTensorObj K L (p + 1) q (n + 1) (by omega)).hom ((K.d p (p + 1)).hom x ⊗ₜ y) +
        (p.negOnePow : ℤ) • (ιTensorObj K L p (q + 1) (n + 1) (by omega)).hom
          (x ⊗ₜ (L.d q (q + 1)).hom y) :=
  congrArg (fun f => f.hom (x ⊗ₜ y)) (ι_tensorObj_d K L p q n h)

/-- **The rule of Leibniz.** -/
theorem sumDifferential_pair (m : ℤ) (x : K.X (-m)) (y : Elements L) :
    DGModule.sumDifferential (K ⊗ L) (pair K L (elem K m x) y) =
      pair K L (DGModule.sumDifferential K (elem K m x)) y +
        (m.negOnePow : ℤ) • pair K L (elem K m x) (DGModule.sumDifferential L y) := by
  induction y using DirectSum.induction_on with
  | zero => simp only [map_zero, smul_zero, add_zero]
  | add y z hy hz =>
    simp only [map_add, hy, hz, smul_add]
    abel
  | of n y =>
    change DGModule.sumDifferential (K ⊗ L) (pair K L (DGModule.inclAt K m (-m) rfl x)
        (DGModule.inclAt L n (-n) rfl y)) =
      pair K L (DGModule.sumDifferential K (DGModule.inclAt K m (-m) rfl x))
        (DGModule.inclAt L n (-n) rfl y) + (m.negOnePow : ℤ) •
          pair K L (DGModule.inclAt K m (-m) rfl x)
            (DGModule.sumDifferential L (DGModule.inclAt L n (-n) rfl y))
    rw [DGModule.sumDifferential_inclAt L _ _ _ (-n + 1) (by ring),
      DGModule.sumDifferential_inclAt K _ _ _ (-m + 1) (by ring),
      pair_inclAt rfl rfl rfl (show -m + -n = -(m + n) by ring),
      pair_inclAt (j := m + n - 1) (r := -(m + n) + 1) _ rfl (by ring) (by ring),
      pair_inclAt (j := m + n - 1) (r := -(m + n) + 1) rfl _ (by ring) (by ring),
      DGModule.sumDifferential_inclAt (K ⊗ L) _ _ _ (-(m + n) + 1) (by ring), d_ιTensorObj,
      map_add, map_zsmul, Int.negOnePow_neg]

/-- A map of complexes on an element of given cochain degree. -/
theorem onElements_inclAt (f : K ⟶ L) {n m : ℤ} (h : -n = m) (x : K.X m) :
    onElements f (DGModule.inclAt K n m h x) = DGModule.inclAt L n m h ((f.f m).hom x) := by
  subst h
  exact DirectSum.lmap_lof _ _ _

/-- The map on the elements is that of dg modules. -/
theorem ofComplexMap_apply_eq_onElements {k : Type u} [CommRing k] [Algebra k A] (f : K ⟶ L)
    (x : Elements K) : (DGModule.ofComplexMap k f).toLinearMap x = onElements f x :=
  DGModule.ofComplexMap_apply f x

/-- Two linear maps agree if they agree on the homogeneous elements. -/
theorem linear_ext {N : Type*} [AddCommGroup N] [Module A N] {f g : Elements K →ₗ[A] N}
    (h : ∀ n x, f (elem K n x) = g (elem K n x)) : f = g :=
  DirectSum.linearMap_ext A fun n => LinearMap.ext (h n)

/-- Two bilinear maps agree if they agree on the homogeneous elements. -/
theorem bilinear_ext {N : Type*} [AddCommGroup N] [Module A N]
    {f g : Elements K →ₗ[A] Elements L →ₗ[A] N}
    (h : ∀ m n x y, f (elem K m x) (elem L n y) = g (elem K m x) (elem L n y)) : f = g :=
  linear_ext fun m x => linear_ext fun n => h m n x

/-- The tensor product of two elements is natural. -/
theorem onElements_pair (f : K ⟶ K') (g : L ⟶ L') (x : Elements K) (y : Elements L) :
    onElements (f ⊗ₘ g) (pair K L x y) = pair K' L' (onElements f x) (onElements g y) := by
  refine LinearMap.congr_fun₂ (bilinear_ext (f := (pair K L).compr₂ (onElements (f ⊗ₘ g)))
    (g := (pair K' L').compl₁₂ (onElements f) (onElements g)) fun m n x y => ?_) x y
  change onElements (f ⊗ₘ g) (pair K L (DGModule.inclAt K m (-m) rfl x)
    (DGModule.inclAt L n (-n) rfl y)) = pair K' L'
      (onElements f (DGModule.inclAt K m (-m) rfl x))
      (onElements g (DGModule.inclAt L n (-n) rfl y))
  have h : -m + -n = -(m + n) := by ring
  rw [onElements_inclAt, onElements_inclAt, pair_inclAt rfl rfl rfl h, pair_inclAt rfl rfl rfl h,
    onElements_inclAt]
  exact congrArg (fun u => DGModule.inclAt _ _ _ _ (u.hom (x ⊗ₜ y)))
    (ι_mapBifunctorMap f g (curriedTensor (ModuleCat A)) (ComplexShape.up ℤ) _ _ _ h)

/-- **The braiding exchanges the members, with the Koszul sign.** -/
theorem onElements_braiding (m n : ℤ) (x : K.X (-m)) (y : L.X (-n)) :
    onElements (β_ K L).hom (pair K L (elem K m x) (elem L n y)) =
      ((m * n).negOnePow : ℤ) • pair L K (elem L n y) (elem K m x) := by
  change onElements (β_ K L).hom (pair K L (DGModule.inclAt K m (-m) rfl x)
    (DGModule.inclAt L n (-n) rfl y)) = ((m * n).negOnePow : ℤ) •
      pair L K (DGModule.inclAt L n (-n) rfl y) (DGModule.inclAt K m (-m) rfl x)
  have h : -m + -n = -(m + n) := by ring
  rw [pair_inclAt rfl rfl rfl h, pair_inclAt rfl rfl rfl ((add_comm _ _).trans h),
    onElements_inclAt, ← map_zsmul, ← neg_mul_neg]
  exact congrArg (fun u => DGModule.inclAt _ _ _ _ (u.hom (x ⊗ₜ y)))
    (ι_braidingX_hom K L _ _ _ h)

/-- The associator on the summand `K^p ⊗ L^q ⊗ M^r`. -/
theorem ι_associator {p q r s t n : ℤ} (h₁ : p + q = s) (h₂ : s + r = n) (h₃ : q + r = t)
    (h₄ : p + t = n) :
    (ιTensorObj K L p q s h₁ ▷ M.X r) ≫ ιTensorObj (K ⊗ L) M s r n h₂ ≫ (α_ K L M).hom.f n =
      (α_ (K.X p) (L.X q) (M.X r)).hom ≫ (K.X p ◁ ιTensorObj L M q r t h₃) ≫
        ιTensorObj K (L ⊗ M) p t n h₄ := by
  have h := ι_mapBifunctorAssociatorX_hom (curriedAssociatorNatIso (ModuleCat A)) K L M
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) p q r n
    (show p + q + r = n by omega)
  rw [mapBifunctor₁₂.ι_eq _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂,
    mapBifunctor₂₃.ι_eq _ _ _ _ _ _ _ _ _ _ _ _ _ h₃ h₄] at h
  exact h

/-- **The associator on elements.** -/
theorem onElements_associator (x : Elements K) (y : Elements L) (z : Elements M) :
    onElements (α_ K L M).hom (pair (K ⊗ L) M (pair K L x y) z) =
      pair K (L ⊗ M) x (pair L M y z) := by
  induction z using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of r z =>
    refine LinearMap.congr_fun₂ (bilinear_ext
      (f := (pair K L).compr₂ (onElements (α_ K L M).hom ∘ₗ (pair (K ⊗ L) M).flip (elem M r z)))
      (g := (pair K (L ⊗ M)).compl₂ ((pair L M).flip (elem M r z))) fun m n x y => ?_) x y
    change onElements (α_ K L M).hom (pair (K ⊗ L) M (pair K L (DGModule.inclAt K m (-m) rfl x)
      (DGModule.inclAt L n (-n) rfl y)) (DGModule.inclAt M r (-r) rfl z)) =
        pair K (L ⊗ M) (DGModule.inclAt K m (-m) rfl x)
          (pair L M (DGModule.inclAt L n (-n) rfl y) (DGModule.inclAt M r (-r) rfl z))
    have h₁ : -m + -n = -(m + n) := by ring
    have h₂ : -n + -r = -(n + r) := by ring
    have h₃ : -(m + n) + -r = -(m + n + r) := by ring
    have h₄ : -m + -(n + r) = -(m + n + r) := by ring
    rw [pair_inclAt rfl rfl rfl h₁, pair_inclAt rfl rfl rfl h₃, pair_inclAt rfl rfl rfl h₂,
      pair_inclAt rfl rfl rfl h₄, onElements_inclAt]
    exact congrArg (fun u => DGModule.inclAt _ _ _ _ (u.hom ((x ⊗ₜ y) ⊗ₜ z)))
      (ι_associator h₁ h₃ h₂ h₄)

variable (A) in
/-- The unit of the ring, in the unit complex. -/
def one : Elements (𝟙_ (CochainComplex (ModuleCat.{u} A) ℤ)) :=
  elem _ 0 ((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙_ (ModuleCat.{u} A))).inv (1 : A))

/-- A composition of maps of complexes on the elements. -/
theorem onElements_comp (f : K ⟶ L) (g : L ⟶ M) (x : Elements K) :
    onElements (f ≫ g) x = onElements g (onElements f x) := by
  refine LinearMap.congr_fun (linear_ext (g := onElements g ∘ₗ onElements f) fun n x => ?_) x
  change onElements (f ≫ g) (DGModule.inclAt K n (-n) rfl x) =
    onElements g (onElements f (DGModule.inclAt K n (-n) rfl x))
  rw [onElements_inclAt, onElements_inclAt, onElements_inclAt]
  rfl

/-- The identity on the elements. -/
theorem onElements_id (x : Elements K) : onElements (𝟙 K) x = x :=
  LinearMap.congr_fun (linear_ext (g := LinearMap.id) fun _ => onElements_inclAt (𝟙 K) rfl) x

/-- **The left unitor on elements.** -/
theorem onElements_leftUnitor (y : Elements K) :
    onElements (λ_ K).hom (pair _ K (one A) y) = y := by
  have h : pair _ K (one A) y = onElements (λ_ K).inv y := by
    refine LinearMap.congr_fun (linear_ext (f := pair _ K (one A)) fun n y => ?_) y
    change pair _ K (DGModule.inclAt _ 0 0 rfl _) (DGModule.inclAt K n (-n) rfl y) =
      onElements _ (DGModule.inclAt K n (-n) rfl y)
    rw [pair_inclAt neg_zero rfl rfl (zero_add (-n)), onElements_inclAt]
    exact congrArg (fun u => DGModule.inclAt _ _ _ _ (u.hom y)) (leftUnitor'_inv K (-n)).symm
  rw [h, ← onElements_comp, Iso.inv_hom_id, onElements_id]

/-- **The right unitor on elements.** -/
theorem onElements_rightUnitor (y : Elements K) :
    onElements (ρ_ K).hom (pair K _ y (one A)) = y := by
  have h : pair K _ y (one A) = onElements (ρ_ K).inv y := by
    refine LinearMap.congr_fun (linear_ext (f := (pair K _).flip (one A)) fun n y => ?_) y
    change pair K _ (DGModule.inclAt K n (-n) rfl y) (DGModule.inclAt _ 0 0 rfl _) =
      onElements _ (DGModule.inclAt K n (-n) rfl y)
    rw [pair_inclAt rfl neg_zero rfl (add_zero (-n)), onElements_inclAt]
    exact congrArg (fun u => DGModule.inclAt _ _ _ _ (u.hom y)) (rightUnitor'_inv K (-n)).symm
  rw [h, ← onElements_comp, Iso.inv_hom_id, onElements_id]

variable (K L) in
/-- The element of the tensor product of the elements given by one of the tensor product. -/
def split : Elements (K ⊗ L) →ₗ[A] Elements K ⊗[A] Elements L :=
  DirectSum.toModule A ℤ _ fun n => (CochainComplex.tensorDesc
    (A := ModuleCat.of A (Elements K ⊗[A] Elements L)) (fun p q => ModuleCat.ofHom
      (TensorProduct.map (DGModule.inclAt K (-p) p (neg_neg p))
        (DGModule.inclAt L (-q) q (neg_neg q)))) (-n)).hom

/-- The value of `split` on the tensor product of two elements. -/
theorem split_inclAt {m n p q j r : ℤ} (hp : -m = p) (hq : -n = q) (hr : -j = r) (h : p + q = r)
    (x : K.X p) (y : L.X q) :
    split K L (DGModule.inclAt (K ⊗ L) j r hr ((ιTensorObj K L p q r h).hom (x ⊗ₜ y))) =
      DGModule.inclAt K m p hp x ⊗ₜ DGModule.inclAt L n q hq y := by
  obtain rfl : m = -p := by omega
  obtain rfl : n = -q := by omega
  subst hr
  exact (DirectSum.toModule_lof _ _ _).trans (CochainComplex.tensorDesc_ι _ p q _ h _)

variable (K L) in
/-- **The elements of a tensor product are the tensor product of the elements.** -/
theorem bijective_lift_pair : Function.Bijective (TensorProduct.lift (pair K L)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨split K L, fun z => ?_, fun z => ?_⟩
  · refine LinearMap.congr_fun (f := split K L ∘ₗ TensorProduct.lift (pair K L)) (g := LinearMap.id)
      (TensorProduct.ext (bilinear_ext fun m n x y => ?_)) z
    change split K L (pair K L (DGModule.inclAt K m (-m) rfl x) (DGModule.inclAt L n (-n) rfl y)) =
      DGModule.inclAt K m (-m) rfl x ⊗ₜ DGModule.inclAt L n (-n) rfl y
    rw [pair_inclAt rfl rfl rfl (show -m + -n = -(m + n) by ring), split_inclAt]
  · refine LinearMap.congr_fun (linear_ext (f := TensorProduct.lift (pair K L) ∘ₗ split K L)
      (g := LinearMap.id) fun n z => ?_) z
    have h : ModuleCat.ofHom (TensorProduct.lift (pair K L) ∘ₗ split K L ∘ₗ elem (K ⊗ L) n) =
        ModuleCat.ofHom (elem (K ⊗ L) n) := by
      refine mapBifunctor.hom_ext fun p q h => ModuleCat.hom_ext (TensorProduct.ext' fun x y => ?_)
      change TensorProduct.lift (pair K L) (split K L (DGModule.inclAt (K ⊗ L) n (-n) rfl
        ((ιTensorObj K L p q (-n) h).hom (x ⊗ₜ y)))) = DGModule.inclAt (K ⊗ L) n (-n) rfl
          ((ιTensorObj K L p q (-n) h).hom (x ⊗ₜ y))
      rw [split_inclAt (neg_neg p) (neg_neg q) rfl h, TensorProduct.lift.tmul,
        pair_inclAt _ _ rfl h]
    exact congrArg (fun u => u.hom z) h

end RefinedNotions.ConstantModules
