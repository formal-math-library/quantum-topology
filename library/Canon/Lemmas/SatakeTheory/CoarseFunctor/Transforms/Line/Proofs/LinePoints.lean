import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ImagePoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.LineCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts

/-!
# Points of products with the projective line in a chart

Points of a product with the projective line that lie over an open affine line are points of a
chart.  The pullbacks of covectors of the other factor are the constant covectors on the chart.

## Main results

* `SatakeTheory.Transforms.IsLineChart.exists_isAffineCharacteristic_iff`: points of the chart.
* `SatakeTheory.Transforms.IsLineChart.exists_isHit`: constant covectors on the chart.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite TensorProduct
open AlgebraicGeometry (Spec projectiveLine IsOpenImmersion algSpec)

namespace SatakeTheory.Transforms

/-- Polynomials over an algebra are a tensor product. -/
theorem bijective_productMap_aeval_X {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] :
    Function.Bijective (Algebra.TensorProduct.productMap
      (MvPolynomial.aeval fun _ : Fin 1 => (Polynomial.X : Polynomial R))
        (IsScalarTower.toAlgHom k R (Polynomial R))) := by
  let ψ : Polynomial R →ₐ[k] MvPolynomial (Fin 1) k ⊗[k] R := Polynomial.eval₂AlgHom
    Algebra.TensorProduct.includeRight (MvPolynomial.X 0 ⊗ₜ 1) fun a => Commute.all _ _
  refine Function.bijective_iff_has_inverse.2 ⟨ψ, fun z => ?_, fun z => ?_⟩
  · refine AlgHom.congr_fun (φ₁ := ψ.comp (Algebra.TensorProduct.productMap _ _))
      (φ₂ := AlgHom.id k _) (Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun i => ?_) ?_) z
    · simp [ψ, Subsingleton.elim i 0]
    · ext r
      simp [ψ]
  · induction z using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n a => simp [ψ, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- Characters of products with an affine line. -/
theorem productMap_eq_comp {k A R V L : Type*} [CommRing k] [CommRing A] [CommRing R] [CommRing V]
    [CommRing L] [Algebra k A] [Algebra k R] [Algebra k V] {χ : A →ₐ[k] V}
    {ψ : Polynomial R →ₐ[k] V} {q : A ⊗[k] Polynomial R →+* L} {σ : L →+* V}
    (hA : ∀ a, χ a = σ (q (a ⊗ₜ 1))) (hR : ∀ r, ψ (Polynomial.C r) = σ (q (1 ⊗ₜ Polynomial.C r)))
    (hX : ψ Polynomial.X = σ (q (1 ⊗ₜ Polynomial.X))) :
    (Algebra.TensorProduct.productMap χ ψ).toRingHom = σ.comp q := by
  have h : ψ.toRingHom = (σ.comp q).comp Algebra.TensorProduct.includeRight.toRingHom :=
    Polynomial.ringHom_ext hR hX
  refine RingHom.ext fun z => ?_
  induction z with
  | zero => rw [map_zero, map_zero]
  | add z z' hz hz' => rw [map_add, map_add, hz, hz']
  | tmul a p =>
    have h1 : a ⊗ₜ[k] p = a ⊗ₜ 1 * 1 ⊗ₜ p := by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
    refine (Algebra.TensorProduct.productMap_apply_tmul χ ψ a p).trans ?_
    rw [h1, map_mul, hA]
    exact congrArg (_ * ·) (RingHom.congr_fun h p)

/-- Tensor products in terms of an isomorphic algebra. -/
theorem bijective_productMap_of_algEquiv {k P R V B : Type*} [CommRing k] [CommRing P] [CommRing R]
    [CommRing V] [CommRing B] [Algebra k P] [Algebra k R] [Algebra k V] [Algebra k B]
    {a : P →ₐ[k] V} {b : R →ₐ[k] V} {a' : P →ₐ[k] B} {b' : R →ₐ[k] B} (e : V ≃ₐ[k] B)
    (ha : ∀ z, e (a z) = a' z) (hb : ∀ z, e (b z) = b' z)
    (h : Function.Bijective (Algebra.TensorProduct.productMap a' b')) :
    Function.Bijective (Algebra.TensorProduct.productMap a b) := by
  have h' : e.toAlgHom.comp (Algebra.TensorProduct.productMap a b) =
      Algebra.TensorProduct.productMap a' b' :=
    Algebra.TensorProduct.ext (AlgHom.ext fun z => by simp [ha]) (AlgHom.ext fun z => by simp [hb])
  rw [← h'] at h
  exact (e.bijective.of_comp_iff' _).1 h

/-- Coordinates of an isomorphic algebra. -/
theorem exists_coordinates_algEquiv {k A B ι : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (c : CoordinateSystem k A ι) (e : A ≃ₐ[k] B) :
    ∃ c' : CoordinateSystem k B ι, (∀ i, c'.coord i = e (c.coord i)) ∧
      ∀ i a, c'.deriv i (e a) = e (c.deriv i a) :=
  letI : Algebra A B := e.toAlgHom.toAlgebra
  haveI : IsScalarTower k A B := .of_algebraMap_eq fun a => (e.commutes a).symm
  haveI : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
  haveI : IsLocalization (⊥ : Submonoid A) B :=
    IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid A)
      ({ e with commutes' := fun _ => rfl } : A ≃ₐ[A] B)
  ⟨c.localization ⊥ B, fun _ => rfl, fun i a => c.deriv_localization ⊥ B i a⟩

/-- The map of algebras of a point that maps to the image of another one under a composite. -/
theorem imageMap_comp_apply {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}
    (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
    {x : X.obj} {z : Z.obj} (m : z ⟶ G.obj (F.obj x)) (a : Z.p.obj z) :
    (imageMap (F.comp G) m).hom a = algebraIso F x ((imageMap G m).hom a) :=
  AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (imageMap_comp_eq F G m)) a

variable {k : Type u} [Field k] {E X : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory}
  {t : E.toBasedCategory ⥤ᵇ (schemePoints (projectiveLine k)).toBasedCategory} {w : X.obj}
  {j : affineLine k ⟶ projectiveLine k}
  {F : (affinePoints (.of k (Polynomial (X.p.obj w)))).toBasedCategory ⥤ᵇ E.toBasedCategory}

/-- An open affine line as a point of the projective line. -/
abbrev linePoint (j : affineLine k ⟶ projectiveLine k) : (schemePoints (projectiveLine k)).obj :=
  ⟨.of k (MvPolynomial (Fin 1) k), j⟩

/-- Points of an open affine line with a given coordinate. -/
theorem exists_hom_lineValue (j : affineLine k ⟶ projectiveLine k) {B : CommAlgCat.{u} k} (a : B) :
    ∃ n : linePoint j ⟶ (schemeMap (lineValue a ≫ j)).obj (universalPoint B),
      imageMap _ n = CommAlgCat.ofHom (MvPolynomial.aeval fun _ => a) :=
  ⟨CategoryOfElements.homMk _ _ (CommAlgCat.ofHom (MvPolynomial.aeval fun _ => a))
    (Category.id_comp _).symm, Category.comp_id _⟩

namespace IsLineChart

variable (hF : IsLineChart s t w j F)

include hF

/-- The chart lies over the point of the first factor. -/
theorem exists_fst : ∃ m : w ⟶ (F.comp s).obj (universalPoint _), imageMap (F.comp s) m =
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (Polynomial (X.p.obj w))) := by
  rw [hF.comp_fst]
  obtain ⟨m, hm⟩ := exists_hom_pointPrestack w ((affineMap (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (X.p.obj w) (Polynomial (X.p.obj w))))).obj (universalPoint _))
  exact ⟨m, hm.trans (universalHom_affineMap _)⟩

/-- The chart lies over the affine line. -/
theorem exists_snd : ∃ n : linePoint j ⟶ (F.comp t).obj (universalPoint _),
    imageMap (F.comp t) n = CommAlgCat.ofHom (MvPolynomial.aeval fun _ => Polynomial.X) := by
  rw [hF.comp_snd]
  exact exists_hom_lineValue j _

omit hF in
/-- The chart is the product of the point of the first factor with the affine line. -/
theorem bijective_productMap {m : w ⟶ s.obj (F.obj (universalPoint _))}
    (hm : imageMap (F.comp s) m =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (Polynomial (X.p.obj w))))
    {n : linePoint j ⟶ t.obj (F.obj (universalPoint _))} (hn : imageMap (F.comp t) n =
      CommAlgCat.ofHom (MvPolynomial.aeval fun _ => Polynomial.X)) :
    Function.Bijective (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom) :=
  bijective_productMap_of_algEquiv (algebraIso F (universalPoint _))
    (fun z => (imageMap_comp_apply F t n z).symm.trans (by rw [hn]; rfl))
    (fun z => (imageMap_comp_apply F s m z).symm.trans (by rw [hm]; rfl))
    bijective_productMap_aeval_X

omit hF in
/-- **Points of the product** over an affine line. -/
theorem exists_hom (hE : IsProduct s t) {m : w ⟶ s.obj (F.obj (universalPoint _))}
    (hm : imageMap (F.comp s) m =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (Polynomial (X.p.obj w))))
    {n : linePoint j ⟶ t.obj (F.obj (universalPoint _))} (hn : imageMap (F.comp t) n =
      CommAlgCat.ofHom (MvPolynomial.aeval fun _ => Polynomial.X)) {e : E.obj}
    (f : w ⟶ s.obj e) (g : linePoint j ⟶ t.obj e) :
    ∃ φ : F.obj (universalPoint _) ⟶ e, m ≫ s.map φ = f ∧
      (∀ r, Crystals.chartHom F φ (Polynomial.C r) = (imageMap s f).hom r) ∧
        Crystals.chartHom F φ Polynomial.X = (imageMap t g).hom (MvPolynomial.X 0) := by
  obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := hE.existsUnique_of_tensorPoint (bijective_productMap hm hn) f g
  let a : E.p.obj (F.obj (universalPoint _)) ≃ₐ[k] Polynomial (X.p.obj w) :=
    algebraIso F (universalPoint _)
  refine ⟨φ, hφ, fun r => ?_, ?_⟩
  · have h1 : a ((imageMap s m).hom r) = Polynomial.C r :=
      (imageMap_comp_apply F s m r).symm.trans (by rw [hm]; rfl)
    refine (congrArg (E.p.map φ).hom (a.symm_apply_eq.2 h1.symm)).trans ?_
    rw [← hφ, imageMap_map]
    rfl
  · have h1 : a ((imageMap t n).hom (MvPolynomial.X 0)) = Polynomial.X :=
      (imageMap_comp_apply F t n _).symm.trans (by rw [hn]; exact MvPolynomial.aeval_X _ _)
    refine (congrArg (E.p.map φ).hom (a.symm_apply_eq.2 h1.symm)).trans ?_
    rw [← hφ', imageMap_map]
    rfl

section Covectors

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k (X.p.obj w)] [IsOpenImmersion j.left] {n : ℕ}
  {c : CoordinateSystem k (X.p.obj w) (Fin n)} {m₀ : w ⟶ s.obj (F.obj (universalPoint _))}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {G : Crystals E} {α : A →ₐ[k] End G}
  {x : X.obj} {ξ : Covector x} {g : w ⟶ x} {e : E.obj} [IsDomain (E.p.obj e)] {m : x ⟶ s.obj e}
  {ξ' : Covector (s.obj e)} {χ : A →ₐ[k] E.p.obj e} {φ : F.obj (universalPoint _) ⟶ e}

/-- **Pullbacks of covectors** from the first factor are constant along the line. -/
theorem isCharacteristic_pullback_iff (hE : IsProduct s t) (hE' : E.HasFibreProducts)
    (hw : X.HasInfinitesimalLifting w) (hm₀ : imageMap (F.comp s) m₀ =
      CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj w) (Polynomial (X.p.obj w))))
    (he : IsField (E.p.obj e)) (hξ : ξ.IsExtension m ξ') (hφ : m₀ ≫ s.map φ = g ≫ m) :
    Crystals.IsCharacteristic α χ (ξ'.pullback s) ↔
      Crystals.IsAffineCharacteristic c.line (mapAction (Crystals.pull F) α)
        (Algebra.TensorProduct.productMap χ (Crystals.chartHom F φ)).toRingHom
          (Fin.snoc (fun l => algebraIso s e ((X.p.map m).hom (ξ.coordinates c g l))) 0) := by
  obtain ⟨n₀, hn₀⟩ := hF.exists_snd
  have h1 := hE.hasInfinitesimalLifting hw (hasInfinitesimalLifting_of_isOpenImmersion j)
    (bijective_productMap hm₀ hn₀)
  let a : E.p.obj (F.obj (universalPoint _)) ≃ₐ[k] Polynomial (X.p.obj w) :=
    algebraIso F (universalPoint _)
  obtain ⟨c', hc, hd⟩ := exists_coordinates_algEquiv c.line a.symm
  have h2 (z) : a ((imageMap s m₀).hom z) = Polynomial.C z :=
    (imageMap_comp_apply F s m₀ z).symm.trans (by rw [hm₀]; rfl)
  refine (Crystals.isCharacteristic_iff_isAffineCharacteristic hE' h1 he (c := c.line) (c' := c')
    (fun i => a.symm_apply_eq.1 (hc i).symm |>.symm) φ).trans ?_
  have h3 : (ξ'.pullback s).coordinates c' φ =
      Fin.snoc (fun l => algebraIso s e ((X.p.map m).hom (ξ.coordinates c g l))) 0 := by
    have h4 (l) : ξ'.coordinates c (m₀ ≫ s.map φ) l = (X.p.map m).hom (ξ.coordinates c g l) := by
      rw [hφ]
      exact hξ g _ _ fun b => by rw [Functor.map_comp]; rfl
    have h5 (i l) : c'.deriv i ((imageMap s m₀).hom (c.coord l)) =
        a.symm (c.line.deriv i (Polynomial.C (c.coord l))) :=
      (congrArg (c'.deriv i) (a.symm_apply_eq.2 (h2 _).symm).symm).trans (hd i _)
    funext i
    rw [Covector.coordinates_pullback s m₀ c c' ξ' i]
    simp only [h4, h5]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [c.line_deriv_last]
    · classical
      simp only [c.line_deriv_castSucc_C, c.deriv_coord, Fin.snoc_castSucc]
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [hl.symm]) (by simp)]
      simp
  rw [h3]

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [Algebra.Smooth k (X.p.obj w)] [IsOpenImmersion j.left] [IsNoetherianRing A]
    [IsDomain (E.p.obj e)] hF in
/-- The character at a point of the chart on functions of the base. -/
theorem comp_lineInclusion {χ : A →ₐ[k] X.p.obj x}
    (hφ : ∀ r, Crystals.chartHom F φ (Polynomial.C r) = (imageMap s (g ≫ m)).hom r) :
    (Algebra.TensorProduct.productMap (pointCharacter s χ m)
      (Crystals.chartHom F φ)).toRingHom.comp
        (CoordinateSystem.lineInclusion k (X.p.obj w) A) =
      ((algebraIso s e).toAlgHom.comp (X.p.map m).hom).toRingHom.comp
        (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom := by
  refine congrArg AlgHom.toRingHom (a₁ := (Algebra.TensorProduct.productMap _ _).comp
    (Algebra.TensorProduct.map (AlgHom.id k A) (IsScalarTower.toAlgHom k (X.p.obj w)
      (Polynomial (X.p.obj w))))) (a₂ := AlgHom.comp _ (Algebra.TensorProduct.productMap _ _))
        (Algebra.TensorProduct.ext (AlgHom.ext fun a => ?_) (AlgHom.ext fun r => ?_))
  · simp [pointCharacter]
  · have h1 : (imageMap s (g ≫ m)).hom r = algebraIso s e ((X.p.map m).hom ((X.p.map g).hom r)) :=
      congrArg (algebraIso s e) (AlgHom.congr_fun
        (congrArg CommAlgCat.Hom.hom (X.p.map_comp g m)) r)
    have h2 := (hφ r).trans h1
    simpa using h2

/-- **Points of the product** in terms of the chart. -/
theorem exists_isAffineCharacteristic_iff (hE : IsProduct s t) (hE' : E.HasFibreProducts)
    (hw : X.HasInfinitesimalLifting w) (he : IsField (E.p.obj e)) (hξ : ξ.IsExtension m ξ')
    (χ : A →ₐ[k] X.p.obj x) (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x)
    (h : linePoint j ⟶ t.obj e) :
    ∃ (L : Type u) (_ : Field L) (τ : X.p.obj x →+* L)
      (q' : A ⊗[k] Polynomial (X.p.obj w) →+* L),
      q'.comp (CoordinateSystem.lineInclusion k (X.p.obj w) A) =
        τ.comp (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom ∧
      (Crystals.IsCharacteristic α (pointCharacter s χ m) (ξ'.pullback s) ↔
        Crystals.IsAffineCharacteristic c.line (mapAction (Crystals.pull F) α) q'
          (Fin.snoc (τ ∘ ξ.coordinates c g) 0)) := by
  obtain ⟨m₀, hm₀⟩ := hF.exists_fst
  obtain ⟨n₀, hn₀⟩ := hF.exists_snd
  obtain ⟨φ, hφ, h1, -⟩ := exists_hom hE hm₀ hn₀ (g ≫ m) h
  let _ := he.toField
  exact ⟨E.p.obj e, he.toField, _, _, comp_lineInclusion h1,
    hF.isCharacteristic_pullback_iff hE hE' hw hm₀ he hξ hφ⟩

omit [IsDomain (E.p.obj e)] in
/-- **Constant covectors on the chart** are pullbacks of covectors. -/
theorem exists_isHit (hE : IsProduct s t) (hE' : E.HasFibreProducts) (hX : X.HasFibreProducts)
    (hw : X.HasInfinitesimalLifting w) (hx : IsField (X.p.obj x)) {χ : A →ₐ[k] X.p.obj x}
    {L : Type u} [Field L] {τ : X.p.obj x →+* L} {q : A ⊗[k] Polynomial (X.p.obj w) →+* L}
    (hq : q.comp (CoordinateSystem.lineInclusion k (X.p.obj w) A) =
      τ.comp (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom)
    (h : Crystals.IsAffineCharacteristic c.line (mapAction (Crystals.pull F) α) q
      (Fin.snoc (τ ∘ ξ.coordinates c g) 0)) : ∃ e, IsHit s α χ ξ e := by
  let _ : Algebra k L := (τ.comp (algebraMap k (X.p.obj x))).toAlgebra
  let τ' : X.p.obj x →ₐ[k] L := { τ with commutes' := fun _ => rfl }
  obtain ⟨x', m₁, i, hm⟩ := X.exists_lift_iso x (S := .of k L) (CommAlgCat.ofHom τ')
  obtain ⟨e, m₂, ν, _, hν⟩ := hE.exists_point x' (y := linePoint j)
    (CommAlgCat.ofHom (MvPolynomial.aeval fun _ => q (1 ⊗ₜ Polynomial.X)) ≫ i.hom)
  let i' := asIso (imageMap s m₂)
  let m := m₁ ≫ m₂
  have hm' : imageMap s m = X.p.map m₁ ≫ i'.hom := by simp [m, i', imageMap]
  let σ : CommAlgCat.of k L ≅ E.p.obj e := i ≪≫ i'
  have he : IsField (E.p.obj e) :=
    (CommAlgCat.algEquivOfIso σ).symm.toMulEquiv.isField (Field.toIsField L)
  have := he.isDomain
  obtain ⟨ξ', hξ⟩ := Covector.exists_isExtension hX hw g hx m ξ
  obtain ⟨m₀, hm₀⟩ := hF.exists_fst
  obtain ⟨n₀, hn₀⟩ := hF.exists_snd
  obtain ⟨φ, hφ, h2, h3⟩ := exists_hom hE hm₀ hn₀ (g ≫ m) ν
  let σ' : L →+* E.p.obj e := σ.hom.hom.toRingHom
  have h4 (z) : algebraIso s e ((X.p.map m).hom z) = σ' (τ z) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
      (hm'.trans ((congrArg (· ≫ i'.hom) hm).trans (Category.assoc _ _ _)))) z
  have h5 (a r) : q (a ⊗ₜ Polynomial.C r) = τ (χ a * (X.p.map g).hom r) := by
    have h := RingHom.congr_fun hq (a ⊗ₜ r)
    simpa using h
  have h6 : (Algebra.TensorProduct.productMap (pointCharacter s χ m)
      (Crystals.chartHom F φ)).toRingHom = σ'.comp q := by
    refine productMap_eq_comp (fun a => (h4 (χ a)).trans ?_) (fun r => (h2 r).trans ?_)
      (h3.trans ?_)
    · have h := h5 a 1
      rw [map_one, map_one, mul_one] at h
      rw [h]
    · rw [h5, map_one, one_mul, ← h4]
      exact congrArg (algebraIso s e) (AlgHom.congr_fun
        (congrArg CommAlgCat.Hom.hom (X.p.map_comp g m)) r)
    · rw [hν]
      exact congrArg σ' (MvPolynomial.aeval_X _ _)
  have h7 : Fin.snoc (fun l => algebraIso s e ((X.p.map m).hom (ξ.coordinates c g l))) 0 =
      σ' ∘ (Fin.snoc (τ ∘ ξ.coordinates c g) 0 : Fin (n + 1) → L) := by
    refine funext fun l => Fin.lastCases ?_ (fun l => ?_) l
    · simp
    · simp [h4]
  refine ⟨e, m, he, this, ξ', hξ,
    (hF.isCharacteristic_pullback_iff (c := c) hE hE' hw hm₀ he hξ hφ).2 ?_⟩
  rw [h6, h7]
  exact h.imp fun i h => (c.line.isCharacteristic_comp_iff _ σ'.injective _ _).2 h

end Covectors

end IsLineChart

end SatakeTheory.Transforms

end
