import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeDerivation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.RelativeCoordinates
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductPoints
import Canon.Lemmas.SatakeTheory.VacuumChart.DualFrame
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Charts around affine spaces with a parameter

A chart of a prestack around an affine space and a chart of a curve at a point, with a coordinate
that vanishes there only, give a chart of the product around the same affine space.  The coordinate
of the curve has weight zero, and vertical fields are extended by zero.

## Main result

* `DerivedGeometry.ClassicalPrestack.SliceChart.exists_prod`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

/-- The kernel of a map of tensor products of algebras. -/
theorem Algebra.TensorProduct.ker_of_bijective_productMap {k A B C A' B' C' : Type*} [CommRing k]
    [CommRing A] [CommRing B] [CommRing C] [CommRing A'] [CommRing B'] [CommRing C'] [Algebra k A]
    [Algebra k B] [Algebra k C] [Algebra k A'] [Algebra k B'] [Algebra k C'] {f : A →ₐ[k] C}
    {g : B →ₐ[k] C} (h : Function.Bijective (productMap f g)) {f' : A' →ₐ[k] C'}
    {g' : B' →ₐ[k] C'} (h' : Function.Bijective (productMap f' g')) {σ : A →ₐ[k] A'}
    {τ : B →ₐ[k] B'} (hσ : Function.Surjective σ) (hτ : Function.Surjective τ) {ρ : C →ₐ[k] C'}
    (hρ : ρ.comp f = f'.comp σ) (hρ' : ρ.comp g = g'.comp τ) :
    RingHom.ker ρ = (RingHom.ker σ).map f ⊔ (RingHom.ker τ).map g := by
  have h1 : ρ.comp (productMap f g) = (productMap f' g').comp (map σ τ) := by
    refine ext' fun a b => ?_
    have h2 := AlgHom.congr_fun hρ a
    have h3 := AlgHom.congr_fun hρ' b
    simpa using congrArg₂ (· * ·) h2 h3
  have h2 : (RingHom.ker ρ).comap (productMap f g) = RingHom.ker (map σ τ) := by
    ext x
    have h3 := AlgHom.congr_fun h1 x
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at h3
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, h3, map_eq_zero_iff _ h'.1]
  rw [← Ideal.map_comap_of_surjective _ h.2 (RingHom.ker ρ), h2, map_ker _ _ hσ hτ, Ideal.map_sup,
    Ideal.map_mapₐ, Ideal.map_mapₐ, productMap_left, productMap_right]

namespace DerivedGeometry.CoordinateSystem

/-- **Coordinates of a product** are those of the factors, and derivations of a factor extend
linearly over the other one. -/
theorem exists_prod {k A B C : Type*} [CommRing k] [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] [Algebra.FormallySmooth k B] [CommRing C] [Algebra k C] {f : A →ₐ[k] C}
    {g : B →ₐ[k] C} (h : Function.Bijective (Algebra.TensorProduct.productMap g f)) {n : ℕ}
    (s : CoordinateSystem k A (Fin n)) (t : CoordinateSystem k B (Fin 1)) :
    ∃ c : CoordinateSystem k C (Fin (n + 1)), (∀ i, c.coord i.castSucc = f (s.coord i)) ∧
      c.coord (Fin.last n) = g (t.coord 0) ∧
      (∀ i a, c.deriv i.castSucc (f a) = f (s.deriv i a)) ∧
      ∀ D : Derivation k A A, ∃ D' : Derivation k C C, ∀ b a, D' (g b * f a) = g b * f (D a) := by
  let _ := f.toRingHom.toAlgebra
  let _ := g.toRingHom.toAlgebra
  have : IsScalarTower k A C := .of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower k B C := .of_algebraMap_eq fun r => (g.commutes r).symm
  let e : B ⊗[k] A ≃ₐ[B] C := .ofBijective
    { (Algebra.TensorProduct.productMap g f).toRingHom with
      commutes' := fun b => by
        change Algebra.TensorProduct.productMap g f (b ⊗ₜ 1) = g b
        simp } h
  have h₁ : Algebra.IsPushout k B A C := ⟨.of_equiv e.toLinearEquiv fun a => by
    change Algebra.TensorProduct.productMap g f (1 ⊗ₜ a) = f a
    simp⟩
  have := h₁.symm
  have : Algebra.FormallySmooth A C := .of_equiv (Algebra.IsPushout.equiv k A B C)
  let c := (SatakeTheory.CoarseFunctor.Spencer.compCoordinates s (t.baseChange A C)).reindex
    finSumFinEquiv
  have hc (i : Fin n) : c.coord i.castSucc = f (s.coord i) := by
    refine (congrArg _ (finSumFinEquiv_symm_apply_castAdd i)).trans ?_
    rfl
  refine ⟨c, hc, ?_, fun i => s.algebraMap_eq_of_coord (K := k) fun j => ?_, fun D =>
    ⟨(s.extendDerivation B C D).restrictScalars k, fun b a => ?_⟩⟩
  · exact congrArg (SatakeTheory.CoarseFunctor.Spencer.compCoordinates s (t.baseChange A C)).coord
      (finSumFinEquiv_symm_apply_natAdd 0)
  · change c.deriv i.castSucc (f (s.coord j)) = f (s.deriv i (s.coord j))
    rw [← hc, deriv_coord, deriv_coord]
    simp
  · change s.extendDerivation B C D (algebraMap B C b * f a) = g b * f (D a)
    rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    exact congrArg (g b * ·) (s.extendDerivation_algebraMap D a)

end DerivedGeometry.CoordinateSystem

namespace SatakeTheory.Transforms.IsProduct

variable {k : Type u} [CommRing k] {E X Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (h : IsProduct s t)

include h

/-- The algebra of a product of points is the tensor product. -/
theorem bijective_of_existsUnique {x : X.obj} {y : Y.obj} {e : E.obj} {m : x ⟶ s.obj e}
    {n : y ⟶ t.obj e} (he : ∀ {e' : E.obj} (f : x ⟶ s.obj e') (g : y ⟶ t.obj e'),
      ∃! φ : e ⟶ e', m ≫ s.map φ = f ∧ n ≫ t.map φ = g) : Function.Bijective
      (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom) := by
  obtain ⟨e₀, m₀, n₀, h₀⟩ := h.exists_tensorPoint x y
  obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := he m₀ n₀
  obtain ⟨ψ, ⟨hψ, hψ'⟩, -⟩ := h.existsUnique_of_tensorPoint h₀ m n
  have h1 : φ ≫ ψ = 𝟙 e := (he m n).unique
    ⟨by rw [Functor.map_comp, ← Category.assoc, hφ, hψ],
      by rw [Functor.map_comp, ← Category.assoc, hφ', hψ']⟩
    ⟨by rw [CategoryTheory.Functor.map_id, Category.comp_id],
      by rw [CategoryTheory.Functor.map_id, Category.comp_id]⟩
  have h2 : ψ ≫ φ = 𝟙 e₀ := (h.existsUnique_of_tensorPoint h₀ m₀ n₀).unique
    ⟨by rw [Functor.map_comp, ← Category.assoc, hψ, hφ],
      by rw [Functor.map_comp, ← Category.assoc, hψ', hφ']⟩
    ⟨by rw [CategoryTheory.Functor.map_id, Category.comp_id],
      by rw [CategoryTheory.Functor.map_id, Category.comp_id]⟩
  let i : E.p.obj e₀ ≅ E.p.obj e := E.p.mapIso ⟨ψ, φ, h2, h1⟩
  have h3 : Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom =
      (CommAlgCat.algEquivOfIso i).toAlgHom.comp
        (Algebra.TensorProduct.productMap (imageMap t n₀).hom (imageMap s m₀).hom) := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    rw [← hψ, ← hψ', imageMap_map, imageMap_map]
    simp [i]

  rw [h3]
  exact (CommAlgCat.algEquivOfIso i).bijective.comp h₀

/-- **Vertical derivations of points are vertical on products** with other points. -/
theorem isVertical {x : X.obj} {y : Y.obj} {e : E.obj} {m : x ⟶ s.obj e}
    {n : y ⟶ t.obj e} (he : ∀ {e' : E.obj} (f : x ⟶ s.obj e') (g : y ⟶ t.obj e'),
      ∃! φ : e ⟶ e', m ≫ s.map φ = f ∧ n ≫ t.map φ = g)
    (he' : Function.Bijective
      (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom))
    {D : X.p.obj x →ₗ[k] X.p.obj x} (hD : IsVertical D) {D' : E.p.obj e →ₗ[k] E.p.obj e}
    (hD' : ∀ a b, D' ((imageMap t n).hom b * (imageMap s m).hom a) =
      (imageMap t n).hom b * (imageMap s m).hom (D a)) : IsVertical D' := by
  obtain ⟨t₀, a, b, p, E₀, hE, ha, hb, hEa, hEb⟩ := hD
  obtain ⟨e₁, m₁, n₁, h₁⟩ := h.exists_tensorPoint t₀ y
  obtain ⟨p', ⟨hp, hp'⟩, -⟩ := h.existsUnique_of_tensorPoint h₁ (p ≫ m) n
  have hcomp {v w : X.obj} {e' : E.obj} (f : v ⟶ w) (g : w ⟶ s.obj e') :
      imageMap s (f ≫ g) = X.p.map f ≫ imageMap s g := by simp [imageMap]
  let i := AlgEquiv.ofBijective _ h₁
  have hi (b : Y.p.obj y) (z : X.p.obj t₀) :
      i (b ⊗ₜ z) = (imageMap t n₁).hom b * (imageMap s m₁).hom z :=
    Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  have hsec {c : x ⟶ t₀} (hc : c ≫ p = 𝟙 x) : ∃ c' : e ⟶ e₁, c' ≫ p' = 𝟙 e ∧
      ∀ b z, (E.p.map c').hom ((imageMap t n).hom b * (imageMap s m).hom z) =
        i (b ⊗ₜ (X.p.map c).hom z) := by
    obtain ⟨c', ⟨h2, h3⟩, -⟩ := he (c ≫ m₁) n₁
    refine ⟨c', (he m n).unique ⟨?_, ?_⟩ ⟨?_, ?_⟩, fun b z => ?_⟩
    · rw [Functor.map_comp, ← Category.assoc, h2, Category.assoc, hp, ← Category.assoc, hc,
        Category.id_comp]
    · rw [Functor.map_comp, ← Category.assoc, h3, hp']
    · rw [CategoryTheory.Functor.map_id, Category.comp_id]
    · rw [CategoryTheory.Functor.map_id, Category.comp_id]
    · have h4 := congrArg CommAlgCat.Hom.hom ((imageMap_map s m c').symm.trans
        ((congrArg (imageMap s) h2).trans (hcomp c m₁)))
      have h5 := congrArg CommAlgCat.Hom.hom ((imageMap_map t n c').symm.trans
        (congrArg (imageMap t) h3))
      rw [map_mul, hi]
      exact congrArg₂ (· * ·) (AlgHom.congr_fun h5 b) (AlgHom.congr_fun h4 z)
  obtain ⟨a', ha', ha''⟩ := hsec ha
  obtain ⟨b', hb', hb''⟩ := hsec hb
  let F : Y.p.obj y ⊗[k] X.p.obj t₀ →ₗ[k] E.p.obj e := LinearMap.mul' k _ ∘ₗ
    TensorProduct.map (imageMap t n).hom.toLinearMap ((imageMap s m).hom.toLinearMap ∘ₗ E₀)
  have hF (b : Y.p.obj y) (z : X.p.obj t₀) :
      F (b ⊗ₜ z) = (imageMap t n).hom b * (imageMap s m).hom (E₀ z) := rfl
  have hpi (b : Y.p.obj y) (z : X.p.obj t₀) : (E.p.map p').hom (i (b ⊗ₜ z)) =
      (imageMap t n).hom b * (imageMap s m).hom ((X.p.map p).hom z) := by
    have h4 := congrArg CommAlgCat.Hom.hom ((imageMap_map s m₁ p').symm.trans
      ((congrArg (imageMap s) hp).trans (hcomp p m)))
    have h5 := congrArg CommAlgCat.Hom.hom ((imageMap_map t n₁ p').symm.trans
      (congrArg (imageMap t) hp'))
    rw [hi, map_mul]
    exact congrArg₂ (· * ·) (AlgHom.congr_fun h5 b) (AlgHom.congr_fun h4 z)
  refine ⟨e₁, a', b', p', F ∘ₗ i.symm.toLinearMap, fun u v => ?_, ha', hb', fun r => ?_,
    fun r => ?_⟩
  · obtain ⟨u, rfl⟩ := i.surjective u
    obtain ⟨v, rfl⟩ := i.surjective v
    rw [← map_mul]
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply]
    induction u with
    | zero => simp
    | add u u' hu hu' => simp only [add_mul, map_add, mul_add, hu, hu']; ring
    | tmul b z =>
      induction v with
      | zero => simp
      | add v v' hv hv' => simp only [add_mul, map_add, mul_add, hv, hv']; ring
      | tmul b' z' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, hF, hF, hF, hpi, hpi, hE, map_mul, map_add,
          map_mul, map_mul]
        ring
  · obtain ⟨r, rfl⟩ := he'.2 r
    induction r with
    | zero => simp only [map_zero]
    | add r r' hr hr' => simp only [map_add, hr, hr', add_zero]
    | tmul b z =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, ha'', LinearMap.comp_apply,
        AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply, hF, hEa, map_zero, mul_zero]
  · obtain ⟨r, rfl⟩ := he'.2 r
    induction r with
    | zero => simp only [map_zero]
    | add r r' hr hr' => simp only [map_add, hr, hr']
    | tmul b z =>
      rw [Algebra.TensorProduct.productMap_apply_tmul, hb'', LinearMap.comp_apply,
        AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply, hF, hEb, hD']

end SatakeTheory.Transforms.IsProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {Y T : ClassicalPrestack k} {x : Y.obj} {v : T.obj}
  {P : (Y.prod T).obj} {p : x ⟶ P.fst} {q : v ⟶ P.snd}
  (hP : ∀ {y : (Y.prod T).obj} (f : x ⟶ y.fst) (g : v ⟶ y.snd),
    ∃! φ : P ⟶ y, p ≫ φ.fst = f ∧ q ≫ φ.snd = g)
include hP

/-- Maps out of a product of points are given by their components. -/
theorem prod_hom_ext {y : (Y.prod T).obj} {φ ψ : P ⟶ y} (h : p ≫ φ.fst = p ≫ ψ.fst)
    (h' : q ≫ φ.snd = q ≫ ψ.snd) : φ = ψ :=
  (hP _ _).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- **An action on a point acts on its products** with other points. -/
theorem Scaling.exists_prod (s : Scaling x) : ∃ s' : Scaling P,
    ∀ ⦃y : (Y.prod T).obj⦄ (a : (Y.p.obj y.fst)ˣ) (g : P ⟶ y),
      p ≫ (s'.smul a g).fst = s.smul a (p ≫ g.fst) ∧ q ≫ (s'.smul a g).snd = q ≫ g.snd := by
  choose ρ hρ hρ' using fun (y : (Y.prod T).obj) (a : (Y.p.obj y.fst)ˣ) (g : P ⟶ y) =>
    (hP (s.smul a (p ≫ g.fst)) (q ≫ g.snd)).exists
  refine ⟨⟨fun y => ρ y, fun y g => ?_, fun y a b g => ?_, fun y z a g h => ?_⟩,
    fun y a g => ⟨hρ y a g, hρ' y a g⟩⟩
  · exact prod_hom_ext hP ((hρ y 1 g).trans (s.one_smul _)) (hρ' y 1 g)
  · exact prod_hom_ext hP ((hρ y (a * b) g).trans ((s.mul_smul a b _).trans
      ((congrArg (s.smul a) (hρ y b g).symm).trans (hρ y a (ρ y b g)).symm)))
      ((hρ' y (a * b) g).trans ((hρ' y b g).symm.trans (hρ' y a (ρ y b g)).symm))
  · exact prod_hom_ext hP
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.fst) (hρ y a g)).trans
        ((s.smul_comp a _ h.fst).trans ((congrArg (s.smul _) (Category.assoc _ _ _)).trans
          (hρ z _ (g ≫ h)).symm))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h.snd) (hρ' y a g)).trans
        ((Category.assoc _ _ _).trans (hρ' z _ (g ≫ h)).symm)))

omit hP in
theorem prod_map_fst {y : (Y.prod T).obj} (φ : P ⟶ y) (r : Y.p.obj x) :
    ((Y.prod T).p.map φ).hom ((Y.p.map p).hom r) = (Y.p.map (p ≫ φ.fst)).hom r := by
  rw [Functor.map_comp]
  rfl

omit hP in
theorem prod_map_snd {y : (Y.prod T).obj} (φ : P ⟶ y) (r : T.p.obj v) :
    ((Y.prod T).p.map φ).hom ((T.p.map q ≫ eqToHom P.base_eq).hom r) =
      (T.p.map (q ≫ φ.snd) ≫ eqToHom y.base_eq).hom r :=
  (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (imageMap_map (fiberProductSnd Y.toFinal T.toFinal)
    q φ)) r).symm

/-- **Functions on a product** of points are the tensor product. -/
theorem bijective_productMap_prod : Function.Bijective (Algebra.TensorProduct.productMap
    (T.p.map q ≫ eqToHom P.base_eq).hom ((Y.p.map p).hom : _ →ₐ[k] (Y.prod T).p.obj P)) := by
  have h := (SatakeTheory.Transforms.isProduct_prod Y T).bijective_of_existsUnique hP
  have h1 : imageMap (fiberProductFst Y.toFinal T.toFinal) p = Y.p.map p := Category.comp_id _
  rw [h1] at h
  exact h

/-- Products of points with the lifting property have it. -/
theorem HasInfinitesimalLifting.prod (hx : Y.HasInfinitesimalLifting x)
    (hv : T.HasInfinitesimalLifting v) : (Y.prod T).HasInfinitesimalLifting P := by
  intro t t₀ π hs hz f
  obtain ⟨g, hg⟩ := hx π.fst hs hz (p ≫ f.fst)
  obtain ⟨hs', hz'⟩ := (isThickening_map_iff (fiberProductSnd Y.toFinal T.toFinal) π).2 ⟨hs, hz⟩
  obtain ⟨g', hg'⟩ := hv π.snd hs' hz' (q ≫ f.snd)
  obtain ⟨φ, ⟨h, h'⟩, -⟩ := hP g g'
  exact ⟨φ, prod_hom_ext hP ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π.fst) h).trans hg))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ π.snd) h').trans hg'))⟩

variable {a : Y.obj} {n : ℕ}

omit hP in
/-- **A chart around an affine space times a chart of a curve**, near the zero of a coordinate. -/
theorem SliceChart.exists_prod (S : SliceChart Y a n) {v : T.obj} (hv : T.HasInfinitesimalLifting v)
    [Algebra.Smooth k (T.p.obj v)] {P : (Y.prod T).obj} (p : S.point ⟶ P.fst) (q : v ⟶ P.snd)
    (hP : ∀ {x : (Y.prod T).obj} (f : S.point ⟶ x.fst) (g : v ⟶ x.snd),
      ∃! φ : P ⟶ x, p ≫ φ.fst = f ∧ q ≫ φ.snd = g)
    (t : CoordinateSystem k (T.p.obj v) (Fin 1)) {z : T.obj}
    (hz : Function.Bijective (algebraMap k (T.p.obj z))) (e : v ⟶ z)
    (he : RingHom.ker (T.p.map e).hom = Ideal.span {t.coord 0}) :
    ∃ (a' : (Y.prod T).obj) (m : a ⟶ a'.fst) (r : z ⟶ a'.snd)
      (S' : SliceChart (Y.prod T) a' (n + 1)) (i : P ⟶ S'.point), IsIso m ∧ IsIso i ∧
        p ≫ i.fst ≫ S'.slice.fst = S.slice ≫ m ∧ q ≫ i.snd ≫ S'.slice.snd = e ≫ r ∧
        S'.weight = Fin.snoc S.weight 0 ∧ S'.scale = S.scale ∧
        (∀ l : Fin n, S'.coordinates.coord l.castSucc =
          (Y.p.map (p ≫ i.fst)).hom (S.coordinates.coord l)) ∧
        S'.coordinates.coord (Fin.last n) =
          (T.p.map (q ≫ i.snd) ≫ eqToHom S'.point.base_eq).hom (t.coord 0) ∧
        ∀ (c : Fin n → k) (I : Finset (Fin n)) (w : Fin n → _), S.IsDualFrame c I w →
          ∃ w', S'.IsDualFrame (Fin.snoc c 0) (I.map Fin.castSuccEmb) w' := by
  have := S.smooth
  let μ : Y.p.obj S.point →ₐ[k] (Y.prod T).p.obj P := (Y.p.map p).hom
  let ν : T.p.obj v →ₐ[k] (Y.prod T).p.obj P := (T.p.map q ≫ eqToHom P.base_eq).hom
  have hb : Function.Bijective (Algebra.TensorProduct.productMap ν μ) :=
    bijective_productMap_prod hP
  obtain ⟨c, hc, hc', hd, hD⟩ := CoordinateSystem.exists_prod hb S.coordinates t
  obtain ⟨s', hs⟩ := S.scaling.exists_prod hP
  obtain ⟨a', m, r, ha'⟩ := (SatakeTheory.Transforms.isProduct_prod Y T).exists_tensorPoint a z
  rw [show imageMap (fiberProductFst Y.toFinal T.toFinal) m = Y.p.map m from Category.comp_id _]
    at ha'
  obtain ⟨σ, ⟨hσ, hσ'⟩, -⟩ := hP (S.slice ≫ m) (e ≫ r)
  have hμ {j : ℤ} {f : Y.p.obj S.point} (hf : f ∈ S.scaling.functionWeight j) :
      μ f ∈ s'.functionWeight j := fun y u g => by
    refine (prod_map_fst _ f).trans ((congrArg (fun φ => (Y.p.map φ).hom f) (hs u g).1).trans ?_)
    exact (hf u _).trans (congrArg (_ * ·) (prod_map_fst g f).symm)
  have hν (f : T.p.obj v) : ν f ∈ s'.functionWeight 0 := fun y u g => by
    rw [zpow_zero, Units.val_one, one_mul]
    exact (prod_map_snd _ f).trans ((congrArg (fun φ => (T.p.map φ ≫ eqToHom y.base_eq).hom f)
      (hs u g).2).trans (prod_map_snd g f).symm)
  let μ' : Y.p.obj a →ₐ[k] (Y.prod T).p.obj a' := (Y.p.map m).hom
  have hσμ (f : Y.p.obj S.point) : ((Y.prod T).p.map σ).hom (μ f) =
      μ' ((Y.p.map S.slice).hom f) :=
    (prod_map_fst σ f).trans ((congrArg (fun φ => (Y.p.map φ).hom f) hσ).trans
      (congrArg (fun φ => φ.hom f) (Y.p.map_comp S.slice m)))
  have hσν (f : T.p.obj v) : ((Y.prod T).p.map σ).hom (ν f) =
      (T.p.map r ≫ eqToHom a'.base_eq).hom ((T.p.map e).hom f) :=
    (prod_map_snd σ f).trans ((congrArg (fun φ => (T.p.map φ ≫ eqToHom a'.base_eq).hom f) hσ').trans
      (congrArg (fun φ => (φ ≫ eqToHom a'.base_eq).hom f) (T.p.map_comp e r)))
  have hm : Function.Bijective μ' := by
    have h1 := ha'.comp (Algebra.TensorProduct.includeRight_bijective (B := Y.p.obj a) hz)
    rwa [← AlgHom.coe_comp, Algebra.TensorProduct.productMap_right] at h1
  let wt : Fin (n + 1) → ℤ := Fin.snoc S.weight 0
  have hwt (i : Fin n) : wt i.castSucc = S.weight i := Fin.snoc_castSucc _ _ _
  have hwt' : wt (Fin.last n) = 0 := Fin.snoc_last _ _
  let S' : SliceChart (Y.prod T) a' (n + 1) :=
    { point := P
      smooth :=
        have : Algebra.Smooth k (T.p.obj v ⊗[k] Y.p.obj S.point) := .comp k (T.p.obj v) _
        .of_equiv (AlgEquiv.ofBijective _ hb)
      hasInfinitesimalLifting := .prod hP S.hasInfinitesimalLifting hv
      coordinates := c
      weight := wt
      scaling := s'
      scale := S.scale
      scale_pos := S.scale_pos
      coord_mem := fun i => by
        induction i using Fin.lastCases with
        | last =>
          rw [hc', hwt', mul_zero]
          exact hν _
        | cast i =>
          rw [hc, hwt]
          exact hμ (S.coord_mem i)
      slice := σ
      ker_slice := by
        refine (Algebra.TensorProduct.ker_of_bijective_productMap hb ha'
          (σ := (T.p.map e).hom) (τ := (Y.p.map S.slice).hom) (fun x => ?_) (fun x => ?_)
          (AlgHom.ext hσν) (AlgHom.ext hσμ)).trans ?_
        · obtain ⟨x, rfl⟩ := hz.2 x
          exact ⟨algebraMap k _ x, (T.p.map e).hom.commutes x⟩
        · obtain ⟨f, rfl⟩ := S.bijective_aeval.2 x
          exact ⟨MvPolynomial.aeval (fun i : {i // 0 < S.weight i} => S.coordinates.coord i) f,
            (DFunLike.congr_fun (MvPolynomial.comp_aeval _ _) f)⟩
        · rw [he, S.ker_slice, Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
          refine congrArg Ideal.span (Set.ext fun x => ⟨?_, ?_⟩)
          · rintro (⟨_, rfl, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
            · exact ⟨Fin.last n, hwt'.le, hc'⟩
            · exact ⟨i.castSucc, (hwt i).le.trans hi, hc i⟩
          · rintro ⟨i, hi, rfl⟩
            induction i using Fin.lastCases with
            | last => exact .inl ⟨_, rfl, hc'.symm⟩
            | cast i => exact .inr ⟨_, ⟨i, (hwt i).ge.trans hi, rfl⟩, (hc i).symm⟩
      bijective_aeval := by
        let E (i : {i // 0 < S.weight i}) : {i // 0 < wt i} :=
          ⟨i.1.castSucc, i.2.trans_eq (hwt i).symm⟩
        have hE : Function.Bijective E := by
          refine ⟨fun i j h => Subtype.ext (Fin.castSucc_injective n (congrArg Subtype.val h)), ?_⟩
          rintro ⟨i, hi⟩
          induction i using Fin.lastCases with
          | last => exact absurd hi hwt'.not_gt
          | cast i => exact ⟨⟨i, hi.trans_eq (hwt i)⟩, rfl⟩
        have h1 : (MvPolynomial.aeval fun i : {i // 0 < wt i} =>
            ((Y.prod T).p.map σ).hom (c.coord i)).comp (MvPolynomial.rename E) =
              μ'.comp (MvPolynomial.aeval
                fun i : {i // 0 < S.weight i} => (Y.p.map S.slice).hom (S.coordinates.coord i)) :=
          MvPolynomial.algHom_ext fun i => by
            rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X, MvPolynomial.aeval_X,
              MvPolynomial.aeval_X, hc, hσμ]
        refine (Function.Bijective.of_comp_iff _
          (MvPolynomial.renameEquiv k (.ofBijective E hE)).bijective).1 ?_
        exact (congrArg (fun φ : MvPolynomial {i // 0 < S.weight i} k →ₐ[k] (Y.prod T).p.obj a' =>
          Function.Bijective φ) h1).mpr (hm.comp S.bijective_aeval) }
  refine ⟨a', m, r, S', 𝟙 P, ?_, inferInstance, (congrArg (p ≫ ·) (Category.id_comp _)).trans hσ,
    (congrArg (q ≫ ·) (Category.id_comp _)).trans hσ', rfl, rfl, fun l => (hc l).trans (congrArg
      (fun φ => (Y.p.map φ).hom _) (Category.comp_id p).symm), hc'.trans (congrArg (fun φ =>
        (T.p.map φ ≫ eqToHom P.base_eq).hom _) (Category.comp_id q).symm), fun b I w hw => ?_⟩
  · have : IsIso (Y.p.map m) := (ConcreteCategory.isIso_iff_bijective _).2 hm
    exact isIso_of_isIso_map m
  · choose w' hw' using fun i => hD (w i)
    have hwμ (i f) : w' i (μ f) = μ (w i f) := by simpa using hw' i 1 f
    have hwν (i f) : w' i (ν f) = 0 := by simpa using hw' i f 1
    let wd : Fin (n + 1) → Derivation k ((Y.prod T).p.obj P) ((Y.prod T).p.obj P) := Fin.snoc w' 0
    have hwd (i : Fin n) : wd (Fin.castSuccEmb i) = w' i := Fin.snoc_castSucc _ _ _
    have hspan {f : Y.p.obj S.point} (hf : f ∈ Ideal.span (Set.range S.coordinates.coord)) :
        μ f ∈ Ideal.span (Set.range c.coord) := by
      refine (Ideal.span_le.2 ?_ : _ ≤ (Ideal.span (Set.range c.coord)).comap μ) hf
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨_, hc i⟩
    refine ⟨wd, Finset.forall_mem_map.2 fun i hi => ?_, Finset.forall_mem_map.2 fun i hi l => ?_,
      Finset.forall_mem_map.2 fun i hi l => ?_,
      Finset.forall_mem_map.2 fun i hi => Finset.forall_mem_map.2 fun j hj h => ?_⟩
    · have hp : imageMap (fiberProductFst Y.toFinal T.toFinal) p = Y.p.map p := Category.comp_id _
      rw [hwd]
      refine (SatakeTheory.Transforms.isProduct_prod Y T).isVertical hP ?_ (hw.isVertical i hi) ?_
      · rw [hp]
        exact hb
      · rw [hp]
        exact fun f g => hw' i g f
    · rw [hwd]
      induction l using Fin.lastCases with
      | last =>
        change w' i (c.coord _) ∈ _
        rw [hc', hwν]
        exact zero_mem _
      | cast l =>
        change w' i (c.coord _) ∈ s'.functionWeight (S.scale * (wt i.castSucc + wt l.castSucc - 1))
        rw [hc, hwμ, hwt, hwt]
        exact hμ (hw.mem_functionWeight i hi l)
    · rw [hwd]
      induction l using Fin.lastCases with
      | last =>
        change w' i (c.coord _) ∈ _
        rw [hc', hwν]
        exact zero_mem _
      | cast l =>
        change w' i (c.coord _) ∈ Ideal.span (Set.range c.coord)
        rw [hc, hwμ]
        exact hspan (hw.mem_span i hi l)
    · rw [hwd]
      change c.deriv j.castSucc (∑ l, Fin.snoc (α := fun _ => k) b 0 l • w' i (c.coord l)) - _ ∈
        Ideal.span (Set.range c.coord)
      rw [Fin.sum_univ_castSucc, Fin.snoc_last, zero_smul, add_zero]
      have h1 := hspan (hw.sub_mem_span i hi j hj ((hwt j).symm.trans (h.trans (hwt i))))
      convert h1 using 1
      rw [map_sub, ← hd, map_sum]
      simp [hc, hwμ, apply_ite μ]

end DerivedGeometry.ClassicalPrestack

end
