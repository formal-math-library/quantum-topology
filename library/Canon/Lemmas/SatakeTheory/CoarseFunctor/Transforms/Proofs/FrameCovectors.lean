import Canon.Lemmas.RingTheory.Filtered.ExtTop
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FramedProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ImageUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UnitCrystal
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.TransportedActions

/-!
# Covectors of framed crystals

Let a prestack map to a smooth affine scheme, by `t`, and to another prestack, by `q`.  A crystal is
framed over a crystal `N` on the latter if it is generated, on charts, by finitely many maps from
the product of `t^*` of the free crystal with `q^* N`, and multiplication by operators changes these
maps by functions and by the algebra that acts on `N`.  Then its covectors are inverse images of
covectors of `N`, over the same points of the algebra.

## Main definitions and results

* `SatakeTheory.Transforms.IsFrame`: frames.
* `SatakeTheory.Transforms.IsFrame.exists_pullback`: covectors of crystals that a frame generates.
* `SatakeTheory.Transforms.exists_pullback_of_frames`: frames for all maps from the free crystal.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct
open DerivedCategory (singleFunctor)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- Maps generate if a surjective map is a sum of maps that factor through them. -/
theorem span_range_eq_top_of_sum {C R : Type*} [Category* C] [Preadditive C] [Ring R]
    {H : C ⥤ ModuleCat R} [H.Additive] {K T V : C} {ι : Type*} [Fintype ι] {y : ι → (K ⟶ T)}
    {f : ι → (T ⟶ V)} (h : Function.Surjective (H.map (∑ i, y i ≫ f i))) :
    Submodule.span R (⋃ i, Set.range (H.map (f i))) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨z, rfl⟩ := h z
  have h₁ : H.map (∑ i, y i ≫ f i) z = ∑ i, H.map (f i) (H.map (y i) z) := by
    rw [H.map_sum]
    refine (LinearMap.congr_fun (ModuleCat.hom_sum _ _) _).trans
      ((LinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun i _ => ConcreteCategory.congr_hom (H.map_comp (y i) (f i)) _
  rw [h₁]
  exact sum_mem fun i _ => Submodule.subset_span (Set.mem_iUnion.2 ⟨i, _, rfl⟩)

/-- Surjectivity of the values of a functor on isomorphic maps. -/
theorem surjective_map_of_natIso {I C R : Type*} [Category* I] [Category* C] [Ring R]
    {H : C ⥤ ModuleCat R} {Ψ Ψ' : I ⥤ C} (ψ : Ψ ≅ Ψ') {K K' : I} {f : K ⟶ K'}
    (h : Function.Surjective (H.map (Ψ'.map f))) : Function.Surjective (H.map (Ψ.map f)) := by
  rw [← NatIso.naturality_2 ψ f, H.map_comp, H.map_comp]
  exact ((ConcreteCategory.bijective_of_isIso (H.map (ψ.inv.app K'))).2.comp h).comp
    (ConcreteCategory.bijective_of_isIso (H.map (ψ.hom.app K))).2

section Frame

variable {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

/-- The endomorphism of the free crystal by an operator. -/
def operatorMap (P : differentialOperators k S) : freeCrystal S ⟶ freeCrystal S :=
  (moduleCrystal S).map (FilteredAlgebra.rightScalar (MulOpposite.op P))

variable {X B : ClassicalPrestack k} (t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory)
  (q : X.toBasedCategory ⥤ᵇ B.toBasedCategory) {N : Crystals B} {V : Crystals X}
  {A : Type u} [CommRing A] [Algebra k A] (ν : A →ₐ[k] End N) (α : A →ₐ[k] End V)

/-- **Frames of a crystal**: maps from the product of the free crystal with another one that are
linear over an algebra, on which operators act through functions and this algebra. -/
structure IsFrame {ι : Type*} [Fintype ι]
    (f : ι → ((Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N ⟶ V)) : Prop where
  comm (a : A) (i : ι) : (_ ◁ (Crystals.pull q).map (ν a)) ≫ f i = f i ≫ α a
  exists_matrix (P : differentialOperators k S) (i : ι) :
    ∃ c : ι → ((Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N ⟶
        (Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N),
      (∀ j, c j ∈ AddSubgroup.closure {c | ∃ s a, c =
        (Crystals.pull t).map (operatorMap (mulOperator s)) ⊗ₘ (Crystals.pull q).map (ν a)}) ∧
      ((Crystals.pull t).map (operatorMap P) ▷ _) ≫ f i = ∑ j, c j ≫ f j

variable {t q ν α} {ι : Type*} [Fintype ι]
  {f : ι → ((Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N ⟶ V)}
  (hf : IsFrame t q ν α f) {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
  (ht : (affineImage t w).hom.toRingHom.Smooth) {m : ℕ}
  (e : CoordinateSystem k (X.p.obj w) (Fin m)) {b : B.obj} [Algebra.Smooth k (B.p.obj b)]
  (j : b ⟶ q.obj w) (hj : (imageMap q j).hom.toRingHom.Smooth) {n : ℕ}
  (c : CoordinateSystem k (B.p.obj b) (Fin n)) (i : ℤ)

variable (S) in
/-- The free module, as a module that is projective over the functions. -/
def freeModule : (flatModules S).FullSubcategory :=
  ⟨ModuleCat.of (differentialOperators k S) (differentialOperators k S),
    SmoothCrystals.projective_free k S⟩

include hf ht hj in
/-- **Covectors of a framed crystal** in the cohomology modules of a chart. -/
theorem IsFrame.exists_isCharacteristic [IsNoetherianRing A]
    (hgen : Submodule.span (differentialOperators k (X.p.obj w))
      (⋃ j, Set.range ((pointCohomology w i).map (f j))) = ⊤)
    {K : Type*} [CommRing K] [IsDomain K] {p : A ⊗[k] X.p.obj w →+* K} {ζ : Fin m → K}
    (h : e.IsCharacteristic (chartAction (mapAction (Crystals.toStable X) α) e i) p ζ) :
    ∃ η : Fin n → K,
      (∀ l, ζ l = ∑ l', p (1 ⊗ₜ e.deriv l ((imageMap q j).hom (c.coord l'))) * η l') ∧
      c.IsCharacteristic (chartAction (mapAction (Crystals.toStable B) ν) c i)
        (p.comp (Algebra.TensorProduct.map (AlgHom.id k A) (imageMap q j).hom).toRingHom) η := by
  refine (exists_moduleProducts t ht e i).elim fun τ hτ =>
    (exists_imageUnit q j hj c e N i).elim fun v hv => ?_
  let H := pointCohomology w i
  let M := (Crystals.pull q).obj N
  let D := (Crystals.pull t).obj (freeCrystal S)
  let u (a : A) : M ⟶ M := (Crystals.pull q).map (ν a)
  have h₁ (a : A) (x : H.obj M) (P : differentialOperators k S) :
      τ (freeModule S) M (H.map (u a) x) P = H.map (D ◁ u a) (τ (freeModule S) M x P) := by
    have h₂ : (Crystals.pull t).map ((moduleCrystal S).map (𝟙 (freeModule S).obj)) ⊗ₘ u a =
        D ◁ u a := by
      rw [(moduleCrystal S).map_id, (Crystals.pull t).map_id]
      exact id_tensorHom D (u a)
    exact (hτ.1 (𝟙 (freeModule S).obj) (u a) x P).symm.trans
      (congrArg (fun g => H.map g (τ (freeModule S) M x P)) h₂)
  refine (hτ.2 (freeModule S) M).exists_isCharacteristic_of_frame (H := H) (f := f)
    (β := chartAction (mapAction (Crystals.toStable X) α) e i)
    (α := chartAction (mapAction (Crystals.toStable B) ν) c i) (u := fun a => H.map (u a))
    (m := fun s a => (Crystals.pull t).map (operatorMap (mulOperator s)) ⊗ₘ u a)
    (p := fun P => (Crystals.pull t).map (operatorMap P) ▷ M) ht hj (fun a => hv.1 (ν a)) hv.2.1
    hv.2.2.1 hv.2.2.2 (fun a j x => ?_) (fun s a x => ?_) (fun P x => ?_) hf.exists_matrix hgen h
  · refine (congrArg (H.map (f j)) (h₁ a x 1)).trans ?_
    refine (ConcreteCategory.congr_hom (H.map_comp (D ◁ u a) (f j)) _).symm.trans ?_
    exact (congrArg (fun g => H.map g _) (hf.comm a j)).trans
      (ConcreteCategory.congr_hom (H.map_comp (f j) (α a)) _)
  · refine (hτ.1 (M := freeModule S) (M' := freeModule S)
      (FilteredAlgebra.rightScalar (MulOpposite.op (mulOperator s))) (u a) x
        (1 : differentialOperators k S)).trans ?_
    exact congrArg (τ (freeModule S) M (H.map (u a) x))
      (one_mul (mulOperator s : differentialOperators k S))
  · have h₂ := hτ.1 (M := freeModule S) (M' := freeModule S)
      (FilteredAlgebra.rightScalar (MulOpposite.op P)) (𝟙 M) x (1 : differentialOperators k S)
    rw [H.map_id] at h₂
    refine (congrArg (fun g => H.map g _)
      (tensorHom_id ((Crystals.pull t).map (operatorMap P)) M).symm).trans (h₂.trans ?_)
    exact congrArg (τ (freeModule S) M x) (one_mul P)

variable (hgen : ∀ i, Submodule.span (differentialOperators k (X.p.obj w))
    (⋃ j, Set.range ((pointCohomology w i).map (f j))) = ⊤) [IsNoetherianRing A] {x : X.obj}
  [IsDomain (X.p.obj x)] [IsDomain (B.p.obj (q.obj x))] {χ : A →ₐ[k] X.p.obj x} (g : w ⟶ x)

include hf ht hj hgen in
/-- Covectors of a framed crystal on charts are pullbacks. -/
theorem IsFrame.exists_isChartCharacteristic {ζ : Fin m → X.p.obj x}
    (h : IsChartCharacteristic (mapAction (Crystals.toStable X) α) χ e g ζ) :
    ∃ η : Fin n → B.p.obj (q.obj x),
      (∀ i, ζ i = ∑ l, (X.p.map g).hom (e.deriv i ((imageMap q j).hom (c.coord l))) *
        algebraIso q x (η l)) ∧
      IsChartCharacteristic (mapAction (Crystals.toStable B) ν)
        ((algebraIso q x).symm.toAlgHom.comp χ) c (j ≫ q.map g) η := by
  obtain ⟨_, i, h⟩ := h
  obtain ⟨η, h₁, h₂⟩ := hf.exists_isCharacteristic ht e j hj c i (hgen i) h
  let τ := algebraIso q x
  have h₃ : τ ∘ τ.symm ∘ η = η := funext fun l => τ.apply_symm_apply (η l)
  have hq : (Algebra.TensorProduct.productMap χ (X.p.map g).hom).comp
      (Algebra.TensorProduct.map (AlgHom.id k A) (imageMap q j).hom) =
        Algebra.TensorProduct.productMap χ ((X.p.map g).hom.comp (imageMap q j).hom) :=
    Algebra.TensorProduct.ext' fun a r => rfl
  refine ⟨τ.symm ∘ η, fun l => (h₁ l).trans (Finset.sum_congr rfl fun l' _ => ?_), ‹_›, i,
    (isCharacteristic_image_iff q j c χ g _ _).1 ?_⟩
  · refine congrArg₂ (· * ·) ?_ (congrFun h₃ l').symm
    exact (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (· * _) (map_one χ)).trans (one_mul _))
  · rw [← hq]
    exact h₃.symm ▸ h₂

variable (hX : X.HasFibreProducts) (hB : B.HasFibreProducts) (hx : IsField (X.p.obj x))
  (hw : X.HasInfinitesimalLifting w) (hb : B.HasInfinitesimalLifting b)

include hf ht e hj c hgen g hX hB hx hw hb in
/-- **Covectors of a framed crystal** are pullbacks of covectors of the other factor. -/
theorem IsFrame.exists_pullback {ξ : Covector x} (h : Crystals.IsCharacteristic α χ ξ) :
    ∃ η : Covector (q.obj x), η.pullback q = ξ ∧
      Crystals.IsCharacteristic ν ((algebraIso q x).symm.toAlgHom.comp χ) η := by
  have hqx : IsField (B.p.obj (q.obj x)) := MulEquiv.isField hx (algebraIso q x).toMulEquiv
  have hc (b : X.obj) : ∃ (v : X.obj) (m : w ⟶ v) (n : b ⟶ v),
      ∀ ⦃y : X.obj⦄ (f : w ⟶ y) (g : b ⟶ y), ∃! t : v ⟶ y, m ≫ t = f ∧ n ≫ t = g :=
    (hX w b).imp fun _ h => h.imp fun _ h => h.imp fun _ h _ f g => h.1 f g
  obtain ⟨η, h₁, h₂⟩ := hf.exists_isChartCharacteristic ht e j hj c hgen g
    ((isCharacteristic_iff hX hx hw e g).1 h)
  obtain ⟨ζ, hζ, rfl⟩ := Joint.exists_isCharacteristic hB hqx hb c (j ≫ q.map g) h₂
  refine ⟨ζ, Covector.eq_of_coordinates_eq hw hc e (g := g) (funext fun i => ?_), hζ⟩
  exact (Covector.coordinates_pullback q j c e ζ i).trans (h₁ i).symm

end Frame

section Functor

variable {S : CommAlgCat.{u} k} [Algebra.Smooth k S] {d : ℕ} (a : CoordinateSystem k S (Fin d))
  {X B : ClassicalPrestack k} {t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory}
  {q : X.toBasedCategory ⥤ᵇ B.toBasedCategory} {N : Crystals B} {A : Type u} [CommRing A]
  [Algebra k A] {ν : A →ₐ[k] End N} {Ψ : Crystals (affinePoints S) ⥤ Crystals X} {V : Crystals X}
  (ψ : Ψ ≅ Crystals.pull t ⋙ tensorRight V) {α : A →ₐ[k] End (Ψ.obj (𝟙_ _))}

include a ψ in
/-- **Covectors of crystals with frames** for all maps of the free crystal to the unit. -/
theorem exists_pullback_of_frames
    (h : ∀ ε : freeCrystal S ⟶ 𝟙_ _, ∃ (n : ℕ) (f : Fin n →
        ((Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N ⟶ Ψ.obj (𝟙_ _)))
      (y : Fin n → (Ψ.obj (freeCrystal S) ⟶
        (Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N)),
      IsFrame t q ν α f ∧ ∑ i, y i ≫ f i = Ψ.map ε)
    {w : X.obj} [Algebra.Smooth k (X.p.obj w)] (ht : (affineImage t w).hom.toRingHom.Smooth) {m : ℕ}
    (e : CoordinateSystem k (X.p.obj w) (Fin m)) {b : B.obj} [Algebra.Smooth k (B.p.obj b)]
    (j : b ⟶ q.obj w) (hj : (imageMap q j).hom.toRingHom.Smooth) {n : ℕ}
    (c : CoordinateSystem k (B.p.obj b) (Fin n)) [IsNoetherianRing A] {x : X.obj}
    [IsDomain (X.p.obj x)] [IsDomain (B.p.obj (q.obj x))] {χ : A →ₐ[k] X.p.obj x} (g : w ⟶ x)
    (hX : X.HasFibreProducts) (hB : B.HasFibreProducts) (hx : IsField (X.p.obj x))
    (hw : X.HasInfinitesimalLifting w) (hb : B.HasInfinitesimalLifting b) {ξ : Covector x}
    (hξ : Crystals.IsCharacteristic α χ ξ) :
    ∃ η : Covector (q.obj x), η.pullback q = ξ ∧
      Crystals.IsCharacteristic ν ((algebraIso q x).symm.toAlgHom.comp χ) η := by
  obtain ⟨ε, hε⟩ := exists_surjective_unit S a
  obtain ⟨l, f, y, hf, h⟩ := h ε
  refine hf.exists_pullback ht e j hj c (fun i => ?_) g hX hB hx hw hb hξ
  refine span_range_eq_top_of_sum (y := y) ?_
  rw [h]
  exact surjective_map_of_natIso (H := pointCohomology w i) ψ (hε t ht e i V)

end Functor

end SatakeTheory.Transforms

end
