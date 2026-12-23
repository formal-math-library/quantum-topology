import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.FreeGenerated
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.GeneratedCovectors
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.GeneratingMap
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ImageUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.TangentFields
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.TransportedActions

/-!
# Covectors of products of inverse images

On a smooth affine scheme that maps to two others let a crystal be the product of the inverse images
of crystals on these.  Then its characteristic covectors come from those of the second factor, on
vector fields along the fibres of the first map.

## Main results

* `SatakeTheory.Transforms.exists_isCharacteristic_of_tensor`: covectors of products.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct
open DerivedCategory (singleFunctor)
open SmoothCrystals (inverseImage)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

variable {X : ClassicalPrestack k} (t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory)

variable {w : X.obj} [Algebra.Smooth k (X.p.obj w)] (ht : (affineImage t w).hom.toRingHom.Smooth)
  {m : ℕ} (e : CoordinateSystem k (X.p.obj w) (Fin m))

variable {B : ClassicalPrestack k} (q : X.toBasedCategory ⥤ᵇ B.toBasedCategory) {b : B.obj}
  [Algebra.Smooth k (B.p.obj b)] (j : b ⟶ q.obj w) (hj : (imageMap q j).hom.toRingHom.Smooth)
  {n : ℕ}
  (c : CoordinateSystem k (B.p.obj b) (Fin n))

include ht hj in
/-- The cohomology of a crystal generates that of the product of its inverse image with that of a
free crystal. -/
theorem exists_freeUnit (N : Crystals B) (d i : ℤ) :
    ∃ (d' : ℤ) (ℓ : (pointCohomology b d').obj N →+ (pointCohomology w i).obj
        ((Crystals.pull t).obj ((freeCrystal S)⟦d⟧) ⊗ (Crystals.pull q).obj N)),
      (∀ (φ : N ⟶ N) x, ℓ ((pointCohomology b d').map φ x) =
        (pointCohomology w i).map (_ ◁ (Crystals.pull q).map φ) (ℓ x)) ∧
      (∀ a x, ℓ (c.differentialFrame.coeff a • x) =
        e.differentialFrame.coeff ((imageMap q j).hom a) • ℓ x) ∧
      (∀ a : Fin m → X.p.obj w, (∀ s, ∑ l, a l * e.deriv l ((affineImage t w).hom s) = 0) →
        ∀ x, ∑ l, e.differentialFrame.coeff (a l) • e.differentialFrame.op l • ℓ x =
          ∑ l', e.differentialFrame.coeff
            (∑ l, a l * e.deriv l ((imageMap q j).hom (c.coord l'))) •
              ℓ (c.differentialFrame.op l' • x)) ∧
      Submodule.span (differentialOperators k (X.p.obj w)) (Set.range ℓ) = ⊤ :=
  (exists_generatingMap t ht e ((Crystals.pull q).obj N) d i).imp fun d' h =>
    DifferentialFrame.exists_comp_unit c.differentialFrame e.differentialFrame
      (imageMap q j).hom (fun l l' => e.deriv l ((imageMap q j).hom (c.coord l')))
      {a | ∀ s, ∑ l, a l * e.deriv l ((affineImage t w).hom s) = 0}
      (fun φ : N ⟶ N => (pointCohomology b d').map φ)
      (fun φ => (pointCohomology w d').map ((Crystals.pull q).map φ))
      (fun φ => (pointCohomology w i).map (_ ◁ (Crystals.pull q).map φ))
      (exists_imageUnit q j hj c e N d') (h.imp fun _ h => ⟨fun _ => h.1 _, h.2⟩)

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B}
  (ν : A →ₐ[k] End N) {x : X.obj} [IsDomain (X.p.obj x)] [IsDomain (B.p.obj (q.obj x))]
  (χ : A →ₐ[k] X.p.obj x) (g : w ⟶ x)
  {a : Fin n → Fin m → X.p.obj w}
  (ha : ∀ l s, ∑ i, a l i * e.deriv i ((affineImage t w).hom s) = 0)
  (ha' : ∀ l l', ∑ i, a l i * e.deriv i ((imageMap q j).hom (c.coord l')) = if l = l' then 1 else 0)

omit [Algebra.Smooth k (X.p.obj w)] in
include ht hj ha ha' in
/-- Covectors of products with free crystals on charts. -/
theorem isChartCharacteristic_free {d : ℤ} {ζ : Fin m → X.p.obj x}
    (h : IsChartCharacteristic (mapAction (Crystals.toStable X) (tensorAction
      ((Crystals.pull t).obj ((freeCrystal S)⟦d⟧)) (mapAction (Crystals.pull q) ν))) χ e g ζ) :
    IsChartCharacteristic (mapAction (Crystals.toStable B) ν)
        ((algebraIso q x).symm.toAlgHom.comp χ) c (j ≫ q.map g)
        (fun l => (algebraIso q x).symm (∑ i, (X.p.map g).hom (a l i) * ζ i)) ∧
      ∀ b : Fin m → X.p.obj w, (∀ s, ∑ i, b i * e.deriv i ((affineImage t w).hom s) = 0) →
        (∀ l, ∑ i, b i * e.deriv i ((imageMap q j).hom (c.coord l)) = 0) →
          ∑ i, (X.p.map g).hom (b i) * ζ i = 0 := by
  obtain ⟨_, i, h⟩ := h
  refine (exists_freeUnit t ht e q j hj c N d i).elim fun d' h' => h'.elim fun ℓ h' => ?_
  have key := CoordinateSystem.IsCharacteristic.of_generated c e
    (chartAction (mapAction (Crystals.toStable B) ν) c d') (chartAction (mapAction
      (Crystals.toStable X) (tensorAction ((Crystals.pull t).obj ((freeCrystal S)⟦d⟧))
        (mapAction (Crystals.pull q) ν))) e i) (imageMap q j).hom ℓ
    (fun a => h'.1 (ν a)) h'.2.1 h'.2.2.1 h'.2.2.2 ha ha' h
  have h1 (r : X.p.obj w) : Algebra.TensorProduct.productMap χ (X.p.map g).hom (1 ⊗ₜ r) =
      (X.p.map g).hom r :=
    (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      ((congrArg (· * _) (map_one χ)).trans (one_mul _))
  refine ⟨⟨‹_›, d', (isCharacteristic_image_iff q j c χ g _ _).1 ?_⟩, fun b hb hb' => ?_⟩
  · have h2 : (Algebra.TensorProduct.productMap χ (X.p.map g).hom).comp
        (Algebra.TensorProduct.map (AlgHom.id k A) (imageMap q j).hom) =
          Algebra.TensorProduct.productMap χ ((X.p.map g).hom.comp (imageMap q j).hom) :=
      Algebra.TensorProduct.ext' fun a r => rfl
    rw [← h2]
    convert key.1 using 1
    · rfl
    funext l
    exact (algebraIso q x).apply_symm_apply _ |>.trans
      (Finset.sum_congr rfl fun i _ => congrArg (· * ζ i) (h1 _).symm)
  · exact (Finset.sum_congr rfl fun i _ => congrArg (· * ζ i) (h1 _).symm).trans (key.2 b hb hb')

variable {ν χ} (hX : X.HasFibreProducts) (hB : B.HasFibreProducts) (hx : IsField (X.p.obj x))
  (hw : X.HasInfinitesimalLifting w) (hb : B.HasInfinitesimalLifting b)
  {D : Fin n → Derivation k (X.p.obj w) (X.p.obj w)}
  (hD : ∀ l s, D l ((affineImage t w).hom s) = 0)
  (hD' : ∀ l l', D l ((imageMap q j).hom (c.coord l')) = if l = l' then 1 else 0)

include ht hj e c hX hB hx hw hb hD hD' in
/-- **Covectors of products with free crystals.** -/
theorem exists_isCharacteristic_of_free {d : ℤ} {ζ : Covector x}
    (h : Crystals.IsCharacteristic (tensorAction ((Crystals.pull t).obj ((freeCrystal S)⟦d⟧))
      (mapAction (Crystals.pull q) ν)) χ ζ) :
    ∃ η : Covector (q.obj x),
      Crystals.IsCharacteristic ν ((algebraIso q x).symm.toAlgHom.comp χ) η ∧
        ∀ E : tangentVectors (X.p.map g).hom, (∀ s, E.1 ((affineImage t w).hom s) = 0) →
          ζ.toFun g E = (η.pullback q).toFun g E := by
  have hd (d : Derivation k (X.p.obj w) (X.p.obj w)) (r) :
      ∑ i, d (e.coord i) * e.deriv i r = d r := by
    conv_rhs => rw [e.derivation_eq_sum d]
    exact (sum_smul_derivation_apply _ _ _).symm
  have hqx : IsField (B.p.obj (q.obj x)) := MulEquiv.isField hx (algebraIso q x).toMulEquiv
  obtain ⟨h1, h2⟩ := isChartCharacteristic_free t ht e q j hj c ν χ g
    (a := fun l i => D l (e.coord i)) (fun l s => (hd _ _).trans (hD l s))
    (fun l l' => (hd _ _).trans (hD' l l')) ((isCharacteristic_iff hX hx hw e g).1 h)
  obtain ⟨η, hη, hη'⟩ := exists_isCharacteristic hB hqx hb c (j ≫ q.map g) h1
  refine ⟨η, hη, fun E hE => ?_⟩
  have h3 := sum_mul_eq_of_forall_derivation (σ := (affineImage t w).hom) ht
    (φ := (X.p.map g).hom) e.coord (ζ := ζ.coordinates e g)
    (c := fun l => (imageMap q j).hom (c.coord l)) hD hD'
    (fun b hb hb' => h2 _ (fun s => (hd _ _).trans (hb s)) fun l => (hd _ _).trans (hb' l)) E.2 hE
  rw [Covector.toFun_eq_sum_coord ζ e, h3, Covector.toFun_eq_sum_coord _ e]
  have hE' (r : X.p.obj w) : E.1 r = ∑ i, E.1 (e.coord i) * (X.p.map g).hom (e.deriv i r) := by
    conv_lhs => rw [e.eq_sum_tangentVector _ E]
    simp [CoordinateSystem.tangentVector, LinearMap.sum_apply]
  simp only [Covector.coordinates_pullback q j c e, hη', hE' ((imageMap q j).hom _),
    Finset.sum_mul (s := (Finset.univ : Finset (Fin m)))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun l _ => mul_assoc _ _ _).trans
    ((Finset.mul_sum _ _ _).symm.trans (congrArg (_ * ·) (Finset.sum_congr rfl fun l _ => ?_)))
  exact congrArg (_ * ·) ((algebraIso q x).apply_symm_apply _).symm

section Localizing

open Limits Pretriangulated

variable (S) in
/-- **Localizing properties of crystals** on a smooth affine scheme follow from the free one. -/
theorem prop_of_freeCrystal (Q : ObjectProperty (Crystals (affinePoints S))) [Q.IsTriangulated]
    [Q.IsClosedUnderIsomorphisms] [∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)]
    (h : Q (freeCrystal S)) (K : Crystals (affinePoints S)) : Q K := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤
    StableHomotopy (DerivedGeometry.Prestack.isStableCategory_qcoh (affinePoints S).deRham) :=
      crystal k S
  have : E.IsEquivalence := isEquivalence_crystal k S
  refine prop_of_free (E ⋙ Crystals.ofStable (affinePoints S)) (fun K n => ?_) Q h K
  obtain ⟨i⟩ := nonempty_crystal_shift_iso k S K n
  exact ⟨(Crystals.ofStable _).mapIso i ≪≫ ((Crystals.ofStable _).commShiftIso n).app _⟩

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {G : Crystals X}
  (α : A →ₐ[k] End G) {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ζ : Covector x}

/-- What holds if a covector belongs to the products with free crystals holds if it belongs to the
product with any inverse image. -/
theorem of_isCharacteristic_tensor {P : Prop} (h : ∀ d : ℤ, Crystals.IsCharacteristic
      (tensorAction ((Crystals.pull t).obj ((freeCrystal S)⟦d⟧)) α) χ ζ → P)
    {K : Crystals (affinePoints S)}
    (hK : Crystals.IsCharacteristic (tensorAction ((Crystals.pull t).obj K) α) χ ζ) : P := by
  let Q : ObjectProperty (Crystals (affinePoints S)) := fun K => ∀ d : ℤ,
    Crystals.IsCharacteristic (tensorAction ((Crystals.pull t).obj (K⟦d⟧)) α) χ ζ → P
  have hiso {K K' : Crystals (affinePoints S)} (e : K ≅ K') :
      Crystals.IsCharacteristic (tensorAction ((Crystals.pull t).obj K) α) χ ζ ↔
        Crystals.IsCharacteristic (tensorAction ((Crystals.pull t).obj K') α) χ ζ :=
    Crystals.isCharacteristic_congr (whiskerRightIso ((Crystals.pull t).mapIso e) G)
      fun a => whisker_exchange ((Crystals.pull t).map e.hom) (α a)
  have : Q.IsClosedUnderIsomorphisms :=
    ⟨fun e h d hd => h d ((hiso ((shiftFunctor _ d).mapIso e)).2 hd)⟩
  have hQ (J : Type u) : Q.IsClosedUnderColimitsOfShape (Discrete J) := by
    refine .mk' ?_
    rintro _ ⟨F, hF⟩ d hd
    let M (j : J) := F.obj ⟨j⟩
    let Φ := shiftFunctor (Crystals (affinePoints S)) d ⋙ Crystals.pull t ⋙ tensorRight G
    have e₁ : ∐ M ≅ colimit F := HasColimit.isoOfNatIso (Discrete.natIso fun _ => Iso.refl _)
    let e : Φ.obj (∐ M) ≅ ∐ fun j => Φ.obj (M j) := (asIso (sigmaComparison Φ M)).symm
    let β := transportAction e (tensorAction ((Crystals.pull t).obj ((∐ M)⟦d⟧)) α)
    have hβ := (Crystals.isCharacteristic_congr e (comp_hom_transportAction e _)).1
      ((hiso ((shiftFunctor _ d).mapIso e₁)).2 hd)
    obtain ⟨j, hj⟩ := Crystals.exists_isCharacteristic_of_coproduct
      (α' := fun j => tensorAction ((Crystals.pull t).obj ((M j)⟦d⟧)) α) (fun j a => by
        have h : Sigma.ι (fun j => Φ.obj (M j)) j ≫ e.inv = Φ.map (Sigma.ι M j) :=
          ι_comp_sigmaComparison Φ M j
        have h' := whisker_exchange
          ((Crystals.pull t).map ((shiftFunctor _ d).map (Sigma.ι M j))) (α a)
        have h'' : Φ.map (Sigma.ι M j) ≫ e.hom = Sigma.ι (fun j => Φ.obj (M j)) j := by
          rw [← h, Category.assoc, e.inv_hom_id, Category.comp_id]
        exact (congrArg (_ ≫ ·) h''.symm).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.hom) h').trans ((Category.assoc _ _ _).trans
            ((congrArg (· ≫ _ ≫ e.hom) h.symm).trans (Category.assoc _ _ _))))) ) hβ
    exact hF ⟨j⟩ d hj
  have : Q.IsTriangulated :=
    { exists_zero := ⟨∐ (PEmpty.elim : PEmpty → Crystals (affinePoints S)),
        (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j => j.elim),
        Q.prop_colimit _ fun j => j.as.elim⟩
      isStableUnderShiftBy := fun m => ⟨fun K hK n hn =>
        hK (m + n) ((hiso ((shiftFunctorAdd _ m n).app K)).2 hn)⟩
      toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n hn => by
        let T' := (tensorRight G).mapTriangle.obj ((Crystals.pull t).mapTriangle.obj
          ((Triangle.shiftFunctor _ n).obj T))
        have hT' : T' ∈ distTriang _ := (tensorRight G).map_distinguished _
          ((Crystals.pull t).map_distinguished _ (Triangle.shift_distinguished T hT n))
        exact (Crystals.isCharacteristic_of_distinguished hT'
          (α₁ := tensorAction ((Crystals.pull t).obj (T.obj₁⟦n⟧)) α)
          (α₂ := tensorAction ((Crystals.pull t).obj (T.obj₂⟦n⟧)) α)
          (α₃ := tensorAction ((Crystals.pull t).obj (T.obj₃⟦n⟧)) α)
          (fun a => whisker_exchange ((Crystals.pull t).map _) (α a))
          (fun a => whisker_exchange ((Crystals.pull t).map _) (α a)) hn).elim
            (h₁ n) (h₃ n) }
  exact prop_of_freeCrystal S Q h K 0 ((hiso ((shiftFunctorZero _ ℤ).app K)).2 hK)

end Localizing

variable {B : ClassicalPrestack k} (q : X.toBasedCategory ⥤ᵇ B.toBasedCategory) {b : B.obj}
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {N : Crystals B} {ν : A →ₐ[k] End N}
  {x : X.obj} [IsDomain (X.p.obj x)] [IsDomain (B.p.obj (q.obj x))] {χ : A →ₐ[k] X.p.obj x}

/-- **Covectors of products of inverse images**: on vector fields along the fibres of the first map
they come from covectors of the second factor. -/
theorem exists_isCharacteristic_of_tensor {w : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (B.p.obj b)] (ht : (affineImage t w).hom.toRingHom.Smooth) {m n : ℕ}
    (e : CoordinateSystem k (X.p.obj w) (Fin m)) (j : b ⟶ q.obj w)
    (hj : (imageMap q j).hom.toRingHom.Smooth) (c : CoordinateSystem k (B.p.obj b) (Fin n))
    (g : w ⟶ x) (hX : X.HasFibreProducts) (hB : B.HasFibreProducts) (hx : IsField (X.p.obj x))
    (hw : X.HasInfinitesimalLifting w) (hb : B.HasInfinitesimalLifting b)
    {D : Fin n → Derivation k (X.p.obj w) (X.p.obj w)}
    (hD : ∀ l s, D l ((affineImage t w).hom s) = 0)
    (hD' : ∀ l l', D l ((imageMap q j).hom (c.coord l')) = if l = l' then 1 else 0)
    {K : Crystals (affinePoints S)} {ζ : Covector x} (h : Crystals.IsCharacteristic
      (tensorAction ((Crystals.pull t).obj K) (mapAction (Crystals.pull q) ν)) χ ζ) :
    ∃ η : Covector (q.obj x),
      Crystals.IsCharacteristic ν ((algebraIso q x).symm.toAlgHom.comp χ) η ∧
        ∀ E : tangentVectors (X.p.map g).hom, (∀ s, E.1 ((affineImage t w).hom s) = 0) →
          ζ.toFun g E = (η.pullback q).toFun g E :=
  of_isCharacteristic_tensor t (mapAction (Crystals.pull q) ν) (fun _ =>
    exists_isCharacteristic_of_free t ht e q j hj c g hX hB hx hw hb hD hD') h

end SatakeTheory.Transforms

end
