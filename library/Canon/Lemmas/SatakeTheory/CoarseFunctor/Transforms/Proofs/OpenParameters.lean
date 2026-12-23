import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CovectorExtensions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FramedOnProducts

/-!
# Covectors of crystals that are framed over a part of the parameters

Let a crystal on a product have frames over a crystal on one factor after pullback to the product of
this factor with an affine chart of the other one.  Then its covectors at points over the chart are
inverse images of covectors of the crystal on the first factor.

## Main definitions and results

* `SatakeTheory.Transforms.HasFrames`: frames for all maps from the free crystal.
* `SatakeTheory.Transforms.HasFrames.exists_pullback`: covectors are pullbacks.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsSpectral
  MonoidalCategory SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint TensorProduct

namespace SatakeTheory.Transforms

section Chart

variable {k : Type u} [Field k] {S : CommAlgCat.{u} k} {E E' B T : ClassicalPrestack k}
  {q : E.toBasedCategory ⥤ᵇ B.toBasedCategory} {s : E.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {H : E'.toBasedCategory ⥤ᵇ E.toBasedCategory}
  {t : E'.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory}
  {j : (affinePoints S).toBasedCategory ⥤ᵇ T.toBasedCategory}
  (hH : H.comp s = t.comp j)

include hH in
/-- Products of points over a part of a factor are products. -/
theorem exists_bijective_of_comp_eq {b : B.obj} {u : (affinePoints S).obj} {w : E'.obj}
    {m : b ⟶ (H.comp q).obj w} {n : u ⟶ t.obj w} (hw : Function.Bijective
      (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap (H.comp q) m).hom)) :
    ∃ n' : j.obj u ⟶ s.obj (H.obj w), Function.Bijective
      (Algebra.TensorProduct.productMap (imageMap s n').hom
        (imageMap q (w := H.obj w) m).hom) := by
  have h : j.obj (t.obj w) = s.obj (H.obj w) :=
    (Functor.congr_obj (congrArg BasedFunctor.toFunctor hH) w).symm
  refine ⟨j.map n ≫ eqToHom h, ?_⟩
  have h₁ : imageMap (H.comp q) m = imageMap q (w := H.obj w) m ≫ eqToHom (H.w_obj w) :=
    ((Category.assoc _ _ _).trans (congrArg (B.p.map m ≫ ·)
      (eqToHom_trans (q.w_obj (H.obj w)) (H.w_obj w)))).symm
  have h₂ : eqToHom (j.w_obj u) ≫ imageMap t n =
      imageMap s (j.map n ≫ eqToHom h) ≫ eqToHom (H.w_obj w) := by
    simp [imageMap, map_map_eq, eqToHom_map]
  let τ := Algebra.TensorProduct.congr (algebraIso j u) (AlgEquiv.refl : B.p.obj b ≃ₐ[k] _)
  have key : (algebraIso H w).toAlgHom.comp (Algebra.TensorProduct.productMap
      (imageMap s (j.map n ≫ eqToHom h)).hom (imageMap q (w := H.obj w) m).hom) =
        (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap (H.comp q) m).hom).comp
          τ.toAlgHom := by
    refine Algebra.TensorProduct.ext' fun x y => (map_mul (algebraIso H w) _ _).trans ?_
    exact congrArg₂ (· * ·) (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₂) x).symm
      (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h₁) y).symm
  refine (Function.Bijective.of_comp_iff' (algebraIso H w).bijective _).1 ?_
  exact (congrArg (fun f : _ →ₐ[k] _ => Function.Bijective f) key).mpr (hw.comp τ.bijective)

end Chart

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {A : Type u} [CommRing A]
  [Algebra k A]

variable {S : CommAlgCat.{u} k} [Algebra.Smooth k S]

/-- **Frames of a crystal** over a crystal on another prestack, for all maps from the free crystal
to the unit. -/
def HasFrames {X B : ClassicalPrestack k}
    (t : X.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory)
    (q : X.toBasedCategory ⥤ᵇ B.toBasedCategory) {N : Crystals B} (ν : A →ₐ[k] End N)
    {V : Crystals X} (α : A →ₐ[k] End V) : Prop :=
  ∀ ε : freeCrystal S ⟶ 𝟙_ _, ∃ (n : ℕ) (f : Fin n →
      ((Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N ⟶
        (Crystals.pull t).obj (𝟙_ _) ⊗ V))
    (y : Fin n → ((Crystals.pull t).obj (freeCrystal S) ⊗ V ⟶
      (Crystals.pull t).obj (freeCrystal S) ⊗ (Crystals.pull q).obj N)),
    IsFrame t q ν (tensorAction ((Crystals.pull t).obj (𝟙_ _)) α) f ∧
      ∑ i, y i ≫ f i = (Crystals.pull t).map ε ▷ V

variable {d : ℕ} (a : CoordinateSystem k S (Fin d)) {E E' B T : ClassicalPrestack k}
  {q : E.toBasedCategory ⥤ᵇ B.toBasedCategory} {s : E.toBasedCategory ⥤ᵇ T.toBasedCategory}
  {H : E'.toBasedCategory ⥤ᵇ E.toBasedCategory}
  {t : E'.toBasedCategory ⥤ᵇ (affinePoints S).toBasedCategory}
  {j : (affinePoints S).toBasedCategory ⥤ᵇ T.toBasedCategory} (hq : IsProduct q s)
  (hq' : IsProduct (H.comp q) t) (hH : H.comp s = t.comp j)
  (hj : T.HasInfinitesimalLifting (j.obj (universalPoint S))) {N : Crystals B}
  {ν : A →ₐ[k] End N} {V : Crystals E} {α : A →ₐ[k] End V} [IsNoetherianRing A] {x : E'.obj}
  [IsDomain (E.p.obj (H.obj x))] [IsDomain (E'.p.obj x)] [IsDomain (B.p.obj (q.obj (H.obj x)))]
  {χ : A →ₐ[k] E.p.obj (H.obj x)} {b : B.obj} [Algebra.Smooth k (B.p.obj b)]
  (hb : B.HasInfinitesimalLifting b) (g : b ⟶ q.obj (H.obj x)) (hE : E.HasFibreProducts)
  (hE' : E'.HasFibreProducts) (hB : B.HasFibreProducts) (hx : IsField (E.p.obj (H.obj x)))

include a hq hq' hH hj hb g hE hE' hB hx in
/-- **Covectors of crystals with frames over a part of the parameters** are inverse images of
covectors of the other crystal. -/
theorem HasFrames.exists_pullback (h : HasFrames t (H.comp q) ν (mapAction (Crystals.pull H) α))
    {ζ : Covector (H.obj x)} (hζ : Crystals.IsCharacteristic α χ ζ) :
    ∃ η : Covector (q.obj (H.obj x)), η.pullback q = ζ ∧
      Crystals.IsCharacteristic ν ((algebraIso q (H.obj x)).symm.toAlgHom.comp χ) η := by
  have hqx : IsField (B.p.obj (q.obj (H.obj x))) :=
    MulEquiv.isField hx (algebraIso q (H.obj x)).toMulEquiv
  have hx' : IsField (E'.p.obj x) := MulEquiv.isField hx (algebraIso H x).symm.toMulEquiv
  obtain ⟨b', m, g', n, c, -, hm, -⟩ := exists_coordinates_near hqx g
  have := smooth_of_smooth_map hm
  have hb' := hasInfinitesimalLifting_of_smooth hb m hm
  obtain ⟨w, i, l, hw⟩ := hq'.exists_tensorPoint b' (universalPoint S)
  obtain ⟨φ, -, -⟩ := hq'.existsUnique_of_tensorPoint hw g' (universalHom (t.obj x))
  obtain ⟨l', hw'⟩ := exists_bijective_of_comp_eq hH hw
  have hwl := hq'.hasInfinitesimalLifting hb' (hasInfinitesimalLifting_universalPoint S) hw
  have hEl : E.HasInfinitesimalLifting (H.obj w) := hq.hasInfinitesimalLifting hb' hj hw'
  obtain ⟨-, -, _, ⟨e⟩⟩ := exists_coordinates_of_bijective hw (m := d) a c
  obtain ⟨_, ⟨e'⟩⟩ : ∃ _ : Algebra.Smooth k (E.p.obj (H.obj w)),
      Nonempty (CoordinateSystem k (E.p.obj (H.obj w)) (Fin (d + n))) := by
    have key {R R' : CommAlgCat.{u} k} (h : R' = R) [Algebra.Smooth k R]
        (e : CoordinateSystem k R (Fin (d + n))) :
        ∃ _ : Algebra.Smooth k R', Nonempty (CoordinateSystem k R' (Fin (d + n))) := by
      subst h
      exact ⟨‹_›, ⟨e⟩⟩
    exact key (H.w_obj w) e
  have hH' : (imageMap H (𝟙 (H.obj w))).hom.toRingHom.Smooth := by
    refine RingHom.Smooth.of_bijective (Eq.mpr ?_ (algebraIso H w).bijective)
    rw [imageMap, E.p.map_id, Category.id_comp]
    rfl
  have h₀ : (algebraIso H x).symm.toAlgHom.comp ((algebraIso H x).toAlgHom.comp χ) = χ :=
    AlgHom.ext fun a => (algebraIso H x).symm_apply_apply (χ a)
  have : IsDomain (B.p.obj ((H.comp q).obj x)) :=
    inferInstanceAs (IsDomain (B.p.obj (q.obj (H.obj x))))
  have hζ' := (Crystals.isCharacteristic_pull_iff H (𝟙 _) hH' e' (g := φ) e hE' hE hx' hwl hEl
    (χ := (algebraIso H x).toAlgHom.comp χ) (α := α) (ξ := ζ.pullback H)).2
      ⟨ζ, rfl, (congrArg (fun χ => Crystals.IsCharacteristic α χ ζ) h₀).mpr hζ⟩
  obtain ⟨η, h₁, h₂⟩ := IsProduct.exists_pullback_of_frames a hq' (Iso.refl _) h hb g hE' hB hx'
    ((actionIso_tensor_unit _ t).isCharacteristic_iff.1 hζ')
  refine ⟨η, Covector.eq_of_pullback_eq H φ hEl hE
    ((Covector.pullback_comp H q η).symm.trans h₁), ?_⟩
  have h₃ : (algebraIso (H.comp q) x).symm.toAlgHom.comp ((algebraIso H x).toAlgHom.comp χ) =
      (algebraIso q (H.obj x)).symm.toAlgHom.comp χ := AlgHom.ext fun a => by
    refine (algebraIso (H.comp q) x).injective
      (((algebraIso (H.comp q) x).apply_symm_apply _).trans ((Covector.algebraIso_comp H q _).trans
        (congrArg (algebraIso H x) ((algebraIso q (H.obj x)).apply_symm_apply _))).symm)
  exact h₃ ▸ h₂

end SatakeTheory.Transforms

end
