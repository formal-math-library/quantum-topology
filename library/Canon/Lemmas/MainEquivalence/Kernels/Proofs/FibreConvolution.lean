import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SheafKernels
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Composition.StrictSquares
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TargetBaseChange

/-!
# Kernels over a 2-fibre product

Let `τ : T → B` and `b : S → B` be morphisms of prestacks in groupoids.  A sheaf `K` on the pairs
of points of `T` with isomorphic images gives a functor `Φ` of sheaves on `T`, and a sheaf `W` on
the points `E` of `T` with an isomorphism of `τ E` with the image of a point of `S` gives a functor
`Ψ` to sheaves on `S`.  The kernel of `Φ ⋙ Ψ` is a sheaf of the second kind: at `E` it is the
pairing of `W` with `K (E, -)`.

## Main definitions

* `SatakeTheory.MainEquivalence.pointPairs`, `SatakeTheory.MainEquivalence.imagePairs`: pairs of points
  over one point of `S`.
* `SatakeTheory.MainEquivalence.pairOver`: the pairs whose first point is given.

## Main results

* `SatakeTheory.MainEquivalence.HasKernel.comp_fiberProduct`: the kernel of the composite.
* `SatakeTheory.MainEquivalence.HasKernel.nonempty_value_iso`: its values.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsSpectral SatakeTheory.HeckeKernel
open LanglandsTheory.Hecke (pairTransformation)
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd fiberProductMap
  FiberProductPoint pointsMap deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

section Squares

variable {k : Type u} [CommRing k] {X Y Y' V : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ V.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory)
  (H : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- The points of a 2-fibre product are a left fibration over those of the second factor. -/
theorem leftFibrations_pointsMap_fiberProductSnd :
    SSet.leftFibrations (pointsMap (fiberProductSnd F G)) :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_pointsMap_fiberProduct F G) (leftFibrations_pointsMap_imagePoints F)

/-- **2-fibre products are strict base changes of each other.** -/
theorem isPullback_pointsMap_fiberProductMap :
    IsPullback (pointsMap (fiberProductMap F G H)) (pointsMap (fiberProductSnd F (H.comp G)))
      (pointsMap (fiberProductSnd F G)) (pointsMap H) :=
  IsPullback.of_right (isPullback_pointsMap_fiberProduct F (H.comp G)) rfl
    (isPullback_pointsMap_fiberProduct F G)

/-- **Pairs of points over the same point**: points `E`, `E'` of the first prestack with
isomorphisms of their images with that of the same point of the second one. -/
abbrev pointPairs : ClassicalPrestack k :=
  fiberProduct F ((fiberProductSnd F G).comp G)

/-- The two points have isomorphic images. -/
def imagePairs : (pointPairs F G).toBasedCategory ⥤ᵇ (fiberProduct F F).toBasedCategory :=
  pairLift (fiberProductFst _ _) ((fiberProductSnd _ _).comp (fiberProductFst F G))
    (pairTransformation F _ ≫ BasedCategory.whiskerLeft (fiberProductSnd _ _)
      (CoarseFunctor.invTransformation (pairTransformation F G)))

variable {F G} in
/-- Points of a 2-fibre product with the same components are equal if their isomorphisms are. -/
theorem fiberProductPoint_ext {P Q : FiberProductPoint F G} (h : P.fst = Q.fst) (h' : P.snd = Q.snd)
    (hi : P.iso.hom ≫ eqToHom (congrArg G.obj h') = eqToHom (congrArg F.obj h) ≫ Q.iso.hom) :
    P = Q := by
  obtain ⟨E, s, i, _⟩ := P
  obtain ⟨E', s', j, _⟩ := Q
  obtain rfl : E = E' := h
  obtain rfl : s = s' := h'
  obtain rfl : i = j := Iso.ext (by simpa using hi)
  rfl

/-- A commutative square after composites with inverses. -/
theorem comp_eq_of_comp_inv {C : Type*} [Category* C] {a b c d a' c' : C} {f : a ⟶ b} {y : b ⟶ c}
    {x : a ⟶ d} {e : d ⟶ c} {u : c' ⟶ c} {v : a' ⟶ d} {g : a' ⟶ c'} (_ : IsIso u) (_ : IsIso v)
    (h : f ≫ y ≫ inv u = (x ≫ inv v) ≫ g) (h' : g ≫ u = v ≫ e) : f ≫ y = x ≫ e := by
  rw [← cancel_mono (inv u), Category.assoc, h, (IsIso.eq_comp_inv u).2 h']
  simp

/-- **Pairs of points over the same point** are a strict fibre product. -/
theorem isPullback_pointsMap_imagePairs : IsPullback (pointsMap (imagePairs F G))
    (pointsMap (fiberProductSnd F ((fiberProductSnd F G).comp G)))
      (pointsMap (fiberProductSnd F F)) (pointsMap (fiberProductFst F G)) := by
  refine isPullback_nerveMap_of_existsUnique rfl (fun e a h => ?_) fun {x y} f g h => ?_
  · obtain ⟨E, E₁, α, hα⟩ := e
    obtain ⟨E', s, β, hβ⟩ := a
    obtain rfl : E₁ = E' := h
    refine ⟨⟨E, ⟨E₁, s, β, hβ⟩, α ≪≫ β, ?_⟩, ⟨?_, rfl⟩, ?_⟩
    · exact IsHomLift.comp_lift_id_right' V.p _ α.hom (X.p.obj E₁) β.hom
    · refine fiberProductPoint_ext rfl rfl ((Category.comp_id _).trans (Eq.trans ?_
        (Category.id_comp _).symm))
      exact (Category.assoc _ _ _).trans ((congrArg (α.hom ≫ ·) (IsIso.hom_inv_id β.hom)).trans
        (Category.comp_id _))
    · rintro ⟨E₂, a₁, i, hi⟩ ⟨h₁, h₂⟩
      obtain rfl : a₁ = ⟨E₁, s, β, hβ⟩ := h₂
      obtain rfl : E₂ = E := congrArg FiberProductPoint.fst h₁
      have key : ∀ P : FiberProductPoint F F, P = ⟨E₂, E₁, α, hα⟩ → ∀ (h : P.fst = E₂)
          (h' : P.snd = E₁), eqToHom (congrArg F.obj h.symm) ≫ P.iso.hom ≫
            eqToHom (congrArg F.obj h') = α.hom := by
        rintro _ rfl _ _
        simp
      have h₃ :=
        ((Category.id_comp _).trans (Category.comp_id _)).symm.trans (key _ h₁ rfl rfl)
      refine fiberProductPoint_ext rfl rfl ((Category.comp_id _).trans (Eq.trans ?_
        (Category.id_comp _).symm))
      exact (@IsIso.comp_inv_eq _ _ _ _ _ β.hom β.isIso_hom _ _).1 h₃
  · have hf : (f : FiberProductPoint.Hom _ _).snd = g.fst :=
      h.trans ((Category.id_comp _).trans (Category.comp_id _))
    have hw : F.map f.fst ≫ y.iso.hom = x.iso.hom ≫ G.map g.snd :=
      comp_eq_of_comp_inv (CoarseFunctor.isIso_transformation_app (pairTransformation F G) y.snd)
        (CoarseFunctor.isIso_transformation_app (pairTransformation F G) x.snd)
        (f.w.trans (congrArg (_ ≫ F.map ·) hf)) g.w
    exact ⟨⟨f.fst, g, hw⟩, ⟨FiberProductPoint.Hom.ext rfl hf.symm, rfl⟩, fun t ⟨h₁, h₂⟩ =>
      FiberProductPoint.Hom.ext (congrArg FiberProductPoint.Hom.fst h₁ :) h₂⟩

variable {F G} in
/-- **Pairs with a given first point**: a point over the point under `E`, with `E`. -/
def pairOver (E : Y'.toBasedCategory ⥤ᵇ (fiberProduct F G).toBasedCategory) :
    (fiberProduct F ((E.comp (fiberProductSnd F G)).comp G)).toBasedCategory ⥤ᵇ
      (pointPairs F G).toBasedCategory where
  obj P := ⟨(E.obj P.snd).fst, ⟨P.fst, (E.obj P.snd).snd, P.iso, P.isHomLift⟩, (E.obj P.snd).iso,
    (E.obj P.snd).isHomLift⟩
  map m := ⟨(E.map m.snd).fst, ⟨m.fst, (E.map m.snd).snd, m.w⟩, (E.map m.snd).w⟩
  map_id P := FiberProductPoint.Hom.ext (congrArg FiberProductPoint.Hom.fst (E.map_id P.snd) :)
    (FiberProductPoint.Hom.ext rfl (congrArg FiberProductPoint.Hom.snd (E.map_id P.snd) :))
  map_comp m n := FiberProductPoint.Hom.ext
    (congrArg FiberProductPoint.Hom.fst (E.map_comp m.snd n.snd) :)
    (FiberProductPoint.Hom.ext rfl
      (congrArg FiberProductPoint.Hom.snd (E.map_comp m.snd n.snd) :))
  w := by
    refine CategoryTheory.Functor.ext (fun P => (E.w_obj P.snd).trans
      (FiberProductPoint.base_eq P)) fun P Q m => ?_
    have := FiberProductPoint.isHomLift_snd m
    have h : X.p.map (E.map m.snd).fst = _ := Functor.congr_hom E.w m.snd
    refine h.trans ?_
    rw [IsHomLift.fac' Y'.p (X.p.map m.fst) m.snd]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

variable {F G} in
/-- **Such pairs are the strict fibre product** of all pairs. -/
theorem isPullback_pointsMap_pairOver
    (E : Y'.toBasedCategory ⥤ᵇ (fiberProduct F G).toBasedCategory) :
    IsPullback (pointsMap (pairOver E))
      (pointsMap (fiberProductSnd F ((E.comp (fiberProductSnd F G)).comp G)))
      (pointsMap (fiberProductMap F G (fiberProductSnd F G))) (pointsMap E) :=
  IsPullback.of_right (isPullback_pointsMap_fiberProductMap F G (E.comp (fiberProductSnd F G))) rfl
    (isPullback_pointsMap_fiberProductMap F G (fiberProductSnd F G)).flip

end Squares

section Kernels

variable {k : Type u} [Field k] [CharZero k] {T S S' B : ClassicalPrestack k}
  {τ : T.toBasedCategory ⥤ᵇ B.toBasedCategory} {b : S.toBasedCategory ⥤ᵇ B.toBasedCategory}

/-- Projections of 2-fibre products are universally left adjointable after a change of the base. -/
theorem isUniversallyLeftAdjointable_fiberProductSnd
    (h : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ b)))
    (f : S'.toBasedCategory ⥤ᵇ S.toBasedCategory) :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ (f.comp b))) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact h.of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_pointsMap_fiberProductSnd τ b))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_fiberProductMap τ b f) rfl)

/-- The projection to the first point of a pair is universally left adjointable. -/
theorem isUniversallyLeftAdjointable_fiberProductMap
    (h : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ b))) :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductMap τ b (fiberProductSnd τ b))) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact h.of_isPullback (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_pointsMap_fiberProductSnd τ b))
    (ClassicalPrestack.isPullback_points_deRhamMap
      (isPullback_pointsMap_fiberProductMap τ b (fiberProductSnd τ b)).flip rfl)

/-- **Functors with kernels over a 2-fibre product.**  Let `Φ` have the kernel `K` on pairs of
points of `T` with the same image in `B`, and let `Ψ` have the kernel `W` on the points of `T` whose
image is that of a point of `S`.  Then the kernel of `Φ ⋙ Ψ` is the direct image of
`W (E') ⊗ K (E, E')` along `(E, E') ↦ E`. -/
theorem HasKernel.comp_fiberProduct
    (hl : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ τ)))
    (hq : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ b)))
    {K : sheafColours (fiberProduct τ τ).deRham} {W : sheafColours (fiberProduct τ b).deRham}
    {Θ : sheafColours (fiberProduct τ b).deRham ⥤ sheafColours (fiberProduct τ b).deRham}
    (hΘ : HasKernel (deRhamMap (fiberProductSnd τ ((fiberProductSnd τ b).comp b)))
      (deRhamMap (fiberProductMap τ b (fiberProductSnd τ b)))
      ((colourPullback (deRhamMap (imagePairs τ b))).obj K) Θ)
    {Φ : sheafColours T.deRham ⥤ sheafColours T.deRham}
    {Ψ : sheafColours T.deRham ⥤ sheafColours S.deRham}
    (hΦ : HasKernel (deRhamMap (fiberProductFst τ τ)) (deRhamMap (fiberProductSnd τ τ)) K Φ)
    (hΨ : HasKernel (deRhamMap (fiberProductFst τ b)) (deRhamMap (fiberProductSnd τ b)) W Ψ) :
    HasKernel (deRhamMap (fiberProductFst τ b)) (deRhamMap (fiberProductSnd τ b)) (Θ.obj W)
      (Φ ⋙ Ψ) := by
  have w {A C C' D : ClassicalPrestack k} {f : A.toBasedCategory ⥤ᵇ C.toBasedCategory}
      {g : C.toBasedCategory ⥤ᵇ D.toBasedCategory} {f' : A.toBasedCategory ⥤ᵇ C'.toBasedCategory}
      {g' : C'.toBasedCategory ⥤ᵇ D.toBasedCategory} (h : f.comp g = f'.comp g') :
      deRhamMap f ≫ deRhamMap g = deRhamMap f' ≫ deRhamMap g' := by
    rw [← deRhamMap_comp', h, deRhamMap_comp']
  obtain ⟨η, hη⟩ := hΘ
  exact HasKernel.comp (p₁ := deRhamMap (imagePairs τ b))
    (p₂ := deRhamMap (fiberProductSnd τ ((fiberProductSnd τ b).comp b)))
    (m := deRhamMap (fiberProductMap τ b (fiberProductSnd τ b)))
    (κ := (β_ _ _).hom ≫ η.app W) hΦ hΨ hl (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_pointsMap_fiberProductSnd τ τ))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_imagePairs τ b) (w rfl))
    (w rfl) (w rfl) (isUniversallyLeftAdjointable_fiberProductMap hq)
    ((Functor.IsUniversalArrowTo.precomp_iff _ _).2 (hη W))

/-- **The values of the convolved kernel.**  At a point `E` of the fibre product over a prestack it
is the pairing of `W` with the values of `K` at the pairs `(E, E')`. -/
theorem HasKernel.nonempty_value_iso
    (hq : IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd τ b)))
    {K : sheafColours (fiberProduct τ τ).deRham}
    {Θ : sheafColours (fiberProduct τ b).deRham ⥤ sheafColours (fiberProduct τ b).deRham}
    (hΘ : HasKernel (deRhamMap (fiberProductSnd τ ((fiberProductSnd τ b).comp b)))
      (deRhamMap (fiberProductMap τ b (fiberProductSnd τ b)))
      ((colourPullback (deRhamMap (imagePairs τ b))).obj K) Θ)
    (E : S'.toBasedCategory ⥤ᵇ (fiberProduct τ b).toBasedCategory)
    {Ψ : sheafColours (fiberProduct τ ((E.comp (fiberProductSnd τ b)).comp b)).deRham ⥤
      sheafColours S'.deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (fiberProductSnd τ ((E.comp (fiberProductSnd τ b)).comp b)))
      ((colourPullback (deRhamMap ((pairOver E).comp (imagePairs τ b)))).obj K) Ψ) :
    Nonempty (Θ ⋙ colourPullback (deRhamMap E) ≅
      colourPullback (deRhamMap (fiberProductMap τ b (E.comp (fiberProductSnd τ b)))) ⋙ Ψ) := by
  exact hΘ.nonempty_iso_pullback hΨ (isUniversallyLeftAdjointable_fiberProductMap hq)
    (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (isPullback_pointsMap_fiberProductMap τ b (fiberProductSnd τ b)).flip
        (leftFibrations_pointsMap_fiberProductSnd τ b)))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_pairOver E)
      ((deRhamMap_comp' _ _).symm.trans (deRhamMap_comp' _ _)))
    ((deRhamMap_comp' _ _).symm.trans (Category.id_comp _).symm)
    (eqToIso (colourPullback_obj_comp (deRhamMap_comp' _ _).symm K))

end Kernels

end SatakeTheory.MainEquivalence

end
