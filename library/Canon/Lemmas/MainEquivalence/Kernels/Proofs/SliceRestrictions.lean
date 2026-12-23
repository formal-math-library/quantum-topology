import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SliceValues

/-!
# Restrictions of crystals to points, and cones under slices

The restriction of an inverse image of a crystal to a point is the restriction of the crystal to the
image.  So crystals with the same inverse image on `Y` have the same restrictions at a point `v` and
at a cone under its slice.  The algebra of `v` may be singular.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_hoPull_pointFunctor_iso`: restrictions of inverse images.
* `SatakeTheory.MainEquivalence.IsSliceCone.nonempty_restriction_iso`: restrictions to cones.
* `SatakeTheory.MainEquivalence.IsSliceCone.exists_root_restriction`: the same for square roots.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral DerivedGeometry Opposite AlgebraicGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack (dmodPullback deRhamMap elementsProj pointFunctor)
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open SatakeTheory.CoarseFunctor (hoPull)
open SatakeTheory.CoarseFunctor.Frame

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {Y V W : ClassicalPrestack k}

section Points

variable {S : Over (Spec (CommRingCat.of k))}

/-- Restrictions to two points with a map between them. -/
theorem nonempty_pointFunctor_iso {b b' : W.obj} (g : b ⟶ b')
    (ε : (algSpec (CommRingCat.of k)).obj (op (W.p.obj b)) ⟶ S)
    (ε' : (algSpec (CommRingCat.of k)).obj (op (W.p.obj b')) ⟶ S) [IsIso ε] [IsIso ε']
    (hε : (algSpec (CommRingCat.of k)).map (W.p.map g).op ≫ ε = ε') :
    Nonempty (hoPull (deRhamMap (pointFunctor W ε)) ≅ hoPull (deRhamMap (pointFunctor W ε'))) := by
  have h := areNaturallyEquivalent_pointFunctor g ε ε' (𝟙 S) ((Category.comp_id _).trans hε.symm)
  have h₀ : underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap (𝟙 S)) = 𝟙 _ :=
    (congrArg underlyingPullback (ReductionPoint.schemeDeRhamPrestackMap_id S)).trans
      (Prestack.underlyingPullback_id _)
  exact StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W.deRham)
    (hD := isStableCategory_qcoh _)
    (((congrArg (underlyingPullback (deRhamMap (pointFunctor W ε)) ≫ ·) h₀).trans
      (Category.comp_id _)) ▸ h)

/-- **Restrictions of inverse images** to a point `a'` are restrictions to the image of a point `a`
with a map to `a'`. -/
theorem nonempty_hoPull_pointFunctor_iso (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory) {a a' : V.obj}
    (n : a ⟶ a') (ε : (algSpec (CommRingCat.of k)).obj (op (V.p.obj a')) ⟶ S)
    (ε' : (algSpec (CommRingCat.of k)).obj (op (W.p.obj (F.obj a))) ⟶ S) [IsIso ε] [IsIso ε']
    (hε : (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj a) ≫ V.p.map n).op ≫ ε' = ε) :
    Nonempty (hoPull (deRhamMap F) ⋙ hoPull (deRhamMap (pointFunctor V ε)) ≅
      hoPull (deRhamMap (pointFunctor W ε'))) := by
  let ε₁ : (algSpec (CommRingCat.of k)).obj (op (W.p.obj (F.obj a'))) ⟶ S :=
    (algSpec (CommRingCat.of k)).map (eqToHom (F.w_obj a').symm).op ≫ ε
  have : IsIso ε₁ := inferInstance
  have h : W.p.map (F.map n) = (eqToHom (F.w_obj a) ≫ V.p.map n) ≫ eqToHom (F.w_obj a').symm :=
    (Functor.congr_hom F.w n).trans (Category.assoc _ _ _).symm
  have i := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh W.deRham)
    (hD := isStableCategory_qcoh _) (areNaturallyEquivalent_pointFunctor_comp F (a := a') ε ε₁ (by
      rw [← Functor.map_comp_assoc, ← op_comp]
      simp))
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh V.deRham)] at i
  obtain ⟨j⟩ := nonempty_pointFunctor_iso (F.map n) ε' ε₁ (by
    rw [h, op_comp, Functor.map_comp, Category.assoc, hε])
  exact ⟨i.some ≪≫ j.symm⟩

end Points

variable {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory} {v : V.obj}
  (hff : ∀ z z' : Y.obj, Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hG : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
    ∃ (y : V.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))

include hff hG

/-- **Restrictions to cones**: crystals on `V` and `W` with the same inverse image on `Y` have the
same restrictions to a point of `V` and to a cone under its slice. -/
theorem IsSliceCone.nonempty_restriction_iso {R : Y.toBasedCategory ⥤ᵇ W.toBasedCategory}
    {c : W.obj} {e : V.p.obj v ⟶ W.p.obj c} [IsIso e]
    {m : ∀ a : (sliceTotal G v).obj, c ⟶ R.obj a.1} (h : IsSliceCone G R v c e m)
    {𝒟 : Type*} [Category* 𝒟]
    {Θ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh V.deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh W.deRham)}
    (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback G) ≅
      Ξ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback R))
    {S : Over (Spec (CommRingCat.of k))}
    (ε : (algSpec (CommRingCat.of k)).obj (op (V.p.obj v)) ⟶ S)
    (ε' : (algSpec (CommRingCat.of k)).obj (op (W.p.obj c)) ⟶ S) [IsIso ε] [IsIso ε']
    (hε : (algSpec (CommRingCat.of k)).map e.op ≫ ε = ε') :
    Nonempty (Θ ⋙ hoPull (deRhamMap (pointFunctor V ε)) ≅
      Ξ ⋙ hoPull (deRhamMap (pointFunctor W ε'))) := by
  obtain ⟨j⟩ := h.nonempty_slice_iso hff hG i
  let T := sliceVertex v c e
  let s := elementsProj V (coyoneda.obj (op v))
  let x : (sliceBase v).obj := (⟨v, 𝟙 v⟩ : (coyoneda.obj (op v)).Elements)
  let g : c ⟶ T.obj x := pointLiftHom c ⟨_, inv e ≫ V.p.map (𝟙 v)⟩
  have hg : e ≫ W.p.map g = eqToHom (T.w_obj x).symm :=
    (congrArg (e ≫ ·) (map_pointLiftHom c _)).trans (by
      simp only [V.p.map_id, Category.comp_id, IsIso.hom_inv_id_assoc]
      rfl)
  let ε₀ : (algSpec (CommRingCat.of k)).obj (op ((sliceBase v).p.obj x)) ⟶ S := ε
  have hε₀ : IsIso ε₀ := ‹IsIso ε›
  let ε₁ : (algSpec (CommRingCat.of k)).obj (op (W.p.obj (T.obj x))) ⟶ S :=
    (algSpec (CommRingCat.of k)).map (eqToHom (T.w_obj x).symm).op ≫ ε₀
  have : IsIso ε₁ := inferInstance
  let ε₂ : (algSpec (CommRingCat.of k)).obj (op (V.p.obj (s.obj x))) ⟶ S := ε
  have : IsIso ε₂ := ‹IsIso ε›
  obtain ⟨a⟩ := nonempty_hoPull_pointFunctor_iso s (𝟙 x) ε₀ ε₂ (by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (congrArg (· ≫ ε) ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp ε))
  obtain ⟨b⟩ := nonempty_hoPull_pointFunctor_iso T (𝟙 x) ε₀ ε₁ (by
    rw [← Functor.map_comp_assoc, ← op_comp]
    simp)
  obtain ⟨d⟩ := nonempty_pointFunctor_iso g ε' ε₁ (by
    rw [← hε, ← Functor.map_comp_assoc, ← op_comp]
    exact congrArg (fun f => (algSpec (CommRingCat.of k)).map (Quiver.Hom.op f) ≫ ε) hg)
  exact ⟨Functor.isoWhiskerLeft Θ a.symm ≪≫ Functor.isoWhiskerRight j
    (hoPull (deRhamMap (pointFunctor (sliceBase v) ε₀))) ≪≫
      Functor.isoWhiskerLeft Ξ (b ≪≫ d.symm)⟩

/-- **The restrictions to a cone under the bundles of roots**, at some root of it. -/
theorem IsSliceCone.exists_root_restriction {Z : ClassicalPrestack k} {L : StackLine Z}
    {R : Y.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory} {𝒟 : Type*} [Category* 𝒟]
    {Θ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh V.deRham)}
    {Ξ : 𝒟 ⥤ StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (i : Θ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback G) ≅
      Ξ ⋙ StableHomotopy.map _ (isStableCategory_qcoh Y.deRham) (dmodPullback R))
    [IsReduced (V.p.obj v)] {z : Z.obj} {e : V.p.obj v ⟶ Z.p.obj z}
    {t : ∀ a : (sliceTotal G v).obj, z ⟶ (squareRootGerbeProj L).obj (R.obj a.1)}
    (ht : IsSliceCone G (R.comp (squareRootGerbeProj L)) v z e t) (he : IsIso e) :
    ∃ (P : (squareRootGerbe L).obj) (j : z ⟶ (squareRootGerbeProj L).obj P), IsIso j ∧
      ∀ (S : Over (Spec (CommRingCat.of k)))
        (ε : (algSpec (CommRingCat.of k)).obj (op (V.p.obj v)) ⟶ S)
        (ε' : (algSpec (CommRingCat.of k)).obj (op ((squareRootGerbe L).p.obj P)) ⟶ S)
        [IsIso ε] [IsIso ε'], (algSpec (CommRingCat.of k)).map (e ≫ Z.p.map j).op ≫ ε = ε' →
          Nonempty (Θ ⋙ hoPull (deRhamMap (pointFunctor V ε)) ≅
            Ξ ⋙ hoPull (deRhamMap (pointFunctor (squareRootGerbe L) ε'))) := by
  obtain ⟨P, j, hj, m, hm, -⟩ := IsSliceCone.exists_root hG hff ht
  have hj' : IsIso (Z.p.map j) := inferInstance
  have he' : @IsIso _ _ (V.p.obj v) ((squareRootGerbe L).p.obj P) (e ≫ Z.p.map j) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ he hj'
  exact ⟨P, j, hj, fun S ε ε' _ _ hε => hm.nonempty_restriction_iso hff hG i ε ε' hε⟩

end SatakeTheory.MainEquivalence

end
