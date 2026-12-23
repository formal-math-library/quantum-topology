import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SmoothFibresUniversal
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CrystalRestriction
import Canon.Lemmas.MainEquivalence.Kernels.ReflectedArrows

/-!
# Universal arrows tensored with families, seen on a part

Let `c : O ⟶ T` take its values among the points of `T` with a property `P`, cut out by equations,
and let `K : F ⟶ T` reach the points of `T` smooth locally.  Let `η` be universal to pullback along
`c`, with a target that vanishes off `P`.  If a map `a : F × Z ⟶ Q` has smooth fibres together with
the projection to `F`, over the points with the property, then `η` stays universal on the products
with `Z` after it is tensored with a crystal on `T × Z` that comes from `Q` along `a` over `F × Z`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_fibre`: restriction to the part of `F`.
* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_tensor_of_reached`: tensored arrows.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsSpectral SatakeTheory.OneLabel
open LanglandsTheory.Hecke (pairTransformation)
open LanglandsTheory.Kashiwara (CutOut avoiding)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {T F O Q Z : ClassicalPrestack k}
  {K : F.toBasedCategory ⥤ᵇ T.toBasedCategory}
  (hff : ∀ z z' : F.obj, IsReduced (F.p.obj z') → Nontrivial (F.p.obj z') →
    Function.Bijective (K.map : (z ⟶ z') → (K.obj z ⟶ K.obj z')))
  (hK : ∀ x : T.obj, IsReduced (T.p.obj x) → ∀ p : PrimeSpectrum (T.p.obj x),
    ∃ (y : T.obj) (m : x ⟶ y), (∃ z, Nonempty (K.obj z ⟶ y)) ∧
      (T.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (T.p.map m).hom.toRingHom))
  {P : ObjectProperty T.obj} (hP : ∀ {a b : T.obj}, (a ⟶ b) → P a → P b)
  (hcut : CutOut T {b | P b} (avoiding T {b | P b}))
  {c : O.toBasedCategory ⥤ᵇ T.toBasedCategory} (hc : ∀ o, P (c.obj o))

include hff in
omit [CharZero k] in
/-- The fibre product with the part of `F` is fully faithful over `O` where `K` is. -/
theorem bijective_fiberProductFst_partMap (e e' : (fiberProduct c (partMap K P hP)).obj)
    (h : IsReduced ((fiberProduct c (partMap K P hP)).p.obj e'))
    (h' : Nontrivial ((fiberProduct c (partMap K P hP)).p.obj e')) :
    Function.Bijective ((fiberProductFst c (partMap K P hP)).map : (e ⟶ e') → _) := by
  have he : F.p.obj e'.snd.obj = O.p.obj e'.fst := e'.base_eq
  have h₁ := hff e.snd.obj e'.snd.obj (he ▸ h) (he ▸ h')
  refine bijective_fiberProductFst_map c _ e e'
    ⟨fun f g e => ObjectProperty.hom_ext _ (h₁.1 e), fun f => ?_⟩
  obtain ⟨g, hg⟩ := h₁.2 f
  exact ⟨ObjectProperty.homMk g, hg⟩

include hK hc in
omit [CharZero k] in
/-- The fibre product with the part of `F` reaches the points of `O` smooth locally. -/
theorem exists_fiberProductFst_partMap_hom (o : O.obj) (h : IsReduced (O.p.obj o))
    (p : PrimeSpectrum (O.p.obj o)) : ∃ (y : O.obj) (m : o ⟶ y),
      (∃ e, Nonempty ((fiberProductFst c (partMap K P hP)).obj e ⟶ y)) ∧
        (O.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (O.p.map m).hom.toRingHom) := by
  refine exists_fiberProductFst_hom c _ o (fun q => ?_) p
  have ho : T.p.obj (c.obj o) = O.p.obj o := c.w_obj o
  obtain ⟨y, m, ⟨z, ⟨n⟩⟩, h₁, h₂⟩ := exists_toPart_hom hP hK ⟨c.obj o, hc o⟩ (ho ▸ h) q
  exact ⟨y.obj, m.hom, ⟨z, ⟨n.hom⟩⟩, h₁, h₂⟩

include hff hK hcut hc in
/-- Universal arrows whose targets vanish off a part restrict to the part of `F`. -/
theorem exists_isUniversalArrowTo_fibre {M : sheafColours O.deRham} {W : sheafColours T.deRham}
    (hW : zeroColours (avoiding T {b | P b}) W) {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) :
    ∃ η' : (colourPullback (deRhamMap (fiberProductFst c (partMap K P hP)))).obj M ⟶
        (colourPullback (deRhamMap (fiberProductSnd c (partMap K P hP)))).obj
          ((colourPullback (deRhamMap (partMap K P hP))).obj W),
      (colourPullback (deRhamMap (fiberProductSnd c (partMap K P hP)))).IsUniversalArrowTo η' := by
  have := isEquivalence_colourPullback_of_dmodPullback (isEquivalence_dmodPullback_of_reached _
    (bijective_fiberProductFst_partMap hff hP) (exists_fiberProductFst_partMap_hom hK hP hc))
  obtain ⟨h₁, h₂⟩ := bijective_essSurj_partMap hP hff hK hcut hW
  obtain ⟨e₁⟩ := nonempty_colourPullback_comp_iso (fiberProductFst c (partMap K P hP)) c
  obtain ⟨e₂⟩ := nonempty_colourPullback_iso (pairTransformation c (partMap K P hP))
  obtain ⟨e₃⟩ := nonempty_colourPullback_comp_iso (fiberProductSnd c (partMap K P hP))
    (partMap K P hP)
  exact ⟨_, (Functor.IsUniversalArrowTo.map_iff_of_bijective (e₁ ≪≫ e₂ ≪≫ e₃.symm)
    (fun _ => ⟨Functor.map_injective _, Functor.map_surjective _⟩) h₁ η).2 hη⟩

/-- The two images of a point of a fibre product are isomorphic, with parameters. -/
def fiberProductTransformationTimes {A B C : ClassicalPrestack k}
    (f : A.toBasedCategory ⥤ᵇ C.toBasedCategory) (g : B.toBasedCategory ⥤ᵇ C.toBasedCategory)
    (Z : ClassicalPrestack k) : (timesMap (fiberProductFst f g) Z).comp (timesMap f Z) ⟶
      (timesMap (fiberProductSnd f g) Z).comp (timesMap g Z) :=
  let α : ((prodFst (fiberProduct f g) Z).comp (fiberProductFst f g)).comp f ⟶
      ((prodFst (fiberProduct f g) Z).comp (fiberProductSnd f g)).comp g :=
    { app := fun e => e.fst.iso.hom
      naturality := fun _ _ m => m.fst.w
      isHomLift' := fun e => e.fst.isHomLift }
  SatakeTheory.ModuleFibre.prodLiftMap α (𝟙 (prodSnd (fiberProduct f g) Z))

variable (a : (F.prod Z).toBasedCategory ⥤ᵇ Q.toBasedCategory)
  (ha : HasSmoothFibres (prodLift (prodFst (pulledPart K P hP) Z)
    ((timesMap (pulledPartι K P hP) Z).comp a)))

include hff hK hcut hc ha in
/-- **Tensored arrows**: let `η` be universal to pullback along `c`, and let a family `Θ` come from
a crystal on `Q` over `F × Z`, where the points with the property have smooth fibres.  Then `η`,
pulled back to the products with `Z` and tensored with `Θ`, is universal. -/
theorem exists_isUniversalArrowTo_tensor_of_reached {M : sheafColours O.deRham}
    {W : sheafColours T.deRham} (hW : zeroColours (avoiding T {b | P b}) W)
    {η : M ⟶ (colourPullback (deRhamMap c)).obj W}
    (hη : (colourPullback (deRhamMap c)).IsUniversalArrowTo η) {Θ : sheafColours (T.prod Z).deRham}
    {A : sheafColours Q.deRham} (i : (colourPullback (deRhamMap (timesMap K Z))).obj Θ ≅
      (colourPullback (deRhamMap a)).obj A) :
    ∃ ζ : (colourPullback (deRhamMap (prodFst O Z))).obj M ⊗
        (colourPullback (deRhamMap (timesMap c Z))).obj Θ ⟶
      (colourPullback (deRhamMap (timesMap c Z))).obj
        ((colourPullback (deRhamMap (prodFst T Z))).obj W ⊗ Θ),
      (colourPullback (deRhamMap (timesMap c Z))).IsUniversalArrowTo ζ := by
  let K' := partMap K P hP
  let l := fiberProductFst c K'
  let c' := fiberProductSnd c K'
  let a' := (timesMap (pulledPartι K P hP) Z).comp a
  obtain ⟨η', hη'⟩ := exists_isUniversalArrowTo_fibre hff hK hP hcut hc hW hη
  obtain ⟨ζ', hζ'⟩ := exists_isUniversalArrowTo_tensor ha hη' A
  have := isEquivalence_colourPullback_of_dmodPullback
    (isEquivalence_dmodPullback_timesMap_of_reached _ (bijective_fiberProductFst_partMap hff hP)
      (exists_fiberProductFst_partMap_hom hK hP hc) Z)
  let N := (colourPullback (deRhamMap (prodFst T Z))).obj W ⊗ Θ
  have hN : zeroColours (avoiding (T.prod Z) {b | P b.fst}) N :=
    zeroColours_tensor_left mem_avoiding_of_hom (zeroColours.pullback (prodFst T Z) hP hW) Θ
  obtain ⟨h₁, h₂⟩ := bijective_essSurj_timesMap_partMap hP hff hK hcut hN
  obtain ⟨e₁⟩ := nonempty_colourPullback_comp_iso (timesMap l Z) (timesMap c Z)
  obtain ⟨e₂⟩ := nonempty_colourPullback_iso (fiberProductTransformationTimes c K' Z)
  obtain ⟨e₃⟩ := nonempty_colourPullback_comp_iso (timesMap c' Z) (timesMap K' Z)
  let e := e₁ ≪≫ e₂ ≪≫ e₃.symm
  obtain ⟨f₁⟩ := nonempty_colourPullback_comp_iso (timesMap (pulledPartι K P hP) Z) (timesMap K Z)
  obtain ⟨f₂⟩ := nonempty_colourPullback_comp_iso (timesMap (pulledPartι K P hP) Z) a
  obtain ⟨g, -, -⟩ := exists_colourPullback_square (deRhamMap_timesMap K' Z)
  obtain ⟨g', -, -⟩ := exists_colourPullback_square (deRhamMap_timesMap l Z)
  let j : (colourPullback (deRhamMap (timesMap K' Z))).obj Θ ≅
      (colourPullback (deRhamMap a')).obj A :=
    (f₁.app Θ).symm ≪≫ (colourPullback (deRhamMap (timesMap (pulledPartι K P hP) Z))).mapIso i ≪≫
      f₂.app A
  let iN := ((g.app W).symm ⊗ᵢ j.symm) ≪≫
    Functor.Monoidal.μIso (colourPullback (deRhamMap (timesMap K' Z))) _ _
  let iM := (Functor.Monoidal.μIso (colourPullback (deRhamMap (timesMap l Z))) _ _).symm ≪≫
    (g'.app M ⊗ᵢ (e.app Θ ≪≫ (colourPullback (deRhamMap (timesMap c' Z))).mapIso j))
  let ξ := iM.hom ≫ ζ' ≫ (colourPullback (deRhamMap (timesMap c' Z))).map iN.hom
  have hξ : (colourPullback (deRhamMap (timesMap c' Z))).IsUniversalArrowTo ξ :=
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.postcomp_iff _ _).2 hζ')
  obtain ⟨ζ, hζ⟩ := (colourPullback (deRhamMap (timesMap l Z))).map_surjective (ξ ≫ e.inv.app N)
  refine ⟨ζ, (Functor.IsUniversalArrowTo.map_iff_of_bijective e
    (fun _ => ⟨Functor.map_injective _, Functor.map_surjective _⟩) h₁ ζ).1 ?_⟩
  rw [hζ, Category.assoc, e.inv_hom_id_app]
  exact (Category.comp_id ξ).symm ▸ hξ

end SatakeTheory.MainEquivalence

end
