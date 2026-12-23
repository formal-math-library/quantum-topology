import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.FibreProductPushforward
import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.PointwisePushforward
import Canon.Lemmas.InfinityCat.CompactAdjoint
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointCompactGenerator
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.SliceProjection

/-!
# Maps with compact unit sheaves

Let `z : L ⟶ K` be a left fibration over the parameters of a family of modules.  If the unit sheaf
on the base change of `z` to each affine left fibration over `K` is compact, then pushforward along
`z` exists, is computed on affine parameters, preserves small colimits and satisfies the projection
formula.  Such maps are kept by base change and composition.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms*, arXiv:0805.0157,
Proposition 3.10.

## Main definitions

* `SatakeTheory.HasCompactUnit`: the unit sheaf on a map to the parameters is compact.
* `SatakeTheory.HasCompactUnits`: so are the unit sheaves on the affine base changes of a map.
* `SatakeTheory.UnitGenerates`: the unit sheaf on affine parameters is a compact generator.

## Main results

* `SatakeTheory.HasCompactUnits.exists_pushforward`: pushforward and its properties.
* `SatakeTheory.HasCompactUnits.comp`: composition.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MarkedPair InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.FamilySheaves
open DerivedGeometry
open scoped Cardinal

noncomputable section

namespace SatakeTheory

/-- Two unit objects are isomorphic. -/
theorem nonempty_iso_of_isUnitObject {C : SymmetricMonoidalInfinityCategory.{u + 1}}
    {e e' : (underlying C.proj : SSet.{u + 1}) _⦋0⦌} (he : C.IsUnitObject e)
    (he' : C.IsUnitObject e') : Nonempty (hoObj e ≅ hoObj e') := by
  obtain ⟨i⟩ := Operators.nonempty_objColour_iso_unit he
  obtain ⟨i'⟩ := Operators.nonempty_objColour_iso_unit he'
  exact ⟨(Operators.underlyingToColours C).preimageIso (i ≪≫ i'.symm)⟩

/-- If the maps out of an object form small sets, so do those out of its images under
equivalences. -/
theorem small_hom_of_isEquivalence {A B : SSet.{u + 1}} {F : A ⟶ B}
    (hF : InfinityCat.IsEquivalence F) {x : A _⦋0⦌} {y : B _⦋0⦌} (i : hoObj (F.app _ x) ≅ hoObj y)
    (hs : ∀ d : A _⦋0⦌, Small.{u} (hoObj x ⟶ hoObj d)) (d : B _⦋0⦌) :
    Small.{u} (hoObj y ⟶ hoObj d) := by
  have := isEquivalence_hoFunctor_map hF
  let F' := (hoFunctor.map F).toFunctor
  obtain ⟨d', hd'⟩ := Truncated.HomotopyCategory.mk_surjective (F'.objPreimage (hoObj d))
  have := hs d'
  have j : F'.obj (hoObj d') ≅ hoObj d :=
    eqToIso (congrArg F'.obj hd') ≪≫ F'.objObjPreimageIso (hoObj d)
  exact @small_map _ (hoObj x ⟶ hoObj d') this ((Iso.homCongr i.symm j.symm).trans
    ((Functor.FullyFaithful.ofFullyFaithful F').homEquiv (X := hoObj x) (Y := hoObj d')).symm)

variable {M S K L U W : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]
  (hp : IsModuleFamily p)

/-- The unit sheaf on `w` is compact and the maps out of it form small sets. -/
def HasCompactUnit (w : L ⟶ S) : Prop :=
  ∀ e, (sheaves hp.family w).IsUnitObject e →
    SSet.IsCardinalCompact.{u} ℵ₀ e ∧
      ∀ d : (underlyingQCat (sheaves hp.family w)).obj _⦋0⦌, Small.{u} (hoObj e ⟶ hoObj d)

/-- Over parameters with a strongly initial vertex the unit sheaf is a compact generator. -/
def UnitGenerates : Prop :=
  ∀ ⦃U : SSet.{u + 1}⦄, Quasicategory U → ∀ (v : U ⟶ S) (c : U _⦋0⦌), IsStronglyInitial c →
    ∀ e, (sheaves hp.family v).IsUnitObject e → IsCompactGenerator.{u} e

variable {hp}

/-- The unit sheaf on `w` is compact as soon as one unit sheaf is. -/
theorem HasCompactUnit.of_unit {w : L ⟶ S} {e}
    (he : (sheaves hp.family w).IsUnitObject e) (hc : SSet.IsCardinalCompact.{u} ℵ₀ e)
    (hs : ∀ d : (underlyingQCat (sheaves hp.family w)).obj _⦋0⦌, Small.{u} (hoObj e ⟶ hoObj d)) :
    HasCompactUnit hp w := by
  intro e' he'
  obtain ⟨j⟩ := nonempty_iso_of_isUnitObject he he'
  have : Quasicategory (underlyingQCat (sheaves hp.family w)).obj :=
    (underlyingQCat (sheaves hp.family w)).property
  refine ⟨isCardinalCompact_of_retract ⟨j.inv, j.hom, j.inv_hom_id⟩ hc, fun d => ?_⟩
  have := hs d
  exact small_map (Iso.homCongr j.symm (Iso.refl (hoObj d)))

/-- **Cocontinuous pushforward to affine parameters.** -/
theorem HasCompactUnit.exists_adjunction (hgen : UnitGenerates hp) [hU : Quasicategory U]
    {v : U ⟶ S} {c : U _⦋0⦌} (hc : IsStronglyInitial c) {f : W ⟶ U}
    (hW : HasCompactUnit hp (f ≫ v)) :
    ∃ G, ∃ _ : InfinityCat.Adjunction (pullbackFunctor hp.family f (rfl : f ≫ v = f ≫ v)) G,
      SSet.PreservesSmallColimits.{u} G.hom := by
  obtain ⟨hUc, hUd⟩ := hp.sheaves_perfect_of_isStronglyInitial v hc
  obtain ⟨e', he'⟩ := Operators.exists_unitObject (sheaves hp.family (f ≫ v))
  obtain ⟨e, he⟩ := Operators.exists_unitObject (sheaves hp.family v)
  obtain ⟨G, ⟨adj⟩⟩ := Operators.exists_adjunction_of_small_hom_unit
    (isSymmetricMonoidalFunctor_pullback hp.family f (rfl : f ≫ v = f ≫ v))
    (hp.isStableCategory_sheaves _) (hp.isStableCategory_sheaves _) hUc hUd
    (hp.preservesSmallColimits_pullbackFunctor f rfl) he' (hW e' he').2
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject
    (isSymmetricMonoidalFunctor_pullback hp.family f (rfl : f ≫ v = f ≫ v)) he he'
  have : Quasicategory (underlyingQCat (sheaves hp.family (f ≫ v))).obj :=
    (underlyingQCat (sheaves hp.family (f ≫ v))).property
  exact ⟨G, adj, InfinityCat.Adjunction.preservesSmallColimits_of_isCompactGenerator.{u, u + 1} adj
    (hp.isStableCategory_sheaves _) (hp.isStableCategory_sheaves _) (hp.isCocomplete_sheaves _)
    (hp.isCocomplete_sheaves _) (hgen hU v c hc e he)
    (isCardinalCompact_of_retract ⟨i.hom, i.inv, i.hom_inv_id⟩ (hW e' he').1)⟩

/-- **Compact unit sheaves are kept by equivalences of sheaves.** -/
theorem HasCompactUnit.of_isEquivalence {v : K ⟶ S} {w : L ⟶ S} {z : L ⟶ K} {h : z ≫ v = w}
    (hz : InfinityCat.IsEquivalence (pullbackFunctor hp.family z h).hom)
    (hv : HasCompactUnit hp v) : HasCompactUnit hp w := by
  obtain ⟨e, he⟩ := Operators.exists_unitObject (sheaves hp.family v)
  obtain ⟨e', he'⟩ := Operators.exists_unitObject (sheaves hp.family w)
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject
    (isSymmetricMonoidalFunctor_pullback hp.family z h) he he'
  obtain ⟨hc, hs⟩ := hv e he
  have : Quasicategory (underlyingQCat (sheaves hp.family w)).obj :=
    (underlyingQCat (sheaves hp.family w)).property
  exact .of_unit he' (isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩
    ((hz.isCardinalCompact_iff _ _).2 hc)) (small_hom_of_isEquivalence hz i hs)

/-- **Pushforward to affine parameters is pointwise** when the unit sheaf is compact. -/
theorem HasCompactUnit.hasPointwisePushforward (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    [hU : Quasicategory U] {v : U ⟶ S} (hv : leftFibrations v) {c : U _⦋0⦌}
    (hc : IsStronglyInitial c) {f : W ⟶ U} (hf : leftFibrations f)
    (hW : HasCompactUnit hp (f ≫ v)) : HasPointwisePushforward p v f := by
  have := hf.innerFibration
  have : Quasicategory W := quasicategory_of_innerFibration f
  obtain ⟨hUc, hUd⟩ := hp.sheaves_perfect_of_isStronglyInitial v hc
  obtain ⟨Gf, adjf, hGf⟩ := hW.exists_adjunction hgen hc
  obtain ⟨e, he⟩ := Operators.exists_unitObject (sheaves hp.family (f ≫ v))
  refine hasPointwisePushforward_of_isStronglyFinal_mapSquare hp.family f adjf fun y => ?_
  obtain ⟨x, hx, hxy⟩ := exists_isStronglyInitial_slice y
  let r := altSlice.forget (SSet.const y : Δ[0] ⟶ U)
  have hr : leftFibrations r := altSlice.leftFibrations_forget _
  have hra : IsAffineMorphism r := IsModuleFamily.isAffineMorphism_slice_slice hS hv hc y
  have := hr.innerFibration
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ U)) := quasicategory_of_innerFibration r
  let b := Limits.pullback.fst f r
  let f' := Limits.pullback.snd f r
  have hsq : IsPullback b f' f r := IsPullback.of_hasPullback f r
  have hb : leftFibrations b := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    hsq.flip hr
  have hba : IsAffineMorphism b := hra.of_isPullback hsq.flip hf
  have hfv : leftFibrations (f ≫ v) := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hf hv
  obtain ⟨hU', hU'd⟩ := hp.sheaves_perfect_of_isStronglyInitial (r ≫ v) hx
  obtain ⟨hPr, -⟩ := hp.hasPointwisePushforward_and_forall_adjoint hv hr hra
  obtain ⟨Gr, adjr, hGrc, hGrcons⟩ := hp.exists_adjunction_affine hv (rfl : r ≫ v = _) hr hra
  obtain ⟨Gb, adjb, hGb, -⟩ := hp.exists_adjunction_affine hfv (square_comp hsq.w v) hb hba
  obtain ⟨e', he'⟩ := Operators.exists_unitObject (sheaves hp.family (f' ≫ r ≫ v))
  obtain ⟨G'', ⟨adj''⟩⟩ := Operators.exists_adjunction_of_small_hom_unit
    (isSymmetricMonoidalFunctor_pullback hp.family f' (rfl : f' ≫ r ≫ v = _))
    (hp.isStableCategory_sheaves _) (hp.isStableCategory_sheaves _) hU' hU'd
    (hp.preservesSmallColimits_pullbackFunctor f' rfl) he'
    (hp.small_hom_unit_of_adjunction adjb (fun e he => (hW e he).2) he')
  refine ⟨_, _, r, b, f', hsq, x, hr, hxy, hx, fun d => ?_⟩
  exact hp.isStronglyFinal_mapSquare_of_square hsq.w adjf hGf adjr hGrc hGrcons adjb adj'' hUc hUd
    (satisfiesProjectionFormula_of_affine hp hfv hb hba (square_comp hsq.w v) adjb) hf hsq.flip
      hPr d

variable (hp) in
/-- The unit sheaf on the base change of `z` to each affine left fibration over `K` is compact. -/
def HasCompactUnits (v : K ⟶ S) (z : L ⟶ K) : Prop :=
  ∀ ⦃U W : SSet.{u + 1}⦄ (g : U ⟶ K) (a : W ⟶ L) (f : W ⟶ U), IsPullback a f z g →
    leftFibrations g → ∀ c : U _⦋0⦌, IsStronglyInitial c → HasCompactUnit hp (f ≫ g ≫ v)

/-- Compact units are kept by base change along left fibrations. -/
theorem HasCompactUnits.of_isPullback {v : K ⟶ S} {z : L ⟶ K} (h : HasCompactUnits hp v z)
    {K' L' : SSet.{u + 1}} {g : K' ⟶ K} {a : L' ⟶ L} {f : L' ⟶ K'} (hsq : IsPullback a f z g)
    (hg : leftFibrations g) : HasCompactUnits hp (g ≫ v) f := fun U W g' a' f' hsq' hg' c hc => by
  have := h (g' ≫ g) (a' ≫ a) f' (hsq'.paste_horiz hsq)
    (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg' hg) c hc
  rwa [Category.assoc g' g v] at this

/-- **Pushforward along maps with compact units** is pointwise, preserves small colimits and
satisfies the projection formula. -/
theorem HasCompactUnits.exists_pushforward (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    [Quasicategory K] {v : K ⟶ S} (hv : leftFibrations v) {z : L ⟶ K} (hz : leftFibrations z)
    (h : HasCompactUnits hp v z) :
    HasPointwisePushforward p v z ∧
      ∃ (G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v))
        (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G),
        SSet.PreservesSmallColimits.{u} G.hom ∧ SatisfiesProjectionFormula
          (isSymmetricMonoidalFunctor_pullback hp.family z (rfl : z ≫ v = z ≫ v)) adj := by
  have key : ∀ c : K _⦋0⦌, ∃ (U L' : SSet.{u + 1}) (g : U ⟶ K) (a : L' ⟶ L) (f : L' ⟶ U)
      (_ : IsPullback a f z g) (x : U _⦋0⦌), leftFibrations g ∧ g.app _ x = c ∧
        IsStronglyInitial x ∧ HasPointwisePushforward p (g ≫ v) f ∧
          ∃ (G' : underlyingQCat (sheaves hp.family (f ≫ g ≫ v)) ⟶
              underlyingQCat (sheaves hp.family (g ≫ v)))
            (adj' : InfinityCat.Adjunction
              (pullbackFunctor hp.family f (rfl : f ≫ g ≫ v = f ≫ g ≫ v)) G'),
            SSet.PreservesSmallColimits.{u} G'.hom ∧ SatisfiesProjectionFormula
              (isSymmetricMonoidalFunctor_pullback hp.family f (rfl : f ≫ g ≫ v = _)) adj' := by
    intro c
    obtain ⟨x, hx, hxc⟩ := exists_isStronglyInitial_slice c
    let g := altSlice.forget (SSet.const c : Δ[0] ⟶ K)
    have hg : leftFibrations g := altSlice.leftFibrations_forget _
    have := hg.innerFibration
    have : Quasicategory (altSlice (SSet.const c : Δ[0] ⟶ K)) := quasicategory_of_innerFibration g
    have hsq : IsPullback (Limits.pullback.fst z g) (Limits.pullback.snd z g) z g :=
      IsPullback.of_hasPullback z g
    have hW := h g _ _ hsq hg x hx
    obtain ⟨G', adj', hG'⟩ := hW.exists_adjunction hgen hx
    obtain ⟨hU, hUd⟩ := hp.sheaves_perfect_of_isStronglyInitial (g ≫ v) hx
    exact ⟨_, _, g, _, _, hsq, x, hg, hxc, hx, hW.hasPointwisePushforward hgen hS
      (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hg hv) hx
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq hz), G', adj', hG',
      hp.satisfiesProjectionFormula_sheaves _ _ hU hUd adj' hG'⟩
  obtain ⟨G, adj, hext, hG⟩ := hp.exists_cocontinuous_pushforward_of_slices fun c => by
    obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hf, G', adj', hG', -⟩ := key c
    exact ⟨U, L', g, a, f, hsq, x, hg, hgx, hx, hf, G', adj', hG'⟩
  refine ⟨hext, G, adj, hG, satisfiesProjectionFormula_of_slices hp hext adj fun c => ?_⟩
  obtain ⟨U, L', g, a, f, hsq, x, hg, hgx, -, -, G', adj', -, hpf⟩ := key c
  exact ⟨U, L', g, a, f, hsq, x, hg, hgx, G', adj', hpf⟩

/-- The unit sheaf is compact on a map whose unit is pulled back from a compact one along a map
with cocontinuous pushforward. -/
theorem HasCompactUnit.of_adjunction {v : K ⟶ S} {w : L ⟶ S} {z : L ⟶ K} {h : z ≫ v = w}
    {G : underlyingQCat (sheaves hp.family w) ⟶ underlyingQCat (sheaves hp.family v)}
    (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z h) G)
    (hG : SSet.PreservesSmallColimits.{u} G.hom) (hv : HasCompactUnit hp v) :
    HasCompactUnit hp w := by
  obtain ⟨e, he⟩ := Operators.exists_unitObject (sheaves hp.family v)
  obtain ⟨e', he'⟩ := Operators.exists_unitObject (sheaves hp.family w)
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject
    (isSymmetricMonoidalFunctor_pullback hp.family z h) he he'
  have : Quasicategory (underlyingQCat (sheaves hp.family w)).obj :=
    (underlyingQCat (sheaves hp.family w)).property
  exact .of_unit he' (isCardinalCompact_of_retract ⟨i.inv, i.hom, i.inv_hom_id⟩
    (adj.isCardinalCompact_app (fun K hK p c _ hc => hG K hK p c hc) (hv e he).1))
    (hp.small_hom_unit_of_adjunction adj (fun e he => (hv e he).2) he')

/-- **Maps with compact units compose.** -/
theorem HasCompactUnits.comp (hgen : UnitGenerates hp)
    (hS : HasColimitsOfShape (Limits.pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    [Quasicategory K] {v : K ⟶ S} (hv : leftFibrations v) {z : L ⟶ K} (hz : leftFibrations z)
    (h : HasCompactUnits hp v z) {N : SSet.{u + 1}} {y : N ⟶ L} (hy : leftFibrations y)
    (h' : HasCompactUnits hp (z ≫ v) y) : HasCompactUnits hp v (y ≫ z) := by
  intro U W g a f hsq hg c hc
  have hLU : IsPullback (Limits.pullback.fst z g) (Limits.pullback.snd z g) z g :=
    IsPullback.of_hasPullback z g
  let b : W ⟶ Limits.pullback z g := hLU.lift (a ≫ y) f (by rw [Category.assoc, hsq.w])
  have hb : b ≫ Limits.pullback.snd z g = f := hLU.lift_snd _ _ _
  have hsq' : IsPullback a b y (Limits.pullback.fst z g) :=
    .of_bot (by rwa [hb]) (hLU.lift_fst _ _ _).symm hLU
  have hfst : leftFibrations (Limits.pullback.fst z g) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hLU.flip hg
  have hv' : leftFibrations (Limits.pullback.fst z g ≫ z ≫ v) :=
    SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hfst
      (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hz hv)
  have := hv'.innerFibration
  have : Quasicategory (Limits.pullback z g) := quasicategory_of_innerFibration
    (Limits.pullback.fst z g ≫ z ≫ v)
  obtain ⟨-, G, adj, hG, -⟩ := (h'.of_isPullback hsq' hfst).exists_pushforward hgen hS hv'
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) hsq' hy)
  have hU := h g _ _ hLU hg c hc
  rw [← square_comp hLU.w v] at hU
  have hW := HasCompactUnit.of_adjunction adj hG hU
  rwa [← hb, Category.assoc, ← square_comp hLU.w v]

end SatakeTheory
