import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Tori.Characters.AdjointAutomorphisms
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.KernelParts
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.TestEndomorphisms

/-!
# Natural automorphisms of the functor of a line bundle at a point

A line bundle on a product `Y × T` gives a functor from sheaves on `Y` to sheaves on `T`.  At the
pushforward of a shifted structure sheaf from an affine scheme, each natural automorphism of its
value at a point of `T` is given by an automorphism of the pushforward.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.hom_ext_of_forall_unitSheaf`: morphisms between sheaves with homology in degree
  zero;
* `SatakeTheory.Tori.hasCentralAutomorphisms_unitSheaf`: automorphisms of the structure sheaf;
* `SatakeTheory.Tori.exists_iso_map_eq_pushforward`: the automorphisms.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityFoundations DerivedGeometry
open DerivedGeometry.Prestack
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory CommDGAlgCat
open LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k]

/-- **Morphisms from a connective sheaf to one without homology in positive degrees** on an affine
are determined by their composites with the morphisms out of the structure sheaf. -/
theorem hom_ext_of_forall_unitSheaf {Z : Prestack k} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {a : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (ha : (dgPoints.algebra Z).app _ a = algebraVertex R)
    (hai : IsStronglyInitial a) {M N : qcohHo.obj (op Z)} (hM : connectiveHo Z M)
    (hN : ∀ c, ∀ n : ℤ, 0 < n → ((valueTuple Z N.as.as a).obj c).toDGModule.HomologyVanishes n)
    {f g : M ⟶ N} (h : ∀ e : Tori.unitSheaf Z ⟶ M, e ≫ f = e ≫ g) : f = g := by
  have := isEquivalence_valueFunctor ha hai
  have hv := (congrArg (fun T : SemifreeTuple k => ∀ c, ∀ n : ℤ, n < 0 →
    (T.obj c).toDGModule.HomologyVanishes n) (valueTuple_eq_pointValue ha M.as.as)).mp (hM a)
  have hw := (congrArg (fun T : SemifreeTuple k => ∀ c, ∀ n : ℤ, 0 < n →
    (T.obj c).toDGModule.HomologyVanishes n) (valueTuple_eq_pointValue ha N.as.as)).mp hN
  refine (valueFunctor ha).map_injective (hom_ext_of_forall_unitShift_comp (hv 0) (hw 0) _ _
    fun σ => ?_)
  let ε : (valueFunctor ha).obj (Tori.unitSheaf Z) ≅
      hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift 0)) :=
    eqToIso (congrArg hoObj (pointValue_structureSheaf ha)) ≪≫ unitShiftZeroIso
  obtain ⟨e, he⟩ := (valueFunctor ha).map_surjective (ε.hom ≫ σ)
  refine (cancel_epi ε.hom).1 ?_
  have key := congrArg (valueFunctor ha).map (h e)
  rw [Functor.map_comp, Functor.map_comp, he] at key
  exact (Category.assoc _ _ _).symm.trans (key.trans (Category.assoc _ _ _))

/-- The automorphisms of the structure sheaf act on all sheaves. -/
theorem hasCentralAutomorphisms_unitSheaf (Y : Prestack k) :
    HasCentralAutomorphisms (Tori.unitSheaf Y) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : (hoToColours hm Y).IsEquivalence := isEquivalence_underlyingToColours _
  let L := (hoToColours hm Y).asEquivalence
  exact (hasCentralAutomorphisms_unit (M := ColoursQCoh hm Y)).of_equivalence L.inverse
    (L.inverse.mapIso (colourUnit hm Y) ≪≫ (L.unitIso.app _).symm)

/-- The structure sheaf has no homology in positive degrees at a point over an algebra. -/
theorem homologyVanishes_structureSheaf {S : Prestack k} {A : CommAlgCat.{u} k}
    {a : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (ha : (dgPoints.algebra S).app _ a = algebraVertex (resolvedObj k A)) (c) {n : ℤ}
    (hn : 0 < n) :
    ((valueTuple S (structureSheaf S) a).obj c).toDGModule.HomologyVanishes n :=
  (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
    ((valueTuple_eq_pointValue ha _).trans (congrArg (oneTuple _) ((congrArg (moduleOf _)
      (pointValue_structureSheaf ha)).trans (moduleOf_moduleObject _))))).mpr
        (fun _ => LanglandsTheory.CrystalPoint.homologyVanishes_unit_resolvedObj _ hn) c

variable [iH : ∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]
  [iP : ∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [iZ : ∀ T : Prestack k, Limits.HasZeroObject (qcohHo.obj (op T))]
  [iA : ∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [iT : ∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  (hψ : ∀ T : Prestack k,
    letI : HasShift (hoFunctor.obj (QCoh T : SSet.{u + 1})) ℤ := iH T
    ∃ ψ : SuspensionIso (QCoh T : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh T : SSet.{u + 1})) (1 : ℤ)),
      ∀ K : Pretriangulated.Triangle (qcohHo.obj (op T)),
        K ∈ (distTriang (qcohHo.obj (op T))) ↔ IsCofiberTriangle ψ K)
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  {S : Prestack k} {A : CommAlgCat.{u} k} {z : S.points _⦋0⦌} (hz : IsStronglyInitial z)
  (hA : S.proj.app _ z =
    (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A))

include hψ hz hA in
/-- **Endomorphisms of the sections of a shifted line bundle** on an affine scheme, as complexes,
are determined by their composites with the morphisms out of the shifted ground field. -/
theorem hom_ext_of_couniversal_point {b : (SheafClasses S)ˣ} (hb : b.val ∈ connectiveClasses S)
    (hb' : (b⁻¹).val ∈ connectiveClasses S) {V : qcohHo.obj (op (point k))} {n : ℤ}
    {v : (sheafPullback (toPoint S) ⋙ tensorClass b.val).obj V ⟶ (Tori.unitSheaf S)⟦n⟧}
    (hv : ∀ N, Function.Bijective fun f : N ⟶ V =>
      (sheafPullback (toPoint S) ⋙ tensorClass b.val).map f ≫ v) {f g : V ⟶ V}
    (h : ∀ σ : (Tori.unitSheaf (point k))⟦n⟧ ⟶ V, σ ≫ f = σ ≫ g) : f = g := by
  have := (nonempty_commShift_tensorClass hψ b).some
  let G := sheafPullback (toPoint S) ⋙ tensorClass b.val
  obtain ⟨w, hw, hwA⟩ := exists_dgPoint_of_isStronglyInitial hz hA
  obtain ⟨o, ho, hoA⟩ := exists_dgPoint_of_isStronglyInitial (S := point k)
    (isStronglyInitial_ofAlgebraFunctor_ground k) rfl
  have hs := bijective_shift_of_couniversal G hv (-n)
  let e : ((Tori.unitSheaf S)⟦n⟧)⟦-n⟧ ≅ Tori.unitSheaf S :=
    (shiftFunctorCompIsoId _ n (-n) (by simp)).app (Tori.unitSheaf S)
  have hV : connectiveHo (point k) (V⟦-n⟧) := connectiveHo_part e hs
    (leftFibrations_dgPointsMap _ S.property) (isAffineMorphism_dgPointsMap_of_isStronglyInitial
      (isEquivalence_toAnimated k) (isPerfectArtinStack_pointPrestack k).1.2.1 (toPoint S)
        (leftFibrations_dgPointsMap _ S.property) ⟨z, hz⟩) hb'
  have hO : IsOrthogonalToConnective ((V⟦-n⟧)⟦(-1 : ℤ)⟧) := fun N hN => by
    have h₁ : Subsingleton (G.obj (N⟦(1 : ℤ)⟧) ⟶ ((Tori.unitSheaf S)⟦n⟧)⟦-n⟧) :=
      (((G.commShiftIso (1 : ℤ)).app N).homCongr e).subsingleton_congr.2
        (subsingleton_hom_of_value hw (fun c m hm => homologyVanishes_shift ⟨(hψ S).choose⟩
          (connectiveHo_tensorClass hb (connectiveHo_pullback (toPoint S) hN)) hm w c)
            fun c m hm => homologyVanishes_structureSheaf hwA c hm)
    have h₂ : Subsingleton (N⟦(1 : ℤ)⟧ ⟶ V⟦-n⟧) := (hs _).1.subsingleton
    have : Subsingleton (N⟦(1 : ℤ)⟧ ⟶ ((V⟦-n⟧)⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) := ((Iso.refl _).homCongr
      ((shiftFunctorCompIsoId _ (-1 : ℤ) 1 (by simp)).app (V⟦-n⟧))).subsingleton_congr.2 h₂
    exact (shiftFunctor _ (1 : ℤ)).map_injective.subsingleton
  have hV' : ∀ c, ∀ m : ℤ, 0 < m →
      ((valueTuple (point k) (V⟦-n⟧).as.as o).obj c).toDGModule.HomologyVanishes m := by
    intro c m hm
    let _ : HasShift (hoFunctor.obj (QCoh (point k) : SSet.{u + 1})) ℤ := iH (point k)
    have key := (homologyVanishes_valueTuple_shift_iff (hψ (point k)).choose (V⟦-n⟧) o (-1)
      (m - 1)).1 fun a => (isOrthogonalToConnective_iff_value ho).1 hO a _ (by omega)
    rw [sub_neg_eq_add, sub_add_cancel] at key
    exact key c
  refine (shiftFunctor _ (-n)).map_injective (hom_ext_of_forall_unitSheaf hoA ho hV hV' fun σ => ?_)
  let ε : ((Tori.unitSheaf (point k))⟦n⟧)⟦-n⟧ ≅ Tori.unitSheaf (point k) :=
    (shiftFunctorCompIsoId _ n (-n) (by simp)).app _
  obtain ⟨τ, hτ⟩ := (shiftFunctor _ (-n)).map_surjective (ε.hom ≫ σ)
  have key := congrArg (shiftFunctor _ (-n)).map (h τ)
  rw [Functor.map_comp, Functor.map_comp, hτ] at key
  exact (cancel_epi ε.hom).1 ((Category.assoc _ _ _).symm.trans (key.trans (Category.assoc _ _ _)))

variable {Y T : Prestack k} (hY : IsPerfectArtinStack Y) {c : (SheafClasses (prod Y T))ˣ}
  (hc : c.val ∈ connectiveClasses _) (hc' : (c⁻¹).val ∈ connectiveClasses _)
  {E : qcohHo.obj (op Y) ⥤ qcohHo.obj (op T)}
  (e : E ⋙ sheafPullback (prod.snd Y T) ⋙ tensorClass c.val ⟶ sheafPullback (prod.fst Y T))
  (he : ∀ M N, Function.Bijective fun φ : N ⟶ E.obj M =>
    (sheafPullback (prod.snd Y T) ⋙ tensorClass c.val).map φ ≫ e.app M)
  {f : S ⟶ Y} {M : qcohHo.obj (op Y)} {n : ℤ}
  (u : (sheafPullback f).obj M ⟶ (Tori.unitSheaf S)⟦n⟧)
  (hu : ∀ N, Function.Bijective fun φ : N ⟶ M => (sheafPullback f).map φ ≫ u)

include hψ hz hA hY hc hc' he hu in
/-- **Natural automorphisms at a point** of the functor of a line bundle are given, at the
pushforward of a shifted structure sheaf, by automorphisms of the pushforward. -/
theorem exists_iso_map_eq_pushforward {x : point k ⟶ T} (hx : SSet.leftFibrations x.hom.left)
    (α : E ⋙ sheafPullback x ≅ E ⋙ sheafPullback x) :
    ∃ w : M ≅ M, (sheafPullback x).map (E.map w.hom) = α.hom.app M := by
  obtain ⟨ε, hε⟩ := exists_natTrans_point hY c e he hx
  obtain ⟨adj⟩ := nonempty_adjunction_of_couniversal ε hε
  let b : (SheafClasses Y)ˣ := Units.map (pullbackClass (prod.lift (𝟙 Y) (toPoint Y ≫ x))) c
  let b' : (SheafClasses S)ˣ := Units.map (pullbackClass f) b
  obtain ⟨κ⟩ := nonempty_tensorClass_comp_sheafPullback_iso f b.val
  have w : sheafPullback (toPoint Y) ⋙ sheafPullback f = sheafPullback (toPoint S) := by
    rw [← sheafPullback_comp, toPoint_ext (f ≫ toPoint Y) (toPoint S)]
  have hv := bijective_map_comp_of_iso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ κ ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso w) _) (ε.app M) (hε M) u hu
  let i : qcohHo.obj (op (point k)) := (Tori.unitSheaf (point k))⟦n⟧
  have : (tensorClass b.val).IsEquivalence := isEquivalence_tensorClass b
  have hi : HasCentralAutomorphisms ((sheafPullback (toPoint Y) ⋙ tensorClass b.val).obj i) :=
    (hasCentralAutomorphisms_unitSheaf Y).of_equivalence
      (shiftFunctor (qcohHo.obj (op Y)) n ⋙ tensorClass b.val) ((tensorClass b.val).mapIso
        (((sheafPullback (toPoint Y)).commShiftIso n).app (Tori.unitSheaf (point k)) ≪≫
          (shiftFunctor (qcohHo.obj (op Y)) n).mapIso
            (eqToIso (sheafPullback_unitSheaf (toPoint Y)))).symm)
  exact hi.exists_iso_map_eq adj α fun f' g' h => hom_ext_of_couniversal_point hψ hz hA (b := b')
    (pullbackClass_mem_connectiveClasses _ (pullbackClass_mem_connectiveClasses _ hc))
      (pullbackClass_mem_connectiveClasses _ (pullbackClass_mem_connectiveClasses _ hc')) hv h

end SatakeTheory.Tori

end
