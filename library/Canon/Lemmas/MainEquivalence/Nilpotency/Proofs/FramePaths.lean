import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FrameColumns

/-!
# Frames on a classifying stack with a given path

The frames at a point of a classifying stack are the points over it in the slice under the trivial
torsor.  A path from the trivial torsor to the point gives a frame from which this is the path.  The
columns of the vectors of a representation at a frame are the standard ones along this path.

## Main results

* `SatakeTheory.MainEquivalence.exists_frame_path`: the frame of a path.
* `SatakeTheory.MainEquivalence.exists_frameColumns_of_path`: the columns.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.Operators MonoidalCategory
  CartesianMonoidalCategory InfinityCat.HomotopyAction DerivedGeometry DerivedGeometry.ComoduleTuple
  DerivedGeometry.PerfectStacks DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors
  InfinityCat.SymmetricMonoidalInfinityCategory HopfAlgebra SatakeTheory.RepValue
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace SatakeTheory.MainEquivalence

section Frame

/-- Cancelling inverse maps. -/
theorem eq_comp_of_inv {C : Type*} [Category* C] {A B D : C} {d : A ⟶ B} {e : B ⟶ A}
    (h : d ≫ e = 𝟙 A) {q : B ⟶ D} {c : A ⟶ D} (hc : IsIso c)
    (h' : e = q ≫ inv c) : c = d ≫ q := by
  rw [← cancel_mono (inv c), IsIso.hom_inv_id, ← h, h', Category.assoc]

variable {k : Type u} [Field k] [CharZero k] {P Z : Prestack k}

/-- **A path from the point under a slice gives a point of the slice.** -/
theorem exists_frame_of_edge {b : Z.points _⦋0⦌}
    {w : (dgPoints (pointSlice Z b) : SSet.{u + 1}) _⦋0⦌} (y : point k ⟶ Z)
    {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
    (f : Edge ((dgPointsMap (pointSlice.toBase Z b)).app _ w) ((dgPointsMap y).app _ z)) :
    ∃ a : point k ⟶ pointSlice Z b, a ≫ pointSlice.toBase Z b = y ∧
      ∃ e : Edge w ((dgPointsMap a).app _ z),
        (dgPointsMap (pointSlice.toBase Z b)).app (op ⦋1⦌) e.edge = f.edge := by
  have := animatedAlgebras.quasicategory k
  have := pointSlice.quasicategory_base Z
  obtain ⟨w', hw', e, he⟩ := LeftClass.exists_edge_from
    (pointSlice.leftFibrations_dgPointsMap Z b) (t := w) rfl f
  have hz' : IsStronglyInitial z.1.1 := by
    have h := (isEquivalence_toAnimated (k := k)).isStronglyInitial_app
      ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point z).2 hz)
    have e : z.1.1 = (toAnimated k).app _ ((dgPoints.algebra (point k)).app _ z) := z.2
    rwa [e]
  have h₁ : (Hom.points (pointSlice.toBase Z b)).app _ w'.1.1 = (Hom.points y).app _ z.1.1 :=
    congrArg (fun v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => v.1.1) hw'
  have h₂ : w'.1.2 = z.1.2 := congrArg (fun v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌ => v.1.2) hw'
  obtain ⟨σ, hσ, hσw⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (pointSlice.leftFibrations_points Z b) (Hom.points y) hz' w'.1.1 h₁
  have hσp : σ ≫ (pointSlice Z b).proj = (point k).proj :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.proj) hσ).trans (Hom.points_proj y))
  let a : point k ⟶ pointSlice Z b := ObjectProperty.homMk (Over.homMk σ hσp)
  have ha : (dgPointsMap a).app _ z = w' := Subtype.ext (Prod.ext hσw h₂.symm)
  exact ⟨a, InducedCategory.hom_ext (Over.OverMorphism.ext hσ), e.ofEq rfl ha.symm, he⟩

/-- Maps between dg points with initial algebras are invertible. -/
theorem isIso_homMk_of_algebra {w v : (dgPoints P : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial ((dgPoints.algebra P).app _ w))
    (hv : IsStronglyInitial ((dgPoints.algebra P).app _ v)) (e : Edge v w) :
    IsIso (HomotopyCategory.homMk e.toTruncated) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_dgPoints P
  exact (isInvertibleEdge_iff_isIso_homMk e).1
    ((leftFibrations_dgPointsAlgebra P).isInvertibleEdge_of_map (e := e.edge)
      ((hv.isInvertibleEdge hw (e.map (dgPoints.algebra P))).nonempty_invStruct.map
        fun I => I.ofEq rfl))

/-- **Frames with a given path to the point under the slice.** -/
theorem exists_frame_path {b : Z.points _⦋0⦌}
    {w : (dgPoints (pointSlice Z b) : SSet.{u + 1}) _⦋0⦌}
    (hw : IsStronglyInitial ((dgPoints.algebra _).app _ w)) (y : point k ⟶ Z)
    {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌} (hz : IsStronglyInitial z)
    {v : (dgPoints Z : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial ((dgPoints.algebra Z).app _ v))
    (c : Edge ((dgPointsMap y).app _ z) v)
    {q : (HomotopyCategory.mk ((dgPointsMap (pointSlice.toBase Z b)).app _ w) :
      ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk v}
    (_ : IsIso q) : ∃ (a : point k ⟶ pointSlice Z b) (d : Edge ((dgPointsMap a).app _ z) w)
      (c' : Edge ((dgPointsMap (a ≫ pointSlice.toBase Z b)).app _ z) v)
      (_ : a ≫ pointSlice.toBase Z b = y), c'.edge = c.edge ∧
      HomotopyCategory.homMk c'.toTruncated =
        HomotopyCategory.homMk (d.map (dgPointsMap (pointSlice.toBase Z b))).toTruncated ≫ q := by
  have := quasicategory_dgPoints Z
  have := quasicategory_dgPoints (pointSlice Z b)
  have hz' : ∀ {Q : Prestack k} (g : point k ⟶ Q),
      IsStronglyInitial ((dgPoints.algebra Q).app _ ((dgPointsMap g).app _ z)) := fun g => by
    have h : (dgPoints.algebra _).app _ ((dgPointsMap g).app _ z) =
        (dgPoints.algebra (point k)).app _ z :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra g) (op ⦋0⦌)) z
    rw [h]
    exact (isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point z).2 hz
  have hc := isIso_homMk_of_algebra hv (hz' y) c
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq (q ≫ inv (HomotopyCategory.homMk c.toTruncated))
  obtain ⟨a, rfl, e, he⟩ := exists_frame_of_edge y hz f
  have hi := isIso_homMk_of_algebra (hz' a) hw e
  let F := mapHomotopyCategory ((truncation 2).map (dgPointsMap (pointSlice.toBase Z b)))
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (E := (dgPoints (pointSlice Z b) : SSet.{u + 1})) (inv (HomotopyCategory.homMk e.toTruncated))
  refine ⟨a, d, c, rfl, rfl, ?_⟩
  have he' : e.map (dgPointsMap (pointSlice.toBase Z b)) = f := Edge.ext he
  have h₁ : HomotopyCategory.homMk (d.map (dgPointsMap (pointSlice.toBase Z b))).toTruncated ≫
      HomotopyCategory.homMk (e.map (dgPointsMap (pointSlice.toBase Z b))).toTruncated = 𝟙 _ := by
    have h := congrArg F.map ((congrArg (· ≫ _) hd).trans (IsIso.inv_hom_id
      (HomotopyCategory.homMk e.toTruncated)))
    exact (F.map_comp _ _).symm.trans (h.trans (F.map_id _))
  exact eq_comp_of_inv h₁ hc ((congrArg (fun e : Edge _ _ => HomotopyCategory.homMk e.toTruncated)
    he').trans hf)

end Frame

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {P Z : Prestack k}
  {E : (qcohMonoidal hm P).total ⟶ (groundModules k).total}
  (hE : IsSymmetricMonoidalFunctor (qcohMonoidal hm P) (groundModules k) E)
  {H : Type u} [CommRing H] [HopfAlgebra k H]
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}
  {G : (sections k H : SSet.{u + 1}) ⟶ (qcohMonoidal hm Z).total}
  (hl : IsSymMonFunctor (proj k H) (qcohMonoidal hm Z).proj (toSections k H ≫ G))
  {hR : s ▷ NFin.{u + 1} ≫ dgPoints.algebra Z ▷ NFin.{u + 1} = resolutionsMap k H ▷ NFin.{u + 1}}
  {Θ : (sections k H : SSet.{u + 1}) ⊗ Δ[1] ⟶ (sections k H : SSet.{u + 1})}
  {F : (sections k H : SSet.{u + 1}) ⟶ (sections k H : SSet.{u + 1})}
  (hF : F = G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hR)
  (h₀ : ι₀ ≫ Θ = F) (h₁ : ι₁ ≫ Θ = 𝟙 _)
  (hinv : ∀ x : (TrivialTorsors.sections k H : SSet.{u + 1}) _⦋0⦌,
    ∃ e : (fibre (sectionsProj k H) ((F ≫ sectionsProj k H).app _ x) : SSet.{u + 1}) _⦋1⦌,
      e.1 = yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ Θ) ∧ IsInvertibleEdge (Edge.mk' e))
  (p : P ⟶ Z) {ν : (sliceOperators hl p).functor ⋙ (ofSymMon hE).functor ≅
    originOperators k H ⋙ complexModules k}

include hF hinv in
/-- **The columns of the vectors at a frame**, for a given path from the frame to the trivial
torsor. -/
theorem exists_frameColumns_of_path {w : (dgPoints P : SSet.{u + 1}) _⦋0⦌}
    (hw : (dgPointsMap p).app _ w = s.app _ (originVertex k H))
    (hι : E ≫ (DerivedGeometry.Mod (algebraVertex (resolvedGround k))).ι =
      coCartesianSectionsEval (moduleFamilyProj k) (dgPoints.algebra P ▷ NFin.{u + 1}) w)
    (hν : ∀ X, ∃ h, (homotopyIndex (groundModules k).proj).map (ν.hom.app X) = eqToHom h)
    (hν' : ∀ X, Arrow.mk (ν.hom.app X) = Arrow.mk (HomotopyCategory.homMk ((MapEdge.component Θ h₀
      h₁ ((toSections k H).app _ (nerveEquiv.symm X))).map (sectionsValue k H)).toTruncated))
    {v : ∀ V : FDComod.{u, u} k H, (groundSheaves hl p).obj (repColour (forgetRep V)) ⟶
      (complexColours hl ⋙ pullbackColourMap hm p).obj (repColour V)}
    (hv : ∀ V, ((valueColours hE).map (v V)).1 ≫ ν.hom.app (repColour V).1 =
      ν.hom.app ((trivialTuples k H).obj (repColour V).1) ≫
        (complexModules k).map (trivialValue (repColour V).1).hom)
    {t : nerve (LocallyTrivialTorsor k H) ⟶ (dgPoints Z : SSet.{u + 1})}
    (ht : t ≫ dgPoints.algebra Z = nerveMap (LocallyTrivialTorsor.forget k H) ≫ resolvedPoints k)
    (γ : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map s) ≅
      torsorClassifyingFunctor k H ⋙ nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t))
    (a : point k ⟶ P) {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (d : Edge ((dgPointsMap a).app _ z) w) {c₀ : Edge ((dgPointsMap (a ≫ p)).app _ z)
        (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H))))}
    {q : (HomotopyCategory.mk ((dgPointsMap p).app _ w) :
      ((truncation 2).obj (dgPoints Z : SSet.{u + 1})).HomotopyCategory) ⟶ HomotopyCategory.mk
        (t.app _ (nerveEquiv.symm ((torsorClassifyingFunctor k H).obj (origin k H))))}
    (hq : q = eqToHom (congrArg HomotopyCategory.mk hw) ≫ γ.hom.app (origin k H))
    (hc₀ : HomotopyCategory.homMk c₀.toTruncated =
      HomotopyCategory.homMk (d.map (dgPointsMap p)).toTruncated ≫ q)
    (V : FDComod.{u, u} k H) {n : ℕ} (b : Module.Basis (Fin n) k V)
    {K : StableHomotopy (isStableCategory_qcoh Z)}
    (i : (toColours hm Z).obj K ≅ (complexColours hl).obj (repColour V)) :
    ∃ τ : nerveModules K.as.as t ≅ torsorColumns (V.coeff b), ∀ j,
      (show columnSections (V.coeff b) (AffineTorsor.trivial k H (origin k H).base) from
        (τ.hom.app _).map ((sheafValueMap K c₀).map ((eqToHom (sheafValue_pullback (a ≫ p)
          K z)).map (sectionValue _ z (pointVector hm i (vectorAt (colourPullbacks hm) a
            ((unitVector (groundSheaves hl p) ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
              (fromGround (V := forgetRep V) (b j))) ≫ v V))))))).1 = fun l =>
        (AffineTorsor.trivialisation k H (origin k H).base).toAlgHom
          (antipode k (V.coeff b l j)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨j₀, hj₀⟩ := exists_vectorSection hm a p
  let y := j₀.hom ≫ unitVector (groundSheaves hl p)
  have : IsIso (unitVector (groundSheaves hl p)) := IsIso.comp_isIso
  have : IsIso y := IsIso.comp_isIso
  obtain ⟨τ, hτ⟩ := exists_vectorColumns hE hl hF h₀ h₁ hinv p hw hι hν hν' hv y ht γ hq V b
  let φ : K ≅ hoObj (sheafVertex hl V) := (toColours hm Z).preimageIso i
  have hφ : (toColours hm Z).map φ.hom = i.hom ≫ 𝟙 _ :=
    (Functor.map_preimage _ _).trans (Category.comp_id _).symm
  refine ⟨Functor.isoWhiskerLeft (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map t))
    ((sheafValues Z).mapIso φ) ≪≫ τ, fun j => ?_⟩
  let u : 𝟙_ _ ⟶ (pullbackColourMap hm p).obj ((complexColours hl).obj (repColour V)) :=
    (unitVector (groundSheaves hl p) ≫ (degreeZeroPoint k k ⋙ groundSheaves hl p).map
      (fromGround (V := forgetRep V) (b j))) ≫ v V
  have hx : (toColours hm P).map (vectorSection hm p j₀ i u ≫ (hoPull p).map φ.hom) = y ≫
      (degreeZeroPoint k k ⋙ groundSheaves hl p).map (fromGround (V := forgetRep V) (b j)) ≫
        v V := by
    refine (map_vectorSection_comp j₀ u hφ).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (j₀.hom ≫ ·) (Eq.trans ?_ (Category.assoc _ _ _))
    have h : (pullbackColourMap hm p).map (𝟙 ((complexColours hl).obj (repColour V))) ≫
        (toColoursPull hm p).inv.app (hoObj (sheafVertex hl V)) = 𝟙 _ :=
      (Category.comp_id _).trans ((pullbackColourMap hm p).map_id _)
    exact (congrArg (u ≫ ·) h).trans (Category.comp_id u)
  have h := sheafValues_map_pullSection (f := a) (g := p) hc₀ (vectorSection hm p j₀ i u) φ.hom
  rw [← hj₀ i u] at h
  refine Eq.trans ?_ (hτ j _ hx)
  exact congrArg (fun m => (show columnSections (V.coeff b) (AffineTorsor.trivial k H
    (origin k H).base) from (τ.hom.app ((torsorClassifyingFunctor k H).obj
      (origin k H))).map m).1) h

end SatakeTheory.MainEquivalence

end
