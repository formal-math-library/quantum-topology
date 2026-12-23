import Canon.Lemmas.MainEquivalence.Families.Proofs.ValueSquares
import Canon.Lemmas.MainEquivalence.Families.UniversalRootReadings

/-!
# Universal edges as universal arrows of tuples of values

An edge of a family on correspondences has a universal value at an output.  At points over one
operation where all sections are seen, its class is universal for the inverse image from the points
over the output.

## Main results

* `SatakeTheory.MainEquivalence.isUniversalOver_of_underlying`: arrows from tuples to single objects.
* `SatakeTheory.MainEquivalence.isUniversalOver_rootReading`: edges with universal values.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral LanglandsTheory
  LanglandsTheory.Sections SatakeTheory.CoarseFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open InfinityCat.SegalFibration (mapHo)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Underlying

variable {C D C' D' : SymmetricMonoidalInfinityCategory.{w}} {f : C.total ⟶ C'.total}
  {g : D.total ⟶ D'.total} {T : C.total ⟶ D.total} {T' : C'.total ⟶ D'.total}
  (hf : IsSymmetricMonoidalFunctor C C' f) (hg : IsSymmetricMonoidalFunctor D D' g)
  (hT : IsSymmetricMonoidalFunctor C D T) (hT' : IsSymmetricMonoidalFunctor C' D' T')
  (e : T ≫ g = f ≫ T') [(colourMap hT).IsEquivalence] [(colourMap hT').IsEquivalence]

variable {o : (underlying C.proj : SSet.{w}) ⟶ D.total} (ho : (underlying C.proj).ι ≫ T = o)
  {o' : (underlying C'.proj : SSet.{w}) ⟶ D'.total} (ho' : (underlying C'.proj).ι ≫ T' = o')

include e hT hT' hg ho ho' in
/-- A universal arrow of tuples followed by an arrow of objects that is universal for a symmetric
monoidal functor is universal for an equivalent one. -/
theorem isUniversalOver_of_underlying {n : (underlying C.proj : SSet.{w}) _⦋0⦌}
    {m : (underlying C'.proj : SSet.{w}) _⦋0⦌} {d : Edge m ((underlyingFunctor hf).hom.app _ n)}
    (hd : (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo (N := HomotopyCategory.mk n)
      (HomotopyCategory.homMk d.toTruncated))
    {x : D'.total _⦋0⦌} {θ : Edge x (o'.app _ m)} (hθ : IsCoCartesianEdge D'.proj θ.edge)
    {r : Edge x (o'.app _ ((underlyingFunctor hf).hom.app _ n))}
    (hr : Nonempty (Edge.CompStruct θ (d.map o') r)) {a b : FinPtd.{w}} (hb : b = FinPtd.of.{w} 1)
    {φ : a ⟶ b}
    (hφ : (homotopyIndex D'.proj).IsHomLift φ (edgeClass D' θ))
    {z : ((truncation 2).obj D'.total).HomotopyCategory} (hz : z = HomotopyCategory.mk x)
    {y : ((truncation 2).obj D.total).HomotopyCategory}
    (hy : y = HomotopyCategory.mk (o.app _ n)) {t : z ⟶ (mapHo g).obj y} (ht : t ≍ edgeClass D' r) :
    LanglandsSpectral.IsUniversalOver (homotopyIndex D'.proj) (homotopyIndex D.proj) (mapHo g) φ
      (𝟙 _) t := by
  subst hb hz hy ho ho'
  have w : colourMap hf ⋙ colourMap hT' = colourMap hT ⋙ colourMap hg :=
    colourMap_square _ _ _ _ e.symm
  have h₁ :=
    (Functor.IsUniversalArrowTo.map_equivalence_iff (underlyingToColoursIso hf).symm _).2 hd
  have h₂ := (Functor.IsUniversalArrowTo.map_equivalence_iff (eqToIso w) _).2 h₁
  have key := isUniversalOver_of_isUniversalArrowTo (isOperatorCategory_homotopyIndex D')
    (isOperatorCategory_homotopyIndex D) (ofSymMon hg) (isUniversalArrow_edgeClass D' hθ) hφ h₂
      (𝟙 _) (fun i => ⟨i, rfl⟩)
  refine Eq.mpr (congrArg _ (eq_of_heq (ht.trans (HEq.symm ?_)))) key
  let N := (underlyingToColours C).obj (HomotopyCategory.mk n)
  have h₃ := (congrArg Subtype.val (eqToHom_app w N)).trans (eqToHom_map
    (Functor.Fiber.fiberInclusion (p := homotopyIndex D'.proj) (S := FinPtd.of 1))
      (Functor.congr_obj w N))
  refine (heq_of_eq (congrArg (_ ≫ _ ≫ ·) h₃)).trans ((heq_of_eq (Category.assoc _ _ _).symm).trans
    ((CategoryTheory.comp_eqToHom_heq _ _).trans (heq_of_eq ?_)))
  refine (congrArg (edgeClass D' θ ≫ ·) (congrArg (fun s => ((colourMap hT').map s).1)
    (Category.comp_id ((underlyingToColours C').map (HomotopyCategory.homMk d.toTruncated))))).trans
      ?_
  exact (TwoCells.nonempty_compStruct_iff _ _ _).1 hr

end Underlying

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ (DGAlgebra k : SSet.{u + 1})} {X Y : Prestack k} {ρ τ : Operation π}
  (P : UnderFamily ω β (Prestack.dgPoints.algebra X) ρ)
  (P' : UnderFamily ω β (Prestack.dgPoints.algebra Y) τ) (u : ρ ⟶ τ) (φ : X ⟶ Y)
  (h : _ ◁ nerveMap (Under.map u) ≫ P.path = Prestack.dgPointsMap φ ▷ _ ≫ P'.path)
  (hW : leftFibrations (lift ω β)) {S : RootTuple ρ} {Z : RootTuple τ}
  (f : S ⟶ (RootTuple.along u).obj Z) (hZ : Z.tuple.part = FinPtd.of 1)
  (c : Fin Z.tuple.part.card)

variable {P P'} in
omit [CharZero k] in
include h in
/-- Points over operations under a part are those over the operations under the whole. -/
theorem comp_underPoint (i : Under τ) : Prestack.dgPointsMap φ ≫ underPoint P' i =
    underPoint P ((Under.map u).obj i) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
    (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
  have h₁ : lift (𝟙 X.dgPoints.toSSet) (SSet.const (Y := nerve (Under τ)) (nerveEquiv.symm i)) ≫
      _ ◁ nerveMap (Under.map u) =
        lift (𝟙 _) (SSet.const (nerveEquiv.symm ((Under.map u).obj i))) :=
    (lift_whiskerLeft _ _ _).trans (congrArg (lift (𝟙 _)) ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))))
  have h₂ : lift (𝟙 X.dgPoints.toSSet) (SSet.const (Y := nerve (Under τ)) (nerveEquiv.symm i)) ≫
      Prestack.dgPointsMap φ ▷ _ = Prestack.dgPointsMap φ ≫ lift (𝟙 _) (SSet.const _) :=
    (lift_whiskerRight _ _ _).trans (Eq.trans (congrArg₂ lift ((Category.id_comp _).trans
      (Category.comp_id _).symm) (SSet.comp_const _ _).symm) (comp_lift _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P'.path) h₂.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.path) h₁)))))

variable (Y) in
/-- The values of single sheaves are single sections. -/
theorem underlying_ι_toValues : (underlying (sheafTensor Y).proj).ι ≫ toValues Y =
    constantFamily.ofSections (Prestack.dgPoints.algebra Y) (moduleFamilyProj k) :=
  haveI := quasicategory_dgAlgebra k
  (exists_constantTuples (isCoCartesianFamily_moduleFamilyProj k).1
    (hasPartitionExtensions_moduleFamilyProj k)).choose_spec.2.2.2 _

/-- Inverse images of single sections. -/
theorem ofSections_pullValues :
    constantFamily.ofSections (Prestack.dgPoints.algebra Y) (moduleFamilyProj k) ≫ pullValues φ =
      (underlyingFunctor (isSymmetricMonoidalFunctor_pullback φ)).hom ≫
        constantFamily.ofSections (Prestack.dgPoints.algebra X) (moduleFamilyProj k) := by
  have h := (underlying (sheafTensor Y).proj).ι ≫= toValues_pullValues φ
  refine (congrArg (· ≫ pullValues φ) (underlying_ι_toValues Y).symm).trans (h.trans ?_)
  exact congrArg ((underlyingFunctor (isSymmetricMonoidalFunctor_pullback φ)).hom ≫ ·)
    (underlying_ι_toValues X)

include hW h hZ in
/-- **Universal edges are read as universal arrows.** -/
theorem isUniversalOver_rootReading
    (h₀ : (sectionsFunctor (moduleFamilyProj k)
      (underPoint P (rootOutput (ComposableArrows.mk₁ f) 0 c)) (underPoint_base P _)).IsEquivalence)
    (h₁ : (sectionsFunctor (moduleFamilyProj k) (underPoint P' (rootVertex Z c))
      (underPoint_base P' _)).IsEquivalence)
    {e : (pullback (nerveMap (RootTuple.operator ρ))
      (correspondenceFamily.proj ω β (moduleFamilyProj k))) _⦋1⦌}
    (he : (pullback.fst (nerveMap (RootTuple.operator ρ)) (correspondenceFamily.proj ω β
      (moduleFamilyProj k))).app _ e = ComposableArrows.mk₁ f)
    (hu : IsUniversalEdge ω β (moduleFamilyProj k) ((pullback.snd (nerveMap (RootTuple.operator ρ))
      (correspondenceFamily.proj ω β (moduleFamilyProj k))).app _ e))
    {z : (pullback (nerveMap (RootTuple.operator τ))
      (correspondenceFamily.proj ω β (moduleFamilyProj k))) _⦋0⦌}
    (hz : (pullback.fst (nerveMap (RootTuple.operator τ)) (correspondenceFamily.proj ω β
      (moduleFamilyProj k))).app _ z = ComposableArrows.mk₀ Z)
    (hze : (pullback.snd (nerveMap (RootTuple.operator τ)) (correspondenceFamily.proj ω β
      (moduleFamilyProj k))).app _ z = (correspondenceFamily ω β (moduleFamilyProj k)).δ 0
        ((pullback.snd (nerveMap (RootTuple.operator ρ)) (correspondenceFamily.proj ω β
          (moduleFamilyProj k))).app _ e)) {a b : (valueTensor X).total _⦋0⦌} {r : Edge a b}
    (hr : r.edge = (rootReading (moduleFamilyProj k) P).app _ e)
    {x : ((truncation 2).obj (valueTensor X).total).HomotopyCategory}
    {y : ((truncation 2).obj (valueTensor Y).total).HomotopyCategory}
    (hx : x = HomotopyCategory.mk a)
    (hy : y = HomotopyCategory.mk ((rootReading (moduleFamilyProj k) P').app _ z))
    {t : x ⟶ (mapHo (pullValues φ)).obj y} (ht : t ≍ HomotopyCategory.homMk r.toTruncated) :
    LanglandsSpectral.IsUniversalOver (valuePositions X) (valuePositions Y) (mapHo (pullValues φ))
      ((RootTuple.part ρ).map f) (𝟙 _) t := by
  have := quasicategory_dgAlgebra k
  have hσ := CorrespondenceSimplex.fst_comp (moduleFamilyProj k) e
  have hσ₀ := CorrespondenceSimplex.fst_comp (moduleFamilyProj k) z
  obtain ⟨⟨σ, s, hs⟩, he'⟩ : ∃ x, (pullback.snd (nerveMap (RootTuple.operator ρ))
    (correspondenceFamily.proj ω β (moduleFamilyProj k))).app _ e = x := ⟨_, rfl⟩
  obtain ⟨⟨σ₀, s₀, hs₀⟩, hz'⟩ : ∃ x, (pullback.snd (nerveMap (RootTuple.operator τ))
    (correspondenceFamily.proj ω β (moduleFamilyProj k))).app _ z = x := ⟨_, rfl⟩
  let Q := correspondenceFamily.proj ω β (moduleFamilyProj k)
  let ℓ : pullback (nerveMap (RootTuple.operator τ)) Q ⟶ pullback (nerveMap (RootTuple.operator ρ))
      Q := pullback.lift (pullback.fst _ _ ≫ nerveMap (RootTuple.along u)) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition)
  have hℓ₁ : ℓ ≫ pullback.fst (nerveMap (RootTuple.operator ρ)) _ = _ := pullback.lift_fst _ _ _
  have hℓ₂ : ℓ ≫ pullback.snd (nerveMap (RootTuple.operator ρ)) _ = _ := pullback.lift_snd _ _ _
  have hend : ℓ.app (op ⦋0⦌) z = (pullback (nerveMap (RootTuple.operator ρ))
      (correspondenceFamily.proj ω β (moduleFamilyProj k))).δ 0 e := by
    refine SSet.pullback_simplex_ext ?_ ?_
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hℓ₁ (op ⦋0⦌)) z).trans
        ((congrArg ((nerveMap (RootTuple.along u)).app (op ⦋0⦌)) hz).trans ?_)
      refine Eq.trans ?_ (δ_naturality_apply (pullback.fst _ _) 0 e).symm
      have h₀ : (nerveMap (RootTuple.along u)).app (op ⦋0⦌) (ComposableArrows.mk₀ Z) =
          (nerve (RootTuple ρ)).δ 0 (ComposableArrows.mk₁ f) := ComposableArrows.ext₀ rfl
      exact h₀.trans (congrArg ((nerve (RootTuple ρ)).δ 0) he).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hℓ₂ (op ⦋0⦌)) z).trans
        (hze.trans (δ_naturality_apply (pullback.snd _ _) 0 e).symm)
  rw [he'] at hu hze hσ
  rw [hz'] at hze hσ₀
  rw [he] at hσ
  rw [hz] at hσ₀
  change ComposableArrows.mk₁ f ⋙ RootTuple.operator ρ = σ at hσ
  change ComposableArrows.mk₀ Z ⋙ RootTuple.operator τ = σ₀ at hσ₀
  subst hσ hσ₀
  obtain ⟨n, hn, hn₁⟩ := exists_ofSections_rootReading P' hZ hz hs₀ hz' c
  let f' := isSymmetricMonoidalFunctor_pullback φ
  have hb : b = (constantFamily.ofSections (Prestack.dgPoints.algebra X)
      (moduleFamilyProj k)).app _ ((underlyingFunctor f').hom.app _ n) := by
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (rootReading_square
      (p := moduleFamilyProj k) P u (Prestack.dgPointsMap φ) (Prestack.dgPointsMap_algebra φ) h)
        (op ⦋0⦌)) z
    have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app (ofSections_pullValues φ) (op ⦋0⦌)) n
    refine r.tgt_eq.symm.trans ((congrArg ((valueTensor X).total.δ 0) hr).trans
      ((δ_naturality_apply (rootReading (moduleFamilyProj k) P) 0 e).symm.trans
        ((congrArg ((rootReading (moduleFamilyProj k) P).app (op ⦋0⦌)) hend.symm).trans
          (h₂.trans ((congrArg ((pullValues φ).app (op ⦋0⦌)) hn.symm).trans h₃)))))
  subst hb
  obtain ⟨m, θ, d, hθ, hθ', hd, hd'⟩ := exists_universalFactor_rootReading P hs
    (isCoCartesianFamily_moduleFamilyProj k) hW (Prestack.leftFibrations_dgPointsAlgebra X) he he' c
      (hu _) h₀ (underPoint P' (rootVertex Z c)) (underPoint_base P' _) h₁ (Prestack.dgPointsMap φ)
        (Prestack.dgPointsMap_algebra φ) (comp_underPoint u φ h (rootVertex Z c))
          (LanglandsTheory.sectionsPullback_dgPointsMap φ) f'
          (hn₁.trans (sectionsPullback_endValue hze.symm rfl _ _ _ _ rfl).symm) r hr
  have hφ : (constantFamily.proj (Prestack.dgPoints.algebra X) (moduleFamilyProj k)).app _ θ.edge =
      ComposableArrows.mk₁ ((RootTuple.part ρ).map f) := by
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (correspondenceFamily.span_proj
      (RootTuple.positions ρ) (moduleFamilyProj k) (rootTuplePoints P) (rootTuplePoints_operation P)
        (rootTuplePoints_base P)) (op ⦋1⦌)) e
    refine hθ.trans ((congrArg ((constantFamily.proj _ (moduleFamilyProj k)).app (op ⦋1⦌)) hr).trans
      (h₂.trans ((congrArg ((nerveMap (RootTuple.part ρ)).app (op ⦋1⦌)) he).trans ?_)))
    exact CategoryTheory.nerveMap_app_mk₁ _ f
  exact isUniversalOver_of_underlying f' (isSymmetricMonoidalFunctor_pullValues φ)
    (isSymmetricMonoidalFunctor_toValues Y) (isSymmetricMonoidalFunctor_toValues X)
    (toValues_pullValues φ) (underlying_ι_toValues Y) (underlying_ι_toValues X) hd' hθ' hd hZ
      (isHomLift_homMk _ θ _ hφ) hx
    (hy.trans (congrArg HomotopyCategory.mk hn.symm)) ht

end SatakeTheory.MainEquivalence

end
