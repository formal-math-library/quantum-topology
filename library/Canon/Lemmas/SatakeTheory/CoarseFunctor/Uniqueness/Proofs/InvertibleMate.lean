import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TensorValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.MateWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.BaseWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.InvertibleValues
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorGenerators
import Canon.Lemmas.SatakeTheory.Tori.Mates.PairMates
import Canon.Lemmas.SatakeTheory.Tori.Mates.SpreadFamilies
import Canon.Lemmas.SatakeTheory.Tori.Orbit.RepresentationPairs

/-!
# Invertible transformations of universal colours

Let two families of operators be embedded in the sections of colours, which are sheaves on the
spread prestacks of the classifying stack of a reductive group.  A transformation from the universal
colours of one family to those of the images of its modules in the other is invertible at modules
pulled back from those without labels, if it is bijective on arrows out of crystals there.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.2.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_mateAt_of_crystals`
-/

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃ w u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat InfinityCat.Operators DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory.Tori
  SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp mapHo_comp_indexFunctor)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.CoarseFunctor

section

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {hr : IsTensored q r o T} {𝒢 M : Type*} [Category* 𝒢]
  [Category* M] [MonoidalCategory M] {w : 𝒢 ⥤ Word q o T} {κ : 𝒢 ⥤ M}

/-- An arrow on which an object acts by its tensor product. -/
theorem nonempty_arrowIso_tensor {Φ : (r ⋙ q).Fiber o ⥤ M}
    (β : wordAction hr w (𝟭 _) ⋙ Φ ≅ CategoryTheory.Prod.swap _ _ ⋙ Φ.prod κ ⋙ tensor M) {G : 𝒢}
    {V V' U U' : (r ⋙ q).Fiber o} {v : V ⟶ V'} {f : U ⟶ U'}
    (i : Arrow.mk f ≅ Arrow.mk (valueMap hr (𝟙 (w.obj G)) v)) :
    Nonempty (Arrow.mk (Φ.map f) ≅ Arrow.mk (Φ.map v ▷ κ.obj G)) := by
  obtain ⟨j⟩ := nonempty_act_comp_iso β G
  exact ⟨Φ.mapArrow.mapIso i ≪≫ Arrow.isoOfNatIso j (Arrow.mk v)⟩

end

/-- **What is carried from a pair** is the value of its word. -/
theorem nonempty_valueFiber_iso_of_carries {D : Type w} [Category.{0} D] {A N K : SSet.{w}}
    {p : A ⟶ nerve D} {pN : N ⟶ nerve D} {γ : N ⟶ A} [Quasicategory N] (hγ : γ ≫ p = pN) {d o : D}
    {T : ∀ ⦃d : D⦄, (d ⟶ o) → Prop} (hr : IsTensored (indexFunctor p) (mapHo γ) o T) {s t : d ⟶ o}
    (ht : T t) {a : K ⟶ (fibre pN (nerveEquiv.symm d) : SSet.{w})}
    {y b : K ⟶ (fibre pN (nerveEquiv.symm o) : SSet.{w})} (hy : Carries pN t a y)
    (hb : Carries pN s a b) (k : K _⦋0⦌) {x x' : (fibre pN (nerveEquiv.symm o) : SSet.{w}) _⦋0⦌}
    (hx : y.app _ k = x) (hx' : b.app _ k = x') {v : (indexFunctor p).Fiber d}
    (i : (mapHo γ).obj (HomotopyCategory.mk (a.app _ k).1) ≅ Functor.Fiber.fiberInclusion.obj v)
    (hi : (indexFunctor p).IsHomLift (𝟙 d) i.hom) :
    Nonempty ((hoFibre hγ o).obj (HomotopyCategory.mk x') ≅
      hr.valueFiber ((fibreWord s ht).obj v) ((hoFibre hγ o).obj (HomotopyCategory.mk x))) := by
  subst hx hx'
  obtain ⟨π, hπ⟩ := hy.exists_arrow k
  obtain ⟨c, hc⟩ := hb.exists_arrow k
  rw [← (mapHo_comp_indexFunctor p γ).trans (congrArg indexFunctor hγ)] at hπ hc
  let W := (fibreWord s ht).obj v
  let i' : (mapHo γ).obj (HomotopyCategory.mk (a.app _ k).1) ≅ W.obj := i
  have : (indexFunctor p).IsHomLift (𝟙 ((indexFunctor p).obj W.obj)) i'.hom := by
    have e : (indexFunctor p).obj W.obj = d := v.2
    rwa [e]
  let m := (hoFibre hγ o).obj (HomotopyCategory.mk (y.app _ k))
  let n := (hoFibre hγ o).obj (HomotopyCategory.mk (b.app _ k))
  have : (mapHo γ ⋙ indexFunctor p).IsStronglyCocartesian (b := Functor.Fiber.fiberInclusion.obj m)
    W.t π := isStronglyCocartesian_eqToHom_comp hπ v.2
  have : (mapHo γ ⋙ indexFunctor p).IsStronglyCocartesian (b := Functor.Fiber.fiberInclusion.obj n)
    W.s c := isStronglyCocartesian_eqToHom_comp hc v.2
  obtain ⟨-, β, -⟩ := exists_spanIso hr W i' (m := m) π (y := n) c
  exact ⟨β⟩

open LabelledOperator ColourEmbedding ModuleFibre

/-- **A module on which a base colour has acted** is the value of a crystal. -/
theorem exists_crystalValue {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} {B : Prestack k} {E : SSet.{u + 1}}
    {q : E ⟶ nerve PlainOperator.{u + 1}} {col : E ⟶ representationFamily X B}
    (hq : IsCoCartesianFibration q) [Quasicategory (relabelled q)]
    (hcol : col ≫ representationFamily.proj X B = q ≫ nerveMap PlainOperator.colours) {m : ℕ}
    (hten : IsTensored (indexFunctor (relabelledProj (representationFamily.proj X B)))
      (mapHo (moduleColours hcol)) (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
    (ht : ForgetsColours m (toModuleAlone (labelled (baseColour.{u + 1} m) m)))
    {P : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (relabelledProj (representationFamily.proj X B))
        (nerveEquiv.symm (labelled (baseColour m) m))} (hP : IsEquivalence P)
    -- the module
    {y x' : Δ[0] ⟶ (fibre q (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{u + 1})}
    {z : Δ[0] ⟶ (fibre q (nerveEquiv.symm ⟨baseColour m, m + 1⟩) : SSet.{u + 1})}
    (hy : Carries q (x := ⟨baseColour m, m + 1⟩) (y := PlainOperator.moduleObject (m + 1))
      (forgetColours (baseColour m) (m + 1)) z y)
    (hx' : Carries q (x := ⟨baseColour m, m + 1⟩) (y := PlainOperator.moduleObject (m + 1))
      (baseAction m id) z x')
    {x x₁ : (fibre (pullback.snd q (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) _⦋0⦌}
    (hx : SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = y ≫ (fibre _ _).ι)
    (hx₁ : SSet.const x₁ ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι) :
    ∃ N, Nonempty ((hoFibre (moduleColours_comp hcol) _).obj (HomotopyCategory.mk x₁) ≅
      hten.valueFiber (((mapHo P ⋙ fibreToFiber _ _) ⋙ fibreWord (actBase m) ht).obj N)
        ((hoFibre (moduleColours_comp hcol) _).obj (HomotopyCategory.mk x))) := by
  have sq := IsPullback.of_hasPullback q (nerveMap relabel.{u + 1})
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback sq
    (s := nerveEquiv.symm (labelled (baseColour m) m))
    (v := nerveEquiv.symm ⟨baseColour m, m + 1⟩) (ComposableArrows.ext₀ rfl)
  have hz : (z ≫ e.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ = z ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← he, e.inv_hom_id_assoc]
  have h₁ : Carries (pullback.snd q (nerveMap relabel)) (toModuleAlone (labelled (baseColour m) m))
      (z ≫ e.inv) (SSet.const x) := .of_isPullback_of_heq sq hq rfl rfl HEq.rfl hz hx hy
  have h₂ : Carries (pullback.snd q (nerveMap relabel)) (actBase m) (z ≫ e.inv) (SSet.const x₁) :=
    .of_isPullback_of_heq sq hq rfl rfl HEq.rfl hz hx₁ hx'
  have := hP.1
  have := hP.2.1
  have : (mapHo P).IsEquivalence := isEquivalence_hoFunctor_map hP
  let k₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let c := (InfinityCat.fibreMap (moduleColours hcol) (moduleColours_comp hcol) _).app _
    ((z ≫ e.inv).app _ k₀)
  let i := (fibreToFiber (relabelledProj (representationFamily.proj X B)) (nerveEquiv.symm
    (labelled (baseColour m) m))).mapIso ((mapHo P).objObjPreimageIso (HomotopyCategory.mk c)).symm
  exact ⟨_, nonempty_valueFiber_iso_of_carries (moduleColours_comp hcol) hten ht h₁ h₂ k₀
    (SSet.const_app_vertex _ _) (SSet.const_app_vertex _ _)
    (v := (mapHo P ⋙ fibreToFiber _ _).obj ((mapHo P).objPreimage (HomotopyCategory.mk c)))
    (Functor.Fiber.fiberInclusion.mapIso i) i.hom.2⟩

attribute [local instance] quasicategory_fibre

/-- **A map of pulled back families preserves colimits** in a fibre if it did so before. -/
theorem preservesSmallColimits_fibreMap_of_isPullback {A A' B B' S S' : SSet.{w}} {a : A' ⟶ A}
    {p' : A' ⟶ S'} {p : A ⟶ S} {g : S' ⟶ S} (hA : IsPullback a p' p g) {b : B' ⟶ B} {q' : B' ⟶ S'}
    {q : B ⟶ S} (hB : IsPullback b q' q g) {Φ : A ⟶ B} (hΦ : Φ ≫ q = p) {Φ' : A' ⟶ B'}
    (hΦ' : Φ' ≫ q' = p') (w : Φ' ≫ b = a ≫ Φ) {s : S' _⦋0⦌} {v : S _⦋0⦌} (hs : g.app _ s = v)
    [Quasicategory (fibre p' s : SSet.{w})] [Quasicategory (fibre q' s : SSet.{w})]
    (h : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ v)) :
    SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ' hΦ' s) := by
  obtain ⟨i, hi⟩ := exists_fibre_iso_of_isPullback hA hs
  obtain ⟨j, hj⟩ := exists_fibre_iso_of_isPullback hB hs
  have := quasicategory_of_iso i
  have := quasicategory_of_iso j
  have key : i.hom ≫ InfinityCat.fibreMap Φ hΦ v ≫ j.inv = InfinityCat.fibreMap Φ' hΦ' s := by
    rw [← Category.assoc, Iso.comp_inv_eq, ← cancel_mono (fibre _ _).ι, Category.assoc,
      Category.assoc, hj, InfinityCat.fibreMap, InfinityCat.fibreMap, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, reassoc_of% hi, Category.assoc, w]
  have h' := PresentableObj.preservesSmallColimits_comp h
    (isEquivalence_of_isIso j.inv).preservesSmallColimits
  exact key ▸ PresentableObj.preservesSmallColimits_comp
    (isEquivalence_of_isIso i.hom).preservesSmallColimits h'

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hLS : (localSystems X BG).IsPerfectArtinStack)
  {E₁ E₂ : SSet.{u + 1}} {q₁ : E₁ ⟶ nerve PlainOperator.{u + 1}}
  {q₂ : E₂ ⟶ nerve PlainOperator.{u + 1}} {col₁ : E₁ ⟶ representationFamily X BG}
  {col₂ : E₂ ⟶ representationFamily X BG}
  {Y₁ : ColourEmbedding q₁ (representationFamily.proj X BG) col₁}
  {Y₂ : ColourEmbedding q₂ (representationFamily.proj X BG) col₂} {Φ : E₁ ⟶ E₂}
  (hΦ : Φ ≫ q₂ = q₁) {T : relabelled q₁ ⊗ Δ[1] ⟶ newColours (representationFamily.proj X BG)}
  (T₀ : ι₀ ≫ T = Y₁.adjoint) (T₁ : ι₁ ≫ T = relabelledMap Φ hΦ ≫ Y₂.adjoint)
  (hT : T ≫ pullback.snd _ _ = fst _ _ ≫ pullback.snd _ _)
  [InnerFibration (pullback.snd (representationFamily.proj X BG) (nerveMap colours))]

include hGd hη hLS

/-- **A transformation of universal colours is invertible** at modules pulled back from those
without labels if it is bijective on arrows out of crystals there, these modules and their products
with crystals generate, and both sides preserve small colimits. -/
theorem isIso_mateAt_of_crystals (hq₁ : IsCoCartesianFibration q₁)
    (hcol₁ : col₁ ≫ representationFamily.proj X BG = q₁ ≫ nerveMap PlainOperator.colours)
    (hcc₁ : ∀ e, IsCoCartesianEdge q₁ e →
      IsCoCartesianEdge (representationFamily.proj X BG) (col₁.app _ e))
    (hid₁ : ∀ {Z : PlainOperator.{u + 1}} {n : ℕ} (f : Z ⟶ PlainOperator.moduleObject n),
      (∀ a, HeckeActionOperad.Hom.act f a = none) →
      Function.Bijective (HeckeActionOperad.Hom.label f) →
      ∃ F : (fibre q₁ (nerveEquiv.symm Z) : SSet.{u + 1}) ⟶
          fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject n)),
        IsAssociatedFunctor q₁ (nerve.edgeMk f) F ∧ IsEquivalence (lift (colourMap hcol₁ _) F))
    (hc : ∀ e, IsCoCartesianEdge q₁ e → IsCoCartesianEdge q₂ (Φ.app _ e))
    (hk : IsInvertibleTransformation (T ≫ Y₂.kept))
    (h₁ : ∀ {S T : LabelledOperator.{u + 1}} (f : S ⟶ T),
      LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f → Y₁.Keeps f)
    (h₂ : ∀ {S T : LabelledOperator.{u + 1}} (f : S ⟶ T),
      LabelledOperator.proj.IsCartesian (LabelledOperator.proj.map f) f → Y₂.Keeps f)
    {m : ℕ}
    -- crystals without labels generate, and everything keeps colimits
    (hgen : GeneratesUnderColimits (fun K : SSet.{u + 1} => ∀ n, Small.{u} (K.obj n))
      (actionOrbit q₁ (o := PlainOperator.moduleObject 0) (o' := PlainOperator.moduleObject (m + 1))
        (w := ⟨baseColour m, m + 1⟩)
        (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
          (Fin.elim0 : Fin 0 → Fin (m + 1))) (forgetColours (baseColour m) (m + 1))
        (baseAction m id)))
    (hc₁ : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Y₁.adjoint Y₁.isOver.2.1
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))))
    (hc₂ : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Y₂.adjoint Y₂.isOver.2.1
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))))
    (hcΦ : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ
      (nerveEquiv.symm (PlainOperator.moduleObject (m + 1)))))
    {J : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι)
    -- the transformation at modules pulled back from those without labels
    {C : Set ((fibre (pullback.snd q₁ (nerveMap relabel))
      (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : SSet.{u + 1}) _⦋0⦌)}
    (hC : ∀ x, x ∈ C ↔ ∃ (y : Δ[0] ⟶ (fibre q₁
        (nerveEquiv.symm (PlainOperator.moduleObject 0)) : SSet.{u + 1}))
      (x' : Δ[0] ⟶ (fibre q₁
        (nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) : SSet.{u + 1})),
      Carries q₁ (x := PlainOperator.moduleObject 0) (y := PlainOperator.moduleObject (m + 1))
        (relabelModule (⟨FinPtd.of 0, Fin.elim0⟩ : FactorisationOperad.{u + 1})
          (Fin.elim0 : Fin 0 → Fin (m + 1))) y x' ∧
      SSet.const x ≫ (fibre _ _).ι ≫ pullback.fst _ _ = x' ≫ (fibre _ _).ι)
    (h : ∀ x ∈ C, ∀ N : (QCoh (tuplesDeRham X (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective fun f : HomotopyCategory.mk
          ((underlyingPullback (spreadProj X BG (Labels.{u} m)) ≫ J).app _ N) ⟶ _ =>
        f ≫ mateAt hΦ T₀ T₁ hT x) : ∀ x ∈ C, IsIso (mateAt hΦ T₀ T₁ hT x) := by
  have hR := isCoCartesianFibration_representationFamily X BG
  have := Y₁.quasicategory_newColours
  have := Y₁.quasicategory_relabelled
  have hq' : IsCoCartesianFibration (pullback.snd q₁ (nerveMap relabel)) :=
    .of_isPullback (.of_hasPullback _ _) hq₁
  have := hq'.1
  have hten := Y₁.isTensored_keptMap hR (exists_isEquivalence_lift_representations X BG) m
  have hten' := isTensored_moduleColours hq₁ hR hcol₁ hcc₁ hid₁ m
  have ht : ForgetsColours m (toModuleAlone
    (labelled (SatakeTheory.withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) := ⟨_, rfl⟩
  have ht' : ForgetsColours m (toModuleAlone (labelled (baseColour.{u + 1} m) m)) := ⟨_, rfl⟩
  obtain ⟨P, -, hP⟩ := exists_spreadSheaves_of_isPullback
    (IsPullback.of_hasPullback (representationFamily.proj X BG)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
    (x := labelled (SatakeTheory.withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)
    (colours_moduleObject (Fin.elim0 : Fin 0 → _))
  obtain ⟨c, hc'⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X BG) (nerveMap (relabel.{u + 1} ⋙ PlainOperator.colours)))
    (s := nerveEquiv.symm (labelled (baseColour m) m)) (v := nerveEquiv.symm (baseColour m))
    (ComposableArrows.ext₀ rfl)
  have := hR.1
  have hB := isEquivalence_crystalColour X BG m
  have := hB.2.1
  have hP' : (crystalColour X BG m ≫ c.inv) ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      crystalColour X BG m ≫ (fibre _ _).ι := by
    rw [Category.assoc, ← hc', c.inv_hom_id_assoc]
  obtain ⟨J', hJ', hJJ⟩ := exists_fibreHoAt_eq Y₁.keptMap_comp J
  obtain ⟨Ψ, hΨ, ⟨e⟩, ⟨β⟩, ⟨β'⟩⟩ := exists_wordAction_base_iso Y₁ hten ht ht' hP hP' (J := J')
    (by rw [reassoc_of% hJ', hJ])
  let F := hoFibre Y₁.keptMap_comp (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m)
  let F' := hoFibre (moduleColours_comp hcol₁) (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m)
  have hQ (Z : Prestack k) : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours _
  -- values of colours
  have hcart {R : PlainOperator.{u + 1}} (g : R ⟶ LabelledOperator.proj.obj
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) : LabelledOperator.proj.IsCartesian
        (LabelledOperator.proj.map ((labelled ⟨FinPtd.of 0, Fin.elim0⟩ m).restrictMap g))
          ((labelled ⟨FinPtd.of 0, Fin.elim0⟩ m).restrictMap g) :=
    have : LabelledOperator.proj.IsStronglyCartesian g
      ((labelled ⟨FinPtd.of 0, Fin.elim0⟩ m).restrictMap g) := inferInstance
    inferInstanceAs (LabelledOperator.proj.IsCartesian g _)
  have key (V) (x) : ∃ x', Nonempty (Arrow.mk (Ψ.map (F.map (mateAt hΦ T₀ T₁ hT x'))) ≅
      Arrow.mk (Ψ.map (F.map (mateAt hΦ T₀ T₁ hT x)) ▷ V)) := by
    let V₀ := (toSheafColours _).objPreimage V
    let W := ((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj V₀
    obtain ⟨x', hx'⟩ := HomotopyCategory.mk_surjective
      (F'.objPreimage (hten'.valueFiber W (F'.obj (HomotopyCategory.mk x))))
    obtain ⟨α⟩ := nonempty_arrowIso_mateAt hΦ T₀ T₁ hT hR hq₁ hcol₁ hc hk hten hten' ht
      (h₁ _ (hcart _)) (h₁ _ (hcart _)) (h₂ _ (hcart _)) (h₂ _ (hcart _))
      ((mapHo P ⋙ fibreToFiber _ _).obj V₀)
      (eqToIso (congrArg F'.obj hx') ≪≫ F'.objObjPreimageIso _)
    obtain ⟨γ⟩ := nonempty_arrowIso_tensor β α
    exact ⟨x', ⟨γ ≪≫ Arrow.isoOfNatIso
      ((tensoringRight _).mapIso ((toSheafColours _).objObjPreimageIso V)) (Arrow.mk _)⟩⟩
  -- colours, as sheaves
  obtain ⟨E, hE, hE'⟩ := exists_newColours_of_spreadSheaves X BG (fun i : Fin (m + 1) => i)
  obtain rfl : J = E := (cancel_mono (fibre _ _).ι).1 (pullback.hom_ext
    ((Category.assoc _ _ _).trans ((hJ.trans hE'.symm).trans (Category.assoc _ _ _).symm))
      ((Category.assoc _ _ _).trans (((congrArg (J ≫ ·) (fibre_ι_comp _ _)).trans
        (congrArg (E ≫ ·) (fibre_ι_comp _ _)).symm).trans (Category.assoc _ _ _).symm)))
  have := hq₁.1
  have := quasicategory_fibre (pullback.snd (representationFamily.proj X BG) (nerveMap colours))
    (nerveEquiv.symm (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m))
  have := Y₂.quasicategory_relabelled
  have := innerFibration_of_quasicategory_nerve (pullback.snd q₂ (nerveMap relabel))
  have := quasicategory_fibre (pullback.snd q₂ (nerveMap relabel))
    (nerveEquiv.symm (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m))
  have := quasicategory_fibre q₁ (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} (m + 1)))
  have := quasicategory_fibre (pullback.snd q₁ (nerveMap relabel))
    (nerveEquiv.symm (labelled.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m))
  -- the modules
  obtain ⟨ε, hε⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q₁ (nerveMap relabel.{u + 1}))
    (s := nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))
    (v := nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
  have hS := generatesUnderColimits_image (isEquivalence_of_isIso ε.inv) hgen
  have hb : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap (relabelledMap Φ hΦ)
      (relabelledMap_snd hΦ) (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m)) ≫
        InfinityCat.fibreMap Y₂.adjoint Y₂.isOver.2.1 _) :=
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_fibreMap_of_isPullback
      (.of_hasPullback _ _) (.of_hasPullback _ _) hΦ _ (pullback.lift_fst _ _ _)
        (v := nerveEquiv.symm (PlainOperator.moduleObject (m + 1))) (ComposableArrows.ext₀ rfl)
          hcΦ) hc₂
  let p := spreadProj X BG (Labels.{u} m)
  let δ : sheafPullback p ⋙ toSheafColours _ ≅
      toSheafColours _ ⋙ LanglandsSpectral.colourPullback p :=
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _)).symm
  let e' : mapHo J ⋙ F ⋙ Ψ ≅ toSheafColours (spreadPrestack X BG (Labels.{u} m)) :=
    eqToIso (congrArg (· ⋙ Ψ) hJJ.symm) ≪≫ e
  refine fun x hx => isIso_of_colourValues hη hGd hLS hE e'
    (T := fibreTransformation T hT _) (ι₀_fibreTransformation hT _ Y₁.isOver.2.1 T₀)
    (ι₁_fibreTransformation_comp hT _ (relabelledMap_snd hΦ) Y₂.isOver.2.1 T₁) hc₁ hb
    (I := {x // x ∈ C}) (t := fun x => mateAt hΦ T₀ T₁ hT x.1) (fun V x => key V x.1) hS ?_
    (fun x => ?_) ⟨x, hx⟩
  · rintro _ ⟨g, ⟨a, y, z, hy, hφ, hα⟩, rfl⟩
    have hε' : ε.inv ≫ (fibre _ _).ι ≫ pullback.fst _ _ = (fibre _ _).ι := by
      rw [← hε, ε.inv_hom_id_assoc]
    have hv {K : SSet.{u + 1}} (v) : (SSet.const (ε.inv.app _ v) : K ⟶ _) ≫ (fibre _ _).ι ≫
        pullback.fst _ _ = SSet.const v ≫ (fibre _ _).ι := by
      rw [← const_comp, Category.assoc, hε']
    let t₀ : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hy₀ := (hv (y.app _ t₀)).trans (congrArg (· ≫ (fibre _ _).ι) ((const_comp t₀ y).symm.trans
      ((congrArg (· ≫ y) (stdSimplex.ext₀ : _ = 𝟙 Δ[0])).trans (Category.id_comp _))))
    obtain ⟨N, ⟨i⟩⟩ := exists_crystalValue hq₁ hcol₁ hten' ht'
      (hB.comp (isEquivalence_of_isIso c.inv)) hφ hα hy₀ (hv g)
    obtain ⟨α⟩ := nonempty_arrowIso_mateAt hΦ T₀ T₁ hT hR hq₁ hcol₁ hc hk hten hten' ht'
      (h₁ _ (hcart _)) (h₁ _ (hcart _)) (h₂ _ (hcart _)) (h₂ _ (hcart _)) _ i
    obtain ⟨γ⟩ := nonempty_arrowIso_tensor β' α
    exact ⟨_, ⟨_, (hC _).2 ⟨a, y, hy, hy₀⟩⟩,
      ⟨γ ≪≫ Arrow.isoOfNatIso ((tensoringRight _).mapIso (δ.app N)) (Arrow.mk _)⟩⟩
  · let Q : qcohHo.obj (op (tuplesDeRham X (Labels.{u} m))) ⥤ _ := mapHo (underlyingPullback p ≫ J)
    let α : Q ⋙ F ⋙ Ψ ≅ toSheafColours _ ⋙ LanglandsSpectral.colourPullback p :=
      eqToIso (congrArg (· ⋙ F ⋙ Ψ) (mapHo_comp _ J)) ≪≫
        Functor.isoWhiskerLeft (sheafPullback p) e' ≪≫ δ
    refine (isColocal_map_iff α).2 fun b => ?_
    obtain ⟨N, rfl⟩ := HomotopyCategory.mk_surjective b
    exact h _ x.2 N

end SatakeTheory.CoarseFunctor
