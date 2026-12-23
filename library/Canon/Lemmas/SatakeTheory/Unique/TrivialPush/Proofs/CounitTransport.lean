import Canon.Lemmas.InfinityCat.RelativeAdjoint.LinearOfMates
import Canon.Lemmas.LanglandsTheory.Sections.SideEdges
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ArrowValues
import Canon.Lemmas.SatakeTheory.Existence.KeptClasses
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.CounitEdges
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.FinalTransport
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PositionCounits
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PulledCounits

/-!
# Transport of final arrows of sheaves

Let a space of points over the factorisation operations lie in another.  Pullback of sheaves along
the inclusion transports final arrows along an operator if, at the points over each of its outputs,
counits at the inputs pull back to tuples of counits and counits at the output to counits.

## Main results

* `SatakeTheory.isStronglyCocartesian_of_pullsCounits`: arrows related by final ones to a strongly
  cocartesian arrow.
* `SatakeTheory.transportsFinal_of_pullsCounits`: the transport of final arrows.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair InfinityCat.Operators DerivedGeometry LanglandsSpectral
  LanglandsStatement
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory (startPart pushHom)
open LanglandsTheory.Sections
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

/-- Equal functors have equal arrows as values. -/
theorem arrow_mk_congr {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (h : F = G)
    {x y : C} (e : x ⟶ y) : Arrow.mk (F.map e) = Arrow.mk (G.map e) := by
  rw [h]

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}

/-- A pulled-back arrow between values of sheaves at a position is read at moved points. -/
theorem arrow_mk_pulledArrow {S : FactorisationOperad.{u + 1}} {i : Fin S.index.card}
    {ρ : FactorisationOperation.{u + 1}} (U : UnderPoints ω' a' ρ)
    (v : ρ ⟶ positionOperation (π := FactorisationOperad.toFinPtd.{u + 1}) (.mk₀ S) i)
    {T₀ V₀ : Prestack k} {s : operationPrestack ω' a' hV' ρ ⟶ T₀} {v₀ : T₀ ⟶ V₀}
    {s' : positionPrestack hV' (.mk₀ S) i ⟶ V₀} (w : movedMap hV' U v ≫ s' = s ≫ v₀)
    {x : sheafColours V₀} {y : sheafColours (positionPrestack hV' (.mk₀ S) i)}
    {θ : (colourPullback s').obj x ⟶ y}
    {d d' : ((truncation 2).obj (sheavesOver ω' a' (.mk₀ S))).HomotopyCategory} {e : d ⟶ d'}
    (h : Arrow.mk θ = Arrow.mk ((positionHo hV' (.mk₀ S) i).map e)) :
    Arrow.mk (pulledArrow w θ).1 =
      Arrow.mk ((readingFunctor (p := moduleFamilyProj k) ((dgFamily hV' U).pointsAt v)
        ((dgFamily hV' U).pointsAt_toOperation v) ((dgFamily hV' U).pointsAt_base v)).map e) :=
  (arrow_mk_map Functor.Fiber.fiberInclusion ((arrow_mk_eqToHom_comp _ _).trans
    (arrow_mk_map (colourPullback (movedMap hV' U v)) h))).trans
      (arrow_mk_congr (readingFunctor_dgFamily hV' U v).symm e)

/-- A simplex over a chain, over an equal chain. -/
theorem exists_section_eq {O : Type*} [Category.{0} O] {π : O ⥤ FinPtd} {B E W : SSet}
    {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin} {n : ℕ}
    {σ σ' : ComposableArrows O n} (h : σ = σ') {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) :
    ∃ (s' : partPoints ω σ' ⟶ E) (hs' : IsCorrespondenceSection ω β p σ' s'),
      (⟨σ, s, hs⟩ : (correspondenceFamily ω β p) _⦋n⦌) = ⟨σ', s', hs'⟩ := by
  subst h
  exact ⟨s, hs, rfl⟩

/-- The homotopy category of the sheaves on spaces over the operations. -/
@[reducible] def PointSheaves (ω : V ⟶ nerve FactorisationOperation.{u + 1})
    (a : V ⟶ animatedAlgebras k) : Type (u + 1) :=
  SheafHo (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))

/-- The operators under them. -/
@[reducible] def PointSheaves.index (ω : V ⟶ nerve FactorisationOperation.{u + 1})
    (a : V ⟶ animatedAlgebras k) : PointSheaves ω a ⥤ FactorisationOperad.{u + 1} :=
  indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k))

/-- Pullback along a map of spaces. -/
@[reducible] def PointSheaves.restrict : PointSheaves ω a ⥤ PointSheaves ω' a' :=
  mapHo (correspondenceFamily.pullback (moduleFamilyProj k) (dgPointsOverMap g ha)
    (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _))

variable [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] [InnerFibration (moduleFamilyProj k)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
  (hq' : IsCoCartesianFibration (sheafFamily.proj ω' a'))

include hq hq'

/-- **Final arrows are counits at the positions** of a tuple. -/
theorem exists_counit_section {S : FactorisationOperad.{u + 1}}
    {x : PointSheaves ω a} {y : PointSheaves ω' a'} {c : (PointSheaves.restrict hω ha).obj x ⟶ y}
    [hc : (PointSheaves.index ω' a').IsHomLift (𝟙 S) c]
    (h : ∀ b, Function.Bijective fun t : b ⟶ x => (PointSheaves.restrict hω ha).map t ≫ c) :
    ∃ (s : partPoints (pullback.fst a' (toAnimated k) ≫ ω') (constantChain (.mk₀ S) 1) ⟶
        moduleFamily k)
      (hs : IsCorrespondenceSection (pullback.fst a' (toAnimated k) ≫ ω')
        (pullback.snd a' (toAnimated k)) (moduleFamilyProj k) (constantChain (.mk₀ S) 1) s)
      (t : partPoints (pullback.fst a (toAnimated k) ≫ ω) (constantChain (.mk₀ S) 0) ⟶
        moduleFamily k)
      (ht : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (constantChain (.mk₀ S) 0) t),
      IsRepresentedBy c ⟨constantChain (.mk₀ S) 1, s, hs⟩ ∧
        x.as.as = (⟨constantChain (.mk₀ S) 0, t, ht⟩ : (operationSheaves ω a) _⦋0⦌) ∧
        ∀ i : Fin S.index.card,
          ∃ θ : (colourPullback (operationPrestackMap hω ha hV hV' (colourIdentity S i))).obj
              ((positionHo hV (.mk₀ S) i).obj
                ((LanglandsSpectral.valueFunctor ht).obj (mkTriple 0 0 0))) ⟶
              (positionHo hV' (.mk₀ S) i).obj
                ((LanglandsSpectral.valueFunctor hs).obj (mkTriple 1 1 1)),
            IsCounit (colourPullback _) θ ∧
              Arrow.mk θ = Arrow.mk ((positionHo hV' (.mk₀ S) i).map (stepClass hs)) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) := hq.1
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a' (toAnimated k) ≫ ω')
    (pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) := hq'.1
  have : Quasicategory (operationSheaves ω a) :=
    quasicategory_of_innerFibration (correspondenceFamily.proj _ _ _)
  have : Quasicategory (operationSheaves ω' a') :=
    quasicategory_of_innerFibration (correspondenceFamily.proj _ _ _)
  obtain ⟨s₁, hs₁, e, he, rfl⟩ := exists_isRepresentedBy (f := 𝟙 S) c
  obtain ⟨s, hs, t, ht, hm, h₁, h₂, h₃⟩ := exists_sideSections
    (isCoCartesianFibration_moduleFamilyProj k) (dgPointsOverMap g ha)
    (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _) (σ₀ := .mk₀ S)
    ⟨.mk₁ (𝟙 S), s₁, hs₁⟩ (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id (𝟙 S)).symm.trans (Category.id_comp _).symm)) x.as.as
    (e.src_eq.symm.trans (congrArg _ he)) fun d η hη b => by
      obtain rfl : y.as.as = d :=
        e.tgt_eq.symm.trans ((congrArg _ (he.trans hη.symm)).trans η.tgt_eq)
      obtain rfl : e = η := Edge.ext (he.trans hη.symm)
      exact h (HomotopyCategory.mk b)
  refine ⟨s, hs, t, ht, ⟨e, he.trans h₁, rfl⟩, h₂, fun i => ?_⟩
  obtain ⟨θ, hθ, hθ'⟩ := exists_isCounit_position hV hV' hω ha (eqToHom hm ≫ stepClass hs) h₃ i
  exact ⟨θ, hθ, hθ'.trans (arrow_mk_map _ (arrow_mk_eqToHom_comp _ _))⟩

/-- **Arrows related by final ones to a strongly cocartesian arrow** are strongly cocartesian. -/
theorem isStronglyCocartesian_of_pullsCounits [Mono g]
    (hO : LiftsAlongOutputs (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)))
    (hO' : LiftsAlongOutputs (pullback.fst a' (toAnimated k) ≫ ω')
      (pullback.snd a' (toAnimated k)))
    (hN : ∀ c (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
      (N : LiftedMaps hV hV' hω ha M), N.PullsCounits)
    {x x₁ : PointSheaves ω a} {y y₁ : PointSheaves ω' a'} {ε : x ⟶ x₁} {δ : y ⟶ y₁}
    {c : (PointSheaves.restrict hω ha).obj x ⟶ y} {c₁ : (PointSheaves.restrict hω ha).obj x₁ ⟶ y₁}
    [(PointSheaves.index ω a).IsHomLift f ε] [(PointSheaves.index ω' a').IsStronglyCocartesian f δ]
    [(PointSheaves.index ω' a').IsHomLift (𝟙 Y) c] [(PointSheaves.index ω' a').IsHomLift (𝟙 Z) c₁]
    (hc : ∀ b, Function.Bijective fun t : b ⟶ x => (PointSheaves.restrict hω ha).map t ≫ c)
    (hc₁ : ∀ b, Function.Bijective fun t : b ⟶ x₁ => (PointSheaves.restrict hω ha).map t ≫ c₁)
    (h : (PointSheaves.restrict hω ha).map ε ≫ c₁ = c ≫ δ) :
    (PointSheaves.index ω a).IsStronglyCocartesian f ε := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) := hq.1
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a' (toAnimated k) ≫ ω')
    (pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) := hq'.1
  have : Quasicategory (operationSheaves ω a) :=
    quasicategory_of_innerFibration (correspondenceFamily.proj _ _ _)
  have : Quasicategory (operationSheaves ω' a') :=
    quasicategory_of_innerFibration (correspondenceFamily.proj _ _ _)
  have hd : (PointSheaves.index ω' a').IsHomLift f (c ≫ δ) := by
    simpa using (inferInstance : (PointSheaves.index ω' a').IsHomLift (𝟙 Y ≫ f) (c ≫ δ))
  obtain ⟨sε, hsε, hε⟩ := exists_isRepresentedBy (f := f) ε
  obtain ⟨sδ, hsδ, hδ⟩ := exists_isRepresentedBy (f := f) δ
  obtain ⟨s₀, hs₀, t₀, ht₀, hs, hx, θ⟩ := exists_counit_section (S := Y) hV hV' hω ha hq hq' hc
  obtain ⟨s₁, hs₁, t₁, ht₁, hs', hx₁, θ'⟩ := exists_counit_section (S := Z) hV hV' hω ha hq hq' hc₁
  obtain ⟨sd, hsd, hd⟩ := exists_isRepresentedBy (f := f) (c ≫ δ)
  have e : ∀ S : FactorisationOperad.{u + 1}, constantChain (.mk₀ S) 1 = .mk₁ (𝟙 S) := fun S =>
    ComposableArrows.ext₁ rfl rfl ((Category.comp_id (𝟙 S)).symm.trans (Category.id_comp _).symm)
  obtain ⟨s₀', hs₀', e₀⟩ := exists_section_eq (e Y) hs₀
  obtain ⟨s₁', hs₁', e₁⟩ := exists_section_eq (e Z) hs₁
  have hFε : IsRepresentedBy ((PointSheaves.restrict hω ha).map ε)
      ⟨.mk₁ f, _, hsε.comp_map (moduleFamilyProj k) (dgPointsOverMap g ha)
        (dgPointsOverMap_operation hω ha) (pullback.lift_snd _ _ _)⟩ := by
    obtain ⟨d, hd, rfl⟩ := hε
    exact ⟨d.map (sheafFamily.pullback g hω ha),
      congrArg ((sheafFamily.pullback g hω ha).app _) hd, rfl⟩
  obtain ⟨tA, htA, hA₂, hA₀, hA₁⟩ := exists_section_of_comp hFε (e₁ ▸ hs') (h ▸ hd)
  obtain ⟨tB, htB, hB₂, hB₀, hB₁⟩ := exists_section_of_comp (e₀ ▸ hs) hδ hd
  have hδe : IsCoCartesianEdge (correspondenceFamily.proj (pullback.fst a' (toAnimated k) ≫ ω')
      (pullback.snd a' (toAnimated k)) (moduleFamilyProj k)) ⟨.mk₁ f, sδ, hsδ⟩ := by
    obtain ⟨d, hd', rfl⟩ := hδ
    exact hd' ▸ SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian
      (q := correspondenceFamily.proj _ _ _) hq' d f (he := ‹_›)
  choose θ hθ hθ₁ using θ
  choose θ' hθ' hθ₁' using θ'
  have hε₁ : (operationSheaves ω a).δ 1 (⟨.mk₁ f, sε, hsε⟩ : (operationSheaves ω a) _⦋1⦌) =
      ⟨constantChain (.mk₀ Y) 0, t₀, ht₀⟩ := by
    obtain ⟨d, hd, -⟩ := hε
    exact (congrArg _ hd.symm).trans (d.src_eq.trans hx)
  have hε₀ : (operationSheaves ω a).δ 0 (⟨.mk₁ f, sε, hsε⟩ : (operationSheaves ω a) _⦋1⦌) =
      ⟨constantChain (.mk₀ Z) 0, t₁, ht₁⟩ := by
    obtain ⟨d, hd, -⟩ := hε
    exact (congrArg _ hd.symm).trans (d.tgt_eq.trans hx₁)
  have key := isCoCartesianEdge_of_isUniversalArrow hm (LanglandsTheory.leftFibrations_dgLift hV) hO
    hsε fun r => by
      obtain ⟨U', U, hU⟩ := exists_underPoints_compatible hV hV' hω ha
        (operationAtOutput (π := FactorisationOperad.toFinPtd.{u + 1}) f r)
      obtain ⟨M, -⟩ := exists_outputMaps hV f (isOperationMap_movedMap hV U
        (toOutputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) f r))
      refine ⟨_, _, dgFamily hV U, ?_, exists_dgFamily_pointsAt_eq hV U⟩
      have hP := hN r _ (LiftedMaps.moved M hU)
      exact isUniversalArrow_of_triangles (dgFamily hV' U') hm (dgPointsOverMap_operation hω ha)
        (pullback.lift_snd _ _ _) (dgFamily hV U)
        (Prestack.dgPointsMap_algebra (operationPrestackMap hω ha hV hV' _))
        (dgFamily_path_comp hV hV' hω ha hU) (LanglandsTheory.leftFibrations_dgLift hV') hO'
        M.strictMono M.mem_range hA₂ (hA₀.trans e₁.symm) hA₁ (hB₂.trans e₀.symm) hB₀ hB₁ hε₁ hε₀ hδe
        (𝟙 _) (toOutputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) f r)
        (Category.id_comp f) rfl
        (fun i => toInputPosition ((M.mem_range (M.input i)).2 ⟨i, rfl⟩)) (fun _ => rfl)
        (fun _ => Category.comp_id f)
        (c := fun i => pulledArrow ((LiftedMaps.moved M hU).toInput_comp i) (θ (M.input i)))
        (c' := pulledArrow (LiftedMaps.moved M hU).toOutput_comp (θ' r))
        (fun i => (CategoryTheory.Functor.congr_obj (readingFunctor_dgFamily hV U
          (toInputPosition ((M.mem_range (M.input i)).2 ⟨i, rfl⟩))) _).symm)
        (CategoryTheory.Functor.congr_obj (readingFunctor_dgFamily hV U
          (toOutputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) f r)) _).symm
        (fun i => arrow_mk_pulledArrow hV' U' _ _ (hθ₁ (M.input i)))
        (arrow_mk_pulledArrow hV' U' _ _ (hθ₁' r)) (hP.input _ fun i => hθ (M.input i))
        (hP.output _ (hθ' r))
  obtain ⟨d, hd, rfl⟩ := hε
  exact IsCoCartesianEdge.isStronglyCocartesian_homMk (hd ▸ key) f (congrArg _ hd)

/-- **Final arrows of sheaves are transported** along operators along which counits pull back to
tuples of counits. -/
theorem transportsFinal_of_pullsCounits [Mono g]
    (hO : LiftsAlongOutputs (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)))
    (hO' : LiftsAlongOutputs (pullback.fst a' (toAnimated k) ≫ ω')
      (pullback.snd a' (toAnimated k)))
    (hN : ∀ c (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c)
      (N : LiftedMaps hV hV' hω ha M), N.PullsCounits)
    (hk : ∀ ⦃r s : FactorisationOperad.{u + 1}⦄ (f : r ⟶ s) x, KeepsAt (PointSheaves.index ω a)
      (PointSheaves.index ω' a') (PointSheaves.restrict hω ha) f x)
    (hfin : ∀ y : PointSheaves ω' a', ∃ x, ∃ c : (PointSheaves.restrict hω ha).obj x ⟶ y,
      IsFinalFrom (PointSheaves.index ω a) (PointSheaves.index ω' a') (PointSheaves.restrict hω ha)
        ((PointSheaves.index ω' a').obj y) c) :
    TransportsFinal (PointSheaves.index ω a) (PointSheaves.index ω' a')
      (PointSheaves.restrict hω ha) f := by
  have hF : PointSheaves.restrict hω ha ⋙ PointSheaves.index ω' a' = PointSheaves.index ω a :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg indexFunctor (correspondenceFamily.pullback_proj _ _ _ _))
  have := quasicategory_dgAlgebra k
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) := hq.1
  have : Quasicategory (operationSheaves ω a) :=
    quasicategory_of_innerFibration (correspondenceFamily.proj _ _ _)
  have hQ : HasLifts (PointSheaves.index ω a) := hasLifts_indexFunctor hq
  refine transportsFinal_of_isStronglyCocartesian hF hk hQ hfin
    fun x x₁ y y₁ ε δ c c₁ hε hδ hc hc₁ h => ?_
  have := hc.isHomLift
  have := hc₁.isHomLift
  exact isStronglyCocartesian_of_pullsCounits hV hV' hω ha hq hq' hO hO' hN
    (hc.bijective hF hk hQ) (hc₁.bijective hF hk hQ) h

end SatakeTheory

end
