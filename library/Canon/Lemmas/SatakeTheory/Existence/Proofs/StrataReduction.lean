import Canon.InfinityCat.Conservative
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.SatakeTheory.Existence.ConservativeFunctors
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ColourPullback
import Canon.Lemmas.SatakeTheory.Existence.StratumCriterion

/-!
# Detection on strata from crystals at the colours

A family of sheaves on the chains is detected on strata when maps of crystals on the chains over
each colour are invertible as soon as their pullbacks to the chains over restrictions to strata are.

## Main definitions and results

* `SatakeTheory.LocalHecke.exists_tupleCrystals`: sheaves over a tuple are families of crystals.
* `SatakeTheory.LocalHecke.isDetectedOnStrata_of_crystals`: the reduction.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke InfinityCat.MarkedPair
open DerivedGeometry.ClassicalPrestack (fiberInclusion_comp_eq dmodPullback)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The crystals on the chains over the colours of a tuple. -/
abbrev TupleCrystals (Y : FactorisationOperad.{u + 1}) : SSet.{u + 1} :=
  ∏ᶜ fun r : Fin Y.index.card =>
    (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1})

/-- **Sections over a tuple are families of crystals** on the chains over its colours. -/
theorem exists_tupleCrystals (Y : FactorisationOperad.{u + 1}) :
    ∃ G : TupleCrystals hL Y ⟶ vertexSections (localOperations k H X) (localAlgebras k H X)
        (moduleFamilyProj k) (ComposableArrows.mk₀ Y),
      IsEquivalence G ∧ ∀ r, G ≫ valueAt _ _ _ _ r = Pi.π _ r ≫ crystalSections hL Y r := by
  have := quasicategory_moduleBase k
  have := fun r => Prestack.quasicategory_qcoh (localFibre hL (colourIdentity Y r)).deRham
  obtain ⟨G, hG⟩ := exists_hom_vertexSections (ω := localOperations k H X)
    (β := localAlgebras k H X) (p := moduleFamilyProj k) (σ₀ := ComposableArrows.mk₀ Y)
    (L := TupleCrystals hL Y) fun r => Pi.π _ r ≫ crystalSections hL Y r
  have hπ : IsEquivalence (Pi.lift (Pi.π fun r : Fin Y.index.card =>
      (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}))) := by
    rw [show Pi.lift (Pi.π _) = 𝟙 (TupleCrystals hL Y) from Pi.hom_ext _ _ fun r => by simp]
    exact isEquivalence_of_isIso _
  exact ⟨G, isEquivalence_of_valueAt (innerFibration_moduleFamilyProj k) hπ
    (isEquivalence_crystalSections hL Y) hG, hG⟩

/-- **Detection on strata** from maps of crystals on the chains over each colour, for the sheaves of
any class that is kept by transport. -/
theorem isDetectedOnStrata_of_crystals {P : Set ((localHeckeSheaves k H X) _⦋0⦌)}
    (hP : IsClosedUnderEquivalences P)
    (hPk : ∀ e, IsUniversalLocalEdge k H X e → (localHeckeSheaves k H X).δ 1 e ∈ P →
      (localHeckeSheaves k H X).δ 0 e ∈ P)
    (hA : IsCoCartesianFibration ((InfinityCat.fullSubcomplex _ P).ι ≫
      sheafFamily.proj (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    (hO : ∀ {Y W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} (_ : IsStratumMap f)
      (s : Fin W.index.card) (R : CommAlgCat.{u} k), IsReduced R → (Functor.Fiber.inducedFunctor
        (fiberInclusion_comp_eq (localTransport hL (toOutputIdentity s f)) R)).IsEquivalence)
    (hD : ∀ (Y : FactorisationOperad.{u + 1}) (r : Fin Y.index.card)
      {M N : (Prestack.QCoh (localFibre hL (colourIdentity Y r)).deRham : SSet.{u + 1}) _⦋0⦌}
      (e : Edge M N), (∀ {W : FactorisationOperad.{u + 1}} {f : Y ⟶ W} (_ : IsStratumMap f)
        {s : Fin W.index.card} (h : positionMap FactorisationOperad.toFinPtd f r = some s),
          IsInvertibleEdge (e.map (dmodPullback (localTransport hL (toInputIdentity h))))) →
        IsInvertibleEdge e) :
    IsDetectedOnStrata ((InfinityCat.fullSubcomplex _ P).ι ≫ sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)) := by
  intro Y
  refine areConservative_of_functors hA.1 fun {x y} L hLF => ?_
  let q := (InfinityCat.fullSubcomplex _ P).ι ≫
    sheafFamily.proj (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := hp.1
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have : InnerFibration (correspondenceFamily.proj (localOperations k H X) (localAlgebras k H X)
      (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  have := hA.1
  have hQ := fun z : FactorisationOperad.{u + 1} =>
    quasicategory_fibre q (nerveEquiv.symm z)
  obtain ⟨G, hG, hGv⟩ := exists_tupleCrystals hL Y
  let T : (TupleCrystals hL Y).Subcomplex := InfinityCat.fullSubcomplex _
    {N | (toFamily (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ Y)).app _ (G.app _ N) ∈ P}
  let E : (T : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm Y) :=
    InfinityCat.fullMap G (fun _ h => h) ≫ toFullFibre P (ComposableArrows.mk₀ Y)
  have hE : IsEquivalence E := (hG.fullMap rfl fun _ _ g hg hb =>
    hP.mem_of_sectionEdge hp.1 (ComposableArrows.mk₀ Y) _ _ g hg hb).comp
      (isEquivalence_toFullFibre hP (ComposableArrows.mk₀ Y) hp)
  have key : ∀ {M N : (T : SSet.{u + 1}) _⦋0⦌} (e : Edge M N),
      (∀ (g : StratumMap Y) (F : (fibre q (nerveEquiv.symm Y) :
          SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm g.1.1)),
        IsAssociatedFunctor q (nerve.edgeMk g.1.2) F →
          IsInvertibleEdge (e.map (E ≫ F))) → IsInvertibleEdge e := fun {M N} e he => by
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
      (isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq (f := e.map T.ι) rfl
        (isInvertibleEdge_pi _ fun r => hD Y r _ fun {W f} hf s h => ?_)))
    have := hE.1
    have := hQ W
    have := fun Z : ClassicalPrestack k => Prestack.quasicategory_qcoh Z.deRham
    obtain ⟨c, hc, -⟩ := hf.isSeparateAt
    obtain ⟨M, b, hb, hab, hN⟩ := exists_carries_colour hL hA hPk (r := r)
      (fun i => (hc s).trans (hc i).symm) (fun i => ⟨fun hi =>
        (hf.existsUnique s).unique hi h, fun hi => hi ▸ h⟩) (hO hf s) (a := E) (a' := T.ι ≫ G)
      rfl (N := T.ι ≫ Pi.π _ r) ((Category.assoc _ _ _).trans (congrArg (T.ι ≫ ·) (hGv r)))
    obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hA (nerve.edgeMk f)
    have h₁ := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent
      (hab.unique hA (carries_comp hF E)) e).2 (he ⟨⟨W, f⟩, hf⟩ F hF)
    have h₂ := (isEquivalence_toFullFibre hP (ComposableArrows.mk₀ W) hp).isInvertibleEdge_of_map
      (e.map b) (isInvertibleEdge_of_edge_eq rfl h₁)
    have h₃ := h₂.map ((sectionsInto P (ComposableArrows.mk₀ W)).ι ≫
      valueAt _ _ _ _ s)
    have h₄ : IsInvertibleEdge (e.map (M ≫ crystalSections hL W s)) := by
      rw [← hb]
      exact isInvertibleEdge_of_edge_eq rfl h₃
    have h₅ := (isEquivalence_crystalSections hL W s).isInvertibleEdge_of_map (e.map M)
      (isInvertibleEdge_of_edge_eq rfl h₄)
    have h₆ := h₅.map (dmodPullback (localTransport hL (toOutputIdentity s f)))
    exact isInvertibleEdge_of_edge_eq rfl ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent
      hN e).2 (isInvertibleEdge_of_edge_eq rfl h₆))
  obtain ⟨_, _, E', -, hE'⟩ := hE
  have hid : ∀ {z : FactorisationOperad.{u + 1}}
      (F : (fibre q (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
        fibre q (nerveEquiv.symm z)),
      IsInvertibleEdge (L.map F) ↔ IsInvertibleEdge ((L.map E').map (E ≫ F)) := fun {z} F =>
    have := hQ Y
    have := hQ z
    ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent (hE'.comp_right F) L).symm.trans
      ⟨isInvertibleEdge_of_edge_eq rfl, isInvertibleEdge_of_edge_eq rfl⟩)
  have h₁ := key (L.map E') fun g F hF => (hid F).1 (hLF g F hF)
  exact isInvertibleEdge_of_edge_eq rfl
    ((hid (𝟙 _)).2 (isInvertibleEdge_of_edge_eq rfl (h₁.map (E ≫ 𝟙 _))))

end SatakeTheory.LocalHecke

end
