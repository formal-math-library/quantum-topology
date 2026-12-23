import Canon.Bridge.Proofs.InfinityCat.ClassifyingZigzag
import Canon.Lemmas.HigherCat.DiagramCospan
import Canon.Lemmas.InfinityCat.MapsOver.Parts
import Canon.Lemmas.InfinityCat.Proofs.FullyFaithfulCores
import Canon.Lemmas.Supplements.CobordismAction.Proofs.LiftedNerve
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictPoints
import Canon.Lemmas.Quasicategory.EvalAtRestriction

/-!
# Parts of classifying diagrams

Let a simplicial space be an equivalence onto path components of the classifying diagram of an
infinity-category, and let it contain every chain whose objects it contains.  Then it is the
classifying diagram of the full part on these objects.  Infinity-categories with equivalent
classifying diagrams are equivalent.

## Main results

* `InfinityCat.exists_map_classifyingDiagram_fullSubcomplex`
* `InfinityCat.exists_isEquivalence_of_classifyingDiagram`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

noncomputable section

namespace Supplements

variable {X Y : SSet.{u}} {f : X ⟶ Y}

/-- An equivalence onto path components is injective on these. -/
theorem IsComponentEquivalence.injective_mapπ₀ (hf : IsComponentEquivalence f) :
    Function.Injective (mapπ₀ f) := by
  obtain ⟨V, w, i, rfl, hw, hi⟩ := hf
  intro a b h
  rw [mapπ₀_comp_apply, mapπ₀_comp_apply] at h
  refine hw.bijective_mapπ₀.1 ?_
  obtain ⟨v, hv⟩ := π₀.mk_surjective (mapπ₀ w a)
  obtain ⟨r, hr, -⟩ := (CobordismLurie.isPathComponentInclusion_iff.1 hi).exists_retraction v
  have key (c : V.π₀) : mapπ₀ r (mapπ₀ i c) = c := by
    rw [← mapπ₀_comp_apply, hr, mapπ₀_id_apply]
  exact (key _).symm.trans ((congrArg _ h).trans (key _))

/-- An equivalence onto all path components is a weak equivalence. -/
theorem IsComponentEquivalence.isWeakEquivalence (hf : IsComponentEquivalence f)
    (hs : Function.Surjective (mapπ₀ f)) : HigherCat.IsWeakEquivalence f :=
  (isWeakEquivalence_toMetComponents_comp_mono_iff hs (isComponentwiseMono_id Y)).1
    ((congrArg (fun g => HigherCat.IsWeakEquivalence (toMetComponents g)) (Category.comp_id f)).mpr
      (isComponentEquivalence_iff_toMetComponents.1 hf))

end Supplements

namespace InfinityCat

open Supplements (IsComponentEquivalence isComponentEquivalence_iff_toMetComponents)

variable {D : SSet.{u}}

/-- The object at a vertex of a chain. -/
abbrev chainObject {k : SimplexCategoryᵒᵖ} (i : (SSet.stdSimplex.{u}.obj k.unop) _⦋0⦌)
    (c : ((classifyingDiagram D).obj k) _⦋0⦌) : D _⦋0⦌ :=
  (SSet.evalAt D i).app _ c.1

/-- The object of a chain of length zero. -/
abbrev soleObject (c : ((classifyingDiagram D).obj (op ⦋0⦌)) _⦋0⦌) : D _⦋0⦌ :=
  chainObject (stdSimplex.obj₀Equiv.symm 0) c

/-- The objects of a chain are its restrictions to vertices. -/
theorem soleObject_map {k : SimplexCategoryᵒᵖ} (i : (SSet.stdSimplex.{u}.obj k.unop) _⦋0⦌)
    (c : ((classifyingDiagram D).obj k) _⦋0⦌) :
    soleObject (((classifyingDiagram D).map (stdSimplex.objEquiv i).op).app _ c) =
      chainObject i c := by
  let p : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let θ : (Δ[0] : SSet.{u}) ⟶ SSet.stdSimplex.obj k.unop :=
    SSet.stdSimplex.map (stdSimplex.objEquiv i)
  have e : θ.app _ p = i := stdSimplex.objEquiv.injective
    ((congrArg (· ≫ stdSimplex.objEquiv i) (Subsingleton.elim (stdSimplex.objEquiv p) (𝟙 _))).trans
      (Category.id_comp _))
  have h : ((MonoidalClosed.pre θ).app D ≫ SSet.evalAt D p).app (op ⦋0⦌) c.1 =
      (SSet.evalAt D (θ.app _ p)).app (op ⦋0⦌) c.1 := by
    rw [pre_app_comp_evalAt]
  rw [e] at h
  exact h

/-- Chains of length zero are determined by their object. -/
theorem soleObject_injective : Function.Injective (soleObject (D := D)) := fun c c' h => by
  have e := Supplements.evalAt_comp_curry_snd (Y := D)
    (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌)
    fun _ => ⟨fun a b => stdSimplex.objEquiv.injective (Subsingleton.elim _ _)⟩
  have key (x : ((ihom (Δ[0] : SSet.{u})).obj D) _⦋0⦌) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x
  exact Subtype.ext ((key _).symm.trans
    ((congrArg ((MonoidalClosed.curry (snd _ D)).app (op ⦋0⦌)) h).trans (key _)))

section Spaces

variable {M L I N : SimplicialObject SSet.{u}} {b : M ⟶ L} {h : L ⟶ N} {j : I ⟶ N}
  (hb : ∀ k, IsComponentEquivalence (b.app k)) (hh : ∀ k, HigherCat.IsWeakEquivalence (h.app k))
  (hj : ∀ k, IsFullInclusion (j.app k)) (hjc : ∀ k, IsComponentEquivalence (j.app k))
  (full : ∀ (k : SimplexCategoryᵒᵖ) (z : (L.obj k) _⦋0⦌),
    (∀ θ : k ⟶ op ⦋0⦌, π₀.mk ((L.map θ).app _ z) ∈ Set.range (mapπ₀ (b.app (op ⦋0⦌)))) →
      π₀.mk z ∈ Set.range (mapπ₀ (b.app k)))
  (h₁ : ∀ (k) (m : (M.obj k) _⦋0⦌), ∃ a, (j.app k).app _ a = (h.app k).app _ ((b.app k).app _ m))
  (h₂ : ∀ a : (I.obj (op ⦋0⦌)) _⦋0⦌,
    ∃ m, (h.app _).app _ ((b.app _).app (op ⦋0⦌) m) = (j.app _).app _ a)

include hb hh hj hjc full h₁ h₂

/-- Two equivalences onto path components of a simplicial space agree when they meet the same
points, if one of them contains the simplices whose vertices it contains. -/
theorem exists_map_of_componentEquivalences :
    ∃ t : M ⟶ I, t ≫ j = b ≫ h ∧ ∀ k, HigherCat.IsWeakEquivalence (t.app k) := by
  choose g hg using fun k => (hj k).exists_lift (b.app k ≫ h.app k) (h₁ k)
  have hm (k) : Mono (j.app k) := (hj k).mono
  have ht (k) : IsComponentEquivalence (g k) :=
    (IsComponentEquivalence.comp_iff (hjc k)).1 ((congrArg IsComponentEquivalence (hg k)).mpr
      ((IsComponentEquivalence.comp_iff
        (isComponentEquivalence_iff_toMetComponents.2 (hh k).toMetComponents)).2 (hb k)))
  refine ⟨{ app := g, naturality := fun k k' θ => (cancel_mono (j.app k')).1 ?_ },
    NatTrans.ext (funext hg), fun k => (ht k).isWeakEquivalence fun c' => ?_⟩
  · rw [Category.assoc, hg, Category.assoc, j.naturality, reassoc_of% (hg k)]
    exact (b ≫ h).naturality θ
  · obtain ⟨c, rfl⟩ := π₀.mk_surjective c'
    obtain ⟨z', hz⟩ := (hh k).bijective_mapπ₀.2 (π₀.mk ((j.app k).app _ c))
    obtain ⟨z, rfl⟩ := π₀.mk_surjective z'
    obtain ⟨m, hm⟩ := full k z fun θ => by
      obtain ⟨m, hm⟩ := h₂ ((I.map θ).app _ c)
      refine ⟨π₀.mk m, (hh _).bijective_mapπ₀.1 ((congrArg π₀.mk hm).trans ?_)⟩
      have e := congrArg (mapπ₀ (N.map θ)) hz
      rw [← mapπ₀_comp_apply, ← h.naturality, mapπ₀_comp_apply] at e
      have e' : π₀.mk ((j.app _).app _ ((I.map θ).app _ c)) =
          mapπ₀ (N.map θ) (π₀.mk ((j.app k).app _ c)) :=
        congrArg π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app (j.naturality θ) (op ⦋0⦌)) c)
      exact e'.trans e.symm
    refine ⟨m, (hjc k).injective_mapπ₀ ?_⟩
    exact (mapπ₀_comp_apply _ (j.app k) _).symm.trans ((congrArg (mapπ₀ · m) (hg k)).trans
      ((mapπ₀_comp_apply _ _ _).trans ((congrArg _ hm).trans hz)))

end Spaces

variable [Quasicategory D] {O : Set (D _⦋0⦌)}

omit [Quasicategory D] in
/-- Chains of objects of a full part are chains in the part. -/
theorem exists_classifyingDiagramMap_app {k : SimplexCategoryᵒᵖ}
    (c : ((classifyingDiagram D).obj k) _⦋0⦌) (hc : ∀ i, chainObject i c ∈ O) :
    ∃ a, ((classifyingDiagramMap (InfinityCat.fullSubcomplex D O).ι).app k).app _ a = c := by
  have hι : IsFullInclusion (InfinityCat.fullSubcomplex D O).ι :=
    isFullInclusion_infinityCat_fullSubcomplex O
  obtain ⟨w, hw⟩ := hι.exists_ihom_app_eq c.1 fun i =>
    ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 (hc i)⟩,
      congrArg (fun i' => ((ihom.ev _).app D).app _ (i', c.1)) (const_app_vertex i c.1)⟩
  exact ⟨⟨w, fun e => Generation.isInvertibleEdge_of_isFullInclusion (hι.ihom _) _ <|
    isInvertibleEdge_of_edge_eq ((NatTrans.naturality_apply ((ihom _).map _) e.op w).trans
      (congrArg (((ihom (SSet.stdSimplex.{u}.obj k.unop)).obj D).map e.op) hw)).symm (c.2 e)⟩,
        Subtype.ext hw⟩

variable {M L : SimplicialObject SSet.{u}} {b : M ⟶ L}
  {h : L ⟶ classifyingDiagram D} (hb : ∀ k, IsComponentEquivalence (b.app k))
  (hh : ∀ k, HigherCat.IsWeakEquivalence (h.app k))
  (full : ∀ (k : SimplexCategoryᵒᵖ) (z : (L.obj k) _⦋0⦌),
    (∀ θ : k ⟶ op ⦋0⦌, π₀.mk ((L.map θ).app _ z) ∈ Set.range (mapπ₀ (b.app (op ⦋0⦌)))) →
      π₀.mk z ∈ Set.range (mapπ₀ (b.app k)))
  (hO : ∀ p, p ∈ O ↔ ∃ m : (M.obj (op ⦋0⦌)) _⦋0⦌,
    soleObject ((h.app _).app _ ((b.app _).app _ m)) = p)

include hb hh full hO

/-- **Parts of classifying diagrams.**  A simplicial space that is an equivalence onto path
components of a classifying diagram, and contains the chains whose objects it contains, is the
classifying diagram of the full part on its objects.  It contains all objects equivalent to one of
them. -/
theorem exists_map_classifyingDiagram_fullSubcomplex :
    (∃ t : M ⟶ classifyingDiagram (InfinityCat.fullSubcomplex D O : SSet.{u}),
      ∀ k, HigherCat.IsWeakEquivalence (t.app k)) ∧
    ∀ z : (L.obj (op ⦋0⦌)) _⦋0⦌, soleObject ((h.app _).app _ z) ∈
      (essentialImage (InfinityCat.fullSubcomplex D O).ι).obj (op ⦋0⦌) →
        π₀.mk z ∈ Set.range (mapπ₀ (b.app (op ⦋0⦌))) := by
  have hjc (k : SimplexCategoryᵒᵖ) := isComponentEquivalence_coreMap_ihom
    ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
      (isFullyFaithful_fullSubcomplex_ι O)) (SSet.stdSimplex.obj k.unop)
  obtain ⟨t, htj, ht⟩ := exists_map_of_componentEquivalences
    (j := classifyingDiagramMap (InfinityCat.fullSubcomplex D O).ι) hb hh
    (fun k => isFullInclusion_coreMap ((isFullInclusion_infinityCat_fullSubcomplex O).ihom _))
    (fun k => (hjc k).1) full (fun k m => exists_classifyingDiagramMap_app _ fun i => by
      refine (hO _).2 ⟨(M.map (stdSimplex.objEquiv i).op).app _ m, ?_⟩
      rw [← soleObject_map i]
      exact congrArg soleObject (ConcreteCategory.congr_hom (NatTrans.congr_app
        ((b ≫ h).naturality (stdSimplex.objEquiv i).op) (op ⦋0⦌)) m)) fun a => by
      obtain ⟨m, hm⟩ := (hO _).1 ((vertex_mem_fullSubcomplex_iff _).1 (soleObject a).2)
      exact ⟨m, soleObject_injective hm⟩
  refine ⟨⟨t, ht⟩, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := ((hjc (op ⦋0⦌)).2 ((h.app _).app _ z)).2 fun i => by
    obtain rfl : stdSimplex.obj₀Equiv.symm 0 = i :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    exact hz
  obtain ⟨m, rfl⟩ := (ht (op ⦋0⦌)).bijective_mapπ₀.2 x
  refine ⟨m, (hh _).bijective_mapπ₀.1 ((mapπ₀_comp_apply _ _ _).symm.trans ?_)⟩
  exact (congrArg (fun f => mapπ₀ f m) (NatTrans.congr_app htj (op ⦋0⦌))).symm.trans
    ((mapπ₀_comp_apply _ _ _).trans hx)

omit [Quasicategory D] hb hh full hO in
/-- **Infinity-categories with equivalent classifying diagrams are equivalent.** -/
theorem exists_isEquivalence_of_classifyingDiagram {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] {M : SimplicialObject SSet.{u}}
    (hA : CobordismProgram.AreWeaklyEquivalent M (classifyingDiagram A))
    {t : M ⟶ classifyingDiagram B} (ht : ∀ k, HigherCat.IsWeakEquivalence (t.app k)) :
    ∃ φ : A ⟶ B, InfinityCat.IsEquivalence φ := by
  obtain ⟨N, a, c, ha, hc⟩ := hA.exists_cospan
  let E : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SimplexCategoryᵒᵖ :=
    (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op
  let P (X : SSet.{u}) : Discrete PUnit.{1} ⥤ SSet.{u} := Discrete.functor fun _ => X
  let Q (X : SimplicialObject SSet.{u}) : Discrete PUnit.{1} ⥤ NUpleSimplicialSpace.{u} 1 :=
    Discrete.functor fun _ => E ⋙ X
  obtain ⟨φ, hφ, -⟩ := exists_equivalences_of_classifyingDiagram (P := P A) (P' := P B)
    (fun _ => ‹Quasicategory A›) (fun _ => ‹Quasicategory B›) (S := Q M) (B := Q N)
    (B' := Q (classifyingDiagram B)) (Discrete.natTrans fun _ => Functor.whiskerLeft E a)
    (Discrete.natTrans fun _ => Functor.whiskerLeft E c)
    (Discrete.natTrans fun _ => Functor.whiskerLeft E t) (Discrete.natTrans fun _ => 𝟙 _)
    (fun _ _ => ha _) (fun _ _ => hc _) (fun _ _ => ht _) fun _ _ => isWeakEquivalence_id _
  exact ⟨φ ⟨⟨⟩⟩, hφ _⟩

end InfinityCat

end
