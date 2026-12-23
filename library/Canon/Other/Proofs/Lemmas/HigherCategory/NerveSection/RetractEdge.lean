import Canon.Other.Proofs.Lemmas.HigherCategory.CoherentEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.IsoArrow
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Retraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Underlying

/-!
# Values of sections at idempotents of retracts

Let a section over a coherent nerve send the edge of the projection onto a retract to an
equivalence. Pushed to an object along an arrow fixed by the idempotent of the retract, it sends
the edge of the idempotent to one: with the inclusion the projection makes triangles whose
composites are the identity and the idempotent.

## Main results

* `Canon.NerveSection.isEquivalenceEdge_idem`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon

open coherentNerve

variable {C : Type} [EnrichedCategory SSet.{0} C] {A B E : C}

/-- A vertex of maps as an arrow of the underlying category. -/
noncomputable def underlyingHom (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) :
    ForgetEnrichment.of SSet.{0} A ⟶ ForgetEnrichment.of SSet.{0} B :=
  ForgetEnrichment.homOf SSet.{0}
    { app := fun L ↦ ↾fun _ ↦ constAt a L
      naturality := fun _ _ v ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (map_constAt a v).symm }

theorem ofNerve_underlyingHom (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) :
    (CoherentInclusion.ofUnderlying C).ofNerve.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (underlyingHom a)) = coherentEdge a := by
  refine edge_ext rfl rfl (heq_of_eq (Eq.trans ?_ (edgeMap_coherentEdge a).symm))
  show (A ⟶[SSet.{0}] B).map _ a = a
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  exact (A ⟶[SSet.{0}] B).map_id_apply _ _

theorem underlyingHom_comp (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌))
    (b : (B ⟶[SSet.{0}] E).obj (op ⦋0⦌)) :
    underlyingHom a ≫ underlyingHom b = underlyingHom (compAt a b) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ (map_compAt _ a b).symm)

theorem underlyingHom_eId (B : C) :
    underlyingHom ((eId SSet.{0} B).app (op ⦋0⦌) PUnit.unit) =
      𝟙 (ForgetEnrichment.of SSet.{0} B) :=
  NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ constAt_eId B L)

namespace NerveSection

variable {I : Type} [SmallCategory I] {P : CoherentProjection C I} {F : I ⥤ SSet.{u}}

/-- A section which sends the edge of the projection onto a retract to an equivalence sends the
edge of the idempotent to one when pushed along an arrow which the idempotent fixes. -/
theorem isEquivalenceEdge_idem (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (s : NerveSection P.toNerve F) (R : Retract B)
    (hproj : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (s.app (m := op ⦋1⦌) (coherentEdge R.proj))))
    {c : I} (u : P.obj B ⟶ c) (hu : P.map R.proj ≫ P.map R.incl ≫ u = u) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map u).app (op ⦋1⦌)
      (s.app (m := op ⦋1⦌) (coherentEdge (R.idem (op ⦋0⦌)))))) := by
  let t : NerveSection (nerveMap P.underlying) F :=
    s.pullback (CoherentInclusion.ofUnderlying C).ofNerve
  have hc₀ : ∀ {A B : C} (f : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)), constAt f (op ⦋0⦌) = f :=
    fun {A B} f ↦ by
      show (A ⟶[SSet.{0}] B).map _ f = f
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
      exact (A ⟶[SSet.{0}] B).map_id_apply _ _
  have happ : ∀ {A B : C} (a : (A ⟶[SSet.{0}] B).obj (op ⦋0⦌)) {c : I} (k : P.obj B ⟶ c),
      (F.map k).app (op ⦋1⦌) (t.arrowValue (underlyingHom a)) =
        (F.map k).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) (coherentEdge a)) := fun a c k ↦ by
    have key : ∀ {σ τ : (SimplicialNerve (ForgetEnrichment SSet.{0} C)).obj (op ⦋1⦌)}, σ = τ →
        ∀ (i : (chain P.toNerve σ).right ⟶ c) (j : (chain P.toNerve τ).right ⟶ c), i ≍ j →
          (F.map i).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) σ) =
            (F.map j).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) τ) := by
      rintro σ _ rfl i j h
      cases h
      rfl
    exact key (ofNerve_underlyingHom a) k k HEq.rfl
  have hp : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.arrowValue (underlyingHom R.proj))) := by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ hproj
    have h := (happ R.proj (𝟙 _)).symm
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app] at h
    exact h
  have : SSet.Quasicategory (F.obj (P.obj R.obj)) := hF _
  have : SSet.Quasicategory (F.obj c) := hF c
  have hid : underlyingHom R.incl ≫ underlyingHom R.proj = 𝟙 _ := by
    rw [underlyingHom_comp, R.incl_proj, underlyingHom_eId]
  -- The inclusion pushed along the projection is inverse to the projection.
  have hi : SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((F.map (P.map R.proj)).app (op ⦋1⦌)
      (s.app (m := op ⦋1⦌) (coherentEdge R.incl)))) := by
    have h := (t.isEquivalenceEdge_comp_iff_of_right hF (underlyingHom R.incl)
      (underlyingHom R.proj) hp).2
        (hid ▸ t.isEquivalenceEdge_arrowValue_id (ForgetEnrichment.of SSet.{0} R.obj))
    refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ h
    refine (happ R.incl _).trans ?_
    exact congrArg (fun k ↦ (F.map k).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) (coherentEdge R.incl)))
      (congrArg P.map (hc₀ R.proj))
  obtain ⟨w, h₀, h₁, h₂⟩ :=
    t.exists_triangle (underlyingHom R.proj) (underlyingHom R.incl)
  have e₂ : (F.obj c).δ 2 ((F.map u).app _ w) = (F.map u).app _ ((F.map (P.map R.incl)).app _
      (s.app (m := op ⦋1⦌) (coherentEdge R.proj))) := by
    refine (NatTrans.naturality_apply (F.map u) (SimplexCategory.δ 2).op w).symm.trans
      (congrArg ((F.map u).app _) (h₂.trans ((happ R.proj _).trans ?_)))
    exact congrArg (fun k ↦ (F.map k).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) (coherentEdge R.proj)))
      (congrArg P.map (hc₀ R.incl))
  have e₀ : (F.obj c).δ 0 ((F.map u).app _ w) = (F.map (P.map R.incl ≫ u)).app _
      ((F.map (P.map R.proj)).app _ (s.app (m := op ⦋1⦌) (coherentEdge R.incl))) := by
    refine (NatTrans.naturality_apply (F.map u) (SimplexCategory.δ 0).op w).symm.trans ?_
    refine (congrArg ((F.map u).app _) h₀).trans ((happ R.incl u).trans ?_)
    refine (congrArg (fun k ↦ (F.map k).app (op ⦋1⦌) (s.app (m := op ⦋1⦌) (coherentEdge R.incl)))
      hu.symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp _ _) _) _
  have h := (isEquivalenceEdge_triangle_left ((F.map u).app _ w)
    (e₂ ▸ SSet.isEquivalenceEdge_mk'_app (SSet.isEquivalenceEdge_mk'_app hproj _) _)).1
      (e₀ ▸ SSet.isEquivalenceEdge_mk'_app hi _)
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ h
  refine (NatTrans.naturality_apply (F.map u) (SimplexCategory.δ 1).op w).symm.trans
    ((congrArg ((F.map u).app _) (h₁.trans ?_)).trans (happ _ u))
  rw [underlyingHom_comp, show R.idem (op ⦋0⦌) = compAt R.proj R.incl from
    congrArg₂ compAt (hc₀ R.proj) (hc₀ R.incl)]

end NerveSection

end Canon
