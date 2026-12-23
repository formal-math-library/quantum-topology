import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.LanglandsSpectral.SL.SectionsContractible
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Sections over a mapping simplex that agree over the terms

Let `P` be a diagram with a map from its mapping simplex to `Y` given by legs, and `p` a left
fibration over `Y`.  If the sections of `p` over each term form a discrete space, two sections of
`p` whose restrictions to the terms are homotopic have homotopic restrictions to the mapping
simplex (Lurie, *Higher topos theory*, Proposition 3.3.3.1).

## Main results

* `MainEquivalence.nonempty_edge_restrict_of_legs`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.Monadicity LanglandsStatement LanglandsSpectral SSet

noncomputable section

namespace MainEquivalence

section Component

variable {K : SSet.{u}}

/-- The simplices with vertices in the component of a vertex. -/
abbrev component (s : K _⦋0⦌) : K.Subcomplex :=
  InfinityCat.fullSubcomplex K {w | Nonempty (Edge s w)}

variable {s : K _⦋0⦌}

/-- **A component of a discrete space is contractible.** -/
theorem exists_extension_component [KanComplex K]
    (hK : ∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ K), ∃ τ : Δ[n + 2] ⟶ K, ∂Δ[n + 2].ι ≫ τ = β)
    (n : ℕ) (σ : (∂Δ[n] : SSet.{u}) ⟶ component s) :
    ∃ τ : Δ[n] ⟶ component s, ∂Δ[n].ι ≫ τ = σ := by
  have hv (w : (component s : SSet.{u}) _⦋0⦌) : Nonempty (Edge s w.1) :=
    (vertex_mem_fullSubcomplex_iff _).1 w.2
  match n, σ with
  | 0, σ =>
    refine ⟨SSet.const ⟨s, (vertex_mem_fullSubcomplex_iff _).2 ⟨Edge.id s⟩⟩, ?_⟩
    exact SSet.boundary.hom_ext₀
  | 1, σ =>
    obtain ⟨e⟩ := hv (σ.app _ (boundaryVertex 0 0))
    obtain ⟨e'⟩ := hv (σ.app _ (boundaryVertex 0 1))
    obtain ⟨r⟩ := exists_edge_of_π₀_eq ((π₀.sound e).symm.trans (π₀.sound e'))
    exact (boundary_one_extension_iff σ).2 ⟨Edge.mk ⟨r.edge, mem_fullSubcomplex_of_edge r
      (hv (σ.app _ (boundaryVertex 0 0))) (hv (σ.app _ (boundaryVertex 0 1)))⟩
      (Subtype.ext r.src_eq) (Subtype.ext r.tgt_eq)⟩
  | n + 2, σ =>
    obtain ⟨τ, hτ⟩ := hK n (σ ≫ (component s).ι)
    refine ⟨Subcomplex.lift τ (range_le_fullSubcomplex τ fun y => ?_), ?_⟩
    · have hy : y ∈ (∂Δ[n + 2] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
        rw [boundary_obj_eq_univ 0 (n + 2)]
        trivial
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) ⟨y, hy⟩) hτ
      exact (congrArg (fun w => Nonempty (Edge s w)) h).mpr (hv (σ.app _ ⟨y, hy⟩))
    · rw [← cancel_mono (component s).ι, Category.assoc, Subcomplex.lift_ι, hτ]

end Component

variable {C : Type u} [SmallCategory C]

section Diagram

variable (D : C ⥤ SSet.{u}) {s : ∀ J, (D.obj J) _⦋0⦌}
  (hs : ∀ {I J : C} (f : I ⟶ J), (D.map f).app _ (s I) = s J)

include hs in
/-- The maps of a diagram keep the components of a compatible family of vertices. -/
theorem range_component_le {I J : C} (f : I ⟶ J) :
    Subcomplex.range ((component (s I)).ι ≫ D.map f) ≤ component (s J) := by
  refine range_le_fullSubcomplex _ fun w => ?_
  obtain ⟨e⟩ := (vertex_mem_fullSubcomplex_iff _).1 w.2
  exact ⟨(e.map (D.map f)).ofEq (hs f) rfl⟩

/-- The diagram of the components of a compatible family of vertices. -/
def components : C ⥤ SSet.{u} where
  obj J := component (s J)
  map f := Subcomplex.lift _ (range_component_le D hs f)
  map_id J := by
    rw [← cancel_mono (component (s J)).ι, Subcomplex.lift_ι, D.map_id, Category.comp_id,
      Category.id_comp]
  map_comp f g := by
    rw [← cancel_mono (component _).ι, Subcomplex.lift_ι, Category.assoc, Subcomplex.lift_ι,
      ← Category.assoc, Subcomplex.lift_ι, D.map_comp, Category.assoc]

/-- The inclusion of the components. -/
def componentsι : components D hs ⟶ D where
  app J := (component (s J)).ι
  naturality _ _ f := Subcomplex.lift_ι _ (range_component_le D hs f)

end Diagram

variable {P : Cᵒᵖ ⥤ SSet.{u}} {Y Z : SSet.{u}} {p : Z ⟶ Y} {leg : ∀ J : C, P.obj (op J) ⟶ Y}
  {h : firstVertexSimplex P ⟶ Y}

/-- **Sections that agree over the terms agree over the mapping simplex**, if the spaces of
sections over the terms are discrete. -/
theorem nonempty_edge_restrict_of_legs (hp : leftFibrations p)
    (hh : ∀ (k : SimplexCategory) (e : (nerve C).op.obj (op k))
      (x : (P.obj (op (lastOf e))).obj (op k)),
      h.app (op k) (cellEquiv P k ⟨e, x⟩) = (leg (lastOf e)).app (op k) x)
    (hleg : ∀ {I J : C} (f : I ⟶ J), P.map f.op ≫ leg I = leg J)
    (hfill : ∀ (J : C) (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u}) ⟶ mapOver (leg J) p),
      ∃ τ : Δ[n + 2] ⟶ mapOver (leg J) p, ∂Δ[n + 2].ι ≫ τ = β)
    {s s' : (mapOver (𝟙 Y) p) _⦋0⦌}
    (hs : ∀ J, Nonempty (Edge ((mapOver.restrict (leg J) p).app _ s)
      ((mapOver.restrict (leg J) p).app _ s'))) :
    Nonempty (Edge ((mapOver.restrict h p).app _ s) ((mapOver.restrict h p).app _ s')) := by
  let F := sectionsOverLegs p hleg
  have hF {I J : C} (f : I ⟶ J) : mapOver.restrict (leg I) p ≫ F.map f =
      mapOver.restrict (leg J) p := by
    refine mapOver.hom_ext _ _ ?_
    change (P.map f.op ▷ _) ≫ (leg I ▷ _) ≫ mapOver.ev (𝟙 Y) p =
      (leg J ▷ _) ≫ mapOver.ev (𝟙 Y) p
    rw [← comp_whiskerRight_assoc, hleg]
  let v (J : C) : (F.obj J) _⦋0⦌ := (mapOver.restrict (leg J) p).app _ s
  have hv {I J : C} (f : I ⟶ J) : (F.map f).app _ (v I) = v J :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (hF f) _) s
  let D := components F hv
  let ev₀ (J : C) : P.obj (op J) ⊗ F.obj J ⟶ Z := mapOver.ev (leg J) p
  let ev (J : C) : P.obj (op J) ⊗ D.obj J ⟶ Z := P.obj (op J) ◁ (componentsι F hv).app J ≫ ev₀ J
  have hev {I J : C} (f : I ⟶ J) :
      P.map f.op ▷ D.obj I ≫ ev I = P.obj (op J) ◁ D.map f ≫ ev J := by
    change P.map f.op ▷ D.obj I ≫ P.obj (op I) ◁ (componentsι F hv).app I ≫ ev₀ I =
      P.obj (op J) ◁ D.map f ≫ P.obj (op J) ◁ (componentsι F hv).app J ≫ ev₀ J
    rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, NatTrans.naturality,
      MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  let A : (mapOver (𝟙 Y) p).Subcomplex := InfinityCat.fullSubcomplex _
    {w | ∀ J, Nonempty (Edge (v J) ((mapOver.restrict (leg J) p).app _ w))}
  have hA (J : C) : Subcomplex.range (A.ι ≫ mapOver.restrict (leg J) p) ≤ component (v J) :=
    range_le_fullSubcomplex _ fun w => (vertex_mem_fullSubcomplex_iff _).1 w.2 J
  let α : (Functor.const C).obj (A : SSet.{u}) ⟶ D :=
    { app := fun J => Subcomplex.lift _ (hA J)
      naturality := fun I J f => by
        refine (Category.id_comp _).trans ((cancel_mono (component (v J)).ι).1 ?_)
        refine (Subcomplex.lift_ι _ (hA J)).trans (Eq.symm ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ (range_component_le F hv f))).trans ?_)))
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F.map f)
          (Subcomplex.lift_ι _ (hA I))).trans ((Category.assoc _ _ _).trans ?_))
        exact congrArg (A.ι ≫ ·) (hF f) }
  obtain ⟨σ, hσ₀, hσ₁⟩ := exists_boundary_one (X := (A : SSet.{u}))
    ⟨s, (vertex_mem_fullSubcomplex_iff _).2 fun J => ⟨Edge.id _⟩⟩
    ⟨s', (vertex_mem_fullSubcomplex_iff _).2 hs⟩
  let g : (nerve C).op ⊗ (∂Δ[1] : SSet.{u}) ⟶ restrictionFamily D :=
    lift (snd _ _ ≫ σ) (fst _ _) ≫ restrictionFamilyCone α
  have : Mono ((nerve C).op ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) :=
    (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 fun _ _ e =>
      Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  have hD (J : C) : KanComplex (F.obj J) := hp.kanComplex_mapOver _
  have := rlp_monomorphisms_restrictionFamily_proj D (fun J => exists_extension_component (hfill J))
    ((nerve C).op ◁ ∂Δ[1].ι) (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq g ((nerve C).op ◁ ∂Δ[1].ι) (restrictionFamily.proj D) (fst _ _) :=
    ⟨(show g ≫ restrictionFamily.proj D = fst _ _ from rfl).trans (whiskerLeft_fst _ _).symm⟩
  have hg' : sq.lift ≫ restrictionFamily.proj D = fst _ _ := sq.fac_right
  have hread : reading hev sq.lift hg' ≫ p = fst _ _ ≫ h := by
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_
    obtain ⟨k⟩ := m
    obtain ⟨⟨e, x⟩, rfl⟩ := (cellEquiv P k).surjective z
    change p.app (op k) ((readingHom hev _).app (op k) (cellEquiv P k ⟨e, x⟩, t)) =
      h.app (op k) (cellEquiv P k ⟨e, x⟩)
    rw [readingHom_app, hh]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (mapOver.ev_comp (leg (lastOf e)) p) (op k))
      ((x, (familyValue (familyOfHom sq.lift hg')
        ((e, t) : ((nerve C).op ⊗ Δ[1]).obj (op k))).1) :
          (P.obj (op (lastOf e))).obj (op k) × (F.obj (lastOf e)).obj (op k))
  let γ : Y ⊗ (A : SSet.{u}) ⟶ Z := Y ◁ A.ι ≫ mapOver.ev (𝟙 Y) p
  have hγ (J : C) : P.obj (op J) ◁ α.app J ≫ ev J = leg J ▷ (A : SSet.{u}) ≫ γ := by
    have e : α.app J ≫ (componentsι F hv).app J = A.ι ≫ mapOver.restrict (leg J) p :=
      Subcomplex.lift_ι _ (hA J)
    change P.obj (op J) ◁ α.app J ≫ P.obj (op J) ◁ (componentsι F hv).app J ≫ ev₀ J =
      leg J ▷ (A : SSet.{u}) ≫ Y ◁ A.ι ≫ mapOver.ev (𝟙 Y) p
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, e, ← whisker_exchange_assoc]
    exact MonoidalCategory.whiskerLeft_comp_assoc _ _ _ _
  have hτ : ∂Δ[1].ι ≫ mapOver.curry h p _ hread = σ ≫ A.ι ≫ mapOver.restrict h p := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← reading_comp hev ∂Δ[1].ι sq.lift hg' (congrArg (· ≫ restrictionFamily.proj D) sq.fac_left)]
    have hr := reading_cone hev α σ rfl leg γ hγ h hh
    refine Eq.trans ?_ (hr.trans ?_)
    · congr 1
      exact sq.fac_left
    · rw [tensorHom_def', Category.assoc, MonoidalCategory.whiskerLeft_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
      change _ = _ ◁ σ ≫ _ ◁ A.ι ≫ h ▷ _ ≫ mapOver.ev (𝟙 Y) p
      rw [whisker_exchange_assoc, whisker_exchange_assoc]
      rfl
  have e := (boundary_one_extension_iff _).1 ⟨_, hτ⟩
  have key (x : (A : SSet.{u}) _⦋0⦌) (i : Fin 2) (hx : σ.app _ (boundaryVertex 0 i) = x) :
      (σ ≫ A.ι ≫ mapOver.restrict h p).app _ (boundaryVertex 0 i) =
        (mapOver.restrict h p).app _ x.1 :=
    congrArg (fun x : (A : SSet.{u}) _⦋0⦌ => (mapOver.restrict h p).app _ x.1) hx
  exact e.map fun e => e.ofEq (key _ 0 hσ₀) (key _ 1 hσ₁)

end MainEquivalence

end
