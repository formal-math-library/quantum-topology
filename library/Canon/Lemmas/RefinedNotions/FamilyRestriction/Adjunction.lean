import Canon.Lemmas.AdditionalLemmas.GlobalSections.RightAdjoint
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FamilyTransportAdjunction
import Canon.Lemmas.RefinedNotions.FamilyRestriction.Counit

/-!
# Right adjoints of transport in a family of symmetric monoidal infinity-categories

Let `X` be a coCartesian family of symmetric monoidal infinity-categories over `S` and `s ⟶ t` an
edge of `S` such that every object over `(t, 1)` is the target of a Cartesian edge over it.  Then
transport has a right adjoint over `N(Fin_*)`, a map of infinity-operads, and every object over
`t` is the target of a Cartesian edge from its value, naturally in the homotopy category.

## Main results

* `RefinedNotions.exists_transport_adjunction`: the right adjoint of transport.
* `RefinedNotions.exists_isOperadMap_isCartesianEdge`: the natural Cartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} {s t : S _⦋0⦌}

/-- **Transport has a right adjoint over `N(Fin_*)`** if single objects have Cartesian edges. -/
theorem exists_transport_adjunction (hp : IsCoCartesianFamily p) (f : Edge s t)
    (h : ∀ x : X _⦋0⦌, p.app _ x = (t, NFin.pt 1) → ∃ e : X _⦋1⦌, X.δ 0 e = x ∧
      p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p e) :
    ∃ (hs : Quasicategory (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}))
      (ht : Quasicategory (fibre (p ≫ fst S NFin.{u}) t : SSet.{u}))
      (Γ : (fibre (p ≫ fst S NFin.{u}) s : SSet.{u}) ⊗ Δ[1] ⟶ X)
      (F : (⟨_, hs⟩ : SSet.QCat.{u}) ⟶ ⟨_, ht⟩) (G : (⟨_, ht⟩ : SSet.QCat.{u}) ⟶ ⟨_, hs⟩)
      (adj : InfinityCat.Adjunction F G),
      Γ ≫ p ≫ fst S NFin.{u} = snd _ _ ≫ yonedaEquiv.symm f.edge ∧
      Γ ≫ p ≫ snd S NFin.{u} = fst _ _ ≫ familyFibreProj p s ∧
      ι₀ ≫ Γ = (fibre (p ≫ fst S NFin.{u}) s).ι ∧
      ι₁ ≫ Γ = F.hom ≫ (fibre (p ≫ fst S NFin.{u}) t).ι ∧
      (∀ x, IsCoCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ Γ))) ∧
      adj.IsOver (familyFibreProj p s) (familyFibreProj p t) ∧
      IsOperadMap (familyFibreProj p t) (familyFibreProj p s) G.hom := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hlift : lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) = p := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have hp' : IsCoCartesianFibration (lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u})) :=
    hlift.symm ▸ hp.1
  obtain ⟨Γ, F, hΓ₁, hΓ₂, hΓ₀, hF, hΓ⟩ := hp'.exists_fibre_transport f
  have hFm := (hp'.isAssociatedFunctor_isSymMonFunctor_of_transport hΓ₁ hΓ₂ hΓ₀ hF hΓ).2
  rw [hlift] at hΓ
  have := hp.1.1
  let C : ∀ r : S _⦋0⦌, SymmetricMonoidalInfinityCategory.{u} := fun r => ⟨_, _, hp.2 r⟩
  have hC : ∀ r, Quasicategory (fibre (p ≫ fst S NFin.{u}) r : SSet.{u}) := fun r =>
    have := (hp.2 r).isCoCartesianFibration.1
    quasicategory_of_innerFibration (familyFibreProj p r)
  have := fun r => (hp.2 r).isCoCartesianFibration.1
  have hU : ∀ r, Quasicategory (underlying (familyFibreProj p r) : SSet.{u}) := fun r =>
    quasicategory_fibre (familyFibreProj p r) (NFin.pt 1)
  have hx : ∀ d : (underlying (familyFibreProj p t) : SSet.{u}) _⦋0⦌,
      p.app _ d.1.1 = (t, NFin.pt 1) := fun d =>
    Prod.ext ((vertex_mem_fibre_iff _ _ _).1 d.1.2) ((vertex_mem_fibre_iff _ _ _).1 d.2)
  choose e he₀ hep he using fun d => h _ (hx d)
  have : InnerFibration (lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u})) := hp'.1
  obtain ⟨G₁, -, ⟨adj₁⟩, -⟩ := exists_adjunction_of_fibre_transport hΓ₁ hΓ₂ hΓ₀ hF
    (hlift.symm ▸ hΓ) (fibreMap F hFm.1 (NFin.pt 1)) (Subcomplex.lift_ι _ _) (hU s) (hU t) e
    (fun d => congrArg Prod.fst (hep d)) (fun d => congrArg Prod.snd (hep d)) he₀
    (hlift.symm ▸ he)
  obtain ⟨G, adj, hadj⟩ := AdditionalLemmas.exists_adjunction_isOver (M := ⟨_, hC s⟩) (N := ⟨_, hC t⟩)
    (hp.2 s) (hp.2 t) (F := ObjectProperty.homMk F) hFm adj₁
  exact ⟨hC s, hC t, Γ, _, G, adj, hΓ₁, hΓ₂, hΓ₀, hF, hΓ, hadj,
    AdditionalLemmas.isOperadMap_rightAdjoint (C := C s) (D := C t) hFm hadj⟩

/-- **The right adjoint of transport with its Cartesian edges**: a map of infinity-operads `G` from
the fibre over the target to that over the source, and natural Cartesian edges `G y ⟶ y`. -/
theorem exists_isOperadMap_isCartesianEdge (hp : IsCoCartesianFamily p) (f : Edge s t)
    (h : ∀ x : X _⦋0⦌, p.app _ x = (t, NFin.pt 1) → ∃ e : X _⦋1⦌, X.δ 0 e = x ∧
      p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p e) :
    ∃ (G : (fibre (p ≫ fst S NFin.{u}) t : SSet.{u}) ⟶ fibre (p ≫ fst S NFin.{u}) s)
      (c : ∀ y, Edge (X := X) (G.app _ y).1 y.1),
      IsOperadMap (familyFibreProj p t) (familyFibreProj p s) G ∧
      (∀ y, SSet.IsCartesianEdge p (c y).edge ∧
        p.app _ (c y).edge = (f.edge, NFin.{u}.σ 0 ((familyFibreProj p t).app _ y))) ∧
      ∀ {y z} (e : Edge y z), HomotopyCategory.homMk (c y).toTruncated ≫
          HomotopyCategory.homMk (e.map (fibre (p ≫ fst S NFin.{u}) t).ι).toTruncated =
        HomotopyCategory.homMk ((e.map G).map (fibre (p ≫ fst S NFin.{u}) s).ι).toTruncated ≫
          HomotopyCategory.homMk (c z).toTruncated := by
  obtain ⟨hs, ht, Γ, F, G, adj, hΓ₁, hΓ₂, hΓ₀, hF, hΓ, hadj, hG⟩ :=
    exists_transport_adjunction hp f h
  have hlift : lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) = p := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  choose σ hσ₂ hσ₀ hσf hσn hσ using exists_isCartesianEdge_counit (hlift.symm ▸ hp.1)
    hΓ₁ hΓ₂ hΓ₀ hF (hlift.symm ▸ hΓ) hadj
  have := hp.1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (S ⊗ NFin.{u} : SSet.{u}) := quasicategory_tensorObj _ _
  have : Quasicategory X := quasicategory_of_innerFibration p
  let κ := adj.counit ≫ (fibre (p ≫ fst S NFin.{u}) t).ι
  have hκ₀ : ι₀ ≫ κ = (G.hom ≫ F.hom) ≫ (fibre (p ≫ fst S NFin.{u}) t).ι := by
    rw [← adj.ι₀_counit, Category.assoc]
  have hκ₁ : ι₁ ≫ κ = (fibre (p ≫ fst S NFin.{u}) t).ι := by
    rw [← Category.assoc, adj.ι₁_counit]
    exact Category.id_comp _
  let a := fun y => MapEdge.component Γ hΓ₀ hF (G.hom.app _ y)
  let b := fun y => MapEdge.component κ hκ₀ hκ₁ y
  have hb : ∀ y, X.δ 0 (σ y) = (b y).edge := hσ₀
  let c : ∀ y, Edge (X := X) (G.hom.app _ y).1 y.1 := fun y => Edge.mk (X.δ 1 (σ y))
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) (σ y)).trans
      ((congrArg (X.δ 1) (hσ₂ y)).trans (a y).src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) (σ y)).symm.trans
      ((congrArg (X.δ 0) (hb y)).trans (b y).tgt_eq))
  have hc : ∀ y, HomotopyCategory.homMk (a y).toTruncated ≫
      HomotopyCategory.homMk (b y).toTruncated = HomotopyCategory.homMk (c y).toTruncated :=
    fun y => HomotopyCategory.homMk_comp_homMk
      (Edge.CompStruct.mk (e₀₁ := a y) (e₁₂ := b y) (e₀₂ := c y) (σ y) (hσ₂ y) (hb y)
        rfl).toTruncated
  refine ⟨G.hom, c, hG, fun y => ⟨(congrArg (SSet.IsCartesianEdge · (X.δ 1 (σ y))) hlift).mp (hσ y),
    Prod.ext (hσf y) (hσn y)⟩, fun {y z} e => ?_⟩
  have h₁ := homMk_component_square Γ hΓ₀ hF (e.map G.hom)
  have h₂ := homMk_component_square κ hκ₀ hκ₁ e
  refine (congrArg (· ≫ _) (hc y).symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h₂).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hc z)))))))

end RefinedNotions
