import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.LanglandsSpectral.SL.FibreOverInitial
import Canon.Lemmas.LanglandsSpectral.SL.FinalSquares
import Canon.Lemmas.RefinedNotions.FamilyRestriction.Adjunction

/-!
# Restriction to the fibre over an initial object

Let `X` be a coCartesian family of symmetric monoidal infinity-categories over `S` and `s₀` an
initial object of `S`.  If single objects have Cartesian edges from the fibre over `s₀`, all
objects have, and these form one transformation from a map `R : X ⟶ X_{s₀}` over `N(Fin_*)` to the
identity.  Over each object of `S` the map `R` keeps inert coCartesian edges.

## Main results

* `RefinedNotions.exists_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌}

/-- **Restriction to the fibre over an initial object**, with its Cartesian edges, keeps inert
coCartesian edges. -/
theorem exists_restriction (hp : IsCoCartesianFamily p) (hs₀ : IsStronglyInitial s₀)
    (h : ∀ {t : S _⦋0⦌} (f : Edge s₀ t) (x : X _⦋0⦌), p.app _ x = (t, NFin.pt 1) →
      ∃ e : X _⦋1⦌, X.δ 0 e = x ∧ p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧
        SSet.IsCartesianEdge p e) :
    ∃ (R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})) (ρ : X ⊗ Δ[1] ⟶ X),
      ι₀ ≫ ρ = R ≫ (fibre (p ≫ fst S NFin.{u}) s₀).ι ∧ ι₁ ≫ ρ = 𝟙 X ∧
      ρ ≫ p ≫ snd S NFin.{u} = fst X Δ[1] ≫ p ≫ snd S NFin.{u} ∧
      (∀ x, SSet.IsCartesianEdge p (yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ρ))) ∧
      ∀ (t : S _⦋0⦌) (e : X _⦋1⦌), IsCoCartesianEdge p e →
        (p ≫ fst S NFin.{u}).app _ e = S.σ 0 t →
        NFin.IsInertEdge ((p ≫ snd S NFin.{u}).app _ e) →
        IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ e) := by
  have hlift : lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u}) = p := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have := hp.1.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (S ⊗ NFin.{u} : SSet.{u}) := quasicategory_tensorObj _ _
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : InnerFibration (lift (p ≫ fst S NFin.{u}) (p ≫ snd S NFin.{u})) := hlift.symm ▸ hp.1.1
  choose G c hG hc hnat using fun t => exists_isOperadMap_isCartesianEdge hp
    (hs₀.nonempty_edge t).some fun x hx => h (hs₀.nonempty_edge t).some x hx
  have hmem : ∀ x : X _⦋0⦌, x ∈ (fibre (p ≫ fst S NFin.{u})
      ((p ≫ fst S NFin.{u}).app _ x)).obj (op ⦋0⦌) := fun x => (vertex_mem_fibre_iff _ _ _).2 rfl
  obtain ⟨R, ρ, hρ₀, hρ₁, hρn, hρ⟩ := LanglandsSpectral.exists_cartesian_coreflection
    (p := p ≫ fst S NFin.{u}) (q := p ≫ snd S NFin.{u}) hs₀ (fun _ => True) fun x =>
      ⟨(c _ ⟨x, hmem x⟩).edge, (congrArg _ (c _ ⟨x, hmem x⟩).src_eq).trans
        ((vertex_mem_fibre_iff _ _ _).1 (Subtype.prop _)), (c _ ⟨x, hmem x⟩).tgt_eq,
        congrArg Prod.snd (hc _ ⟨x, hmem x⟩).2,
        (congrArg (SSet.IsCartesianEdge · _) hlift).mpr (hc _ ⟨x, hmem x⟩).1, trivial⟩
  refine ⟨R, ρ, hρ₀, hρ₁, hρn,
    fun x => (congrArg (SSet.IsCartesianEdge · _) hlift).mp (hρ x).1, fun t e he het hen => ?_⟩
  have := (hp.2 s₀).isCoCartesianFibration.1
  have : Quasicategory (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u}) :=
    quasicategory_of_innerFibration (familyFibreProj p s₀)
  -- Cartesian edges are final among the edges out of the fibre
  have hfin : ∀ {a : (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u}) _⦋0⦌} {x : X _⦋0⦌}
      (ε : Edge (X := X) a.1 x), SSet.IsCartesianEdge p ε.edge →
      (p ≫ snd S NFin.{u}).app _ ε.edge = NFin.{u}.σ 0 ((p ≫ snd S NFin.{u}).app _ x) →
      LanglandsSpectral.IsHoFinal (fibre (p ≫ fst S NFin.{u}) s₀).ι ε := fun ε hε hn =>
    overObjects.bijective_map_comp_of_isStronglyFinal
      (LanglandsSpectral.isStronglyFinal_pointOfEdge_fibre (p := p ≫ fst S NFin.{u})
        (q := p ≫ snd S NFin.{u}) hs₀ ε ((congrArg (SSet.IsCartesianEdge · _) hlift).mpr hε)
        ((isInvertibleEdge_iff_edge _).2 ⟨(Edge.InvStruct.invStructId _).ofEq hn.symm⟩))
  let e' : (fibre (p ≫ fst S NFin.{u}) t : SSet.{u}) _⦋1⦌ :=
    ⟨e, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, het.symm⟩⟩
  let E := Edge.mk' e'
  have hE : IsCoCartesianEdge (familyFibreProj p s₀) (E.map (G t)).edge := ((hG t).2 e' ⟨hen,
    IsCoCartesianEdge.of_isPullback (isPullback_fibre_lift (p ≫ fst S NFin.{u})
      (p ≫ snd S NFin.{u}) t) ((congrArg (IsCoCartesianEdge · e) hlift).mpr he)⟩).2
  have hρc : ∀ x, (p ≫ snd S NFin.{u}).app _ (MapEdge.component ρ hρ₀ hρ₁ x).edge =
      NFin.{u}.σ 0 ((p ≫ snd S NFin.{u}).app _ x) := fun x => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hρn, lift_fst_assoc, const_comp]
    exact yonedaEquiv_const_one _
  exact LanglandsSpectral.isCoCartesianEdge_of_final_squares (fibre (p ≫ fst S NFin.{u}) s₀).ι
    (hp.2 s₀).isCoCartesianFibration.1 (hfin (c t _) (hc t _).1 (congrArg Prod.snd (hc t _).2))
    (hfin (c t _) (hc t _).1 (congrArg Prod.snd (hc t _).2))
    (hfin (MapEdge.component ρ hρ₀ hρ₁ _) ((congrArg (SSet.IsCartesianEdge · _) hlift).mp
      (hρ _).1) (hρc _))
    (hfin (MapEdge.component ρ hρ₀ hρ₁ _) ((congrArg (SSet.IsCartesianEdge · _) hlift).mp
      (hρ _).1) (hρc _))
    (E.map (G t)) ((E.map (fibre (p ≫ fst S NFin.{u}) t).ι).map R)
    (E.map (fibre (p ≫ fst S NFin.{u}) t).ι) (hnat t E).symm
    (homMk_component_square ρ hρ₀ hρ₁ (E.map (fibre (p ≫ fst S NFin.{u}) t).ι)).symm hE

end RefinedNotions
