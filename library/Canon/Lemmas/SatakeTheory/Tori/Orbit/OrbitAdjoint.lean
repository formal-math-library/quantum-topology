import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FamilyTensor.Pairs
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunctionOver
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.SatakeTheory.Tori.Orbit.SplitAdjoint
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# The right adjoint of an orbit map

An orbit map `V ↦ V · y` moves the colours that do not act on the module and is determined by its
values where there are no such colours.  So it has a right adjoint over the base as soon as it has
one there, and this right adjoint keeps the colours.

See more: Lurie, *Higher algebra*, Proposition 7.3.2.6.

## Main results

* `SatakeTheory.exists_adjunction_of_factors`: the right adjoint, with its colours.
* `SatakeTheory.areNaturallyEquivalentOver_orbit_colours`: the colours of the orbit map.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace SatakeTheory

section Factors

variable {S : SSet.{u}} [Quasicategory S] {M N : SSet.QCat.{u}} {C : SSet.{u}} {pM : M.obj ⟶ S}
  {pN : N.obj ⟶ S} {pC : C ⟶ S} {κ : M.obj ⟶ C} {γ : N.obj ⟶ C}

/-- **A right adjoint over the base from one factor.**  Let a map `P` of coCartesian fibrations keep
a structure, and let the fibres be products of it and of the fibres at ends, by transport.  If `P`
has right adjoints at the ends, it has a right adjoint over the base, which keeps the structure. -/
theorem exists_adjunction_of_factors (P : M ⟶ N) (hP : P.hom ≫ pN = pM)
    (hM : IsCoCartesianFibration pM) (hN : IsCoCartesianFibration pN)
    (hC : IsCoCartesianFibration pC)
    (hPc : ∀ e, IsCoCartesianEdge pM e → IsCoCartesianEdge pN (P.hom.app _ e))
    (hκ : κ ≫ pC = pM) (hγ : γ ≫ pC = pN) (hκγ : AreNaturallyEquivalentOver pC (P.hom ≫ γ) κ)
    (hsplit : ∀ s : S _⦋0⦌, ∃ (t : S _⦋0⦌) (g : SSet.Edge s t)
      (a : (fibre pM s : SSet.{u}) ⟶ fibre pM t) (b : (fibre pN s : SSet.{u}) ⟶ fibre pN t),
      IsAssociatedFunctor pM g a ∧ IsAssociatedFunctor pN g b ∧
      IsEquivalence (lift (fibreMap κ hκ s) a) ∧ IsEquivalence (lift (fibreMap γ hγ s) b) ∧
      ∃ (hMt : Quasicategory (fibre pM t : SSet.{u})) (hNt : Quasicategory (fibre pN t : SSet.{u}))
        (G : (⟨(fibre pN t : SSet.{u}), hNt⟩ : SSet.QCat.{u}) ⟶ ⟨(fibre pM t : SSet.{u}), hMt⟩),
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap P.hom hP t)) G)) :
    ∃ (ρ : N ⟶ M) (adj : InfinityCat.Adjunction P ρ), adj.IsOver pM pN ∧
      AreNaturallyEquivalentOver pC (ρ.hom ≫ κ) γ := by
  have := hM.1
  have := hN.1
  have := hC.1
  have hfib : ∀ s : S _⦋0⦌, ∃ (hMs : Quasicategory (fibre pM s : SSet.{u}))
      (hNs : Quasicategory (fibre pN s : SSet.{u})),
      (∃ (G : (⟨(fibre pN s : SSet.{u}), hNs⟩ : SSet.QCat.{u}) ⟶ ⟨(fibre pM s : SSet.{u}), hMs⟩),
        Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap P.hom hP s)) G)) ∧
      ∀ (G : (⟨(fibre pN s : SSet.{u}), hNs⟩ : SSet.QCat.{u}) ⟶ ⟨(fibre pM s : SSet.{u}), hMs⟩)
        (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap P.hom hP s)) G),
        IsInvertibleTransformation (adj.counit ≫ fibreMap γ hγ s) := fun s => by
    obtain ⟨t, g, a, b, ha, hb, hA, hB, hMt, hNt, G₀, ⟨adj₀⟩⟩ := hsplit s
    have hMs := hA.1
    have hNs := hB.1
    have := quasicategory_fibre pC s
    have h₁ : AreNaturallyEquivalent (fibreMap P.hom hP s ≫ fibreMap γ hγ s) (fibreMap κ hκ s) := by
      have h := hκγ.fibreMap (p := pM) (hF := by rw [Category.assoc, hγ, hP]) (hG := hκ) s
      convert h using 1
      rw [← cancel_mono (fibre pC s).ι]
      simp [Straightening.fibreMap_ι, Straightening.fibreMap_ι_assoc]
    have h₂ := (ha.areNaturallyEquivalent_comp_fibreMap hN P.hom hP hPc hb).symm
    refine ⟨hMs, hNs, ?_, fun G adj => ?_⟩
    · exact exists_rightAdjoint_of_factor (A := ⟨(fibre pM s : SSet.{u}), hMs⟩)
        (B := ⟨(fibre pN s : SSet.{u}), hNs⟩) (A₀ := ⟨(fibre pM t : SSet.{u}), hMt⟩)
        (B₀ := ⟨(fibre pN t : SSet.{u}), hNt⟩) (L := ObjectProperty.homMk (fibreMap P.hom hP s))
        (L₀ := ObjectProperty.homMk (fibreMap P.hom hP t)) hA hB h₁ h₂ adj₀
    · exact isInvertibleTransformation_counit_of_factor (A := ⟨(fibre pM s : SSet.{u}), hMs⟩)
        (B := ⟨(fibre pN s : SSet.{u}), hNs⟩) (A₀ := ⟨(fibre pM t : SSet.{u}), hMt⟩)
        (B₀ := ⟨(fibre pN t : SSet.{u}), hNt⟩) (L := ObjectProperty.homMk (fibreMap P.hom hP s))
        (L₀ := ObjectProperty.homMk (fibreMap P.hom hP t)) hA hB h₁ h₂ adj
  obtain ⟨ρ, adj, hadj⟩ := exists_adjunction_isOver_of_fibres (r := pN) (ρ := 𝟙 S) P
    (Category.comp_id pN) hP (hP ▸ isIsofibration_of_isCoCartesianFibration hM) hM hN hPc
    fun s => by
      obtain ⟨h₁, h₂, ⟨G₀, ⟨a⟩⟩, -⟩ := hfib s
      exact ⟨h₁, h₂, G₀, a, fun y => by
        refine isInvertibleEdge_of_edge_eq (f := Edge.id _) ?_ (isInvertibleEdge_id s)
        refine Eq.trans ?_
          (ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp pN s) _) _).symm
        exact congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => S.map θ.op s) (Subsingleton.elim _ _)⟩
  rw [hP] at hadj
  refine ⟨ρ, adj, hadj, ?_⟩
  obtain ⟨-, hρ, hη, hε, hσ, hτ⟩ := hadj
  have hinv : IsInvertibleTransformation (adj.counit ≫ γ) := fun k => by
    obtain ⟨hMs, hNs, -, h⟩ := hfib (pN.app _ k)
    obtain ⟨adj', hadj'⟩ := exists_adjunction_fibreMap hP hρ adj hη hε hσ hτ (pN.app _ k)
    have hk := (h _ adj' ⟨k, mem_fibre_of_app_eq (𝟙 _) (by simp)⟩).map (fibre pC _).ι
    refine isInvertibleEdge_of_edge_eq ?_ hk
    change (fibre pC _).ι.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [Category.assoc, Category.assoc, Straightening.fibreMap_ι, reassoc_of% hadj',
      lift_whiskerRight_assoc]
    exact congrArg (fun c : Δ[1] ⟶ N.obj => lift c (𝟙 Δ[1]) ≫ adj.counit ≫ γ)
      (const_comp _ (fibre pN _).ι)
  refine CatTransfer.areNaturallyEquivalentOver_trans hC
    (CatTransfer.areNaturallyEquivalentOver_comp_left ρ.hom
      (CatTransfer.areNaturallyEquivalentOver_symm hC hκγ))
    (areNaturallyEquivalentOver_of_transformation (adj.counit ≫ γ) ?_ ?_ ?_ hinv)
  · rw [← Category.assoc, adj.ι₀_counit, Category.assoc]
  · rw [← Category.assoc, adj.ι₁_counit, Category.id_comp]
  · rw [Category.assoc, hγ, hε, Category.assoc, Category.assoc, hγ, hP, hρ]

end Factors

variable {O C D : Type u} [Category.{0} O] [Category.{0} C] [Category.{0} D] {A : O ⥤ C}
  {J : C ⥤ O} {E R R' E' : SSet.{u}} {q : E ⟶ nerve O} {r : R ⟶ nerve C} {col : E ⟶ R} {ν : D ⥤ C}
  {w : D ⥤ O} {aR : R' ⟶ R} {pR : R' ⟶ nerve D} {aE : E' ⟶ E}

/-- **The colours of an orbit map** are those that are kept: their transport along the action. -/
theorem areNaturallyEquivalentOver_orbit_colours (hr : IsCoCartesianFibration r)
    (hcol : col ≫ r = q ≫ nerveMap A)
    (hcc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (col.app _ e)) {T : R ⟶ E}
    (hT : AreNaturallyEquivalentOver r (T ≫ col) (𝟙 R)) {h : ν ⋙ J ⟶ w} {θ : ν ⟶ w ⋙ A}
    (hθ : InfinityCat.nerveHomotopy h ≫ nerveMap A = InfinityCat.nerveHomotopy θ) {P : R' ⟶ E'}
    (hP : IsTransportOf q h pR (aR ≫ T) (P ≫ aE)) {κ : R' ⟶ R} (hκ : IsTransportOf r θ pR aR κ) :
    AreNaturallyEquivalentOver r (P ≫ aE ≫ col) κ := by
  obtain ⟨K, hK, hK₀, hK₁, hKe⟩ := hP
  obtain ⟨H, hH, hH₀, rfl, hHe⟩ := hκ
  have key := hr.areNaturallyEquivalentOver_ends (K ≫ col) H ?_ (fun k => hcc _ (hKe k)) hHe ?_
  · rwa [← Category.assoc ι₁, hK₁, Category.assoc] at key
  · rw [Category.assoc, hcol, hH, reassoc_of% hK, hθ]
  · rw [← Category.assoc ι₀, hK₀, hH₀, Category.assoc]
    have := CatTransfer.areNaturallyEquivalentOver_comp_left aR hT
    rwa [Category.comp_id] at this

end SatakeTheory
