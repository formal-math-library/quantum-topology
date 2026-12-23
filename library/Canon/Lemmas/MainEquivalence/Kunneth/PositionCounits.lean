import Canon.Lemmas.InfinityCat.AdjunctionOverFibre
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.LanglandsTheory.Sections.Fibres.PositionClasses

/-!
# Counits at the positions of a tuple

Let pullback between families on correspondences have a right adjoint over the operators.  The
objects over a tuple are families of sections at its positions, and at each position the counit of
the adjunction is an arrow from a restricted section through which all such arrows factor once.

## Main definitions

* `MainEquivalence.hoMapPosition`: restriction of sections at a position.

## Main results

* `MainEquivalence.exists_bijective_comp_of_square`: counits across squares of equivalences.
* `MainEquivalence.exists_counit_of_adjunction`: counits at the positions.
-/

universe w

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat LanglandsSpectral
  LanglandsTheory LanglandsTheory.Sections
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace MainEquivalence

/-- **Counits pass across a square of equivalences.** -/
theorem exists_bijective_comp_of_square {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] {T : C ⥤ C'} {T' : D ⥤ D'} [T.IsEquivalence] [T'.Full]
    [T'.Faithful] {M : C ⥤ D} {Φ : C' ⥤ D'} (hsq : T ⋙ Φ = M ⋙ T') {m : C} {d : D}
    (ε : Φ.obj (T.obj m) ⟶ T'.obj d)
    (hε : ∀ x, Function.Bijective fun t : x ⟶ T.obj m => Φ.map t ≫ ε) :
    ∃ e : M.obj m ⟶ d, ∀ x, Function.Bijective fun t : x ⟶ m => M.map t ≫ e := by
  refine ⟨T'.preimage (eqToHom (Functor.congr_obj hsq m).symm ≫ ε),
    (bijective_comp_iff_of_square T T' M Φ hsq _).1 fun x => ?_⟩
  simpa using hε x

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {σ₀ : ComposableArrows O 0} (g : W' ⟶ W) (hω : g ≫ ω = ω')
  (hβ : g ≫ β = β') (r : Fin (π.obj (σ₀.obj 0)).card)

/-- Restriction of sections at a position of a tuple, on homotopy categories. -/
abbrev hoMapPosition :=
  mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (mapPosition σ₀ g hω r)
    (mapPosition_base σ₀ g hω hβ r)))

/-- A counit of pullback in the fibre over a tuple is one at every position. -/
theorem exists_counit_position [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    [Quasicategory (tupleFibre ω β p σ₀)] [Quasicategory (tupleFibre ω' β' p σ₀)]
    {m : (vertexSections ω β p σ₀) _⦋0⦌} {d : (vertexSections ω' β' p σ₀) _⦋0⦌}
    (ε : (mapHomotopyCategory ((truncation 2).map (fibreMap
      (correspondenceFamily.pullback p g hω hβ) (correspondenceFamily.pullback_proj p g hω hβ)
        (σ₀ : (nerve O) _⦋0⦌)))).obj
        (HomotopyCategory.mk ((toFibre ω β p σ₀).app _ m)) ⟶
          HomotopyCategory.mk ((toFibre ω' β' p σ₀).app _ d))
    (hε : ∀ x, Function.Bijective fun t : x ⟶ HomotopyCategory.mk ((toFibre ω β p σ₀).app _ m) =>
      (mapHomotopyCategory ((truncation 2).map (fibreMap (correspondenceFamily.pullback p g hω hβ)
        (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)))).map t ≫ ε) :
    ∃ c : (hoMapPosition g hω hβ r).obj (HomotopyCategory.mk ((MarkedPair.restriction p
        (toParts ω σ₀ r) rfl).app _ m)) ⟶ HomotopyCategory.mk ((MarkedPair.restriction p
          (toParts ω' σ₀ r) rfl).app _ d),
      ∀ v, Function.Bijective fun t : v ⟶ _ => (hoMapPosition g hω hβ r).map t ≫ c := by
  have := hp.1
  let T := mapHomotopyCategory ((truncation 2).map (toFibre ω β p σ₀))
  let T' := mapHomotopyCategory ((truncation 2).map (toFibre ω' β' p σ₀))
  let M := mapHomotopyCategory ((truncation 2).map (pullbackSections p σ₀ g hω hβ))
  let Φ := mapHomotopyCategory ((truncation 2).map (fibreMap
    (correspondenceFamily.pullback p g hω hβ)
    (correspondenceFamily.pullback_proj p g hω hβ) (σ₀ : (nerve O) _⦋0⦌)))
  have hT : T.IsEquivalence := isEquivalence_hoFunctor_map
    (LevelFibre.isEquivalence_toFibre ω β p σ₀ hp)
  have hT' : T'.IsEquivalence := isEquivalence_hoFunctor_map
    (LevelFibre.isEquivalence_toFibre ω' β' p σ₀ hp)
  have hsq : T ⋙ Φ = M ⋙ T' := (mapHomotopyCategory_comp _ _).symm.trans
    ((congrArg (fun f => mapHomotopyCategory ((truncation 2).map f))
      (toFibre_fibreMap p σ₀ g hω hβ)).trans (mapHomotopyCategory_comp _ _))
  obtain ⟨e, key⟩ := exists_bijective_comp_of_square (T := T) (T' := T') (M := M) (Φ := Φ) hsq
    (m := HomotopyCategory.mk m) (d := HomotopyCategory.mk d) ε hε
  have h : MarkedPair.restriction p (toParts ω σ₀ r) rfl ≫ MarkedPair.restriction p
      (mapPosition σ₀ g hω r) (mapPosition_base σ₀ g hω hβ r) =
        pullbackSections p σ₀ g hω hβ ≫ MarkedPair.restriction p (toParts ω' σ₀ r) rfl := by
    rw [MarkedPair.restriction_comp, MarkedPair.restriction_comp]
    congr 1
    exact mapPosition_toParts σ₀ g hω r
  let R := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (toParts ω σ₀ r)
    (rfl : toParts ω σ₀ r ≫ vertexBase ω β σ₀ = _)))
  let R' := mapHomotopyCategory ((truncation 2).map (MarkedPair.restriction p (toParts ω' σ₀ r)
    (rfl : toParts ω' σ₀ r ≫ vertexBase ω' β' σ₀ = _)))
  have h' : (hoMapPosition g hω hβ r).obj (R.obj (HomotopyCategory.mk m)) =
      R'.obj (M.obj (HomotopyCategory.mk m)) :=
    congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) m)
  exact ⟨eqToHom h' ≫ R'.map e, fun v => bijective_position_of_sections g hω hβ e key r v h'⟩

/-- **Right adjoints of pullback have counits at the positions of a tuple.** -/
theorem exists_counit_of_adjunction [Quasicategory (B ⊗ NFin.{w})] (hp : IsCoCartesianFibration p)
    [InnerFibration (correspondenceFamily.proj ω β p)]
    [InnerFibration (correspondenceFamily.proj ω' β' p)]
    {hE : Quasicategory (correspondenceFamily ω β p)}
    {hE' : Quasicategory (correspondenceFamily ω' β' p)}
    {G : (⟨correspondenceFamily ω' β' p, hE'⟩ : SSet.QCat.{w}) ⟶ ⟨correspondenceFamily ω β p, hE⟩}
    {adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (correspondenceFamily.pullback p g hω hβ)) G}
    (hadj : adj.IsOver (correspondenceFamily.proj ω β p) (correspondenceFamily.proj ω' β' p))
    (d : (vertexSections ω' β' p σ₀) _⦋0⦌) :
    ∃ m : (vertexSections ω β p σ₀) _⦋0⦌,
      (toFamily ω β p σ₀).app _ m = G.hom.app _ ((toFamily ω' β' p σ₀).app _ d) ∧
      ∃ c : (hoMapPosition g hω hβ r).obj (HomotopyCategory.mk ((MarkedPair.restriction p
        (toParts ω σ₀ r) rfl).app _ m)) ⟶ HomotopyCategory.mk ((MarkedPair.restriction p
          (toParts ω' σ₀ r) rfl).app _ d),
        ∀ v, Function.Bijective fun t : v ⟶ _ => (hoMapPosition g hω hβ r).map t ≫ c := by
  have : Quasicategory (tupleFibre ω β p σ₀) :=
    quasicategory_fibre (correspondenceFamily.proj ω β p) _
  have : Quasicategory (tupleFibre ω' β' p σ₀) :=
    quasicategory_fibre (correspondenceFamily.proj ω' β' p) _
  obtain ⟨a⟩ := hadj.exists_fibreAdjunction (σ₀ : (nerve O) _⦋0⦌)
  obtain ⟨m, hm⟩ := exists_toFibre_eq ((fibreMap G.hom hadj.2.1 (σ₀ : (nerve O) _⦋0⦌)).app _
    ((toFibre ω' β' p σ₀).app _ d))
  refine ⟨m, congrArg (fun z => z.1) hm, ?_⟩
  let A := a.homotopyCategoryAdjunction
  let y : ((truncation 2).obj (tupleFibre ω' β' p σ₀)).HomotopyCategory :=
    HomotopyCategory.mk ((toFibre ω' β' p σ₀).app _ d)
  let Φ := mapHomotopyCategory ((truncation 2).map (fibreMap
    (correspondenceFamily.pullback p g hω hβ) (correspondenceFamily.pullback_proj p g hω hβ)
      (σ₀ : (nerve O) _⦋0⦌)))
  have key : ∀ z : ((truncation 2).obj (tupleFibre ω β p σ₀)).HomotopyCategory,
      z = (mapHomotopyCategory ((truncation 2).map (fibreMap G.hom hadj.2.1 _))).obj y →
        ∃ ε : Φ.obj z ⟶ y, ∀ x, Function.Bijective fun t : x ⟶ z => Φ.map t ≫ ε := by
    rintro _ rfl
    exact ⟨A.counit.app y, fun x => (congrArg Function.Bijective (funext fun t =>
      A.homEquiv_counit x y t)).mp (A.homEquiv x y).symm.bijective⟩
  obtain ⟨ε, hε⟩ := key _ (congrArg HomotopyCategory.mk hm)
  exact exists_counit_position g hω hβ r hp ε hε

end MainEquivalence

end
