import Canon.ChainFactorization.HigherCentre
import Canon.Models.FurtherTheory.SetCentres.Total

/-!
# Functors of two variables to families of sets

A map of two variables to the families of sets that lies over a smash product has a member for
each pair of indices.  When it sends coCartesian morphisms to coCartesian ones, the total sets
of its values are Segal in each variable.

## Main results

* `FurtherTheory.SetCentres.exists_pairIndex`: the pairs of indices.
* `FurtherTheory.SetCentres.isSegal_slice`: the functors of one variable are Segal.
* `FurtherTheory.SetCentres.exists_detects`: when a member is detected.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  ChainFactorization

noncomputable section

namespace FurtherTheory.SetCentres

variable {T : SSet.{1}} {J : Type 1} [Category.{0} J] {τ : T ⟶ NFin.{1}} {σ : J ⥤ FinPtd.{1}}
  {Φ : T ⊗ nerve J ⟶ nerve TypeProd}

/-- The map of pointed finite sets at an edge of `T`. -/
abbrev indexMap (τ : T ⟶ NFin.{1}) {t t' : T _⦋0⦌} (e : Edge t t') :
    nerveEquiv (C := FinPtd.{1}) (τ.app _ t) ⟶ nerveEquiv (C := FinPtd.{1}) (τ.app _ t') :=
  nerve.homEquiv (C := FinPtd.{1}) (e.map τ)

/-- At a degenerate edge this is the identity. -/
theorem indexMap_id (τ : T ⟶ NFin.{1}) (t : T _⦋0⦌) : indexMap τ (Edge.id t) = 𝟙 _ :=
  (congrArg (nerve.homEquiv (C := FinPtd.{1})) (Edge.map_id t τ)).trans
    (nerve.homEquiv_id (C := FinPtd.{1}) _)

/-- The smash product at a pair of an edge and a morphism. -/
theorem pairMap_smashProj {t t' : T _⦋0⦌} (e : Edge t t') {i j : J} (f : i ⟶ j) :
    pairMap (D := FinPtd.{1}) (smashProj τ (nerveMap σ)) e f =
      FinPtd.smash.map ((indexMap τ e, σ.map f) :
        (nerveEquiv (C := FinPtd.{1}) (τ.app _ t), σ.obj i) ⟶
          (nerveEquiv (C := FinPtd.{1}) (τ.app _ t'), σ.obj j)) := by
  apply (nerve.homEquiv (C := FinPtd.{1})).symm.injective
  refine ((nerve.homEquiv (C := FinPtd.{1})).symm_apply_apply _).trans (Edge.ext ?_)
  have h : (τ.app _ e.edge : ComposableArrows FinPtd.{1} 1) =
      ComposableArrows.mk₁ (indexMap τ e) :=
    ((nerve.mk₁_homEquiv_apply (C := FinPtd.{1}) (e.map τ)).trans
      (ComposableArrows.mk₁_hom _)).symm
  refine (congrArg (fun x : ComposableArrows FinPtd.{1} 1 =>
    Functor.prod' x (ComposableArrows.mk₁ f ⋙ σ) ⋙ FinPtd.smash) h).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The values of a map over a smash product have a member for each pair of indices, and a
morphism keeps the members of the pairs of which it keeps both. -/
theorem exists_pairIndex (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap σ)) :
    ∃ P : ∀ t j, Fin ((slice Φ t).obj j).card ≃
        Fin (nerveEquiv (C := FinPtd.{1}) (τ.app _ t)).card × Fin (σ.obj j).card,
      ∀ {t t' : T _⦋0⦌} (e : Edge t t') {j j' : J} (f : j ⟶ j') (i),
        (pairMap Φ e f).index i ≠ none ↔
          indexMap τ e (P t j i).1 ≠ none ∧ σ.map f (P t j i).2 ≠ none := by
  have key : ∀ {A : T ⊗ nerve J ⟶ nerve FinPtd.{1}} (_ : A = smashProj τ (nerveMap σ)),
      ∃ P : ∀ t j, Fin ((slice A t).obj j).card ≃
        Fin (nerveEquiv (C := FinPtd.{1}) (τ.app _ t)).card × Fin (σ.obj j).card,
      ∀ {t t' : T _⦋0⦌} (e : Edge t t') {j j' : J} (f : j ⟶ j')
        (i : Fin ((slice A t).obj j).card), pairMap A e f i ≠ none ↔
          indexMap τ e (P t j i).1 ≠ none ∧ σ.map f (P t j i).2 ≠ none := by
    rintro _ rfl
    refine ⟨fun t j => finProdFinEquiv.symm, fun {t t'} e {j j'} f i => ?_⟩
    refine (congrArg (fun φ : Fin _ → Option (Fin _) => φ i ≠ none)
      (pairMap_smashProj (τ := τ) (σ := σ) e f)).to_iff.trans ?_
    change ((indexMap τ e (finProdFinEquiv.symm i).1).bind fun x =>
      (σ.map f (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)) ≠ none ↔ _
    cases indexMap τ e (finProdFinEquiv.symm i).1 <;>
      cases σ.map f (finProdFinEquiv.symm i).2 <;> simp
  obtain ⟨P, hP⟩ := key hΦ
  refine ⟨P, fun {t t'} e {j j'} f i => ?_⟩
  have h : pairMap (Φ ≫ nerveMap TypeProd.index) e f = TypeProd.index.map (pairMap Φ e f) :=
    homEquiv_map_nerveMap TypeProd.index ((pairEdge e f).map Φ)
  exact (congrArg (fun φ : Fin _ → Option (Fin _) => φ i ≠ none) h).symm.to_iff.trans (hP e f i)

/-- The maps of a morphism at a pair with a coCartesian image are bijections. -/
theorem bijective_pairMap {t t' : T _⦋0⦌} {e : Edge t t'} {i j : J} {f : i ⟶ j}
    (h : IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge e f).edge)) (k) :
    Function.Bijective ((pairMap Φ e f).map k) := by
  have h' : ComposableArrows.mk₁ (pairMap Φ e f) = Φ.app _ (pairEdge e f).edge :=
    (nerve.mk₁_homEquiv_apply ((pairEdge e f).map Φ)).trans (ComposableArrows.mk₁_hom _)
  exact (TypeProd.isCoCartesianEdge_mk₁_iff _).1 (h' ▸ h) k

/-- When the morphisms of a class have coCartesian images, the total sets of the values at a
vertex are Segal. -/
theorem isSegal_slice (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap σ)) (W : MorphismProperty J)
    (t : T _⦋0⦌) (hW : ∀ {i j : J} (f : i ⟶ j), W f →
      IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge (Edge.id t) f).edge)) :
    IsSegal σ W (slice Φ t ⋙ total) := by
  obtain ⟨P, hP⟩ := exists_pairIndex hΦ
  intro κ X Y f hf h
  refine bijective_total (fun k => (slice Φ t).map (f k)) (fun k => bijective_pairMap (hW _ (hf k)))
    fun i => ?_
  have h₁ : indexMap τ (Edge.id t) (P t X i).1 ≠ none := by
    rw [indexMap_id]
    exact Option.some_ne_none _
  obtain ⟨k, hk, hu⟩ := h (P t X i).2
  exact ⟨k, (hP (Edge.id t) (f k) i).2 ⟨h₁, hk⟩, fun l hl => hu l ((hP (Edge.id t) (f l) i).1 hl).2⟩

/-- A member is detected by an edge and a morphism that keep only its indices and have a
coCartesian image. -/
theorem exists_detects (hΦ : Φ ≫ TypeProd.proj = smashProj τ (nerveMap σ)) (t : T _⦋0⦌) (j : J)
    (hk : ∀ (a : Fin (nerveEquiv (C := FinPtd.{1}) (τ.app _ t)).card) (b : Fin (σ.obj j).card),
      ∃ (t' : T _⦋0⦌) (e : Edge t t') (j' : J) (f : j ⟶ j'),
        (nerveEquiv (C := FinPtd.{1}) (τ.app _ t')).card = 1 ∧ (σ.obj j').card = 1 ∧
          (∀ a', indexMap τ e a' ≠ none ↔ a' = a) ∧ (∀ b', σ.map f b' ≠ none ↔ b' = b) ∧
            IsCoCartesianEdge TypeProd.proj (Φ.app _ (pairEdge e f).edge))
    (i : Fin ((slice Φ t).obj j).card) : Detects Φ t j i := by
  obtain ⟨P, hP⟩ := exists_pairIndex hΦ
  obtain ⟨t', e, j', f, ht, hj, ha, hb, hc⟩ := hk (P t j i).1 (P t j i).2
  refine ⟨t', e, j', f, ?_, fun i' => ?_, fun k => (bijective_pairMap hc k).1⟩
  · have h := Fintype.card_congr (P t' j')
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ht, hj] at h
    exact h
  · rw [hP, ha, hb]
    exact ⟨fun h => (P t j).injective (Prod.ext h.1 h.2), fun h => h ▸ ⟨rfl, rfl⟩⟩

end FurtherTheory.SetCentres

end
