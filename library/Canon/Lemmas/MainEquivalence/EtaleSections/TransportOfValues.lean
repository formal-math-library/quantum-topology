import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.ElementsSymmetry
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.LanglandsSpectral.SL.LiftsAlongSquare
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.ChartMap.FamilyEdges
import Canon.Lemmas.MainEquivalence.EtaleSections.DiscreteFibres

/-!
# Transport of sections from transport of values

Suppose that the points of a left fibration are families of points of another one with discrete
fibres.  Two families are joined when all their values are.  So transport of families along an edge
is injective when transport of values is injective along edges that complete the given one to common
quotients of its source.

## Main definitions

* `MainEquivalence.HasCommonEnds`

## Main results

* `MainEquivalence.isTransportInjective_of_values`
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits InfinityCat SatakeTheory.Tori LanglandsSpectral

namespace MainEquivalence

/-- Every edge out of the source of `e` has a common end with `e`, reached by an edge in `A`. -/
def HasCommonEnds {K : SSet.{u}} (e : K _⦋1⦌) (A : Set (K _⦋1⦌)) : Prop :=
  ∀ ⦃b : K _⦋0⦌⦄ (h : Edge (K.δ 1 e) b), ∃ σ σ' : K _⦋2⦌, K.δ 2 σ = h.edge ∧ K.δ 2 σ' = e ∧
    K.δ 1 σ' = K.δ 1 σ ∧ K.δ 0 σ ∈ A

/-- Common ends are kept when the set of edges grows. -/
theorem HasCommonEnds.mono {K : SSet.{u}} {e : K _⦋1⦌} {A B : Set (K _⦋1⦌)} (h : HasCommonEnds e A)
    (hAB : A ⊆ B) : HasCommonEnds e B := fun _ l =>
  let ⟨σ, σ', h₁, h₂, h₃, h₄⟩ := h l
  ⟨σ, σ', h₁, h₂, h₃, hAB h₄⟩

variable {K Γ P P' Z : SSet.{u}} [Quasicategory K] {f : P ⟶ K} (hf : leftFibrations f) {z : Γ ⟶ K}
  (hz : leftFibrations z) {f' : P' ⟶ Γ} {gP : P' ⟶ P} (sq : IsPullback gP f' f z) {r : Z ⟶ Γ}
  (hr : leftFibrations r) (hd : HasDiscreteFibres r) (c : P' ⟶ Z) (hc : c ≫ r = f')

include hf hz hr hd in
/-- **Transport is injective when it is so on values.** -/
theorem isTransportInjective_of_values
    (hinj : ∀ {T : SSet.{u}} (t : T ⟶ K), leftFibrations t → Function.Injective (mapπ₀
      (liftsAlong sq c hc (z := t) (z' := pullback.snd t z) (g := pullback.fst t z)
        pullback.condition.symm)))
    {e : K _⦋1⦌}
    (hN : HasCommonEnds e {a | ∀ γ : Γ _⦋1⦌, z.app _ γ = a → IsTransportInjective r γ}) :
    IsTransportInjective f e := by
  intro x₀ y₀ x₁ y₁ l₀ l₁ h₀ h₁ hy
  have hx : ∀ {x y : P _⦋0⦌} (l : Edge x y), f.app _ l.edge = e → f.app _ x = K.δ 1 e :=
    fun l hl => (l.map f).src_eq.symm.trans (congrArg (K.δ 1) hl)
  obtain ⟨i, hi, hia⟩ := underObjects.isStronglyInitial_id (K.δ 1 e)
  let t := underObjects.base (𝟙 K) (K.δ 1 e)
  have ht : leftFibrations t := underObjects.leftFibrations_base (𝟙 K) _
  obtain ⟨m₀, hm₀, hmi₀⟩ := hf.exists_map_of_isStronglyInitial t hi x₀ ((hx l₀ h₀).trans hia.symm)
  obtain ⟨m₁, hm₁, hmi₁⟩ := hf.exists_map_of_isStronglyInitial t hi x₁ ((hx l₁ h₁).trans hia.symm)
  suffices hπ : π₀.mk (vertexOfMap m₀ hm₀) = π₀.mk (vertexOfMap m₁ hm₁) by
    have := hf.kanComplex_mapOver t
    obtain ⟨H, hH, hH₀, hH₁⟩ := exists_homotopy_of_mapOverEdge
      (HigherCat.nonempty_edge_of_π₀_mk_eq _ hπ).some
    rw [mapOverVertex_vertexOfMap] at hH₀ hH₁
    refine ⟨(componentEdge H hH₀ hH₁ i).ofEq hmi₀ hmi₁, ?_⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH _) _).trans ?_
    refine (σ_naturality_apply t 0 i).trans (congrArg _ ?_)
    exact hia.trans (hx l₀ h₀).symm
  refine hinj t ht ?_
  rw [mapπ₀_mk, mapπ₀_mk]
  obtain ⟨n₀, hn₀, hng₀, hv₀⟩ := exists_mapOverVertex_liftsAlong sq c hc
    (z := t) (z' := pullback.snd t z) (g := pullback.fst t z) pullback.condition.symm
    (vertexOfMap m₀ hm₀)
  obtain ⟨n₁, hn₁, hng₁, hv₁⟩ := exists_mapOverVertex_liftsAlong sq c hc
    (z := t) (z' := pullback.snd t z) (g := pullback.fst t z) pullback.condition.symm
    (vertexOfMap m₁ hm₁)
  have hcond : ∀ {n : ℕ} (x : (pullback t z) _⦋n⦌), t.app _ ((pullback.fst t z).app _ x) =
      z.app _ ((pullback.snd t z).app _ x) := fun x => by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pullback.condition]
  obtain ⟨H, hH, hH₀, hH₁⟩ := exists_homotopy_of_hasDiscreteFibres hr hd
    (m := n₀ ≫ c) (m' := n₁ ≫ c) (φ := pullback.snd t z) (by rw [Category.assoc, hc, hn₀])
    (by rw [Category.assoc, hc, hn₁]) fun v => by
      obtain ⟨α⟩ := hi.nonempty_edge ((pullback.fst t z).app _ v)
      obtain ⟨σ, σ', hσ₂, hσ'₂, hσ'₁, hσ⟩ := hN ((α.map t).ofEq hia rfl)
      have hv : K.δ 1 (K.δ 0 σ) = z.app _ ((pullback.snd t z).app _ v) := by
        refine (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) σ).symm.trans
          ((congrArg (K.δ 0) hσ₂).trans ((α.map t).tgt_eq.trans ?_))
        exact hcond v
      obtain ⟨γ', γe, -, hγe⟩ := hz.exists_edge_lift ((pullback.snd t z).app _ v)
        (Edge.mk (K.δ 0 σ) hv rfl)
      have hts : leftFibrations (pullback.snd t z) :=
        MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
          (IsPullback.of_hasPullback t z) ht
      obtain ⟨v', w, -, hw⟩ := hts.exists_edge_lift v γe
      have hwz : t.app _ (w.map (pullback.fst t z)).edge = K.δ 0 σ :=
        (hcond w.edge).trans ((congrArg (z.app _) hw).trans hγe)
      have hμ : ∀ {n : pullback t z ⟶ P'}, n ≫ f' = pullback.snd t z →
          r.app _ (w.map (n ≫ c)).edge = γe.edge := fun {n} hn => by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app (?_ : (n ≫ c) ≫ r =
          pullback.snd t z) (op ⦋1⦌)) w.edge).trans hw
        rw [Category.assoc, hc, hn]
      refine hσ γe.edge hγe (w.map (n₁ ≫ c)) (w.map (n₀ ≫ c)) (hμ hn₁) (hμ hn₀) ?_
      obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_two_simplex_of_innerFibration ht.innerFibration α.edge
        (w.map (pullback.fst t z)).edge (α.tgt_eq.trans (w.map (pullback.fst t z)).src_eq.symm) σ
        hσ₂ hwz.symm
      let β : Edge i ((pullback.fst t z).app _ v') := Edge.mk ((underObjects (𝟙 K) _).δ 1 τ)
        ((δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl τ).symm.trans
          ((congrArg _ hτ₂).trans α.src_eq))
        ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).trans
          ((congrArg _ hτ₀).trans (w.map (pullback.fst t z)).tgt_eq))
      have hβ : t.app _ β.edge = K.δ 1 σ := (δ_naturality_apply t 1 τ).trans (congrArg _ hτ)
      have key : ∀ {m : _ ⟶ P} {x y : P _⦋0⦌} (l : Edge x y), f.app _ l.edge = e → m ≫ f = t →
          m.app _ i = x → ∃ κ : Edge y (m.app _ ((pullback.fst t z).app _ v')),
            f.app _ κ.edge = K.δ 0 σ' := fun {m x y} l hl hm hmi =>
        exists_edge_of_span hf l ((β.map m).ofEq hmi rfl) σ' (hσ'₂.trans hl.symm)
          (hσ'₁.trans (hβ.symm.trans
            (ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋1⦌)) β.edge).symm))
      obtain ⟨κ₀, hκ₀⟩ := key l₀ h₀ hm₀ hmi₀
      obtain ⟨κ₁, hκ₁⟩ := key l₁ h₁ hm₁ hmi₁
      have hn : IsVerticallyJoined f' (n₁.app _ v') (n₀.app _ v') := by
        refine isVerticallyJoined_of_isPullback sq ?_ ?_
        · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hn₀, hn₁]
        · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hng₀, hng₁,
            mapOverVertex_vertexOfMap, mapOverVertex_vertexOfMap]
          exact isVerticallyJoined_of_edges hf (isVerticallyJoined_of_span hf hy (.refl _)) κ₁ κ₀
            (hκ₁.trans hκ₀.symm)
      obtain ⟨ν, hν⟩ := hn
      refine ⟨ν.map c, ?_⟩
      have hcr : ∀ {n : ℕ} (x : P' _⦋n⦌), r.app _ (c.app _ x) = f'.app _ x := fun x => by
        rw [← NatTrans.comp_app_apply, hc]
      exact (hcr _).trans (hν.trans (congrArg _ (hcr _).symm))
  exact π₀_mk_eq_of_homotopy H hH (hH₀.trans hv₀.symm) (hH₁.trans hv₁.symm)

end MainEquivalence
