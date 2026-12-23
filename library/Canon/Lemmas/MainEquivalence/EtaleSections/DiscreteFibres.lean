import Canon.Lemmas.InfinityCat.ColimitOverLift
import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.AffineBase
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.MainEquivalence.EtaleSections.InjectiveTransport

/-!
# Left fibrations with discrete fibres

A left fibration has discrete fibres when spheres of positive dimension in its fibres extend to
discs.  This holds when the left fibration has a universal point whose image is initial over the
nerve of a category, and transport along an arrow that is monic for that point is then injective.

## Main definitions

* `MainEquivalence.HasDiscreteFibres`

## Main results

* `MainEquivalence.exists_homotopy_of_hasDiscreteFibres`: maps with joined values are homotopic
* `MainEquivalence.hasDiscreteFibres_of_isInitialOver`
* `MainEquivalence.isTransportInjective_of_isInitialOver`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat SatakeTheory.Tori

noncomputable section

namespace MainEquivalence

/-- The fibres of `p` have no higher homotopy groups. -/
def HasDiscreteFibres {E K : SSet.{u}} (p : E ⟶ K) : Prop :=
  ∀ (v : K _⦋0⦌) (n : ℕ) (u : (∂Δ[n + 2] : SSet.{u}) ⟶ E), u ≫ p = SSet.const v →
    ∃ w : Δ[n + 2] ⟶ E, ∂Δ[n + 2].ι ≫ w = u ∧ w ≫ p = SSet.const v

section

variable {E' K' E K : SSet.{u}} {g : E' ⟶ E} {p' : E' ⟶ K'} {p : E ⟶ K} {h : K' ⟶ K}

/-- Discreteness of the fibres passes to pullbacks. -/
theorem HasDiscreteFibres.of_isPullback (hp : HasDiscreteFibres p) (sq : IsPullback g p' p h) :
    HasDiscreteFibres p' := by
  intro v n u hu
  obtain ⟨w, hw, hwp⟩ := hp (h.app _ v) n (u ≫ g) (by
    rw [Category.assoc, sq.w, ← Category.assoc, hu, const_comp])
  refine ⟨sq.lift w (SSet.const v) (by rw [hwp, const_comp]), sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hw]
  · rw [Category.assoc, sq.lift_snd, hu, comp_const]

/-- Spheres in a fibre extend to discs when the fibres of a pullback through it are discrete. -/
theorem exists_fill_of_isPullback (sq : IsPullback g p' p h) (v : K' _⦋0⦌)
    (hp' : HasDiscreteFibres p') (n : ℕ) (u : (∂Δ[n + 2] : SSet.{u}) ⟶ E)
    (hu : u ≫ p = SSet.const (h.app _ v)) :
    ∃ w : Δ[n + 2] ⟶ E, ∂Δ[n + 2].ι ≫ w = u ∧ w ≫ p = SSet.const (h.app _ v) := by
  obtain ⟨w, hw, hwp⟩ := hp' v n (sq.lift u (SSet.const v) (by rw [hu, const_comp]))
    (sq.lift_snd _ _ _)
  exact ⟨w ≫ g, by rw [← Category.assoc, hw, sq.lift_fst],
    by rw [Category.assoc, sq.w, ← Category.assoc, hwp, const_comp]⟩

end

/-- **Maps into a left fibration with discrete fibres** are homotopic over the base when their
values are joined. -/
theorem exists_homotopy_of_hasDiscreteFibres {P B A : SSet.{u}} {p : P ⟶ B} (hp : leftFibrations p)
    (hd : HasDiscreteFibres p) {m m' : A ⟶ P} {φ : A ⟶ B} (hm : m ≫ p = φ) (hm' : m' ≫ p = φ)
    (h : ∀ v : A _⦋0⦌, IsVerticallyJoined p (m'.app _ v) (m.app _ v)) :
    ∃ H : A ⊗ Δ[1] ⟶ P, H ≫ p = fst _ _ ≫ φ ∧ ι₀ ≫ H = m ∧ ι₁ ≫ H = m' := by
  have sq := IsPullback.of_hasPullback p φ
  let s := sq.lift m (𝟙 A) (by rw [hm, Category.id_comp])
  let s' := sq.lift m' (𝟙 A) (by rw [hm', Category.id_comp])
  obtain ⟨H, hH, h₀, h₁⟩ := exists_section_homotopy
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) sq hp)
    (hd.of_isPullback sq) (m := s) (m' := s') (sq.lift_snd _ _ _) (sq.lift_snd _ _ _) fun v => by
      refine isVerticallyJoined_of_isPullback sq ?_ ?_
      · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, sq.lift_snd, sq.lift_snd]
      · rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, sq.lift_fst, sq.lift_fst]
        exact h v
  refine ⟨H ≫ pullback.fst p φ, ?_, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hH]
  · rw [reassoc_of% h₀, sq.lift_fst]
  · rw [reassoc_of% h₁, sq.lift_fst]

section Segal

variable {Y : SSet.{u}} [Y.IsStrictSegal] {θ : Y _⦋2⦌}

/-- A triangle of a nerve with degenerate last side. -/
theorem δ_one_eq_δ_two {b : Y _⦋0⦌} (h : Y.δ 0 θ = Y.σ 0 b) : Y.δ 1 θ = Y.δ 2 θ := by
  have hθ : θ = Y.σ 1 (Y.δ 2 θ) := by
    refine eq_of_δ_two_of_δ_zero (δ_comp_σ_succ_apply (1 : Fin 2) _).symm (h.trans ?_)
    refine Eq.trans (congrArg (Y.σ 0) ?_)
      (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).symm
    refine (δ_comp_σ_succ_apply (0 : Fin 1) b).symm.trans ((congrArg (Y.δ 1) h).symm.trans ?_)
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) θ).symm
  exact (congrArg (Y.δ 1) hθ).trans (δ_comp_σ_self_apply (1 : Fin 2) _)

/-- A triangle of a nerve with degenerate first side. -/
theorem δ_one_eq_δ_zero {b : Y _⦋0⦌} (h : Y.δ 2 θ = Y.σ 0 b) : Y.δ 1 θ = Y.δ 0 θ := by
  refine (altSlice.δ_zero_eq_δ_one_of_δ_two_eq_σ (h.trans (congrArg (Y.σ 0) ?_))).symm
  refine (δ_comp_σ_self_apply (0 : Fin 1) b).symm.trans ((congrArg (Y.δ 0) h).symm.trans ?_)
  exact δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) θ

/-- A homotopy between constant maps to a nerve has equal components at the ends of an edge. -/
theorem homotopyEdge_eq_of_const {X : SSet.{u}} {G : X ⊗ Δ[1] ⟶ Y} {a b : Y _⦋0⦌}
    (h₀ : ι₀ ≫ G = SSet.const a) (h₁ : ι₁ ≫ G = SSet.const b) {x x' : X _⦋0⦌} (e : Edge x x') :
    (homotopyEdge G x).edge = (homotopyEdge G x').edge := by
  let up := homotopyUpper G e
  let lo := homotopyLower G e
  have ha : (e.map (ι₀ ≫ G)).edge = Y.σ 0 a := by
    rw [h₀]
    exact InfinityCat.const_app_edge a e.edge
  have hb : (e.map (ι₁ ≫ G)).edge = Y.σ 0 b := by
    rw [h₁]
    exact InfinityCat.const_app_edge b e.edge
  exact lo.d₂.symm.trans ((δ_one_eq_δ_two (lo.d₀.trans hb)).symm.trans (lo.d₁.trans
    (up.d₁.symm.trans ((δ_one_eq_δ_zero (up.d₂.trans ha)).trans up.d₀))))

end Segal

/-- Every vertex of a boundary of dimension at least one is the end of an edge from the vertex
`0`. -/
theorem nonempty_edge_boundaryVertex (n : ℕ) (x : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    Nonempty (Edge (boundaryVertex (n + 1) 0) x) := by
  obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective x.1
  let e : (Δ[n + 2] : SSet.{u}) _⦋1⦌ := stdSimplex.edge (n + 2) 0 i (Fin.zero_le _)
  refine ⟨Edge.mk ⟨e, ?_⟩ (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · rw [boundary_obj_eq_univ 1 (n + 2) (by omega)]
    exact Set.mem_univ _
  · refine SSet.stdSimplex.ext _ _ fun j => ?_
    fin_cases j
    rfl
  · rw [← hi]
    refine SSet.stdSimplex.ext _ _ fun j => ?_
    fin_cases j
    rfl

variable {X W N : SSet.{u}} [N.IsStrictSegal] {P : X ⟶ W} (hP : leftFibrations P) {c : X _⦋0⦌}
  (hc : IsStronglyInitial c) {π : W ⟶ N} (hπ : IsInitialOver π (P.app _ c))

include hP hc hπ

/-- **A universal point that is initial over a category** makes the fibres discrete. -/
theorem hasDiscreteFibres_of_isInitialOver : HasDiscreteFibres P := by
  intro w n u hu
  obtain ⟨Θ, hΘ₀, hΘ₁, -⟩ := hc.exists_contraction
  let G := u ▷ Δ[1] ≫ Θ
  have hG₀ : ι₀ ≫ G = SSet.const c := by rw [ι₀_comp_assoc, hΘ₀, comp_const]
  have hG₁ : ι₁ ≫ G = u := by rw [ι₁_comp_assoc, hΘ₁, Category.comp_id]
  have hN₀ : ι₀ ≫ G ≫ P ≫ π = SSet.const (π.app _ (P.app _ c)) := by
    rw [reassoc_of% hG₀, const_comp, NatTrans.comp_app_apply]
  have hN₁ : ι₁ ≫ G ≫ P ≫ π = SSet.const (π.app _ w) := by
    rw [reassoc_of% hG₁, reassoc_of% hu, const_comp]
  let v₀ : (∂Δ[n + 2] : SSet.{u}) _⦋0⦌ := boundaryVertex (n + 1) 0
  let α : Edge (π.app _ (P.app _ c)) (π.app _ w) := (homotopyEdge (G ≫ P ≫ π) v₀).ofEq
    (by rw [hN₀, SSet.const_app_vertex]) (by rw [hN₁, SSet.const_app_vertex])
  obtain ⟨F, hF₀, hF₁, hF, -⟩ := IsInitialOver.exists_extension_ends (A := ∂Δ[n + 2]) (q := π)
    (G ≫ P) (SSet.const (P.app _ c)) (SSet.const w) (snd _ _ ≫ SSet.yonedaEquiv.symm α.edge)
    (by rw [reassoc_of% hG₀, const_comp, comp_const]) (by rw [reassoc_of% hG₁, hu, comp_const])
    (by
      refine (Category.assoc _ _ _).trans (cylinder_hom_ext ?_ ?_ fun x => ?_)
      · rw [hN₀, whiskerRight_snd_assoc, ι₀_snd_edge]
      · rw [hN₁, whiskerRight_snd_assoc, ι₁_snd_edge]
      · obtain ⟨e⟩ := nonempty_edge_boundaryVertex n x
        refine (homotopyEdge_eq_of_const hN₀ hN₁ e).symm.trans ?_
        exact (SSet.yonedaEquiv.apply_symm_apply α.edge).symm)
    (by rw [ι₀_snd_edge, const_comp]) (by rw [ι₁_snd_edge, const_comp]) fun m b _ => by
      rw [SSet.const_app_vertex]
      exact hπ
  obtain ⟨L, hL, hLG, hL₀⟩ := hP.exists_homotopy_lift ∂Δ[n + 2].ι F G (SSet.const c) hF.symm
    (by rw [hF₀, const_comp]) (by rw [hG₀, comp_const])
  refine ⟨ι₁ ≫ L, ?_, by rw [Category.assoc, hL, hF₁]⟩
  rw [← ι₁_comp_assoc, hLG, hG₁]

/-- **Transport is injective over arrows that are monic for the universal point.** -/
theorem isTransportInjective_of_isInitialOver {e : W _⦋1⦌}
    (he : ∀ θ θ' : N _⦋2⦌, N.δ 0 θ = π.app _ e → N.δ 0 θ' = π.app _ e → N.δ 1 θ = N.δ 1 θ' →
      N.δ 1 (N.δ 2 θ) = π.app _ (P.app _ c) → N.δ 2 θ = N.δ 2 θ') : IsTransportInjective P e := by
  rintro x₀ y₀ x₁ y₁ l₀ l₁ h₀ h₁ ⟨ν, hν⟩
  obtain ⟨v₀⟩ := hc.nonempty_edge x₀
  obtain ⟨v₁⟩ := hc.nonempty_edge x₁
  obtain ⟨m₀⟩ := hc.nonempty_edge y₀
  obtain ⟨m₁⟩ := hc.nonempty_edge y₁
  obtain ⟨t₀⟩ := hc.nonempty_compStruct v₀ l₀ m₀
  obtain ⟨t₁⟩ := hc.nonempty_compStruct v₁ l₁ m₁
  obtain ⟨t⟩ := hc.nonempty_compStruct m₀ ν m₁
  have hm : ((m₁.map P).map π).edge = ((m₀.map P).map π).edge := by
    refine ((t.map P).map π).d₁.symm.trans ((δ_one_eq_δ_two (b := π.app _ (P.app _ y₀)) ?_).trans
      ((t.map P).map π).d₂)
    refine ((t.map P).map π).d₀.trans ((congrArg (π.app _) hν).trans ?_)
    exact σ_naturality_apply π 0 _
  have hv : ((v₀.map P).map π).edge = ((v₁.map P).map π).edge := by
    refine ((t₀.map P).map π).d₂.symm.trans ((he ((t₀.map P).map π).simplex
      ((t₁.map P).map π).simplex ?_ ?_ ?_ ?_).trans ((t₁.map P).map π).d₂)
    · exact ((t₀.map P).map π).d₀.trans (congrArg (π.app _) h₀)
    · exact ((t₁.map P).map π).d₀.trans (congrArg (π.app _) h₁)
    · exact ((t₀.map P).map π).d₁.trans (hm.symm.trans ((t₁.map P).map π).d₁.symm)
    · exact (congrArg (N.δ 1) ((t₀.map P).map π).d₂).trans ((v₀.map P).map π).src_eq
  have hx : P.app _ x₀ = P.app _ x₁ := by
    rw [← l₀.src_eq, ← l₁.src_eq, δ_naturality_apply, δ_naturality_apply, h₀, h₁]
  have hd : N.δ 0 (N.σ 1 ((v₀.map P).map π).edge) = π.app _ (W.σ 0 (P.app _ x₀)) := by
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    exact (congrArg (N.σ 0) ((v₀.map P).map π).tgt_eq).trans (σ_naturality_apply π 0 _).symm
  obtain ⟨τ⟩ := hπ.exists_filled_triangle (v₀.map P) ((Edge.id (P.app _ x₀)).ofEq rfl hx) (v₁.map P)
    (N.σ 1 ((v₀.map P).map π).edge) (δ_comp_σ_succ_apply (1 : Fin 2) _) hd
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hv)
  obtain ⟨d, hd⟩ := exists_edge_of_span hP v₀ v₁ τ.simplex τ.d₂ τ.d₁
  exact ⟨d, hd.trans τ.d₀⟩

end MainEquivalence
