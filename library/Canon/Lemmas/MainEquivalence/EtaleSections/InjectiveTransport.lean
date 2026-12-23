import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Gluing
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.StrictArrows
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.DiscreteSections

/-!
# Injective transport in a left fibration

An edge of the base of a left fibration carries the points over its source to points over its
target, up to paths in the fibres.  We say that transport along the edge is injective when points
over the source with joined images are joined.

## Main definitions

* `MainEquivalence.IsTransportInjective`

## Main results

* `MainEquivalence.IsTransportInjective.of_isPullback`, `IsTransportInjective.of_pullback`: pullback
* `MainEquivalence.nerveClasses_map_eq_of_isTransportInjective`: injective transports separate the
  maps out of a universal point
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat SatakeTheory.Tori

namespace MainEquivalence

/-- Points of the fibre at the source of an edge whose images along it are joined are joined. -/
def IsTransportInjective {E K : SSet.{u}} (p : E ⟶ K) (e : K _⦋1⦌) : Prop :=
  ∀ ⦃x₀ y₀ x₁ y₁ : E _⦋0⦌⦄ (l₀ : Edge x₀ y₀) (l₁ : Edge x₁ y₁), p.app _ l₀.edge = e →
    p.app _ l₁.edge = e → IsVerticallyJoined p y₀ y₁ → IsVerticallyJoined p x₀ x₁

section

variable {E K : SSet.{u}} {p : E ⟶ K} (hp : leftFibrations p)

include hp

/-- Images along an edge of points that are joined are joined. -/
theorem isVerticallyJoined_of_edges {x₀ y₀ x₁ y₁ : E _⦋0⦌} (h : IsVerticallyJoined p x₀ x₁)
    (l₀ : Edge x₀ y₀) (l₁ : Edge x₁ y₁) (hl : p.app _ l₀.edge = p.app _ l₁.edge) :
    IsVerticallyJoined p y₀ y₁ := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨c, hc⟩ := exists_edge_of_span hp v l₀ (K.σ 0 (p.app _ l₀.edge))
    (by
      rw [hv, ← (l₀.map p).src_eq]
      exact δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _)
    (δ_comp_σ_succ_apply (0 : Fin 2) _)
  replace hc := hc.trans (δ_comp_σ_self_apply (0 : Fin 2) _)
  obtain ⟨d, hd⟩ := exists_edge_of_span hp c l₁ (K.σ 1 (p.app _ l₀.edge))
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hc.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hl)
  refine ⟨d, hd.trans ?_⟩
  rw [← (l₀.map p).tgt_eq]
  exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _

/-- Points reached along one side of a triangle, and along the other two, are joined. -/
theorem isVerticallyJoined_of_triangle {x y z z' : E _⦋0⦌} (a : Edge x y) (b : Edge y z)
    (c : Edge x z') (σ : K _⦋2⦌) (h₂ : K.δ 2 σ = p.app _ a.edge) (h₀ : K.δ 0 σ = p.app _ b.edge)
    (h₁ : K.δ 1 σ = p.app _ c.edge) : IsVerticallyJoined p z' z := by
  obtain ⟨d, hd⟩ := exists_edge_of_span hp a c σ h₂ h₁
  exact isVerticallyJoined_of_edges hp (.refl y) d b (hd.trans h₀)

end

section

variable {E' K' E K : SSet.{u}} {g : E' ⟶ E} {p' : E' ⟶ K'} {p : E ⟶ K} {h : K' ⟶ K}
  (sq : IsPullback g p' p h)

include sq

/-- Points of a pullback with one projection are joined when their images are. -/
theorem isVerticallyJoined_of_isPullback {x y : E' _⦋0⦌} (hxy : p'.app _ x = p'.app _ y)
    (hj : IsVerticallyJoined p (g.app _ x) (g.app _ y)) : IsVerticallyJoined p' x y := by
  obtain ⟨v, hv⟩ := hj
  obtain ⟨w, -, hw⟩ := InfinityCat.exists_edge_of_isPullback sq v
    ((Edge.id (p'.app _ x)).ofEq rfl hxy) (hv.trans ((congrArg _
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x)).trans
        (σ_naturality_apply h 0 _).symm))
  exact ⟨w, hw⟩

/-- Injectivity of transport passes to pullbacks. -/
theorem IsTransportInjective.of_isPullback {e : K' _⦋1⦌}
    (he : IsTransportInjective p (h.app _ e)) : IsTransportInjective p' e := by
  have hw : ∀ {n : ℕ} (x : E' _⦋n⦌), p.app _ (g.app _ x) = h.app _ (p'.app _ x) := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) x
  intro x₀ y₀ x₁ y₁ l₀ l₁ h₀ h₁ ⟨u, hu⟩
  refine isVerticallyJoined_of_isPullback sq ?_ (he (l₀.map g) (l₁.map g)
    ((hw _).trans (congrArg _ h₀)) ((hw _).trans (congrArg _ h₁)) ⟨u.map g, (hw _).trans
      ((congrArg _ hu).trans ((σ_naturality_apply h 0 _).trans (congrArg _ (hw _).symm)))⟩)
  rw [← l₀.src_eq, ← l₁.src_eq, δ_naturality_apply, δ_naturality_apply, h₀, h₁]

/-- Injectivity of transport in a pullback gives injectivity along the image of an edge. -/
theorem IsTransportInjective.of_pullback {e : K' _⦋1⦌} (he : IsTransportInjective p' e) :
    IsTransportInjective p (h.app _ e) := by
  intro x₀ y₀ x₁ y₁ l₀ l₁ h₀ h₁ ⟨ν, hν⟩
  obtain ⟨m₀, hm₀, hn₀⟩ := exists_app_of_isPullback sq l₀.edge e h₀
  obtain ⟨m₁, hm₁, hn₁⟩ := exists_app_of_isPullback sq l₁.edge e h₁
  have hy : p'.app _ (E'.δ 0 m₀) = p'.app _ (E'.δ 0 m₁) := by
    rw [δ_naturality_apply, δ_naturality_apply, hn₀, hn₁]
  have hx : ∀ (i : Fin 2) {a b : E _⦋0⦌} (l : Edge a b) {m : E' _⦋1⦌}, g.app _ m = l.edge →
      g.app _ (E'.δ i m) = E.δ i l.edge := fun i _ _ l _ hm => by
    rw [δ_naturality_apply, hm]
  obtain ⟨κ, hκ⟩ := isVerticallyJoined_of_isPullback sq hy
    ⟨ν.ofEq ((hx 0 l₀ hm₀).trans l₀.tgt_eq).symm ((hx 0 l₁ hm₁).trans l₁.tgt_eq).symm,
      hν.trans (congrArg (fun a => K.σ 0 (p.app _ a)) ((hx 0 l₀ hm₀).trans l₀.tgt_eq).symm)⟩
  obtain ⟨μ, hμ⟩ := he (Edge.mk m₀ rfl rfl) (Edge.mk m₁ rfl rfl) hn₀ hn₁ ⟨κ, hκ⟩
  refine ⟨(μ.map g).ofEq ((hx 1 l₀ hm₀).trans l₀.src_eq) ((hx 1 l₁ hm₁).trans l₁.src_eq), ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) μ.edge).trans ?_
  refine (congrArg (h.app _) hμ).trans ((σ_naturality_apply h 0 _).trans (congrArg _ ?_))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) _).symm.trans
    (congrArg (p.app _) ((hx 1 l₀ hm₀).trans l₀.src_eq))

end

/-- **Maps out of a universal point are separated by injective transports.**  Two maps with one
composite along which transport is injective have the same class. -/
theorem nerveClasses_map_eq_of_isTransportInjective {X W : SSet.{u + 1}} [Quasicategory W]
    {P : X ⟶ W} (hP : leftFibrations P) {J : Type (u + 1)} [Category.{u} J] (L : nerve J ⟶ W)
    {a b b' : J} {s t : a ⟶ b} {π : b ⟶ b'} (h : s ≫ π = t ≫ π) {c : X _⦋0⦌}
    (hc : IsStronglyInitial c) (hca : P.app _ c = L.app (op ⦋0⦌) (ComposableArrows.mk₀ a))
    (hπ : IsTransportInjective P ((nerve.edgeMk π).map L).edge) :
    (nerveClasses L).map s = (nerveClasses L).map t := by
  obtain ⟨x₀, l₀, hx₀, hl₀⟩ := hP.exists_edge_lift c (((nerve.edgeMk s).map L).ofEq hca.symm rfl)
  obtain ⟨x₁, l₁, hx₁, hl₁⟩ := hP.exists_edge_lift c (((nerve.edgeMk t).map L).ofEq hca.symm rfl)
  obtain ⟨y₀, m₀, -, hm₀⟩ := hP.exists_edge_lift x₀ (((nerve.edgeMk π).map L).ofEq hx₀.symm rfl)
  obtain ⟨y₁, m₁, -, hm₁⟩ := hP.exists_edge_lift x₁ (((nerve.edgeMk π).map L).ofEq hx₁.symm rfl)
  obtain ⟨y, n, -, hn⟩ := hP.exists_edge_lift c
    (((nerve.edgeMk (s ≫ π)).map L).ofEq hca.symm rfl)
  have τ₀ := ((nerve.nonempty_compStruct_iff s π (s ≫ π)).2 rfl).some.map L
  have τ₁ := ((nerve.nonempty_compStruct_iff t π (s ≫ π)).2 h.symm).some.map L
  obtain ⟨v, hv⟩ := hπ m₀ m₁ hm₀ hm₁ (isVerticallyJoined_of_span hP
    (isVerticallyJoined_of_triangle hP l₀ m₀ n τ₀.simplex (τ₀.d₂.trans hl₀.symm)
      (τ₀.d₀.trans hm₀.symm) (τ₀.d₁.trans hn.symm))
    (isVerticallyJoined_of_triangle hP l₁ m₁ n τ₁.simplex (τ₁.d₂.trans hl₁.symm)
      (τ₁.d₀.trans hm₁.symm) (τ₁.d₁.trans hn.symm)))
  obtain ⟨ρ⟩ := hc.nonempty_compStruct l₀ v l₁
  have hid : (Edge.id (L.app (op ⦋0⦌) (ComposableArrows.mk₀ b))).edge = P.app _ v.edge := by
    rw [hv, hx₀]
    rfl
  exact ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·)
    (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj W) _).symm)).trans
      ((TwoCells.nonempty_compStruct_iff ((nerve.edgeMk s).map L) (Edge.id _)
        ((nerve.edgeMk t).map L)).1 ⟨(ρ.map P).ofEq hl₀ hid.symm hl₁⟩)

end MainEquivalence
