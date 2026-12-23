import Canon.Lemmas.RefinedNotions.ModuleComparison.Components
import Canon.Lemmas.RefinedNotions.ModuleComparison.MemberEdges
import Canon.Lemmas.RefinedNotions.ModuleComparison.VerticalEdges

/-!
# Projection formulas in a family

Let `f : s ⟶ t` be an edge of the base of a family of symmetric monoidal infinity-categories, `N`
an object over `t` and `M` one over `s`.  The pair of the restriction of `N` and of `M` maps to the
pair of `N` and the base change of `M`.  By the projection formula the tensor product of this edge
is Cartesian: it identifies the tensor product over `s` of `N` and `M` with that over `t` of `N` and
the base change of `M`.

## Main definitions and results

* `RefinedNotions.HasProjectionFormula p f`: the projection formula along an edge of the base.
* `RefinedNotions.hasProjectionFormula_of_exists`: one choice of pairs and tensor products suffices.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace RefinedNotions

/-- The *projection formula* along an edge `f` of the base of a family: let `e` be a coCartesian
edge over `f`, `b` the projection of a pair to its second member, the end of `e`, and `d` the edge
to the tensor product of the pair.  Then some edge `z` into the pair has a Cartesian edge as first
member, `e` as second member and a Cartesian edge as tensor product. -/
def HasProjectionFormula {X S : SSet.{u}} (p : X ⟶ S ⊗ NFin.{u}) (f : S _⦋1⦌) : Prop :=
  ∀ ⦃b e d : X _⦋1⦌⦄, IsCoCartesianEdge p b →
    p.app _ b = (S.σ 0 (S.δ 0 f), (NFin.rho 2 1).edge) →
    IsCoCartesianEdge p e → p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt 1)) → X.δ 0 e = X.δ 0 b →
    IsCoCartesianEdge p d → p.app _ d = (S.σ 0 (S.δ 0 f), (NFin.fold 2).edge) →
    X.δ 1 d = X.δ 1 b →
    ∃ z : X _⦋1⦌, p.app _ z = (f, NFin.{u}.σ 0 (NFin.pt 2)) ∧
      (∃ b₀ a₀ r, IsEdgeSquare z b₀ a₀ r ∧ SSet.IsCartesianEdge p r ∧
        p.app _ r = (f, NFin.{u}.σ 0 (NFin.pt 1)) ∧
        IsCoCartesianEdge p b₀ ∧ p.app _ b₀ = (S.σ 0 (S.δ 0 f), (NFin.rho 2 0).edge) ∧
        IsCoCartesianEdge p a₀ ∧ p.app _ a₀ = (S.σ 0 (S.δ 1 f), (NFin.rho 2 0).edge)) ∧
      (∃ a₁, IsEdgeSquare z b a₁ e ∧ IsCoCartesianEdge p a₁ ∧
        p.app _ a₁ = (S.σ 0 (S.δ 1 f), (NFin.rho 2 1).edge)) ∧
      ∃ a r, IsEdgeSquare z d a r ∧ SSet.IsCartesianEdge p r ∧
        p.app _ r = (f, NFin.{u}.σ 0 (NFin.pt 1)) ∧ IsCoCartesianEdge p a ∧
        p.app _ a = (S.σ 0 (S.δ 1 f), (NFin.fold 2).edge)

variable {X S : SSet.{u}} [Quasicategory X] [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}}

/-- The projection formula holds along `f` if for every single object over the target and every one
over the source it holds for one choice of the pairs and of the tensor products. -/
theorem hasProjectionFormula_of_exists (hp : IsCoCartesianFamily p) {s t : S _⦋0⦌} {f : Edge s t}
    (h : ∀ N M : X _⦋0⦌, p.app _ N = (t, NFin.pt 1) → p.app _ M = (s, NFin.pt 1) →
      ∃ (x y a M' P Q : X _⦋0⦌) (z : Edge x y) (b₀ : Edge y N) (b₁ : Edge y M') (d : Edge y Q)
        (a₀ : Edge x a) (a₁ : Edge x M) (c : Edge x P) (r₀ : Edge a N) (e : Edge M M')
        (r : Edge P Q),
        (p.app _ z.edge = (f.edge, NFin.{u}.σ 0 (NFin.pt 2)) ∧
          (p.app _ b₀.edge = (S.σ 0 t, (NFin.rho 2 0).edge) ∧ IsCoCartesianEdge p b₀.edge) ∧
          (p.app _ b₁.edge = (S.σ 0 t, (NFin.rho 2 1).edge) ∧ IsCoCartesianEdge p b₁.edge) ∧
          (p.app _ d.edge = (S.σ 0 t, (NFin.fold 2).edge) ∧ IsCoCartesianEdge p d.edge) ∧
          (p.app _ a₀.edge = (S.σ 0 s, (NFin.rho 2 0).edge) ∧ IsCoCartesianEdge p a₀.edge) ∧
          (p.app _ a₁.edge = (S.σ 0 s, (NFin.rho 2 1).edge) ∧ IsCoCartesianEdge p a₁.edge) ∧
          (p.app _ c.edge = (S.σ 0 s, (NFin.fold 2).edge) ∧ IsCoCartesianEdge p c.edge)) ∧
        (p.app _ r₀.edge = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p r₀.edge) ∧
        (p.app _ e.edge = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧ IsCoCartesianEdge p e.edge) ∧
        (p.app _ r.edge = (f.edge, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p r.edge) ∧
        HomotopyCategory.homMk z.toTruncated ≫ HomotopyCategory.homMk b₀.toTruncated =
          HomotopyCategory.homMk a₀.toTruncated ≫ HomotopyCategory.homMk r₀.toTruncated ∧
        HomotopyCategory.homMk z.toTruncated ≫ HomotopyCategory.homMk b₁.toTruncated =
          HomotopyCategory.homMk a₁.toTruncated ≫ HomotopyCategory.homMk e.toTruncated ∧
        HomotopyCategory.homMk z.toTruncated ≫ HomotopyCategory.homMk d.toTruncated =
          HomotopyCategory.homMk c.toTruncated ≫ HomotopyCategory.homMk r.toTruncated) :
    HasProjectionFormula p f.edge := by
  have := quasicategory_tensor_NFin S
  have hp₁ : InnerFibration p := hp.1.1
  intro b e d hb hpb he hpe heb hd hpd hdb
  rw [f.tgt_eq] at hpb hpd ⊢
  rw [f.src_eq]
  let bE : Edge (X.δ 1 b) (X.δ 0 b) := Edge.mk b rfl rfl
  let eE : Edge (X.δ 1 e) (X.δ 0 b) := Edge.mk e rfl heb
  let dE : Edge (X.δ 1 b) (X.δ 0 d) := Edge.mk d hdb rfl
  have hx : p.app _ (X.δ 1 b) = (t, NFin.pt 2) := by
    rw [δ_naturality_apply, hpb]
    exact congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 t) (NFin.rho 2 1).src_eq
  obtain ⟨b₀, hb₀x, hpb₀, hb₀⟩ := hp.1.2 (X.δ 1 b) (S.σ 0 t, (NFin.rho 2 0).edge) (by
    rw [hx]
    exact congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 t) (NFin.rho 2 0).src_eq)
  let b₀E : Edge (X.δ 1 b) (X.δ 0 b₀) := Edge.mk b₀ hb₀x rfl
  have hN : p.app _ (X.δ 0 b₀) = (t, NFin.pt 1) := by
    rw [δ_naturality_apply, hpb₀]
    exact congrArg₂ Prod.mk (δ_comp_σ_self_apply 0 t) (NFin.rho 2 0).tgt_eq
  have hM : p.app _ (X.δ 1 e) = (s, NFin.pt 1) := by
    rw [δ_naturality_apply, hpe]
    exact congrArg₂ Prod.mk f.src_eq (δ_comp_σ_succ_apply 0 (NFin.pt 1))
  obtain ⟨x, y, a, M', P, Q, z, c₀, c₁, d', a₀, a₁, c, r₀, e', r, ⟨hz, ⟨hpc₀, hc₀⟩, ⟨hpc₁, hc₁⟩,
    ⟨hpd', hd'⟩, ⟨hpa₀, ha₀⟩, ⟨hpa₁, ha₁⟩, hpc, hc⟩, ⟨hpr₀, hr₀⟩, ⟨hpe', he'⟩, ⟨hpr, hr⟩,
    e₀, e₁, e₂⟩ := h _ _ hN hM
  have hy : p.app _ y = (t, NFin.pt 2) := by
    rw [← c₀.src_eq, δ_naturality_apply, hpc₀]
    exact congrArg₂ Prod.mk (δ_comp_σ_succ_apply 0 t) (NFin.rho 2 0).src_eq
  have hM' : p.app _ M' = (t, NFin.pt 1) := by
    rw [← c₁.tgt_eq, δ_naturality_apply, hpc₁]
    exact congrArg₂ Prod.mk (δ_comp_σ_self_apply 0 t) (NFin.rho 2 1).tgt_eq
  -- the second members
  have hid : X.IsInvertibleEdge (Edge.id (X.δ 1 e)).edge :=
    ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  obtain ⟨v₁, hv₁, hvi₁, hcv₁⟩ := exists_vertical_comparison hp₁ (c := e') (c' := eE) he' he
    (hpe'.trans hpe.symm) (Edge.id _) (σ_naturality_apply p 0 _) hid
  have hpv₁ : p.app _ v₁.edge = (S.σ 0 t, NFin.{u}.σ 0 (NFin.pt 1)) :=
    hv₁.trans (congrArg ((S ⊗ NFin.{u}).σ 0) hM' :)
  obtain ⟨v', hv', hvx, hpv', hsq⟩ := exists_edge_of_members hp (s := t) (n := 2)
    (x := X.δ 1 b) (x' := y) (b := ![b₀, b]) (b' := ![c₀.edge, c₁.edge])
    (u := ![(Edge.id (X.δ 0 b₀)).edge, v₁.edge]) hx hy (Fin.forall_fin_two.2 ⟨hb₀, hb⟩)
    (Fin.forall_fin_two.2 ⟨hc₀, hc₁⟩) (Fin.forall_fin_two.2 ⟨hpb₀, hpb⟩)
    (Fin.forall_fin_two.2 ⟨hpc₀, hpc₁⟩) (Fin.forall_fin_two.2 ⟨hb₀x, rfl⟩)
    (Fin.forall_fin_two.2 ⟨c₀.src_eq, c₁.src_eq⟩)
    (Fin.forall_fin_two.2 ⟨(σ_naturality_apply p 0 _).trans (congrArg ((S ⊗ NFin.{u}).σ 0) hN :),
      hpv₁⟩)
    (Fin.forall_fin_two.2 ⟨(Edge.id _).src_eq.trans c₀.tgt_eq.symm,
      v₁.src_eq.trans c₁.tgt_eq.symm⟩)
    (Fin.forall_fin_two.2 ⟨(Edge.id _).tgt_eq, v₁.tgt_eq⟩)
  have hcv' : IsCoCartesianEdge p v' := by
    have key : ∀ (i : Fin 2) (b w u : X _⦋1⦌), IsEdgeSquare v' b w u → IsCoCartesianEdge p b →
        IsCoCartesianEdge p w → p.app _ b = (S.σ 0 t, (NFin.rho 2 i).edge) →
        IsCoCartesianEdge p u → ∃ l : X _⦋2⦌, X.δ 2 l = v' ∧
          p.app _ (X.δ 0 l) = (S.σ 0 t, (NFin.rho 2 i).edge) ∧
            IsCoCartesianEdge p (X.δ 0 l) ∧ IsCoCartesianEdge p (X.δ 1 l) := by
      rintro i _ _ _ ⟨l, l', h₂, rfl, h₁, rfl, rfl⟩ hb hw hpb hu
      exact ⟨l, h₂, hpb, hb, h₁ ▸ IsCoCartesianEdge.long_of_triangle hp₁ l' hw hu⟩
    refine isCoCartesianEdge_of_components hp (s := t) (n := 2) (hvx ▸ hx)
      (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact key 0 _ _ _ (hsq 0) hb₀ hc₀ hpb₀ (isCoCartesianEdge_σ hp₁ _)
    · exact key 1 _ _ _ (hsq 1) hb hc₁ hpb (isCoCartesianEdge_of_isInvertibleEdge hp₁ v₁ hvi₁)
  let v : Edge y (X.δ 1 b) := Edge.mk v' hv' hvx
  have hpv : p.app _ v.edge = (S ⊗ NFin.{u}).σ 0 (p.app _ y) :=
    hpv'.trans (congrArg ((S ⊗ NFin.{u}).σ 0) hy.symm :)
  have hiv : X.IsInvertibleEdge v.edge := hcv'.invStruct_of_degenerate hpv
  obtain ⟨v₂, hv₂, hvi₂, hcv₂⟩ := exists_vertical_comparison hp₁ (c := d') (c' := dE) hd' hd
    (hpd'.trans hpd.symm) v hpv hiv
  obtain ⟨l, hpl, hl, -⟩ := exists_comp_vertical hp₁ z v hpv hiv
  obtain ⟨l₂, hpl₂, hl₂, -, hcl₂⟩ := exists_comp_vertical hp₁ r v₂ hv₂ hvi₂
  have hsq₀ := (isEdgeSquare_iff v b₀E c₀ (Edge.id _)).1 (hsq 0)
  have hsq₁ := (isEdgeSquare_iff v bE c₁ v₁).1 (hsq 1)
  refine ⟨l.edge, hpl.trans hz, ⟨b₀, a₀.edge, r₀.edge, (isEdgeSquare_iff l b₀E a₀ r₀).2 ?_, hr₀,
    hpr₀, hb₀, hpb₀, ha₀, hpa₀⟩, ⟨a₁.edge, (isEdgeSquare_iff l bE a₁ eE).2 ?_, ha₁, hpa₁⟩,
    c.edge, l₂.edge, (isEdgeSquare_iff l dE c l₂).2 ?_, hcl₂ hr, hpl₂.trans hpr, hc, hpc⟩
  · rw [← hl, Category.assoc, hsq₀]
    exact (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _))).trans e₀
  · rw [← hl, Category.assoc, hsq₁, ← Category.assoc, e₁, Category.assoc, hcv₁]
    exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _))
  · rw [← hl, Category.assoc, ← hcv₂, ← Category.assoc, e₂, Category.assoc, hl₂]

end RefinedNotions
