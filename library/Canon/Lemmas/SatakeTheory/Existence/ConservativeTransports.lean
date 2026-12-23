import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.HomotopyIndex

/-!
# CoCartesian edges from jointly conservative transports

In a family over the nerve of a category let the transports along some arrows out of an object be
jointly conservative.  A map from a coCartesian fibration to the family then keeps the coCartesian
edges over an arrow to this object as soon as it keeps those over these arrows and over their
composites with it.

## Main definitions and results

* `SatakeTheory.AreConservative`: jointly conservative transports.
* `SatakeTheory.KeepsTransports`: a map keeps the coCartesian edges over an arrow.
* `SatakeTheory.KeepsTransports.of_areConservative`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] {A B : SSet.{max u v}} {p : A ⟶ nerve C} {q : B ⟶ nerve C}

/-- The transports along some arrows out of an object are jointly conservative: an edge over its
identity is coCartesian as soon as, for each of these arrows, it is the difference of two
coCartesian edges over it. -/
def AreConservative (q : B ⟶ nerve C) {z : C} {ι : Type*} {w : ι → C} (g : ∀ i, z ⟶ w i) : Prop :=
  ∀ {a b : B _⦋0⦌} (d : Edge a b), q.app _ d.edge = ComposableArrows.mk₁ (𝟙 z) →
    (∀ i, ∃ (c : B _⦋0⦌) (e : Edge a c) (e' : Edge b c),
      q.app _ e'.edge = ComposableArrows.mk₁ (g i) ∧ IsCoCartesianEdge q e.edge ∧
        IsCoCartesianEdge q e'.edge ∧ Nonempty (Edge.CompStruct d e' e)) →
      IsCoCartesianEdge q d.edge

variable (p q) in
/-- A map carries the coCartesian edges over an arrow to coCartesian edges. -/
def KeepsTransports (Φ : A ⟶ B) {x y : C} (f : x ⟶ y) : Prop :=
  ∀ e : A _⦋1⦌, p.app _ e = ComposableArrows.mk₁ f → IsCoCartesianEdge p e →
    IsCoCartesianEdge q (Φ.app _ e)

/-- The long side of a triangle lies over the composite of the arrows of the others. -/
theorem app_edge_of_compStruct {x y z : C} {f : x ⟶ y} {g : y ⟶ z} {a b c : A _⦋0⦌} {d : Edge a b}
    {e : Edge b c} {l : Edge a c} (t : Edge.CompStruct d e l)
    (hd : p.app _ d.edge = ComposableArrows.mk₁ f) (he : p.app _ e.edge = ComposableArrows.mk₁ g) :
    p.app _ l.edge = ComposableArrows.mk₁ (f ≫ g) := by
  have h : p.app _ t.simplex = ComposableArrows.mk₂ f g := nerve_ext_two
    ((δ_naturality_apply p 2 _).symm.trans
      ((congrArg (p.app _) t.d₂).trans (hd.trans (nerve.δ₂_mk₂_eq f g).symm)))
    ((δ_naturality_apply p 0 _).symm.trans
      ((congrArg (p.app _) t.d₀).trans (he.trans (nerve.δ₀_mk₂_eq f g).symm)))
  exact (congrArg (p.app _) t.d₁.symm).trans ((δ_naturality_apply p 1 _).trans
    ((congrArg ((nerve C).δ 1) h).trans (nerve.δ₁_mk₂_eq f g)))

/-- A map that keeps the coCartesian edges over two arrows keeps those over their composite. -/
theorem KeepsTransports.comp (hp : IsCoCartesianFibration p) (hq : InnerFibration q) {Φ : A ⟶ B}
    {x y z : C} {f : x ⟶ y} {g : y ⟶ z} (hf : KeepsTransports p q Φ f)
    (hg : KeepsTransports p q Φ g) : KeepsTransports p q Φ (f ≫ g) := by
  intro e hpe he
  obtain ⟨d, hd, hpd, hdc⟩ := hp.2 (A.δ 1 e) (ComposableArrows.mk₁ f)
    ((nerve.edgeMk f).src_eq.trans ((nerve.edgeMk (f ≫ g)).src_eq.symm.trans
      ((congrArg ((nerve C).δ 1) hpe.symm).trans (δ_naturality_apply p 1 e).symm)))
  obtain ⟨t, ht₂, ht₁, ht⟩ := hdc.exists_two_simplex e hd.symm (ComposableArrows.mk₂ f g)
    ((nerve.δ₂_mk₂_eq f g).trans hpd.symm) ((nerve.δ₁_mk₂_eq f g).trans hpe.symm)
  have h₀ : IsCoCartesianEdge q (Φ.app _ (A.δ 0 t)) := hg _
    ((δ_naturality_apply p 0 t).trans ((congrArg ((nerve C).δ 0) ht).trans (nerve.δ₀_mk₂_eq f g)))
    (IsCoCartesianEdge.second_of_triangle hp.1 t (ht₂.symm ▸ hdc) (ht₁.symm ▸ he))
  have h := IsCoCartesianEdge.long_of_triangle hq (Φ.app _ t)
    ((δ_naturality_apply Φ 2 t) ▸ ht₂.symm ▸ hf d hpd hdc) ((δ_naturality_apply Φ 0 t) ▸ h₀)
  rwa [← δ_naturality_apply, ht₁] at h

/-- **CoCartesian edges from jointly conservative transports.** -/
theorem KeepsTransports.of_areConservative (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {Φ : A ⟶ B} (hΦ : Φ ≫ q = p) {y z : C} (f : y ⟶ z)
    {ι : Type*} {w : ι → C} {g : ∀ i, z ⟶ w i} (hg : AreConservative q g)
    (h₁ : ∀ i, KeepsTransports p q Φ (g i)) (h₂ : ∀ i, KeepsTransports p q Φ (f ≫ g i)) :
    KeepsTransports p q Φ f := by
  subst hΦ
  have := hp.1
  have := hq.1
  have := quasicategory_of_innerFibration (Φ ≫ q)
  have := quasicategory_of_innerFibration q
  intro e hpe he
  let e' : Edge (A.δ 1 e) (A.δ 0 e) := Edge.mk e rfl rfl
  -- a coCartesian edge with the same source, and the difference
  obtain ⟨l, hl, hql, hlc⟩ := hq.2 (Φ.app _ (A.δ 1 e)) (ComposableArrows.mk₁ f)
    ((congrArg ((nerve C).δ 1) hpe.symm).trans (δ_naturality_apply (Φ ≫ q) 1 e).symm)
  let l' : Edge (Φ.app _ (A.δ 1 e)) (B.δ 0 l) := Edge.mk l hl rfl
  obtain ⟨t, ht₂, ht₁, ht⟩ := hlc.exists_two_simplex (Φ.app _ e)
    ((δ_naturality_apply Φ 1 e).symm.trans hl.symm) (ComposableArrows.mk₂ f (𝟙 z))
    ((nerve.δ₂_mk₂_eq f (𝟙 z)).trans hql.symm)
    ((nerve.δ₁_mk₂_eq f (𝟙 z)).trans ((congrArg ComposableArrows.mk₁ (Category.comp_id f)).trans
      hpe.symm))
  let d : Edge (B.δ 0 l) (Φ.app _ (A.δ 0 e)) := Edge.mk (B.δ 0 t)
    ((δ_comp_δ_apply (S := B) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) t).symm.trans
      (congrArg (B.δ 0) ht₂))
    ((δ_comp_δ_apply (S := B) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl t).symm.trans
      ((congrArg (B.δ 0) ht₁).trans (δ_naturality_apply Φ 0 e).symm))
  have hd : q.app _ d.edge = ComposableArrows.mk₁ (𝟙 z) :=
    (δ_naturality_apply q 0 t).trans ((congrArg ((nerve C).δ 0) ht).trans (nerve.δ₀_mk₂_eq f (𝟙 z)))
  let ld : Edge.CompStruct l' d (e'.map Φ) := Edge.CompStruct.mk t ht₂ rfl ht₁
  have hdc : IsCoCartesianEdge q d.edge := hg d hd fun i => by
    obtain ⟨r, hr, hqr, hrc⟩ := hp.2 (A.δ 0 e) (ComposableArrows.mk₁ (g i))
      ((nerve.edgeMk (g i)).src_eq.trans ((nerve.edgeMk f).tgt_eq.symm.trans
        ((congrArg ((nerve C).δ 0) hpe.symm).trans (δ_naturality_apply (Φ ≫ q) 0 e).symm)))
    let r' : Edge (A.δ 0 e) (A.δ 0 r) := Edge.mk r hr rfl
    obtain ⟨s, hs⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk e'.toTruncated ≫
      HomotopyCategory.homMk r'.toTruncated)
    obtain ⟨ts⟩ := (TwoCells.nonempty_compStruct_iff e' r' s).2 hs.symm
    have hsc : IsCoCartesianEdge (Φ ≫ q) s.edge := ts.d₁ ▸
      IsCoCartesianEdge.long_of_triangle hp.1 ts.simplex (ts.d₂.symm ▸ he) (ts.d₀.symm ▸ hrc)
    have hΦs := h₂ i s.edge (app_edge_of_compStruct ts hpe hqr) hsc
    obtain ⟨m, hm⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk d.toTruncated ≫
      HomotopyCategory.homMk (r'.map Φ).toTruncated)
    obtain ⟨tm⟩ := (TwoCells.nonempty_compStruct_iff d (r'.map Φ) m).2 hm.symm
    obtain ⟨tn⟩ := (TwoCells.nonempty_compStruct_iff l' m (s.map Φ)).2 (by
      rw [hm, ← Category.assoc, (TwoCells.nonempty_compStruct_iff l' d (e'.map Φ)).1 ⟨ld⟩]
      exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨ts.map Φ⟩)
    exact ⟨_, m, r'.map Φ, hqr, tn.d₀ ▸ IsCoCartesianEdge.second_of_triangle hq.1 tn.simplex
      (tn.d₂.symm ▸ hlc) (tn.d₁.symm ▸ hΦs), h₁ i r hqr hrc, ⟨tm⟩⟩
  exact ht₁ ▸ IsCoCartesianEdge.long_of_triangle hq.1 t (ht₂.symm ▸ hlc) hdc

end SatakeTheory
