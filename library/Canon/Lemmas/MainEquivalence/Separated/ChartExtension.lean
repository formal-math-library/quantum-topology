/-
Points of an affine base change extend as soon as edges lift along the map.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.ClosedBaseChange
import Canon.Lemmas.MainEquivalence.Separated.FiniteOfArcs

/-!
# Valuative criterion for affine base changes

Let the base change of a left fibration `π` to an affine `w` be an affine `q`.  A map from the
algebra of `q` to `T` whose restriction to the algebra of `w` has values in `R` has values in `R` if
edges over `R ⟶ T` lift along `π`.  For the map from power series to Laurent series this says that
the algebra of `q` is finite over the algebra of `w`.

## Main definitions and results

* `MainEquivalence.LiftsOver φ π p`: edges over `φ` lift along `π`.
* `MainEquivalence.exists_hom_of_lifts`: the criterion at one point.
* `MainEquivalence.LiftsOver.exists_comp_eq`: the criterion for maps of algebras.
* `MainEquivalence.LiftsOver.finite_hom`: finiteness.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry
open SSet.Truncated.HomotopyCategory (homMk homMk_id)
open SatakeTheory.CoarseFunctor (exists_edge_pullback hom_eq_hom)
open scoped PowerSeries LaurentSeries

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P Q : SSet.{u + 1}}

/-- Edges of points over a map `φ` of ordinary algebras lift along `π`, up to homotopy and with
given target. -/
def LiftsOver {R T : CommAlgCat.{u} k} (φ : R ⟶ T) (π : Q ⟶ P) (p : P ⟶ animatedAlgebras k) :
    Prop :=
  ∀ (v : P _⦋0⦌) (z : Q _⦋0⦌) (a : Edge v (π.app _ z)), p.app _ a.edge = (discreteEdge φ).edge →
    ∃ (z₀ : Q _⦋0⦌) (h : π.app _ z₀ = v) (e : Edge z₀ z),
      Nonempty (Edge.CompStruct (Edge.id v) ((e.map π).ofEq h rfl) a)

variable {p : P ⟶ animatedAlgebras k}

/-- **Extension of a point of an affine base change** from `T` to `R`, if edges over `R ⟶ T` to its
image lift. -/
theorem exists_hom_of_lifts (hp : leftFibrations p) {π : Q ⟶ P} (hπ : leftFibrations π)
    (w : DiscretePoint p)
    (q q' : DiscretePoint (pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π ≫
      altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P) ≫ p)) (hq : IsStronglyInitial q.pt)
    (g : Edge q.pt q'.pt)
    (e : Edge (DiscretePoint.identity w).pt
      ((pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π).app _ q'.pt))
    {R : CommAlgCat.{u} k} (r : w.R ⟶ R) (φ : R ⟶ q'.R)
    (h : r ≫ φ = DiscretePoint.hom (x := DiscretePoint.identity w) (y := q'.map _ rfl) e)
    (hL : ∀ (v : P _⦋0⦌)
      (a : Edge v (π.app _ ((pullback.snd (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π).app _
        q'.pt))), p.app _ a.edge = (discreteEdge φ).edge →
        ∃ (z₀ : Q _⦋0⦌) (h : π.app _ z₀ = v) (e : Edge z₀
          ((pullback.snd (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π).app _ q'.pt)),
          Nonempty (Edge.CompStruct (Edge.id v) ((e.map π).ofEq h rfl) a)) :
    ∃ j : q.R ⟶ R, j ≫ φ = DiscretePoint.hom g := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  let σ := altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)
  have hF : leftFibrations (pullback.fst σ π ≫ σ ≫ p) := leftHornInclusions.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hπ)
    (leftHornInclusions.rlp.comp_mem _ _ (altSlice.leftFibrations_forget _) hp)
  have := quasicategory_of_leftFibrations hF
  have hg : pullback.snd σ π ≫ π ≫ p = pullback.fst σ π ≫ σ ≫ p := by
    rw [← Category.assoc, ← pullback.condition, Category.assoc]
  let x : DiscretePoint (σ ≫ p) := q'.map _ rfl
  let z : DiscretePoint (π ≫ p) := q'.map _ hg
  let y : DiscretePoint p := z.map π rfl
  have hxy : σ.app _ x.pt = y.pt := congrArg (fun h : _ ⟶ P => h.app _ q'.pt) pullback.condition
  -- the point `v` over `R`
  obtain ⟨v, hv, a₀, -, ha₀⟩ := DiscretePoint.exists_lift hp w r
  let v' : DiscretePoint p := ⟨v, R, hv⟩
  let b : Edge w.pt y.pt := (slicePointEdge x.pt).ofEq rfl hxy
  have hb : DiscretePoint.hom (x := w) (y := y) b =
      DiscretePoint.hom (x := DiscretePoint.identity w) (y := x) e := by
    rw [← DiscretePoint.hom_slicePointEdge w x e]
    exact hom_eq_hom (R := w.R) (S := q'.R) (e := b) (e' := slicePointEdge x.pt) rfl w.over y.over
      w.over (x.map σ rfl).over
  obtain ⟨a, ha, ⟨t⟩⟩ := DiscretePoint.exists_factor hp (x := w) (y := v') (z := y) a₀ b
    (φ := φ) (by rw [ha₀, hb]; exact h)
  have ha' := DiscretePoint.hom_eq_of_edge (x := v') (y := y) ha
  -- the point of the base change over `v`
  obtain ⟨z₀, hz₀, e₀, ⟨t₀⟩⟩ := hL v a ha
  obtain ⟨x₀, hx₀, hx₀'⟩ := DiscretePoint.exists_slicePoint (y := w) (z := v') a₀
  let c : Edge v y.pt := (e₀.map π).ofEq hz₀ rfl
  obtain ⟨t'⟩ : Nonempty (Edge.CompStruct a₀ c b) := by
    refine (TwoCells.nonempty_compStruct_iff a₀ c b).2
      (Eq.trans ?_ ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩))
    exact congrArg (homMk a₀.toTruncated ≫ ·) (((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (homMk_id _).symm)).trans
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t₀⟩))
  let d : Edge (σ.app _ x₀.pt) (σ.app _ x.pt) := c.ofEq hx₀.symm hxy.symm
  obtain ⟨l, hl⟩ := exists_edge_of_compStruct_slicePointEdge (d := d) (t'.ofEq hx₀'.symm rfl rfl)
  obtain ⟨q₀, i, hq₀, hi⟩ := exists_edge_pullback l e₀ hl
  let q'' : DiscretePoint (pullback.fst σ π ≫ σ ≫ p) :=
    ⟨q₀, R, (congrArg (p.app _) ((congrArg _ hq₀).trans hx₀)).trans hv⟩
  have h₁ : DiscretePoint.hom (x := q'') (y := q') i = φ := by
    have h := DiscretePoint.hom_comp (x := v') (y := v') (z := y) t₀
    rw [DiscretePoint.hom_id, Category.id_comp, ha'] at h
    rw [← h, ← DiscretePoint.hom_map (x := q'') (y := q') i (pullback.snd _ π ≫ π) hg]
    exact hom_eq_hom (R := R) (S := q'.R) (e := i.map (pullback.snd _ π ≫ π)) (e' := c)
      (congrArg (π.app _) hi) (q''.map _ hg).over (q'.map _ hg).over hv y.over
  -- the initial point maps to it
  obtain ⟨j⟩ := hq.nonempty_edge q₀
  obtain ⟨m, hm⟩ := DiscretePoint.exists_comp hF (x := q) (y := q'') (z := q') j i
  rw [DiscretePoint.hom_eq_of_isStronglyInitial hq m g, h₁] at hm
  exact ⟨_, hm.symm⟩

/-- **Valuative criterion.**  A map to `T` from the algebra of an affine base change along a map
that lifts edges over `φ : R ⟶ T` comes from a map to `R` if its restriction does. -/
theorem LiftsOver.exists_comp_eq {k : Type u} [CommRing k] {P Q : SSet.{u + 1}}
    {p : P ⟶ animatedAlgebras k} (hp : leftFibrations p) {π : Q ⟶ P} (hπ : leftFibrations π)
    {R T : CommAlgCat.{u} k} {φ : R ⟶ T} (hL : LiftsOver φ π p) (w : DiscretePoint p)
    (q : DiscretePoint (pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π ≫
      altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P) ≫ p)) (hq : IsStronglyInitial q.pt)
    (e : Edge (DiscretePoint.identity w).pt
      ((pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π).app _ q.pt))
    (r : w.R ⟶ R) (g : q.R ⟶ T)
    (h : r ≫ φ = DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e ≫ g) :
    ∃ j : q.R ⟶ R, j ≫ φ = g := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hp
  let σ := altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)
  have hσ : leftFibrations (σ ≫ p) := leftHornInclusions.rlp.comp_mem _ _
    (altSlice.leftFibrations_forget _) hp
  have hF : leftFibrations (pullback.fst σ π ≫ σ ≫ p) := leftHornInclusions.rlp.comp_mem _ _
    (MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) _ _ hπ) hσ
  obtain ⟨z, hz, g₁, -, hg₁⟩ := DiscretePoint.exists_lift hF q g
  let q' : DiscretePoint (pullback.fst σ π ≫ σ ≫ p) := ⟨z, T, hz⟩
  obtain ⟨e', he'⟩ := DiscretePoint.exists_comp hσ (x := DiscretePoint.identity w)
    (y := q.map (pullback.fst σ π) rfl) (z := q'.map (pullback.fst σ π) rfl) e (g₁.map _)
  rw [DiscretePoint.hom_map (x := q) (y := q') g₁ _ rfl, hg₁] at he'
  obtain ⟨j, hj⟩ := exists_hom_of_lifts hp hπ w q q' hq g₁ e' r φ (h.trans he'.symm)
    fun v a ha => hL v _ a ha
  exact ⟨j, hj.trans hg₁⟩

/-- **An affine base change along a map that lifts edges over formal arcs is finite.** -/
theorem LiftsOver.finite_hom {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {P Q : SSet.{u + 1}} {p : P ⟶ animatedAlgebras k} (hp : leftFibrations p) {π : Q ⟶ P}
    (hπ : leftFibrations π)
    (hL : LiftsOver (CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩)) π p)
    (w : DiscretePoint p) [Algebra.FiniteType k w.R]
    (q : DiscretePoint (pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π ≫
      altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P) ≫ p)) [Algebra.FiniteType k q.R]
    (hq : IsStronglyInitial q.pt)
    (e : Edge (DiscretePoint.identity w).pt
      ((pullback.fst (altSlice.forget (SSet.const w.pt : Δ[0] ⟶ P)) π).app _ q.pt)) :
    (DiscretePoint.hom (x := DiscretePoint.identity w) (y := q.map _ rfl) e).hom.Finite := by
  have key (γ : w.R ⟶ q.R) (h : ∀ (f : w.R ⟶ .of k k⟦X⟧) (g : q.R ⟶ .of k k⸨X⸩),
      f ≫ CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩) = γ ≫ g →
        ∃ j : q.R ⟶ .of k k⟦X⟧, j ≫ CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩) = g) :
      γ.hom.Finite := by
    let _ : Algebra w.R q.R := γ.hom.toRingHom.toAlgebra
    have : IsScalarTower k w.R q.R := .of_algebraMap_eq' γ.hom.comp_algebraMap.symm
    have : Algebra.FiniteType w.R q.R := .of_restrictScalars_finiteType k _ _
    refine finite_of_arcs k fun f g hfg c => ?_
    obtain ⟨j, hj⟩ := h (CommAlgCat.ofHom f) (CommAlgCat.ofHom g)
      (CommAlgCat.hom_ext (AlgHom.ext fun b => (hfg b).symm))
    exact ⟨j.hom c, congrArg (fun h : q.R ⟶ CommAlgCat.of k k⸨X⸩ => h.hom c) hj⟩
  exact key _ fun f g hfg => hL.exists_comp_eq hp hπ w q hq e f g hfg

end MainEquivalence
