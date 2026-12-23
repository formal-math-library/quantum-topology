import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.TorsionFree

/-!
# Classes of sheaves on a disc

Classes of a sheaf move along maps of test points by base change of modules.  So over an algebra
with a regular element they are seen over the localisation, in a degree below one in which the sheaf
has no classes over the quotient.

## Main results

* `SatakeTheory.MovesTo.eq_of_away`: classes over a localisation.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {T : Type (u + 1)}
  [Category.{u} T] {o : T ⥤ Operation π} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {G : nerve (OperationTest o) ⟶ W} (hG : G ≫ ω = smallNerveMap (Comma.snd _ _))

/-- Where there is one tuple of classes of a degree, the homology of that degree vanishes. -/
theorem homologyVanishes_of_forall_eq {k : Type u} [CommRing k] {v : (moduleFamily k) _⦋0⦌} {n : ℤ}
    (h : ∀ x x' : ∀ i, VertexClass v i, (∀ i, (x i).1 = n) → (∀ i, (x' i).1 = n) → x = x')
    (i : Fin (vertexTuple v).index.card) : ((vertexTuple v).obj i).HomologyVanishes n := by
  refine (DGModule.homologyVanishes_iff_subsingleton _).2 ⟨fun c c' => ?_⟩
  let y (c) : ∀ q, VertexClass v q := Function.update (fun q => ⟨n, 0⟩) i ⟨n, c⟩
  have hy (c q) : (y c q).1 = n := by
    by_cases hq : q = i
    · subst hq
      simp [y]
    · simp [y, hq]
  have e := congrFun (h (y c) (y c') (hy c) (hy c')) i
  simp only [y, Function.update_self] at e
  exact eq_of_heq (Sigma.mk.inj e).2

section Edges

variable {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {n : ℕ} {σ : ComposableArrows O n}
  {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)

include hs

/-- Positions at a colour do not get lost along maps of test points. -/
theorem exists_fibre_pointMap {l : Fin (n + 1)} {a : Fin (π.obj (σ.obj l)).card} {z z' : T}
    (u : z ⟶ z') {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (levelPart σ l a)}
    {g' : o.obj z' ⟶ (SubOperation.toOperation σ).obj (levelPart σ l a)} (w : o.map u ≫ g' = g)
    (i : Fin (vertexTuple (s.app _ (testPart hG ⟨z, levelPart σ l a, g⟩).point)).index.card) :
    ∃ q, fibre (levelEdgeMap (testEdge hG s (pointMap u w))).indexHom q = {i} := by
  obtain ⟨q, hq⟩ := exists_indexHom_testEdge_eq hG hs (f := pointMap u w)
    (valuePosition_mem hG hs _ i) (positionMap_le_refl _)
  obtain ⟨i', hi⟩ := exists_fibre_testEdge_eq hG hs (f := pointMap u w) rfl q
  refine ⟨q, hi.trans (congrArg _ ?_)⟩
  exact (Finset.mem_singleton.1 (hi ▸ mem_fibre.2 hq)).symm

end Edges

variable {k : Type u} [Field k] [CharZero k] {β : W ⟶ DGAlgebra k} {α : nerve T ⟶ DGAlgebra k}
  (hα : G ≫ β = nerveMap (Comma.fst o (𝟭 _)) ≫ α) {hG} {A : SheafHo ω β} {R : O}
  {a : Fin (π.obj R).card} {z z₀ z₁ : T} {u₀ : z ⟶ z₀} {u₁ : z ⟶ z₁}
  {g : o.obj z ⟶ operationAt (𝟙 R) a} {g₀ : o.obj z₀ ⟶ operationAt (𝟙 R) a}
  {g₁ : o.obj z₁ ⟶ operationAt (𝟙 R) a} (w₀ : o.map u₀ ≫ g₀ = g) {w₁ : o.map u₁ ≫ g₁ = g}
  {B B₀ B₁ : CommAlgCat.{u} k} {p : B ⟶ B₀} {ι : B ⟶ B₁} {t : B}

include hα w₀ in
/-- **Classes over an algebra are seen over its localisation at a regular element**, in a degree
below one in which there is only one class over the quotient. -/
theorem MovesTo.eq_of_away (ht : t ∈ nonZeroDivisors B) (hp : Function.Surjective p.hom)
    (hker : RingHom.ker p.hom = Ideal.span {t})
    (hι : letI := ι.hom.toRingHom.toAlgebra; IsLocalization.Away t B₁)
    (hu₀ : α.app (op ⦋1⦌) (ComposableArrows.mk₁ u₀) =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ p))
    (hu₁ : α.app (op ⦋1⦌) (ComposableArrows.mk₁ u₁) =
      (resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ ι)) {n : ℤ}
    (hn : ∀ {η η' : ClassTuple k}, IsClassAt hG A g₀ η → IsClassAt hG A g₀ η' →
      (∀ q, (η.cls q).1 = n + 1) → (∀ q, (η'.cls q).1 = n + 1) → η = η')
    {η η' θ : ClassTuple k} (h : MovesTo hG A u₁ w₁ η θ) (h' : MovesTo hG A u₁ w₁ η' θ)
    (hη : ∀ q, (η.cls q).1 = n) (hη' : ∀ q, (η'.cls q).1 = n) : η = η' := by
  obtain ⟨s, hs, hA, x, rfl, rfl⟩ := h
  obtain ⟨s', hs', hA', x', rfl, hx⟩ := h'
  have := hA.symm.trans hA'
  cases this
  let e₀ := testEdge hG s (pointMap (x := levelPart (ComposableArrows.mk₀ R) 0 a) u₀ w₀)
  let e₁ := testEdge hG s (pointMap (x := levelPart (ComposableArrows.mk₀ R) 0 a) u₁ w₁)
  refine congrArg (ClassTuple.mk _) (funext fun i => ?_)
  obtain ⟨i₀, hi₀⟩ := exists_fibre_pointMap hG hs u₀ w₀ i
  obtain ⟨i₁, hi₁⟩ := exists_fibre_pointMap hG hs u₁ w₁ i
  have hv : ((vertexTuple _).obj i₀).HomologyVanishes (n + 1) := by
    refine homologyVanishes_of_forall_eq (fun x x' hx hx' => ?_) i₀
    have e := hn (η := ⟨_, x⟩) (η' := ⟨_, x'⟩) ⟨s, hs, hA, rfl⟩ ⟨s, hs, hA, rfl⟩ hx hx'
    exact eq_of_heq (ClassTuple.mk.inj e).2
  have key := injective_unaryClass_of_homologyVanishes p ι ht hp hker hι e₀ e₁
    ((toAlgebra_testEdge hG hs hα _).trans hu₀) ((toAlgebra_testEdge hG hs hα _).trans hu₁)
    (isCoCartesianEdge_testEdge hG hs _ rfl) (isCoCartesianEdge_testEdge hG hs _ rfl) hi₀ hi₁ hv
  have h := congrFun (eq_of_heq (ClassTuple.mk.inj hx).2) i₁
  rw [degreeValue_of_fibre_eq _ _ hi₁, degreeValue_of_fibre_eq _ _ hi₁] at h
  replace hη := hη i
  replace hη' := hη' i
  dsimp only at hη hη'
  generalize x i = ξ at h hη
  generalize x' i = ξ' at h hη'
  obtain ⟨m, c⟩ := ξ
  obtain ⟨m', c'⟩ := ξ'
  subst hη hη'
  exact congrArg _ (key (eq_of_heq (Sigma.mk.inj h).2).symm).symm

end SatakeTheory
