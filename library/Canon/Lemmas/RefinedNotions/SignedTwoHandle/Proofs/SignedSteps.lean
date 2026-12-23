/-
Isotopies and bends of sides, read in the theories of pairs of handlebodies with signs.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.GroupSteps
import Canon.Lemmas.RefinedNotions.TurnedTwoHandle.Proofs.CarriedSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# Steps of the pairs with trivial signs

The pairs of handlebodies of the sides with handles of a based manifold have objects in each theory
of bends of pairs with signs, for the trivial class of signs. Isotopies and bends are steps between
these objects. When no side of the manifold is a ball, composites of steps are those of the functor
of steps between the sides, so they depend on their ends alone if towers agree in the theory.

## Main definitions

* `RefinedNotions.SignedNaturality.IsPairStep`: composites of isotopies and bends.
* `RefinedNotions.SignedNaturality.pairSteps`: the sides with handles, read in the theory.

## Main results

* `RefinedNotions.SignedNaturality.isStrong_pairSteps`: all circles that describe a bend give a step.
* `RefinedNotions.SignedNaturality.IsPairStep.sideIso_trans`: composites of steps are unique.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality BasedSurface
open scoped Manifold ContDiff

universe u v

namespace RefinedNotions.SignedNaturality

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {s : X.SpinClass}

section Steps

variable {D : Type u} [Category.{v} D] (M : ModelTheory signedPairs D)

/-- The isomorphism is a composite of isotopies and bends between the pairs of vertices, with the
trivial class of signs. -/
inductive IsPairStep : ∀ {i j : Σ n : FloerVertex X .hat s, VertexReading n},
    (M.toBendTheory.obj (.ofBodyPair i.2.pair) ≅ M.toBendTheory.obj (.ofBodyPair j.2.pair)) → Prop
  /-- No step. -/
  | refl (i : Σ n : FloerVertex X .hat s, VertexReading n) :
      IsPairStep (i := i) (j := i) (Iso.refl _)
  /-- Steps backwards. -/
  | symm {i j : Σ n : FloerVertex X .hat s, VertexReading n}
      {c : M.toBendTheory.obj (.ofBodyPair i.2.pair) ≅ M.toBendTheory.obj (.ofBodyPair j.2.pair)}
      (h : IsPairStep c) : IsPairStep c.symm
  /-- Steps one after the other. -/
  | trans {i j k : Σ n : FloerVertex X .hat s, VertexReading n}
      {c : M.toBendTheory.obj (.ofBodyPair i.2.pair) ≅ M.toBendTheory.obj (.ofBodyPair j.2.pair)}
      {c' : M.toBendTheory.obj (.ofBodyPair j.2.pair) ≅ M.toBendTheory.obj (.ofBodyPair k.2.pair)}
      (h : IsPairStep c) (h' : IsPairStep c') : IsPairStep (c ≪≫ c')
  /-- An isotopy. -/
  | carry {i j : Σ n : FloerVertex X .hat s, VertexReading n} {δ : BasedDiffeomorphism X X}
      (hδ : δ.IsIsotopicToId) (h : δ.toDiffeomorph '' i.1.side.carrier = j.1.side.carrier)
      {g : Diffeo i.2.surface j.2.surface} (hg : ∀ x, j.2.incl (g x) = δ (i.2.incl x))
      (hP : M.toBendTheory.move g (.ofBodyPair i.2.pair) = .ofBodyPair j.2.pair) :
      IsPairStep (M.toBendTheory.map g hP)
  /-- A bend. -/
  | bend {i j : Σ n : FloerVertex X .hat s, VertexReading n}
      {ψ : OpenPartialHomeomorph X.carrier E3}
      (hψ : IsBendIn ψ i.1.side.carrier j.1.side.carrier) (hw : X.basepoint ∉ ψ.source)
      {K : Cut j.2.surface} {e : K.Dual} {h : Diffeo i.2.surface K.base}
      (hd : IsBendDatum ψ j.1.side.carrier i.2.incl j.2.incl e h)
      (hP : M.toBendTheory.bend K e (M.toBendTheory.move h (.ofBodyPair i.2.pair)) =
        .ofBodyPair j.2.pair) :
      IsPairStep (M.toBendTheory.map h rfl ≪≫
        M.toBendTheory.bendIso K e (M.toBendTheory.move h (.ofBodyPair i.2.pair)) ≪≫
          eqToIso (congrArg M.toBendTheory.obj hP))

/-- Bends of pairs with the trivial class of signs. -/
theorem bend_move_ofBodyPair {F G : BasedSurface} {K : Cut G} {e : K.Dual} {h : Diffeo F K.base}
    {P : BodyPair F} {Q : BodyPair G} (hP : BodyPair.bend K e (BodyPair.move h P) = Q) :
    M.toBendTheory.bend K e (M.toBendTheory.move h (.ofBodyPair P)) = .ofBodyPair Q :=
  (congrArg (SignedPair.bend K e) (SignedPair.move_ofBodyPair h P)).trans
    ((SignedPair.bend_ofBodyPair K e _).trans (congrArg SignedPair.ofBodyPair hP))

variable (hne : ∀ n : FloerVertex X .hat s, (n.diagram.spinGenerators s).Nonempty)

/-- **The sides with handles** of a based manifold, read in a theory of pairs with signs. -/
def pairSteps : StepReading X M.toBendTheory where
  Index := Σ n : FloerVertex X .hat s, VertexReading n
  side i := i.1.side
  surface i := i.2.surface
  incl i := i.2.incl
  injective_incl i := i.2.isSmoothEmbedding_incl.isEmbedding.injective
  pair i := .ofBodyPair i.2.pair
  IsStep {_ _} := IsPairStep M
  isStep_refl := .refl
  isStep_symm := .symm
  isStep_trans := .trans
  exists_carry hd h := by
    obtain ⟨g, hP, hg, -⟩ := exists_isVertexStep_carry (R := pairReading .hat s) hne hd h
    have hP' := (SignedPair.move_ofBodyPair g _).trans (congrArg SignedPair.ofBodyPair hP)
    exact ⟨g, hP', hg, .carry hd h hg hP'⟩
  exists_bend hψ hw := by
    obtain ⟨K, e, h, hP, hd, -⟩ := exists_isVertexStep_bend (R := pairReading .hat s) hne hψ hw
    have hP' := bend_move_ofBodyPair M hP
    exact ⟨K, e, h, hP', hd, .bend hψ hw hd hP'⟩

/-- **All circles that describe a bend** give a step, when no side is a ball. -/
theorem isStrong_pairSteps (H : HasSurfaceSystem .hat s) : (pairSteps M hne).IsStrong := by
  intro i j ψ hψ hw K e h hd
  obtain ⟨hP, -⟩ := isStrong_vertexSteps (R := pairReading .hat s) hne H
    (towersAgree_pairModel .hat) hψ hw hd
  have hP' := bend_move_ofBodyPair M hP
  exact ⟨hP', .bend hψ hw hd hP'⟩

end Steps

section Unique

open GroupReading (sideSteps)

variable {M : ModelTheory signedPairs SignedGroup.{0}} (H : HasSurfaceSystem .hat s)
  (hne : ∀ n : FloerVertex X .hat s, (n.diagram.spinGenerators s).Nonempty)
  (r : ∀ V : BasedSide X, VertexReading (vertexOver .hat s V))
  (i : Σ n : FloerVertex X .hat s, VertexReading n)

include hne in
/-- The based surface of a vertex is that of its side. -/
theorem exists_sideDiffeo : ∃ g : Diffeo i.2.surface (r i.1.side).surface,
    (SignedPair.ofBodyPair i.2.pair).move g = .ofBodyPair (r i.1.side).pair ∧
      ∀ x, (r i.1.side).incl (g x) = i.2.incl x := by
  obtain ⟨g, hP, hg, -⟩ := exists_isVertexStep_carry (R := pairReading .hat s) hne (i := i)
    (j := ⟨_, r i.1.side⟩) (BasedDiffeomorphism.isIsotopicToId_id X)
    ((image_id _).trans (congrArg BasedSide.carrier (side_vertexOver _).symm))
  exact ⟨g, (SignedPair.move_ofBodyPair g _).trans (congrArg SignedPair.ofBodyPair hP), hg⟩

variable (M) in
/-- The object of the pair of a vertex is that of its side. -/
def sideIso : M.toBendTheory.obj (.ofBodyPair i.2.pair) ≅ (sideSteps M H hne r).obj i.1.side :=
  M.toBendTheory.map (exists_sideDiffeo hne r i).choose (exists_sideDiffeo hne r i).choose_spec.1

variable {i} {j : Σ n : FloerVertex X .hat s, VertexReading n}
  {c : M.toBendTheory.obj (.ofBodyPair i.2.pair) ≅ M.toBendTheory.obj (.ofBodyPair j.2.pair)}

/-- **Composites of steps** are composites of steps between the sides. -/
theorem IsPairStep.isCompositeOff (h : IsPairStep M c) :
    (sideSteps M H hne r).IsCompositeOff (fun _ => True) ∅
      ((sideIso M H hne r i).symm ≪≫ c ≪≫ sideIso M H hne r j) := by
  let P := unsignedPairs ((pairReading .hat s).sideReading H hne r) M
  induction h with
  | refl i =>
    rw [Iso.refl_trans, Iso.symm_self_id]
    exact .refl _ trivial
  | @symm i j c _ ih =>
    have e : (sideIso M H hne r j).symm ≪≫ c.symm ≪≫ sideIso M H hne r i =
        ((sideIso M H hne r i).symm ≪≫ c ≪≫ sideIso M H hne r j).symm := Iso.ext (by simp)
    exact e ▸ ih.symm
  | @trans i j k c c' _ _ ih ih' =>
    have e : (sideIso M H hne r i).symm ≪≫ (c ≪≫ c') ≪≫ sideIso M H hne r k =
        ((sideIso M H hne r i).symm ≪≫ c ≪≫ sideIso M H hne r j) ≪≫
          (sideIso M H hne r j).symm ≪≫ c' ≪≫ sideIso M H hne r k := Iso.ext (by simp)
    exact e ▸ ih.trans ih'
  | @carry i j δ hδ h g hg hP =>
    obtain ⟨hp, hi⟩ := (exists_sideDiffeo hne r i).choose_spec
    obtain ⟨hp', hi'⟩ := (exists_sideDiffeo hne r j).choose_spec
    set a := (exists_sideDiffeo hne r i).choose
    set b := (exists_sideDiffeo hne r j).choose
    have hab : ∀ x, (r j.1.side).incl ((a.symm.trans (g.trans b)) x) =
        δ ((r i.1.side).incl x) := fun x => by
      have h1 := hi (a.symm x)
      rw [show a (a.symm x) = x from a.toDiffeomorph.apply_symm_apply x] at h1
      exact (hi' _).trans ((hg _).trans (congrArg δ h1.symm))
    have e : (sideIso M H hne r i).symm ≪≫ M.toBendTheory.map g hP ≪≫ sideIso M H hne r j =
        (sideSteps M H hne r).carry δ hδ h := by
      have h1 : M.toBendTheory.move (g.trans b) (.ofBodyPair i.2.pair) =
          .ofBodyPair (r j.1.side).pair :=
        (M.toBendTheory.move_trans g b _).trans ((congrArg _ hP).trans hp')
      refine Eq.trans ?_ (P.carry_eq hδ h hab).symm
      have h2 := M.toBendTheory.map_trans g b hP hp' h1
      have h3 := map_symm M.toBendTheory a hp
      have h4 := M.toBendTheory.map_trans a.symm (g.trans b) (M.toBendTheory.move_symm_eq hp) h1
        (P.move_pair δ hδ h _ hab)
      exact (congrArg₂ (· ≪≫ ·) h3 h2).trans h4
    exact e ▸ .carry δ hδ trivial trivial h fun _ hx => hx.elim
  | @bend i j ψ hψ hw K e h hd hP =>
    obtain ⟨hp, hi⟩ := (exists_sideDiffeo hne r i).choose_spec
    obtain ⟨hp', hi'⟩ := (exists_sideDiffeo hne r j).choose_spec
    set a := (exists_sideDiffeo hne r i).choose
    set b := (exists_sideDiffeo hne r j).choose
    have ha : ∀ x, i.2.incl (a.symm x) = (r i.1.side).incl x := fun x =>
      (hi _).symm.trans (congrArg (r i.1.side).incl (a.toDiffeomorph.apply_symm_apply x))
    have hb : ∀ x, j.2.incl (b.symm x) = (r j.1.side).incl x := fun x =>
      (hi' _).symm.trans (congrArg (r j.1.side).incl (b.toDiffeomorph.apply_symm_apply x))
    obtain ⟨K', k, hk⟩ := exists_induces_cut K b
    obtain ⟨e', he⟩ := hk.exists_dual e
    obtain ⟨hP', h1⟩ := map_bend_map_symm M.toBendTheory (g := b.symm) hk he
      (M.toBendTheory.move_symm_eq hp) (M.toBendTheory.move_symm_eq hp') hP
    have D := hd.comap (p := Equiv.refl X.carrier) (ψ₀ := ψ) (V₀ := j.1.side.carrier)
      (a₀ := (r i.1.side).incl) (b₀ := (r j.1.side).incl) rfl ha (g := b.symm) hb
      hψ.closedBall_subset hψ.closedBall_subset rfl (fun _ => rfl) continuousOn_id hk he
    have e₁ : (sideIso M H hne r i).symm = _ := map_symm M.toBendTheory a hp
    have e₂ : sideIso M H hne r j = (M.toBendTheory.map b.symm
      (M.toBendTheory.move_symm_eq hp')).symm := (map_symm M.toBendTheory b.symm _).symm
    rw [e₁, e₂]
    exact h1 ▸ .bend trivial trivial hψ hw (disjoint_empty _)
      ⟨K', e', _, hP', ⟨D.curve, D.dual, D.apply_eq⟩, rfl⟩

/-- **Composites of steps are unique** when towers agree in the theory: each composite of steps
between the sides is the composite of steps between the vertices. -/
theorem IsPairStep.sideIso_trans (hM : M.toBendTheory.TowersAgree) (h : IsPairStep M c)
    {φ : (sideSteps M H hne r).obj i.1.side ≅ (sideSteps M H hne r).obj j.1.side}
    (hφ : (sideSteps M H hne r).IsCompositeOff (fun _ => True) ∅ φ) :
    sideIso M H hne r i ≪≫ φ = c ≪≫ sideIso M H hne r j := by
  have h1 := (unsignedPairs ((pairReading .hat s).sideReading H hne r) M).isSimpleOff hM
    (fun _ => True) ∅ _ _ ((h.isCompositeOff H hne r).trans hφ.symm)
  have h2 := congrArg (fun ψ => (sideIso M H hne r i ≪≫ ψ ≪≫ φ).hom) h1
  refine Iso.ext (Eq.symm ?_)
  simpa using h2

end Unique

end RefinedNotions.SignedNaturality

end
