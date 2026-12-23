import Canon.AlgebraicTopology.FactorizationHomology.Conical
import Canon.Lemmas.StratifiedFactorization.Proofs.TangentClassifier
import Canon.Lemmas.Topology.Conical.NerveEdge

/-!
# `B`-manifolds are lifts of tangent classifiers

A `B`-manifold is a singular manifold `X` with a lift to `B` of its tangent classifier
`Entr(X) → Bsc`.

See more: Ayala, Francis, Tanaka, *Factorization homology of stratified spaces*, Section 1.

## Main results

* `BManifold.bijective_ofLift`: the `B`-manifolds are the pairs of a singular manifold and a lift.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat

noncomputable section

namespace BManifold

/-- The basics over the vertex `X` as objects of `Entr(X)`. -/
def toEntrance (X : SnglrInfty) :
    basicsOver (SSet.const (snglrNerve.vertex X) : Δ[0] ⟶ snglrNerve) ⟶
      (Entrance X : SSet.{1}) where
  app n := ↾fun t => ⟨⟨((fst _ _ ▷ Δ[1]) ≫ t.1.2.2, t.1.1 ≫ bscNerveι),
      by rw [ι₀_comp_assoc, t.2.1], by rw [ι₁_comp_assoc, t.2.2]; rfl⟩, fun v =>
        ((yonedaEquiv (SSet.stdSimplex.map v ≫ t.1.1)).obj ⟨⟨0⟩⟩).2⟩
  naturality _ _ _ := rfl

/-- The objects of `Entr(X)` are the basics over the vertex `X`. -/
theorem bijective_toEntrance (X : SnglrInfty) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toEntrance X).app n) := by
  let r := lift (𝟙 (SSet.stdSimplex.{1}.obj n.unop)) (stdSimplex.isTerminalObj₀.from _)
  have h₁ : r ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  have h₂ : fst _ _ ≫ r = 𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by simp [r])
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  constructor
  · intro t t' e
    have e' := congrArg (fun s : (Entrance X : SSet.{1}).obj n => s.1.1) e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e'
    refine Subtype.ext (Prod.ext (bscNerve.hom_ext e₂) (Prod.ext
      (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
    have e₃ := congrArg (r ▷ Δ[1] ≫ ·) e₁
    change r ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ t.1.2.2 = r ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ t'.1.2.2 at e₃
    simpa only [← comp_whiskerRight_assoc, h₁, id_whiskerRight, Category.id_comp] using e₃
  · intro s
    have hb : yonedaEquiv.symm ((Entrance.toBsc X).app n s) ≫ bscNerveι = s.1.1.2 := by
      refine yonedaEquiv.injective ((yonedaEquiv_comp _ _).trans ?_)
      exact congrArg (bscNerveι.app n) (Equiv.apply_symm_apply _ _)
    refine ⟨⟨(yonedaEquiv.symm ((Entrance.toBsc X).app n s), stdSimplex.isTerminalObj₀.from _,
      r ▷ Δ[1] ≫ s.1.1.1), ?_, ?_⟩, Subtype.ext (Subtype.ext (Prod.ext ?_ hb))⟩
    · rw [ι₀_comp_assoc, s.1.2.1, hb, ← Category.assoc, h₁, Category.id_comp]
    · rw [ι₁_comp_assoc, s.1.2.2]
      rfl
    · change fst _ _ ▷ Δ[1] ≫ r ▷ Δ[1] ≫ s.1.1.1 = s.1.1.1
      rw [← comp_whiskerRight_assoc, h₂, id_whiskerRight, Category.id_comp]

/-- The basics over `X` lie over the basics in the same way. -/
theorem toEntrance_toBsc (X : SnglrInfty) :
    toEntrance X ≫ Entrance.toBsc X = basicsOver.toBsc _ := by
  refine bscNerve.hom_ext (NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun t => ?_))
  exact SSet.yonedaEquiv_comp t.1.1 bscNerveι

variable {B : CategoryOfBasics}

/-- The `B`-manifold `(X, g)` of a singular manifold `X` and a lift `g` of its tangent classifier
`Entr(X) → Bsc` to `B`. -/
def ofLift (X : SnglrInfty) (g : (Entrance X : SSet.{1}) ⟶ B.carrier)
    (hg : g ≫ B.toBsc = Entrance.toBsc X) : BManifold B :=
  ⟨SSet.const (snglrNerve.vertex X), toEntrance X ≫ g, by
    rw [Category.assoc, hg, toEntrance_toBsc]⟩

/-- **A `B`-manifold is a singular manifold with a lift of its tangent classifier**: the
`B`-manifolds are the pairs `(X, g)` of a singular manifold `X` and a functor `g : Entr(X) → B` over
the basics. -/
theorem bijective_ofLift : Function.Bijective fun x : Σ X : SnglrInfty,
    {g : (Entrance X : SSet.{1}) ⟶ B.carrier // g ≫ B.toBsc = Entrance.toBsc X} =>
      (ofLift x.1 x.2.1 x.2.2 : BManifold B) := by
  have hi (X : SnglrInfty) : IsIso (toEntrance X) :=
    (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2 (bijective_toEntrance X n)
  constructor
  · rintro ⟨X, g, hg⟩ ⟨Y, k, hk⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
    have h₃ : snglrNerve.vertex X = snglrNerve.vertex Y :=
      congrArg (fun σ : Δ[0] ⟶ snglrNerve => SSet.yonedaEquiv σ) h₁
    obtain rfl : X = Y := congrArg (fun v => (snglrNerve.space v : SnglrInfty)) h₃
    have h₄ := congrArg Subtype.val (eq_of_heq h₂)
    obtain rfl : g = k := (cancel_epi (toEntrance X)).1 h₄
    rfl
  · rintro ⟨σ, k, hk⟩
    obtain ⟨X, rfl⟩ : ∃ X, SSet.const (snglrNerve.vertex X) = σ :=
      ⟨snglrNerve.space (SSet.yonedaEquiv σ), SSet.yonedaEquiv.injective
        (snglrNerve.vertex_space (SSet.yonedaEquiv σ))⟩
    refine ⟨⟨X, inv (toEntrance X) ≫ k, ?_⟩, ?_⟩
    · rw [Category.assoc, hk, ← toEntrance_toBsc, IsIso.inv_hom_id_assoc]
    · exact lifts_ext rfl (heq_of_eq (IsIso.hom_inv_id_assoc _ _))

end BManifold
