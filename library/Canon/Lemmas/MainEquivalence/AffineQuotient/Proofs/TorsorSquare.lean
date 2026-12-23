import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.FibreValues
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.QuotientTorsor

/-!
# The fibre of a quotient stack over the slice under the trivial torsor

The quotient stack of `Spec R` by a group `G` maps to the classifying stack of `G`.  Its fibre over
the trivial torsor is `Spec R`, with the slice of the classifying stack under this torsor in the
role of the point.

## Main definitions and results

* `MainEquivalence.trivialTorsorMap`: the trivial torsor.
* `MainEquivalence.exists_isStronglyInitial_of_isPullback`: base changes along left fibrations with
  initial vertices.
* `MainEquivalence.exists_isStronglyInitial_origin`: the slice under the trivial torsor.
* `MainEquivalence.IsAffineQuotient.exists_torsorSquare`: the fibre.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.TrivialTorsors SatakeTheory SatakeTheory.DerivedFoundations

noncomputable section

namespace MainEquivalence

/-- Left fibrations with initial vertices over one vertex have the same base changes, with the same
edges to the initial vertices. -/
theorem exists_isStronglyInitial_of_isPullback {B S₁ S₂ Y P₁ P₂ : SSet.{u}} {σ₁ : S₁ ⟶ B}
    {σ₂ : S₂ ⟶ B} (h₁ : leftFibrations σ₁) (h₂ : leftFibrations σ₂) [Quasicategory B]
    {s₁ : S₁ _⦋0⦌} {s₂ : S₂ _⦋0⦌} (hs₁ : IsStronglyInitial s₁) (hs₂ : IsStronglyInitial s₂)
    (e : σ₂.app _ s₂ = σ₁.app _ s₁) {q : Y ⟶ B} (hq : leftFibrations q) {a₁ : P₁ ⟶ Y} {b₁ : P₁ ⟶ S₁}
    (sq₁ : IsPullback a₁ b₁ q σ₁) {a₂ : P₂ ⟶ Y} {b₂ : P₂ ⟶ S₂} (sq₂ : IsPullback a₂ b₂ q σ₂)
    {x : P₁ _⦋0⦌} (hx : IsStronglyInitial x) (E : Edge s₁ (b₁.app _ x)) :
    ∃ z : P₂ _⦋0⦌, IsStronglyInitial z ∧ a₂.app _ z = a₁.app _ x ∧
      ∃ E' : Edge s₂ (b₂.app _ z), σ₂.app _ E'.edge = σ₁.app _ E.edge := by
  obtain ⟨g, hg, hgv⟩ := leftFibrations.exists_map_of_isStronglyInitial h₂ σ₁ hs₁ s₂ e
  have hge : InfinityCat.IsEquivalence g :=
    leftFibrations.isEquivalence_of_isStronglyInitial h₁ h₂ g hg hs₁ (hgv.symm ▸ hs₂)
  let t : P₁ ⟶ P₂ := sq₂.lift a₁ (b₁ ≫ g) (by rw [Category.assoc, hg, sq₁.w])
  have sq : IsPullback t b₁ b₂ g := by
    refine IsPullback.of_right (h₁₂ := a₂) (h₂₂ := σ₂) (v₁₃ := q) ?_ (sq₂.lift_snd _ _ _) sq₂
    rwa [sq₂.lift_fst, hg]
  have hs : leftFibrations b₂ := MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
    sq₂ hq
  have := quasicategory_of_leftFibrations h₂
  have := quasicategory_of_leftFibrations hs
  obtain ⟨-, -, G, -, hG⟩ := id hge
  have ht := ((leftFibrations.isCoCartesianFibration hs).exists_isEquivalence_lift_of_isPullback
    sq hge hG.symm).1
  have ht₂ : t ≫ b₂ = b₁ ≫ g := sq₂.lift_snd _ _ _
  refine ⟨t.app _ x, ht.isStronglyInitial_app hx,
    congrArg (fun f : P₁ ⟶ Y => f.app (op ⦋0⦌) x) (sq₂.lift_fst _ _ _), (E.map g).ofEq hgv
      (congrArg (fun f : P₁ ⟶ S₂ => f.app (op ⦋0⦌) x) ht₂).symm, ?_⟩
  exact congrArg (fun f : S₁ ⟶ B => f.app (op ⦋1⦌) E.edge) hg

variable {k H R : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] {BG Z : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {c : AffineCoaction k H R}
  {ζ : (ClassicalPrestack.quotient (affineAction c)).animatedPoints ⟶ Z.obj} {f : Z ⟶ BG}

/-- The trivial torsor over the field, as a map from the slice under this torsor. -/
abbrev trivialTorsorMap (η : classifyingPoints k H ⟶ BG.obj) :
    pointSlice BG (η.left.app _ (trivialTorsor k H)) ⟶ BG :=
  pointSlice.toBase BG (η.left.app _ (trivialTorsor k H))

/-- The slice under the trivial torsor over the field has an initial dg point, over that of this
torsor. -/
theorem exists_isStronglyInitial_origin
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    ∃ y : (dgPoints (pointSlice BG (η.left.app _ (trivialTorsor k H))) : SSet.{u + 1}) _⦋0⦌,
      IsStronglyInitial y ∧
        (dgPointsMap (trivialTorsorMap η)).app (op ⦋0⦌) y =
          s.app (op ⦋0⦌) (nerveEquiv.symm (origin k H)) := by
  obtain ⟨d, hd⟩ := hs.areNaturallyEquivalent.exists_edge (nerveEquiv.symm (origin k H))
  have e : (Hom.points (trivialTorsorMap η)).app _
      (pointSlice.identityPoint BG (η.left.app _ (trivialTorsor k H))) =
        η.left.app (op ⦋0⦌) (nerveEquiv.symm (origin k H)) :=
    (pointSlice.toBase_identityPoint BG _).trans
      (congrArg (η.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have := pointSlice.quasicategory_base BG
  exact SatakeTheory.MainEquivalence.exists_isStronglyInitial_dgPoint
    (pointSlice.leftFibrations_points BG (η.left.app _ (trivialTorsor k H)))
    (HomInitial.isStronglyInitial_identity _) (d.ofEq e.symm rfl)
    ((isInvertibleEdge_iff_edge _).2 ((isInvertibleEdge_iff_edge d).1 hd))

/-- The fibre over the trivial torsor over the field, with the slice under this torsor for the
point. -/
theorem IsAffineQuotient.exists_torsorSquare [Algebra.FiniteType k H]
    (hη : IsClassifyingStack k H η) (h : IsAffineQuotient η c ζ f)
    {s : nerve (TrivialTorsors k H) ⟶ (dgPoints BG : SSet.{u + 1})}
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    ∃ σ : nerve (affineAction c).QuotientPoint ⟶ (dgPoints Z : SSet.{u + 1}),
      IsResolvedLift (nerveMap (ActedFunctor.QuotientPoint.forget _)) ζ.left σ ∧
      σ ≫ dgPointsMap f = nerveMap (affineAction c).torsorFunctor ≫ s ∧
      ∃ (x : (dgPoints (strictPullback (trivialTorsorMap η) f h.leftFibrations_points) :
          SSet.{u + 1}) _⦋0⦌)
        (y : (dgPoints (pointSlice BG (η.left.app _ (trivialTorsor k H))) : SSet.{u + 1}) _⦋0⦌)
        (E : SSet.Edge y ((dgPointsMap (strictPullback.fst (trivialTorsorMap η) f
          h.leftFibrations_points)).app _ x)), IsStronglyInitial x ∧ IsStronglyInitial y ∧
        (dgPointsMap (strictPullback.snd (trivialTorsorMap η) f
          h.leftFibrations_points)).app (op ⦋0⦌) x = σ.app (op ⦋0⦌)
            (nerveEquiv.symm ((affineAction c).atlasFunctor.obj (tautologicalPoint c))) ∧
        (dgPointsMap (trivialTorsorMap η)).app (op ⦋0⦌) y =
          s.app (op ⦋0⦌) (nerveEquiv.symm (origin k H)) ∧
        (dgPointsMap (trivialTorsorMap η)).app (op ⦋1⦌) E.edge =
          s.app (op ⦋1⦌) (nerve.edgeMk (toTautologicalTorsor c)).edge := by
  obtain ⟨σ, hσ, hσs, X', Y', a, f', p', x, y, E, hp', hsq, -, hx, hy, hax, hpy, hE⟩ :=
    h.exists_fibreSquare hη hs
  refine ⟨σ, hσ, hσs, ?_⟩
  have hp := pointSlice.leftFibrations_points BG (η.left.app _ (trivialTorsor k H))
  obtain ⟨y₁, hy₁, hpy₁⟩ := exists_isStronglyInitial_origin hs
  have := quasicategory_dgPoints BG
  obtain ⟨z, hz, haz, E', hE'⟩ := exists_isStronglyInitial_of_isPullback hp'
    (leftFibrations_dgPointsMap (trivialTorsorMap η) hp) hy hy₁ (hpy₁.trans hpy.symm)
    (leftFibrations_dgPointsMap f h.leftFibrations_points) hsq
    (strictPullback.isPullback_dgPointsMap (trivialTorsorMap η) f h.leftFibrations_points).flip hx E
  exact ⟨z, y₁, E', hz, hy₁, haz.trans hax, hpy₁, hE'.trans hE⟩

end MainEquivalence
