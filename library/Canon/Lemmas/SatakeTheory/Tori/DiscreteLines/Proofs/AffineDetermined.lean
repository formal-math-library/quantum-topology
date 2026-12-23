import Canon.Lemmas.DerivedGeometry.AnimatedDG.GroundInitial
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.SchemeDetermined

/-!
# Reduced affine prestacks are determined at their rational points

Functions on a reduced algebra of finite type over an algebraically closed field are determined by
their values at the rational points.  So the spectrum of such an algebra is determined at them.

## Main results

* `SatakeTheory.Tori.exists_dgPoint_of_isStronglyInitial`, `SatakeTheory.Tori.exists_dgPointsMap_eq`;
* `SatakeTheory.Tori.isDeterminedAt_of_isStronglyInitial`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open CommDGAlgCat LanglandsTheory.CrystalPoint LanglandsSpectral

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {S : Prestack k} {A : CommAlgCat.{u} k}

/-- An initial point over an algebra is presented by the resolved algebra. -/
theorem exists_dgPoint_of_isStronglyInitial {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hA : S.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) :
    ∃ a : (dgPoints S : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial a ∧
      (dgPoints.algebra S).app _ a = algebraVertex (resolvedObj k A) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated (k := k)).exists_edge
    (ComposableArrows.mk₀ A)
  obtain ⟨I⟩ := he.nonempty_invStruct
  obtain ⟨y, -, hy, hy', -⟩ := S.property.exists_isStronglyInitial_of_invertible hx hA I.inv
    ⟨⟨e, I.invHomId, I.homInvId⟩⟩
  exact ⟨⟨(y, (resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)), hy'⟩,
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S).isStronglyInitial_of_app hy,
    congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _) (ComposableArrows.ext₀ rfl)⟩

/-- Dg points over the algebra of a strongly initial one are maps. -/
theorem exists_dgPointsMap_eq {T : Prestack k} {a : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
    (ha : IsStronglyInitial a) {b : (dgPoints T : SSet.{u + 1}) _⦋0⦌}
    (h : (dgPoints.algebra T).app _ b = (dgPoints.algebra S).app _ a) :
    ∃ f : S ⟶ T, (dgPointsMap f).app _ a = b := by
  have ha' : IsStronglyInitial a.1.1 :=
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) S).isStronglyInitial_app ha
  obtain ⟨f, hf, hfa⟩ := T.property.exists_map_of_isStronglyInitial S.proj ha' b.1.1
    (b.2.trans ((congrArg ((toAnimated k).app _) h).trans a.2.symm))
  exact ⟨ObjectProperty.homMk (Over.homMk f hf), Subtype.ext (Prod.ext hfa h.symm)⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced A]

/-- **Reduced affine prestacks are determined at their rational points.** -/
theorem isDeterminedAt_of_isStronglyInitial {x : S.points _⦋0⦌} (hx : IsStronglyInitial x)
    (hA : S.proj.app _ x =
      (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) :
    IsDeterminedAt S fun s : point k ⟶ S => s := by
  obtain ⟨a, hai, ha⟩ := exists_dgPoint_of_isStronglyInitial hx hA
  intro N hN f g h
  have := isEquivalence_valueFunctor ha hai
  have hl : leftFibrations (dgPoints.algebra S) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_dgPoints S) S.2
  have hinj : ∀ a b : A, (∀ χ : A ⟶ .of k k, χ.hom a = χ.hom b) → a = b := fun a b h =>
    sub_eq_zero.1 (HopfPoint.isNilpotent_of_forall_algHom_eq_zero (k := k) k fun χ => by
      rw [map_sub, sub_eq_zero]
      exact h (CommAlgCat.ofHom χ)).eq_zero
  let φ (χ : A ⟶ .of k k) := resolutionMap ((degreeZeroAlgebras k).map χ)
  choose e he hφ using fun χ => hl.exists_lift_edge a
    (algebraEdge (R := resolvedObj k A) (S := resolvedObj k (.of k k)) (φ χ)).edge
    ((algebraEdge _).src_eq.trans ha.symm)
  have hb : ∀ χ, (dgPoints.algebra S).app _ ((dgPoints S : SSet.{u + 1}).δ 0 (e χ)) =
      algebraVertex (resolvedObj k (.of k k)) := fun χ =>
    (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ (hφ χ)).trans (algebraEdge _).tgt_eq)
  refine (valueFunctor ha).map_injective (valueFunctor_map_eq_of_edges ha hb φ
    (fun χ => .mk (e χ) (he χ) rfl) hφ (fun c d hcd => ?_)
    (fun n hn => homologyVanishes_unit_resolvedObj A hn) hN fun χ => ?_)
  · refine (resolvedZeroHomologyEquiv A).injective (hinj _ _ fun χ => ?_)
    rw [← resolvedZeroHomologyEquiv_natural, ← resolvedZeroHomologyEquiv_natural, hcd]
  · obtain ⟨p, hpi, hp⟩ := exists_dgPoint_of_isStronglyInitial (S := point k)
      (isStronglyInitial_ofAlgebraFunctor_ground k) rfl
    obtain ⟨s, hs⟩ := exists_dgPointsMap_eq hpi ((hb χ).trans hp.symm)
    exact valueFunctor_map_eq_of_pullback s hp hs (hb χ) (h s)

end SatakeTheory.Tori

end
