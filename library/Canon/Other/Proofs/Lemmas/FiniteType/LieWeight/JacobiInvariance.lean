import Canon.Other.Proofs.FiniteType.Vogel.Insertion
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.EvaluationSTU

/-!
# Lie values respect the relations between Jacobi diagrams

The values of three-point diagrams and of closed diagrams in a metrised Lie superalgebra take the
value zero on every relation of the diagram spaces, and inserting into the diagram with one vertex
and three points on the circle leaves no closed component.
-/

namespace Canon.FiniteType

open Module JacobiDiagram

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L}

/-- Lie values of three-point diagrams respect isomorphisms, AS and IHX. -/
theorem linearCombination_threePointValue_eq_zero (hB : g.IsMetric B)
    (Ψ : MultilinearMap K (fun _ : Fin 3 => L) K)
    (r : {D : JacobiDiagram (Skeleton.circles 0) (Fin 3) // D.IsThreePointDiagram} →₀ K)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations K) :
    Finsupp.linearCombination K
      (fun P : {D : JacobiDiagram (Skeleton.circles 0) (Fin 3) // D.IsThreePointDiagram} =>
        P.1.lieValue g B (P.1.legsEquiv P.2.2) Ψ) r = 0 := by
  refine linearCombination_relation_eq_zero isStablePredicate_connected_bijective _
    (fun P P' e => ?_) ?_ ?_ r hr
  · refine (lieValue_eq_of_iso hB e (P.1.legsEquiv P.2.2) (P'.1.legsEquiv P'.2.2) (Equiv.refl _)
      (fun c => ?_) fun x t _ _ => ?_).symm
    · simp only [legsEquiv_apply, Equiv.refl_apply]
      refine congrArg (fun j => (Sum.inr (Sum.inr j) : P'.1.Ends)) ?_
      rw [Equiv.eq_symm_apply, Equiv.ofBijective_apply, e.colour_comp,
        Equiv.ofBijective_apply_symm_apply P.1.colour P.2.2]
    · rw [show orderSign K (id : Fin 3 → Fin 3) (Equiv.refl (Fin 3)) t = 1 from
        orderSign_self _ t, one_mul]
      rfl
  · rintro ⟨P, hP⟩ ⟨_, hP'⟩ w rfl
    exact lieValue_add_flipVertex hB P w _ Ψ
  · rintro ⟨P, hP⟩ ⟨_, h₁⟩ ⟨_, h₂⟩ u i w j huw he rfl rfl
    exact lieValue_add_ihxCycle hB P huw he _ Ψ

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {G : SuperGrading K V}

theorem lieValue_pointsEquiv_rewire (D : JacobiDiagram Skeleton.circle Empty)
    (h : Equiv.Perm D.Ends) (Ψ : MultilinearMap K (fun _ : Fin (D.numPoints (.inl 0)) => L) K) :
    (D.rewire h).lieValue g B (D.rewire h).pointsEquiv Ψ =
      (D.rewire h).lieValue g B D.pointsEquiv Ψ :=
  congrArg (fun o : Fin (D.numPoints (.inl 0)) ≃ (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs =>
    (D.rewire h).lieValue g B o Ψ) (Equiv.ext fun _ => rfl)

/-- Lie values of closed diagrams on the circle are zero on every relation. -/
theorem linearCombination_closedValue_eq_zero (hB : g.IsMetric B) (ρ : g.Representation G)
    (r : {D : JacobiDiagram Skeleton.circle Empty // D.HasNoClosedComponent} →₀ K)
    (hr : r.mapDomain Subtype.val ∈ jacobiRelations K) :
    Finsupp.linearCombination K
      (fun D : {D : JacobiDiagram Skeleton.circle Empty // D.HasNoClosedComponent} =>
        D.1.lieValue g B D.1.pointsEquiv (ρ.supertraceForm _)) r = 0 := by
  let F : JacobiDiagram Skeleton.circle Empty → K := fun D =>
    D.lieValue g B D.pointsEquiv (ρ.supertraceForm _)
  have h := Finsupp.linearCombination_mapDomain (R := K) (v' := F) Subtype.val r
  refine Eq.trans h.symm ?_
  rcases hr with ((⟨D, D', ⟨e⟩, h⟩ | ⟨D, w, h⟩) | ⟨D, u, i, w, j, huw, he, h⟩) | ⟨T, x, p, hp, h⟩
  · obtain ⟨n, hn⟩ := e.isRenumbering.1 0
    have hk := congrFun e.numPoints_eq (.inl 0)
    have hrot : ∀ k' (h' : D.numPoints (.inl 0) = k'), IsRenumberedForm g
        (((finRotate _) ^ n).trans (finCongr h')) (ρ.supertraceForm (D.numPoints (.inl 0)))
        (ρ.supertraceForm k') := by
      rintro k' rfl
      rw [finCongr_refl, Equiv.trans_refl]
      exact ρ.isRenumberedForm_finRotate_pow _ n
    have := lieValue_eq_of_iso hB e D.pointsEquiv D'.pointsEquiv _
      (fun q => by
        show e.endMap (pointEnd (.inl 0) q) = _
        rw [Equiv.trans_apply, ← hn]
        rfl) (hrot _ hk)
    rw [h, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul]
    exact sub_eq_zero.2 this.symm
  · rw [h, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul]
    exact (congrArg _ (lieValue_pointsEquiv_rewire D _ _)).trans (lieValue_add_flipVertex hB D w
      D.pointsEquiv (ρ.supertraceForm (D.numPoints (.inl 0))))
  · rw [h, map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul]
    exact (congrArg₂ _ (congrArg _ (lieValue_pointsEquiv_rewire D _ _))
      (lieValue_pointsEquiv_rewire D _ _)).trans (lieValue_add_ihxCycle hB D huw he D.pointsEquiv
      (ρ.supertraceForm (D.numPoints (.inl 0))))
  · obtain rfl : x = .inl 0 := by
      rcases x with x | x
      · exact congrArg _ (Subsingleton.elim _ _)
      · exact x.elim0
    rw [h, map_add, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul]
    have hm : F (T.mergePoints (.inl 0) p hp) = F T - F (T.swapPoints (.inl 0) p hp) :=
      (T.lieValue_mergePoints hB ρ G.supertrace p hp).trans
        (congrArg _ (lieValue_pointsEquiv_rewire T _ _).symm)
    rw [hm]
    ring

end Canon.FiniteType
