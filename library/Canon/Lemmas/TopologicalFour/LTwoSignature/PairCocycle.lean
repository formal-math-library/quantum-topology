/-
The pair cocycle of a group valued cocycle.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Nerve
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.LocalComparison

/-!
# The pair cocycle of a cocycle

On a compact metric manifold the value of a cocycle on a short edge depends only on its end
points: the square from the edge to the straight edge of a nerve through it shows that it is the
value on that straight edge, changed by the values on the edges from the points to their vertices.
So a cocycle is given near the diagonal by a cocycle on pairs of points.

## Main results

* `TopologicalFour.LTwo.exists_pairCocycle`.
-/

open SingularSubdivision TopologicalFour.Twisted

noncomputable section

namespace TopologicalFour.LTwo

variable {X : Type} [MetricSpace X] [CompactSpace X] {G : Type*} [Group G]

/-- A cocycle has on short edges the values of a cocycle on near pairs of points. -/
theorem exists_pairCocycle {n : ℕ} (hX : TopManifold.IsTopologicalManifold n X)
    {a : Simplex X 1 → G} (ha : IsCocycle a) :
    ∃ ρ > 0, ∃ c : X → X → G, IsLocalCocycle ρ c ∧ IsEdgeValue ρ c a := by
  cases isEmpty_or_nonempty X with
  | inl h => exact ⟨1, one_pos, fun _ _ => 1, fun x => isEmptyElim x,
      fun e _ => isEmptyElim (e (vertices 1 0))⟩
  | inr h =>
  obtain ⟨N⟩ := exists_nerve hX one_pos
  obtain ⟨δ, hδ, hδU⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := X))
    (c := fun U : N.cover => interior (U : Set X)) (fun U => isOpen_interior) fun x _ => by
      obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.1 ((Set.eq_univ_iff_forall.1 N.cover_interior) x)
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hx⟩
  let q : N.Vertex → N.Vertex → G := fun v w => a (SingularSimplex.ofMap (N.realise ![v, w]))
  let g : X → G := fun x => label (.stdSimplex (0 + 1 + 0)) a
    (N.homotopy 0 (ContinuousMap.const (Splx 0) x)) (doubledVertex 0 (Sum.inl 0))
    (doubledVertex 0 (Sum.inr 0))
  refine ⟨δ / 2, half_pos hδ, fun x y => g x * q (N.near x) (N.near y) * (g y)⁻¹,
    fun x y z hxy hyz hxz => ?_, fun e he => ?_⟩
  · obtain ⟨U, hU⟩ := hδU x (Set.mem_univ x)
    have hw : N.IsSimplex (N.near ∘ ![x, y, z]) := N.isSimplex_of_mem U.2 fun i => by
      refine interior_subset (hU (Metric.mem_ball.2 ?_))
      fin_cases i
      · show dist x x < δ
        simpa using hδ
      · show dist y x < δ
        linarith [dist_comm x y]
      · show dist z x < δ
        linarith [dist_comm x z]
    have hf : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of X)).δ i
        (SingularSimplex.ofMap (N.realise (N.near ∘ ![x, y, z]))) =
          SingularSimplex.ofMap (N.realise ((N.near ∘ ![x, y, z]) ∘ i.succAbove)) := fun i => by
      rw [SingularSimplex.δ_ofMap]
      exact congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => N.realise_map hw _ t)
    have h := ha (SingularSimplex.ofMap (N.realise (N.near ∘ ![x, y, z])))
    rw [hf, hf, hf,
      show (N.near ∘ ![x, y, z]) ∘ (2 : Fin 3).succAbove = ![N.near x, N.near y] by
        funext i; fin_cases i <;> rfl,
      show (N.near ∘ ![x, y, z]) ∘ (0 : Fin 3).succAbove = ![N.near y, N.near z] by
        funext i; fin_cases i <;> rfl,
      show (N.near ∘ ![x, y, z]) ∘ (1 : Fin 3).succAbove = ![N.near x, N.near z] by
        funext i; fin_cases i <;> rfl] at h
    change g x * q _ _ * (g y)⁻¹ * (g y * q _ _ * (g z)⁻¹) = g x * q _ _ * (g z)⁻¹
    rw [show q (N.near x) (N.near z) = q (N.near x) (N.near y) * q (N.near y) (N.near z) from
      h.symm]
    group
  · obtain ⟨V, hV, heV⟩ := he
    obtain ⟨U, hU⟩ := hδU (e (vertices 1 0)) (Set.mem_univ _)
    have hs : IsSmall N.cover e := ⟨U, U.2, by
      rintro _ ⟨t, rfl⟩
      refine interior_subset (hU (Metric.mem_ball.2 ?_))
      linarith [hV _ (heV ⟨t, rfl⟩) _ (heV ⟨vertices 1 0, rfl⟩)]⟩
    set F := N.homotopy 1 e
    let l := fun p r : Fin 2 ⊕ Fin 2 =>
      label (.stdSimplex (1 + 1 + 1)) a F (doubledVertex 1 p) (doubledVertex 1 r)
    have hside : ∀ i : Fin 2, g (e (vertices 1 (i.succAbove 0))) =
        l (Sum.inl (i.succAbove 0)) (Sum.inr (i.succAbove 0)) := by
      intro i
      have hc : e.comp (face 0 i) = ContinuousMap.const (Splx 0) (e (vertices 1 (i.succAbove 0))) :=
        ContinuousMap.ext fun t => congrArg e (by
          rw [show t = vertices 0 0 from Subsingleton.elim _ _]
          exact stdSimplex.map_vertex _ _)
      simp only [g, l]
      rw [← hc, ← N.homotopy_face hs i]
      refine (congrArg (fun f => label _ a f _ _) (toMap_image (.stdSimplex (1 + 1 + 1)) F
        (fun x => doubledVertex (0 + 1) (Sum.map i.succAbove i.succAbove
          ((finSumFinEquiv (m := 0 + 1) (n := 0 + 1)).symm x)))).symm).trans ?_
      refine (label_toMap_image _ _ _ _ _).trans ?_
      exact congrArg₂ (label _ a F) (congrFun (doubledFace_doubledVertex 0 i) (Sum.inl 0))
        (congrFun (doubledFace_doubledVertex 0 i) (Sum.inr 0))
    have hend : ∀ (f : Fin 2 → Fin 2 ⊕ Fin 2) (e' : C(Splx 1, X)),
        F.comp (affine (doubledVertex 1 ∘ f)) = e' → l (f 0) (f 1) = a (SingularSimplex.ofMap e') := by
      intro f e' h
      simp only [l, label, image]
      rw [← h]
      congr 4
    have hbot := hend Sum.inl e (N.homotopy_inl hs)
    have htop := hend Sum.inr _ (N.homotopy_inr hs)
    have hq : q (N.near (e (vertices 1 0))) (N.near (e (vertices 1 1))) =
        a (SingularSimplex.ofMap (N.realise (N.near ∘ e ∘ vertices 1))) := by
      simp only [q]
      congr 3
      funext i; fin_cases i <;> rfl
    have hmul : ∀ p r s, l p r * l r s = l p s := fun p r s => label_mul _ ha F _ _ _
    have h0 := hside 1
    have h1 := hside 0
    rw [show (1 : Fin 2).succAbove 0 = 0 from rfl] at h0
    rw [show (0 : Fin 2).succAbove 0 = 1 from rfl] at h1
    change a _ = g _ * q _ _ * (g _)⁻¹
    rw [h0, h1, hq, ← htop, ← hbot, ← hmul (Sum.inl 0) (Sum.inr 1) (Sum.inl 1),
      ← hmul (Sum.inl 0) (Sum.inr 0) (Sum.inr 1)]
    refine congrArg (HMul.hMul (l (Sum.inl 0) (Sum.inr 0) * l (Sum.inr 0) (Sum.inr 1)))
      (eq_inv_of_mul_eq_one_left ?_)
    rw [hmul]
    exact label_self _ ha F _

end TopologicalFour.LTwo
