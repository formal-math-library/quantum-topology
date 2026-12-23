/-
A 3-manifold with boundary tori: the thickened torus.
-/
import Canon.Manifold3.BoundaryTori
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# The boundary tori of the thickened torus

The thickened torus `S¹ × (S¹ × [0, 1])`, charted over the half-space of dimension 3, is a
3-manifold with boundary whose boundary consists of the two tori over the ends of the interval.

* `Manifold3.exists_boundaryTori_two`: some 3-manifold with boundary has two boundary tori in the
  sense of `Manifold3.BoundaryTori`.
-/

namespace Manifold3

open scoped Manifold

/-- Some space charted over the half-space of dimension 3 has two boundary tori: the thickened
torus `S¹ × (S¹ × [0, 1])`, the product of the circle and the annulus, whose boundary tori lie
over the two ends `0` and `1` of the interval. -/
theorem exists_boundaryTori_two :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M),
      Nonempty (BoundaryTori M 2) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 1 ⊕ Fin 2 ≃ Fin 3, e (Sum.inr 0) = 0 :=
    ⟨(Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv, rfl⟩
  refine ⟨Manifold.EuclideanProdOverHalfSpace e he
    (Circle × Manifold.EuclideanProdOverHalfSpace Manifold.torusCoord
      Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1)), inferInstance, inferInstance, ?_⟩
  let A := Manifold.EuclideanProdOverHalfSpace Manifold.torusCoord
    Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1)
  let eA : (Circle × Set.Icc (0 : ℝ) 1) ≃ₜ A := Manifold.ModelChange.homeomorph _ _ _
  let eM : (Circle × A) ≃ₜ Manifold.EuclideanProdOverHalfSpace e
    he (Circle × A) := Manifold.ModelChange.homeomorph _ _ _
  have hA : (𝓡∂ 2).boundary A = eA '' (Set.univ ×ˢ {⊥, ⊤}) := by
    have h := Manifold.EuclideanProdOverHalfSpace.boundary_eq Manifold.torusCoord
      Manifold.torusCoord_inr_zero (Circle × Set.Icc (0 : ℝ) 1)
    rw [h, boundary_product]
    rfl
  have hM : (𝓡∂ 3).boundary (Manifold.EuclideanProdOverHalfSpace e
      he (Circle × A)) = eM '' (Set.univ ×ˢ (𝓡∂ 2).boundary A) := by
    have h := Manifold.EuclideanProdOverHalfSpace.boundary_eq e
      he (Circle × A)
    rw [h, ModelWithCorners.boundary_of_boundaryless_left]
    rfl
  let lev : Fin 2 → Set.Icc (0 : ℝ) 1 := fun i => if i = 0 then ⊥ else ⊤
  have hlev : Function.Injective lev := by
    have h01 : (⊥ : Set.Icc (0 : ℝ) 1) ≠ ⊤ := fun h => by
      have := congrArg Subtype.val h
      simp at this
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [lev]
  have hc : ∀ i, Continuous fun p : Circle × Circle => eM (p.1, eA (p.2, lev i)) := fun i =>
    eM.continuous.comp (continuous_fst.prodMk
      (eA.continuous.comp (continuous_snd.prodMk continuous_const)))
  have hi : ∀ i j (p q : Circle × Circle),
      eM (p.1, eA (p.2, lev i)) = eM (q.1, eA (q.2, lev j)) → i = j ∧ p = q := by
    intro i j p q h
    have h1 := eM.injective h
    have h2 := eA.injective (Prod.mk.injEq _ _ _ _ ▸ h1).2
    exact ⟨hlev (Prod.mk.injEq _ _ _ _ ▸ h2).2,
      Prod.ext (Prod.mk.injEq _ _ _ _ ▸ h1).1 (Prod.mk.injEq _ _ _ _ ▸ h2).1⟩
  refine ⟨⟨fun i p => eM (p.1, eA (p.2, lev i)), fun i =>
    ((hc i).isClosedEmbedding fun p q h => (hi i i p q h).2).isEmbedding, ?_, ?_⟩⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (hi j i q p hq).1.symm
  · rw [hM, hA]
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, p, rfl⟩
      refine ⟨(p.1, eA (p.2, lev i)), ⟨(p.2, lev i), ?_, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro ⟨⟨w, a⟩, ⟨⟨u, t⟩, ht, rfl⟩, rfl⟩
      rcases ht with ht | ht
      · exact ⟨0, (w, u), by rw [show t = ⊥ from ht]; rfl⟩
      · exact ⟨1, (w, u), by rw [show t = ⊤ from ht]; rfl⟩

end Manifold3
