import Canon.Models.FiniteGaugeTau.Support
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open CategoryTheory MulOpposite Simplicial

universe u

namespace DijkgraafWitten.Tau

variable {F : Type} [Group F] [TopologicalSpace F] {M : Type u} [TopologicalSpace M]

/-- The action on each fibre is free (from Canon's `exists_trivialization`). -/
theorem smul_eq_self_iff (P : PrincipalBundle.{u} F M) (p : P.E) (g : F) :
    op g • p = p ↔ g = 1 := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj p)
  constructor
  · intro h
    have h1 := he p (e.mem_source.mpr hb) g
    rw [h] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
  · rintro rfl
    rw [op_one, one_smul]

/-- Two points of one fibre differ by an element of `F` (the action is transitive on fibres). -/
theorem exists_carries (P : PrincipalBundle.{u} F M) {x y : P.E} (h : P.proj x = P.proj y) :
    ∃ g : F, Carries P x y g := by
  obtain ⟨e, hb, he⟩ := P.exists_trivialization (P.proj x)
  have hx : x ∈ e.source := e.mem_source.mpr hb
  have hy : y ∈ e.source := e.mem_source.mpr (h ▸ hb)
  have hgx : op ((e x).2⁻¹ * (e y).2) • x ∈ e.source := by
    rw [e.mem_source, P.proj_smul]
    exact hb
  refine ⟨(e x).2⁻¹ * (e y).2, e.toOpenPartialHomeomorph.injOn hgx hy ?_⟩
  refine Prod.ext ?_ ?_
  · exact (e.coe_fst hgx).trans ((P.proj_smul _ x).trans (h.trans (e.coe_fst hy).symm))
  · exact (he x hx _).trans (mul_inv_cancel_left _ _)

/-- The element carrying `x` to `y` is unique (the action is free). -/
theorem carries_unique (P : PrincipalBundle.{u} F M) {x y : P.E} {g g' : F}
    (h : Carries P x y g) (h' : Carries P x y g') : g = g' := by
  have hx : op (g * g'⁻¹) • x = x := by
    unfold Carries at h h'
    rw [op_mul, mul_smul, h, ← h', smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]
  exact mul_inv_eq_one.mp ((smul_eq_self_iff P x _).mp hx)

/-- F0: for discrete `F`, the projection of a principal `F`-bundle is a covering map. -/
theorem isCoveringMap_proj [DiscreteTopology F] (P : PrincipalBundle.{u} F M) :
    IsCoveringMap P.proj := fun b => by
  obtain ⟨e, hb, -⟩ := P.exists_trivialization b
  exact (IsEvenlyCovered.of_trivialization hb).to_isEvenlyCovered_preimage

/-- The standard simplex is simply connected (it is convex and nonempty). -/
theorem simplyConnectedSpace_stdSimplex (n : ℕ) :
    SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  haveI := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, (stdSimplex.vertex (S := ℝ) (0 : Fin (n + 1))).2⟩
  inferInstance

/-- The standard simplex is locally path-connected (it is convex). -/
theorem locallyPathConnectedSpace_stdSimplex (n : ℕ) :
    LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace

/-- Lifts of a singular simplex through a point over a given vertex exist and are unique. -/
theorem existsUnique_lift [DiscreteTopology F] (P : PrincipalBundle.{u} F M) {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n + 1)), M)) (a : stdSimplex ℝ (Fin (n + 1))) (e₀ : P.E)
    (he : P.proj e₀ = f a) :
    ∃! Λ : C(stdSimplex ℝ (Fin (n + 1)), P.E), Λ a = e₀ ∧ P.proj ∘ Λ = f :=
  haveI := simplyConnectedSpace_stdSimplex n
  haveI := locallyPathConnectedSpace_stdSimplex n
  (isCoveringMap_proj P).existsUnique_continuousMap_lifts f a e₀ he

/-- H1 at one edge: the holonomy `gⱼ` of the edge `vⱼ → vⱼ₊₁` exists and is unique. -/
theorem existsUnique_edgeHolonomy [DiscreteTopology F] (P : PrincipalBundle.{u} F M)
    (s : Sect P) {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌) (j : Fin n) :
    ∃! k : F, ∃ Λ : C(stdSimplex ℝ (Fin (n + 1)), P.E),
      (∀ t, P.proj (Λ t) = simplexMap σ t) ∧
      Λ (stdSimplex.vertex j.castSucc) = s.1 (simplexMap σ (stdSimplex.vertex j.castSucc)) ∧
      Carries P (Λ (stdSimplex.vertex j.succ))
        (s.1 (simplexMap σ (stdSimplex.vertex j.succ))) k := by
  obtain ⟨Λ, ⟨hΛ0, hΛ⟩, huniq⟩ := existsUnique_lift P (simplexMap σ)
    (stdSimplex.vertex j.castSucc) (s.1 (simplexMap σ (stdSimplex.vertex j.castSucc))) (s.2 _)
  obtain ⟨k, hk⟩ := exists_carries P (x := Λ (stdSimplex.vertex j.succ))
    (y := s.1 (simplexMap σ (stdSimplex.vertex j.succ)))
    ((congrFun hΛ _).trans (s.2 _).symm)
  refine ⟨k, ⟨Λ, fun t => congrFun hΛ t, hΛ0, hk⟩, ?_⟩
  rintro k' ⟨Λ', hΛ'p, hΛ'0, hk'⟩
  have hΛΛ' : Λ' = Λ := huniq Λ' ⟨hΛ'0, funext hΛ'p⟩
  rw [hΛΛ'] at hk'
  exact carries_unique P hk' hk

/-- **H1, PROVED.** For discrete `F`, each singular simplex has exactly one
holonomy relative to the points `s`. -/
theorem holonomyUnique [DiscreteTopology F] : HolonomyUnique F M := by
  intro P s n σ
  choose g hg hgu using existsUnique_edgeHolonomy P s σ
  exact ⟨g, hg, fun g' hg' => funext fun j => hgu j (g' j) (hg' j)⟩

/-- **H1′, PROVED.** Each vertical step of a bundle map exists and is unique (no
discreteness is needed: only the fibre action). -/
theorem verticalUnique : VerticalUnique F M := by
  intro P Q φ hφ sP sQ n σ i
  obtain ⟨k, hk⟩ := exists_carries Q (x := φ (sP.1 (simplexMap σ (stdSimplex.vertex i))))
    (y := sQ.1 (simplexMap σ (stdSimplex.vertex i))) ((hφ.2.1 _).trans ((sP.2 _).trans
      (sQ.2 _).symm))
  exact ⟨k, hk, fun k' hk' => carries_unique Q hk' hk⟩

end DijkgraafWitten.Tau
