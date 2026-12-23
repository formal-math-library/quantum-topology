/-
The classes that a solution and base pieces give in a closed model.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Assembly.Obstruction
import Canon.Lemmas.TopologicalTheories.Rank.Family.Base
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Signature
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.TopManifold.Double

/-!
# The classes of a closed model

A closed four-manifold made of a solution of level `n.5` and a tower has, over a group whose term
of index `n + 1` of the derived series is trivial, at most as many independent twisted classes as
its second Betti number.  Half of the classes of the solution are isotropic with independent rows,
and each base piece in the tower gives two classes with the form of the base knot; classes of
pieces that do not overlap do not meet.

## Main results

* `FarTopology.Rank.not_rowsIndependent_of_rank_le`: the bound on the rank.
* `FarTopology.Rank.exists_isotropic_family`: independent isotropic rows move to the space.
* `FarTopology.Rank.exists_hasClasses`: the classes.
-/

open CategoryTheory AlgebraicTopology GroupRing Set Topology MulOpposite
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour TopologicalFour.InfiniteRank TopologicalFour.LTwo

noncomputable section

namespace FarTopology.Rank

variable {Y : Type} [TopologicalSpace Y] {Γ : Type} [Group Γ] {a : singularCochain Y Γ 1}

/-- The twisted cocycles that vanish on a set vanish on every smaller one. -/
theorem equivariantCocycles_subset {S T : Set Y} (h : S ⊆ T)
    {φ : singularCochain Y (MonoidAlgebra ℂ Γ) 2} (hφ : φ ∈ equivariantCocycles a T) :
    φ ∈ equivariantCocycles a S :=
  ⟨mem_relativeCochains_iff_forall.2 fun σ hσ =>
    mem_relativeCochains_iff_forall.1 hφ.1 σ fun t => h (hσ t), hφ.2⟩

/-- The interior of a piece is dense in it. -/
theorem range_subset_closure_image {P : Type} [TopologicalSpace P]
    (hP : IsTopologicalManifold 4 P) (e : C(P, Y)) :
    range e ⊆ closure (e '' (boundary 4 P)ᶜ) := by
  rw [← image_univ, ← (dense_compl_boundary_of_forall_exists_chart
    hP.exists_halfSpace_chart).closure_eq]
  exact image_closure_subset_closure_image e.continuous

variable [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]

/-- **The bound on the rank.** On a closed manifold with second homology of rank at most `D` the
rows of the intersection pairing of more than `D` twisted cocycles are dependent. -/
theorem not_rowsIndependent_of_rank_le (hY : IsTopologicalManifold 4 Y)
    (hΓ : Group.IsPolyTorsionFreeAbelian Γ) (ha : IsGroupCocycle a) {z : singularChain Y 4}
    (hz : singularChainBoundary Y 4 z = 0) {D : ℕ}
    (hD : Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) ≤ D)
    (x : Fin (D + 1) → equivariantCocycles a (∅ : Set Y)) :
    ¬RowsIndependent (Rho.cocyclePairing a z ∅) x := fun hx => by
  let _ : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have hz' : singularChainBoundary Y 4 z ∈ singularChainsIn Y (∅ : Set Y) 3 := by
    rw [hz]
    exact zero_mem _
  obtain ⟨r, hr, w, hw⟩ := exists_relation_of_rank_lt hY hΓ ha hD (fun i => (x i).1)
    fun i => (x i).2.2
  refine hr (funext fun j => ?_)
  have h0 : (fun j => adjointElement (r j)) = 0 := hx _ fun y => ?_
  · simpa using congrArg adjointElement (congrFun h0 j)
  have hsym : ∀ j, adjointElement (r j) * Rho.cocyclePairing a z ∅ (x j) y =
      adjointElement (equivariantPairing a z y.1 (x j).1 * r j) := fun j => by
    rw [adjointElement_mul]
    exact congrArg _ (Rho.equivariantPairing_symm ha hz' (x j).2 y.2)
  have h1 : ∑ j, equivariantPairing a z y.1 (x j).1 * r j = 0 := by
    rw [← cupValue_coboundary_eq_zero ha hz' y.2 w, hw, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← equivariantPairing_eq_cupValue]
    rfl
  simp only [hsym]
  rw [show (∑ j, adjointElement (equivariantPairing a z y.1 (x j).1 * r j)) =
    adjointElement (∑ j, equivariantPairing a z y.1 (x j).1 * r j) from
      (map_sum adjointAddHom _ _).symm, h1, adjointElement_zero]

omit [CompactSpace Y] [SecondCountableTopology Y] in
/-- **Isotropic rows move to the space.** An isotropic family with independent rows of a piece
gives one of the space that vanishes off the interior of the piece. -/
theorem exists_isotropic_family {P : Type} [TopologicalSpace P] [CompactSpace P] {e : C(P, Y)}
    (hP : IsTopologicalManifold 4 P) (he : IsPiece e) {s : ℤ} (hs : s = 1 ∨ s = -1)
    {z : singularChain Y 4} {zP : singularChain P 4} (hag : Agrees e s zP z)
    (hzP : IsRelativeFundamentalCycle zP) (ha : IsGroupCocycle a) {k : ℕ}
    {x : Fin k → equivariantCocycles (pullCochain e a) (boundary 4 P)}
    (hiso : ∀ j l, Rho.cocyclePairing (pullCochain e a) zP (boundary 4 P) (x j) (x l) = 0)
    (hx : RowsIndependent (Rho.cocyclePairing (pullCochain e a) zP (boundary 4 P)) x) :
    ∃ L : Fin k → equivariantCocycles a (∅ : Set Y),
      (∀ i, (L i).1 ∈ equivariantCocycles a (e '' (boundary 4 P)ᶜ)ᶜ) ∧
      RowsIndependent (Rho.cocyclePairing a z ∅) L ∧
      ∀ i j, Rho.cocyclePairing a z ∅ (L i) (L j) = 0 := by
  -- the family is extended together with all the cocycles that test its rows
  obtain ⟨ψ, K, -, hKe, hψ, hpair⟩ := exists_piece_extension hP he hag hzP.1 ha
    (Sum.elim (fun i => (x i).1)
      fun y : equivariantCocycles (pullCochain e a) (boundary 4 P) => y.1)
    fun k => Sum.rec (fun i => (x i).2) (fun y => y.2) k
  refine ⟨fun i => ⟨ψ (.inl i), equivariantCocycles_subset (empty_subset _) (hψ _)⟩,
    fun i => equivariantCocycles_subset (compl_subset_compl.2 hKe) (hψ _), fun c hc => ?_,
    fun i j => (hpair _ _).trans ((congrArg (s • ·) ?_).trans (smul_zero _))⟩
  · refine hx c fun y => ?_
    have h := hc ⟨ψ (.inr y), equivariantCocycles_subset (empty_subset _) (hψ _)⟩
    simp only [Rho.cocyclePairing, hpair, mul_smul_comm, ← Finset.smul_sum] at h
    rcases hs with rfl | rfl <;> simpa [Rho.cocyclePairing] using h
  · exact hiso i j

/-- **The classes of a closed model.** In a closed model over a boundary with infinite cyclic
first homology a solution of level `n.5` and base pieces that lie `n` terms deep in the tower,
with disjoint interiors, as many as half the rank of its second homology, give the classes of the
signature argument. -/
theorem exists_hasClasses [PathConnectedSpace Y] {n : ℕ} {M V W : Type} [TopologicalSpace M]
    [TopologicalSpace V] [TopologicalSpace W] {iV : C(M, V)} {iW : C(M, W)}
    {zV : singularChain V 4} {zW : singularChain W 4} (S : ClosedModel iV iW zV zW Y)
    (hV : TopManifold.IsSolution (2 * n + 1) iV) (hzV : IsRelativeFundamentalCycle zV)
    [PathConnectedSpace M]
    (hM : ∃ m : M, Nonempty (Abelianization (FundamentalGroup M m) ≃* Multiplicative ℤ))
    {N : ℕ} {w : Fin N → ℕ} {s : Fin N → ℤ} {M₀ P₀ : Fin N → Type}
    [∀ x, TopologicalSpace (M₀ x)] [∀ x, TopologicalSpace (P₀ x)]
    {i₀ : ∀ x, C(M₀ x, P₀ x)} {z₀ : ∀ x, singularChain (P₀ x) 4} {e₀ : ∀ x, C(P₀ x, Y)}
    {μ₀ : ∀ x, C(Circle, M₀ x)}
    (h₀ : ∀ x, IsBase (w x) (i₀ x) (z₀ x) ∧ IsPiece (e₀ x) ∧ Agrees (e₀ x) (s x) (z₀ x) S.z ∧
      Generates (μ₀ x) ∧ e₀ x '' (boundary 4 (P₀ x))ᶜ ⊆ S.eW '' (boundary 4 W)ᶜ ∧
      ∀ p g, FundamentalGroup.map (e₀ x) p g ∈
        rationalDerivedSeries (FundamentalGroup Y (e₀ x p)) n)
    (hdisj : ∀ x x', x ≠ x' →
      Disjoint (e₀ x '' (boundary 4 (P₀ x))ᶜ) (e₀ x' '' (boundary 4 (P₀ x'))ᶜ))
    (hrank : Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 * N) :
    ∃ k, HasClasses S.z n k w s fun x => ((e₀ x).comp (i₀ x)).comp (μ₀ x) := by
  obtain ⟨m, hm⟩ := hM
  have hL := Supplements.hasDualClasses_of_isSolution hV
  rw [show (2 * n + 1 + 1) / 2 = n + 1 by omega] at hL
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Module.rank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of V)) = 2 * k := by
    obtain ⟨-, -, -, -, -, -, -, -, -, k, -, -, -, -, hk⟩ := hL
    exact ⟨k, hk⟩
  refine ⟨k, fun Γ _ hΓ hΓn y φ hker a ha hφ => ?_⟩
  have hY := isTopologicalManifold_of_forall_exists_euclidean_chart S.exists_chart
  refine ⟨fun x => not_rowsIndependent_of_rank_le hY hΓ ha S.isLocallyGenerating.1
    (S.rank_homology.trans_eq (by
      rw [Module.finrank_eq_of_rank_eq (n := 2 * k) (by exact_mod_cast hk), hrank,
        add_comm (2 * k)])) x, ?_⟩
  choose g ψ K _hK hKe hψ hG hgμ using fun x => exists_base_classes ha (h₀ x).1 (h₀ x).2.1
    (h₀ x).2.2.1 fun p g h =>
      commute_loopValue ha hker hφ ((h₀ x).2.2.2.2.2 p g) ((h₀ x).2.2.2.2.2 p h)
  obtain ⟨⟨hVm, hVc, -⟩, -, hVi, hVb, -⟩ := hV.isH1Bordism
  have := uniqueProds_of_isPolyTorsionFreeAbelian hΓ
  have := hVm.t2Space
  have := compactSpace_of_range_eq_boundary (n := 3) hVm hVi hVb
  obtain ⟨k', l, hk', hiso, hl⟩ := Rho.exists_isotropic_rowsIndependent hV.isH1Bordism hL hΓ hΓn
    (Rho.isGroupCocycle_pullCochain ha S.eV) hzV hm.some
  obtain rfl : k' = k := by
    have h : 2 * k' = 2 * k := by exact_mod_cast hk'.symm.trans hk
    omega
  obtain ⟨L, hLV, hLind, hLiso⟩ := exists_isotropic_family hVm S.isPiece_eV S.sV_unit
    S.agrees_eV hzV ha hiso hl
  have hψ' : ∀ x i, ψ x i ∈ equivariantCocycles a (e₀ x '' (boundary 4 (P₀ x))ᶜ)ᶜ :=
    fun x i => equivariantCocycles_subset (compl_subset_compl.2 (hKe x)) (hψ x i)
  refine ⟨g, fun x i => ⟨ψ x i, equivariantCocycles_subset (empty_subset _) (hψ x i)⟩, L,
    fun x i j => congrFun (congrFun (hG x) i) j, fun x x' i j hne => ?_, hLind, hLiso,
    fun i x j => equivariantPairing_eq_zero_of_disjoint
      (S.disjoint_eV.mono_right (h₀ x).2.2.2.2.1) ha S.agrees_eV (hLV i) (hψ' x j),
    fun x δ => (hgμ x (μ₀ x) (h₀ x).2.2.2.1).trans (loopValue_eq_one_iff ha hφ δ _)⟩
  refine equivariantPairing_eq_zero_of_disjoint ?_ ha (h₀ x).2.2.1 (hψ' x i) (hψ' x' j)
  exact ((hdisj x x' hne).closure_left (h₀ x').2.1.isOpen_image).mono_left
    (range_subset_closure_image (h₀ x).1.1.isH1Bordism.1.1 _)

end FarTopology.Rank

end
