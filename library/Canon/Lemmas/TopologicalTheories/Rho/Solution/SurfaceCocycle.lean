/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Solution.Interior
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.SingularCohomology.Torsion
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.InfiniteRank.Blanchfield.Step
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge

/-!
# Twisted cocycles carried by a tube

On a tube where the coefficient system is trivial a complex cocycle supported in the tube becomes
a twisted cocycle. Two of them with disjoint supports have intersection number zero, and the self
intersection number of one is the untwisted one.

## Main results

* `FarTopology.Rho.exists_gauge_of_tube`: a tube on whose core the loops have value one.
* `FarTopology.Rho.exists_cocycle_eq_single`: the twisted cocycle.
* `FarTopology.Rho.cupValue_eq_zero_of_disjoint`, `FarTopology.Rho.cupValue_self_eq`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set Topology Finsupp
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open GroupRing

noncomputable section

namespace FarTopology.Rho

variable {X : Type} [TopologicalSpace X] {Γ : Type} [Group Γ] {a : singularCochain X Γ 1}

/-- A cocycle that vanishes on small simplices has value zero on a chain with small boundary. -/
theorem value_eq_zero_of_small {A : Type} [AddCommGroup A] (R : Type) [CommRing R] [Module R A]
    {𝒰 : Set (Set X)} (h𝒰 : ⋃ V ∈ 𝒰, interior V = univ) {k : ℕ}
    {f : singularCochain X A (k + 1)} (hf : singularCoboundary R X A (k + 1) f = 0)
    (h0 : IsVanishingOnSmall 𝒰 f) {V : Set X} (hV : V ∈ 𝒰) {z : singularChain X (k + 1)}
    (hz : singularChainBoundary X (k + 1) z ∈ singularChainsIn X V k) :
    linearCombination ℤ f z = 0 := by
  obtain ⟨-, -, hop⟩ := exists_small_cochain_operators (R := R) (A := A) h𝒰
  obtain ⟨ζ, hζ, rfl⟩ := hop k f h0 hf
  rw [linearCombination_singularCoboundary_eq]
  refine IsVanishingOnSmall.linearCombination_eq_zero hζ fun τ hτ => ⟨V, hV, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (mem_singularChainsIn_iff _).1 hz τ hτ t

/-- On a tube the cocycle is a change of trivialisation when it is one on the loops of the core. -/
theorem exists_gauge_of_tube {S P : Type} [TopologicalSpace S] [TopologicalSpace P]
    [PathConnectedSpace S] [SimplyConnectedSpace P] (ha : IsGroupCocycle a) {ν : C(S × P, X)}
    (hν : IsEmbedding ν) (p : P)
    (h : ∀ s : S, ∀ γ : Path s s,
      a (ofPath (γ.map (f := fun t => ν (t, p)) (by fun_prop))) = 1) :
    ∃ u : X → Γ, ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌,
      (∀ t, toMap e t ∈ range ν) →
        a e = u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹ := by
  have ha' := isCocycle_of_isGroupCocycle ha
  obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
  have hpath : ∀ {x y : S × P} (γ : Path x y),
      singularSimplexMap 1 ν (ofPath γ) = ofPath (γ.map ν.continuous) := fun γ =>
    ext_toMap fun t => by simp [toMap_singularSimplexMap, toMap_ofPath]
  obtain ⟨u, hu⟩ := Twisted.IsCocycle.exists_gauge_of_loops_eq
    (b := fun _ => (1 : Γ)) (ha'.comp_singularSimplexMap ν) (fun τ => one_mul 1) (s₀, p)
    fun γ => by
      let γ₀ : Path s₀ s₀ := γ.map continuous_fst
      have hh : γ.Homotopic (γ₀.prod (Path.refl p)) := by
        rw [show γ = γ₀.prod (γ.map continuous_snd) from Path.ext (funext fun t => rfl)]
        exact ⟨Path.Homotopic.prodHomotopy (Path.Homotopy.refl _)
          (SimplyConnectedSpace.paths_homotopic _ _).some⟩
      show a (singularSimplexMap 1 ν (ofPath γ)) = 1
      rw [hpath, ha'.ofPath_eq_of_homotopic (hh.map ν), ← h s₀ γ₀]
      exact congrArg a (ext_toMap fun t => by simp [toMap_ofPath])
  refine ⟨Function.extend ν u 1, fun e he => ?_⟩
  obtain ⟨e', rfl⟩ : ∃ e', singularSimplexMap 1 ν e' = e :=
    ⟨ofMap ((hν.toHomeomorph.symm : C(range ν, S × P)).comp
        ⟨fun t => ⟨toMap e t, he t⟩, by fun_prop⟩),
      ext_toMap fun t => congrArg Subtype.val (hν.toHomeomorph.apply_symm_apply _)⟩
  have h1 := congrFun hu e'
  simp only [Twisted.gauge, Function.comp_apply] at h1
  rw [mul_assoc, inv_mul_eq_one] at h1
  simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, hν.injective.extend_apply]
  exact eq_mul_inv_of_mul_eq h1.symm

variable {U Z : Set X} {u : X → Γ}

/-- **A cocycle supported in a trivialised open set** gives a twisted cocycle. -/
theorem exists_cocycle_eq_single (ha : IsGroupCocycle a) (hU : IsOpen U) (hZ : IsClosed Z)
    (hZU : Z ⊆ U)
    (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap e t ∈ U) →
      a e = u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
    {n : ℕ} {τ : singularCochain X ℂ n} (hτ : singularCoboundary ℂ X ℂ n τ = 0)
    (hτZ : IsVanishingOn τ Zᶜ) :
    ∃ x : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a x = 0 ∧
      ∀ σ, ((∀ t, toMap σ t ∈ U) ∨ ∀ t, toMap σ t ∈ Zᶜ) →
        x σ = MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0))) (τ σ) := by
  have hcov : ⋃ V ∈ ({U, Zᶜ} : Set (Set X)), interior V = univ := by
    rw [biUnion_insert, biUnion_singleton, hU.interior_eq, hZ.isOpen_compl.interior_eq,
      eq_univ_iff_forall]
    exact fun y => (em (y ∈ Z)).imp (fun h => hZU h) id
  suffices hφ : ∀ σ, SingularSubdivision.IsSmall ({U, Zᶜ} : Set (Set X)) (toMap σ) →
      equivariantCoboundary a
        (fun σ => MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0))) (τ σ)) σ = 0 by
    obtain ⟨x, hx, hxs⟩ := InfiniteRank.exists_cocycle_eq_on_small hcov ha _ hφ
    exact ⟨x, hx, fun σ hσ => hxs σ (hσ.elim
      (fun h => ⟨U, Or.inl rfl, range_subset_iff.2 h⟩)
      fun h => ⟨Zᶜ, Or.inr rfl, range_subset_iff.2 h⟩)⟩
  rintro σ ⟨V, hV | hV, hσV⟩
  · have hσ : ∀ t, toMap σ t ∈ U := fun t => hV ▸ hσV ⟨t, rfl⟩
    have hedge : edgeValue a 0 1 (Fin.zero_le _) σ =
        u (toMap σ (stdSimplex.vertex 0)) * (u (toMap σ (stdSimplex.vertex 1)))⁻¹ := by
      rw [edgeValue, hu _ (InfiniteRank.forall_toMap_map_mem _ hσ)]
      simp only [toMap_map_op_apply, stdSimplex.map_vertex]
      rfl
    have h := congrArg (MonoidAlgebra.singleAddHom (u (toMap σ (stdSimplex.vertex 0))))
      (congrFun hτ σ)
    rw [singularCoboundary_apply, map_sum, Fin.sum_univ_succ, Pi.zero_apply, map_zero] at h
    simp only [equivariantCoboundary, Twisted.toMap_δ_vertex, Fin.succAbove_zero,
      Fin.succ_zero_eq_one, Fin.succ_succAbove_zero, hedge, MonoidAlgebra.single_mul_single,
      one_mul, inv_mul_cancel_right]
    simpa [map_zsmul] using h
  · have hσ : ∀ (i : Fin (n + 2)), τ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 := fun i =>
      hτZ _ (forall_toMap_δ_mem σ i fun t => (show V = Zᶜ from hV) ▸ hσV ⟨t, rfl⟩)
    simp [equivariantCoboundary, hσ]

/-- **Disjointly supported cocycles** have intersection number zero. -/
theorem cupValue_eq_zero_of_disjoint (ha : IsGroupCocycle a) {Z' : Set X} (hZ : IsClosed Z)
    (hZ' : IsClosed Z') (hd : Disjoint Z Z') {x y : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hx : equivariantCoboundary a x = 0) (hy : equivariantCoboundary a y = 0)
    (hxZ : x ∈ vanishingCochains Zᶜ 2) (hyZ : y ∈ vanishingCochains Z'ᶜ 2)
    {z : singularChain X 4} (hz : singularChainBoundary X 4 z ∈ singularChainsIn X Zᶜ 3) :
    cupValue a 2 2 4 z x y = 0 := by
  have hcov : ⋃ V ∈ ({Zᶜ, Z'ᶜ} : Set (Set X)), interior V = univ := by
    rw [biUnion_insert, biUnion_singleton, hZ.isOpen_compl.interior_eq,
      hZ'.isOpen_compl.interior_eq, ← compl_inter, hd.inter_eq, compl_empty]
  refine value_eq_zero_of_small ℤ hcov ?_ ?_ (V := Zᶜ) (Or.inl rfl) hz
  · refine (singularCoboundary_twistedCup ha 2 2 x y).trans ?_
    rw [hx, hy]
    funext σ
    simp [twistedCup]
  · rintro σ ⟨V, rfl | rfl, hσ⟩
    · simp [twistedCup, mem_relativeCochains_iff_forall.1 hxZ _
        (InfiniteRank.forall_toMap_map_mem _ fun t => hσ ⟨t, rfl⟩)]
    · simp [twistedCup, mem_relativeCochains_iff_forall.1 hyZ _
        (InfiniteRank.forall_toMap_map_mem _ fun t => hσ ⟨t, rfl⟩)]

/-- **The self intersection number** of a cocycle of a trivialised open set. -/
theorem cupValue_self_eq (ha : IsGroupCocycle a) (hU : IsOpen U) (hZ : IsClosed Z) (hZU : Z ⊆ U)
    (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌, (∀ t, toMap e t ∈ U) →
      a e = u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)
    {τ : singularCochain X ℂ 2} (hτ : singularCoboundary ℂ X ℂ 2 τ = 0)
    (hτZ : IsVanishingOn τ Zᶜ) (hreal : ∀ σ, starRingEnd ℂ (τ σ) = τ σ)
    {x : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hx : equivariantCoboundary a x = 0)
    (hxτ : ∀ σ, ((∀ t, toMap σ t ∈ U) ∨ ∀ t, toMap σ t ∈ Zᶜ) →
      x σ = MonoidAlgebra.single (u (toMap σ (stdSimplex.vertex 0))) (τ σ))
    {z : singularChain X 4} (hz : singularChainBoundary X 4 z ∈ singularChainsIn X Zᶜ 3) :
    cupValue a 2 2 4 z x x = MonoidAlgebra.single 1
      (linearCombination ℤ (cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4 τ τ) z) := by
  set g := cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 4 τ τ
  let h1 : ℂ →+ MonoidAlgebra ℂ Γ := MonoidAlgebra.singleAddHom 1
  have hcov : ⋃ V ∈ ({U, Zᶜ} : Set (Set X)), interior V = univ := by
    rw [biUnion_insert, biUnion_singleton, hU.interior_eq, hZ.isOpen_compl.interior_eq,
      eq_univ_iff_forall]
    exact fun y => (em (y ∈ Z)).imp (fun h => hZU h) id
  let f : singularCochain X (MonoidAlgebra ℂ Γ) 4 := twistedCup a 2 2 4 x x - fun σ => h1 (g σ)
  have h0 : linearCombination ℤ f z = 0 := by
    refine value_eq_zero_of_small ℤ hcov ?_ ?_ (V := Zᶜ) (Or.inr rfl) hz
    · have hg : singularCoboundary ℤ X ℂ 4 g = 0 := by
        rw [show singularCoboundary ℤ X ℂ 4 g = singularCoboundary ℂ X ℂ 4 g from funext fun σ => by
          simp [singularCoboundary_apply]]
        refine (singularCoboundary_cochainCupAux (LinearMap.mul ℂ ℂ) 2 2 τ τ).trans ?_
        rw [hτ]
        funext σ
        simp
      rw [map_sub, sub_eq_zero]
      refine (singularCoboundary_twistedCup ha 2 2 x x).trans ?_
      rw [hx, singularCoboundary_comp_addMonoidHom ℤ h1, hg]
      funext σ
      simp [twistedCup, h1]
    · rintro σ ⟨V, hV | hV, hσV⟩
      · have hσ : ∀ t, toMap σ t ∈ U := fun t => hV ▸ hσV ⟨t, rfl⟩
        have hedge : edgeValue a 0 ((backFace 2 4).toOrderHom 0) (Fin.zero_le _) σ =
            u (toMap σ (stdSimplex.vertex 0)) *
              (u (toMap σ (stdSimplex.vertex ((backFace 2 4).toOrderHom 0))))⁻¹ := by
          rw [edgeValue, hu _ (InfiniteRank.forall_toMap_map_mem _ hσ)]
          simp only [toMap_map_op_apply, stdSimplex.map_vertex]
          rfl
        have h0' : (frontFace 2 4).toOrderHom 0 = 0 := by decide
        simp only [f, Pi.sub_apply, twistedCup, edgeFromZero, hedge, h1, g, cochainCupAux_apply,
          hxτ _ (Or.inl (InfiniteRank.forall_toMap_map_mem _ hσ)), toMap_map_op_apply,
          stdSimplex.map_vertex,
          adjointElement_single, hreal, MonoidAlgebra.single_mul_single,
          MonoidAlgebra.singleAddHom_apply, LinearMap.mul_apply', one_mul, sub_eq_zero]
        erw [h0', inv_mul_cancel_right, inv_mul_cancel]
      · have hσ : ∀ t, toMap σ t ∈ Zᶜ := fun t => (show V = Zᶜ from hV) ▸ hσV ⟨t, rfl⟩
        simp [f, twistedCup, h1, g, cochainCupAux_apply,
          hxτ _ (Or.inr (InfiniteRank.forall_toMap_map_mem _ hσ)),
          hτZ _ (InfiniteRank.forall_toMap_map_mem _ hσ)]
  rw [linearCombination_sub_cochain, sub_eq_zero] at h0
  rw [cupValue_apply, h0]
  exact linearCombination_comp_addMonoidHom h1 g z

end FarTopology.Rho

end
