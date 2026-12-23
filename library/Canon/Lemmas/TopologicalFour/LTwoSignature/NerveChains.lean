/-
Chains of a fine nerve.
-/
import Canon.Lemmas.SingularHomology.SmallChainMap
import Canon.Lemmas.SingularHomology.SubdivisionCarried
import Canon.Lemmas.TopologicalFour.LTwoSignature.Nerve

/-!
# Chains of a fine nerve

The nearest tuples of the small simplices and the straight simplices of tuples give chain maps
between the singular chains and the chains of tuples of a nerve, and the prism of the doubled
simplices and the subdivision homotopy show that straightening the nearest tuples is homotopic to
the identity.  All these maps move a chain by less than the scale of the nerve.

## Main results

* `TopologicalFour.LTwo.Nerve.bdry_toNerve`, `TopologicalFour.LTwo.Nerve.sbdry_realiseChain`:
  the chain maps.
* `TopologicalFour.LTwo.Nerve.sbdry_retractionHomotopy`: the homotopy.
* `TopologicalFour.LTwo.Nerve.dist_lt_of_mem_toNerve` and its companions: locality.
-/

open Finsupp SingularSubdivision

noncomputable section

namespace TopologicalFour.LTwo.Nerve

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) {n : ℕ}

/-- The nearest tuples of the simplices of a chain. -/
def nearChain (n : ℕ) : SChain X n →ₗ[ℤ] TupleComplex.Chain N.Vertex (n + 1) :=
  lmapDomain ℤ ℤ fun σ : C(Splx n, X) => N.near ∘ σ ∘ vertices n

/-- The straight simplices of the tuples of a chain. -/
def realiseChain (n : ℕ) : TupleComplex.Chain N.Vertex (n + 1) →ₗ[ℤ] SChain X n :=
  lmapDomain ℤ ℤ fun w : Fin (n + 1) → N.Vertex => N.realise w

/-- The chain uses only tuples that span simplices. -/
def IsSupported (c : TupleComplex.Chain N.Vertex (n + 1)) : Prop :=
  ∀ w ∈ c.support, N.IsSimplex w

/-- The nearest tuple of a simplex. -/
theorem nearChain_single (σ : C(Splx n, X)) :
    N.nearChain n (single σ 1) = single (N.near ∘ σ ∘ vertices n) 1 := by
  simp [nearChain, lmapDomain_apply, mapDomain_single]

/-- The straight simplex of a tuple. -/
theorem realiseChain_single (w : Fin (n + 1) → N.Vertex) :
    N.realiseChain n (single w 1) = single (N.realise w) 1 := by
  simp [realiseChain, lmapDomain_apply, mapDomain_single]

/-- Taking nearest tuples commutes with boundaries. -/
theorem bdry_nearChain (c : SChain X (n + 1)) :
    TupleComplex.bdry N.Vertex (n + 1) (N.nearChain (n + 1) c) =
      N.nearChain n (sbdry X n c) := by
  suffices h : TupleComplex.bdry N.Vertex (n + 1) ∘ₗ N.nearChain (n + 1) =
      N.nearChain n ∘ₗ sbdry X n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, nearChain_single, TupleComplex.bdry_single, sbdry_single,
    map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun w => _ • single w (1 : ℤ)) (funext fun j => ?_)
  exact congrArg (fun t => N.near (σ t)) (stdSimplex.map_vertex _ _).symm

/-- The nearest tuples of a small chain span simplices. -/
theorem isSupported_nearChain {c : SChain X n} (hc : SmallSupp N.cover c) :
    N.IsSupported (N.nearChain n c) := by
  classical
  intro w hw
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hw)
  exact N.isSimplex_near (hc σ hσ)

/-- Straightening commutes with boundaries on simplices of the nerve. -/
theorem sbdry_realiseChain {c : TupleComplex.Chain N.Vertex (n + 2)} (hc : N.IsSupported c) :
    sbdry X n (N.realiseChain (n + 1) c) =
      N.realiseChain n (TupleComplex.bdry N.Vertex (n + 1) c) := by
  have key : c ∈ LinearMap.eqLocus (sbdry X n ∘ₗ N.realiseChain (n + 1))
      (N.realiseChain n ∘ₗ TupleComplex.bdry N.Vertex (n + 1)) := by
    rw [← c.sum_single]
    refine Submodule.sum_mem _ fun w hw => ?_
    show single w (c w) ∈ _
    rw [← smul_single_one w (c w)]
    refine Submodule.smul_mem _ _ ?_
    simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, realiseChain_single, sbdry_single,
      TupleComplex.bdry_single, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun f => _ • single f (1 : ℤ))
      (ContinuousMap.ext fun t => N.realise_map (hc w hw) i.succAbove t)
  exact key

/-- The prism from a simplex to the straightening of its nearest tuple. -/
def prism (n : ℕ) : SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  prismChain N.homotopy n

/-- The prism moves a small chain to the straightening of its nearest tuples. -/
theorem moveChain_homotopy {c : SChain X n} (hc : SmallSupp N.cover c) :
    moveChain N.homotopy n c = N.realiseChain n (N.nearChain n c) := by
  have key : c ∈ LinearMap.eqLocus (moveChain N.homotopy n)
      (N.realiseChain n ∘ₗ N.nearChain n) := by
    rw [← c.sum_single]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    show single σ (c σ) ∈ _
    rw [← smul_single_one σ (c σ)]
    refine Submodule.smul_mem _ _ ?_
    simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, nearChain_single, realiseChain_single,
      moveChain, linearCombination_single, one_smul, N.homotopy_inr (hc σ hσ)]
  exact key

/-- The prism formula on small chains of degree zero. -/
theorem sbdry_prism_zero {c : SChain X 0} (hc : SmallSupp N.cover c) :
    sbdry X 0 (N.prism 0 c) = N.realiseChain 0 (N.nearChain 0 c) - c := by
  have key : c ∈ LinearMap.eqLocus (sbdry X 0 ∘ₗ N.prism 0)
      (moveChain N.homotopy 0 - LinearMap.id) := by
    rw [← c.sum_single]
    refine Submodule.sum_mem _ fun σ hσ => ?_
    show single σ (c σ) ∈ _
    rw [← smul_single_one σ (c σ)]
    refine Submodule.smul_mem _ _ ?_
    have h := TupleComplex.bdry_double 0 (single (id : Fin 1 → Fin 1) (1 : ℤ))
    have h0 : ∀ d : TupleComplex.Chain (Fin 1) 0,
        (TupleComplex.double 0 d : TupleComplex.Chain (Fin 1 ⊕ Fin 1) 1) = 0 := fun _ => rfl
    rw [h0, add_zero] at h
    have hI : single σ (1 : ℤ) = real (N.homotopy 0 σ) 0
        (TupleComplex.map (doubledVertex 0) 1
          (TupleComplex.map Sum.inl 1 (single id 1))) := by
      simp only [TupleComplex.map_single, real_single, Function.comp_id,
        N.homotopy_inl (hc σ hσ)]
    simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, prism, prismChain, moveChain, linearCombination_single, one_smul]
    rw [sbdry_real, ← TupleComplex.map_bdry, h, map_sub, map_sub, ← hI, TupleComplex.map_single,
      TupleComplex.map_single, real_single]
    rfl
  rw [← N.moveChain_homotopy hc]
  exact key

/-- The prism formula on small chains of positive degree. -/
theorem sbdry_prism {c : SChain X (n + 1)} (hc : SmallSupp N.cover c) :
    sbdry X (n + 1) (N.prism (n + 1) c) + N.prism n (sbdry X n c) =
      N.realiseChain (n + 1) (N.nearChain (n + 1) c) - c := by
  rw [← N.moveChain_homotopy hc]
  exact sbdry_prismChain n fun σ hσ =>
    ⟨N.homotopy_inl (hc σ hσ), N.homotopy_face (hc σ hσ)⟩

/-- The chain map to the nerve: the nearest tuples of the small chain of a chain. -/
def toNerve (n : ℕ) : SChain X n →ₗ[ℤ] TupleComplex.Chain N.Vertex (n + 1) :=
  N.nearChain n ∘ₗ toSmall N.cover n

/-- Its values span simplices. -/
theorem isSupported_toNerve (c : SChain X n) : N.IsSupported (N.toNerve n c) :=
  N.isSupported_nearChain (smallSupp_toSmall N.cover_interior c)

/-- It is a chain map. -/
theorem bdry_toNerve (c : SChain X (n + 1)) :
    TupleComplex.bdry N.Vertex (n + 1) (N.toNerve (n + 1) c) = N.toNerve n (sbdry X n c) := by
  simp [toNerve, bdry_nearChain, sbdry_toSmall]

/-- The homotopy from the identity to straightening after the chain map to the nerve. -/
def retractionHomotopy (n : ℕ) : SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  N.prism n ∘ₗ toSmall N.cover n - SingularSubdivision.hop N.cover n

/-- The homotopy formula in degree zero. -/
theorem sbdry_retractionHomotopy_zero (c : SChain X 0) :
    sbdry X 0 (N.retractionHomotopy 0 c) = N.realiseChain 0 (N.toNerve 0 c) - c := by
  simp only [retractionHomotopy, toNerve, LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    N.sbdry_prism_zero (smallSupp_toSmall N.cover_interior c)]
  simp only [toSmall, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  abel

/-- The homotopy formula in positive degrees. -/
theorem sbdry_retractionHomotopy (c : SChain X (n + 1)) :
    sbdry X (n + 1) (N.retractionHomotopy (n + 1) c) + N.retractionHomotopy n (sbdry X n c) =
      N.realiseChain (n + 1) (N.toNerve (n + 1) c) - c := by
  have h := N.sbdry_prism (smallSupp_toSmall N.cover_interior c)
  rw [sbdry_toSmall] at h
  simp only [retractionHomotopy, toNerve, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [← eq_sub_iff_add_eq] at h
  rw [h]
  simp only [toSmall, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  abel

section Local

variable {V : Set X}

/-- The chain map to small chains keeps the chains in a set. -/
theorem smallSupp_toSmall_of_mem {c : SChain X n} (hc : SmallSupp {V} c) :
    SmallSupp {V} (toSmall N.cover n c) := by
  have hb : ∀ {k} {d : SChain X (k + 1)}, SmallSupp {V} d → SmallSupp {V} (sbdry X k d) := by
    intro k d hd
    refine hd.apply (sbdry X k) fun σ hσ => ?_
    rw [sbdry_single]
    exact smallSupp_sum _ _ fun i _ => (smallSupp_single (hσ.comp _) 1).zsmul _
  cases n with
  | zero =>
    simp only [toSmall, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    exact hc.sub (hb hc.map_hop)
  | succ n =>
    simp only [toSmall, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
    exact (hc.sub (hb hc.map_hop)).sub (hb hc).map_hop

/-- The tuples of the image in the nerve of a chain in `V` have vertices within `ε` of `V`. -/
theorem dist_lt_of_mem_toNerve {c : SChain X n} (hc : SmallSupp {V} c)
    {w : Fin (n + 1) → N.Vertex} (hw : w ∈ (N.toNerve n c).support) (i : Fin (n + 1)) :
    ∃ x ∈ V, dist (N.pos (w i)) x < ε := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (mapDomain_support hw)
  obtain ⟨U, rfl, hU⟩ := N.smallSupp_toSmall_of_mem hc σ hσ
  exact ⟨_, hU ⟨vertices n i, rfl⟩, N.dist_pos_near _⟩

/-- The homotopy of a chain in `V` stays within `ε` of `V`. -/
theorem dist_lt_of_mem_retractionHomotopy (hε : 0 < ε) {c : SChain X n} (hc : SmallSupp {V} c)
    {τ : C(Splx (n + 1), X)} (hτ : τ ∈ (N.retractionHomotopy n c).support) (t : Splx (n + 1)) :
    ∃ x ∈ V, dist (τ t) x < ε := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_sub hτ) with h | h
  · obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.1 (support_apply_subset (N.prism n) _ h)
    obtain ⟨U, rfl, hU⟩ := N.smallSupp_toSmall_of_mem hc σ hσ
    simp only [prism, prismChain, linearCombination_single, one_smul] at hτσ
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hτσ)
    exact ⟨σ (vertices n 0), hU ⟨_, rfl⟩,
      N.dist_homotopy (smallSupp_toSmall N.cover_interior c σ hσ) _ _⟩
  · obtain ⟨U, rfl, hU⟩ := hc.map_hop (𝒰 := N.cover) τ h
    exact ⟨τ t, hU ⟨t, rfl⟩, by rwa [dist_self]⟩

end Local

end TopologicalFour.LTwo.Nerve
