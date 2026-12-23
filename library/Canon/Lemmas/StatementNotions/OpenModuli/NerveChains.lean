/-
The homology of the nerve of an acyclic partially ordered set.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CoverHomology
import Canon.Lemmas.StatementNotions.OpenModuli.NerveMorse
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Nerves of acyclic posets

## Main results

* `StatementNotions.OpenModuli.isHomologyIso_nerve`: the nerve of an acyclic poset has the homology of
  a point.
-/

open CategoryTheory Simplicial ChainFactorization Opposite MonoidalCategory
open CartesianMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet Finsupp

variable {P : Type u}

/-- The faces of a list that is given by its entries. -/
theorem faces_ofFn (K : Type*) [CommRing K] {n : ℕ} (f : Fin (n + 1) → P) :
    faces K (List.ofFn f) = ∑ i : Fin (n + 1), (-1 : K) ^ (i : ℕ) •
      single (List.ofFn (f ∘ i.succAbove)) 1 := by
  induction n with
  | zero => simp [faces]
  | succ n ih =>
    rw [List.ofFn_succ, faces, Fin.sum_univ_succ]
    have h := ih (f ∘ Fin.succ)
    simp only [Function.comp_def] at h
    rw [h, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp [Function.comp_def]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, listCone_single, Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
      simp [List.ofFn_succ]

variable [PartialOrder P]

/-- The vertices of a nondegenerate simplex. -/
def vertices (s : Σ n : ℕ, (nerve P).nonDegenerate n) : List P := List.ofFn s.2.1.obj

theorem vertices_injective : Function.Injective (vertices (P := P)) := by
  rintro ⟨m, σ, hσ⟩ ⟨n, τ, hτ⟩ h
  obtain rfl : m = n := by
    have := congrArg List.length h
    simpa [vertices] using this
  have h' := List.ofFn_injective h
  obtain rfl : σ = τ := nerve.ext_of_isThin h'
  rfl

theorem exists_vertices {σ : List P} (hσ : σ ≠ []) (h : σ.Pairwise (· < ·)) :
    ∃ s, vertices s = σ := by
  obtain _ | ⟨x, l⟩ := σ
  · exact (hσ rfl).elim
  · have hf : StrictMono (x :: l).get := fun i j hij => List.pairwise_iff_get.1 h i j hij
    exact ⟨⟨l.length, hf.monotone.functor, (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2
      hf⟩, List.ofFn_get _⟩

variable (K : Type u) [CommRing K]

/-- The chains of the nerve as combinations of lists. -/
def toLists : (ofSSet (nerve P)).Chains K 0 →ₗ[K] List P →₀ K :=
  lmapDomain K K vertices ∘ₗ (chainBasis K (nerve P)).repr.toLinearMap

theorem toLists_injective : Function.Injective (toLists (P := P) K) :=
  (mapDomain_injective vertices_injective).comp (chainBasis K (nerve P)).repr.injective

theorem toLists_chain {n : ℕ} {σ : (nerve P) _⦋n⦌} (hσ : σ ∈ (nerve P).nonDegenerate n) :
    toLists K (chain K 0 (X := ofSSet (nerve P)) σ) = single (List.ofFn σ.obj) 1 := by
  have h := chainBasis_apply (K := K) (nerve P) ⟨n, σ, hσ⟩
  rw [toLists, LinearMap.comp_apply, ← h, LinearEquiv.coe_coe, Module.Basis.repr_self,
    lmapDomain_apply, mapDomain_single]
  rfl

/-- The image of the chains: the chains of the poset without the empty simplex. -/
theorem exists_toLists {z : List P →₀ K} (hz : z ∈ chainsOn K Set.univ) :
    ∃ x k, z = toLists K x + single [] k := by
  rw [chainsOn, supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | zero => exact ⟨0, 0, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨x, k, rfl⟩ := h
    obtain ⟨x', k', rfl⟩ := h'
    exact ⟨x + x', k + k', by rw [map_add, single_add]; abel⟩
  | smul c _ _ h =>
    obtain ⟨x, k, rfl⟩ := h
    exact ⟨c • x, c * k, by rw [map_smul, smul_add, smul_single, smul_eq_mul]⟩
  | mem _ h =>
    obtain ⟨σ, ⟨hσ, -⟩, rfl⟩ := h
    by_cases hσ' : σ = []
    · exact ⟨0, 1, by simp [hσ']⟩
    · obtain ⟨s, rfl⟩ := exists_vertices hσ' hσ
      refine ⟨chain K 0 (X := ofSSet (nerve P)) s.2.1, 0, ?_⟩
      rw [toLists_chain K s.2.2, single_zero, add_zero]
      rfl

theorem pairwise_vertices (s : Σ n : ℕ, (nerve P).nonDegenerate n) :
    (vertices s).Pairwise (· < ·) :=
  List.pairwise_ofFn.2 fun _ _ h =>
    (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 s.2.2 h

theorem toLists_mem (x : (ofSSet (nerve P)).Chains K 0) : toLists K x ∈ chainsOn K Set.univ := by
  classical
  refine (mem_supported K _).2 fun σ hσ => ?_
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hσ)
  exact ⟨pairwise_vertices s, fun _ _ => trivial⟩

theorem toLists_nil (x : (ofSSet (nerve P)).Chains K 0) : toLists K x [] = 0 :=
  mapDomain_of_notMem_range _ _ fun ⟨s, hs⟩ => by
    have := congrArg List.length hs
    simp [vertices] at this

/-- The sum of the coefficients of the vertices of a point. -/
def augmentation : (ofSSet (𝟙_ SSet.{u})).Chains K 0 →ₗ[K] K :=
  lift (fun n _ => if n = 0 then 1 else 0)
    (fun n _ => by rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]) fun n σ h => by
    rw [if_neg]
    rintro rfl
    simp at h

/-- The boundary of the lists differs from that of the chains by the sum of the coefficients. -/
theorem listBoundary_toLists (x : (ofSSet (nerve P)).Chains K 0) :
    listBoundary K (toLists K x) = toLists K (boundary K 0 _ x) +
      single [] (augmentation K ((homOfSSet (toUnit (nerve P))).mapChains K 0 x)) := by
  refine LinearMap.congr_fun (f := listBoundary K ∘ₗ toLists K)
    (g := toLists K ∘ₗ boundary K 0 _ + lsingle [] ∘ₗ augmentation K ∘ₗ
      (homOfSSet (toUnit (nerve P))).mapChains K 0) ((chainBasis K (nerve P)).ext fun s => ?_) x
  obtain ⟨n, σ, hσ⟩ := s
  rw [chainBasis_apply]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, lsingle_apply]
  rw [toLists_chain K hσ, listBoundary_single, faces_ofFn, boundary_chain, Hom.mapChains_chain,
    augmentation, lift_chain]
  cases n with
  | zero => simp [faceSum]
  | succ n =>
    rw [if_neg (Nat.succ_ne_zero n), single_zero, add_zero, faceSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (nerve P).δ i σ ∈ (nerve P).nonDegenerate n :=
      (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2
        (((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 hσ).comp
          (Fin.strictMono_succAbove i))
    rw [map_smul, toLists_chain K hi]
    rfl

/-- **The nerve of an acyclic poset has the homology of a point.** -/
theorem isHomologyIso_nerve [Nonempty P] (hP : IsAcyclicSet K (Set.univ : Set P)) :
    IsHomologyIso (boundary K 0 (ofSSet (nerve P))) (boundary K 0 (ofSSet (𝟙_ SSet.{u})))
      ((homOfSSet (toUnit (nerve P))).mapChains K 0) := by
  have hpt : boundary K 0 (ofSSet (𝟙_ SSet.{u})) = 0 := chains_ext fun {n} σ => by
    cases n with
    | zero => exact boundary_chain σ
    | succ n =>
      rw [chain_degenerate, map_zero, map_zero]
      exact SSet.σ_mem_degenerate (𝟙_ SSet.{u}) 0 ((𝟙_ SSet.{u}).δ 0 σ)
  refine ⟨LinearMap.ext fun x => ((homOfSSet (toUnit (nerve P))).boundary_mapChains x).symm,
    fun x hx ⟨y, hy⟩ => ?_, fun z hz => ?_⟩
  · rw [hpt, LinearMap.zero_apply] at hy
    have h := listBoundary_toLists K x
    rw [hx, map_zero, ← hy, map_zero, single_zero, add_zero] at h
    obtain ⟨w, hw, hw'⟩ := hP _ (toLists_mem K x) h
    obtain ⟨w, k, rfl⟩ := exists_toLists K hw
    refine ⟨w, toLists_injective K ?_⟩
    have hk : listBoundary K (single ([] : List P) k) = 0 := by
      rw [← mul_one k, ← smul_eq_mul, ← smul_single, map_smul, listBoundary_single, faces,
        smul_zero]
    rw [map_add, listBoundary_toLists, hk, add_zero] at hw'
    have h0 := DFunLike.congr_fun hw' []
    rw [Finsupp.add_apply, toLists_nil, toLists_nil, zero_add, single_eq_same] at h0
    rw [← hw', h0, single_zero, add_zero]
  · obtain ⟨p⟩ := ‹Nonempty P›
    let c : 𝟙_ SSet.{u} ⟶ nerve P := SSet.const (ComposableArrows.mk₀ p)
    refine ⟨(homOfSSet c).mapChains K 0 z, ?_, 0, ?_⟩
    · rw [(homOfSSet c).boundary_mapChains, hz, map_zero]
    · rw [map_zero, ← mapChains_comp, toUnit_unique (c ≫ toUnit (nerve P)) (𝟙 _)]
      exact (sub_eq_zero.2 (Hom.mapChains_refl z).symm).symm

end StatementNotions.OpenModuli

end
