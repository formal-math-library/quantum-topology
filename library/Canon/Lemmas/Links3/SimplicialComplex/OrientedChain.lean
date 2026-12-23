/-
Oriented simplicial chains: elementary chains, the boundary and the chains of ordered simplices.
-/
import Canon.Lemmas.SimplicialComplex.ChainReorder
import Canon.Published3.SimplicialComplex.OrientedChain
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Oriented simplicial chains

* `Published3.simplexChain v`: the chain of the oriented simplex `[v₀, …, v_p]`.
* `Published3.orientedBoundary_simplexChain`: its boundary is the alternating sum of its faces.
* `Published3.orientedBoundary_mem`, `Published3.orientedBoundary_comp`: the boundary of a chain of
  `K` is a chain of `K`, and has boundary zero.
* `Published3.bijective_orientedChainsToFinsupp`: for a complex with totally ordered vertices, a
  chain is determined by its coefficients at the increasing orderings, which may be chosen freely.
* `Published3.simplicialBoundaryMap_orientedChainsToFinsupp`: this bijection respects the boundary
  maps.
-/

open Equiv

namespace Published3

variable {V : Type*}

/-- The chain `[v₀, …, v_p]` of the oriented simplex with the vertices `v₀, …, v_p`: the sum of the
orderings `v ∘ π`, with the sign of `π` as coefficient. -/
noncomputable def simplexChain {p : ℕ} (v : Fin (p + 1) → V) : (Fin (p + 1) → V) →₀ ℤ :=
  ∑ π : Perm (Fin (p + 1)), Finsupp.single (v ∘ π) (Perm.sign π : ℤ)

/-- The coefficient of `[v₀, …, v_p]`, for distinct vertices, at the ordering `v ∘ π` is the sign of
`π`. -/
theorem simplexChain_comp {p : ℕ} {v : Fin (p + 1) → V} (hv : Function.Injective v)
    (π : Perm (Fin (p + 1))) : simplexChain v (v ∘ π) = Perm.sign π := by
  classical
  rw [simplexChain, Finsupp.finsetSum_apply, Finset.sum_eq_single π]
  · exact Finsupp.single_eq_same
  · intro ρ _ h
    exact Finsupp.single_eq_of_ne fun h' => h (Equiv.ext fun i => hv (congrFun h'.symm i))
  · exact fun h => absurd (Finset.mem_univ π) h

/-- The coefficient of `[v₀, …, v_p]` at a sequence that is not an ordering of its vertices is
zero. -/
theorem simplexChain_eq_zero {p : ℕ} {v w : Fin (p + 1) → V}
    (h : ∀ π : Perm (Fin (p + 1)), v ∘ π ≠ w) : simplexChain v w = 0 := by
  rw [simplexChain, Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun π _ => Finsupp.single_eq_of_ne (h π).symm

/-- The boundary of a chain of positive dimension forgets the first vertex. -/
theorem orientedBoundary_succ (p : ℕ) :
    (orientedBoundary (p + 1) : ((Fin (p + 2) → V) →₀ ℤ) →ₗ[ℤ] _) =
      Finsupp.lmapDomain ℤ ℤ Fin.tail :=
  if_neg (Nat.succ_ne_zero p)

/-- The coefficient of the boundary of `c` at `w` is the sum of the coefficients of `c` at the
sequences with the tail `w`. -/
theorem orientedBoundary_apply [DecidableEq V] {p : ℕ} (c : (Fin (p + 2) → V) →₀ ℤ)
    (w : Fin (p + 1) → V) :
    orientedBoundary (p + 1) c w = ∑ v ∈ c.support with Fin.tail v = w, c v := by
  rw [orientedBoundary_succ, Finsupp.lmapDomain_apply, Finsupp.mapDomain, Finsupp.sum,
    Finsupp.finsetSum_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => Finsupp.single_apply

/-- The permutations of `Fin (p + 2)` correspond to the pairs of an index `i` and a permutation of
`Fin (p + 1)`: the pair gives the permutation that sends `0` to `i` and is the given one on the
remaining indices, taken in their order. -/
theorem bijective_cycleRange_symm_mul (p : ℕ) :
    Function.Bijective fun x : Fin (p + 2) × Perm (Fin (p + 1)) =>
      x.1.cycleRange.symm * Perm.decomposeFin.symm (0, x.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun x y h => ?_, Fintype.card_congr Perm.decomposeFin.symm⟩
  have h0 : x.1 = y.1 := by
    have := congrArg (fun f : Perm (Fin (p + 2)) => f 0) h
    simpa [Perm.mul_apply, Fin.cycleRange_symm_zero] using this
  refine Prod.ext h0 ?_
  have h' : Perm.decomposeFin.symm ((0 : Fin (p + 2)), x.2) = Perm.decomposeFin.symm (0, y.2) := by
    have h'' : x.1.cycleRange.symm * Perm.decomposeFin.symm (0, x.2) =
      y.1.cycleRange.symm * Perm.decomposeFin.symm (0, y.2) := h
    rw [h0] at h''
    exact mul_left_cancel h''
  exact (Prod.ext_iff.1 (Perm.decomposeFin.symm.injective h')).2

/-- The boundary of an oriented simplex is the alternating sum of its faces:
`∂[v₀, …, v_{p+1}] = ∑ i, (-1) ^ i • [v₀, …, v̂ᵢ, …, v_{p+1}]`. -/
theorem orientedBoundary_simplexChain {p : ℕ} (v : Fin (p + 2) → V) :
    orientedBoundary (p + 1) (simplexChain v) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • simplexChain (v ∘ i.succAbove) := by
  rw [orientedBoundary_succ, simplexChain, map_sum]
  rw [← (Equiv.ofBijective _ (bijective_cycleRange_symm_mul p)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simplexChain, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.smul_single]
  have hs : (Perm.sign (Equiv.ofBijective _ (bijective_cycleRange_symm_mul p) (i, π)) : ℤ) =
      (-1) ^ (i : ℕ) • (Perm.sign π : ℤ) := by
    rw [Equiv.ofBijective_apply, Perm.sign_mul, Perm.sign_symm, Fin.sign_cycleRange,
      Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
    push_cast
    rfl
  rw [hs]
  congr 1
  funext j
  simp only [Fin.tail, Function.comp_apply, Equiv.ofBijective_apply, Perm.mul_apply]
  rw [Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply, Fin.cycleRange_symm_succ]

variable [DecidableEq V] {K : PreAbstractSimplicialComplex V} {p : ℕ}

/-- A reordering of an ordering of a simplex is an ordering of the simplex. -/
theorem isSimplexOrdering_comp {v : Fin (p + 1) → V} (π : Perm (Fin (p + 1))) :
    IsSimplexOrdering K (v ∘ π) ↔ IsSimplexOrdering K v := by
  rw [IsSimplexOrdering, IsSimplexOrdering, π.injective_comp, ← Finset.image_image,
    Finset.image_univ_equiv]

/-- The chain of an oriented simplex of `K` is a chain of `K`. -/
theorem simplexChain_mem {v : Fin (p + 1) → V} (hv : IsSimplexOrdering K v) :
    simplexChain v ∈ orientedChains K p := by
  refine ⟨fun w hw => ?_, fun w π => ?_⟩
  · by_contra h
    exact hw (simplexChain_eq_zero fun π hπ => h (hπ ▸ (isSimplexOrdering_comp π).2 hv))
  · by_cases h : ∃ ρ : Perm (Fin (p + 1)), v ∘ ρ = w
    · obtain ⟨ρ, rfl⟩ := h
      rw [Function.comp_assoc, ← Perm.coe_mul, simplexChain_comp hv.1, simplexChain_comp hv.1,
        Perm.sign_mul, mul_comm]
      push_cast
      rfl
    · rw [simplexChain_eq_zero fun ρ hρ => h ⟨ρ, hρ⟩, mul_zero]
      refine simplexChain_eq_zero fun ρ hρ => h ⟨ρ * π⁻¹, ?_⟩
      rw [Perm.coe_mul, ← Function.comp_assoc, hρ, Function.comp_assoc, ← Perm.coe_mul,
        mul_inv_cancel, Perm.coe_one, Function.comp_id]

/-- A permutation of the entries multiplies a chain by its sign. -/
theorem mapDomain_arrowCongr {c : (Fin (p + 1) → V) →₀ ℤ} (hc : c ∈ orientedChains K p)
    (π : Perm (Fin (p + 1))) :
    Finsupp.mapDomain (π.arrowCongr (Equiv.refl V)) c = (Perm.sign π : ℤ) • c := by
  ext w
  rw [Finsupp.mapDomain_equiv_apply, Finsupp.smul_apply, smul_eq_mul, ← hc.2 w π]
  rfl

/-- The boundary of a chain of `K` is a chain of `K`. -/
theorem orientedBoundary_mem {c : (Fin (p + 2) → V) →₀ ℤ} (hc : c ∈ orientedChains K (p + 1)) :
    orientedBoundary (p + 1) c ∈ orientedChains K p := by
  rw [orientedBoundary_succ, Finsupp.lmapDomain_apply]
  refine ⟨fun w hw => ?_, fun w π => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1
      (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hw))
    have h := hc.1 v (Finsupp.mem_support_iff.1 hv)
    refine ⟨h.1.comp (Fin.succ_injective _), (K.isRelLowerSet_faces h.2).2 ?_
      (Finset.univ_nonempty.image _)⟩
    exact Finset.image_subset_iff.2 fun i _ => Finset.mem_image_of_mem v (Finset.mem_univ i.succ)
  · set π' : Perm (Fin (p + 2)) := Perm.decomposeFin.symm (0, π)
    have hs : Perm.sign π' = Perm.sign π := by
      rw [Perm.decomposeFin.symm_sign, if_pos rfl, one_mul]
    have h1 : Finsupp.mapDomain Fin.tail c (w ∘ π) =
        Finsupp.mapDomain (π.arrowCongr (Equiv.refl V)) (Finsupp.mapDomain Fin.tail c) w := by
      rw [Finsupp.mapDomain_equiv_apply]
      rfl
    have h2 : (π.arrowCongr (Equiv.refl V)) ∘ (Fin.tail : (Fin (p + 2) → V) → Fin (p + 1) → V) =
        Fin.tail ∘ π'.arrowCongr (Equiv.refl V) := by
      funext v i
      have h3 : π'.symm i.succ = (π.symm i).succ := by
        rw [Equiv.symm_apply_eq, Perm.decomposeFin_symm_apply_succ, swap_self, Equiv.refl_apply,
          Equiv.apply_symm_apply]
      exact congrArg v h3.symm
    rw [h1, ← Finsupp.mapDomain_comp, h2, Finsupp.mapDomain_comp, mapDomain_arrowCongr hc, hs,
      Finsupp.mapDomain_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The boundary of a boundary is zero. -/
theorem orientedBoundary_comp {c : (Fin (p + 2) → V) →₀ ℤ} (hc : c ∈ orientedChains K (p + 1)) :
    orientedBoundary p (orientedBoundary (p + 1) c) = 0 := by
  obtain _ | p := p
  · rfl
  · rw [orientedBoundary_succ, orientedBoundary_succ, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, ← Finsupp.mapDomain_comp]
    have h := mapDomain_arrowCongr hc (swap 0 1)
    rw [Perm.sign_swap Fin.zero_ne_one, Units.val_neg, Units.val_one, neg_one_zsmul] at h
    have h1 : ((Fin.tail : (Fin (p + 2) → V) → Fin (p + 1) → V) ∘ Fin.tail) ∘
        (swap (0 : Fin (p + 3)) 1).arrowCongr (Equiv.refl V) = Fin.tail ∘ Fin.tail := by
      funext v i
      exact congrArg v (swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))
    have h2 := congrArg (Finsupp.mapDomain (Fin.tail ∘ Fin.tail)) h
    rw [← Finsupp.mapDomain_comp, h1] at h2
    have h3 : Finsupp.mapDomain ((Fin.tail : (Fin (p + 2) → V) → Fin (p + 1) → V) ∘ Fin.tail) (-c) =
        -Finsupp.mapDomain (Fin.tail ∘ Fin.tail) c :=
      map_neg (Finsupp.lmapDomain ℤ ℤ _) c
    rw [h3] at h2
    exact self_eq_neg.1 h2

section Ordered

open AbstractSimplicialComplex

variable {W : Type*} [LinearOrder W] (A : AbstractSimplicialComplex W) (q : ℕ)

variable {A q} in
/-- The increasing list of the vertices of a simplex is an ordering of the simplex. -/
theorem isSimplexOrdering_vertex (s : A.Simplex q) :
    IsSimplexOrdering A.toPreAbstractSimplicialComplex s.vertex :=
  ⟨s.vertex.injective, (Finset.image_orderEmbOfFin_univ s.vertices s.card_eq).symm ▸ s.mem⟩

variable {A q} in
/-- Every ordering of a simplex is a permutation of the increasing list of its vertices. -/
theorem exists_vertex_comp_eq {v : Fin (q + 1) → W}
    (hv : IsSimplexOrdering A.toPreAbstractSimplicialComplex v) :
    ∃ (s : A.Simplex q) (π : Perm (Fin (q + 1))), s.vertex ∘ π = v := by
  have hcard : (Finset.univ.image v).card = q + 1 := by
    rw [Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin]
  refine ⟨⟨Finset.univ.image v, hv.2, hcard⟩, (Tuple.sort v)⁻¹, ?_⟩
  have h := Finset.orderEmbOfFin_unique hcard (f := v ∘ Tuple.sort v)
    (fun i => Finset.mem_image_of_mem v (Finset.mem_univ _))
    ((Tuple.monotone_sort v).strictMono_of_injective (hv.1.comp (Tuple.sort v).injective))
  have h' : (v ∘ Tuple.sort v) ∘ ⇑(Tuple.sort v)⁻¹ = v := by
    rw [Function.comp_assoc, ← Perm.coe_mul, mul_inv_cancel, Perm.coe_one, Function.comp_id]
  exact (congrArg (· ∘ ⇑(Tuple.sort v)⁻¹) h.symm).trans h'

variable {A q} in
/-- A simplex is determined by the increasing list of its vertices. -/
theorem vertex_injective :
    Function.Injective fun s : A.Simplex q => (s.vertex : Fin (q + 1) → W) := fun s t h =>
  Simplex.ext (by
    rw [← Finset.image_orderEmbOfFin_univ s.vertices s.card_eq,
      ← Finset.image_orderEmbOfFin_univ t.vertices t.card_eq]
    exact congrArg (Finset.univ.image ·) h)

/-- The coefficients of a chain at the increasing orderings of the simplices. -/
noncomputable def orientedChainsToFinsupp :
    orientedChains A.toPreAbstractSimplicialComplex q →ₗ[ℤ] (A.Simplex q →₀ ℤ) :=
  (Finsupp.lcomapDomain _ vertex_injective).domRestrict _

variable {A q}

/-- The chain of the oriented simplex `s`, in the increasing order of its vertices, is the basis
element of `s`. -/
theorem orientedChainsToFinsupp_simplexChain (s : A.Simplex q) :
    orientedChainsToFinsupp A q
      ⟨simplexChain s.vertex, simplexChain_mem (isSimplexOrdering_vertex s)⟩ =
      Finsupp.single s 1 := by
  ext t
  change simplexChain (s.vertex : Fin (q + 1) → W) t.vertex = _
  by_cases h : s = t
  · subst h
    rw [Finsupp.single_eq_same]
    exact (simplexChain_comp s.vertex.injective 1).trans (by simp)
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
    refine simplexChain_eq_zero fun π hπ => h (Simplex.ext ?_)
    rw [← Finset.image_orderEmbOfFin_univ s.vertices s.card_eq,
      ← Finset.image_orderEmbOfFin_univ t.vertices t.card_eq]
    have := congrArg (Finset.univ.image ·) hπ
    rw [← Finset.image_image, Finset.image_univ_equiv] at this
    exact this

/-- A chain is determined by its coefficients at the increasing orderings, and these may be chosen
freely. -/
theorem bijective_orientedChainsToFinsupp : Function.Bijective (orientedChainsToFinsupp A q) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    rintro ⟨c, hc⟩ h
    refine Subtype.ext (Finsupp.ext fun v => ?_)
    by_contra hv
    obtain ⟨s, π, rfl⟩ := exists_vertex_comp_eq (hc.1 v hv)
    refine hv ?_
    rw [hc.2]
    exact (congrArg _ (DFunLike.congr_fun h s)).trans (mul_zero _)
  · intro f
    induction f using Finsupp.induction_linear with
    | zero => exact ⟨0, map_zero _⟩
    | add f g hf hg =>
      obtain ⟨c, rfl⟩ := hf
      obtain ⟨d, rfl⟩ := hg
      exact ⟨c + d, map_add _ _ _⟩
    | single s r =>
      refine ⟨r • ⟨_, simplexChain_mem (isSimplexOrdering_vertex s)⟩, ?_⟩
      rw [map_smul, orientedChainsToFinsupp_simplexChain, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The boundary of an oriented chain is the boundary of the chain of ordered simplices. -/
theorem simplicialBoundaryMap_orientedChainsToFinsupp
    (c : orientedChains A.toPreAbstractSimplicialComplex (q + 1)) :
    simplicialBoundaryMap A ℤ q (orientedChainsToFinsupp A (q + 1) c) =
      orientedChainsToFinsupp A q ⟨orientedBoundary (q + 1) c, orientedBoundary_mem c.2⟩ := by
  let B : orientedChains A.toPreAbstractSimplicialComplex (q + 1) →ₗ[ℤ]
      orientedChains A.toPreAbstractSimplicialComplex q :=
    (orientedBoundary (q + 1)).restrict fun c hc => orientedBoundary_mem hc
  let e := LinearEquiv.ofBijective _ (bijective_orientedChainsToFinsupp (A := A) (q := q + 1))
  have key : simplicialBoundaryMap A ℤ q ∘ₗ orientedChainsToFinsupp A (q + 1) ∘ₗ
      e.symm.toLinearMap = orientedChainsToFinsupp A q ∘ₗ B ∘ₗ e.symm.toLinearMap := by
    refine Finsupp.lhom_ext' fun s => LinearMap.ext_ring ?_
    have hs : e.symm (Finsupp.single s 1) =
        ⟨_, simplexChain_mem (isSimplexOrdering_vertex s)⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (orientedChainsToFinsupp_simplexChain s).symm
    have hB : B ⟨_, simplexChain_mem (isSimplexOrdering_vertex s)⟩ =
        ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) •
          ⟨_, simplexChain_mem (isSimplexOrdering_vertex (s.deleteVertex i))⟩ := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      refine (orientedBoundary_simplexChain _).trans (Finset.sum_congr rfl fun i _ => ?_)
      have : (s.vertex : Fin (q + 2) → W) ∘ i.succAbove = (s.deleteVertex i).vertex :=
        funext fun j => (s.vertex_deleteVertex_apply i j).symm
      rw [this]
      rfl
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe]
    rw [hs, hB, orientedChainsToFinsupp_simplexChain, map_sum, simplicialBoundaryMap,
      Finsupp.linearCombination_single, one_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, orientedChainsToFinsupp_simplexChain]
  have h := LinearMap.congr_fun key (e c)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply] at h
  exact h

end Ordered

end Published3
