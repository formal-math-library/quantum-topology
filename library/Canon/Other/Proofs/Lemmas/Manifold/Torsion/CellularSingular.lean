import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Represents
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.RealCellularChains
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.SemilocallySimplyConnected

/-!
# Cellular and singular homology of a finite CW complex

Sending a class of the real cellular complex to the singular class that corresponds to it is a
linear isomorphism in every degree.
-/

noncomputable section

namespace Canon

open AlgebraicTopology CategoryTheory Set Topology

open SingularChainsOver (repr simplexChain_mem)

variable {X : Type} [TopologicalSpace X]

theorem chainsSupportedIn_mono {R : Type} [CommRing R] {n : ℕ} {A B : Set X} (h : A ⊆ B) :
    chainsSupportedIn R n A ≤ chainsSupportedIn R n B :=
  Submodule.span_mono (image_mono fun _ hσ ↦ hσ.trans h)

theorem chainsSupportedIn_univ {R : Type} [CommRing R] {n : ℕ} :
    chainsSupportedIn R n (univ : Set X) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun c ↦ ?_
  rw [← (repr R X n).symm_apply_apply c]
  induction repr R X n c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add]; exact add_mem hf hg
  | single σ r =>
    rw [SingularChainsOver.repr_symm_single]
    exact Submodule.smul_mem _ _ (simplexChain_mem (subset_univ _))

variable [T2Space X] [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)]

/-- A real chain with boundary in the cells of dimension less than `k` is homologous to one
there, up to chains of the skeleta above, once `k` exceeds its degree. -/
theorem exists_sub_d_mem_of_le {n k m : ℕ} (hnk : n < k) (hkm : k ≤ m)
    {z : (singularChainsOver ℝ X).X n}
    (hz : z ∈ chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (m : ℕ) : Set X))
    (hd : ((singularChainsOver ℝ X).d n (n - 1)).hom z ∈
      chainsSupportedIn ℝ (n - 1) (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X)) :
    ∃ w, z - ((singularChainsOver ℝ X).d (n + 1) n).hom w ∈
      chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (k : ℕ) : Set X) := by
  induction m, hkm using Nat.le_induction generalizing z with
  | base => exact ⟨0, by rw [map_zero, sub_zero]; exact hz⟩
  | succ m hkm ih =>
    obtain ⟨w, -, hw⟩ := exists_sub_d_mem_skeletonLT (hnk.trans_le hkm) hz
      (chainsSupportedIn_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 hkm)) hd)
    obtain ⟨w', hw'⟩ := ih hw (by
      rw [map_sub, show ((singularChainsOver ℝ X).d n (n - 1)).hom
        (((singularChainsOver ℝ X).d (n + 1) n).hom w) = 0 from
        ConcreteCategory.congr_hom ((singularChainsOver ℝ X).d_comp_d (n + 1) n (n - 1)) w,
        sub_zero]
      exact hd)
    exact ⟨w + w', by rwa [map_add, ← sub_sub]⟩

namespace CellularChainComplex

variable {x : X} {P : MaximalAbelianCover X x} (K : CellularChainComplex P) {n : ℕ}

omit [RelCWComplex.Finite (univ : Set X)] in
theorem orientation_mul_self (j : Fin (K.complex.rank n)) :
    ((K.orientation n j : ℤ) : ℝ) * ((K.orientation n j : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

omit [RelCWComplex.Finite (univ : Set X)] in
theorem realChain_sub (v v' : Fin (K.complex.rank n) → ℝ) :
    K.realChain n (v - v') = K.realChain n v - K.realChain n v' := by
  simp [realChain, sub_mul, sub_smul, Finset.sum_sub_distrib]

omit [RelCWComplex.Finite (univ : Set X)] in
theorem realChain_mem (v : Fin (K.complex.rank n) → ℝ) :
    K.realChain n v ∈
      chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X) :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (simplexChain_mem
    (σ := (cellMap n (K.order n j)).comp (simplexToCube n))
    (by rintro _ ⟨t, rfl⟩; exact range_cellMap_subset _ ⟨_, rfl⟩))

/-- A real relative cycle of the `n`-skeleton is a cellular chain up to boundaries. -/
theorem exists_sub_realChain_mem {z : (singularChainsOver ℝ X).X n}
    (hz : z ∈ chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X))
    (hd : ((singularChainsOver ℝ X).d n (n - 1)).hom z ∈
      chainsSupportedIn ℝ (n - 1) (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) :
    ∃ v, ∃ w ∈ chainsSupportedIn ℝ (n + 1)
        (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X),
      z - K.realChain n v - ((singularChainsOver ℝ X).d (n + 1) n).hom w ∈
        chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X) := by
  let := Fintype.ofEquiv _ (K.order n)
  obtain ⟨v, w, hw, h⟩ := exists_sub_sum_realCells_mem hz hd
  refine ⟨fun j ↦ v (K.order n j) * ((K.orientation n j : ℤ) : ℝ), w, hw, ?_⟩
  convert h using 4
  simp only [realChain, mul_assoc, orientation_mul_self, mul_one]
  exact (K.order n).sum_comp fun a ↦ v a • simplexChain ℝ ((cellMap n a).comp (simplexToCube n))

/-- A cellular chain that is a boundary relative to the lower cells vanishes. -/
theorem eq_zero_of_realChain_mem {v : Fin (K.complex.rank n) → ℝ}
    {w : (singularChainsOver ℝ X).X (n + 1)}
    (hw : w ∈ chainsSupportedIn ℝ (n + 1)
      (RelCWComplex.skeletonLT (univ : Set X) (n + 1 : ℕ) : Set X))
    (h : K.realChain n v - ((singularChainsOver ℝ X).d (n + 1) n).hom w ∈
      chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) : v = 0 := by
  let := Fintype.ofEquiv _ (K.order n)
  have key := eq_zero_of_sum_realCells_mem (fun a ↦ v ((K.order n).symm a) *
    ((K.orientation n ((K.order n).symm a) : ℤ) : ℝ)) hw (by
    convert h using 3
    rw [realChain, ← (K.order n).sum_comp]
    simp only [Equiv.symm_apply_apply])
  funext j
  have hj := congrFun key (K.order n j)
  simp only [Equiv.symm_apply_apply, Pi.zero_apply, mul_eq_zero, Int.cast_eq_zero,
    Units.ne_zero, or_false] at hj
  exact hj

variable {K}

theorem Represents.mem_cycles {v : K.realComplex.Chains n}
    {z : (singularChainsOver ℝ X).X n} {w : (singularChainsOver ℝ X).X (n + 1)}
    (hd : ((singularChainsOver ℝ X).d n (n - 1)).hom z = 0)
    (h : z - K.realChain n v - ((singularChainsOver ℝ X).d (n + 1) n).hom w ∈
      chainsSupportedIn ℝ n (RelCWComplex.skeletonLT (univ : Set X) (n : ℕ) : Set X)) :
    v ∈ K.realComplex.cycles n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ m =>
    obtain ⟨w', hw', h'⟩ := K.exists_d_realChain_sub_mem (i := m) v
    refine K.eq_zero_of_realChain_mem (v := K.realComplex.d m v)
      (sub_mem (neg_mem hw') h) ?_
    have hzero : ((singularChainsOver ℝ X).d (m + 1) m).hom
        (((singularChainsOver ℝ X).d (m + 1 + 1) (m + 1)).hom w) = 0 :=
      ConcreteCategory.congr_hom ((singularChainsOver ℝ X).d_comp_d (m + 1 + 1) (m + 1) m) w
    convert neg_mem h' using 1
    rw [map_sub, map_sub, map_sub, map_neg,
      show ((singularChainsOver ℝ X).d (m + 1) m).hom z = 0 from hd, hzero]
    abel

variable (K)

/-- Every cellular cycle corresponds to a singular class. -/
theorem exists_represents {v : K.realComplex.Chains n} (hv : v ∈ K.realComplex.cycles n) :
    ∃ c, K.Represents n v c := by
  cases n with
  | zero =>
    obtain ⟨z, hz⟩ := ChainHomology.exists_iCycles_eq (singularChainsOver ℝ X) 0
      (c := K.realChain 0 v) (by rw [(singularChainsOver ℝ X).shape _ _ (by simp)]; rfl)
    refine ⟨_, z, rfl, hz ▸ K.realChain_mem v, 0,
      zero_mem _, ?_⟩
    rw [hz, map_zero, sub_zero, sub_self]
    exact zero_mem _
  | succ m =>
    obtain ⟨w, hw, h⟩ := K.exists_d_realChain_sub_mem (i := m) v
    have h0 : K.realChain m (K.realComplex.d m v) = 0 :=
      (congrArg (K.realChain m) (show K.realComplex.d m v = (fun _ ↦ 0) from hv)).trans
        (by simp [realChain])
    rw [h0, sub_zero, ← map_sub] at h
    obtain ⟨u, hu, hdu⟩ := exists_d_eq_of_mem_skeletonLT le_rfl h
      (ConcreteCategory.congr_hom ((singularChainsOver ℝ X).d_comp_d (m + 1) m (m - 1)) _)
    have hu' : u ∈ chainsSupportedIn ℝ (m + 1)
        (RelCWComplex.skeletonLT (univ : Set X) (m + 1 : ℕ) : Set X) :=
      chainsSupportedIn_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 m.le_succ)) hu
    obtain ⟨z, hz⟩ := ChainHomology.exists_iCycles_eq (singularChainsOver ℝ X) (m + 1)
      (c := K.realChain (m + 1) v - w - u) (by
        rw [map_sub]
        exact sub_eq_zero.2 hdu.symm)
    refine ⟨_, z, rfl, ?_, 0, zero_mem _, ?_⟩
    · rw [hz]
      refine sub_mem (sub_mem (K.realChain_mem v) ?_) ?_
      all_goals
        refine chainsSupportedIn_mono (RelCWComplex.skeletonLT_mono
          (Nat.cast_le.2 (m + 1).le_succ)) ?_
      exacts [hw, hu']
    · rw [hz, map_zero, sub_zero]
      convert neg_mem (add_mem hw hu') using 1
      abel

/-- Every singular class corresponds to a cellular cycle. -/
theorem exists_cycle_represents
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)) :
    ∃ v : K.realComplex.cycles n, K.Represents n (v : K.realComplex.Chains n) c := by
  obtain ⟨z, rfl⟩ := ChainHomology.homologyπ_surjective (singularChainsOver ℝ X) n c
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_univ X
  have hz := ChainHomology.d_iCycles (singularChainsOver ℝ X) n z (n - 1)
  obtain ⟨u, hu⟩ := exists_sub_d_mem_of_le (Nat.lt_succ_self n) (Nat.le_add_left (n + 1) N)
    (z := ((singularChainsOver ℝ X).iCycles n).hom z)
    (chainsSupportedIn_mono (hN.symm.subset.trans (RelCWComplex.skeletonLT_mono
      (Nat.cast_le.2 (Nat.le_add_right N (n + 1))))) (by rw [chainsSupportedIn_univ]; trivial))
    (by rw [hz]; exact zero_mem _)
  obtain ⟨z', hz'⟩ := ChainHomology.exists_iCycles_eq (singularChainsOver ℝ X) n
    (c := ((singularChainsOver ℝ X).iCycles n).hom z -
      ((singularChainsOver ℝ X).d (n + 1) n).hom u) (by
      rw [map_sub, hz, zero_sub, neg_eq_zero]
      exact ConcreteCategory.congr_hom ((singularChainsOver ℝ X).d_comp_d (n + 1) n (n - 1)) u)
  obtain ⟨v, w, hw, h⟩ := K.exists_sub_realChain_mem hu
    (by rw [← hz', ChainHomology.d_iCycles]; exact zero_mem _)
  refine ⟨⟨v, Represents.mem_cycles (z := ((singularChainsOver ℝ X).iCycles n).hom z -
      ((singularChainsOver ℝ X).d (n + 1) n).hom u) ?_ h⟩, z', ?_, hz' ▸ hu, w, hw, hz' ▸ h⟩
  · rw [← hz']
    exact ChainHomology.d_iCycles _ _ _ _
  · rw [← sub_eq_zero, ← map_sub, ChainHomology.homologyπ_eq_zero_iff]
    exact ⟨-u, by rw [map_neg, map_sub, hz']; abel⟩

/-- A cellular cycle that corresponds to zero is a boundary. -/
theorem Represents.mem_boundaries {v : K.realComplex.Chains n} (h : K.Represents n v 0) :
    v ∈ K.realComplex.boundaries n := by
  obtain ⟨z, hz0, hz, w, hw, h⟩ := h
  obtain ⟨y, hy⟩ := (ChainHomology.homologyπ_eq_zero_iff _ n z).1 hz0
  obtain ⟨N, hN⟩ := exists_skeletonLT_eq_univ X
  obtain ⟨u, hu⟩ := exists_sub_d_mem_of_le (n := n + 1) (Nat.lt_succ_self (n + 1))
    (Nat.le_add_left (n + 1 + 1) N) (z := y)
    (chainsSupportedIn_mono (hN.symm.subset.trans (RelCWComplex.skeletonLT_mono
      (Nat.cast_le.2 (Nat.le_add_right N (n + 1 + 1))))) (by rw [chainsSupportedIn_univ]; trivial))
    (chainsSupportedIn_mono (RelCWComplex.skeletonLT_mono (Nat.cast_le.2 (n + 1).le_succ))
      (show ((singularChainsOver ℝ X).d (n + 1) n).hom y ∈ _ from hy ▸ hz))
  have hy' : ((singularChainsOver ℝ X).d (n + 1) n).hom
      (y - ((singularChainsOver ℝ X).d (n + 1 + 1) (n + 1)).hom u) =
        ((singularChainsOver ℝ X).iCycles n).hom z := by
    rw [map_sub, hy, show ((singularChainsOver ℝ X).d (n + 1) n).hom
      (((singularChainsOver ℝ X).d (n + 1 + 1) (n + 1)).hom u) = 0 from
      ConcreteCategory.congr_hom ((singularChainsOver ℝ X).d_comp_d (n + 1 + 1) (n + 1) n) u,
      sub_zero]
  obtain ⟨b, w', hw', hb⟩ := K.exists_sub_realChain_mem (n := n + 1) hu
    (show ((singularChainsOver ℝ X).d (n + 1) n).hom _ ∈ _ from hy'.symm ▸ hz)
  obtain ⟨w'', hw'', hd⟩ := K.exists_d_realChain_sub_mem b
  refine ⟨b, ?_⟩
  have hzero : ((singularChainsOver ℝ X).d (n + 1) n).hom
      (((singularChainsOver ℝ X).d (n + 1 + 1) (n + 1)).hom w') = 0 :=
    ConcreteCategory.congr_hom ((singularChainsOver ℝ X).d_comp_d (n + 1 + 1) (n + 1) n) w'
  have hr := hb
  set r := y - ((singularChainsOver ℝ X).d (n + 1 + 1) (n + 1)).hom u - K.realChain (n + 1) b -
    ((singularChainsOver ℝ X).d (n + 1 + 1) (n + 1)).hom w' with hrdef
  refine sub_eq_zero.1 (K.eq_zero_of_realChain_mem (v := K.realComplex.d n b - v)
    (w := w - w'' - r) (sub_mem (sub_mem hw hw'') hr) ?_)
  have hdr : ((singularChainsOver ℝ X).d (n + 1) n).hom r =
      ((singularChainsOver ℝ X).iCycles n).hom z -
        ((singularChainsOver ℝ X).d (n + 1) n).hom (K.realChain (n + 1) b) := by
    rw [hrdef, map_sub, map_sub, hzero, sub_zero, hy']
  convert sub_mem h hd using 1
  rw [show K.realChain n (K.realComplex.d n b - v) = _ from K.realChain_sub (K.realComplex.d n b) v,
    map_sub, map_sub, hdr]
  abel

/-- Cellular and singular real homology agree, by the correspondence of classes. -/
theorem exists_homologyEquiv (n : ℕ) :
    ∃ f : K.realComplex.Homology n ≃ₗ[ℝ]
        (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)),
      ∀ z : K.realComplex.cycles n,
        K.Represents n (z : K.realComplex.Chains n) (f (K.realComplex.homologyMk n z)) := by
  choose c hc using fun z : K.realComplex.cycles n ↦ K.exists_represents z.2
  let g : K.realComplex.cycles n →ₗ[ℝ]
      (((singularHomologyFunctor (ModuleCat.{0} ℝ) n).obj (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)) :=
    { toFun := c
      map_add' := fun z z' ↦ Represents.eq_of_homologyMk_eq rfl (hc (z + z')) ((hc z).add (hc z'))
      map_smul' := fun r z ↦ Represents.eq_of_homologyMk_eq rfl (hc (r • z)) ((hc z).smul r) }
  have hg : (K.realComplex.boundaries n).comap (K.realComplex.cycles n).subtype ≤
      LinearMap.ker g := by
    rintro z ⟨u, hu⟩
    exact Represents.eq_zero_of_boundary (u := u)
      ((congrArg (K.Represents n · (c z)) hu).mpr (hc z))
  refine ⟨LinearEquiv.ofBijective (Submodule.liftQ _ g hg) ⟨?_, fun b ↦ ?_⟩, hc⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
    intro z hz
    exact Represents.mem_boundaries K (LinearMap.mem_ker.1 hz ▸ hc z)
  · obtain ⟨z, hz⟩ := K.exists_cycle_represents b
    exact ⟨K.realComplex.homologyMk n z, Represents.eq_of_homologyMk_eq rfl (hc z) hz⟩

end CellularChainComplex

end Canon

end
