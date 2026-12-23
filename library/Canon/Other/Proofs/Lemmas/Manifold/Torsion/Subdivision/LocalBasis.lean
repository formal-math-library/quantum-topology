import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.LocalComplex
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Bases adapted to one old cell

The new cells in one old cell of dimension `n` have a basis made of the coefficients of the old
cell in degree `n` and of pairs of chains with their incidences. In particular their alternating
number is `(-1) ^ n`.
-/

noncomputable section

open Metric Set Topology Module

namespace Canon

/-- A complex of finitely generated free abelian groups whose homology is free of rank one on a
given class in degree `n` alone has bases of boundaries, that class and lifts of boundaries. -/
theorem exists_completing_families {I : ℕ → Type*} [∀ k, Fintype (I k)]
    (δ : ∀ k, (I (k + 1) → ℤ) →ₗ[ℤ] (I k → ℤ)) (Z : ∀ k, Submodule ℤ (I k → ℤ))
    (hZ0 : Z 0 = ⊤) (hZs : ∀ k, Z (k + 1) = LinearMap.ker (δ k)) {n : ℕ} (γ : I n → ℤ)
    (hne : ∀ k, k ≠ n → Z k = LinearMap.range (δ k)) (htop : LinearMap.range (δ n) = ⊥)
    (hn : Z n = Submodule.span ℤ {γ}) (hγ : ∀ m : ℤ, m • γ = 0 → m = 0) :
    ∃ (r : ℕ → ℕ) (u : ∀ k, Fin (r k) → (I (k + 1) → ℤ)),
      (∀ (k : ℕ) (v : I (k + 1) → ℤ), v ∈ Submodule.span ℤ
        ((range fun j => δ (k + 1) (u (k + 1) j)) ∪ range (u k) ∪
          {w | k + 1 = n ∧ HEq w γ})) ∧
      (∀ v : I 0 → ℤ, v ∈ Submodule.span ℤ
        ((range fun j => δ 0 (u 0 j)) ∪ {w | 0 = n ∧ HEq w γ})) ∧
      (Fintype.card (I 0) = r 0 + if 0 = n then 1 else 0) ∧
      (∀ k, Fintype.card (I (k + 1)) = r (k + 1) + r k + if k + 1 = n then 1 else 0) ∧
      r n = 0 := by
  classical
  let r : ℕ → ℕ := fun k =>
    (Submodule.basisOfPid (Pi.basisFun ℤ (I k)) (LinearMap.range (δ k))).1
  let b : ∀ k, Basis (Fin (r k)) ℤ (LinearMap.range (δ k)) := fun k =>
    (Submodule.basisOfPid (Pi.basisFun ℤ (I k)) (LinearMap.range (δ k))).2
  choose u hu using fun k (j : Fin (r k)) => LinearMap.mem_range.1 (b k j).2
  have hb : ∀ k (v : I k → ℤ), v ∈ LinearMap.range (δ k) →
      v ∈ Submodule.span ℤ (range fun j => δ k (u k j)) := by
    intro k v hv
    have h := Submodule.mem_map_of_mem (f := (LinearMap.range (δ k)).subtype)
      ((b k).mem_span ⟨v, hv⟩)
    rw [Submodule.map_span, ← range_comp] at h
    convert h using 3
    · funext j
      exact hu k j
    · rfl
  have hr : ∀ k, finrank ℤ (LinearMap.range (δ k)) = r k := fun k => by
    rw [Module.finrank_eq_card_basis (b k), Fintype.card_fin]
  have hrankn : finrank ℤ (Z n) = 1 := by
    rw [hn]
    refine (LinearEquiv.finrank_eq ?_).symm.trans (Module.finrank_self ℤ)
    exact LinearEquiv.ofBijective
      ((LinearMap.toSpanSingleton ℤ _ γ).codRestrict _ fun m =>
        Submodule.mem_span_singleton.2 ⟨m, rfl⟩)
      ⟨(injective_iff_map_eq_zero _).2 fun m hm => hγ m (congrArg Subtype.val hm),
        fun ⟨v, hv⟩ => (Submodule.mem_span_singleton.1 hv).imp fun m hm => Subtype.ext hm⟩
  have hrn : r n = 0 := by rw [← hr, htop, finrank_bot]
  have hrankZ : ∀ k, finrank ℤ (Z k) = r k + if k = n then 1 else 0 := fun k => by
    by_cases h : k = n
    · subst h
      rw [hrankn, hrn, if_pos rfl]
    · rw [hne k h, hr, if_neg h, add_zero]
  have hcyc : ∀ k (v : I k → ℤ), v ∈ Z k → v ∈ Submodule.span ℤ
      ((range fun j => δ k (u k j)) ∪ {w | k = n ∧ HEq w γ}) := by
    intro k v hv
    by_cases h : k = n
    · subst h
      rw [hn] at hv
      have hsub : ({γ} : Set (I k → ℤ)) ⊆ {w | k = k ∧ HEq w γ} := fun w hw =>
        ⟨rfl, heq_of_eq (mem_singleton_iff.1 hw)⟩
      exact Submodule.span_mono (subset_union_of_subset_right hsub _) hv
    · rw [hne k h] at hv
      exact Submodule.span_mono subset_union_left (hb k v hv)
  refine ⟨r, u, fun k v => ?_, fun v => hcyc 0 v (hZ0 ▸ trivial), ?_, fun k => ?_, hrn⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb k (δ k v) ⟨v, rfl⟩)
    have hsub : (range fun j => δ (k + 1) (u (k + 1) j)) ∪ {w | k + 1 = n ∧ HEq w γ} ⊆
        (range fun j => δ (k + 1) (u (k + 1) j)) ∪ range (u k) ∪ {w | k + 1 = n ∧ HEq w γ} :=
      union_subset_union_left _ subset_union_left
    have hz : v - ∑ j, c j • u k j ∈ Z (k + 1) := by
      rw [hZs, LinearMap.mem_ker, map_sub, map_sum, sub_eq_zero]
      simp only [map_zsmul]
      exact hc.symm
    have h1 := Submodule.span_mono hsub (hcyc (k + 1) _ hz)
    have h2 : ∑ j, c j • u k j ∈ Submodule.span ℤ
        ((range fun j => δ (k + 1) (u (k + 1) j)) ∪ range (u k) ∪
          {w | k + 1 = n ∧ HEq w γ}) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
    simpa using add_mem h1 h2
  · have := hrankZ 0
    rwa [hZ0, finrank_top, Module.finrank_pi] at this
  · have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (δ k))
    rw [(δ k).quotKerEquivRange.finrank_eq, hr, ← hZs, hrankZ, Module.finrank_pi] at h
    omega

namespace CellularSubdivision

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)]
  (X' : CellularSubdivision X) {n k : ℕ} (a : Cell X n)

/-- The new cells of a dimension carried by a given old cell. -/
abbrev Fibre (k : ℕ) : Type :=
  {b : Cell X'.Space k // X'.carrier ⟨k, b⟩ = ⟨n, a⟩}

/-- The finitely many new cells of a dimension carried by an old cell. -/
instance fibreFintype (k : ℕ) : Fintype (X'.Fibre a k) :=
  have := finite_cell (X := X'.Space) k
  Fintype.ofFinite _

/-- The incidences among the new cells carried by one old cell. -/
def localBoundary (k : ℕ) : (X'.Fibre a (k + 1) → ℤ) →ₗ[ℤ] (X'.Fibre a k → ℤ) :=
  Matrix.mulVecLin (Matrix.of fun c b => cellIncidence b.1 c.1)

/-- Coefficients on the cells carried by an old cell, read on all cells. -/
def extendZero (v : X'.Fibre a k → ℤ) : Cell X'.Space k → ℤ :=
  Function.extend Subtype.val v 0

omit [T2Space X] in
/-- Extended coefficients restrict to the given ones. -/
theorem extendZero_coe (v : X'.Fibre a k → ℤ) (b : X'.Fibre a k) :
    X'.extendZero a v b.1 = v b :=
  Subtype.val_injective.extend_apply _ _ b

/-- Extended coefficients vanish off the cells of the old cell and below. -/
theorem extendZero_eq_zero (v : X'.Fibre a k → ℤ) {b : Cell X'.Space k}
    (hb : b ∉ (X'.carried a).I k) : X'.extendZero a v b = 0 :=
  Function.extend_apply' _ _ _ fun ⟨c, hc⟩ => hb (hc ▸ Or.inr c.2)

/-- The local incidences are those of all cells, read on the cells of the old cell. -/
theorem localBoundary_restrict [Fintype (Cell X'.Space (k + 1))] (v : Cell X'.Space (k + 1) → ℤ)
    (hv : ∀ b, b ∉ (X'.carried a).I (k + 1) → v b = 0) (c : X'.Fibre a k) :
    X'.localBoundary a k (fun b => v b.1) c = (∑ b, v b • cellIncidence b) c.1 := by
  classical
  simp only [localBoundary, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun b => X'.carrier ⟨k + 1, b⟩ = ⟨n, a⟩)
    (Finset.subset_univ _) fun b _ hb => ?_]
  · rw [← Finset.sum_subtype (Finset.univ.filter fun b => X'.carrier ⟨k + 1, b⟩ = ⟨n, a⟩)
      (by simp) fun b => cellIncidence b c.1 * v b]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  · by_cases hA : b ∈ (X'.carried a).I (k + 1)
    · rw [X'.cellIncidence_eq_zero_of_below a
        (X'.mem_below_of_mem_carried a hA (by simpa using hb)) c.2, mul_zero]
    · rw [hv b hA, zero_mul]

/-- The coefficients of the old cell on the cells it carries. -/
def localCoeff : X'.Fibre a n → ℤ :=
  fun b => X'.coeff a b.1

/-- The cycles of the new cells carried by one old cell. -/
def localCycles : ∀ k, Submodule ℤ (X'.Fibre a k → ℤ)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (X'.localBoundary a k)

/-- The coefficients of an old cell form a local cycle. -/
theorem localCoeff_mem : X'.localCoeff a ∈ X'.localCycles a n := by
  cases n with
  | zero => trivial
  | succ n =>
    have := finite_cell (X := X'.Space) (n + 1)
    have := Fintype.ofFinite (Cell X'.Space (n + 1))
    refine LinearMap.mem_ker.2 (funext fun c => ?_)
    refine (X'.localBoundary_restrict a (X'.coeff a) (fun b hb => X'.coeff_eq_zero a hb) c).trans ?_
    obtain ⟨q, hq, w, hw, hr⟩ := exists_cellCongr_subcomplex (n := n) (X'.below (n + 1))
      (mem_chainsWithin_skeletonLT _ (X'.d_oldCellChain_mem a)
        (chainsWithin_mono X'.below_subset (X'.d_oldCellChain_mem a)))
      (show (singularChainComplex X'.Space).d n (n - 1) _ ∈ _ by
        cases n with
        | zero => simp
        | succ n =>
          show singularBoundary _ n (singularBoundary _ (n + 1) _) ∈ _
          rw [singularBoundary_boundary]
          exact zero_mem _)
    have h : CellCongr (singularBoundary X'.Space n (X'.oldCellChain a)) (cellSum q) :=
      ⟨w, chainsWithin_skeletonLT_le _ _ hw, chainsWithin_skeletonLT_le _ _ hr⟩
    rw [(((X'.cellCongr_coeff a).boundary.trans (cellCongr_boundary_cellSum _)).symm.trans h).eq]
    refine hq _ fun hc => ?_
    have := X'.mem_below_iff.1 hc
    rw [c.2] at this
    exact lt_irrefl _ this

/-- Local incidences of local incidences vanish. -/
theorem localBoundary_mem_localCycles (v : X'.Fibre a (k + 1) → ℤ) :
    X'.localBoundary a k v ∈ X'.localCycles a k := by
  cases k with
  | zero => trivial
  | succ k =>
    have := finite_cell (X := X'.Space) (k + 1)
    have := Fintype.ofFinite (Cell X'.Space (k + 1))
    have := finite_cell (X := X'.Space) (k + 1 + 1)
    have := Fintype.ofFinite (Cell X'.Space (k + 1 + 1))
    set v' := X'.extendZero a v
    set w := ∑ b, v' b • cellIncidence b
    have hv : X'.localBoundary a (k + 1) v = fun b => w b.1 := funext fun b => by
      refine Eq.trans ?_ (X'.localBoundary_restrict a v'
        (fun b hb => X'.extendZero_eq_zero a v hb) b)
      simp only [v', extendZero_coe]
    have hw : ∀ b, b ∉ (X'.carried a).I (k + 1) → w b = 0 := fun b hb => by
      simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c ∈ (X'.carried a).I (k + 1 + 1)
      · rw [cellIncidence_eq_zero _ hc hb, mul_zero]
      · rw [show v' c = 0 from X'.extendZero_eq_zero a v hc, zero_mul]
    refine LinearMap.mem_ker.2 (funext fun c => ?_)
    rw [hv, X'.localBoundary_restrict a w hw c]
    have h := ((cellCongr_boundary_cellSum v').boundary).trans (cellCongr_boundary_cellSum w)
    rw [singularBoundary_boundary, ← cellSum_zero (X := X'.Space) (n := k)] at h
    exact (congrFun h.eq c.1).symm

variable [RelCWComplex.Finite (univ : Set X)]

/-- Off the degree of the old cell every local cycle is a boundary. -/
theorem localCycles_le_range (hk : k ≠ n) :
    X'.localCycles a k ≤ LinearMap.range (X'.localBoundary a k) := by
  intro v hv
  have := finite_cell (X := X'.Space) (k + 1)
  have := Fintype.ofFinite (Cell X'.Space (k + 1))
  obtain ⟨u, hu, hv'⟩ : ∃ u : Cell X'.Space (k + 1) → ℤ,
      (∀ b, b ∉ (X'.carried a).I (k + 1) → u b = 0) ∧
      ∀ c, X'.carrier ⟨k, c⟩ = ⟨n, a⟩ →
        X'.extendZero a v c = (∑ b, u b • cellIncidence b) c := by
    cases k with
    | zero => exact X'.exists_incidence_zero a hk.symm fun b => X'.extendZero_eq_zero a v
    | succ k =>
      have := finite_cell (X := X'.Space) (k + 1)
      have := Fintype.ofFinite (Cell X'.Space (k + 1))
      refine X'.exists_incidence_succ a hk (fun b => X'.extendZero_eq_zero a v) fun c hc => ?_
      rw [← X'.localBoundary_restrict a _ (fun b => X'.extendZero_eq_zero a v) ⟨c, hc⟩]
      simp only [extendZero_coe]
      exact congrFun (LinearMap.mem_ker.1 hv) ⟨c, hc⟩
  refine ⟨fun b => u b.1, funext fun c => ?_⟩
  rw [X'.localBoundary_restrict a u hu c, ← hv' c.1 c.2, X'.extendZero_coe]

/-- In the degree of the old cell the local cycles are its multiples. -/
theorem localCycles_eq_span : X'.localCycles a n = Submodule.span ℤ {X'.localCoeff a} := by
  refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (X'.localCoeff_mem a))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ c, X'.carrier ⟨n, c⟩ = ⟨n, a⟩ →
      X'.extendZero a v c = m * X'.coeff a c := by
    cases n with
    | zero => exact X'.exists_coeff_zero fun b => X'.extendZero_eq_zero a v
    | succ k =>
      have := finite_cell (X := X'.Space) (k + 1)
      have := Fintype.ofFinite (Cell X'.Space (k + 1))
      refine X'.exists_coeff_succ (fun b => X'.extendZero_eq_zero a v) fun c hc => ?_
      rw [← X'.localBoundary_restrict a _ (fun b => X'.extendZero_eq_zero a v) ⟨c, hc⟩]
      simp only [extendZero_coe]
      exact congrFun (LinearMap.mem_ker.1 hv) ⟨c, hc⟩
  refine Submodule.mem_span_singleton.2 ⟨m, funext fun c => ?_⟩
  rw [← X'.extendZero_coe a v c, hm c.1 c.2]
  rfl

omit [T2Space X] [RelCWComplex.Finite (univ : Set X)] in
/-- No new cell of dimension above `n` is carried by an old cell of dimension `n`. -/
theorem isEmpty_fibre (hk : n < k) : IsEmpty (X'.Fibre a k) :=
  ⟨fun b => by
    have h := X'.dim_le_carrier ⟨k, b.1⟩
    rw [b.2] at h
    exact absurd h (Nat.not_le.2 hk)⟩

/-- The cells in one old cell have bases of local boundaries, the old cell and lifts of
boundaries. -/
theorem exists_local_basis :
    ∃ (r : ℕ → ℕ) (u : ∀ k, Fin (r k) → (X'.Fibre a (k + 1) → ℤ)),
      (∀ (k : ℕ) (v : X'.Fibre a (k + 1) → ℤ), v ∈ Submodule.span ℤ
        ((range fun j => X'.localBoundary a (k + 1) (u (k + 1) j)) ∪ range (u k) ∪
          {w | k + 1 = n ∧ HEq w (X'.localCoeff a)})) ∧
      (∀ v : X'.Fibre a 0 → ℤ, v ∈ Submodule.span ℤ
        ((range fun j => X'.localBoundary a 0 (u 0 j)) ∪
          {w | 0 = n ∧ HEq w (X'.localCoeff a)})) ∧
      (Fintype.card (X'.Fibre a 0) = r 0 + if 0 = n then 1 else 0) ∧
      (∀ k, Fintype.card (X'.Fibre a (k + 1)) = r (k + 1) + r k + if k + 1 = n then 1 else 0) ∧
      (∀ k, n ≤ k → r k = 0) := by
  have hne : ∀ k, k ≠ n → X'.localCycles a k = LinearMap.range (X'.localBoundary a k) :=
    fun k hk => le_antisymm (X'.localCycles_le_range a hk) (by
      rintro _ ⟨v, rfl⟩
      exact X'.localBoundary_mem_localCycles a v)
  have htop : LinearMap.range (X'.localBoundary a n) = ⊥ := by
    have := X'.isEmpty_fibre a n.lt_succ_self
    rw [LinearMap.range_eq_bot]
    exact LinearMap.ext fun v => by rw [Subsingleton.elim v 0, map_zero, LinearMap.zero_apply]
  obtain ⟨r, u, h1, h2, h3, h4, h5⟩ := exists_completing_families (X'.localBoundary a)
    (X'.localCycles a) rfl (fun _ => rfl) (X'.localCoeff a) hne htop (X'.localCycles_eq_span a)
    fun m hm => X'.eq_zero_of_mul_coeff a fun c hc => congrFun hm ⟨c, hc⟩
  refine ⟨r, u, h1, h2, h3, h4, fun k hk => ?_⟩
  rcases hk.eq_or_lt with rfl | hlt
  · exact h5
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have := X'.isEmpty_fibre a hlt
    have h := h4 j
    rw [Fintype.card_eq_zero] at h
    omega

end CellularSubdivision

end Canon
