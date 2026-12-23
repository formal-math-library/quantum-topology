import Canon.LinearAlgebra.TateVectorSpace.Orthogonal
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.LinearCombination

open Module

namespace TateOrthogonalSanity

universe u

/-- The plane `k²`, with the discrete topology. -/
abbrev DiscretePlane (k : Type u) [Field k] : Type u := k × k

/-- The discrete topology on `k²`. -/
instance (k : Type u) [Field k] : TopologicalSpace (DiscretePlane k) := ⊥

instance (k : Type u) [Field k] : DiscreteTopology (DiscretePlane k) := ⟨rfl⟩

/-- The discrete space `k^(ℕ)` of finitely supported sequences. -/
abbrev DiscreteSeq (k : Type u) [Field k] : Type u := ℕ →₀ k

/-- The discrete topology on `k^(ℕ)`. -/
instance (k : Type u) [Field k] : TopologicalSpace (DiscreteSeq k) := ⊥

instance (k : Type u) [Field k] : DiscreteTopology (DiscreteSeq k) := ⟨rfl⟩

variable (k : Type u) [Field k]

/-- The split form `B((a, b), (c, d)) = a d + b c` on `k²`. -/
def hyperbolicForm : LinearMap.BilinForm k (DiscretePlane k) :=
  LinearMap.mk₂ k (fun x y => x.1 * y.2 + x.2 * y.1)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp]
private theorem hyperbolicForm_apply (x y : DiscretePlane k) :
    hyperbolicForm k x y = x.1 * y.2 + x.2 * y.1 := rfl

/-- Every subspace of the discrete plane is a lattice (open, and bounded: `k²` is finite). -/
theorem isTateLattice_discretePlane (L : Submodule k (DiscretePlane k)) : L.IsTateLattice := by
  classical
  refine ⟨isOpen_discrete _, fun U _ => ⟨{(1, 0), (0, 1)}, fun x _ => ?_⟩⟩
  have hx : x = x.1 • ((1, 0) : DiscretePlane k) + x.2 • (0, 1) := by
    ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk,
      add_zero, zero_add, Prod.mk.eta]
  rw [hx]
  refine Submodule.mem_sup_right (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ ?_)) <;> exact Submodule.subset_span (by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Prod.mk.injEq, one_ne_zero, zero_ne_one, and_self, or_false,
        or_true])

/-- The Tate dual of the discrete plane is discrete (`⊤` is bounded, so `⊤^⊥ = 0` is open). -/
instance discreteTopology_tateDual : DiscreteTopology (Module.TateDual k (DiscretePlane k)) := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨⊥, ⟨⊤, (isTateLattice_discretePlane k ⊤).2, fun f hf => ?_⟩, 0, ?_⟩
  · show f = 0
    exact Subtype.ext (LinearMap.ext fun v => hf v Submodule.mem_top)
  · ext x
    simp only [Set.mem_singleton_iff, sub_zero, Submodule.mem_bot, Set.ofPred_eq_eq_singleton]

/-- `v ↦ B(v, ·)`, into the Tate dual of the plane. -/
def hyperbolicToDual : DiscretePlane k →ₗ[k] Module.TateDual k (DiscretePlane k) :=
  (hyperbolicForm k).codRestrict (Module.topDual k (DiscretePlane k)) fun v =>
    show IsOpen (LinearMap.ker (hyperbolicForm k v) : Set (DiscretePlane k)) from isOpen_discrete _

/-- `φ ↦ (φ(0, 1), φ(1, 0))`, the inverse of `hyperbolicToDual`. -/
def hyperbolicOfDual : Module.TateDual k (DiscretePlane k) →ₗ[k] DiscretePlane k :=
  LinearMap.prod
    ((LinearMap.applyₗ ((0, 1) : DiscretePlane k)).comp
      (Module.topDual k (DiscretePlane k)).subtype)
    ((LinearMap.applyₗ ((1, 0) : DiscretePlane k)).comp
      (Module.topDual k (DiscretePlane k)).subtype)

/-- The linear isomorphism `k² ≃ (k²)*` induced by the split form. -/
def hyperbolicLinearEquiv : DiscretePlane k ≃ₗ[k] Module.TateDual k (DiscretePlane k) :=
  LinearEquiv.ofLinearMap (hyperbolicToDual k) (hyperbolicOfDual k)
    (LinearMap.ext fun φ => DFunLike.ext _ _ fun w => by
      obtain ⟨a, b⟩ := w
      show φ (0, 1) * b + φ (1, 0) * a = φ (a, b)
      have h : ((a, b) : DiscretePlane k) = a • (1, 0) + b • (0, 1) := by
        ext <;> simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
          zero_add]
      rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring)
    (LinearMap.ext fun x => by
      show ((hyperbolicForm k x) (0, 1), (hyperbolicForm k x) (1, 0)) = x
      ext <;> simp only [hyperbolicForm_apply, mul_one, mul_zero, add_zero, zero_add])

/-- The isomorphism of topological vector spaces `k² ≃ (k²)*` induced by the split form. -/
def hyperbolicDualEquiv : DiscretePlane k ≃L[k] Module.TateDual k (DiscretePlane k) :=
  ⟨hyperbolicLinearEquiv k, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

/-- The dot product `B(v, w) = ∑ᵢ vᵢ wᵢ` on `k^(ℕ)`. -/
noncomputable def dotForm : LinearMap.BilinForm k (DiscreteSeq k) :=
  (Finsupp.basisSingleOne : Basis ℕ k (ℕ →₀ k)).toDual

/-- The split form on the discrete plane is continuous and induces `k² ≃ (k²)*`.
Witness (uncited): the split plane, a finite-dimensional discrete Tate space. -/
theorem hyperbolicForm_isTateNondegenerate : (hyperbolicForm k).IsTateNondegenerate :=
  ⟨by let _ : TopologicalSpace k := ⊥; exact continuous_of_discreteTopology,
    hyperbolicDualEquiv k, fun _ _ => rfl⟩

/-- The split form is a non-degenerate continuous symmetric form on the discrete plane. -/
theorem exists_tateOrthogonalForm_hyperbolic [Invertible (2 : k)] :
    ∃ Q : TateOrthogonalForm k (DiscretePlane k), Q.form = hyperbolicForm k :=
  ⟨⟨hyperbolicForm k, ⟨fun x y => by simp only [hyperbolicForm_apply]; ring⟩,
    hyperbolicForm_isTateNondegenerate k⟩, rfl⟩

/-- The dot product on discrete `k^(ℕ)` is non-degenerate in Mathlib's sense (both induced maps
are injective) but not in the Tate sense: `V → V*` is not onto. -/
theorem dotForm_nondegenerate_not_isTateNondegenerate :
    (dotForm k).Nondegenerate ∧ ¬ (dotForm k).IsTateNondegenerate := by
  refine ⟨⟨fun x hx => Basis.toDual_inj _ x (LinearMap.ext fun y => hx y), fun y hy => ?_⟩, ?_⟩
  · ext i
    have h := hy (Finsupp.basisSingleOne i)
    rw [dotForm, Basis.toDual_apply_right, Finsupp.basisSingleOne_repr,
      LinearEquiv.refl_apply] at h
    simpa only [Finsupp.coe_zero, Pi.zero_apply] using h
  · rintro ⟨-, e, he⟩
    let φ : Module.TateDual k (DiscreteSeq k) :=
      (⟨Finsupp.linearCombination k fun _ : ℕ => (1 : k),
        show IsOpen (LinearMap.ker (Finsupp.linearCombination k fun _ : ℕ => (1 : k)) :
          Set (DiscreteSeq k)) from isOpen_discrete _⟩ : Module.topDual k (DiscreteSeq k))
    have key : ∀ i, (e.symm φ) i = 1 := fun i => by
      have h := he (e.symm φ) (Finsupp.basisSingleOne i)
      rw [e.apply_symm_apply, dotForm, Basis.toDual_apply_left, Finsupp.basisSingleOne_repr,
        LinearEquiv.refl_apply] at h
      rw [← h]
      show Finsupp.linearCombination k (fun _ : ℕ => (1 : k)) (Finsupp.basisSingleOne i) = 1
      simp only [Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, smul_eq_mul, mul_one]
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (e.symm φ).support
    exact one_ne_zero ((key i).symm.trans (Finsupp.notMem_support_iff.1 hi))

section Degenerate

variable {k} {V : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V]
  [IsTopologicalAddGroup V]

/-- Degenerate case: on the zero space the zero form is Tate non-degenerate (`V = 0 = V*`). -/
theorem zero_isTateNondegenerate_of_subsingleton [Subsingleton V] :
    (0 : LinearMap.BilinForm k V).IsTateNondegenerate := by
  have : Subsingleton (Module.TateDual k V) :=
    ⟨fun f g => DFunLike.ext _ _ fun v => by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
  refine ⟨by let _ : TopologicalSpace k := ⊥; exact continuous_const,
    ⟨LinearEquiv.ofSubsingleton _ _, continuous_of_discreteTopology,
      continuous_of_discreteTopology⟩, fun v w => ?_⟩
  rw [Subsingleton.elim w 0, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

/-- Degenerate case: on a nonzero space the zero form is not Tate non-degenerate (`v ↦ B(v, ·)`
is zero, hence not injective). -/
theorem zero_not_isTateNondegenerate [Nontrivial V] :
    ¬ (0 : LinearMap.BilinForm k V).IsTateNondegenerate := by
  rintro ⟨-, e, he⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h : e v = e 0 := DFunLike.ext _ _ fun w => by
    rw [he, he]
    simp only [LinearMap.zero_apply]
  exact hv (e.injective h)

end Degenerate

section General

variable {k} [Invertible (2 : k)] {V : Type*} [AddCommGroup V] [Module k V] [TopologicalSpace V]
  [IsTopologicalAddGroup V]

/-- `Λ^⊥` is two-sided: the left and right orthogonals agree for a Tate orthogonal form. -/
theorem flip_orthogonal_eq (Q : TateOrthogonalForm k V) (L : Submodule k V) :
    LinearMap.BilinForm.orthogonal (LinearMap.flip Q.form) L = Q.form.orthogonal L := by
  ext v
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.flip_apply]
  exact ⟨fun h n hn => (Q.isSymm.eq n v).trans (h n hn),
    fun h n hn => (Q.isSymm.eq v n).trans (h n hn)⟩

/-- In a nonzero space the zero subspace is not Lagrangian (`0^⊥ = V`). -/
theorem not_isLagrangian_bot [Nontrivial V] (Q : TateOrthogonalForm k V) :
    ¬ Q.IsLagrangian ⊥ := by
  intro h
  have h' : Q.form.orthogonal ⊥ = ⊥ := h
  have htop : Q.form.orthogonal ⊥ = ⊤ := by simp only [LinearMap.BilinForm.orthogonal_bot]
  exact top_ne_bot (htop.symm.trans h')

/-- In a nonzero space the whole space is not Lagrangian (`V^⊥ = 0`, by non-degeneracy). -/
theorem not_isLagrangian_top [Nontrivial V] (Q : TateOrthogonalForm k V) :
    ¬ Q.IsLagrangian ⊤ := by
  intro h
  obtain ⟨e, he⟩ := Q.isTateNondegenerate.exists_continuousLinearEquiv
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hmem : v ∈ Q.form.orthogonal ⊤ := by
    rw [show Q.form.orthogonal ⊤ = ⊤ from h]
    exact Submodule.mem_top
  have h0 : e v = 0 := DFunLike.ext _ _ fun w => by
    rw [he]
    exact (Q.isSymm.eq v w).trans
      (LinearMap.BilinForm.mem_orthogonal_iff.1 hmem w Submodule.mem_top)
  exact hv (e.injective (h0.trans (map_zero e).symm))

end General

private theorem orthogonal_lineFst :
    (hyperbolicForm k).orthogonal ((⊤ : Submodule k k).prod ⊥) = (⊤ : Submodule k k).prod ⊥ := by
  ext m
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have := h (1, 0) (Submodule.mem_prod.2 ⟨Submodule.mem_top, Submodule.zero_mem _⟩)
    simp only [hyperbolicForm_apply, one_mul, zero_mul, add_zero] at this
    exact Submodule.mem_prod.2 ⟨Submodule.mem_top, (Submodule.mem_bot k).2 this⟩
  · intro hm n hn
    have h1 : m.2 = 0 := (Submodule.mem_bot k).1 (Submodule.mem_prod.1 hm).2
    have h2 : n.2 = 0 := (Submodule.mem_bot k).1 (Submodule.mem_prod.1 hn).2
    simp only [hyperbolicForm_apply, h1, h2, mul_zero, zero_mul, add_zero]

private theorem orthogonal_lineSnd :
    (hyperbolicForm k).orthogonal ((⊥ : Submodule k k).prod ⊤) = (⊥ : Submodule k k).prod ⊤ := by
  ext m
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have := h (0, 1) (Submodule.mem_prod.2 ⟨Submodule.zero_mem _, Submodule.mem_top⟩)
    simp only [hyperbolicForm_apply, one_mul, zero_mul, zero_add] at this
    exact Submodule.mem_prod.2 ⟨(Submodule.mem_bot k).2 this, Submodule.mem_top⟩
  · intro hm n hn
    have h1 : m.1 = 0 := (Submodule.mem_bot k).1 (Submodule.mem_prod.1 hm).1
    have h2 : n.1 = 0 := (Submodule.mem_bot k).1 (Submodule.mem_prod.1 hn).1
    simp only [hyperbolicForm_apply, h1, h2, mul_zero, zero_mul, add_zero]

section Laurent

/-- The Laurent series `k((t)) = k((ℤ, 𝒜))`, `𝒜` the class of `ℤ_{≥0}`: the coordinate Tate space of
BD 4.2.13, an infinite-dimensional Tate space. -/
abbrev Laurent : Type u := CoordinateTateSpace k ℤ (Set.Ici 0)

variable {k}

/-- The coefficients `(fᵢ)ᵢ` of `f ∈ k((t))`. -/
def coeff : Laurent k →ₗ[k] ℤ → k := (coordinateTateSpace k ℤ (Set.Ici 0)).subtype

/-- A series is determined by its coefficients. -/
theorem coeff_injective : Function.Injective (coeff (k := k)) := Subtype.val_injective

/-- The monomial `tⁱ`. -/
abbrev single (i : ℤ) : Laurent k := CoordinateTateSpace.single k (Set.Ici 0) i

/-- The coefficients of `tⁱ`. -/
theorem coeff_single (i : ℤ) : coeff (single (k := k) i) = Pi.single i 1 := rfl

/-- `tᴺ k[[t]]`: the series with `fᵢ = 0` for `i < N`. -/
def tPow (N : ℤ) : Submodule k (Laurent k) where
  carrier := {f | ∀ i < N, coeff f i = 0}
  zero_mem' _ _ := by rw [map_zero, Pi.zero_apply]
  add_mem' hf hg i hi := by rw [map_add, Pi.add_apply, hf i hi, hg i hi, add_zero]
  smul_mem' c _ hf i hi := by rw [map_smul, Pi.smul_apply, hf i hi, smul_zero]

/-- `tᴹ k[[t]] ⊆ tᴺ k[[t]]` for `N ≤ M`. -/
theorem tPow_anti {N M : ℤ} (h : N ≤ M) : tPow (k := k) M ≤ tPow N :=
  fun _ hf i hi => hf i (lt_of_lt_of_le hi h)

/-- `tⁱ ∈ tᴺ k[[t]]` for `N ≤ i`. -/
theorem single_mem_tPow {N i : ℤ} (h : N ≤ i) : single (k := k) i ∈ tPow N := fun j hj => by
  rw [coeff_single, Pi.single_apply, if_neg (by omega)]

/-- Every Laurent series has a lowest possible order: `f ∈ tᴺ k[[t]]` for some `N`. -/
theorem exists_mem_tPow (f : Laurent k) : ∃ N, f ∈ tPow N := by
  obtain ⟨A, ⟨hA, -⟩, hf⟩ := (show coordinateTateSpace k ℤ (Set.Ici 0) from f).2
  obtain ⟨b, hb⟩ := hA.bddBelow
  refine ⟨min b 0, fun i hi => ?_⟩
  by_contra h
  have := hb ⟨hf h, fun h0 : 0 ≤ i => by omega⟩
  omega

/-- `ℤ_{≥N}` is semi-infinite: commensurable with `ℤ_{≥0}`. -/
theorem commensurable_Ici (N : ℤ) : (Set.Ici N).Commensurable (Set.Ici 0) :=
  ⟨(Set.finite_Ico N 0).subset fun _ hi => ⟨hi.1, not_le.1 hi.2⟩,
    (Set.finite_Ico 0 N).subset fun _ hi => ⟨hi.1, not_le.1 hi.2⟩⟩

/-- A semi-infinite `A ⊆ ℤ` contains `ℤ_{≥N}` for some `N`, so `k[[A]] ⊇ tᴺ k[[t]]`. -/
theorem exists_tPow_support_subset {A : Set ℤ} (hA : A.Commensurable (Set.Ici 0)) :
    ∃ N, ∀ f ∈ tPow (k := k) N, Function.support (coeff f) ⊆ A := by
  obtain ⟨b, hb⟩ := hA.2.bddAbove
  refine ⟨max (b + 1) 0, fun f hf i hi => ?_⟩
  by_contra hiA
  have h0 : max (b + 1) 0 ≤ i := not_lt.1 fun h => hi (hf i h)
  have := hb ⟨le_trans (le_max_right _ _) h0, hiA⟩
  have := le_max_left (b + 1) 0
  omega

/-- A coset of a subspace containing some `tᴺ k[[t]]` is open. -/
theorem isOpen_coset (L : Submodule k (Laurent k)) (N : ℤ) (hL : tPow N ≤ L) (m : Laurent k) :
    IsOpen {x | x - m ∈ L} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨L, ⟨Set.Ici N, commensurable_Ici N,
    fun _ hf => hL fun _ hi => by_contra fun h => not_le.2 hi (hf h)⟩, m, rfl⟩

/-- `tᴺ k[[t]]` is open. -/
theorem isOpen_tPow (N : ℤ) : IsOpen (tPow (k := k) N : Set (Laurent k)) := by
  have := isOpen_coset (k := k) (tPow N) N le_rfl 0
  simp only [sub_zero] at this
  exact this

/-- The `tᴺ k[[t]]` form a basis of neighbourhoods of `0`: every open set contains a
translate `a + tᴺ k[[t]]` around each of its points `a`. -/
theorem exists_tPow_of_isOpen {U : Set (Laurent k)} (hU : IsOpen U) {a : Laurent k}
    (ha : a ∈ U) : ∃ N, ∀ x, x - a ∈ tPow N → x ∈ U := by
  induction hU generalizing a with
  | basic s hs =>
    obtain ⟨L, ⟨A, hA, hAL⟩, m, rfl⟩ := hs
    obtain ⟨N, hN⟩ := exists_tPow_support_subset (k := k) hA
    refine ⟨N, fun x hx => ?_⟩
    have := L.add_mem (hAL (x - a) (hN _ hx)) ha
    rwa [sub_add_sub_cancel] at this
  | univ => exact ⟨0, fun _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨N₁, h₁⟩ := ihs ha.1
    obtain ⟨N₂, h₂⟩ := iht ha.2
    exact ⟨max N₁ N₂, fun x hx => ⟨h₁ x (tPow_anti (le_max_left _ _) hx),
      h₂ x (tPow_anti (le_max_right _ _) hx)⟩⟩
  | sUnion S _ ih =>
    obtain ⟨s, hs, has⟩ := ha
    obtain ⟨N, hN⟩ := ih s hs has
    exact ⟨N, fun x hx => ⟨s, hs, hN x hx⟩⟩

/-- A finite set of Laurent series lies in a common `tᴺ k[[t]]`, `N ≤ 0`. -/
theorem exists_forall_mem_tPow (S : Finset (Laurent k)) : ∃ N ≤ 0, ∀ s ∈ S, s ∈ tPow N := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun s hs => absurd hs (Finset.notMem_empty s)⟩
  | insert a S _ ih =>
    obtain ⟨N, hN0, hN⟩ := ih
    obtain ⟨M, hM⟩ := exists_mem_tPow a
    refine ⟨min N M, (min_le_left _ _).trans hN0, fun s hs => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact tPow_anti (min_le_right _ _) hM
    · exact tPow_anti (min_le_left _ _) (hN s hs)

/-- A bounded subspace lies in some `tᴺ k[[t]]`. -/
theorem exists_tPow_of_isBounded {P : Submodule k (Laurent k)} (hP : P.IsBounded) :
    ∃ N, P ≤ tPow N := by
  obtain ⟨S, hS⟩ := hP (tPow 0) (isOpen_tPow 0)
  obtain ⟨N, hN0, hN⟩ := exists_forall_mem_tPow S
  exact ⟨N, hS.trans (sup_le (tPow_anti hN0) (Submodule.span_le.2 fun s hs => hN s hs))⟩

/-- Truncation: `f - ∑_{N ≤ i < M} fᵢ tⁱ ∈ tᴹ k[[t]]` for `f ∈ tᴺ k[[t]]`. -/
theorem sub_sum_mem_tPow {f : Laurent k} {N : ℤ} (hf : f ∈ tPow N) (M : ℤ) :
    f - ∑ i ∈ Finset.Ico N M, coeff f i • single i ∈ tPow M := by
  intro j hj
  rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
  simp only [map_smul, coeff_single, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Ico]
  split_ifs with h
  · exact sub_self _
  · rw [hf j (lt_of_not_ge fun h' => h ⟨h', hj⟩), sub_zero]

/-- `tᴺ k[[t]]` is bounded, hence a lattice (a c-lattice of BD 4.2.13). -/
theorem isBounded_tPow (N : ℤ) : (tPow (k := k) N).IsBounded := fun U hU => by
  classical
  obtain ⟨M, hM⟩ := exists_tPow_of_isOpen hU U.zero_mem
  refine ⟨(Finset.Ico N M).image single, fun f hf => ?_⟩
  rw [← sub_add_cancel f (∑ i ∈ Finset.Ico N M, coeff f i • single i)]
  refine Submodule.add_mem_sup (hM _ (by rw [sub_zero]; exact sub_sum_mem_tPow hf M))
    (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi)

/-- The residue pairing `Res(f g dt) = ∑ᵢ fᵢ g₋₁₋ᵢ` (a finite sum). -/
noncomputable def res (f g : Laurent k) : k := ∑ᶠ i, coeff f i * coeff g (-1 - i)

/-- The sum defining `Res(f g dt)` is finite. -/
theorem finite_support_res (f g : Laurent k) :
    (Function.support fun i => coeff f i * coeff g (-1 - i)).Finite := by
  obtain ⟨N, hN⟩ := exists_mem_tPow f
  obtain ⟨M, hM⟩ := exists_mem_tPow g
  refine (Set.finite_Ico N (-M)).subset fun i hi =>
    ⟨not_lt.1 fun h => hi ?_, not_le.1 fun h => hi ?_⟩
  · show coeff f i * coeff g (-1 - i) = 0
    rw [hN i h, zero_mul]
  · show coeff f i * coeff g (-1 - i) = 0
    rw [hM (-1 - i) (by omega), mul_zero]

/-- `Res(f g dt) = 0` for `f ∈ tᴺ k[[t]]`, `g ∈ t⁻ᴺ k[[t]]`. -/
theorem res_eq_zero {f g : Laurent k} {N : ℤ} (hf : f ∈ tPow N) (hg : g ∈ tPow (-N)) :
    res f g = 0 := finsum_eq_zero_of_forall_eq_zero fun i => by
  rcases lt_or_ge i N with h | h
  · rw [hf i h, zero_mul]
  · rw [hg (-1 - i) (by omega), mul_zero]

/-- The residue pairing is symmetric. -/
theorem res_comm (f g : Laurent k) : res f g = res g f := by
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.subLeft (-1 : ℤ))
    (f := fun i => coeff g i * coeff f (-1 - i)))
  exact finsum_congr fun i => by rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

/-- The residue pairing is additive on the left. -/
theorem res_add_left (f₁ f₂ g : Laurent k) : res (f₁ + f₂) g = res f₁ g + res f₂ g := by
  rw [res, res, res, ← finsum_add_distrib (finite_support_res f₁ g) (finite_support_res f₂ g)]
  exact finsum_congr fun i => by rw [map_add, Pi.add_apply, add_mul]

/-- The residue pairing is homogeneous on the left. -/
theorem res_smul_left (c : k) (f g : Laurent k) : res (c • f) g = c • res f g := by
  rw [res, res, smul_eq_mul, mul_finsum]
  exact finsum_congr fun i => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The residue pairing is additive on the right. -/
theorem res_add_right (f g₁ g₂ : Laurent k) : res f (g₁ + g₂) = res f g₁ + res f g₂ := by
  rw [res_comm, res_add_left, res_comm g₁, res_comm g₂]

/-- The residue pairing as a bilinear form on `k((t))`. -/
noncomputable def resForm : LinearMap.BilinForm k (Laurent k) :=
  LinearMap.mk₂ k res res_add_left res_smul_left
    res_add_right
    (fun c f g => by rw [res_comm, res_smul_left, res_comm])

/-- `resForm` is `Res(f g dt)`. -/
theorem resForm_apply (f g : Laurent k) : resForm f g = res f g := rfl

/-- `Res(f tʲ dt) = f₋₁₋ⱼ`. -/
theorem res_single (f : Laurent k) (j : ℤ) : res f (single j) = coeff f (-1 - j) := by
  rw [res, finsum_eq_single _ (-1 - j) fun i hi => by
    rw [coeff_single, Pi.single_apply, if_neg (by omega), mul_zero]]
  rw [coeff_single, sub_sub_cancel, Pi.single_eq_same, mul_one]

/-- `f ↦ Res(f · dt)`, into the Tate dual of `k((t))`. -/
noncomputable def resToDual : Laurent k →ₗ[k] Module.TateDual k (Laurent k) :=
  (resForm (k := k)).codRestrict (Module.topDual k (Laurent k)) fun f => by
    obtain ⟨N, hN⟩ := exists_mem_tPow f
    exact Submodule.isOpen_mono (fun g hg => LinearMap.mem_ker.2 (res_eq_zero hN hg))
      (isOpen_tPow (-N))

/-- A continuous functional on `k((t))` vanishes on some `tᴺ k[[t]]`. -/
theorem exists_tPow_le_ker (φ : Module.TateDual k (Laurent k)) : ∃ N, ∀ g ∈ tPow N, φ g = 0 := by
  obtain ⟨N, hN⟩ := exists_tPow_of_isOpen (show Module.topDual k (Laurent k) from φ).2
    (LinearMap.ker (show Module.topDual k (Laurent k) from φ).1).zero_mem
  exact ⟨N, fun g hg => LinearMap.mem_ker.1 (hN g (by rwa [sub_zero]))⟩

/-- `φ ↦ ∑ⱼ φ(t⁻¹⁻ʲ) tʲ`, the inverse of `resToDual`. -/
noncomputable def resOfDual : Module.TateDual k (Laurent k) →ₗ[k] Laurent k where
  toFun φ := ⟨fun j => φ (single (-1 - j)), by
    obtain ⟨N, hN⟩ := exists_tPow_le_ker φ
    exact ⟨Set.Ici (-N), commensurable_Ici (-N), fun j hj => Set.mem_Ici.2
      (not_lt.1 fun h : j < -N => hj (hN _ (single_mem_tPow (by omega))))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficients of `resOfDual φ`. -/
theorem coeff_resOfDual (φ : Module.TateDual k (Laurent k)) (j : ℤ) :
    coeff (resOfDual φ) j = φ (single (-1 - j)) := rfl

/-- If `φ` vanishes on `tᴺ k[[t]]`, then `resOfDual φ ∈ t⁻ᴺ k[[t]]`. -/
theorem resOfDual_mem_tPow {φ : Module.TateDual k (Laurent k)} {N : ℤ}
    (hN : ∀ g ∈ tPow N, φ g = 0) : resOfDual φ ∈ tPow (-N) := fun j hj => by
  rw [coeff_resOfDual]
  exact hN _ (single_mem_tPow (by omega))

/-- Two functionals vanishing on some `tᴹ k[[t]]` and agreeing on every `tⁱ` are equal. -/
theorem ext_of_tPow {ψ₁ ψ₂ : Laurent k →ₗ[k] k} (M : ℤ) (h₁ : ∀ g ∈ tPow M, ψ₁ g = 0)
    (h₂ : ∀ g ∈ tPow M, ψ₂ g = 0) (h : ∀ i, ψ₁ (single i) = ψ₂ (single i)) : ψ₁ = ψ₂ := by
  ext g
  obtain ⟨N, hN⟩ := exists_mem_tPow g
  have hr := sub_sum_mem_tPow hN M
  rw [← sub_add_cancel g (∑ i ∈ Finset.Ico N M, coeff g i • single i), map_add, map_add,
    h₁ _ hr, h₂ _ hr, map_sum, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h])

/-- The linear isomorphism `k((t)) ≃ k((t))*` induced by the residue pairing. -/
noncomputable def resLinearEquiv : Laurent k ≃ₗ[k] Module.TateDual k (Laurent k) :=
  LinearEquiv.ofLinearMap resToDual resOfDual
    (LinearMap.ext fun φ => DFunLike.ext _ _ fun g => by
      obtain ⟨M, hM⟩ := exists_tPow_le_ker φ
      have hφ := resOfDual_mem_tPow hM
      refine LinearMap.congr_fun (ext_of_tPow (ψ₁ := resForm (resOfDual φ))
        (ψ₂ := (show Module.topDual k (Laurent k) from φ).1) M
        (fun g hg => res_eq_zero hφ (by rwa [neg_neg])) hM fun i => ?_) g
      rw [resForm_apply, res_single, coeff_resOfDual, sub_sub_cancel]
      rfl)
    (LinearMap.ext fun f => coeff_injective (funext fun j => by
      show res f (single (-1 - j)) = coeff f j
      rw [res_single, sub_sub_cancel]))

/-- `f ↦ Res(f · dt)` is continuous for the topology of `Module.TateDual`. -/
theorem continuous_resToDual : Continuous (resToDual (k := k)) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨L, ⟨P, hP, hPL⟩, m, rfl⟩
  obtain ⟨N, hN⟩ := exists_tPow_of_isBounded hP
  refine isOpen_iff_forall_mem_open.2 fun v hv => ⟨{x | x - v ∈ tPow (-N)}, fun x hx => ?_,
    isOpen_coset _ _ le_rfl v, by simp only [Set.mem_ofPred_eq, sub_self, Submodule.zero_mem]⟩
  have h : resToDual x - resToDual v ∈ L := by
    rw [← map_sub]
    exact hPL _ fun p hp => by
      show res (x - v) p = 0
      rw [res_comm]
      exact res_eq_zero (hN hp) hx
  have := L.add_mem h hv
  rwa [sub_add_sub_cancel] at this

/-- The inverse `resOfDual` is continuous. -/
theorem continuous_resOfDual : Continuous (resOfDual (k := k)) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨L, ⟨A, hA, hAL⟩, m, rfl⟩
  obtain ⟨N, hN⟩ := exists_tPow_support_subset (k := k) hA
  refine isOpen_iff_forall_mem_open.2 fun φ hφ =>
    ⟨{ψ | ψ - φ ∈ (tPow N).comap resOfDual}, fun ψ hψ => ?_,
      TopologicalSpace.isOpen_generateFrom_of_mem ⟨(tPow N).comap resOfDual,
        ⟨tPow (-N), isBounded_tPow (-N), fun ψ hψ j hj => hψ _ (single_mem_tPow (by omega))⟩,
        φ, rfl⟩,
      by simp only [Set.mem_ofPred_eq, sub_self, Submodule.zero_mem]⟩
  have h : resOfDual ψ - resOfDual φ ∈ L := by
    rw [← map_sub]
    exact hAL _ (hN _ hψ)
  have := L.add_mem h hφ
  rwa [sub_add_sub_cancel] at this

/-- The residue pairing `k((t)) × k((t)) → k` is jointly continuous, `k` discrete. -/
theorem continuous_res :
    @Continuous (Laurent k × Laurent k) k _ ⊥ fun p => resForm p.1 p.2 := by
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  refine continuous_discrete_rng.2 fun c => isOpen_iff_forall_mem_open.2 fun p hp => ?_
  obtain ⟨N₁, h₁⟩ := exists_mem_tPow p.1
  obtain ⟨N₂, h₂⟩ := exists_mem_tPow p.2
  refine ⟨{x | x - p.1 ∈ tPow (-min (min N₁ N₂) 0)} ×ˢ {y | y - p.2 ∈ tPow (-min (min N₁ N₂) 0)},
    fun q hq => ?_, (isOpen_coset _ _ le_rfl _).prod (isOpen_coset _ _ le_rfl _),
    by simp only [Set.mem_prod, Set.mem_ofPred_eq, sub_self, Submodule.zero_mem, and_self]⟩
  have hp₁ : p.1 ∈ tPow (min (min N₁ N₂) 0) := tPow_anti (by omega) h₁
  have hp₂ : p.2 ∈ tPow (min (min N₁ N₂) 0) := tPow_anti (by omega) h₂
  have hq₁ : q.1 - p.1 ∈ tPow (min (min N₁ N₂) 0) := tPow_anti (by omega) hq.1
  show res q.1 q.2 = c
  rw [← add_sub_cancel p.1 q.1, ← add_sub_cancel p.2 q.2, res_add_left, res_add_right,
    res_add_right, res_eq_zero hp₁ hq.2, res_comm (q.1 - p.1) p.2, res_eq_zero hp₂ hq.1,
    res_eq_zero hq₁ hq.2, add_zero, add_zero, add_zero]
  exact hp

/-- The residue pairing is continuous and induces `k((t)) ≃ k((t))*` (BD 4.2.13). -/
theorem resForm_isTateNondegenerate : (resForm (k := k)).IsTateNondegenerate :=
  ⟨continuous_res, ⟨resLinearEquiv, continuous_resToDual, continuous_resOfDual⟩, fun _ _ => rfl⟩

/-- `t⁻¹k[t⁻¹]`: the series with `fᵢ = 0` for `i ≥ 0`. -/
def tInvPoly : Submodule k (Laurent k) where
  carrier := {f | ∀ i, 0 ≤ i → coeff f i = 0}
  zero_mem' _ _ := by rw [map_zero, Pi.zero_apply]
  add_mem' hf hg i hi := by rw [map_add, Pi.add_apply, hf i hi, hg i hi, add_zero]
  smul_mem' c _ hf i hi := by rw [map_smul, Pi.smul_apply, hf i hi, smul_zero]

end Laurent

variable [Invertible (2 : k)]

/-- The split form as a Tate orthogonal form on the discrete plane.
Witness (uncited): the hyperbolic plane `(k², a d + b c)`, `char k ≠ 2`. -/
def hyperbolicTateForm : TateOrthogonalForm k (DiscretePlane k) where
  form := hyperbolicForm k
  isSymm := ⟨fun x y => by simp only [hyperbolicForm_apply]; ring⟩
  isTateNondegenerate := hyperbolicForm_isTateNondegenerate k

/-- Test (`char k ≠ 2`): the Lagrangians of the split plane are exactly the two coordinate lines
`k × 0` and `0 × k` (not `0`, not `k²`, not the diagonal). -/
theorem isLagrangian_hyperbolic_iff (L : Submodule k (DiscretePlane k)) :
    (hyperbolicTateForm k).IsLagrangian L ↔
      L = (⊤ : Submodule k k).prod ⊥ ∨ L = (⊥ : Submodule k k).prod ⊤ := by
  constructor
  · intro h
    have h' : (hyperbolicForm k).orthogonal L = L := h
    have iso : ∀ x ∈ L, ∀ y ∈ L, hyperbolicForm k x y = 0 := fun x hx y hy =>
      LinearMap.BilinForm.mem_orthogonal_iff.1
        (by rw [h']; exact hy : y ∈ (hyperbolicForm k).orthogonal L) x hx
    by_cases h1 : ∀ y ∈ L, y.2 = 0
    · left
      have hle : L ≤ (⊤ : Submodule k k).prod ⊥ := fun y hy =>
        Submodule.mem_prod.2 ⟨Submodule.mem_top, (Submodule.mem_bot k).2 (h1 y hy)⟩
      refine le_antisymm hle ?_
      calc (⊤ : Submodule k k).prod ⊥
          = (hyperbolicForm k).orthogonal ((⊤ : Submodule k k).prod ⊥) :=
            (orthogonal_lineFst k).symm
        _ ≤ (hyperbolicForm k).orthogonal L := LinearMap.BilinForm.orthogonal_le hle
        _ = L := h'
    by_cases h2 : ∀ x ∈ L, x.1 = 0
    · right
      have hle : L ≤ (⊥ : Submodule k k).prod ⊤ := fun x hx =>
        Submodule.mem_prod.2 ⟨(Submodule.mem_bot k).2 (h2 x hx), Submodule.mem_top⟩
      refine le_antisymm hle ?_
      calc (⊥ : Submodule k k).prod ⊤
          = (hyperbolicForm k).orthogonal ((⊥ : Submodule k k).prod ⊤) :=
            (orthogonal_lineSnd k).symm
        _ ≤ (hyperbolicForm k).orthogonal L := LinearMap.BilinForm.orthogonal_le hle
        _ = L := h'
    exfalso
    push Not at h1 h2
    obtain ⟨y, hy, hy2⟩ := h1
    obtain ⟨x, hx, hx1⟩ := h2
    have two : (2 : k) ≠ 0 := Invertible.ne_zero 2
    have hxx := iso x hx x hx
    have hyy := iso y hy y hy
    have hxy := iso x hx y hy
    simp only [hyperbolicForm_apply] at hxx hyy hxy
    have hx2 : x.2 = 0 := by
      have : (2 : k) * x.1 * x.2 = 0 := by linear_combination hxx
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_ne_zero two hx1)
      · exact h
    have hy1 : y.1 = 0 := by
      have : (2 : k) * y.2 * y.1 = 0 := by linear_combination hyy
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h (mul_ne_zero two hy2)
      · exact h
    simp only [hx2, hy1, mul_zero, add_zero] at hxy
    exact mul_ne_zero hx1 hy2 hxy
  · rintro (rfl | rfl)
    · exact orthogonal_lineFst k
    · exact orthogonal_lineSnd k

/-- `k × 0` is a Lagrangian lattice of the split discrete plane. -/
theorem isLagrangianLattice_lineFst :
    (hyperbolicTateForm k).IsLagrangianLattice ((⊤ : Submodule k k).prod ⊥) :=
  ⟨isTateLattice_discretePlane k _, orthogonal_lineFst k⟩

/-- The zero subspace of the plane is an (isotropic) lattice but not a Lagrangian lattice. -/
theorem bot_isTateLattice_not_isLagrangianLattice :
    (⊥ : Submodule k (DiscretePlane k)).IsTateLattice ∧
      ¬ (hyperbolicTateForm k).IsLagrangianLattice ⊥ :=
  ⟨isTateLattice_discretePlane k ⊥, fun h => not_isLagrangian_bot (hyperbolicTateForm k) h.2⟩

/-- `k((t))` with the residue pairing, a Tate orthogonal form (BD 4.2.13). -/
noncomputable def laurentTateForm : TateOrthogonalForm k (Laurent k) where
  form := resForm
  isSymm := ⟨fun f g => res_comm f g⟩
  isTateNondegenerate := resForm_isTateNondegenerate

/-- Test (BD 4.2.13, the example `Q ⊗ Kₓ` with the form `Res( , )`, in its simplest case
`k((t))`, `Res(f g dt)`): the d-lattice `L₋ = t⁻¹k[t⁻¹]` is Lagrangian, but it is not open, so it
is not a Lagrangian lattice: the lattice clause of `IsLagrangianLattice` does not follow from
`L^⊥ = L`. -/
theorem isLagrangian_tInvPoly_not_isLagrangianLattice :
    (laurentTateForm k).IsLagrangian tInvPoly ∧
      ¬ (laurentTateForm k).IsLagrangianLattice tInvPoly := by
  refine ⟨?_, fun h => ?_⟩
  · ext g
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    refine ⟨fun h j hj => ?_, fun hg f hf => ?_⟩
    · have : res (single (-1 - j)) g = 0 := h (single (-1 - j)) fun i hi => by
        rw [coeff_single, Pi.single_apply, if_neg (by omega)]
      rwa [res_comm, res_single, sub_sub_cancel] at this
    · refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
      rcases lt_or_ge i 0 with hi | hi
      · rw [hg (-1 - i) (by omega), mul_zero]
      · rw [hf i hi, zero_mul]
  · obtain ⟨M, hM⟩ := exists_tPow_of_isOpen h.1.1 (tInvPoly (k := k)).zero_mem
    have := hM (single (max M 0)) (by rw [sub_zero]; exact single_mem_tPow (le_max_left _ _))
      (max M 0) (le_max_right _ _)
    rw [coeff_single, Pi.single_eq_same] at this
    exact one_ne_zero this

/-- BD 4.2.13's Lagrangian c-lattice `L₊ = k[[t]]` of `k((t))` is a Lagrangian lattice. -/
theorem isLagrangianLattice_tPow_zero : (laurentTateForm k).IsLagrangianLattice (tPow 0) := by
  refine ⟨⟨isOpen_tPow 0, isBounded_tPow 0⟩, ?_⟩
  ext g
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  refine ⟨fun h j hj => ?_, fun hg f hf => res_eq_zero hf (by rwa [neg_zero])⟩
  have : res (single (-1 - j)) g = 0 := h (single (-1 - j)) (single_mem_tPow (by omega))
  rwa [res_comm, res_single, sub_sub_cancel] at this

end TateOrthogonalSanity
