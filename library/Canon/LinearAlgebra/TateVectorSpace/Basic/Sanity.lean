import Canon.LinearAlgebra.TateVectorSpace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UniformSpace.DiscreteUniformity

open Topology TensorProduct

universe u v w

variable {k : Type u} [Field k]

section Tate

/-- Every discrete vector space (in particular a finite-dimensional one with its usual,
discrete, topology; but also an infinite-dimensional one) is a Tate space. -/
theorem isTateVectorSpace_of_discreteUniformity (V : Type v) [AddCommGroup V] [Module k V]
    [UniformSpace V] [DiscreteUniformity V] [IsUniformAddGroup V] : IsTateVectorSpace k V where
  exists_hasBasis_commensurable := ⟨{⊥}, ⟨fun t => by
    simp only [nhds_discrete, Filter.pure_zero, Filter.mem_zero, Set.mem_singleton_iff,
      exists_eq_left, Submodule.bot_coe, Set.singleton_subset_iff]⟩,
    fun U hU U' _ => ⟨∅, by rw [Set.mem_singleton_iff.1 hU]; exact bot_le⟩⟩

/-- Every Tate space has a lattice (an open bounded subspace): Zhu's form of the definition. -/
theorem IsTateVectorSpace.exists_isTateLattice (V : Type v) [AddCommGroup V] [Module k V]
    [UniformSpace V] [IsUniformAddGroup V] [h : IsTateVectorSpace k V] :
    ∃ L : Submodule k V, L.IsTateLattice := by
  obtain ⟨B, hB, hc⟩ := h.exists_hasBasis_commensurable
  obtain ⟨U₀, hU₀, -⟩ := hB.mem_iff.1 Filter.univ_mem
  refine ⟨U₀, U₀.toAddSubgroup.isOpen_of_mem_nhds (g := 0) (hB.mem_of_mem hU₀), fun U hU => ?_⟩
  obtain ⟨U', hU', hsub⟩ := hB.mem_iff.1 (hU.mem_nhds U.zero_mem)
  obtain ⟨S, hS⟩ := hc U₀ hU₀ U' hU'
  exact ⟨S, hS.trans (sup_le_sup_right (fun x hx => hsub hx) _)⟩

end Tate

section Bounded
variable {V : Type v} [AddCommGroup V] [Module k V] [TopologicalSpace V]

/-- The span of a finite set is bounded. -/
theorem Submodule.isBounded_span_finset (S : Finset V) :
    (Submodule.span k (S : Set V)).IsBounded :=
  fun _ _ => ⟨S, le_sup_right⟩

/-- In a discrete space, if the whole space is bounded then it is finite-dimensional. -/
theorem Submodule.finiteDimensional_of_isBounded_top [DiscreteTopology V]
    (h : (⊤ : Submodule k V).IsBounded) : FiniteDimensional k V := by
  obtain ⟨S, hS⟩ := h ⊥ (isOpen_discrete _)
  rw [bot_sup_eq] at hS
  exact Module.finite_def.2 ⟨S, top_le_iff.1 hS⟩

/-- In a discrete space, `0` is a lattice. -/
theorem Submodule.isTateLattice_bot [DiscreteTopology V] : (⊥ : Submodule k V).IsTateLattice :=
  ⟨isOpen_discrete _, fun _ _ => ⟨∅, bot_le⟩⟩

/-- In a discrete space, the whole space is a lattice only if it is finite-dimensional. -/
theorem Submodule.finiteDimensional_of_isTateLattice_top [DiscreteTopology V]
    (h : (⊤ : Submodule k V).IsTateLattice) : FiniteDimensional k V :=
  Submodule.finiteDimensional_of_isBounded_top h.2

/-- If `0` is a lattice, the space is discrete. -/
theorem Submodule.discreteTopology_of_isTateLattice_bot [IsTopologicalAddGroup V]
    (h : (⊥ : Submodule k V).IsTateLattice) : DiscreteTopology V :=
  discreteTopology_of_isOpen_singleton_zero (by simpa only [bot_coe] using h.1)

end Bounded

section Coordinate

/-- In `linearTopologyOf k P`, `P` closed under `⊤` and `⊓`, an open set contains, around
each of its points `a`, a coset `a + N` of some `N` with `P N`. -/
private theorem exists_sub_mem_of_isOpen_linearTopologyOf {M : Type w} [AddCommGroup M]
    [Module k M] {P : Submodule k M → Prop} {u : Set M}
    (hu : IsOpen[Submodule.linearTopologyOf k P] u) {a : M} (ha : a ∈ u) (htop : P ⊤)
    (hinf : ∀ L₁ L₂, P L₁ → P L₂ → P (L₁ ⊓ L₂)) : ∃ N, P N ∧ ∀ x, x - a ∈ N → x ∈ u := by
  induction hu generalizing a with
  | basic s hs =>
    obtain ⟨L, hL, m, rfl⟩ := hs
    refine ⟨L, hL, fun x hx => ?_⟩
    have := L.add_mem hx ha
    rwa [sub_add_sub_cancel] at this
  | univ => exact ⟨⊤, htop, fun _ _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨N₁, h₁, hs₁⟩ := ihs ha.1
    obtain ⟨N₂, h₂, hs₂⟩ := iht ha.2
    exact ⟨N₁ ⊓ N₂, hinf _ _ h₁ h₂, fun x hx => ⟨hs₁ x hx.1, hs₂ x hx.2⟩⟩
  | sUnion S _ ih =>
    obtain ⟨s, hs, has⟩ := ha
    obtain ⟨N, hN, hsub⟩ := ih s hs has
    exact ⟨N, hN, fun x hx => ⟨s, hs, hsub x hx⟩⟩

/-- Commensurability of subsets is an equivalence relation. -/
theorem Set.commensurable_equivalence (I : Type w) : Equivalence (@Set.Commensurable I) := by
  refine ⟨fun A => ⟨by simp only [_root_.sdiff_self, bot_eq_empty, finite_empty],
    by simp only [_root_.sdiff_self, bot_eq_empty, finite_empty]⟩, fun h => ⟨h.2, h.1⟩,
    fun {A B C} h₁ h₂ =>
    ⟨(h₁.1.union h₂.1).subset fun x hx => ?_, (h₂.2.union h₁.2).subset fun x hx => ?_⟩⟩
  · by_cases hb : x ∈ B
    exacts [Or.inr ⟨hb, hx.2⟩, Or.inl ⟨hx.1, hb⟩]
  · by_cases hb : x ∈ B
    exacts [Or.inr ⟨hb, hx.2⟩, Or.inl ⟨hx.1, hb⟩]

/-- In `k((ℕ, 𝒜))` for `𝒜` the class of finite subsets, the basis vector `e₀` lies in the space
but the constant series `∑ eᵢ` does not. -/
theorem coordinateTateSpace_empty_single_mem_const_not_mem :
    Pi.single 0 1 ∈ coordinateTateSpace k ℕ ∅ ∧
      (fun _ => 1 : ℕ → k) ∉ coordinateTateSpace k ℕ ∅ := by
  refine ⟨⟨{0}, ⟨by simp only [Set.sdiff_empty, Set.finite_singleton],
    by simp only [Set.mem_empty_iff_false, not_false_eq_true, Set.sdiff_singleton_eq_self,
      Set.finite_empty]⟩, Pi.support_single_subset⟩, ?_⟩
  rintro ⟨A, ⟨hA, -⟩, hsupp⟩
  rw [Function.support_const one_ne_zero] at hsupp
  have hA' : A.Finite := by simpa only [Set.sdiff_empty] using hA
  exact Set.infinite_univ (hA'.subset hsupp)

/-- For `𝒜` the class of finite subsets, `k((I, 𝒜))` is discrete: `{0} = k[[∅]]` is open. -/
theorem coordinateTateSpace_empty_isOpen_singleton_zero (I : Type w) :
    IsOpen ({0} : Set (CoordinateTateSpace k I ∅)) := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem
    ⟨⊥, ⟨∅, ⟨by simp only [sdiff_self, Set.bot_eq_empty, Set.finite_empty],
      by simp only [sdiff_self, Set.bot_eq_empty, Set.finite_empty]⟩, fun f hf => ?_⟩, 0, ?_⟩
  · exact (Submodule.mem_bot k (M := CoordinateTateSpace k I ∅)).2
      (Subtype.ext (Function.support_eq_empty_iff.1 (Set.subset_empty_iff.1 hf)))
  · ext x
    simp only [Set.mem_singleton_iff, sub_zero, Submodule.mem_bot, Set.ofPred_eq_eq_singleton]

/-- `k((t)) = k((ℤ, [ℕ]))` is not discrete: `{0}` is not open, since every neighbourhood of `0`
contains some `k[[A]]` with `A` commensurable with `ℕ`, hence nonempty. -/
theorem CoordinateTateSpace.not_isOpen_singleton_zero_Ici :
    ¬ IsOpen ({0} : Set (CoordinateTateSpace k ℤ (Set.Ici 0))) := by
  intro h
  obtain ⟨N, ⟨A, hA, hN⟩, hsub⟩ := exists_sub_mem_of_isOpen_linearTopologyOf h
    (Set.mem_singleton 0) ⟨Set.Ici 0,
      ⟨by simp only [sdiff_self, Set.bot_eq_empty, Set.finite_empty],
      by simp only [sdiff_self, Set.bot_eq_empty, Set.finite_empty]⟩, fun _ _ => trivial⟩
    fun L₁ L₂ ⟨A₁, h₁, hL₁⟩ ⟨A₂, h₂, hL₂⟩ => ⟨A₁ ∩ A₂,
      ⟨h₁.1.subset (Set.sdiff_subset_sdiff_left Set.inter_subset_left),
        (h₁.2.union h₂.2).subset fun x hx => by
          by_cases hx₁ : x ∈ A₁
          exacts [Or.inr ⟨hx.1, fun hx₂ => hx.2 ⟨hx₁, hx₂⟩⟩, Or.inl ⟨hx.1, hx₁⟩]⟩,
      fun f hf => ⟨hL₁ f (hf.trans Set.inter_subset_left),
        hL₂ f (hf.trans Set.inter_subset_right)⟩⟩
  obtain ⟨i, hi⟩ := ((Set.Ici_infinite (0 : ℤ)).sdiff hA.2).nonempty
  have hiA : i ∈ A := not_not.1 fun h' => hi.2 ⟨hi.1, h'⟩
  have h1 := Set.mem_singleton_iff.1 (hsub (CoordinateTateSpace.single k (Set.Ici 0) i) (by
    rw [sub_zero]
    exact hN _ (Pi.support_single_subset.trans (Set.singleton_subset_iff.2 hiA))))
  have h2 := congrArg (fun g : coordinateTateSpace k ℤ (Set.Ici 0) => (g : ℤ → k) i) h1
  change (Pi.single i (1 : k) : ℤ → k) i = (0 : ℤ → k) i at h2
  simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at h2

/-- For `𝒜` the class of finite subsets, the standard basis of the discrete space `I →₀ k` is a
topological basis: `k((I, 𝒜))` is the space of finitely supported functions, discrete. -/
theorem Module.isTateBasis_finsupp_single (I : Type w) [DecidableEq I] :
    letI : TopologicalSpace (I →₀ k) := ⊥
    Module.IsTateBasis k (∅ : Set I) fun i => Finsupp.single i (1 : k) := by
  let _ : TopologicalSpace (I →₀ k) := ⊥
  have : DiscreteTopology (I →₀ k) := ⟨rfl⟩
  have : DiscreteTopology (CoordinateTateSpace k I ∅) :=
    discreteTopology_of_isOpen_singleton_zero (coordinateTateSpace_empty_isOpen_singleton_zero I)
  have hfin (f : coordinateTateSpace k I ∅) : (Function.support (f : I → k)).Finite := by
    obtain ⟨A, hA, hf⟩ := f.2
    exact (by simpa only [Set.sdiff_empty] using hA.1 : A.Finite).subset hf
  let e : CoordinateTateSpace k I ∅ ≃ₗ[k] (I →₀ k) :=
    { toFun f := Finsupp.ofSupportFinite _ (hfin f)
      invFun g := (⟨g, g.support, ⟨by simp only [Set.sdiff_empty, Finset.finite_toSet],
        by simp only [Set.empty_sdiff, Set.finite_empty]⟩, (Finsupp.fun_support_eq g).le⟩ :
        coordinateTateSpace k I ∅)
      map_add' f g := by ext; rfl
      map_smul' c f := by ext; rfl
      left_inv f := rfl
      right_inv g := by ext; rfl }
  refine ⟨{ e with continuous_toFun := continuous_of_discreteTopology
                   continuous_invFun := continuous_of_discreteTopology }, fun i => ?_⟩
  ext j
  change (Pi.single i 1 : I → k) j = _
  simp only [Pi.single_apply, eq_comm, Finsupp.single_apply]

/-- Non-example: for the indiscrete topology on `ℕ →₀ k`, the standard basis is not a topological
basis for the class of finite subsets: the algebraic isomorphism with the discrete `k((ℕ, 𝒜))` is
not a homeomorphism. -/
theorem Module.not_isTateBasis_finsupp_single_indiscrete :
    letI : TopologicalSpace (ℕ →₀ k) := ⊤
    ¬ Module.IsTateBasis k (∅ : Set ℕ) fun i => Finsupp.single i (1 : k) := by
  let _ : TopologicalSpace (ℕ →₀ k) := ⊤
  rintro ⟨φ, -⟩
  have h := φ.toHomeomorph.isOpenMap _ (coordinateTateSpace_empty_isOpen_singleton_zero ℕ)
  have h0 : (φ.toHomeomorph : CoordinateTateSpace k ℕ ∅ → ℕ →₀ k) 0 = 0 := map_zero φ
  rw [Set.image_singleton, h0] at h
  rcases (TopologicalSpace.isOpen_top_iff _).1 h with h | h
  · exact Set.singleton_ne_empty _ h
  · have := Set.eq_univ_iff_forall.1 h (Finsupp.single 0 (1 : k))
    simp only [Set.mem_singleton_iff, Finsupp.single_eq_zero, one_ne_zero] at this

end Coordinate

section Dual
variable (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- Each evaluation hyperplane `{f | f v = 0}` is open in `V*` (`span {v}` is bounded): the topology
of `V*` is finer than pointwise convergence. -/
theorem Module.TateDual.isOpen_setOf_apply_eq_zero (v : V) :
    IsOpen {f : Module.TateDual k V | (show Module.topDual k V from f).1 v = 0} := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨LinearMap.ker
    ((Module.Dual.eval k V v).comp (Module.topDual k V).subtype),
    ⟨_, Submodule.isBounded_span_finset {v}, fun f hf => ?_⟩, 0, ?_⟩
  · exact hf v (Submodule.subset_span (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))
  · ext f
    simp only [sub_zero]
    rfl

/-- If `V` is bounded in itself (e.g. linearly compact), its dual is discrete: `{0} = V^⊥` is
open. -/
theorem Module.TateDual.isOpen_singleton_zero_of_isBounded_top
    (h : (⊤ : Submodule k V).IsBounded) : IsOpen ({0} : Set (Module.TateDual k V)) := by
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨⊥, ⟨⊤, h, fun f hf => ?_⟩, 0, ?_⟩
  · exact (Submodule.mem_bot k (M := Module.TateDual k V)).2
      (Subtype.ext (LinearMap.ext fun v => hf v trivial))
  · ext f
    simp only [sub_zero, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact (Submodule.mem_bot k).symm

/-- The dual of an infinite-dimensional discrete space is not discrete: `{0}` is not open in `V*`,
since every `P^⊥` (`P` bounded, i.e. finite-dimensional) contains a nonzero functional. -/
theorem Module.TateDual.not_isOpen_singleton_zero_of_discreteTopology [DiscreteTopology V]
    (hV : ¬ FiniteDimensional k V) : ¬ IsOpen ({0} : Set (Module.TateDual k V)) := by
  intro h
  obtain ⟨N, ⟨P, hP, hN⟩, hsub⟩ := exists_sub_mem_of_isOpen_linearTopologyOf h
    (Set.mem_singleton 0) ⟨⊥, fun _ _ => ⟨∅, bot_le⟩, fun _ _ => trivial⟩
    fun L₁ L₂ ⟨P₁, h₁, hL₁⟩ ⟨P₂, h₂, hL₂⟩ => ⟨P₁ ⊔ P₂, fun U hU => by
        classical
        obtain ⟨S₁, hS₁⟩ := h₁ U hU
        obtain ⟨S₂, hS₂⟩ := h₂ U hU
        refine ⟨S₁ ∪ S₂, sup_le (hS₁.trans (sup_le_sup_left (Submodule.span_mono ?_) _))
          (hS₂.trans (sup_le_sup_left (Submodule.span_mono ?_) _))⟩ <;>
            simp only [Finset.coe_union, Set.subset_union_left, Set.subset_union_right],
      fun f hf => ⟨hL₁ f fun v hv => hf v (le_sup_left (a := P₁) hv),
        hL₂ f fun v hv => hf v (le_sup_right (a := P₁) hv)⟩⟩
  obtain ⟨S, hS⟩ := hP ⊥ (isOpen_discrete _)
  rw [bot_sup_eq] at hS
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ Submodule.span k (S : Set V) := by
    by_contra! hall
    exact hV (Module.finite_def.2 ⟨S, top_le_iff.1 fun v _ => hall v⟩)
  obtain ⟨f, hfv, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  let g : Module.TateDual k V :=
    (⟨f, show f ∈ Module.topDual k V from isOpen_discrete _⟩ : Module.topDual k V)
  have h1 := Set.mem_singleton_iff.1 (hsub g (by
    rw [sub_zero]
    refine hN _ fun w hw => ?_
    have := Submodule.mem_map_of_mem (f := f) (hS hw)
    rwa [hf, Submodule.mem_bot] at this))
  exact hfv (congrArg (fun g : Module.topDual k V => g.1 v) h1)

end Dual

section Completed
variable (V : Type v) [AddCommGroup V] [Module k V] [TopologicalSpace V]
  (R : Type w) [CommRing R] [Algebra k R]

/-- If `0` is a lattice (`V` discrete), an element of `V ⊗̂ R` is determined by its component at
`L = 0`: the compatibility of the family is part of the definition. -/
theorem TensorProduct.completedTate.eq_zero_of_apply_bot (h : (⊥ : Submodule k V).IsTateLattice)
    (x : TensorProduct.completedTate k V R) (hx : x.1 ⟨⊥, h⟩ = 0) : x = 0 := by
  have hc : ∀ L L' : {L : Submodule k V // L.IsTateLattice}, ∀ h : L.1 ≤ L'.1,
      (Submodule.factor h).baseChange R (x.1 L) = x.1 L' := x.2
  refine Subtype.ext (funext fun L => ?_)
  rw [← hc ⟨⊥, h⟩ L bot_le, hx, map_zero]
  rfl

/-- The canonical image of `r ⊗ v`, the family `L ↦ r ⊗ (v mod L)`, lies in `V ⊗̂ R`: the
transition maps are the quotient maps `V/L → V/L'`. -/
theorem TensorProduct.completedTate.tmul_mkQ_mem (r : R) (v : V) :
    (fun L : {L : Submodule k V // L.IsTateLattice} => r ⊗ₜ[k] L.1.mkQ v) ∈
      TensorProduct.completedTate k V R :=
  fun L L' h => by simp only [LinearMap.baseChange_tmul, Submodule.factor_mk]

end Completed

section Rigid

/-- In a finite discrete group every subgroup is rigid (every homomorphism is isolated). -/
theorem Subgroup.isRigid_of_finite {G : Type v} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Finite G] (Γ : Subgroup G) : Γ.IsRigid := by
  rw [Subgroup.IsRigid, nhds_discrete, Filter.eventually_pure]
  intro σ' hσ'
  exact ⟨1, fun γ => by simp only [hσ', one_mul, inv_one, mul_one]⟩

/-- The additive group `ℝ` (as a subgroup of itself) is not rigid: `x ↦ c x` for `c → 1` are
nearby homomorphisms not conjugate to the identity. -/
theorem Subgroup.not_isRigid_top_real : ¬ (⊤ : Subgroup (Multiplicative ℝ)).IsRigid := by
  intro h
  let σ : ℝ → ((⊤ : Subgroup (Multiplicative ℝ)) →* Multiplicative ℝ) := fun c =>
    { toFun := fun x => Multiplicative.ofAdd (c * Multiplicative.toAdd x.1)
      map_one' := by simp only [OneMemClass.coe_one, toAdd_one, mul_zero, ofAdd_zero]
      map_mul' := fun x y => by simp only [coe_mul, toAdd_mul, mul_add, ofAdd_add] }
  have hσ : Filter.Tendsto (fun c => ⇑(σ c)) (𝓝 1)
      (𝓝 (Subtype.val : (⊤ : Subgroup (Multiplicative ℝ)) → Multiplicative ℝ)) := by
    refine tendsto_pi_nhds.2 fun x => ?_
    have := (continuous_mul_const (Multiplicative.toAdd x.1)).tendsto (1 : ℝ)
    rw [one_mul] at this
    exact this
  have h1 : ∀ᶠ c : ℝ in 𝓝 1, c = 1 := (hσ.eventually h).mono fun c hc => by
    obtain ⟨g, hg⟩ := hc (σ c) rfl
    have := hg ⟨Multiplicative.ofAdd 1, trivial⟩
    rw [mul_comm g, mul_inv_cancel_right] at this
    simpa only [MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_one, σ] using
      congrArg Multiplicative.toAdd this
  obtain ⟨c, hc1, hc2⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  exact (Set.mem_Ioi.1 hc2).ne' hc1

end Rigid
