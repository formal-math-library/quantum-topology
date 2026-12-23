import Canon.Manifold3.LinkingPairing
import Canon.Manifold.LinkingForm.Sanity
import Canon.Lemmas.AlgebraicTopology.LinkingRecipe
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.SingularHomology.Basic
import Canon.Manifold.Orientation.Euclidean
import Canon.Topology.ThreeManifold.QuantumInvariant.Basic

namespace Manifold3.LinkingPairingSanity

open scoped Manifold
open CategoryTheory AlgebraicTopology Manifold Manifold.LinkingFormSanity

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- Domain. The recipe has values on manifolds of dimension three only. -/
theorem finrank_eq_three_of_isValue (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingPairing.IsValue o α β q) :
    Module.finrank ℝ E = 3 :=
  h.1

/-- The value in Bockstein form: a value of the recipe on `α` and `β` is the class of `γ(a)`,
for a cycle `a` representing `α` and a rational cochain `γ` whose coboundary is an integral
cochain: the dual cocycle of the recipe. -/
theorem exists_eval_of_isValue (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingPairing.IsValue o α β q) :
    ∃ (a : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).cycles 1)
      (η : singularCochain N ℤ 2) (γ : singularCochain N ℚ 1),
      ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).homologyπ 1).hom a = α ∧
      (∀ σ, singularCoboundary ℤ N ℚ 1 γ σ = (η σ : ℚ)) ∧
      q = ((singularChainEval ℤ 1 γ
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a) : ℚ) :
            AddCircle (1 : ℚ)) := by
  obtain ⟨-, a, b, n, F, K, μ, η, γ, ha, hb, hn, hF, -, -, -, -, -, -, hγ, rfl⟩ := h
  refine ⟨a, η, γ, ha, hγ, ?_⟩
  have h1 := intCast_singularChainEval_eq_mul η γ hγ F _ n hF
  rw [h1, mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hn)]

/-- Property. A value of the recipe on `α` and `β` is killed by every integer that kills `α`:
it is the class of a fraction whose denominator divides the order of `α`. -/
theorem zsmul_eq_zero_of_isValue (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingPairing.IsValue o α β q) (m : ℤ) (hm : m • α = 0) :
    m • q = 0 := by
  obtain ⟨a, η, γ, rfl, hγ, rfl⟩ := exists_eval_of_isValue o α β q h
  exact zsmul_coe_singularChainEval_eq_zero η γ hγ a m hm

/-- Value. The recipe gives zero when the first class is zero. -/
theorem eq_zero_of_isValue_zero_left (o : Orientation I N)
    (β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingPairing.IsValue o 0 β q) : q = 0 := by
  have h1 := zsmul_eq_zero_of_isValue o 0 β q h 1 (by simp)
  simpa using h1

/-- Value. On a manifold of dimension three, zero is a value of the recipe on the zero class
and itself, compact or not: the zero chain bounds, and the zero cocycle is dual to it. -/
theorem isValue_zero (o : Orientation I N) (hE : Module.finrank ℝ E = 3) :
    IsLinkingPairing.IsValue o
      (0 : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) 0 0 :=
  ⟨hE, 0, 0, 1, 0, ∅, 0, 0, 0, map_zero _, map_zero _, one_ne_zero, by simp, isCompact_empty,
    fun x hx => absurd hx (Set.notMem_empty x), by rw [map_zero]; exact Submodule.zero_mem _,
    fun x hx => absurd hx (Set.notMem_empty x), fun c _ => by simp, fun φ => by simp,
    fun σ => by simp, by simp⟩

/-- Domain. The recipe has values only when the first class is a torsion class: a multiple of
a curve representing it bounds. -/
theorem isOfFinAddOrder_of_isValue (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingPairing.IsValue o α β q) : IsOfFinAddOrder α := by
  obtain ⟨-, a, b, n, F, K, μ, η, γ, rfl, -, hn, hF, -⟩ := h
  have h1 := zsmul_homologyπ_eq_zero_of_d_eq a n F hF
  refine isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨n, hn, h1⟩

/-- Property. Reversing the orientation changes the sign of the values of the recipe: if `q`
is a value for the orientation `o`, and `o'` is opposite to `o` on every tangent space, then
`-q` is a value for `o'`. -/
theorem isValue_neg_of_toFun_eq_neg {o o' : Orientation I N}
    (ho : ∀ x, o'.toFun x = -o.toFun x)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingPairing.IsValue o α β q) :
    IsLinkingPairing.IsValue o' α β (-q) := by
  obtain ⟨h1, a, b, n, F, K, μ, η, γ, ha, hb, hn, hF, hK, hKi, hμ, hμl, hηK, hcap, hγ, rfl⟩ := h
  have hneg : ∀ (k : ℕ) (ξ : singularCochain N ℤ k) (c : singularChain N k),
      Finsupp.linearCombination ℤ (-ξ) c = -Finsupp.linearCombination ℤ ξ c := by
    intro k ξ c
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp [Finsupp.sum]
  refine ⟨h1, a, b, n, F, K, -μ, -η, -γ, ha, hb, hn, hF, hK, hKi, ?_,
    fun x hx => (hμl x hx).neg_of_toFun_eq_neg (ho x), fun c hc => ?_, fun φ => ?_,
    fun σ => ?_, ?_⟩
  · rw [map_neg]
    exact Submodule.neg_mem _ hμ
  · rw [hneg, hηK c hc, neg_zero]
  · have h4 : cochainCup (LinearMap.mul ℤ ℤ) 1 2 φ (-η) =
        -cochainCup (LinearMap.mul ℤ ℤ) 1 2 φ η := map_neg _ _
    rw [hcap φ, h4, hneg, map_neg, neg_neg]
  · rw [map_neg, Pi.neg_apply, hγ σ, Pi.neg_apply, Int.cast_neg]
  · rw [map_neg, LinearMap.neg_apply, Int.cast_neg, neg_div, AddCircle.coe_neg]

/-- Property. Reversing the orientation changes the sign of the values of the recipe: `q` is a
value for the opposite orientation `-o` exactly when `-q` is a value for `o`. -/
theorem isValue_neg_iff (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) :
    IsLinkingPairing.IsValue (-o) α β q ↔ IsLinkingPairing.IsValue o α β (-q) := by
  constructor
  · intro h
    exact isValue_neg_of_toFun_eq_neg (o := -o) (o' := o)
      (fun x => (neg_neg (o.toFun x)).symm) α β q h
  · intro h
    have h1 := isValue_neg_of_toFun_eq_neg (o := o) (o' := -o) (fun x => rfl) α β (-q) h
    rwa [neg_neg] at h1

/-- The recipe and the linking form.  A value `λ(β, α)` of the linking form of a closed
oriented 3-manifold, the cup product form on the Poincaré duals, is a value of the recipe on
`α` and `β`: the compact set is the whole manifold, with a fundamental cycle. -/
theorem isValue_of_isLinkingValue (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q : AddCircle (1 : ℚ)) (h : IsLinkingValue o (k := 1) β α q) :
    IsLinkingPairing.IsValue o α β q := by
  have hα := (mem_torsion_of_isLinkingValue o β α q h).2
  have := h.2.1
  have := h.2.2.1
  obtain ⟨μ, η, γ, b', c, hμ, hγ, hb', hc, hcy, rfl⟩ :=
    exists_kronecker_of_isLinkingValue o β α q h
  obtain ⟨a, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) 1 α
  obtain ⟨n, hn0, hn⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 hα
  obtain ⟨F, hF⟩ := exists_d_eq_zsmul_iCycles a n hn
  obtain ⟨k1, k2, k3, k4, k5⟩ := hμ.isLocalCycleAt_univ
  refine ⟨hμ.1, a, c, n, F, Set.univ, μ, η, γ, rfl, hcy, hn0, hF, k1, k2, k3, k4, k5 _ η, hc,
    hγ, ?_⟩
  have h1 := intCast_singularChainEval_eq_mul η γ hγ F _ n hF
  have h2 : (b' : singularCochain N (AddCircle (1 : ℚ)) 1) =
      fun σ => QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (γ σ) := funext hb'
  rw [singularCohomologyB.kronecker_mk_homologyπ, h2, singularChainEval_comp_addMonoidHom, h1,
    mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hn0)]
  rfl

/-- The recipe and the linking form.  On a closed oriented 3-manifold, where the linking form
has a value `λ(α, β)`, every value of the recipe on `α` and `β` is that value: the choices of
the curves, of the integer, of the surface, of the compact set, of the chain that represents the
orientation along it and of the dual cocycle do not matter. -/
theorem eq_of_isValue_of_isLinkingValue (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q q' : AddCircle (1 : ℚ)) (h : IsLinkingPairing.IsValue o α β q)
    (h' : IsLinkingValue o (k := 1) α β q') : q = q' := by
  obtain ⟨hn3, a, b, n, F, K, μ, η, γ, rfl, rfl, hn, hF, hK, hKi, hμ, hμl, hηK, hcap, hγ,
    rfl⟩ := h
  have := h'.1
  have := h'.2.1
  have := h'.2.2.1
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hn3]; norm_num)
  obtain ⟨-, -, -, -, -, μ₁, α₁, α₁', γ₁, γ₁', c₁, c₁', hμ₁, hγ₁, hγ₁', hc₁, hcy₁, -⟩ := id h'
  obtain ⟨b₁, hb₁⟩ := exists_singularCocycles_eq_coe α₁ γ₁ hγ₁
  obtain ⟨bψ, hbψ⟩ := exists_singularCocycles_eq_coe η γ hγ
  obtain ⟨-, -, k3, k4, -⟩ := hμ₁.isLocalCycleAt_univ
  -- the value of the linking form, as a pairing with the class of `b`
  have v7 := eq_kronecker_of_isLinkingValue o _ _ q' h' μ₁ α₁ γ₁ b₁ c₁ hμ₁ hγ₁
    (fun σ => congrFun hb₁ σ) hc₁ hcy₁
  rw [singularCohomologyB.kronecker_mk_homologyπ] at v7
  -- the class of `b` is the cap product of `η` with `μ`
  have v6 := singularChainEval_eq_linearCombination_cochainCup η μ _ hcap
    (b₁ : singularCochain N (AddCircle (1 : ℚ)) 1)
  -- the two chains represent the orientation along `K`
  have hη := mem_singularCocycles_of_singularCoboundary_eq η γ hγ
  have v5 := linearCombination_eq_of_isLocalCycleAt (o := o) hn3 hK hKi hμ hμl
    (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.subset_univ K)) _ k3)
    (fun x _ => k4 x (Set.mem_univ x))
    (cochainCup_mem_singularCocycles (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip b₁.2 hη)
    (fun u hu => linearCombination_cochainCup_eq_zero_of_mem_singularChainsIn η hηK _ u hu)
  -- symmetry on the fundamental cycle
  have v4 := linearCombination_cochainCup_symm μ₁ hμ₁.boundary_eq_zero η α₁ γ γ₁ bψ b₁ hγ hγ₁
    (fun σ => congrFun hbψ σ) (fun σ => congrFun hb₁ σ)
  -- the class of `c₁` is the class of `a`
  have v3 := singularChainEval_eq_linearCombination_cochainCup α₁ μ₁ _ hc₁
    (bψ : singularCochain N (AddCircle (1 : ℚ)) 1)
  have v2 : singularChainEval ℤ 1 (bψ : singularCochain N (AddCircle (1 : ℚ)) 1)
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a) =
      singularChainEval ℤ 1 (bψ : singularCochain N (AddCircle (1 : ℚ)) 1)
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom c₁) := by
    rw [← singularCohomologyB.kronecker_mk_homologyπ,
      ← singularCohomologyB.kronecker_mk_homologyπ, hcy₁]
  have h1 := intCast_singularChainEval_eq_mul η γ hγ F _ n hF
  have h2 : (bψ : singularCochain N (AddCircle (1 : ℚ)) 1) =
      fun σ => QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (γ σ) := hbψ
  have v1 : (((singularChainEval ℤ 2 η F : ℤ) / n : ℚ) : AddCircle (1 : ℚ)) =
      singularChainEval ℤ 1 (bψ : singularCochain N (AddCircle (1 : ℚ)) 1)
        (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a) := by
    rw [h2, singularChainEval_comp_addMonoidHom, h1,
      mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hn)]
    rfl
  have hsign : ((-1 : ℤ) ^ (1 + 1)) • Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip 1 (1 + 1)
        (bψ : singularCochain N (AddCircle (1 : ℚ)) 1) α₁) μ₁ =
      Finsupp.linearCombination ℤ
        (cochainCup (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip 1 (1 + 1)
          (bψ : singularCochain N (AddCircle (1 : ℚ)) 1) α₁) μ₁ := by
    norm_num
  rw [v1, v2, v3, ← hsign, ← v4, v7, v6]
  exact v5.symm

/-- The recipe and the linking form.  Where the linking form of a closed oriented 3-manifold
has a value `λ(α, β)`, the recipe has exactly this value on `α` and `β`. -/
theorem isValue_iff_of_isLinkingValue (o : Orientation I N)
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))
    (q₀ : AddCircle (1 : ℚ)) (h : IsLinkingValue o (k := 1) α β q₀) (q : AddCircle (1 : ℚ)) :
    IsLinkingPairing.IsValue o α β q ↔ q = q₀ :=
  ⟨fun hq => eq_of_isValue_of_isLinkingValue o α β q q₀ hq h,
    fun hq => hq ▸ isValue_of_isLinkingValue o α β q₀ ((isLinkingValue_comm o α β q₀).1 h)⟩

/-- Uniqueness. A 3-manifold with an orientation has at most one linking pairing. -/
theorem isLinkingPairing_unique (o : Orientation I N)
    (L L' : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ))
    (h : IsLinkingPairing o L) (h' : IsLinkingPairing o L') : L = L' := by
  ext α β
  exact (h' α β _).1 ((h α β _).2 rfl)

/-- The linking pairing and the linking form.  A bi-additive map on the torsion subgroup of
`H_1(N; ℤ)` whose values are the values of the linking form of the closed oriented 3-manifold
`N`, the cup product form on the Poincaré duals, is the linking pairing of `N`. -/
theorem isLinkingPairing_of_forall_isLinkingValue (o : Orientation I N)
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ))
    (h : ∀ α β : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
      IsLinkingValue o (k := 1)
        (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) β (L α β)) :
    IsLinkingPairing o L :=
  fun α β q => isValue_iff_of_isLinkingValue o α β (L α β) (h α β) q

/-- The linking pairing and the linking form.  The linking pairing takes the values of the
linking form: if `q` is a value `λ(α, β)` of the linking form, then `L α β = q`. -/
theorem apply_eq_of_isLinkingValue (o : Orientation I N)
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ))
    (hL : IsLinkingPairing o L)
    (α β : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)))
    (q : AddCircle (1 : ℚ))
    (h : IsLinkingValue o (k := 1)
      (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) β q) :
    L α β = q :=
  ((isValue_iff_of_isLinkingValue o α β q h (L α β)).1 ((hL α β _).2 rfl))

/-- Existence and bilinearity. If the linking form of a closed oriented 3-manifold has a value
on every pair of torsion classes, then the manifold has a linking pairing: the values of the
recipe are additive in each class. -/
theorem exists_isLinkingPairing_of_forall_exists_isLinkingValue (o : Orientation I N)
    (h : ∀ α β : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
      ∃ q, IsLinkingValue o (k := 1)
        (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) β q) :
    ∃ L, IsLinkingPairing o L := by
  choose f hf using h
  have hr : ∀ α β β', f α (β + β') = f α β + f α β' := fun α β β' =>
    isLinkingValue_add_right o _ _ _ _ _ _ (hf α β) (hf α β') (hf α (β + β'))
  have hl : ∀ α α' β, f (α + α') β = f α β + f α' β := fun α α' β =>
    isLinkingValue_add_left o _ _ _ _ _ _ (hf α β) (hf α' β) (hf (α + α') β)
  exact ⟨AddMonoidHom.mk' (fun α => AddMonoidHom.mk' (f α) (hr α))
    (fun α α' => AddMonoidHom.ext fun β => hl α α' β),
    isLinkingPairing_of_forall_isLinkingValue o _ fun α β => hf α β⟩

/-- Property. Reversing the orientation changes the sign of the linking pairing. -/
theorem isLinkingPairing_neg (o : Orientation I N)
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ))
    (h : IsLinkingPairing o L) : IsLinkingPairing (-o) (-L) := by
  intro α β q
  rw [isValue_neg_iff, h α β (-q), AddMonoidHom.neg_apply, AddMonoidHom.neg_apply,
    neg_eq_iff_eq_neg]

/-- Domain. A manifold with a linking pairing has dimension three. -/
theorem finrank_eq_three_of_isLinkingPairing (o : Orientation I N)
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ))
    (h : IsLinkingPairing o L) : Module.finrank ℝ E = 3 :=
  ((h 0 0 _).2 rfl).1

/-- Example, compact or not. On a manifold of dimension three whose first homology group is
trivial, the zero map is the linking pairing. -/
theorem isLinkingPairing_zero_of_subsingleton (o : Orientation I N)
    (hE : Module.finrank ℝ E = 3)
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))] :
    IsLinkingPairing o 0 := by
  intro α β q
  have hα : (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) = 0 := Subsingleton.elim _ _
  have hβ : (β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) = 0 := Subsingleton.elim _ _
  rw [hα, hβ]
  exact ⟨fun h => eq_zero_of_isValue_zero_left o 0 q h, fun h => h ▸ isValue_zero o hE⟩

end General

section Sphere

/-- Value. On the 3-sphere with its standard orientation every value of the recipe is zero, and
zero is a value: the first homology group of the sphere is trivial. -/
theorem isValue_sphere_iff
    (α β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (q : AddCircle (1 : ℚ)) :
    IsLinkingPairing.IsValue (sphereOrientation 3) α β q ↔ q = 0 :=
  isValue_iff_of_isLinkingValue _ α β 0 ((isLinkingValue_sphere_iff α β 0).2 rfl) q

/-- Example. The zero map is the linking pairing of the 3-sphere. -/
theorem isLinkingPairing_sphere :
    IsLinkingPairing (N := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (sphereOrientation 3)
      0 :=
  fun α β q => isValue_sphere_iff α β q

/-- Non-example. The 2-sphere has no linking pairing: the pairing belongs to dimension
three. -/
theorem not_isLinkingPairing_sphere_two
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) →+ AddCircle (1 : ℚ)) :
    ¬ IsLinkingPairing (sphereOrientation 2) L := by
  intro h
  have h1 := finrank_eq_three_of_isLinkingPairing _ L h
  rw [finrank_euclideanSpace_fin] at h1
  omega

end Sphere

section Euclidean

/-- Example, not compact. The zero map is the linking pairing of Euclidean 3-space with its
standard orientation: the first homology group of a contractible space is trivial. -/
theorem isLinkingPairing_euclidean : IsLinkingPairing (Orientation.euclidean 3) 0 := by
  have := subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ))
    one_ne_zero (EuclideanSpace ℝ (Fin 3))
  exact isLinkingPairing_zero_of_subsingleton _ finrank_euclideanSpace_fin

end Euclidean

section Projective

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Value. Real projective three-space is the quotient of the unit quaternions by `±1`, with the
orientation coming from the sphere; its first homology group has two elements.  On the non-zero
class `g` and itself the recipe has the value `1/2` and no other. -/
theorem isValue_projective_iff
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))
    (hg : g ≠ 0) (q : AddCircle (1 : ℚ)) :
    IsLinkingPairing.IsValue projectiveOrientation g g q ↔
      q = ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
  isValue_iff_of_isLinkingValue _ g g _ ((isLinkingValue_projective_iff g hg _).2 rfl) q

/-- Example. Real projective three-space has a linking pairing. -/
theorem exists_isLinkingPairing_projective :
    ∃ L, IsLinkingPairing (N := SphereQuotient Quaternion.signSubgroup) projectiveOrientation
      L := by
  refine exists_isLinkingPairing_of_forall_exists_isLinkingValue _ fun α β => ?_
  obtain ⟨g, hg, huniq⟩ := (Nat.card_eq_two_iff' (0 : ((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))).1 card_homology_one_projective
  have key : ∀ y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)), ∃ a : ℕ, y = a • g := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, zero_nsmul]⟩
    · exact ⟨1, by rw [one_nsmul]; exact huniq y hy⟩
  obtain ⟨a, ha⟩ := key α
  obtain ⟨b, hb⟩ := key β
  refine ⟨(a * b) • ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)), ?_⟩
  rw [ha, hb]
  exact isLinkingValue_nsmul_nsmul _ g g _ a b ((isLinkingValue_projective_iff g hg _).2 rfl)

/-- Value. The linking pairing of real projective three-space takes the value `1/2` on the
non-zero class and itself. -/
theorem apply_self_projective
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.signSubgroup))) →+ AddCircle (1 : ℚ))
    (hL : IsLinkingPairing projectiveOrientation L)
    (g : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup))))
    (hg : g ≠ 0) : L g g = ((2⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
  apply_eq_of_isLinkingValue _ L hL g g _
    ((isLinkingValue_projective_iff _ (fun h => hg (Subtype.ext h)) _).2 rfl)

/-- Non-example. The zero map is not the linking pairing of real projective three-space. -/
theorem not_isLinkingPairing_projective_zero :
    ¬ IsLinkingPairing (N := SphereQuotient Quaternion.signSubgroup) projectiveOrientation 0 := by
  intro h
  have hfin := finite_homology_one_projective
  obtain ⟨g, hg, -⟩ := (Nat.card_eq_two_iff' (0 : ((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.signSubgroup)))).1 card_homology_one_projective
  have h1 := apply_self_projective 0 h ⟨g, isOfFinAddOrder_of_finite g⟩
    (fun h0 => hg (congrArg Subtype.val h0))
  exact AddCircle.coe_inv_two_ne_zero h1.symm

end Projective

section Lens

open Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- Value. The lens space `L(4, 1)` is the quotient of the unit quaternions by the subgroup
`{1, i, -1, -i}`, with the orientation coming from the sphere; its first homology group is cyclic
of order four.  On a class `g` of order four and itself the recipe has the value `1/4` and no
other; in particular not `3/4 = -1/4`: the orientation fixes the sign. -/
theorem isValue_lens_iff
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)))
    (hg : 2 • g ≠ 0) (q : AddCircle (1 : ℚ)) :
    IsLinkingPairing.IsValue (SphereQuotient.orientation Quaternion.quarterSubgroup) g g q ↔
      q = ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
  isValue_iff_of_isLinkingValue _ g g _ ((isLinkingValue_lens_iff g hg _).2 rfl) q

/-- Value. On the multiples `a g` and `b g` of a class `g` of order four of the lens space
`L(4, 1)`, the recipe has the value `ab/4` and no other; so it is `0` when one of the two classes
is zero and the other is `g`. -/
theorem isValue_lens_nsmul_iff
    (g : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)))
    (hg : 2 • g ≠ 0) (a b : ℕ) (q : AddCircle (1 : ℚ)) :
    IsLinkingPairing.IsValue (SphereQuotient.orientation Quaternion.quarterSubgroup) (a • g)
        (b • g) q ↔
      q = (a * b) • ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
  isValue_iff_of_isLinkingValue _ _ _ _ ((isLinkingValue_lens_nsmul_iff g hg a b _).2 rfl) q

/-- Example. The lens space `L(4, 1)` has a linking pairing. -/
theorem exists_isLinkingPairing_lens :
    ∃ L, IsLinkingPairing (N := SphereQuotient Quaternion.quarterSubgroup)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) L := by
  refine exists_isLinkingPairing_of_forall_exists_isLinkingValue _ fun α β => ?_
  have hfin := SphereQuotient.finite_homology_one Quaternion.quarterSubgroup
  obtain ⟨c, -, hord⟩ := exists_cycles_capChain_quarterCarry
  obtain ⟨a, -, ha⟩ := exists_nsmul_eq_of_natCard_le_four card_homology_one_lens_le hord
    (α : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)))
  obtain ⟨b, -, hb⟩ := exists_nsmul_eq_of_natCard_le_four card_homology_one_lens_le hord
    (β : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup)))
  refine ⟨(a * b) • ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)), ?_⟩
  rw [← ha, ← hb]
  exact (isLinkingValue_lens_nsmul_iff _ (hord 2 (by norm_num) (by norm_num)) a b _).2 rfl

/-- Value. The linking pairing of the lens space `L(4, 1)` on the multiples of a class `g` of
order four: `L(a g, b g) = ab/4`. -/
theorem apply_nsmul_nsmul_lens
    (L : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))) →+
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
          (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))) →+ AddCircle (1 : ℚ))
    (hL : IsLinkingPairing (SphereQuotient.orientation Quaternion.quarterSubgroup) L)
    (g : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (SphereQuotient Quaternion.quarterSubgroup))))
    (hg : 2 • g ≠ 0) (a b : ℕ) :
    L (a • g) (b • g) = (a * b) • ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) := by
  have h1 : L g g = ((4⁻¹ : ℚ) : AddCircle (1 : ℚ)) :=
    apply_eq_of_isLinkingValue _ L hL g g _
      ((isLinkingValue_lens_iff _ (fun h => hg (Subtype.ext h)) _).2 rfl)
  rw [map_nsmul (L (a • g)), map_nsmul L, AddMonoidHom.nsmul_apply, h1, smul_smul, mul_comm]

end Lens

end Manifold3.LinkingPairingSanity
