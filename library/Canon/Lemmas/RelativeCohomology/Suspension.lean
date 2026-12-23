/-
The suspension isomorphism of reduced singular cohomology for well-pointed spaces.
-/
import Canon.Lemmas.RelativeCohomology.Cylinder
import Canon.Lemmas.RelativeCohomology.Operation
import Canon.Lemmas.Topology.WellPointed

/-!
# The suspension isomorphism

For a well-pointed space `X` with base point `x₀`, the cohomology of the reduced suspension
`Σ X` relative to its base point in degree `n + 1` is isomorphic to the cohomology of `X`
relative to `x₀` in degree `n`, and it vanishes in degree `0`.

The isomorphism is the composite of five bijections.  Let `V` be the neighbourhood of `x₀`
contracted by the deformation of `X`, let `N` be the part of the cylinder `X × [0, 1]` over `V`
or near the two ends, `N₀` its lower part, and `W` the image of `N` in `Σ X`.

* `H^(n+1)(Σ X, W) → H^(n+1)(Σ X, *)`, induced by the identity: `W` contracts to the base point.
* `H^(n+1)(Σ X, W) → H^(n+1)(X × [0, 1], N)`, induced by the quotient map, which is a
  homeomorphism away from the base point.
* `H^n(N, N₀) → H^(n+1)(X × [0, 1], N)`, the connecting homomorphism.
* `H^n(N, N₀) → H^n(X, V)`, induced by `x ↦ (x, 1)`.
* `H^n(X, V) → H^n(X, x₀)`, induced by the identity: `V` contracts to `x₀`.

## Main results

* `AlgebraicTopology.relativeCohomology.exists_linearEquiv_suspension`: the isomorphisms
  commute with the stable cohomology operations.
* `AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_suspension`.
* `AlgebraicTopology.relativeCohomology.subsingleton_suspension_zero`.
* `AlgebraicTopology.relativeCohomology.exists_linearEquiv_iteratedSuspension`,
  `AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_iteratedSuspension`,
  `AlgebraicTopology.relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq`.
* `AlgebraicTopology.relativeCohomology.subsingleton_iteratedSuspension_of_lt`.
-/

universe u v w

open unitInterval CategoryTheory

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]

/-- If a deformation of `X` maps the subset `V` into itself at all times, fixes the point `x₀`
and ends at a map sending `V` to `x₀`, then the cohomology of the subspace `V` relative to `x₀`
vanishes. -/
theorem relativeCohomology.subsingleton_of_deformation {X : Type u} [TopologicalSpace X] {x₀ : X}
    {V : Set X} (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x) (hpt : ∀ t, h (t, x₀) = x₀)
    (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V) (h1 : ∀ x ∈ V, h (1, x) = x₀) (k : ℕ) :
    Subsingleton (relativeCohomology R ↥V A (Subtype.val ⁻¹' {x₀}) k) := by
  refine relativeCohomology.subsingleton_of_homotopy R A k
    ⟨fun z => ⟨h (z.1, z.2.1), hVV z.1 _ z.2.2⟩, by fun_prop⟩ ?_ ?_ ?_
  · intro v
    exact Subtype.ext (h0 v)
  · intro t v hv
    change h (t, (v : X)) = x₀
    rw [show (v : X) = x₀ from hv, hpt]
  · intro v
    exact h1 v v.2

/-- If a deformation of `X` maps the subset `V` into itself at all times, fixes the point `x₀`
of `V` and ends at a map sending `V` to `x₀`, then the identity of `X` induces a bijection
`H^n(X, V; A) → H^n(X, x₀; A)`. -/
theorem relativeCohomology.bijective_map_id_of_deformation {X : Type u} [TopologicalSpace X]
    {x₀ : X} {V : Set X} (h : C(I × X, X)) (h0 : ∀ x, h (0, x) = x) (hpt : ∀ t, h (t, x₀) = x₀)
    (hVV : ∀ t, ∀ x ∈ V, h (t, x) ∈ V) (h1 : ∀ x ∈ V, h (1, x) = x₀) (n : ℕ)
    (hid : Set.MapsTo (ContinuousMap.id X) {x₀} V) :
    Function.Bijective (relativeCohomology.map R A n (ContinuousMap.id X) hid) :=
  relativeCohomology.bijective_map_id_of_subsingleton R A
    (relativeCohomology.subsingleton_of_deformation R A h h0 hpt hVV h1) n hid

/-- The quotient map from the cylinder `X × [0, 1]` to the reduced suspension of `X` is a
homeomorphism from the complement of the collapsed set onto the complement of the base point,
when the base point of `X` is closed. -/
theorem isHomeomorph_restrictPreimage_suspension (X : PointedTopCat.{u})
    (hcl : IsClosed ({X.pt} : Set X.right)) :
    IsHomeomorph (({(PointedTopCat.suspension.obj X).pt}ᶜ :
        Set (PointedTopCat.suspension.obj X).right).restrictPreimage
      (fun p : X.right × I => (Quot.mk _ p : (PointedTopCat.suspension.obj X).right))) := by
  rw [isHomeomorph_iff_isQuotientMap_injective]
  refine ⟨(isQuotientMap_quot_mk (r := fun p q : X.right × I =>
    PointedTopCat.SuspensionCollapsed X.pt p ∧
      PointedTopCat.SuspensionCollapsed X.pt q)).restrictPreimage_isOpen
    (PointedTopCat.isClosed_singleton_suspension_pt X hcl).isOpen_compl, ?_⟩
  rintro ⟨p, hp⟩ ⟨p', hp'⟩ hpp'
  have h : (Quot.mk _ p : (PointedTopCat.suspension.obj X).right) = Quot.mk _ p' :=
    congrArg Subtype.val hpp'
  rcases (PointedTopCat.suspension_mk_eq_mk_iff X p p').1 h with rfl | ⟨h1, -⟩
  · rfl
  · exact absurd ((PointedTopCat.suspension_mk_eq_pt_iff X p).2 h1) hp

/-- **The suspension isomorphism, with the stable operations.**  For a well-pointed space
`X` there are isomorphisms, one for each degree `n`, of the cohomology of the reduced suspension
of `X` relative to its base point in degree `n + 1` with the cohomology of `X` relative to its
base point in degree `n`, which commute with every stable cohomology operation. -/
theorem relativeCohomology.exists_linearEquiv_suspension (X : PointedTopCat.{u})
    (hX : X.IsWellPointed) :
    ∃ e : ∀ n : ℕ, relativeCohomology R (PointedTopCat.suspension.obj X).right A
        {(PointedTopCat.suspension.obj X).pt} (n + 1) ≃ₗ[R]
      relativeCohomology R X.right A {X.pt} n,
      ∀ (k : ℕ) (θ : ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) (n m : ℕ), n + k = m →
          relativeCohomology R Y A S n → relativeCohomology R Y A S m),
        relativeCohomology.IsStableOperation R A k θ →
        ∀ (n m : ℕ) (hnm : n + k = m) (hnm' : n + 1 + k = m + 1)
          (c : relativeCohomology R (PointedTopCat.suspension.obj X).right A
            {(PointedTopCat.suspension.obj X).pt} (n + 1)),
          e m (θ _ _ (n + 1) (m + 1) hnm' c) = θ _ _ n m hnm (e n c) := by
  obtain ⟨hcl, V, h, hVo, hV, h0, hpt, hVV, h1⟩ := hX
  obtain ⟨K, hK0, hKpt, hKV, hK1⟩ :=
    PointedTopCat.exists_suspension_deformation X h h0 hpt hVV h1
  -- the quotient map
  let q : C(X.right × I, (PointedTopCat.suspension.obj X).right) :=
    ⟨fun p => Quot.mk _ p, continuous_quot_mk⟩
  have hpre : q ⁻¹' PointedTopCat.suspensionEnds X V = cylinderEnds V :=
    Set.ext fun p => PointedTopCat.mk_mem_suspensionEnds_iff X hV p
  have hmq : Set.MapsTo q (cylinderEnds V) (PointedTopCat.suspensionEnds X V) :=
    fun p hp => (PointedTopCat.mk_mem_suspensionEnds_iff X hV p).2 hp
  have hWo : IsOpen (PointedTopCat.suspensionEnds X V) :=
    PointedTopCat.isOpen_suspensionEnds X hVo hV
  -- the five bijections
  have hid1 : Set.MapsTo (ContinuousMap.id (PointedTopCat.suspension.obj X).right)
      {(PointedTopCat.suspension.obj X).pt} (PointedTopCat.suspensionEnds X V) := by
    intro z hz
    rw [show z = (PointedTopCat.suspension.obj X).pt from hz]
    exact PointedTopCat.pt_mem_suspensionEnds X hV
  have b1 := fun n : ℕ =>
    relativeCohomology.bijective_map_id_of_deformation R A K hK0 hKpt hKV hK1 (n + 1) hid1
  have b2 := fun n : ℕ =>
    relativeCohomology.bijective_map_of_isHomeomorph_restrictPreimage_of_eq R A q
      (PointedTopCat.isClosed_singleton_suspension_pt X hcl)
      (by
        rw [hWo.interior_eq, Set.singleton_subset_iff]
        exact PointedTopCat.pt_mem_suspensionEnds X hV)
      (isHomeomorph_restrictPreimage_suspension X hcl) (n + 1) hpre hmq
  have b3 := fun n : ℕ => relativeCohomology.bijective_connecting_cylinder R A V n
  have b4 := fun n : ℕ => relativeCohomology.bijective_map_cylinderTop R A hVo n
  have hid5 : Set.MapsTo (ContinuousMap.id X.right) {X.pt} V := by
    intro x hx
    rw [show x = X.pt from hx]
    exact hV
  have b5 := fun n : ℕ =>
    relativeCohomology.bijective_map_id_of_deformation R A h h0 hpt hVV h1 n hid5
  refine ⟨fun n => (LinearEquiv.ofBijective _ (b1 n)).symm.trans
    ((LinearEquiv.ofBijective _ (b2 n)).trans ((LinearEquiv.ofBijective _ (b3 n)).symm.trans
      ((LinearEquiv.ofBijective _ (b4 n)).trans (LinearEquiv.ofBijective _ (b5 n))))),
    fun k θ hθ n m hnm hnm' c => ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply]
  rw [LinearEquiv.symm_apply_comm (LinearEquiv.ofBijective _ (b1 n))
      (LinearEquiv.ofBijective _ (b1 m)) (θ _ _ (n + 1) (m + 1) hnm')
      (θ _ _ (n + 1) (m + 1) hnm') (fun x => hθ.map_comm _ hid1 hnm' x) c,
    hθ.map_comm q hmq hnm',
    LinearEquiv.symm_apply_comm (LinearEquiv.ofBijective _ (b3 n))
      (LinearEquiv.ofBijective _ (b3 m)) (θ _ _ n m hnm) (θ _ _ (n + 1) (m + 1) hnm')
      (fun x => hθ.connecting_comm _ _ hnm hnm' x),
    hθ.map_comm (cylinderTop V) (mapsTo_cylinderTop V) hnm, hθ.map_comm _ hid5 hnm]

/-- **The suspension isomorphism.**  For a well-pointed space `X`, the cohomology of the
reduced suspension of `X` relative to its base point, in degree `n + 1`, is isomorphic to the
cohomology of `X` relative to its base point in degree `n`. -/
theorem relativeCohomology.nonempty_linearEquiv_suspension (X : PointedTopCat.{u})
    (hX : X.IsWellPointed) (n : ℕ) :
    Nonempty (relativeCohomology R (PointedTopCat.suspension.obj X).right A
        {(PointedTopCat.suspension.obj X).pt} (n + 1) ≃ₗ[R]
      relativeCohomology R X.right A {X.pt} n) := by
  obtain ⟨e, -⟩ := relativeCohomology.exists_linearEquiv_suspension R A X hX
  exact ⟨e n⟩

/-- The cohomology of a reduced suspension relative to its base point vanishes in degree `0`:
every point of the suspension is joined to the base point by a path. -/
theorem relativeCohomology.subsingleton_suspension_zero (X : PointedTopCat.{u}) :
    Subsingleton (relativeCohomology R (PointedTopCat.suspension.obj X).right A
      {(PointedTopCat.suspension.obj X).pt} 0) := by
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  rw [mem_relativeCoboundaries_zero_iff]
  funext τ
  obtain ⟨z, rfl⟩ := SingularSimplex.exists_vertexAt τ
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨x, t⟩ := p
    -- the path from the base point along the segment over `x`
    let γ : Path ((x, 0) : X.right × I) (x, t) :=
      { toFun := fun s => (x, s * t)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    have hcoc := singularCoboundary_zero_ofPath (R := R) φ
      (γ.map (continuous_quot_mk (r := fun p q : X.right × I =>
        PointedTopCat.SuspensionCollapsed X.pt p ∧ PointedTopCat.SuspensionCollapsed X.pt q)))
    rw [show singularCoboundary R _ A 0 φ = 0 from hφ.2, Pi.zero_apply] at hcoc
    have hbase : (Quot.mk _ ((x, 0) : X.right × I) :
        (PointedTopCat.suspension.obj X).right) = (PointedTopCat.suspension.obj X).pt :=
      (PointedTopCat.suspension_mk_eq_pt_iff X _).2 (Or.inr (Or.inl rfl))
    have hzero : φ (SingularSimplex.vertexAt
        (Quot.mk _ ((x, 0) : X.right × I) : (PointedTopCat.suspension.obj X).right)) = 0 :=
      relativeCochains_zero_vertexAt hφ.1 hbase
    rw [hzero, sub_zero] at hcoc
    exact hcoc.symm

/-- **The iterated suspension isomorphism.**  For a well-pointed space `X`, the cohomology of
the `k`-fold reduced suspension of `X` relative to its base point, in degree `n + k`, is
isomorphic to the cohomology of `X` relative to its base point in degree `n`. -/
theorem relativeCohomology.nonempty_linearEquiv_iteratedSuspension (X : PointedTopCat.{u})
    (hX : X.IsWellPointed) (k n : ℕ) :
    Nonempty (relativeCohomology R ((PointedTopCat.iteratedSuspension k).obj X).right A
        {((PointedTopCat.iteratedSuspension k).obj X).pt} (n + k) ≃ₗ[R]
      relativeCohomology R X.right A {X.pt} n) := by
  induction k with
  | zero => exact ⟨LinearEquiv.refl R _⟩
  | succ k ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := relativeCohomology.nonempty_linearEquiv_suspension R A
      ((PointedTopCat.iteratedSuspension k).obj X) (hX.iteratedSuspension k) (n + k)
    exact ⟨e'.trans e⟩

/-- **The iterated suspension isomorphism, with the stable operations.**  For a well-pointed
space `X` and a natural number `j` there are isomorphisms, one for each pair of degrees with
`n + j = N`, of the cohomology of the `j`-fold reduced suspension of `X` relative to its base
point in degree `N` with the cohomology of `X` relative to its base point in degree `n`, which
commute with every stable cohomology operation. -/
theorem relativeCohomology.exists_linearEquiv_iteratedSuspension (X : PointedTopCat.{u})
    (hX : X.IsWellPointed) (j : ℕ) :
    ∃ e : ∀ n N : ℕ, n + j = N →
        (relativeCohomology R ((PointedTopCat.iteratedSuspension j).obj X).right A
          {((PointedTopCat.iteratedSuspension j).obj X).pt} N ≃ₗ[R]
        relativeCohomology R X.right A {X.pt} n),
      ∀ (k : ℕ) (θ : ∀ (Y : Type u) [TopologicalSpace Y] (S : Set Y) (n m : ℕ), n + k = m →
          relativeCohomology R Y A S n → relativeCohomology R Y A S m),
        relativeCohomology.IsStableOperation R A k θ →
        ∀ (n m N M : ℕ) (hn : n + j = N) (hm : m + j = M) (hnm : n + k = m) (hNM : N + k = M)
          (c : relativeCohomology R ((PointedTopCat.iteratedSuspension j).obj X).right A
            {((PointedTopCat.iteratedSuspension j).obj X).pt} N),
          e m M hm (θ _ _ N M hNM c) = θ _ _ n m hnm (e n N hn c) := by
  induction j with
  | zero =>
    refine ⟨fun n N h => by subst h; exact LinearEquiv.refl R _, ?_⟩
    intro k θ _ n m N M hn hm hnm hNM c
    subst hn hm
    rfl
  | succ j ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨s, hs⟩ := relativeCohomology.exists_linearEquiv_suspension R A
      ((PointedTopCat.iteratedSuspension j).obj X) (hX.iteratedSuspension j)
    refine ⟨fun n N h => by subst h; exact (s (n + j)).trans (e n (n + j) rfl), ?_⟩
    intro k θ hθ n m N M hn hm hnm hNM c
    subst hn hm
    have h1 : n + j + k = m + j := by omega
    change e m (m + j) rfl (s (m + j) (θ _ _ (n + j + 1) (m + j + 1) hNM c)) =
      θ _ _ n m hnm (e n (n + j) rfl (s (n + j) c))
    rw [hs k θ hθ (n + j) (m + j) h1 hNM c, he k θ hθ n m (n + j) (m + j) rfl rfl hnm h1]

/-- The iterated suspension isomorphism, for a degree `m` given as `n + k`. -/
theorem relativeCohomology.nonempty_linearEquiv_iteratedSuspension_of_eq (X : PointedTopCat.{u})
    (hX : X.IsWellPointed) {k n m : ℕ} (h : m = n + k) :
    Nonempty (relativeCohomology R ((PointedTopCat.iteratedSuspension k).obj X).right A
        {((PointedTopCat.iteratedSuspension k).obj X).pt} m ≃ₗ[R]
      relativeCohomology R X.right A {X.pt} n) := by
  subst h
  exact relativeCohomology.nonempty_linearEquiv_iteratedSuspension R A X hX k n

/-- The cohomology of the `k`-fold reduced suspension of a well-pointed space relative to its
base point vanishes in the degrees below `k`. -/
theorem relativeCohomology.subsingleton_iteratedSuspension_of_lt (X : PointedTopCat.{u})
    (hX : X.IsWellPointed) {k m : ℕ} (h : m < k) :
    Subsingleton (relativeCohomology R ((PointedTopCat.iteratedSuspension k).obj X).right A
      {((PointedTopCat.iteratedSuspension k).obj X).pt} m) := by
  induction k generalizing m with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ k ih =>
    cases m with
    | zero =>
      exact relativeCohomology.subsingleton_suspension_zero R A
        ((PointedTopCat.iteratedSuspension k).obj X)
    | succ m =>
      obtain ⟨e⟩ := relativeCohomology.nonempty_linearEquiv_suspension R A
        ((PointedTopCat.iteratedSuspension k).obj X) (hX.iteratedSuspension k) m
      have := ih (Nat.lt_of_succ_lt_succ h)
      exact e.toEquiv.subsingleton

end AlgebraicTopology
