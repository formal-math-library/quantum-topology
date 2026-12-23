import Canon.Models.FiniteGaugeTau.Face
import Canon.Models.FiniteGaugeTau.ClassEqIff
import Canon.Models.FiniteGaugeTau.PrismTwo

open CategoryTheory MulOpposite groupCohomology Simplicial

universe u

namespace DijkgraafWitten.Tau

variable {F : Type} [Group F] [TopologicalSpace F] {M : Type u} [TopologicalSpace M]

/-- `⟨δγ, c⟩ = ⟨γ, ∂c⟩` (the library's `kroneckerPairing_coboundary` is private; same proof). -/
theorem pairing_coboundary {A : Type*} [AddCommGroup A] (X : TopCat.{u}) (n : ℕ)
    (c : X.SingularChain (n + 1)) (γ : X.SimplexCochain A n) :
    AlgebraicTopology.kroneckerPairing X A (n + 1) c (X.singularCoboundary A n γ) =
      AlgebraicTopology.kroneckerPairing X A n (X.singularBoundary n c) γ := by
  have h : Finsupp.linearCombination ℤ (X.singularCoboundary A n γ) =
      Finsupp.linearCombination ℤ γ ∘ₗ X.singularBoundary n :=
    Finsupp.lhom_ext fun σ r => by
      simp only [TopCat.singularBoundary, TopCat.singularCoboundary, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.linearCombination_single, map_sum, map_zsmul, one_smul, Finset.smul_sum,
        smul_comm r]
  exact LinearMap.congr_fun h c

/-- The pairing with the zero chain is zero. -/
theorem pairing_zero_chain {A : Type*} [AddCommGroup A] (X : TopCat.{u}) (n : ℕ)
    (γ : X.SimplexCochain A n) : AlgebraicTopology.kroneckerPairing X A n 0 γ = 0 :=
  map_zero (Finsupp.linearCombination ℤ γ)

/-- The pairing is additive in the chain. -/
theorem pairing_add_chain {A : Type*} [AddCommGroup A] (X : TopCat.{u}) (n : ℕ)
    (c c' : X.SingularChain n) (γ : X.SimplexCochain A n) :
    AlgebraicTopology.kroneckerPairing X A n (c + c') γ =
      AlgebraicTopology.kroneckerPairing X A n c γ +
        AlgebraicTopology.kroneckerPairing X A n c' γ :=
  map_add (Finsupp.linearCombination ℤ γ) c c'

/-- The pairing with `-c` is the negative. -/
theorem pairing_neg_chain {A : Type*} [AddCommGroup A] (X : TopCat.{u}) (n : ℕ)
    (c : X.SingularChain n) (γ : X.SimplexCochain A n) :
    AlgebraicTopology.kroneckerPairing X A n (-c) γ =
      -AlgebraicTopology.kroneckerPairing X A n c γ :=
  map_neg (Finsupp.linearCombination ℤ γ) c

/-- A cycle relative to `∅` has zero boundary (a singular simplex has a nonempty image). -/
theorem boundary_eq_zero_of_isRelativeCycle {k : ℕ} {c : (TopCat.of M).SingularChain (k + 1)}
    (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c) :
    (TopCat.of M).singularBoundary k c = 0 := by
  refine Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
  exact hc σ hσ (Set.mem_range_self (stdSimplex.vertex (S := ℝ) (0 : Fin (k + 1))))

/-- `-c` is a cycle with `c`. -/
theorem isRelativeCycle_neg {n : ℕ} {c : (TopCat.of M).SingularChain n}
    (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c) :
    AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ (-c) := by
  rcases n with _ | k
  · trivial
  · intro σ hσ
    rw [map_neg, boundary_eq_zero_of_isRelativeCycle hc, neg_zero, Finsupp.support_zero] at hσ
    exact absurd hσ (Finset.notMem_empty σ)

/-- On a cycle, a coboundary pairs to zero. -/
theorem pairing_coboundary_of_cycle {A : Type*} [AddCommGroup A] {k : ℕ}
    {c : (TopCat.of M).SingularChain (k + 1)}
    (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c)
    (γ : (TopCat.of M).SimplexCochain A k) :
    AlgebraicTopology.kroneckerPairing (TopCat.of M) A (k + 1) c
      ((TopCat.of M).singularCoboundary A k γ) = 0 := by
  rw [pairing_coboundary, boundary_eq_zero_of_isRelativeCycle hc, pairing_zero_chain]

/-- On a cycle, cochains that differ by a coboundary pair alike. -/
theorem pairing_eq_of_mem_coboundaries {A : Type*} [AddCommGroup A] {n : ℕ}
    {c : (TopCat.of M).SingularChain n} (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c)
    {f f' : (TopCat.of M).SimplexCochain A n}
    (h : -f + f' ∈ (TopCat.of M).singularCoboundaries A n) :
    AlgebraicTopology.kroneckerPairing (TopCat.of M) A n c f' =
      AlgebraicTopology.kroneckerPairing (TopCat.of M) A n c f := by
  rcases n with _ | k
  · have h0 : -f + f' = 0 := AddSubgroup.mem_bot.mp h
    rw [← add_neg_cancel_left f f', h0, add_zero]
  · obtain ⟨u, hu⟩ := h
    rw [← add_neg_cancel_left f f', ← hu, map_add, pairing_coboundary_of_cycle hc, add_zero]

omit [TopologicalSpace F] in
/-- `cochainOf` is additive. -/
theorem cochainOf_add {n : ℕ} (z z' : cocycles (coeff F) n) :
    cochainOf (z + z') = cochainOf z + cochainOf z' :=
  map_add (iCocycles (coeff F) n).hom z z'

omit [TopologicalSpace F] in
/-- `cochainOf 0 = 0`. -/
theorem cochainOf_zero {n : ℕ} : cochainOf (0 : cocycles (coeff F) n) = 0 :=
  map_zero (iCocycles (coeff F) n).hom

omit [TopologicalSpace F] in
/-- Every class has a cocycle (`π` is onto). -/
theorem exists_cocycle {n : ℕ} (τ : groupCohomology (coeff F) n) :
    ∃ z : cocycles (coeff F) n, (π (coeff F) n).hom z = τ :=
  groupCohomology_induction_on (C := fun τ => ∃ z, (π (coeff F) n).hom z = τ) τ
    fun z => ⟨z, rfl⟩

/-- Every principal bundle has a point in every fibre (from a local trivialization). -/
theorem nonempty_sect (P : PrincipalBundle.{u} F M) : Nonempty (Sect P) := by
  have h : ∀ m : M, ∃ p : P.E, P.proj p = m := fun m => by
    obtain ⟨e, hm, -⟩ := P.exists_trivialization m
    exact ⟨e.toOpenPartialHomeomorph.symm (m, 1), e.proj_symm_apply' hm⟩
  choose s hs using h
  exact ⟨⟨s, hs⟩⟩

variable [DiscreteTopology F]

/-- Read-off: `τ_{P,s}(σ) = z(g)` at any holonomy `g` of `σ` (it is the only one). -/
theorem holonomyCochain_eq {n : ℕ} (z : (Fin n → F) → Additive ℂˣ)
    {P : PrincipalBundle.{u} F M} {s : Sect P} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌}
    {g : Fin n → F} (hg : HolonomyIs P s σ g) : holonomyCochain z P s σ = z g :=
  holonomyCochain_apply z P s σ g fun _ =>
    ⟨fun h => (holonomyUnique P s n σ).unique h hg, fun h => h ▸ hg⟩

/-- `(z + z')_{P,s} = z_{P,s} + z'_{P,s}`. -/
theorem holonomyCochain_add {n : ℕ} (z z' : (Fin n → F) → Additive ℂˣ)
    (P : PrincipalBundle.{u} F M) (s : Sect P) :
    holonomyCochain (z + z') P s = holonomyCochain z P s + holonomyCochain z' P s := by
  funext σ
  obtain ⟨g, hg, -⟩ := holonomyUnique P s n σ
  rw [Pi.add_apply, holonomyCochain_eq _ hg, holonomyCochain_eq _ hg, holonomyCochain_eq _ hg]
  rfl

/-- `0_{P,s} = 0`. -/
theorem holonomyCochain_zero {n : ℕ} (P : PrincipalBundle.{u} F M) (s : Sect P) :
    holonomyCochain (0 : (Fin n → F) → Additive ℂˣ) P s = 0 := by
  funext σ
  obtain ⟨g, hg, -⟩ := holonomyUnique P s n σ
  rw [holonomyCochain_eq _ hg]
  rfl

/-- `(d b)_{P,s} = δ (b_{P,s})`: the face rule (B2) and `d` over the faces (F3). -/
theorem holonomyCochain_d {n : ℕ} (b : (Fin n → F) → Additive ℂˣ)
    (P : PrincipalBundle.{u} F M) (s : Sect P) :
    holonomyCochain ((inhomogeneousCochains.d (coeff F) n).hom b) P s =
      (TopCat.of M).singularCoboundary (Additive ℂˣ) n (holonomyCochain b P s) := by
  funext σ
  obtain ⟨g, hg, -⟩ := holonomyUnique P s (n + 1) σ
  show _ = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    holonomyCochain b P s ((TopCat.toSSet.obj (TopCat.of M)).δ i σ)
  rw [holonomyCochain_eq _ hg, d_apply_faceTuple]
  exact Finset.sum_congr rfl fun i _ => by
    rw [holonomyCochain_eq _ (holonomyFace P s n σ i g hg)]

/-- In degree `0` the holonomy cochain does not depend on the points. -/
theorem holonomyCochain_sect_zero (z : (Fin 0 → F) → Additive ℂˣ)
    (P : PrincipalBundle.{u} F M) (s s' : Sect P) :
    holonomyCochain z P s' = holonomyCochain z P s := by
  funext σ
  obtain ⟨g, hg, -⟩ := holonomyUnique P s 0 σ
  obtain ⟨g', hg', -⟩ := holonomyUnique P s' 0 σ
  rw [holonomyCochain_eq _ hg, holonomyCochain_eq _ hg', Subsingleton.elim g g']

omit [DiscreteTopology F] in
/-- `id ∘ s = s`. -/
theorem pushSect_id (P : PrincipalBundle.{u} F M) (s : Sect P) :
    pushSect (isBundleMap_id P) s = s :=
  rfl

omit [Group F] [TopologicalSpace F] [DiscreteTopology F] in
/-- The prism over the zero cochain is zero. -/
theorem prismSum_zero {A : Type*} [AddCommGroup A] {n : ℕ} (g g' : Fin n → F)
    (k : Fin (n + 1) → F) : prismSum (0 : (Fin (n + 1) → F) → A) g g' k = 0 :=
  Finset.sum_eq_zero fun _ _ => smul_zero _

/-- The data of the prism of `id : (P, s) → (P, s')` at `σ` are the holonomies and the steps. -/
theorem prismIs_id_iff {P : PrincipalBundle.{u} F M} {s s' : Sect P} {n : ℕ}
    {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌} {g g' : Fin n → F} {k : Fin (n + 1) → F}
    (hg : HolonomyIs P s σ g) (hg' : HolonomyIs P s' σ g')
    (hk : ∀ i, VerticalIs id s s' σ i (k i)) (i : Fin (n + 1))
    (t : (Fin n → F) × (Fin n → F) × F) :
    PrismIs (isBundleMap_id P) s s' σ i t ↔ t = (g, g', k i) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [pushSect_id] at h1
    exact Prod.ext ((holonomyUnique P s n σ).unique h1 hg)
      (Prod.ext ((holonomyUnique P s' n σ).unique h2 hg') (carries_unique P h3 (hk i)))
  · rintro rfl
    exact ⟨hg, hg', hk i⟩

omit [DiscreteTopology F] in
/-- The vertical step at the `j`-th vertex of `δᵢσ` is the one at `i.succAbove j` of `σ`. -/
theorem verticalIs_δ {P Q : PrincipalBundle.{u} F M} {φ : P.E → Q.E} {sP : Sect P}
    {sQ : Sect Q} {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n + 1⦌} (i : Fin (n + 2))
    (j : Fin (n + 1)) {k : F} (h : VerticalIs φ sP sQ σ (i.succAbove j) k) :
    VerticalIs φ sP sQ ((TopCat.toSSet.obj (TopCat.of M)).δ i σ) j k := by
  unfold VerticalIs
  rw [simplexMap_δ_vertex]
  exact h

/-- Changing the points `s` to `s'` changes `τ_{P,s}` by the coboundary of the prism cochain
of `id : (P, s) → (P, s')` (B3a `prismTwo` with `d z = 0`, B2 `ladderOfPrism`, `holonomyFace`). -/
theorem holonomyCochain_sect {n : ℕ} (z : cocycles (coeff F) (n + 1))
    (P : PrincipalBundle.{u} F M) (s s' : Sect P) :
    holonomyCochain (cochainOf z) P s' = holonomyCochain (cochainOf z) P s +
      (TopCat.of M).singularCoboundary (Additive ℂˣ) n
        (transgressionCochain (cochainOf z) (isBundleMap_id P) s s') := by
  funext σ
  obtain ⟨g, hg, -⟩ := holonomyUnique P s (n + 1) σ
  obtain ⟨g', hg', -⟩ := holonomyUnique P s' (n + 1) σ
  choose k hk using fun i => (verticalUnique P P id (isBundleMap_id P) s s' (n + 1) σ i).exists
  have hL : Ladder g g' k :=
    ladderOfPrism P P id (isBundleMap_id P) s s' (n + 1) σ g g' k hg hg' hk
  have h := prismTwo n (cochainOf z) g g' k hL
  rw [d_cochainOf, prismSum_zero, zero_add] at h
  rw [Pi.add_apply]
  show _ = _ + ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • transgressionCochain (cochainOf z)
    (isBundleMap_id P) s s' ((TopCat.toSSet.obj (TopCat.of M)).δ i σ)
  rw [holonomyCochain_eq _ hg, holonomyCochain_eq _ hg', (sub_eq_iff_eq_add').mp h.symm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
  rw [transgressionCochain_apply _ _ s s' _
    (fun j => (faceTuple i g, faceTuple i g', k (i.succAbove j)))
    (prismIs_id_iff (holonomyFace P s n σ i g hg) (holonomyFace P s' n σ i g' hg')
      fun j => verticalIs_δ i j (hk _))]
  rfl

/-- On a cycle, `⟨τ_{P,s}, c⟩` does not depend on the points `s`. -/
theorem pairing_sect {n : ℕ} (z : cocycles (coeff F) n) (P : PrincipalBundle.{u} F M)
    (s s' : Sect P) {c : (TopCat.of M).SingularChain n}
    (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c) :
    AlgebraicTopology.kroneckerPairing (TopCat.of M) (Additive ℂˣ) n c
        (holonomyCochain (cochainOf z) P s') =
      AlgebraicTopology.kroneckerPairing (TopCat.of M) (Additive ℂˣ) n c
        (holonomyCochain (cochainOf z) P s) := by
  rcases n with _ | k
  · rw [holonomyCochain_sect_zero _ P s s']
  · rw [holonomyCochain_sect z P s s', map_add, pairing_coboundary_of_cycle hc, add_zero]

/-- On a cycle, `⟨τ_{P,s}, c⟩` depends on `z` only through its class (B0 `classEqIff`). -/
theorem pairing_class {n : ℕ} {z z' : cocycles (coeff F) n}
    (h : (π (coeff F) n).hom z = (π (coeff F) n).hom z') (P : PrincipalBundle.{u} F M)
    (s : Sect P) {c : (TopCat.of M).SingularChain n}
    (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c) :
    AlgebraicTopology.kroneckerPairing (TopCat.of M) (Additive ℂˣ) n c
        (holonomyCochain (cochainOf z') P s) =
      AlgebraicTopology.kroneckerPairing (TopCat.of M) (Additive ℂˣ) n c
        (holonomyCochain (cochainOf z) P s) := by
  rcases n with _ | k
  · rw [classEqIff.1 z z' h]
  · obtain ⟨b, hb⟩ := (classEqIff.2 k z z').mp h
    rw [hb, holonomyCochain_add, holonomyCochain_d, map_add, pairing_coboundary_of_cycle hc,
      add_zero]

/-- **The singleton lemma.** On a cycle `c`, the weight values are the one value
`∫_c τ_{P,s}` at any cocycle `z` of `τ` and any points `s`. -/
theorem weightValues_eq {n : ℕ} {τ : groupCohomology (coeff F) n} {z : cocycles (coeff F) n}
    (hz : (π (coeff F) n).hom z = τ) (P : PrincipalBundle.{u} F M) (s : Sect P)
    {c : (TopCat.of M).SingularChain n}
    (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c) :
    weightValues τ P c = {integral (holonomyCochain (cochainOf z) P s) c} := by
  ext a
  constructor
  · rintro ⟨z', s', hz', rfl⟩
    show integral _ c = integral _ c
    unfold integral
    rw [pairing_sect z' P s s' hc, pairing_class (hz.trans hz'.symm) P s hc]
  · rintro rfl
    exact ⟨z, s, hz, rfl⟩

/-- **H2, B3b `WeightSingleton`, PROVED.** -/
theorem weightSingleton : WeightSingleton F M := by
  intro n τ P c hc
  obtain ⟨z, hz⟩ := exists_cocycle τ
  obtain ⟨s⟩ := nonempty_sect P
  exact ⟨_, weightValues_eq hz P s hc⟩

/-- **The read-off lemma.** On a cycle, `w_τ[P] = ∫_c τ_{P,s}` for any `z` of `τ` and any `s`. -/
theorem weight_eq {n : ℕ} {τ : groupCohomology (coeff F) n} {z : cocycles (coeff F) n}
    (hz : (π (coeff F) n).hom z = τ) (P : PrincipalBundle.{u} F M) (s : Sect P)
    {c : (TopCat.of M).SingularChain n}
    (hc : AlgebraicTopology.IsRelativeCycle (TopCat.of M) ∅ c) :
    weight τ P c = integral (holonomyCochain (cochainOf z) P s) c :=
  weight_eq_of τ P c _ (weightValues_eq hz P s hc)

omit [DiscreteTopology F] in
/-- Equal value sets give equal weights. -/
theorem weight_congr {n : ℕ} {τ τ' : groupCohomology (coeff F) n}
    {P Q : PrincipalBundle.{u} F M} {c c' : (TopCat.of M).SingularChain n}
    (h : weightValues τ P c = weightValues τ' Q c') : weight τ P c = weight τ' Q c' := by
  rw [weight, weight, h]

/-- `∫_{c + ∂b} f = ∫_c f` for a cocycle `f`. -/
theorem integral_add_boundary {n : ℕ} (f : (TopCat.of M).SimplexCochain (Additive ℂˣ) n)
    (hf : f ∈ (TopCat.of M).singularCocycles (Additive ℂˣ) n) (c : (TopCat.of M).SingularChain n)
    (b : (TopCat.of M).SingularChain (n + 1)) :
    integral f (c + (TopCat.of M).singularBoundary n b) = integral f c := by
  unfold integral
  rw [pairing_add_chain, ← pairing_coboundary, AddMonoidHom.mem_ker.mp hf, map_zero, add_zero]

/-- `WeightBoundary`: the value sets agree (`HolonomyCocycle`). -/
theorem weightBoundary : WeightBoundary F M := by
  intro n τ P c b _
  refine weight_congr (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨z, s, hz, rfl⟩
    exact ⟨z, s, hz, integral_add_boundary _ (holonomyCocycle n z P s) c b⟩
  · rintro ⟨z, s, hz, rfl⟩
    exact ⟨z, s, hz, (integral_add_boundary _ (holonomyCocycle n z P s) c b).symm⟩

omit [DiscreteTopology F] in
/-- A bundle map carries a holonomy of `(P, s)` to one of `(Q, φ ∘ s)`. -/
theorem holonomyIs_push {P Q : PrincipalBundle.{u} F M} {φ : P.E → Q.E} (hφ : IsBundleMap P Q φ)
    {s : Sect P} {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌} {g : Fin n → F}
    (h : HolonomyIs P s σ g) : HolonomyIs Q (pushSect hφ s) σ g := by
  intro j
  obtain ⟨Λ, hp, h0, h1⟩ := h j
  refine ⟨⟨φ ∘ Λ, hφ.1.comp Λ.continuous⟩, fun t => (hφ.2.1 _).trans (hp t), congrArg φ h0, ?_⟩
  unfold Carries at h1 ⊢
  exact (hφ.2.2 _ _).symm.trans (congrArg φ h1)

/-- `τ_{Q, φ ∘ s} = τ_{P,s}` for a bundle map `φ`. -/
theorem holonomyCochain_push {P Q : PrincipalBundle.{u} F M} {φ : P.E → Q.E}
    (hφ : IsBundleMap P Q φ) {n : ℕ} (z : (Fin n → F) → Additive ℂˣ) (s : Sect P) :
    holonomyCochain z Q (pushSect hφ s) = holonomyCochain z P s := by
  funext σ
  obtain ⟨g, hg, -⟩ := holonomyUnique P s n σ
  rw [holonomyCochain_eq _ hg, holonomyCochain_eq _ (holonomyIs_push hφ hg)]

omit [DiscreteTopology F] in
/-- An equivariant homeomorphism over `M` is a bundle map. -/
theorem isBundleMap_homeomorph {P Q : PrincipalBundle.{u} F M} (e : P.E ≃ₜ Q.E)
    (h1 : ∀ p, Q.proj (e p) = P.proj p) (h2 : ∀ (g : Fᵐᵒᵖ) p, e (g • p) = g • e p) :
    IsBundleMap P Q e :=
  ⟨e.continuous, h1, h2⟩

omit [DiscreteTopology F] in
/-- Its inverse is a bundle map. -/
theorem isBundleMap_homeomorph_symm {P Q : PrincipalBundle.{u} F M} (e : P.E ≃ₜ Q.E)
    (h1 : ∀ p, Q.proj (e p) = P.proj p) (h2 : ∀ (g : Fᵐᵒᵖ) p, e (g • p) = g • e p) :
    IsBundleMap Q P e.symm :=
  ⟨e.symm.continuous, fun q => by rw [← h1, e.apply_symm_apply],
    fun g q => e.injective (by rw [e.apply_symm_apply, h2, e.apply_symm_apply])⟩

/-- Isomorphic bundles have the same weight value SETS (no cycle hypothesis). -/
theorem weightValues_congr {P Q : PrincipalBundle.{u} F M} (e : P.E ≃ₜ Q.E)
    (h1 : ∀ p, Q.proj (e p) = P.proj p) (h2 : ∀ (g : Fᵐᵒᵖ) p, e (g • p) = g • e p) {n : ℕ}
    (τ : groupCohomology (coeff F) n) (c : (TopCat.of M).SingularChain n) :
    weightValues τ P c = weightValues τ Q c := by
  ext a
  constructor
  · rintro ⟨z, s, hz, rfl⟩
    exact ⟨z, pushSect (isBundleMap_homeomorph e h1 h2) s, hz, by rw [holonomyCochain_push]⟩
  · rintro ⟨z, s, hz, rfl⟩
    exact ⟨z, pushSect (isBundleMap_homeomorph_symm e h1 h2) s, hz, by
      rw [holonomyCochain_push]⟩

/-- **H3, B3b `WeightIsoInvariant`, PROVED.** -/
theorem weightIsoInvariant : WeightIsoInvariant F M := by
  intro n τ P Q e h1 h2 c
  exact weight_congr (weightValues_congr e h1 h2 τ c)

/-- Cocycles of one class and two choices of points give cohomologous holonomy cochains. -/
theorem neg_add_mem_coboundaries {n : ℕ} {z z' : cocycles (coeff F) n}
    (h : (π (coeff F) n).hom z = (π (coeff F) n).hom z') (P : PrincipalBundle.{u} F M)
    (s s' : Sect P) :
    -holonomyCochain (cochainOf z') P s' + holonomyCochain (cochainOf z) P s ∈
      (TopCat.of M).singularCoboundaries (Additive ℂˣ) n := by
  rcases n with _ | k
  · rw [classEqIff.1 z z' h, holonomyCochain_sect_zero _ P s s', neg_add_cancel]
    exact zero_mem _
  · obtain ⟨b, hb⟩ := (classEqIff.2 k z z').mp h
    show _ ∈ ((TopCat.of M).singularCoboundary (Additive ℂˣ) k).range
    refine ⟨-(holonomyCochain b P s +
      transgressionCochain (cochainOf z') (isBundleMap_id P) s s'), ?_⟩
    rw [holonomyCochain_sect z' P s s', hb, holonomyCochain_add, holonomyCochain_d, map_neg,
      map_add]
    abel

/-- **The singleton lemma for `τ_P`.** The class values are the one class `[τ_{P,s}]` at any
cocycle `z` of `τ` and any points `s`. -/
theorem bundleClassValues_eq {n : ℕ} {τ : groupCohomology (coeff F) n}
    {z : cocycles (coeff F) n} (hz : (π (coeff F) n).hom z = τ) (P : PrincipalBundle.{u} F M)
    (s : Sect P) :
    bundleClassValues τ P = {QuotientAddGroup.mk ⟨_, holonomyCocycle n z P s⟩} := by
  ext x
  constructor
  · rintro ⟨z', s', h', hz', rfl⟩
    show QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    exact neg_add_mem_coboundaries (hz.trans hz'.symm) P s s'
  · rintro rfl
    exact ⟨z, s, holonomyCocycle n z P s, hz, rfl⟩

/-- **`BundleClassSingleton`.** -/
theorem bundleClassSingleton : BundleClassSingleton F M := by
  intro n τ P
  obtain ⟨z, hz⟩ := exists_cocycle τ
  obtain ⟨s⟩ := nonempty_sect P
  exact ⟨_, bundleClassValues_eq hz P s⟩

/-- **The read-off lemma for `τ_P`.** `τ_P = [τ_{P,s}]` for any `z` of `τ` and any `s`. -/
theorem bundleClass_eq {n : ℕ} {τ : groupCohomology (coeff F) n} {z : cocycles (coeff F) n}
    (hz : (π (coeff F) n).hom z = τ) (P : PrincipalBundle.{u} F M) (s : Sect P) :
    bundleClass τ P = QuotientAddGroup.mk ⟨_, holonomyCocycle n z P s⟩ :=
  bundleClass_eq_of τ P _ (bundleClassValues_eq hz P s)

/-- **`WeightEqPairing`.** -/
theorem weightEqPairing : WeightEqPairing F M := by
  intro n τ P c hc f hf hfP
  obtain ⟨z, hz⟩ := exists_cocycle τ
  obtain ⟨s⟩ := nonempty_sect P
  rw [bundleClass_eq hz P s, QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hfP
  rw [weight_eq hz P s hc]
  unfold integral
  rw [pairing_eq_of_mem_coboundaries hc (f := f)
    (f' := holonomyCochain (cochainOf z) P s) hfP]

/-- **Tests (c), (d), (e), B3b `WeightAlgebra`, PROVED.** -/
theorem weightAlgebra : WeightAlgebra F M := by
  intro n τ τ' P c hc
  obtain ⟨z, hz⟩ := exists_cocycle τ
  obtain ⟨z', hz'⟩ := exists_cocycle τ'
  obtain ⟨s⟩ := nonempty_sect P
  have h0 : (π (coeff F) n).hom 0 = 0 := map_zero _
  have hadd : (π (coeff F) n).hom (z + z') = τ + τ' := by rw [map_add, hz, hz']
  refine ⟨?_, ?_, ?_⟩
  · rw [weight_eq hz P s (isRelativeCycle_neg hc), weight_eq hz P s hc]
    unfold integral
    rw [pairing_neg_chain, toMul_neg]
  · rw [weight_eq h0 P s hc]
    unfold integral
    rw [cochainOf_zero, holonomyCochain_zero, map_zero, toMul_zero]
  · rw [weight_eq hadd P s hc, weight_eq hz P s hc, weight_eq hz' P s hc]
    unfold integral
    rw [cochainOf_add, holonomyCochain_add, map_add, toMul_add]

end DijkgraafWitten.Tau
