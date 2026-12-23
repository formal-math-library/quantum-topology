/-
The transfer of cochains along a covering of an open set, with values in a group algebra.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Transfer
import Canon.Lemmas.TopologicalFour.InfiniteRank.Assembly.SmallCochains
import Canon.Lemmas.TopologicalFour.LTwoSignature.Gauge

/-!
# The twisted transfer

Let `p : E → U` be a regular covering of an open subset of a space `X`, and let a system of
coefficients on `X` with values in a group `Γ` be trivial on `E`: on the edges of `E` it is a
quotient `u(x) u(y)⁻¹`.  A cochain of `E` with compact support gives a twisted cochain of `X`: its
value on a simplex in `U` is the sum of the values at the lifts `s`, each with the group element
`u(s₀)` of its first vertex.  A cocycle gives a twisted cocycle, and the twisted product of two
of them is the sum of the products of one cochain with the translates of the other.

## Main results

* `FarTopology.Rho.exists_twistedTransfer`: the twisted cocycle.
* `FarTopology.Rho.cupValue_twistedTransfer`: the twisted product of two of them.
* `FarTopology.Rho.cupValue_twistedTransfer_eq_cupPairing`: its value through cup pairings.
* `FarTopology.Rho.exists_trivialisation`: the function `u`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex Set CassonGordon
open TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour TopologicalFour.InfiniteRank
open GroupRing
open Finsupp (linearCombination)

noncomputable section

namespace FarTopology.Rho

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {G : Type*} [AddGroup G]
  [AddAction G E] {U : Set X} {p : E → ↥U} (hp : IsAddQuotientCoveringMap p G)
  {Γ : Type} [Group Γ] {a : singularCochain X Γ 1} {u : E → Γ} {n : ℕ} {K : Set E}

/-- The **twisted transfer** of a cochain: the sum of its values at the lifts that meet `K`, each
with the group element of its first vertex. -/
def twistedLiftSum (u : E → Γ) (K : Set E) (φ : singularCochain E ℚ n) :
    singularCochain X (MonoidAlgebra ℂ Γ) n := fun σ =>
  ∑ᶠ σ' ∈ liftsMeeting hp K σ,
    MonoidAlgebra.single (u (toMap σ' (stdSimplex.vertex 0))) ((φ σ' : ℚ) : ℂ)

omit [Group Γ] in
/-- The twisted transfer at a face is a sum over the lifts of the simplex. -/
theorem twistedLiftSum_map {m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) {φ : singularCochain E ℚ m}
    (hφ : IsVanishingOn φ Kᶜ) {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hσ : ∀ t, toMap σ t ∈ U) :
    twistedLiftSum hp u K φ ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) =
      ∑ᶠ σ' ∈ liftsMeeting hp K σ,
        MonoidAlgebra.single (u (toMap σ' (stdSimplex.vertex (f.toOrderHom 0))))
          ((φ ((TopCat.toSSet.obj (TopCat.of E)).map f.op σ') : ℚ) : ℂ) := by
  refine ((finsum_liftsMeeting_map hp f (fun ρ => MonoidAlgebra.single
    (u (toMap ρ (stdSimplex.vertex 0))) ((φ ρ : ℚ) : ℂ)) (fun ρ hρ => ?_) σ hσ).symm).trans ?_
  · rw [hφ ρ hρ, Rat.cast_zero, MonoidAlgebra.single_zero]
  · refine finsum_mem_congr rfl fun σ' _ => ?_
    rw [toMap_map_op_apply, stdSimplex.map_vertex]

variable (hu : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
  a (singularSimplexMap 1 (coverProj hp) e) =
    u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹)

include hu in
/-- The element of an edge of a simplex, through a lift. -/
theorem edgeValue_of_mem_liftsMeeting {i j : Fin (n + 1)} (h : i ≤ j)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} {σ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (hσ' : singularSimplexMap n (coverProj hp) σ' = σ) :
    edgeValue a i j h σ =
      u (toMap σ' (stdSimplex.vertex i)) * (u (toMap σ' (stdSimplex.vertex j)))⁻¹ := by
  rw [← hσ', edgeValue]
  refine (congrArg a (NatTrans.naturality_apply
    (TopCat.toSSet.map (TopCat.ofHom (coverProj hp))) (SimplexCategory.mkOfLe i j h).op
    σ').symm).trans ((hu _).trans ?_)
  rw [toMap_map_op_apply, toMap_map_op_apply, stdSimplex.map_vertex, stdSimplex.map_vertex]
  rfl

include hu in
/-- **The coboundary of the twisted transfer** of a cocycle is zero on the simplices in `U`. -/
theorem equivariantCoboundary_twistedLiftSum [T2Space X] (hK : IsCompact K)
    {φ : singularCochain E ℚ n} (hφK : IsVanishingOn φ Kᶜ)
    (hφ : singularCoboundary ℚ E ℚ n φ = 0) {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌}
    (hσ : ∀ t, toMap σ t ∈ U) :
    equivariantCoboundary a (twistedLiftSum hp u K φ) σ = 0 := by
  have hF := finite_liftsMeeting hp hK σ
  have h : ∀ i : Fin (n + 2), twistedLiftSum hp u K φ ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) =
      ∑ σ' ∈ hF.toFinset, MonoidAlgebra.single (u (toMap σ' (stdSimplex.vertex (i.succAbove 0))))
        ((φ ((TopCat.toSSet.obj (TopCat.of E)).δ i σ') : ℚ) : ℂ) := fun i =>
    (twistedLiftSum_map hp (SimplexCategory.δ i) hφK hσ).trans
      (finsum_mem_eq_finite_toFinset_sum _ hF)
  have h0 : MonoidAlgebra.single (edgeValue a 0 1 (Fin.zero_le _) σ) (1 : ℂ) *
      twistedLiftSum hp u K φ ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) =
      ∑ σ' ∈ hF.toFinset, MonoidAlgebra.single (u (toMap σ' (stdSimplex.vertex 0)))
        ((φ ((TopCat.toSSet.obj (TopCat.of E)).δ 0 σ') : ℚ) : ℂ) := by
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' hσ' => ?_
    rw [edgeValue_of_mem_liftsMeeting hp hu _ (hF.mem_toFinset.1 hσ').1,
      MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    exact inv_mul_cancel_right _ _
  rw [equivariantCoboundary, h0]
  simp only [h, Fin.succ_succAbove_zero, Finset.smul_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun σ' _ => ?_
  have hc := congrArg ((MonoidAlgebra.singleAddHom (u (toMap σ' (stdSimplex.vertex 0)))).comp
    (Rat.castHom ℂ).toAddMonoidHom) (congrFun hφ σ')
  rw [singularCoboundary_apply, map_sum, Fin.sum_univ_succ, Pi.zero_apply, map_zero] at hc
  simpa [map_zsmul] using hc

include hu in
/-- **The twisted transfer** of a cocycle with compact support is a twisted cocycle. -/
theorem exists_twistedTransfer [T2Space X] (hU : IsOpen U) (ha : IsGroupCocycle a)
    (hK : IsCompact K) {φ : singularCochain E ℚ n} (hφK : IsVanishingOn φ Kᶜ)
    (hφ : singularCoboundary ℚ E ℚ n φ = 0) :
    ∃ Φ : singularCochain X (MonoidAlgebra ℂ Γ) n, equivariantCoboundary a Φ = 0 ∧
      Φ ∈ vanishingCochains (coverProj hp '' K)ᶜ n ∧
      ∀ σ, (∀ t, toMap σ t ∈ U) → Φ σ = twistedLiftSum hp u K φ σ := by
  have hZ : IsClosed (coverProj hp '' K) := (hK.image (coverProj hp).continuous).isClosed
  have hZU : coverProj hp '' K ⊆ U := by
    rintro _ ⟨e, -, rfl⟩
    exact coverProj_mem hp e
  have hoff : ∀ {m : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌) (φ : singularCochain E ℚ m),
      (∀ t, toMap σ t ∈ (coverProj hp '' K)ᶜ) → twistedLiftSum hp u K φ σ = 0 := fun σ φ hσ => by
    rw [twistedLiftSum, liftsMeeting_eq_empty_of_forall_notMem hp hσ, finsum_mem_empty]
  have hcov : ⋃ V ∈ ({U, (coverProj hp '' K)ᶜ} : Set (Set X)), interior V = univ := by
    rw [biUnion_insert, biUnion_singleton, hU.interior_eq, hZ.isOpen_compl.interior_eq,
      eq_univ_iff_forall]
    exact fun y => (em (y ∈ coverProj hp '' K)).imp (fun h => hZU h) id
  obtain ⟨Φ, hΦ, hΦs⟩ := InfiniteRank.exists_cocycle_eq_on_small hcov ha
    (twistedLiftSum hp u K φ) (by
      rintro σ ⟨V, hV | hV, hσV⟩
      · exact equivariantCoboundary_twistedLiftSum hp hu hK hφK hφ fun t => hV ▸ hσV ⟨t, rfl⟩
      · have hσ : ∀ i : Fin (n + 2), twistedLiftSum hp u K φ
            ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) = 0 := fun i =>
          hoff _ _ (forall_toMap_map_mem _ fun t => (show V = _ from hV) ▸ hσV ⟨t, rfl⟩)
        simp [equivariantCoboundary, hσ])
  refine ⟨Φ, hΦ, mem_relativeCochains_iff_forall.2 fun σ hσ => ?_,
    fun σ hσ => hΦs σ ⟨U, Or.inl rfl, range_subset_iff.2 hσ⟩⟩
  rw [hΦs σ ⟨_, Or.inr rfl, range_subset_iff.2 hσ⟩]
  exact hoff σ φ hσ

/-- A sum over the lifts that meet a set is a sum over the translates of one lift. -/
theorem finsum_liftsMeeting_eq {A : Type*} [AddCommMonoid A]
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} {s : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌}
    (hs : singularSimplexMap n (coverProj hp) s = σ)
    {f : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ → A}
    (hf : ∀ s', (∀ t, toMap s' t ∉ K) → f s' = 0) :
    ∑ᶠ s' ∈ liftsMeeting hp K σ, f s' =
      ∑ᶠ g : G, f (singularSimplexMap n (translate hp g) s) := by
  have hdeck : ∀ g : G,
      singularSimplexMap n (coverProj hp) (singularSimplexMap n (translate hp g) s) =
        σ := fun g => hs ▸ ext_toMap fun t => by
    simp only [toMap_singularSimplexMap]
    exact coverProj_vadd hp g _
  have := hp.isCancelVAdd
  refine (finsum_mem_eq_of_bijOn (s := {g | singularSimplexMap n (translate hp g) s ∈
      liftsMeeting hp K σ}) (t := liftsMeeting hp K σ)
      (f := fun g => f (singularSimplexMap n (translate hp g) s)) (g := f)
      (fun g => singularSimplexMap n (translate hp g) s)
      ⟨fun g hg => hg, fun g _ g' _ h => ?_, fun s' hs' => ?_⟩ fun _ _ => rfl).symm.trans ?_
  · have h' := congrArg (fun τ => toMap τ (stdSimplex.vertex 0)) h
    simp only [toMap_singularSimplexMap] at h'
    exact IsCancelVAdd.right_cancel _ _ _ h'
  · obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 (Subtype.ext
      (congrArg (fun τ => toMap τ (stdSimplex.vertex 0)) (hs'.1.trans hs.symm) :) :
        p (toMap s' (stdSimplex.vertex 0)) = p (toMap s (stdSimplex.vertex 0)))
    have h : singularSimplexMap n (translate hp g) s = s' :=
      lift_simplex_unique hp ((hdeck g).trans hs'.1.symm) (t₀ := stdSimplex.vertex 0) hg
    exact ⟨g, show singularSimplexMap n (translate hp g) s ∈ _ from h.symm ▸ hs', h⟩
  · rw [← finsum_mem_univ fun g => f (singularSimplexMap n (translate hp g) s)]
    refine finsum_mem_inter_support_eq' _ _ _ fun g hg => ⟨fun _ => trivial, fun _ => ?_⟩
    by_contra hc
    exact hg (hf _ fun t ht => hc ⟨hdeck g, t, ht⟩)

variable {q r : ℕ} {K' : Set E} {Φ : singularCochain X (MonoidAlgebra ℂ Γ) q}
  {Φ' : singularCochain X (MonoidAlgebra ℂ Γ) r} {φ : singularCochain E ℚ q}
  {φ' : singularCochain E ℚ r}

include hu in
/-- **The twisted product of two transfers** on a simplex in `U`: the sum over the covering
transformations `g` of the products of the translates of the first cochain with the second, each
with the group element by which `g` changes the trivialisation. -/
theorem twistedCup_twistedTransfer [T2Space X] (hK : IsCompact K) (hK' : IsCompact K')
    (hφ : IsVanishingOn φ Kᶜ) (hφ' : IsVanishingOn φ' K'ᶜ)
    (hΦ : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ σ = twistedLiftSum hp u K φ σ)
    (hΦ' : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ' σ = twistedLiftSum hp u K' φ' σ)
    {h : G → Γ} (hh : ∀ g e, (u (g +ᵥ e))⁻¹ * u e = h g)
    {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌} (hσ : ∀ t, toMap σ t ∈ U) :
    (Function.support fun g => liftSum hp K' (cochainCupAux (LinearMap.mul ℚ ℚ) q r n
        (singularCochainMap ℚ ℚ q (translate hp g) φ) φ') σ).Finite ∧
      twistedCup a q r n Φ Φ' σ = ∑ᶠ g, MonoidAlgebra.single (h g)
        ((liftSum hp K' (cochainCupAux (LinearMap.mul ℚ ℚ) q r n
          (singularCochainMap ℚ ℚ q (translate hp g) φ) φ') σ : ℚ) : ℂ) := by
  have hF := finite_liftsMeeting hp hK σ
  have hF' := finite_liftsMeeting hp hK' σ
  have := hp.isCancelVAdd
  -- the values at the front faces of the translates of a lift
  have hfin : ∀ s, singularSimplexMap n (coverProj hp) s = σ →
      {g | φ ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace q n).op
        (singularSimplexMap n (translate hp g) s)) ≠ 0}.Finite := fun s hs => by
    refine (hF.preimage (f := fun g => singularSimplexMap n (translate hp g) s)
      fun g _ g' _ h => ?_).subset fun g hg => ?_
    · have h' := congrArg (fun τ => toMap τ (stdSimplex.vertex 0)) h
      simp only [toMap_singularSimplexMap] at h'
      exact IsCancelVAdd.right_cancel _ _ _ h'
    · refine ⟨hs ▸ ext_toMap fun t => ?_, ?_⟩
      · simp only [toMap_singularSimplexMap]
        exact coverProj_vadd hp g _
      · by_contra hc
        exact hg (hφ _ (forall_toMap_map_mem _ fun t ht => hc ⟨t, ht⟩))
  have hcup : ∀ g, liftSum hp K' (cochainCupAux (LinearMap.mul ℚ ℚ) q r n
      (singularCochainMap ℚ ℚ q (translate hp g) φ) φ') σ =
      ∑ s ∈ hF'.toFinset, φ ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace q n).op
          (singularSimplexMap n (translate hp g) s)) *
        φ' ((TopCat.toSSet.obj (TopCat.of E)).map (backFace r n).op s) := fun g => by
    rw [liftSum, finsum_mem_eq_finite_toFinset_sum _ hF']
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [cochainCupAux_apply, LinearMap.mul_apply']
    exact congrArg (φ · * _) (NatTrans.naturality_apply
      (TopCat.toSSet.map (TopCat.ofHom (translate hp g))) (frontFace q n).op s)
  refine ⟨(hF'.biUnion fun s hs => hfin s hs.1).subset fun g hg => ?_, ?_⟩
  · rw [Function.mem_support, hcup] at hg
    obtain ⟨s, hs, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    exact mem_biUnion (hF'.mem_toFinset.1 hs) (left_ne_zero_of_mul hs')
  -- the two factors
  let f : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ → MonoidAlgebra ℂ Γ := fun s =>
    MonoidAlgebra.single (u (toMap s (stdSimplex.vertex 0)))⁻¹
      ((φ ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace q n).op s) : ℚ) : ℂ)
  have h1 : adjointElement (Φ ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace q n).op σ)) =
      ∑ᶠ s ∈ liftsMeeting hp K σ, f s := by
    have h0 : (frontFace q n).toOrderHom 0 = 0 := Fin.ext (Nat.zero_min n)
    rw [hΦ _ (forall_toMap_map_mem _ hσ), twistedLiftSum_map hp _ hφ hσ,
      finsum_mem_eq_finite_toFinset_sum _ hF, finsum_mem_eq_finite_toFinset_sum _ hF, h0]
    refine (map_sum adjointAddHom _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
    exact (adjointElement_single _ _).trans (by rw [map_ratCast])
  have h2 : edgeFromZero a ((backFace r n).toOrderHom 0) σ *
      Φ' ((TopCat.toSSet.obj (TopCat.of X)).map (backFace r n).op σ) =
      ∑ s ∈ hF'.toFinset, MonoidAlgebra.single (u (toMap s (stdSimplex.vertex 0)))
        ((φ' ((TopCat.toSSet.obj (TopCat.of E)).map (backFace r n).op s) : ℚ) : ℂ) := by
    rw [hΦ' _ (forall_toMap_map_mem _ hσ), twistedLiftSum_map hp _ hφ' hσ,
      finsum_mem_eq_finite_toFinset_sum _ hF', Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [edgeFromZero, edgeValue_of_mem_liftsMeeting hp hu _ (hF'.mem_toFinset.1 hs).1,
      MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel_right]
  rw [twistedCup, h1, h2, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun s hs => ?_)
    ((finsum_sum_comm hF'.toFinset (fun g s => MonoidAlgebra.single (h g)
      (((φ ((TopCat.toSSet.obj (TopCat.of E)).map (frontFace q n).op
          (singularSimplexMap n (translate hp g) s)) *
        φ' ((TopCat.toSSet.obj (TopCat.of E)).map (backFace r n).op s) : ℚ)) : ℂ))
      fun s hs => ?_).symm.trans (finsum_congr fun g => ?_))
  · have hs' := (hF'.mem_toFinset.1 hs).1
    rw [finsum_liftsMeeting_eq hp hs' (f := f) fun s' h' => by
      simp [f, hφ _ (forall_toMap_map_mem _ h')], finsum_mul' _ _
        ((hfin s hs').subset fun g hg hc => hg (by simp only [f, hc]; simp))]
    refine finsum_congr fun g => ?_
    simp only [f, MonoidAlgebra.single_mul_single, toMap_singularSimplexMap]
    rw [show (translate hp g).comp (toMap s) (stdSimplex.vertex 0) =
      g +ᵥ toMap s (stdSimplex.vertex 0) from rfl, hh, Rat.cast_mul]
  · exact (hfin s (hF'.mem_toFinset.1 hs).1).subset fun g hg hc => hg (by simp only [hc]; simp)
  · rw [hcup, Rat.cast_sum, ← MonoidAlgebra.singleAddHom_apply, map_sum]
    rfl

include hu in
/-- **The twisted product of two transfers** on a chain in `U`. -/
theorem cupValue_twistedTransfer [T2Space X] (hK : IsCompact K) (hK' : IsCompact K')
    (hφ : IsVanishingOn φ Kᶜ) (hφ' : IsVanishingOn φ' K'ᶜ)
    (hΦ : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ σ = twistedLiftSum hp u K φ σ)
    (hΦ' : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ' σ = twistedLiftSum hp u K' φ' σ)
    {h : G → Γ} (hh : ∀ g e, (u (g +ᵥ e))⁻¹ * u e = h g) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X U n) :
    (Function.support fun g => linearCombination ℤ (liftSum hp K'
        (cochainCupAux (LinearMap.mul ℚ ℚ) q r n (singularCochainMap ℚ ℚ q (translate hp g) φ) φ'))
          c).Finite ∧
      cupValue a q r n c Φ Φ' = ∑ᶠ g, MonoidAlgebra.single (h g)
        ((linearCombination ℤ (liftSum hp K' (cochainCupAux (LinearMap.mul ℚ ℚ) q r n
          (singularCochainMap ℚ ℚ q (translate hp g) φ) φ')) c : ℚ) : ℂ) := by
  let F : G → singularCochain X ℚ n := fun g => liftSum hp K' (cochainCupAux (LinearMap.mul ℚ ℚ)
    q r n (singularCochainMap ℚ ℚ q (translate hp g) φ) φ')
  have hσ : ∀ σ ∈ c.support, (Function.support fun g => F g σ).Finite ∧
      twistedCup a q r n Φ Φ' σ = ∑ᶠ g, MonoidAlgebra.single (h g) ((F g σ : ℚ) : ℂ) :=
    fun σ hσ => twistedCup_twistedTransfer hp hu hK hK' hφ hφ' hΦ hΦ' hh
      ((mem_singularChainsIn_iff c).1 hc σ hσ)
  have hfin : ∀ σ ∈ c.support, (Function.support fun g =>
      MonoidAlgebra.single (h g) ((F g σ : ℚ) : ℂ)).Finite := fun σ hσ' =>
    (hσ σ hσ').1.subset fun g hg hc => hg (by
      simp only [show F g σ = 0 from hc, Rat.cast_zero, MonoidAlgebra.single_zero])
  refine ⟨(c.support.finite_toSet.biUnion fun σ h => (hσ σ h).1).subset fun g hg => ?_, ?_⟩
  · rw [Function.mem_support, Finsupp.linearCombination_apply, Finsupp.sum] at hg
    obtain ⟨σ, h, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    exact mem_biUnion h (right_ne_zero_of_smul h')
  · rw [cupValue_apply, Finsupp.linearCombination_apply, Finsupp.sum]
    refine (Finset.sum_congr rfl fun σ h' => by
      rw [(hσ σ h').2, smul_finsum' _ (hfin σ h')]).trans
      ((finsum_sum_comm c.support (fun g σ => c σ • MonoidAlgebra.single (h g) ((F g σ : ℚ) : ℂ))
        fun σ h' => (hfin σ h').subset fun g hg => right_ne_zero_of_smul hg).symm.trans
          (finsum_congr fun g => ?_))
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Rat.cast_sum,
      ← MonoidAlgebra.singleAddHom_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have key : ∀ (m : ℤ) (x : ℚ), m • MonoidAlgebra.single (h g) (x : ℂ) =
        MonoidAlgebra.single (h g) ((m • x : ℚ) : ℂ) := fun m x => by
      rw [MonoidAlgebra.smul_single, zsmul_eq_mul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
    exact key _ _

/-- The value of a transfer on a chain is the value of the cochain on the lifted chain. -/
theorem linearCombination_liftSum [T2Space X] (hK : IsCompact K) (ω : singularCochain E ℚ n)
    (c : singularChain X n) :
    linearCombination ℤ (liftSum hp K ω) c = linearCombination ℤ ω (liftChain hp K c) := by
  rw [← Finsupp.sum_single c, Finsupp.sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finsupp.smul_single_one σ (c σ), map_smul, map_smul, map_smul,
    linearCombination_liftChain_single hp hK, Finsupp.linearCombination_single, one_smul]

include hu in
/-- **The twisted product of two transfers** on a fundamental chain: the sum over the covering
transformations `g` of the cup pairings of the translates of the first cocycle with the second,
each with the group element by which `g` changes the trivialisation. -/
theorem cupValue_twistedTransfer_eq_cupPairing [T2Space X] [T2Space E]
    {O : singularChain X n → X → Prop} (hO : IsOrientation O) (hU : IsOpen U) (hqr : q + r = n)
    (hK : IsCompact K) (hK' : IsCompact K') (hφK : IsVanishingOn φ Kᶜ)
    (hφK' : IsVanishingOn φ' K'ᶜ) (hφ : singularCoboundary ℚ E ℚ q φ = 0)
    (hφ' : singularCoboundary ℚ E ℚ r φ' = 0)
    (hΦ : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ σ = twistedLiftSum hp u K φ σ)
    (hΦ' : ∀ σ, (∀ t, toMap σ t ∈ U) → Φ' σ = twistedLiftSum hp u K' φ' σ)
    {h : G → Γ} (hh : ∀ g e, (u (g +ᵥ e))⁻¹ * u e = h g) {c : singularChain X n}
    (hcU : c ∈ singularChainsIn X U n) (hc : IsOrientedFundamentalChain O (coverProj hp '' K') c) :
    (Function.support fun g => Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
        (singularCochainMap ℚ ℚ q (translate hp g) φ) φ').Finite ∧
      cupValue a q r n c Φ Φ' = ∑ᶠ g, MonoidAlgebra.single (h g)
        ((Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
          (singularCochainMap ℚ ℚ q (translate hp g) φ) φ' : ℚ) : ℂ) := by
  have key : ∀ g, linearCombination ℤ (liftSum hp K' (cochainCupAux (LinearMap.mul ℚ ℚ) q r n
      (singularCochainMap ℚ ℚ q (translate hp g) φ) φ')) c =
      Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
        (singularCochainMap ℚ ℚ q (translate hp g) φ) φ' := fun g => by
    rw [linearCombination_liftSum hp hK', Oriented.cupPairing_eq
      (hO.pullback (isLocalHomeomorph_coverProj hp hU)) isOpen_univ hqr (by
        rw [cocyclesOn_univ]
        exact (singularCocycleMap ℚ ℚ q (translate hp g) ⟨φ, hφ⟩).2) hφ' hK' (subset_univ _) hφK'
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
      (isOrientedFundamentalChain_liftChain hp hO hU hK' hcU hc)]
  simp only [← key]
  exact cupValue_twistedTransfer hp hu hK hK' hφK hφK' hΦ hΦ' hh hcU

omit [Group Γ] in
/-- The twisted transfer with all group elements forgotten is the transfer. -/
theorem lift_twistedLiftSum [Group Γ] [T2Space X] (hK : IsCompact K) (φ : singularCochain E ℚ n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    MonoidAlgebra.lift ℂ ℂ Γ 1 (twistedLiftSum hp u K φ σ) = ((liftSum hp K φ σ : ℚ) : ℂ) := by
  have hF := finite_liftsMeeting hp hK σ
  rw [twistedLiftSum, liftSum, finsum_mem_eq_finite_toFinset_sum _ hF,
    finsum_mem_eq_finite_toFinset_sum _ hF, map_sum, Rat.cast_sum]
  exact Finset.sum_congr rfl fun s _ => by simp

/-- **The trivialisation.**  A system of coefficients that is trivial on the loops of the covering
space is a quotient on its edges, and a covering transformation changes this trivialisation by the
value of the system on the paths from the base point to its image. -/
theorem exists_trivialisation [PathConnectedSpace E] (ha : IsGroupCocycle a) (e₀ : E)
    (h : ∀ γ : Path e₀ e₀, a (ofPath (γ.map (coverProj hp).continuous)) = 1) :
    ∃ (u : E → Γ) (v : G → Γ), (∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
        a (singularSimplexMap 1 (coverProj hp) e) =
          u (toMap e (stdSimplex.vertex 0)) * (u (toMap e (stdSimplex.vertex 1)))⁻¹) ∧
      (∀ g e, (u (g +ᵥ e))⁻¹ * u e = v g) ∧
      ∀ g (γ : Path e₀ (g +ᵥ e₀)), a (ofPath (γ.map (coverProj hp).continuous)) = v g := by
  have ha' := isCocycle_of_isGroupCocycle ha
  have hpath : ∀ {x y : E} (γ : Path x y), singularSimplexMap 1 (coverProj hp) (ofPath γ) =
      ofPath (γ.map (coverProj hp).continuous) := fun γ =>
    ext_toMap fun t => by simp [toMap_singularSimplexMap, toMap_ofPath]
  have hv : ∀ {x y : E} (γ : Path x y), toMap (ofPath γ) (stdSimplex.vertex 0) = x ∧
      toMap (ofPath γ) (stdSimplex.vertex 1) = y := fun γ => by
    constructor <;> rw [toMap_ofPath] <;> simp
  obtain ⟨u, hu⟩ := Twisted.IsCocycle.exists_gauge_of_loops_eq
    (b := fun _ => (1 : Γ)) (ha'.comp_singularSimplexMap (coverProj hp)) (fun τ => one_mul 1) e₀
    fun γ => (congrArg a (hpath γ)).trans (h γ)
  have hu' : ∀ e : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      a (singularSimplexMap 1 (coverProj hp) e) = u (toMap e (stdSimplex.vertex 0)) * (u e₀)⁻¹ *
        (u (toMap e (stdSimplex.vertex 1)) * (u e₀)⁻¹)⁻¹ := fun e => by
    have h1 := congrFun hu e
    simp only [Twisted.gauge, Function.comp_apply] at h1
    rw [mul_assoc, inv_mul_eq_one] at h1
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    exact eq_mul_inv_of_mul_eq h1.symm
  refine ⟨fun e => u e * (u e₀)⁻¹, fun g => (u (g +ᵥ e₀) * (u e₀)⁻¹)⁻¹, hu', fun g e => ?_,
    fun g γ => ?_⟩
  · let γ := PathConnectedSpace.somePath e₀ e
    let γ' : Path (g +ᵥ e₀) (g +ᵥ e) := γ.map (translate hp g).continuous
    have h1 := hu' (ofPath γ)
    have h2 := hu' (ofPath γ')
    have h3 : singularSimplexMap 1 (coverProj hp) (ofPath γ') =
        singularSimplexMap 1 (coverProj hp) (ofPath γ) := ext_toMap fun t => by
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply, toMap_ofPath]
      exact coverProj_vadd hp g _
    rw [h3, h1, (hv γ).1, (hv γ).2, (hv γ').1, (hv γ').2, mul_inv_cancel, one_mul,
      ← inv_mul_eq_iff_eq_mul] at h2
    rw [← h2, inv_mul_cancel_right]
  · rw [← hpath, hu', (hv γ).1, (hv γ).2, mul_inv_cancel, one_mul]

end FarTopology.Rho

end
