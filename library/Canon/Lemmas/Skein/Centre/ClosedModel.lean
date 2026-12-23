/-
The centre of the skein algebra of a closed surface triangulated along a pants pattern.
-/
import Canon.Lemmas.Skein.Centre.RootOrder
import Canon.Lemmas.Skein.ChebyshevFrobenius.Uniqueness
import Canon.Lemmas.Skein.ClosedDomain.ChebyshevCone
import Canon.Lemmas.Skein.ClosedDomain.ConeBox
import Canon.Lemmas.Skein.ClosedDomain.ConeCentre
import Canon.Lemmas.Skein.ClosedDomain.ConeMinimal
import Canon.Lemmas.Skein.ClosedDomain.ConeSub
import Canon.Lemmas.Skein.ClosedDomain.ConeTwistCentre
import Canon.Lemmas.Surface.IdealRealization.PantsModel
import Canon.Lemmas.Surface.PantsPattern.EdgeFormCone

/-!
# The centre of the skein algebra on the triangulation of a pants pattern

Let the closed surface `S` be triangulated by the closed triangles of a pants pattern `Q`, with
one vertex on every pants curve, and let `A = w⁻²` be a root of unity whose order is not
divisible by `4`, with `N` the order of `A ^ 4`.  The leading-term criterion for the centre
(`Skein.SkeinAlgebra.injective_and_center_le_range_of_leading_isNormalCurve`) applies to the
cone of `Q`: a Chebyshev-Frobenius homomorphism of level `N` with central values into the skein
algebra of `S` at `A` is injective, and its image contains the centre.

The hypotheses of the criterion are those of the criterion for zero divisors on the cone,
together with the following.  The cone is stable under multiples and under passing to a part of
a subset in normal position, and the key determines the degree on it.  The homomorphism sends a
class with edge numbers `k` to a class with the edge numbers `N • k`, up to classes with smaller
edge numbers.  If the monomial of the edge numbers `g` of the cone commutes with those of the
triangular cone, then the order of `A` divides the values of the edge form on `g`, and the key
of `g` is `N` times the key of edge numbers of the cone, because `N` is odd and the order of `A`
is `N` or `2 * N`.  Finally the twists which carry finitely many isotopy classes into the cone
act on the two skein algebras compatibly with the homomorphism.

## Main results

* `Skein.SkeinAlgebra.injective_and_center_le_range_of_pantsPattern`: the statement above.
* `Skein.SkeinAlgebra.exists_closedModel_injective_and_center_le_range`: for every genus
  `g ≥ 2`, a closed oriented surface of genus `g` on which every Chebyshev-Frobenius
  homomorphism of level `N` over `ℂ` is injective with the whole centre in its image.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum Surface

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {P Γ : Type*} [Finite P]
  [Finite Γ]

/-- **The centre, on the triangulation of a pants pattern.**  Let the connected surface `S`
without boundary be triangulated by the closed triangles of a pants pattern `Q`, with one vertex
on every pants curve, such that every pants curve has a non-zero value under integers on the
curves which add up to zero around every pair of pants, and let `lam` be the smooth ideal
triangulation of the complement of the vertices by the same triangles.  Let `A = w⁻²` have
finite order not divisible by `4`, let `N` be the order of `A ^ 4`, and let `Ch` be a
Chebyshev-Frobenius homomorphism of level `N` from the skein algebra of `S` at a parameter `Aε`
to its skein algebra at `A`, over a domain, with central values.  Then `Ch` is injective and
every central element of the skein algebra at `A` is a value of `Ch`. -/
theorem injective_and_center_le_range_of_pantsPattern [ConnectedSpace S] {R : Type*}
    [CommRing R] [IsDomain R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) {Q : PantsPattern P Γ} (hQ : T.side = Q.side)
    (hω : ∀ i, ∃ v : Γ → ℤ, v i ≠ 0 ∧
      ∀ p, v (Q.curve p 0) + v (Q.curve p 1) + v (Q.curve p 2) = 0)
    (hw : IsOfFinOrder (w⁻¹ ^ 2)) (h4 : ¬ 4 ∣ orderOf (w⁻¹ ^ 2)) {N : ℕ}
    (hN : N = orderOf ((w⁻¹ ^ 2) ^ 4)) {Aε : Rˣ}
    (Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (hcen : ∀ x, Ch x ∈ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2))) :
    Function.Injective Ch ∧ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2)) ≤ Ch.range := by
  classical
  cases nonempty_fintype P
  cases nonempty_fintype Γ
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  have hU : ((U : Set S)ᶜ).Finite := by
    rw [hST.coe_eq, compl_compl]
    exact T.finite_punctures
  obtain ⟨C₀, hC₀⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth
    (k := Q.omegaVector) Q.omegaCorner fun f j => by
      rw [hside]
      exact_mod_cast Q.omegaVector_side f j
  -- the key, in a linearly ordered group
  let e := Fintype.equivFin (Γ ⊕ (P × Fin 3) × (P × Fin 3))
  let κ : (Γ ⊕ P × Fin 3 × Bool → ℤ) →
      Lex (Fin (Fintype.card (Γ ⊕ (P × Fin 3) × (P × Fin 3))) → ℤ) :=
    fun k => toLex fun i => Q.coneKey k (e.symm i)
  have hκ : ∀ k k', κ k = κ k' → Q.coneKey k = Q.coneKey k' := by
    intro k k' h
    funext q
    have h1 := congrFun (toLex.injective h) (e q)
    simpa using h1
  have hκ' : ∀ k k', Q.coneKey k = Q.coneKey k' → κ k = κ k' := fun k k' h => by
    simp only [κ, h]
  have hκadd : ∀ k k', κ (k + k') = κ k + κ k' := fun k k' => by
    change toLex (fun i => Q.coneKey (k + k') (e.symm i)) =
      toLex (fun i => Q.coneKey k (e.symm i)) + toLex (fun i => Q.coneKey k' (e.symm i))
    rw [Q.coneKey_add]
    rfl
  -- the level
  have hN0 : 0 < N := by
    rw [hN]
    exact (hw.pow (n := 4)).orderOf_pos
  obtain ⟨hodd, hn₀⟩ := odd_orderOf_pow_four hw h4
  rw [← hN] at hodd hn₀
  refine injective_and_center_le_range_of_leading_isNormalCurve w o hU lam hST.isSmooth
    PantsPattern.coneDegree (fun k k' hk hk' => PantsPattern.coneDegree_add hk hk')
    (fun m k hm h => PantsPattern.coneDegree_lt hm h) Q.triangularConeVectors Q.coneVectors
    (fun k hk => hk.1) (fun k hk k' hk' => Q.add_mem_triangularConeVectors hk hk')
    (fun C k hC hk => hC.isSmoothMulticurve_image_val_of_triangularCone hST hQ hk) ?_
    κ hκadd
    (fun C k C' k' hC hk hC' hk' hiso =>
      hκ' _ _ (hC.coneKey_eq_of_triangularCone hST hQ hω hk hC' hk' hiso))
    (fun C k C' k' hC hk hC' hk' h =>
      curveClass_image_val_eq_of_coneKey o R (w⁻¹ ^ 2) hST hQ hC hk hC' hk' (hκ _ _ h))
    hC₀ (fun g hg => Q.exists_nsmul_omegaVector_add_mem hg) hN0
    (fun g hg => Q.nsmul_mem_coneVectors hg N)
    (fun k hk k' hk' h => Q.coneDegree_eq_of_coneKey_eq hk hk' (hκ _ _ h))
    (fun C C₁ k k₁ hC hk hC₁ hsub =>
      hC.mem_coneVectors_of_subset hST.isSmooth hside hk hC₁ hsub)
    Ch hcen
    (fun C k hC hk => hCh.exists_isNormalCurve_nsmul_sub_mem_span w hST.isSmooth hside hN0 hC hk)
    ?_ (fun s => exists_algEquiv_algEquiv_forall_smoothIsotopic_coneVectors hST hQ hCh s)
  · -- the least degree of an isotopy class
    intro C k C' k' hC hk hC' hiso
    obtain ⟨h1, h2⟩ := hC.apply_inl_le_and_sum_le_of_triangularCone hST hQ hω hk hC' hiso
    have hnn : ∀ c, 0 ≤ k (inl c) := fun c => (hk.2.1 c).le
    have hs : ∑ c, k (inl c) ≤ ∑ c, k' (inl c) := Finset.sum_le_sum fun c _ => h1 c
    have hs0 : 0 ≤ ∑ c, k (inl c) := Finset.sum_nonneg fun c _ => hnn c
    rw [PantsPattern.coneDegree, PantsPattern.coneDegree, Prod.Lex.toLex_le_toLex]
    by_cases h5 : ∑ c, k (inl c) = ∑ c, k' (inl c)
    · right
      refine ⟨by rw [h5], ?_⟩
      have h6 : ∀ c, k (inl c) = k' (inl c) := by
        have := (Finset.sum_eq_sum_iff_of_le fun c _ => h1 c).1 h5
        exact fun c => this c (Finset.mem_univ c)
      have h7 := h2 h6
      change (∑ e, k e).toNat ≤ (∑ e, k' e).toNat
      omega
    · left
      change (∑ c, k (inl c)).toNat < (∑ c, k' (inl c)).toNat
      omega
  · -- the radical of the edge form on the cone
    intro C g hC hg hcomm
    obtain ⟨g₁, hg₁, hkey₁⟩ := Q.exists_mem_coneVectors_coneKey_nsmul_eq hg hodd hn₀
      (fun k' hk' => by
        obtain ⟨x', hx', -⟩ := hk'.1
        obtain ⟨C', hC'⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth
          (k := k') x' fun f j => by
            rw [hside]
            exact hx' f j
        have h2 := hcomm C' k' hC' hk'
        rw [zpow_sub, mul_inv_eq_one] at h2
        have h1 := Surface.orderOf_dvd_edgeForm_of_zpow_eq lam.side w h2
        rwa [hside] at h1)
    obtain ⟨x₁, hx₁, hx₁0⟩ := hg₁
    obtain ⟨C₁, hC₁⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth
      (k := g₁) x₁ fun f j => by
        rw [hside]
        exact hx₁ f j
    exact ⟨C₁, g₁, hC₁, ⟨x₁, hx₁, hx₁0⟩, hκ' _ _ hkey₁⟩

/-- **A closed model of every genus at least two.**  Let `ζ` be a nonzero complex number whose
order is not divisible by `4`, `N` the order of `ζ ^ 4` and `ε = ζ ^ (N ^ 2)`.  For every
`g ≥ 2` there is a closed oriented surface of genus `g`, charted over the half-plane, on which
every Chebyshev-Frobenius homomorphism of level `N` from the skein algebra at `ε` to the skein
algebra at `ζ` is injective and has the whole centre of the skein algebra at `ζ` in its image:
the surface triangulated along a pants pattern. -/
theorem exists_closedModel_injective_and_center_le_range (ζ : ℂˣ) (h4 : ¬ 4 ∣ orderOf ζ)
    {N : ℕ} (hN : N = orderOf (ζ ^ 4)) {ε : ℂˣ} (hε : ε = ζ ^ (N ^ 2)) (g : ℕ) (hg : 2 ≤ g) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace (EuclideanHalfSpace 2) K)
      (_ : IsManifold (𝓡∂ 2) ∞ K) (_ : T2Space K) (oK : Manifold.Orientation (𝓡∂ 2) K),
      Surface.IsOfType K g 0 0 ∧
        ∀ Ch : SkeinModule (thickenedOrientation oK) ℂ ε →ₐ[ℂ]
            SkeinModule (thickenedOrientation oK) ℂ ζ,
          IsChebyshevFrobenius N Ch.toLinearMap →
            Function.Injective Ch ∧
              Subalgebra.center ℂ (SkeinModule (thickenedOrientation oK) ℂ ζ) ≤ Ch.range := by
  classical
  obtain ⟨P, Γ, _, _, Q, S, _, _, _, o, V, T, U, lam, hc, ht, hconn, hbd, htype, hQ, hST, hω⟩ :=
    Surface.PantsPattern.exists_pantsModel g hg
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.of_boundary_eq_empty hbd
  refine ⟨S, inferInstance, inferInstance, inferInstance, ht, o, htype, fun Ch hCh => ?_⟩
  -- the order of `ζ` and the level
  have hζ : IsOfFinOrder ζ :=
    orderOf_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => h4 (h0 ▸ dvd_zero 4))
  have hN0 : 0 < N := by
    rw [hN]
    exact (hζ.pow (n := 4)).orderOf_pos
  have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) N := by
    have h := IsPrimitiveRoot.orderOf (ζ ^ 4)
    rwa [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val, ← hN] at h
  have h2N : (ζ : ℂ) ^ (2 * N) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hN, pow_two_mul_orderOf_pow_four hζ h4, Units.val_one]
  -- the values of `Ch` are central
  subst hε
  have hcen := fun x => KCF.mem_center_of_isChebyshevFrobenius
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) o ζ hN0 hprim h2N hCh x
  -- a square root of `ζ⁻¹`
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ⁻¹ : ℂˣ) : ℂ) two_pos
  have hz0 : z ≠ 0 := fun h0 => (ζ⁻¹).ne_zero (by rw [← hz, h0, zero_pow two_ne_zero])
  have hζw : ζ = (Units.mk0 z hz0)⁻¹ ^ 2 := by
    rw [inv_pow, eq_inv_iff_mul_eq_one]
    exact Units.ext (by simp [hz])
  subst hζw
  exact injective_and_center_le_range_of_pantsPattern (Units.mk0 z hz0) o hST hQ hω hζ h4 hN Ch
    hCh hcen

end SkeinAlgebra

end Skein
