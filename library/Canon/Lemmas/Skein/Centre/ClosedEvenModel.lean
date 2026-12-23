/-
The centre of the skein algebra of a closed surface at a root of unity of order divisible by four.
-/
import Canon.Lemmas.Skein.Centre.AdjoinAssembly
import Canon.Lemmas.Skein.Centre.ClosedModel
import Canon.Lemmas.Skein.Centre.ConeCurveTaut
import Canon.Lemmas.Skein.Centre.ConeOrder
import Canon.Lemmas.Skein.Centre.ConeTwistEven
import Canon.Lemmas.Skein.Centre.EvenAdjoinTransfer
import Canon.Lemmas.Skein.Centre.NormalEvenFilled
import Canon.Lemmas.Skein.ClosedDomain.ConeCentreEven
import Canon.Lemmas.Surface.PantsPattern.ConeColouring
import Canon.Lemmas.Surface.PantsPattern.EdgeFormConeFour

/-!
# The centre of the skein algebra of a closed surface when four divides the order

Let `F` be a closed oriented surface of genus at least two and `ζ` a complex root of unity whose
order `n` is divisible by `4`, so that `N = n / 4` is the order of `ζ ^ 4`.  The centre of
`K_ζ(F)` consists of the images of the even skeins under a Chebyshev–Frobenius homomorphism of
level `N`.

On the model surface of a pants pattern the leading term of a central element has edge numbers
`g` in the cone which pair in multiples of `4 N` with the triangular cone.  So the key of `g` is
`N` times the key of a vector `g₁` of the cone which pairs in multiples of `4`, and the faces can
be coloured so that a normal curve with the edge numbers `g₁` is an even diagram.

## Main results

* `Skein.SkeinAlgebra.center_le_map_evenSubmodule_of_pantsPattern`: the model.
* `Skein.SkeinAlgebra.center_eq_adjoin_image_evenSubmodule_of_isOfType_closed`: all closed
  surfaces of genus at least two.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum Surface

noncomputable section

namespace Skein

namespace SkeinAlgebra

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] [SecondCountableTopology S]
  {P Γ : Type*} [Finite P] [Finite Γ]

/-- On the closed surface triangulated along a pants pattern, at `A = w⁻²` of order divisible by
`4`, every central element of the skein algebra is the image of an even skein under a
Chebyshev–Frobenius homomorphism whose values on the even skeins are central. -/
theorem center_le_map_evenSubmodule_of_pantsPattern [ConnectedSpace S] {R : Type*}
    [CommRing R] [IsDomain R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S) {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hST : IsSmoothClosedTriangulation o T lam) {Q : PantsPattern P Γ} (hQ : T.side = Q.side)
    (hω : ∀ i, ∃ v : Γ → ℤ, v i ≠ 0 ∧
      ∀ p, v (Q.curve p 0) + v (Q.curve p 1) + v (Q.curve p 2) = 0)
    (hw : IsOfFinOrder (w⁻¹ ^ 2)) (h4 : 4 ∣ orderOf (w⁻¹ ^ 2)) {N : ℕ}
    (hN : N = orderOf ((w⁻¹ ^ 2) ^ 4)) {Aε : Rˣ}
    (Ch : SkeinAlgebra o R Aε →ₐ[R] SkeinAlgebra o R (w⁻¹ ^ 2))
    (hCh : IsChebyshevFrobenius N Ch.toLinearMap)
    (hcen : ∀ x ∈ evenSubmodule o R Aε,
      Ch x ∈ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2)))
    {z : SkeinAlgebra o R (w⁻¹ ^ 2)}
    (hz : z ∈ Subalgebra.center R (SkeinAlgebra o R (w⁻¹ ^ 2))) :
    z ∈ (evenSubmodule o R Aε).map Ch.toLinearMap := by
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
  have hN0 : 0 < N := by
    rw [hN]
    exact (hw.pow (n := 4)).orderOf_pos
  have hn : orderOf (w⁻¹ ^ 2) = 4 * N := by
    rw [hN, hw.orderOf_pow, Nat.gcd_eq_right h4, Nat.mul_div_cancel' h4]
  refine center_le_map_of_leading_isNormalCurve w o hU lam hST.isSmooth
    PantsPattern.coneDegree (fun k k' hk hk' => PantsPattern.coneDegree_add hk hk')
    (fun m k hm h => PantsPattern.coneDegree_lt hm h) Q.triangularConeVectors Q.coneVectors
    (fun k hk => hk.1) (fun k hk k' hk' => Q.add_mem_triangularConeVectors hk hk')
    (fun C k hC hk => hC.isSmoothMulticurve_image_val_of_triangularCone hST hQ hk)
    (fun C k C' k' hC hk hC' hiso => hC.coneDegree_le_of_triangularCone hST hQ hω hk hC' hiso)
    Q.lexConeKey Q.lexConeKey_add
    (fun C k C' k' hC hk hC' hk' hiso =>
      Q.lexConeKey_eq_iff.2 (hC.coneKey_eq_of_triangularCone hST hQ hω hk hC' hk' hiso))
    (fun C k C' k' hC hk hC' hk' h =>
      curveClass_image_val_eq_of_coneKey o R (w⁻¹ ^ 2) hST hQ hC hk hC' hk'
        (Q.lexConeKey_eq_iff.1 h))
    hC₀ (fun g hg => Q.exists_nsmul_omegaVector_add_mem hg)
    (fun g hg => Q.nsmul_mem_coneVectors hg N)
    (fun k hk k' hk' h => Q.coneDegree_eq_of_coneKey_eq hk hk' (Q.lexConeKey_eq_iff.1 h))
    (fun C C₁ k k₁ hC hk hC₁ hsub =>
      hC.mem_coneVectors_of_subset hST.isSmooth hside hk hC₁ hsub)
    Ch (evenSubmodule o R Aε) hcen
    (fun C k hC hk => hCh.exists_isNormalCurve_nsmul_sub_mem_span w hST.isSmooth hside hN0 hC hk)
    ?_ (fun s => exists_algEquiv_algEquiv_forall_smoothIsotopic_coneVectors_evenSubmodule
      hST hQ hCh s) hz
  -- the radical of the edge form on the cone
  intro C g hC hg hcomm
  obtain ⟨g₁, hg₁, hkey₁, hfour⟩ := Q.exists_mem_coneVectors_coneKey_nsmul_eq_of_four_mul hg hN0
    (fun k' hk' => by
      obtain ⟨x', hx', -⟩ := hk'.1
      obtain ⟨C', hC'⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth
        (k := k') x' fun f j => by
          rw [hside]
          exact hx' f j
      have h2 := hcomm C' k' hC' hk'
      rw [zpow_sub, mul_inv_eq_one] at h2
      have h1 := Surface.orderOf_dvd_edgeForm_of_zpow_eq lam.side w h2
      rwa [hside, hn] at h1)
  obtain ⟨x₁, hx₁, hx₁0⟩ := hg₁
  have hx₁' : ∀ f j, g₁ (lam.side f j) = x₁ f j + x₁ f (j + 1) := fun f j => by
    rw [hside]
    exact hx₁ f j
  obtain ⟨C₁, hC₁⟩ :=
    IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth x₁ hx₁'
  obtain ⟨c, hc⟩ := Q.exists_colouring_of_forall_dvd_edgeForm hx₁ hfour
  refine ⟨C₁, g₁, hC₁, ⟨x₁, hx₁, hx₁0⟩, Q.lexConeKey_eq_iff.2 hkey₁,
    Submodule.subset_span ⟨_, ?_, rfl⟩⟩
  exact hC₁.isEvenDiagram_image_val_of_colouring hU o hST.isSmooth
    (hC₁.isSmoothMulticurve_image_val_of_coneVectors hST hQ hω ⟨x₁, hx₁, hx₁0⟩) x₁ hx₁' c
    (fun f j g l hne he => hc f j g l hne (by rwa [hside] at he))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **The centre of the skein algebra of a closed surface of genus at least two when `4` divides
the order of `ζ`.**  It is generated by the images of the even skeins under every
Chebyshev–Frobenius homomorphism of level `N = ord (ζ ^ 4)`. -/
theorem center_eq_adjoin_image_evenSubmodule_of_isOfType_closed (o : Manifold.Orientation I F)
    {g : ℕ} (hF : Surface.IsOfType F g 0 0) (hg : 2 ≤ g) (ζ : ℂˣ) (hζ : IsOfFinOrder ζ)
    (h4 : 4 ∣ orderOf ζ)
    (Ch : SkeinModule (thickenedOrientation o) ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2) →ₐ[ℂ]
      SkeinModule (thickenedOrientation o) ℂ ζ)
    (hCh : IsChebyshevFrobenius (orderOf (ζ ^ 4)) Ch.toLinearMap) :
    Subalgebra.center ℂ (SkeinModule (thickenedOrientation o) ℂ ζ) =
      Algebra.adjoin ℂ (Ch '' evenSubmodule o ℂ (ζ ^ orderOf (ζ ^ 4) ^ 2)) := by
  classical
  have hN0 : 0 < orderOf (ζ ^ 4) := (hζ.pow (n := 4)).orderOf_pos
  have hprim : IsPrimitiveRoot ((ζ : ℂ) ^ 4) (orderOf (ζ ^ 4)) := by
    have h := IsPrimitiveRoot.orderOf (ζ ^ 4)
    rwa [← IsPrimitiveRoot.coe_units_iff, Units.val_pow_eq_pow_val] at h
  refine center_eq_adjoin_image_evenSubmodule_of_isOfType_of_model o hF ζ hN0 hprim ?_ Ch hCh
  obtain ⟨P, Γ, _, _, Q, S, _, _, _, oS, V, T, U, lam, hc, ht, hconn, hbd, htype, hQ, hST, hω⟩ :=
    Surface.PantsPattern.exists_pantsModel g hg
  have : BoundarylessManifold (𝓡∂ 2) S := ModelWithCorners.Boundaryless.of_boundary_eq_empty hbd
  have := htype.secondCountableTopology
  refine ⟨S, inferInstance, inferInstance, inferInstance, htype.t2Space, oS, htype, fun Ch' hCh' => ?_⟩
  have hcen := fun x hx => KCF.map_mem_center_of_mem_evenSubmodule
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) oS ζ hN0 hprim hCh' (x := x) hx
  refine le_antisymm (fun z hz => ?_)
    (Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact hcen x hx))
  obtain ⟨z', hz'⟩ := IsAlgClosed.exists_pow_nat_eq ((ζ⁻¹ : ℂˣ) : ℂ) two_pos
  have hz0 : z' ≠ 0 := fun h0 => (ζ⁻¹).ne_zero (by rw [← hz', h0, zero_pow two_ne_zero])
  obtain ⟨w, rfl⟩ : ∃ w : ℂˣ, ζ = w⁻¹ ^ 2 := ⟨Units.mk0 z' hz0, by
    rw [inv_pow, eq_inv_iff_mul_eq_one]
    exact Units.ext (by simp [hz'])⟩
  obtain ⟨x, hx, rfl⟩ := center_le_map_evenSubmodule_of_pantsPattern w oS hST hQ hω hζ h4 rfl
    Ch' hCh' hcen hz
  exact Algebra.subset_adjoin ⟨x, hx, rfl⟩

end SkeinAlgebra

end Skein
