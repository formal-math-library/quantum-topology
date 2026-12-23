import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.AngleHomSurjective
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PlusOneKnot
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnimodularSurgery
import Canon.Other.Proofs.Lemmas.Topology.ExtendHom
import Canon.Other.Proofs.Lemmas.Topology.SmallLoops
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# A presentation of a homology sphere has unimodular linking matrix

A homomorphism of the group of a link complement which kills the longitudes of the tubes extends
to the surgery. When the linking matrix is singular modulo a prime, a vector in its kernel gives
such a homomorphism from the linking numbers, and it is not trivial, so the group of the surgery
is not perfect.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_perm_extending`
* `Canon.ClosedOrientedManifold.IsPresentedBy.isUnit_det`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

open SolidTorusCore Link Link.IsOpenTubeFamily

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M}

/-- A homomorphism of the group of a link complement which kills every based copy of the
longitudes extends, as permutations of its target, to the group of the surgery. -/
theorem Link.IsSurgeryGluing.exists_perm_extending {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin L.numComponents → ℝ × ℂ → M} (g : L.IsSurgeryGluing o τ ψ σ)
    (w₀ : ↥(L.sphereImage)ᶜ) {G : Type*} [Group G]
    (Q : FundamentalGroup ↥(L.sphereImage)ᶜ w₀ →* G)
    (hQ : ∀ i (y : ↥(L.sphereImage)ᶜ) (c : Path w₀ y) (l : Path y y),
      (∀ t : unitInterval, (l t).1 = toSphereThree (τ i ((t : ℝ), 1))) →
        Q (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm))) = 1) :
    ∃ Φ : FundamentalGroup M (g.exteriorMap w₀) →* Equiv.Perm G, ∀ γ,
      Φ (FundamentalGroup.map g.exteriorMap w₀ γ) = Equiv.mulRight (Q γ)⁻¹ := by
  have := g.t2Space
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have := L.pathConnectedSpace_compl_sphereImage
  obtain ⟨hT, hTd, hTo, hm, hE⟩ := g.exists_coresHomeomorph
  let T := newSolidTorus σ
  let E : ↥(L.sphereImage)ᶜ ≃ₜ coresCompl T := hE.homeomorph
  have : PathConnectedSpace (coresCompl T) := E.surjective.pathConnectedSpace E.continuous
  let R : C(↥(coresCompl T), ↥(L.sphereImage)ᶜ) := ⟨E.symm, E.symm.continuous⟩
  have hR : R (E w₀) = w₀ := E.symm_apply_apply w₀
  let Q' : FundamentalGroup (coresCompl T) (E w₀) →* G := Q.comp (FundamentalGroup.mapOfEq R hR)
  have hkill : ∀ i, KillsLoopsThrough Q' (coresMeridian hT hTd i) := fun i => by
    let c := PathConnectedSpace.somePath (E w₀) (coresMeridian hT hTd i 1)
    refine killsLoopsThrough_of_curve Q' _ c ?_
    show Q (FundamentalGroup.mapOfEq R hR _) = 1
    rw [mapOfEq_conj R hR]
    refine hQ i _ _ _ fun t => ?_
    have hoff : τ i ((t : ℝ), 1) ∈ L.complement := fun hm => by
      obtain ⟨j, s, e⟩ := mem_iUnion.1 hm
      rw [← g.tubes.core] at e
      exact zero_ne_one (g.tubes.eq_imp _ _ _ _ e).2.1
    refine congrArg Subtype.val (E.injective (a₂ := L.complementMap ⟨_, hoff⟩) ?_)
    show E (E.symm (coresMeridian hT hTd i (circlePath t))) = _
    rw [E.apply_symm_apply]
    refine Subtype.ext ?_
    show onSolidTorus (σ i) (1, ((circlePath t : Circle) : ℂ)) =
      ψ (toSphereThree (τ i ((t : ℝ), 1)))
    have hg := g.onSolidTorus_eq i 1 (circlePath t) one_pos
    simp only [Complex.ofReal_one, one_mul, Circle.coe_one] at hg
    rw [hg]
    exact congrArg (fun p => ψ (toSphereThree p))
      (onSolidTorus_tubeCover (g.tubes.periodic i) ((t : ℝ), 1))
  obtain ⟨Φ, hΦ⟩ := Canon.exists_perm_extending Q' (isOpen_coresCompl hT)
    (fun p hp V hV => by
      obtain ⟨i, a, δ, h0, hδ, hpW, hWV⟩ := exists_piece_subset_cores hT hp hV
      exact ⟨_, isOpen_image_piece (hT i) (hTo i) a hδ, hpW, hWV,
        isPathConnected_piece_coresCompl hT hTd i a h0 hδ⟩)
    fun p => by
      have hU := isOpen_coresCompl hT
      by_cases hp : p ∈ coresCompl T
      · obtain ⟨V, hV, hnull⟩ :=
          exists_nhds_loops_nullhomotopic (EuclideanSpace ℝ (Fin 3)) hU ⟨p, hp⟩
        refine ⟨Subtype.val '' V, hU.isOpenMap_subtype_val.image_mem_nhds hV, fun a c l hl => ?_⟩
        have hl' := Path.Homotopic.Quotient.eq.2 (hnull a l fun t => by
          obtain ⟨y, hy, e⟩ := hl t
          rwa [← Subtype.val_injective e])
        rw [show Path.Homotopic.Quotient.mk ((c.trans l).trans c.symm) =
            Path.Homotopic.Quotient.refl _ by
          simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hl']]
        exact map_one Q'
      · obtain ⟨i, a, δ, -, hδ, hpW, -⟩ := exists_piece_subset_cores hT hp Filter.univ_mem
        exact ⟨_, (isOpen_image_piece (hT i) (hTo i) a hδ).mem_nhds hpW, fun b c l hl =>
          kills_piece hT hTd Q' (hkill i) hδ c l hl⟩
  let Ec : C(↥(L.sphereImage)ᶜ, ↥(coresCompl T)) := ⟨E, E.continuous⟩
  refine ⟨Φ, fun γ => ?_⟩
  refine ((congrArg Φ (fundamentalGroup_map_comp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(coresCompl T, M)) Ec γ)).trans (hΦ _)).trans ?_
  congr 3
  show Q (FundamentalGroup.mapOfEq R hR _) = _
  refine congrArg Q ?_
  rw [FundamentalGroup.mapOfEq_apply]
  induction γ using Quotient.inductionOn with | _ q
  exact congrArg _ (Path.ext (funext fun t => E.symm_apply_apply (q t)))

/-- An integer matrix whose determinant is no unit kills a non-zero vector modulo some prime. -/
theorem exists_mulVec_eq_zero_of_not_isUnit_det {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (hA : ¬IsUnit A.det) :
    ∃ p : ℕ, p.Prime ∧ ∃ v : n → ZMod p, v ≠ 0 ∧ ∀ i, ∑ j, A i j • v j = 0 := by
  obtain ⟨p, hp, hdvd⟩ : ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ A.det := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (n := A.det.natAbs) fun h =>
      hA (Int.isUnit_iff_natAbs_eq.2 h)
    exact ⟨p, hp, Int.natCast_dvd.2 hdvd⟩
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((Int.castRingHom (ZMod p)).mapMatrix A).det = 0 := by
    rw [← RingHom.map_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine ⟨p, hp, v, hv, fun i => ?_⟩
  simpa [Matrix.mulVec, dotProduct, zsmul_eq_mul] using congrFun hAv i

namespace SpatialFramedLink

variable {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- If surgery on a framed link gives a space in which every homomorphism of the fundamental
groups to a commutative group is trivial, the linking matrix is unimodular. -/
theorem isUnit_det_of_forall_hom_eq_one (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hM : ∀ x : M, commutator (FundamentalGroup M x) = ⊤) : IsUnit F.linkingMatrix.det := by
  by_contra hdet
  obtain ⟨p, -, v, hv, hAv⟩ := exists_mulVec_eq_zero_of_not_isUnit_det _ hdet
  have := F.toLink.pathConnectedSpace_compl_sphereImage
  have := isPathConnected_iff_pathConnectedSpace.1 F.toLink.isPathConnected_complement
  obtain ⟨x⟩ : Nonempty ↥F.toLink.complement := inferInstance
  let w : (Fin F.numComponents → ℤ) →+ ZMod p :=
    { toFun := fun a => ∑ j, a j • v j
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib] }
  let Q : knotGroup F.toLink.sphereImage (F.toLink.complementMap x) →* Multiplicative (ZMod p) :=
    (AddMonoidHom.toMultiplicative w).comp (F.toLink.angleHom (F.toLink.complementMap x))
  obtain ⟨Φ, hΦ⟩ := g.exists_perm_extending (F.toLink.complementMap x) Q fun i y c l hl => by
    refine Multiplicative.toAdd.injective ?_
    show ∑ j, (F.toLink.angleHom _ _).toAdd j • v j = 0
    rw [angleHom_longitude hτ i c l hl]
    exact hAv i
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hv
  obtain ⟨γ, hγ⟩ := F.toLink.exists_angleHom_eq x (Pi.single k 1)
  have hQ : Q (FundamentalGroup.map F.toLink.complementMap x γ) ≠ 1 := fun h => hk <| by
    have h' : ∑ j, (Pi.single k 1 : Fin F.numComponents → ℤ) j • v j = 0 := by
      rw [← hγ]
      exact congrArg Multiplicative.toAdd h
    simpa [Pi.single_apply, ite_smul] using h'
  have hker : Φ.ker = ⊤ := top_le_iff.1 <| (hM _).ge.trans <| by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    obtain ⟨a', rfl⟩ := g.surjective_map_exterior _ a
    obtain ⟨b', rfl⟩ := g.surjective_map_exterior _ b
    refine MonoidHom.mem_ker.2 ?_
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, hΦ, hΦ]
    exact Equiv.ext fun z => by
      show z * (Q b')⁻¹ * (Q a')⁻¹ = z * (Q a')⁻¹ * (Q b')⁻¹
      exact mul_right_comm _ _ _
  have h1 : Φ (FundamentalGroup.map g.exteriorMap _
      (FundamentalGroup.map F.toLink.complementMap x γ)) = 1 :=
    MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_top _)
  rw [hΦ] at h1
  exact hQ (by simpa using congrArg (fun e : Equiv.Perm (Multiplicative (ZMod p)) => e 1) h1)

end SpatialFramedLink

/-- Every framed link that presents an integral homology sphere has unimodular linking matrix. -/
theorem ClosedOrientedManifold.IsPresentedBy.isUnit_det {M : ClosedOrientedManifold 3}
    {F : SpatialFramedLink} (h : M.IsPresentedBy F) (hM : IsIntegralHomologySphere M.carrier) :
    IsUnit F.linkingMatrix.det := by
  obtain ⟨N, ⟨L', hiso, τ, ψ, σ, hτ, g⟩, e, -⟩ := h
  obtain ⟨r, s, hs⟩ := hiso.exists_linkingMatrix_eq
  have hL : IsUnit L'.linkingMatrix.det :=
    L'.isUnit_det_of_forall_hom_eq_one hτ g fun y =>
      eq_top_iff.2 fun z _ => by
        let u := FundamentalGroup.mapOfEq (⟨e.symm, e.symm.continuous⟩ : C(M.carrier, N.carrier))
          (e.symm_apply_apply y)
        have hu : u (FundamentalGroup.map ⟨e, e.continuous⟩ y z) = z := by
          rw [FundamentalGroup.mapOfEq_apply]
          induction z using Quotient.inductionOn with | _ q
          exact congrArg _ (Path.ext (funext fun t => e.symm_apply_apply (q t)))
        refine (QuotientGroup.eq_one_iff z).1 ?_
        rw [← hu]
        exact DFunLike.congr_fun (hM.hom_eq_one _ (Abelianization.of.comp u))
          (FundamentalGroup.map ⟨e, e.continuous⟩ y z)
  have hL' : IsUnit ((L'.linkingMatrix.submatrix r r).det) := by
    rwa [Matrix.det_submatrix_equiv_self]
  have heq : L'.linkingMatrix.submatrix r r =
      Matrix.diagonal (fun i => (s i : ℤ)) * F.linkingMatrix *
        Matrix.diagonal (fun i => (s i : ℤ)) := by
    ext i k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply, hs, Units.val_mul]
    ring
  rw [heq, Matrix.det_mul, Matrix.det_mul] at hL'
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hL')

end Canon

end
