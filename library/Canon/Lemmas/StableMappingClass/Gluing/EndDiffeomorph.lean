/-
A diffeomorphism of bordisms from the empty manifold restricts to the outgoing ends.
-/
import Canon.Bordism.Empty
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# The restriction of a diffeomorphism of bordisms to the ends

An orientation-preserving diffeomorphism of bordisms from the empty manifold sends the boundary
to the boundary, so it restricts to a diffeomorphism of the outgoing ends.  This preserves the
orientations: moved by the collar uniqueness diffeomorphism, the diffeomorphism becomes the
product of the half line with its restriction near the ends, and the first factor is the identity.

## Main results

* `StableMappingClass.exists_endDiffeomorph`: the diffeomorphism of the ends.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open BordismB

variable {L L' : ClosedOrientedManifold 1}
  {W : BordismB (ClosedOrientedManifold.empty 1) L}
  {W' : BordismB (ClosedOrientedManifold.empty 1) L'}

/-- A diffeomorphism sends the outgoing end into the outgoing end, smoothly. -/
private theorem exists_contMDiff_end
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier) :
    ∃ φ : L.carrier → L'.carrier, ContMDiff (𝓡 1) (𝓡 1) ∞ φ ∧ ∀ y,
      ψ (W.outCollar (Manifold.halfLineMk 0, y)) = W'.outCollar (Manifold.halfLineMk 0, φ y) := by
  have hmem : ∀ y, ∃ y' : L'.carrier,
      ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y') := fun y => by
    have h : ψ (W.outCollar (Manifold.halfLineMk 0, y)) ∈ (𝓡∂ 2).boundary W'.carrier := by
      rw [← ψ.image_boundary (by simp)]
      refine mem_image_of_mem ψ ?_
      rw [W.boundary_eq]
      exact Or.inr ⟨_, (BordismB.halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
    rw [W'.boundary_eq] at h
    rcases h with ⟨p, -, -⟩ | ⟨p, hp, hpy⟩
    · exact isEmptyElim p.2
    · refine ⟨p.2, hpy.symm.trans ?_⟩
      rw [← (BordismB.halfLine_coord_eq_zero_iff p.1).1 hp]
  choose φ hφ using hmem
  refine ⟨φ, fun y₀ => ?_, hφ⟩
  set u : L.carrier → W'.carrier := fun y => ψ (W.outCollar (Manifold.halfLineMk 0, y))
  have hu : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ u :=
    ψ.contMDiff.comp (W.isLocalDiffeomorph_outCollar.contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id))
  have hpair : Continuous fun y => ((Manifold.halfLineMk 0, φ y) :
      EuclideanHalfSpace 1 × L'.carrier) :=
    W'.isOpenEmbedding_outCollar.isInducing.continuous_iff.2
      (hu.continuous.congr fun y => hφ y)
  have hd := W'.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, φ y₀)
  have h1 : ∀ᶠ y in 𝓝 y₀, hd.localInverse (u y) = (Manifold.halfLineMk 0, φ y) := by
    filter_upwards [hpair.continuousAt.eventually hd.localInverse_eventuallyEq_left] with y hy
    rw [show u y = _ from hφ y]
    exact hy
  have h2 : ContMDiffAt (𝓡 1) ((𝓡∂ 1).prod (𝓡 1)) ∞ (fun y => hd.localInverse (u y)) y₀ := by
    refine ContMDiffAt.comp y₀ ?_ (hu y₀)
    rw [show u y₀ = _ from hφ y₀]
    exact hd.localInverse_contMDiffAt
  refine (contMDiffAt_snd.comp y₀ h2).congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy
  exact (congrArg Prod.snd hy).symm

/-- **A diffeomorphism of bordisms restricts to their ends.**  An orientation-preserving
diffeomorphism of bordisms from the empty manifold restricts to an orientation-preserving
diffeomorphism of the outgoing ends. -/
theorem exists_endDiffeomorph (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ) :
    ∃ φ : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier, L.orientation.Preserves L'.orientation φ ∧
      ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, φ y) := by
  obtain ⟨f, hfs, hf⟩ := exists_contMDiff_end ψ
  obtain ⟨f', hf's, hf'⟩ := exists_contMDiff_end ψ.symm
  have hleft : ∀ y, f' (f y) = y := fun y => by
    have h := hf' (f y)
    rw [← hf y, ψ.symm_apply_apply] at h
    exact (Prod.mk.inj (W.injective_outCollar h)).2.symm
  have hright : ∀ y, f (f' y) = y := fun y => by
    have h := hf (f' y)
    rw [← hf' y, ψ.apply_symm_apply] at h
    exact (Prod.mk.inj (W'.injective_outCollar h)).2.symm
  let φ : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier :=
    { toFun := f
      invFun := f'
      left_inv := hleft
      right_inv := hright
      contMDiff_toFun := hfs
      contMDiff_invFun := hf's }
  refine ⟨φ, fun y => ?_, hf⟩
  -- the two collars of the end of `W'`
  let P := ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr φ)
  let c' : EuclideanHalfSpace 1 × L.carrier → W'.carrier := W'.outCollar ∘ P
  have hc' : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c' := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡∂ 2) W'.carrier (P.isLocalDiffeomorph p)
      (W'.isLocalDiffeomorph_outCollar _)
  obtain ⟨Φ, ε, hε, hΦ, -, hΦo⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := ψ ∘ W.outCollar) (c' := c')
    (fun p => IsLocalDiffeomorphAt.comp (𝓡∂ 2) W'.carrier (W.isLocalDiffeomorph_outCollar p)
      (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_outCollar) hc' (W'.injective_outCollar.comp P.injective) hf
  have hΦW := hΦo W'.orientation
    (W'.orientation.comap c' (hc'.contMDiff.of_le (by simp)) fun p =>
      ((hc' p).mfderivToContinuousLinearEquiv (by simp)).bijective)
    (Manifold.Orientation.preserves_comap _ _ _ _)
  set p₀ : EuclideanHalfSpace 1 × L.carrier := (Manifold.halfLineMk 0, y)
  have hd1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) W.outCollar p₀ :=
    (W.isLocalDiffeomorph_outCollar p₀).mdifferentiableAt (by simp)
  have hΦψ : W.orientation.Preserves W'.orientation (Φ ∘ ψ) := hψ.diffeomorph_trans hΦW
  have hrev : (halfLine.prod L.orientation).PreservesAt (-W'.orientation) (Φ ∘ ψ ∘ W.outCollar)
      p₀ :=
    (hΦψ (W.outCollar p₀)).neg.comp (W.reverses_outCollar p₀)
      ((ψ.trans Φ).contMDiff.mdifferentiable (by simp) _) hd1
  have hopen : ∀ᶠ p in 𝓝 p₀, Manifold.halfLineCoord p.1 < ε :=
    (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
      (gt_mem_nhds (by simpa [p₀, Manifold.halfLineCoord_mk_of_nonneg le_rfl] using hε))
  have hrev' : (halfLine.prod L.orientation).PreservesAt (-W'.orientation) c' p₀ :=
    hrev.congr_of_eventuallyEq (hopen.mono fun p hp => hΦ p hp)
  have hP : (halfLine.prod L.orientation).PreservesAt (halfLine.prod L'.orientation)
      (Prod.map id φ) p₀ :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := W'.outCollar)
      (W'.reverses_outCollar _) hrev'
      ((W'.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      (P.contMDiff.mdifferentiable (by simp) _)
  rcases Manifold.Orientation.preservesAt_or_neg L.orientation L'.orientation
    (f := φ) (x := y) (φ.mfderivToContinuousLinearEquiv (by simp) y).bijective with h | h
  · exact h
  · have h' := Manifold.Orientation.PreservesAt.prodMap (p := p₀)
      (Manifold.Orientation.preservesAt_id halfLine p₀.1) h mdifferentiableAt_id
      (φ.contMDiff.mdifferentiable (by simp) _)
    rw [Manifold.Orientation.prod_neg] at h'
    exact absurd h' hP.not_neg

end StableMappingClass
