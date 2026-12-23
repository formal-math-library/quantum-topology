/-
The spaces of two collections of banded points which a diffeomorphism of the surface carries onto
each other.
-/
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.Manifold.SlideAlongArc
import Canon.Lemmas.WRT.PointStateSpace.Basic
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling

/-!
# The space depends on the banded points only up to diffeomorphism

An orientation-preserving diffeomorphism carrying the banded points `P` onto the banded points `Q`
gives a linear isomorphism of the spaces: the 3-manifolds with tangle of the two collections are
the same ones with the boundary read through the diffeomorphism, and so are the test manifolds.
With the identity this says that the space sees the intervals only on `[-1, 1]` and does not see
the numbering of the points; with a diffeomorphism sliding the intervals along themselves it
says that it sees only their images and directions.

## Main results

* `WRT.PointStateSpace.exists_linearEquiv_of_isCarried`: the isomorphism.
* `WRT.PointStateSpace.exists_linearEquiv_of_forall_eq`: the case of the identity.
* `WRT.PointStateSpace.exists_linearEquiv_of_reparametrisation`: independence of the
  parametrisations of the intervals.
* `WRT.PointStateSpace.exists_linearEquiv_of_strandCount_eq_zero`: points of colour zero only.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT

variable {S : ExtendedSurface} {P Q : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

namespace PointFilling

/-- Two ways to give the same 3-manifold with tangle. -/
theorem mk_congr {E : {E : ExtendedSurface // IsEmpty E.surface.carrier}}
    {B B' : BordismB E.1.surface S.surface} {w w' : ℤ} {L : Set B.carrier} {L' : Set B'.carrier}
    {h : P.IsTangle B.outCollar L} {h' : P.IsTangle B'.outCollar L'}
    (hB : B = B') (hw : w = w') (hL : HEq L L') :
    (⟨E, ⟨B, w⟩, L, h⟩ : PointFilling P) = ⟨E, ⟨B', w'⟩, L', h'⟩ := by
  subst hB
  subst hw
  obtain rfl := eq_of_heq hL
  rfl

/-- Two ways to give the same test manifold. -/
theorem isGluedValue_congr {F : PointFilling P} {p : ℕ} {A : ℂˣ} {E' : ExtendedSurface}
    {B B' : BordismB S.surface E'.surface} {w : ℤ} {K : Set B.carrier} {K' : Set B'.carrier}
    {z : ℂ} (hB : B = B') (hK : HEq K K') :
    F.IsGluedValue p A (⟨B, w⟩ : ExtendedBordismB S E') K z ↔
      F.IsGluedValue p A (⟨B', w⟩ : ExtendedBordismB S E') K' z := by
  subst hB
  obtain rfl := eq_of_heq hK
  rfl

variable (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried Q f)

/-- The 3-manifold whose image under the mapping cylinder of `f` of weight `n` is `G`. -/
def unmapped (G : PointFilling Q) (n : ℤ) : PointFilling P :=
  G.relabelOut (preserves_symm f hf) hfP.symm
    (G.2.1.weight - n + (G.relabelOut (preserves_symm f hf) hfP.symm 0).mappedCorrection hf)

/-- Gluing the mapping cylinder undoes `WRT.PointFilling.unmapped`. -/
theorem mapped_unmapped (G : PointFilling Q) (n : ℤ) :
    (G.unmapped hf hfP n).mapped hf hfP n = G := by
  obtain ⟨E, ⟨B, w⟩, L, hL⟩ := G
  refine mk_congr (relabelOut_relabelOut_symm B f.symm (preserves_symm f hf) hf) ?_ HEq.rfl
  simp only [unmapped, relabelOut, mappedCorrection]
  ring

/-- `WRT.PointFilling.unmapped` undoes gluing the mapping cylinder. -/
theorem unmapped_mapped (F : PointFilling P) (n : ℤ) :
    (F.mapped hf hfP n).unmapped hf hfP n = F := by
  obtain ⟨E, ⟨B, w⟩, L, hL⟩ := F
  have hB := relabelOut_relabelOut_symm B f hf (preserves_symm f hf)
  refine mk_congr hB ?_ HEq.rfl
  simp only [mapped, relabelOut, mappedCorrection]
  rw [hB]
  ring

end PointFilling

namespace PointStateSpace

variable (p : ℕ) (A : ℂˣ)

/-- An orientation-preserving diffeomorphism carrying `P` onto `Q` gives a linear isomorphism of
the spaces, taking a vector to the vector of the 3-manifold with its boundary read through it. -/
theorem exists_linearEquiv_of_isCarried
    (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried Q f) :
    ∃ e : PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A Q,
      ∀ F, e (mk p A F) = mk p A (F.mapped hf hfP 0) := by
  obtain ⟨T, hT⟩ := exists_map_mk (p := p) (A := A) (fun F : PointFilling P => F.mapped hf hfP 0)
    (fun E' N K hK => by
      obtain ⟨w, hw⟩ := PointFilling.exists_isGluedValue_mapped_iff hf hfP 0 N
      exact ⟨E', ⟨N.toBordismB.relabelIn f hf, w⟩, K, hK.comp_prodMap hfP,
        fun F z => hw p A F K z⟩)
    (fun F h => h.mapped hf hfP 0)
  obtain ⟨U, hU⟩ := exists_map_mk (p := p) (A := A)
    (fun G : PointFilling Q => G.unmapped hf hfP 0)
    (fun E' N K hK => by
      obtain ⟨c, hc⟩ := PointFilling.exists_forall_isGluedValue_mapped_iff hf hfP 0
        (N.toBordismB.relabelIn f.symm (preserves_symm f hf))
      refine ⟨E', ⟨N.toBordismB.relabelIn f.symm (preserves_symm f hf), N.weight - c⟩, K,
        hK.comp_prodMap hfP.symm, fun G z => ?_⟩
      have h := hc (N.weight - c) p A (G.unmapped hf hfP 0) K z
      rw [G.mapped_unmapped hf hfP 0, sub_add_cancel] at h
      have hN : (N.toBordismB.relabelIn f.symm (preserves_symm f hf)).relabelIn f hf =
          N.toBordismB :=
        relabelIn_relabelIn_symm N.toBordismB f.symm (preserves_symm f hf) hf
      exact ((h.trans (PointFilling.isGluedValue_congr hN HEq.rfl)).symm))
    (fun G h => h.relabelOut _ _ _)
  refine ⟨LinearEquiv.ofLinearMap T U (hom_ext fun G => ?_) (hom_ext fun F => ?_), hT⟩
  · rw [LinearMap.comp_apply, hU, hT, G.mapped_unmapped hf hfP 0]
    rfl
  · rw [LinearMap.comp_apply, hT, hU, F.unmapped_mapped hf hfP 0]
    rfl

/-- For the identity the weight is not corrected. -/
theorem mappedCorrection_refl (F : PointFilling P)
    (h : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) : F.mappedCorrection h = 0 := by
  have hb : (ExtendedBordismB.mappingCylinder (S' := S) (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
      h).toBordismB.pullLagrangian S.lagrangian = S.lagrangian := by
    refine (map_comap_map_outEnd_relabelIn_cylinder _ h S.lagrangian).trans ?_
    exact (congrArg (fun L => S.lagrangian.map L)
      (AlgebraicTopology.singularCohomologyB.map_id ℝ ℝ 1)).trans (Submodule.map_id _)
  rw [PointFilling.mappedCorrection, hb]
  exact LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
    S.intersectionForm_apply_eq_zero

/-- Banded points with the same colours and the same intervals on `[-1, 1]`, up to renumbering,
have the same space: the vector of a 3-manifold with a tangle goes to the vector of the same
3-manifold with the same tangle. -/
theorem exists_linearEquiv_of_forall_eq (σ : Fin P.count ≃ Fin Q.count)
    (hσ : ∀ i, Q.colour (σ i) = P.colour i)
    (hint : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t = Q.interval (σ i) t) :
    ∃ e : PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A Q, ∀ F : PointFilling P,
      ∃ hL : Q.IsTangle F.2.1.toBordismB.outCollar F.2.2.1,
        e (mk p A F) = mk p A ⟨F.1, F.2.1, F.2.2.1, hL⟩ := by
  have hfP : P.IsCarried Q (Diffeomorph.refl _ _ _) := ⟨σ, hσ, hint⟩
  have h := preserves_refl S.surface
  obtain ⟨e, he⟩ := exists_linearEquiv_of_isCarried p A h hfP
  refine ⟨e, fun F => ⟨(F.mapped h hfP 0).2.2.2, (he F).trans (congrArg (mk p A ·) ?_)⟩⟩
  obtain ⟨E, ⟨B, w⟩, L, hL⟩ := F
  refine PointFilling.mk_congr (relabelOut_refl B h) ?_ HEq.rfl
  exact (congrArg (fun c => w + 0 - c) (mappedCorrection_refl _ h)).trans (by ring)

/-- The parametrisations of the intervals do not matter: banded points with the same colours and
the same intervals, parametrised in the same directions in another way, have isomorphic spaces,
a vector going to the vector of the same 3-manifold with its boundary slid along the intervals. -/
theorem exists_linearEquiv_of_reparametrisation (σ : Fin P.count ≃ Fin Q.count)
    (hσ : ∀ i, Q.colour (σ i) = P.colour i) (φ : Fin P.count → ℝ → ℝ)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hφ' : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv (φ i) t)
    (hφ₀ : ∀ i, φ i (-1) = -1) (hφ₁ : ∀ i, φ i 1 = 1)
    (hint : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Q.interval (σ i) t = P.interval i (φ i t)) :
    ∃ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
      (hf : S.surface.orientation.Preserves S.surface.orientation f) (hfP : P.IsCarried Q f)
      (e : PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A Q),
        ∀ F, e (mk p A F) = mk p A (F.mapped hf hfP 0) := by
  obtain ⟨f, hf, hslide⟩ := Manifold.exists_diffeomorph_slide P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective hφ hφ' hφ₀ hφ₁
  have hfP : P.IsCarried Q f :=
    ⟨σ, hσ, fun i t ht => (hslide i t ht).trans (hint i t ht).symm⟩
  exact ⟨f, hf _, hfP, exists_linearEquiv_of_isCarried p A (hf _) hfP⟩

/-- Two collections without strands, their points all of colour zero, have the same space: the
vector of a 3-manifold with a tangle goes to the vector of the same 3-manifold with the same
tangle. -/
theorem exists_linearEquiv_of_strandCount_eq_zero (hP : P.strandCount = 0)
    (hQ : Q.strandCount = 0) :
    ∃ e : PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A Q, ∀ F : PointFilling P,
      ∃ hL : Q.IsTangle F.2.1.toBordismB.outCollar F.2.2.1,
        e (mk p A F) = mk p A ⟨F.1, F.2.1, F.2.2.1, hL⟩ := by
  have hT : ∀ {P Q : BandedPoints S} (_ : P.strandCount = 0) (_ : Q.strandCount = 0)
      {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
      [IsManifold (𝓡∂ (2 + 1)) ∞ X] {c : EuclideanHalfSpace 1 × S.surface.carrier → X}
      {L : Set X}, P.IsTangle c L → Q.IsTangle c L := by
    intro P Q hP hQ X _ _ _ _ c L h
    obtain ⟨hL, ε, hε, hc⟩ := h
    have : IsEmpty (Fin P.strandCount) := by rw [hP]; infer_instance
    have : IsEmpty (Fin Q.strandCount) := by rw [hQ]; infer_instance
    refine ⟨hL.reindex (Equiv.equivOfIsEmpty _ _) fun j => isEmptyElim j, ε, hε,
      fun q hq => (hc q hq).trans ⟨fun ⟨j, _⟩ => isEmptyElim j, fun ⟨j, _⟩ => isEmptyElim j⟩⟩
  have hnt : ∀ {P : BandedPoints S} (_ : P.strandCount = 0) (F : PointFilling P),
      ¬ F.HasTurnback := by
    rintro P hP F ⟨i, k, -⟩
    have : IsEmpty (Fin P.strandCount) := by rw [hP]; infer_instance
    exact this.false (finSigmaFinEquiv (n := P.colour) ⟨i, k⟩)
  obtain ⟨T, hTmk⟩ := exists_map_mk (p := p) (A := A)
    (fun F : PointFilling P => (⟨F.1, F.2.1, F.2.2.1, hT hP hQ F.2.2.2⟩ : PointFilling Q))
    (fun E' N K hK => ⟨E', N, K, hT hQ hP hK, fun _ _ => Iff.rfl⟩)
    fun F hF => (hnt hP F hF).elim
  obtain ⟨U, hUmk⟩ := exists_map_mk (p := p) (A := A)
    (fun F : PointFilling Q => (⟨F.1, F.2.1, F.2.2.1, hT hQ hP F.2.2.2⟩ : PointFilling P))
    (fun E' N K hK => ⟨E', N, K, hT hP hQ hK, fun _ _ => Iff.rfl⟩)
    fun F hF => (hnt hQ F hF).elim
  refine ⟨LinearEquiv.ofLinearMap T U (hom_ext fun F => ?_) (hom_ext fun F => ?_),
    fun F => ⟨hT hP hQ F.2.2.2, hTmk F⟩⟩
  · exact (congrArg T (hUmk F)).trans (hTmk _)
  · exact (congrArg U (hTmk F)).trans (hUmk _)

end PointStateSpace

end WRT
