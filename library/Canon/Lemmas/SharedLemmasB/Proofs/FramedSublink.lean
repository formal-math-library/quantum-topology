import Canon.Bridge.Proofs.GilmerMasbaum.FramedTubes
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Expansion
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

/-!
# Links made of some of the components

The library has framed links twice: a `FramedLink` is a family of closed tubes, a
`Canon.FramedLink` a family of smooth closed curves with a vector field along them. Tubes follow a
smooth framed link when its curves are their cores and their ribbons leave the cores in the
direction of the framing. Every smooth framed link of an oriented 3-manifold has such tubes. The
tubes of some of the components, `FramedLink.sublink`, follow the link of a selection of the
curves, `Canon.FramedLink.sublink`, exactly when the same components are kept.

## Main results

* `SharedLemmasB.exists_followsFraming`: a smooth framed link has tubes that follow it.
* `SharedLemmasB.exists_followsFraming_sublink_iff`: the two notions of a sublink agree.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real Topology unitInterval

namespace SharedLemmasB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The tubes of `T` follow the smooth framed link `K`, with the component `i` in the tube `ν i`:
the segment of the ribbon at the point `exp (2 π i t)` of the core passes through the point `t` of
the curve, with a positive multiple of the framing as its velocity there. -/
def FollowsFraming (T : FramedLink M) (K : Canon.FramedLink (𝓡 3) M)
    (ν : Fin K.numComponents ≃ T.ι) : Prop :=
  ∀ i t, ∃ c : ℝ, 0 < c ∧ tangentMap 𝓘(ℝ) (𝓡 3)
    (fun s : ℝ => T.ribbonMap (ν i, Circle.exp (2 * π * t), projIcc 0 1 zero_le_one s))
      ⟨1 / 2, (1 : ℝ)⟩ = ⟨(K.band i t).proj, c • (K.band i t).2⟩

/-- The cores of tubes that follow a framed link are its curves. -/
theorem FollowsFraming.core_eq {T : FramedLink M} {K : Canon.FramedLink (𝓡 3) M}
    {ν : Fin K.numComponents ≃ T.ι} (h : FollowsFraming T K ν) (i : Fin K.numComponents) (t : ℝ) :
    T.core (ν i) (Circle.exp (2 * π * t)) = (K.band i t).proj := by
  obtain ⟨c, -, hc⟩ := h i t
  have h1 : FramedLink.band (projIcc 0 1 zero_le_one (1 / 2)) =
      ⟨1 / 2, by norm_num, by norm_num⟩ := by
    rw [projIcc_of_mem _ ⟨by norm_num, by norm_num⟩]
    exact Subtype.ext (by norm_num [FramedLink.band])
  exact (congrArg (fun s => T.toFun (ν i) (_, s, _)) h1.symm).trans
    (congrArg (Bundle.TotalSpace.proj (F := EuclideanSpace ℝ (Fin 3))) hc)

/-- Every framed link of an oriented 3-manifold has tubes that follow it. -/
theorem exists_followsFraming [T2Space M] (o : Canon.ManifoldOrientation (𝓡 3) M)
    (K : Canon.FramedLink (𝓡 3) M) :
    ∃ (T : FramedLink M) (ν : Fin K.numComponents ≃ T.ι), FollowsFraming T K ν := by
  obtain ⟨θ, c, hc, hθ, hband⟩ := K.exists_isFramedLinkTubes_band o
  let g : Circle × I × I → Circle × ℂ := fun x =>
    (x.1, ⟨(x.2.1 : ℝ) - 1 / 2, (x.2.2 : ℝ) - 1 / 2⟩)
  have hg : Continuous g := continuous_fst.prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp (f := fun x : Circle × I × I =>
      ((x.2.1 : ℝ) - 1 / 2, (x.2.2 : ℝ) - 1 / 2)) (by fun_prop))
  have hgi : Injective g := by
    rintro ⟨w, s, u⟩ ⟨w', s', u'⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    obtain rfl : s = s' := Subtype.ext (by simpa using h1)
    obtain rfl : u = u' := Subtype.ext (by simpa using h2)
    rfl
  refine ⟨⟨Fin K.numComponents, fun i => ⟨θ i ∘ g,
    (hθ.tube i).isOpenEmbedding.continuous.comp hg⟩, ?_⟩, Equiv.refl _,
    fun i t => ⟨1 / 2 * c, by positivity, ?_⟩⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩ h
    by_cases hij : i = j
    · subst hij
      exact Prod.ext rfl (hgi ((hθ.tube i).isOpenEmbedding.injective h))
    · exact (disjoint_left.1 (hθ.disjoint hij) ⟨_, rfl⟩ ⟨_, h.symm⟩).elim
  · let p : ℝ → ℝ × ℂ := fun s => (t, (((s - 1 / 2) * (1 / 2) : ℝ) : ℂ))
    have hp : HasFDerivAt p ((0 : ℝ →L[ℝ] ℝ).prod
        (Complex.ofRealCLM.comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ))) (1 / 2) :=
      (hasFDerivAt_const t _).prodMk (Complex.ofRealCLM.hasFDerivAt.comp _
        (((hasFDerivAt_id _).sub_const _).mul_const (1 / 2 : ℝ)))
    have h0 : fderiv ℝ p (1 / 2) 1 = (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℂ)) := by
      rw [hp.fderiv]
      ext <;> simp
    have hpt : tangentMap 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) p ⟨1 / 2, (1 : ℝ)⟩ =
        ⟨(t, 0), (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℂ))⟩ := by
      refine Bundle.TotalSpace.ext (by simp [p, tangentMap]) (heq_of_eq ?_)
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) p (1 / 2) (1 : ℝ) = _
      rw [mfderiv_eq_fderiv]
      exact h0
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i ∘ Canon.Link.tubeCover) (p (1 / 2)) :=
      ((Canon.CircleSurgery.isLocalDiffeomorph_tubeCover _).comp _ _
        ((hθ.tube i).isLocalDiffeomorph _)).mdifferentiableAt (by simp)
    have hf : (fun s : ℝ => θ i (g (Circle.exp (2 * π * t),
        FramedLink.band (projIcc 0 1 zero_le_one s), ⟨1 / 2, by norm_num, by norm_num⟩)))
        =ᶠ[𝓝 (1 / 2)] (θ i ∘ Canon.Link.tubeCover) ∘ p := by
      filter_upwards [Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num)] with s hs
      refine congrArg (θ i) (Prod.ext rfl (Complex.ext ?_ ?_)) <;>
        simp [g, p, Canon.Link.tubeCover, FramedLink.band, projIcc_of_mem _ hs]
      ring
    have h1 : tangentMap 𝓘(ℝ) (𝓡 3) ((θ i ∘ Canon.Link.tubeCover) ∘ p) ⟨1 / 2, (1 : ℝ)⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i ∘ Canon.Link.tubeCover)
          (tangentMap 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) p ⟨1 / 2, (1 : ℝ)⟩) :=
      tangentMap_comp_at _ hd hp.differentiableAt.mdifferentiableAt
    have h2 := congrArg (fun b : TangentBundle (𝓡 3) M =>
      (⟨b.proj, (1 / 2 : ℝ) • b.2⟩ : TangentBundle (𝓡 3) M)) (hband i t)
    refine (Eq.trans ?_ h1).trans ?_
    · exact Bundle.TotalSpace.ext hf.eq_of_nhds (heq_of_eq
        (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) hf.mfderiv_eq))
    · rw [hpt, mul_smul]
      refine Eq.trans (congrArg (Bundle.TotalSpace.mk (F := EuclideanSpace ℝ (Fin 3)) _) ?_) h2
      exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i ∘ Canon.Link.tubeCover) (t, 0)) (1 / 2 : ℝ)
        ((0 : ℝ), (1 : ℂ))

/-- The two notions of a sublink agree: the tubes with labels in `S` follow the link of the
components chosen by `e` exactly when these are the components in the tubes with labels in `S`. -/
theorem exists_followsFraming_sublink_iff {T : FramedLink M} {K : Canon.FramedLink (𝓡 3) M}
    {ν : Fin K.numComponents ≃ T.ι} (h : FollowsFraming T K ν) (S : Set T.ι) {k : ℕ}
    (e : Fin k ↪ Fin K.numComponents) :
    (∃ μ, FollowsFraming (T.sublink S) (K.sublink e) μ) ↔ ν '' range e = S := by
  constructor
  · rintro ⟨μ, hμ⟩
    have hν (i : Fin k) : ν (e i) = (μ i).1 := by
      have h1 := (h.core_eq (e i) 0).trans (hμ.core_eq i 0).symm
      exact congrArg Prod.fst (@T.injective (ν (e i), _) ((μ i).1, _) h1)
    rw [← range_comp]
    refine Subset.antisymm (range_subset_iff.2 fun i => ?_) fun x hx => ?_
    · exact (congrArg (· ∈ S) (hν i)).mpr (μ i).2
    · obtain ⟨i, hi⟩ := μ.surjective ⟨x, hx⟩
      exact ⟨i, (hν i).trans (congrArg Subtype.val hi)⟩
  · rintro rfl
    refine ⟨(Equiv.ofInjective (ν ∘ e) (ν.injective.comp e.injective)).trans
      (Equiv.setCongr (range_comp ν e)), fun i t => h (e i) t⟩

end SharedLemmasB

end
