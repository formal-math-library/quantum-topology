/-
Smooth automorphisms of the cylinder and relative links.
-/
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.ConedClass
import Canon.Lemmas.Skein.RelativeKauffman.Cylinder.Transport
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Smooth automorphisms of the cylinder

A smooth bijection `Θ` of `ℝ³` with injective differential which maps the cylinder onto itself
and is the identity near some point (`IsCylAut Θ`) is a diffeomorphism preserving every
orientation.  If it fixes the framed points it carries parametrisations of relative links of the
cylinder, their families and the pictures of the three relations to such; a smooth family of
such maps moves every relative link through an isotopy.

## Main results

* `IsCylAut.exists_inverse`: the inverse map is again such an automorphism.
* `IsCylAut.preserves`: such a map preserves every orientation of `ℝ³`.
* `IsCylAut.isRelLinkParam`, `isRelFamily_cylAut`: transport of parametrisations and of families,
  along a map and along a smooth family of maps.
* `IsCylAut.isOrientedBall`, `IsCylAut.image_standardBall_subset`: transport of the balls of the
  relations.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

namespace RelKauffmanCylinder

/-- A smooth automorphism of `ℝ³` that maps the cylinder onto itself: a smooth bijection with
injective differential at every point, which maps the cylinder and its complement into
themselves and is the identity near some point. -/
structure IsCylAut (Θ : E3 → E3) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ Θ
  /-- The map is a bijection. -/
  bijective : Function.Bijective Θ
  /-- Its differential is injective at every point. -/
  injective_fderiv : ∀ p, Function.Injective (fderiv ℝ Θ p)
  /-- It maps the cylinder onto itself. -/
  mem_cyl : ∀ p, Θ p ∈ cyl ↔ p ∈ cyl
  /-- It is the identity near some point. -/
  eventually_eq : ∃ p, ∀ᶠ q in 𝓝 p, Θ q = q

namespace IsCylAut

variable {Θ : E3 → E3}

/-- The differential of an automorphism, as a continuous linear equivalence. -/
def fderivEquiv (h : IsCylAut Θ) (p : E3) : E3 ≃L[ℝ] E3 :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ Θ p : E3 →ₗ[ℝ] E3)
    (h.injective_fderiv p)).toContinuousLinearEquiv

/-- The differential of an automorphism, as a continuous linear equivalence, is its
differential. -/
theorem coe_fderivEquiv (h : IsCylAut Θ) (p : E3) :
    (h.fderivEquiv p : E3 →L[ℝ] E3) = fderiv ℝ Θ p := by
  ext v
  rfl

/-- The differential of an automorphism is bijective. -/
theorem bijective_fderiv (h : IsCylAut Θ) (p : E3) : Function.Bijective (fderiv ℝ Θ p) := by
  rw [← h.coe_fderivEquiv p]
  exact (h.fderivEquiv p).bijective

/-- An automorphism is strictly differentiable. -/
theorem hasStrictFDerivAt (h : IsCylAut Θ) (p : E3) :
    HasStrictFDerivAt Θ (h.fderivEquiv p : E3 →L[ℝ] E3) p := by
  rw [h.coe_fderivEquiv p]
  exact (h.contDiff.contDiffAt.hasStrictFDerivAt (by simp))

/-- An automorphism is an open map. -/
theorem isOpenMap (h : IsCylAut Θ) : IsOpenMap Θ :=
  isOpenMap_of_hasStrictFDerivAt_equiv (f' := h.fderivEquiv) h.hasStrictFDerivAt

/-- An automorphism, as a homeomorphism. -/
def homeomorph (h : IsCylAut Θ) : E3 ≃ₜ E3 :=
  (Equiv.ofBijective Θ h.bijective).toHomeomorphOfContinuousOpen h.contDiff.continuous h.isOpenMap

/-- The homeomorphism of an automorphism is the automorphism. -/
theorem coe_homeomorph (h : IsCylAut Θ) : (h.homeomorph : E3 → E3) = Θ :=
  rfl

/-- An automorphism maps the cylinder onto itself. -/
theorem image_cyl (h : IsCylAut Θ) : Θ '' cyl = cyl := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (h.mem_cyl q).2 hq
  · intro hp
    obtain ⟨q, rfl⟩ := h.bijective.2 p
    exact ⟨q, (h.mem_cyl q).1 hp, rfl⟩

/-- An automorphism maps the interior of the cylinder onto itself. -/
theorem mem_interior (h : IsCylAut Θ) (p : E3) : Θ p ∈ interior cyl ↔ p ∈ interior cyl := by
  have h1 : Θ '' interior cyl = interior (Θ '' cyl) := h.homeomorph.image_interior cyl
  rw [h.image_cyl] at h1
  conv_lhs => rw [← h1]
  exact h.bijective.1.mem_set_image

/-- An automorphism maps the boundary of the cylinder onto itself. -/
theorem mem_regionBoundary (h : IsCylAut Θ) (p : E3) :
    Θ p ∈ regionBoundary 𝓘(ℝ, E3) cyl ↔ p ∈ regionBoundary 𝓘(ℝ, E3) cyl := by
  rw [regionBoundary_eq_frontier]
  have h1 : Θ '' frontier cyl = frontier (Θ '' cyl) := h.homeomorph.image_frontier cyl
  rw [h.image_cyl] at h1
  conv_lhs => rw [← h1]
  exact h.bijective.1.mem_set_image

/-- An automorphism is smooth as a map of manifolds. -/
theorem contMDiff (h : IsCylAut Θ) : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ Θ :=
  h.contDiff.contMDiff

/-- **The inverse of an automorphism is an automorphism.** -/
theorem exists_inverse (h : IsCylAut Θ) :
    ∃ Θ' : E3 → E3, IsCylAut Θ' ∧ (∀ p, Θ' (Θ p) = p) ∧ ∀ p, Θ (Θ' p) = p := by
  have hl : ∀ p, h.homeomorph.symm (Θ p) = p := fun p => h.homeomorph.symm_apply_apply p
  have hr : ∀ p, Θ (h.homeomorph.symm p) = p := fun p => h.homeomorph.apply_symm_apply p
  have hsm : ContDiff ℝ ∞ (h.homeomorph.symm : E3 → E3) :=
    h.homeomorph.contDiff_symm (f₀' := h.fderivEquiv)
      (fun p => (h.hasStrictFDerivAt p).hasFDerivAt) h.contDiff
  refine ⟨h.homeomorph.symm, ⟨hsm, h.homeomorph.symm.bijective, fun p => ?_, fun p => ?_, ?_⟩,
    hl, hr⟩
  · -- the differential of the inverse is injective: the composition is the identity
    have h1 : fderiv ℝ (fun q => Θ (h.homeomorph.symm q)) p = ContinuousLinearMap.id ℝ E3 := by
      have : (fun q => Θ (h.homeomorph.symm q)) = id := funext hr
      rw [this, fderiv_id]
    have h2 : fderiv ℝ (fun q => Θ (h.homeomorph.symm q)) p =
        (fderiv ℝ Θ (h.homeomorph.symm p)).comp (fderiv ℝ (h.homeomorph.symm : E3 → E3) p) :=
      fderiv_comp p (h.contDiff.differentiable (by simp) _) (hsm.differentiable (by simp) _)
    intro u v huv
    have h3 := congrArg (fun A : E3 →L[ℝ] E3 => A u) (h2.symm.trans h1)
    have h4 := congrArg (fun A : E3 →L[ℝ] E3 => A v) (h2.symm.trans h1)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3 h4
    rw [← h3, ← h4, huv]
  · rw [← h.mem_cyl, hr]
  · obtain ⟨p, hp⟩ := h.eventually_eq
    refine ⟨p, ?_⟩
    filter_upwards [hp] with q hq
    have := hl q
    rw [hq] at this
    exact this

/-- **An automorphism preserves every orientation of `ℝ³`**: it does so near a point where it is
the identity, and then everywhere, `ℝ³` being connected. -/
theorem preserves (h : IsCylAut Θ) (o : Manifold.Orientation 𝓘(ℝ, E3) E3) : o.Preserves o Θ := by
  obtain ⟨x₀, hx₀⟩ := h.eventually_eq
  have hfx : Θ x₀ = x₀ := hx₀.self_of_nhds
  have hbij : ∀ x ∈ (univ : Set E3), Function.Bijective (mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) Θ x) := by
    intro x _
    rw [mfderiv_eq_fderiv]
    exact h.bijective_fderiv x
  have hd : ∀ v : E3, mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) Θ x₀ v = v := by
    intro v
    rw [mfderiv_eq_fderiv]
    have h1 : fderiv ℝ Θ x₀ = fderiv ℝ id x₀ := Filter.EventuallyEq.fderiv_eq hx₀
    rw [h1, fderiv_id]
    rfl
  rw [Manifold.Orientation.preserves_iff_carriesOrientation]
  intro x
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
    isPreconnected_univ (h.contMDiff.of_le (by simp)).contMDiffOn hbij (mem_univ x₀)
    (Manifold.Orientation.carriesOrientation_mfderiv_of_eq_id o hfx hd) (mem_univ x)

variable {k : ℕ} {ξ : Fin k → ℝ → E3}

/-- **Transport of parametrisations.**  An automorphism of the cylinder that fixes the framed
points carries a parametrisation of a relative link to a parametrisation of a relative link. -/
theorem isRelLinkParam (h : IsCylAut Θ) (hfix : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ (ξ i t) = ξ i t)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → E3} {a : Fin m → ℝ × ℝ → E3}
    (hp : IsRelLinkParam 𝓘(ℝ, E3) cyl ξ b a) :
    IsRelLinkParam 𝓘(ℝ, E3) cyl ξ (fun i p => Θ (b i p)) (fun j p => Θ (a j p)) := by
  obtain ⟨hb, hbi, hsm, hder, hemb, hba, hN, hend, hall⟩ := hp
  have hΘ := h.contMDiff
  have hinj := h.bijective.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine hb.comp_of_injOn hΘ hinj.injOn (fun x _ => ?_)
      (fun x _ => BoundarylessManifold.isInteriorPoint)
    rw [mfderiv_eq_fderiv]
    exact h.injective_fderiv x
  · intro i s t ht
    exact (h.mem_interior _).2 (hbi i s t ht)
  · intro j
    exact hΘ.comp_contMDiffOn (hsm j)
  · intro j p hp
    have h0 := hder j p hp
    rw [mfderivWithin_eq_fderivWithin] at h0 ⊢
    have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) p hp
    have hda : DifferentiableWithinAt ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p :=
      ((hsm j).contDiffOn p hp).differentiableWithinAt (by simp)
    have h3 : fderivWithin ℝ (fun p => Θ (a j p)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p =
        (fderiv ℝ Θ (a j p)).comp (fderivWithin ℝ (a j) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) p) :=
      fderiv_comp_fderivWithin p (h.contDiff.differentiable (by simp) _) hda hu
    rw [h3]
    exact (h.injective_fderiv _).comp h0
  · intro j j' p hp p' hp' he
    exact hemb j j' p hp p' hp' (hinj he)
  · intro i j s t ht p hp he
    exact hba i j s t ht p hp (hinj he)
  · intro j p hp
    exact ⟨(h.mem_cyl _).2 (hN j p hp).1, (h.mem_regionBoundary _).trans (hN j p hp).2⟩
  · intro j
    obtain ⟨i, i', hi⟩ := hend j
    refine ⟨i, i', fun t ht => ?_⟩
    have hnt : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨by show Θ (a j (0, t)) = _; rw [(hi t ht).1, hfix i _ hnt],
      by show Θ (a j (1, t)) = _; rw [(hi t ht).2, hfix i' t ht]⟩
  · intro i
    obtain ⟨j, hj⟩ := hall i
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact ⟨j, hj.imp (fun he => by show Θ (a j (0, 0)) = _; rw [he, hfix i 0 h0])
      (fun he => by show Θ (a j (1, 0)) = _; rw [he, hfix i 0 h0])⟩

/-- The ball of a relation, carried along an automorphism, is an oriented ball. -/
theorem isOrientedBall (h : IsCylAut Θ) {o : Manifold.Orientation 𝓘(ℝ, E3) E3} {φ : E3 → E3}
    (hφ : IsOrientedBall o φ) : IsOrientedBall o (Θ ∘ φ) :=
  hφ.comp h.contMDiff h.bijective.1 (h.preserves o)

/-- The ball of a relation, carried along an automorphism, stays inside the cylinder. -/
theorem image_standardBall_subset (h : IsCylAut Θ) {φ : E3 → E3}
    (hφ : φ '' standardBall ⊆ interior cyl) : (Θ ∘ φ) '' standardBall ⊆ interior cyl := by
  rw [image_comp]
  rintro _ ⟨p, hp, rfl⟩
  exact (h.mem_interior p).2 (hφ hp)

end IsCylAut

/-- **Transport of families along a family of automorphisms.**  Let `Θ u` be automorphisms of the
cylinder fixing the framed points, for `u` in `[0, 1]`, depending smoothly on `u`.  They carry a
family of relative links to a family of relative links. -/
theorem isRelFamily_cylAut {k n m : ℕ} {ξ : Fin k → ℝ → E3} {Θ : ℝ → E3 → E3}
    (hs : ContDiff ℝ ∞ fun x : ℝ × E3 => Θ x.1 x.2) (hΘ : ∀ u ∈ Icc (0 : ℝ) 1, IsCylAut (Θ u))
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, Θ u (ξ i t) = ξ i t)
    {b : ℝ → Fin n → ℝ × ℝ → E3} {a : ℝ → Fin m → ℝ × ℝ → E3} (h : IsRelFamily ξ b a) :
    IsRelFamily ξ (fun u i p => Θ u (b u i p)) fun u j p => Θ u (a u j p) := by
  refine ⟨fun i => ?_, fun j => ?_, fun u hu => (hΘ u hu).isRelLinkParam (hfix u hu) (h.2.2 u hu)⟩
  · exact hs.comp (contDiff_fst.prodMk (h.1 i))
  · exact hs.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk (h.2.1 j))

/-- The image of the union of the bands of a parametrisation. -/
theorem image_bandSet_union_arcSet (Θ : E3 → E3) {n m : ℕ} (b : Fin n → ℝ × ℝ → E3)
    (a : Fin m → ℝ × ℝ → E3) :
    Θ '' (bandSet b ∪ arcSet a) = bandSet (fun i p => Θ (b i p)) ∪ arcSet fun j p => Θ (a j p) := by
  rw [image_union, bandSet_comp, arcSet_map]

end RelKauffmanCylinder

end Skein
