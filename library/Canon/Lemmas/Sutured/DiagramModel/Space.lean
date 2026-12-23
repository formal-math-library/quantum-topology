/-
The product of a surface and the line with handles along circles on both sides.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CopiesInPlace
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Sutured.DiagramModel.Saddle
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Handles along circles of a surface

Let `a i` be tubes of circles of a surface `S`, each with a sign `ε i`, disjoint for equal signs.
From the product `S × ℝ` the half lines of the points `(p, t)` with `p` on the `i`-th circle and
`1 ≤ ε i t` are taken out, and open handles `ℂ × ℝ` are put in their place.  The result is an open
oriented 3-manifold.  The second coordinate extends over it, with a saddle in each handle.

## Main definitions

* `Sutured.DiagramModel.IsSignedTubes a ε`, `Sutured.DiagramModel.slits a ε`,
  `Sutured.DiagramModel.handleMap a ε`.

## Main results

* `Sutured.DiagramModel.IsSignedTubes.exists_space`: the manifold.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.DiagramModel

/-- The model of the product of a surface and the line. -/
abbrev lineModel : ModelWithCorners ℝ (ℂ × ℝ) (ModelProd ℂ ℝ) := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}

/-- The maps `a i` are tubes of circles with signs `ε i`, disjoint for equal signs. -/
structure IsSignedTubes (a : ι → Circle × ℝ → S) (ε : ι → ℝ) : Prop where
  /-- The numbers `ε i` are signs. -/
  mul_self : ∀ i, ε i * ε i = 1
  /-- The tubes are local diffeomorphisms. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ (a i)
  /-- The tubes are injective. -/
  injective : ∀ i, Injective (a i)
  /-- Tubes of one sign are disjoint. -/
  disjoint : ∀ i k, i ≠ k → ε i = ε k → Disjoint (range (a i)) (range (a k))

/-- The half lines over the circles, which are taken out. -/
def slits (a : ι → Circle × ℝ → S) (ε : ι → ℝ) : Set (S × ℝ) :=
  {p | ∃ i z, a i (z, 0) = p.1 ∧ 1 ≤ ε i * p.2}

/-- A handle off its axis as a part of the product. -/
def handleMap (a : ι → Circle × ℝ → S) (ε : ι → ℝ) (i : ι) (p : ℂ × ℝ) : S × ℝ :=
  Prod.map (a i) id (saddleMap (ε i) p)

/-- The axis of a handle. -/
def axis : Set (ℂ × ℝ) := {p | p.1 = 0}

theorem isClosed_axis : IsClosed axis := isClosed_eq continuous_fst continuous_const

variable {a : ι → Circle × ℝ → S} {ε : ι → ℝ}

namespace IsSignedTubes

theorem eq_or_eq_neg (h : IsSignedTubes a ε) (i : ι) : ε i = 1 ∨ ε i = -1 :=
  mul_self_eq_one_iff.1 (h.mul_self i)

theorem continuous (h : IsSignedTubes a ε) (i : ι) : Continuous (a i) :=
  (h.isLocalDiffeomorph i).contMDiff.continuous

/-- Points of two tubes at heights of their signs are equal only for one tube. -/
theorem eq_of_apply_eq (h : IsSignedTubes a ε) {i k : ι} {q r : Circle × ℝ} (he : a i q = a k r)
    {t : ℝ} (hi : 0 < ε i * t) (hk : 0 < ε k * t) : i = k ∧ q = r := by
  obtain rfl : i = k := by
    by_contra hne
    have hε : ε i = ε k := by
      rcases h.eq_or_eq_neg i with h1 | h1 <;> rcases h.eq_or_eq_neg k with h2 | h2 <;>
        rw [h1] at hi ⊢ <;> rw [h2] at hk ⊢ <;> linarith
    exact disjoint_left.1 (h.disjoint i k hne hε) ⟨q, he⟩ ⟨r, rfl⟩
  exact ⟨rfl, h.injective i he⟩

theorem isClosed_slits [T2Space S] [Finite ι] (h : IsSignedTubes a ε) : IsClosed (slits a ε) := by
  have he : slits a ε = ⋃ i, {p : S × ℝ | p.1 ∈ range fun z => a i (z, 0)} ∩
      {p | 1 ≤ ε i * p.2} := by
    ext p
    simp [slits]
  rw [he]
  refine isClosed_iUnion_of_finite fun i => IsClosed.inter ?_ ?_
  · exact ((isCompact_range ((h.continuous i).comp
      (continuous_id.prodMk continuous_const))).isClosed).preimage continuous_fst
  · exact isClosed_le continuous_const (continuous_const.mul continuous_snd)

theorem handleMap_notMem (h : IsSignedTubes a ε) (i : ι) {p : ℂ × ℝ} (hp : p ∉ axis) :
    handleMap a ε i p ∉ slits a ε := by
  rintro ⟨k, z, hz, ht⟩
  have hp' := mapsTo_saddleMap (h.mul_self i) (show p.1 ≠ 0 from hp)
  obtain ⟨rfl, hq⟩ := h.eq_of_apply_eq (r := (saddleMap (ε i) p).1) hz
    (t := (saddleMap (ε i) p).2) (zero_lt_one.trans_le ht) hp'.1
  exact not_le.2 (hp'.2 (congrArg Prod.snd hq).symm) ht

theorem handleMap_inj (h : IsSignedTubes a ε) {i k : ι} {p r : ℂ × ℝ} (hp : p ∉ axis)
    (hr : r ∉ axis) (he : handleMap a ε i p = handleMap a ε k r) : i = k ∧ p = r := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
  have hp' := mapsTo_saddleMap (h.mul_self i) (show p.1 ≠ 0 from hp)
  have hr' := mapsTo_saddleMap (h.mul_self k) (show r.1 ≠ 0 from hr)
  have h2' : (saddleMap (ε i) p).2 = (saddleMap (ε k) r).2 := h2
  obtain ⟨rfl, hq⟩ := h.eq_of_apply_eq h1 (t := (saddleMap (ε i) p).2) hp'.1 (h2' ▸ hr'.1)
  exact ⟨rfl, injOn_saddleMap (h.mul_self i) hp hr (Prod.ext hq h2')⟩

theorem isLocalDiffeomorphAt_handleMap (h : IsSignedTubes a ε) (i : ι) {p : ℂ × ℝ}
    (hp : p ∉ axis) : IsLocalDiffeomorphAt lineModel lineModel ∞ (handleMap a ε i) p :=
  (isLocalDiffeomorphAt_saddleMap (h.mul_self i) hp).comp lineModel (S × ℝ)
    ((h.isLocalDiffeomorph i _).prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _))

/-- Near the axis a handle runs near the half line taken out. -/
theorem exists_separation [T2Space S] (h : IsSignedTubes a ε) (i : ι) {p : ℂ × ℝ} (hp : p ∈ axis)
    {x : S × ℝ} (hx : x ∉ slits a ε) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 p, ∀ r ∈ V, r ∉ axis → handleMap a ε i r ∉ U := by
  obtain ⟨w, s⟩ := p
  obtain rfl : w = 0 := hp
  let F : (ℝ × ℝ) × Circle → S × ℝ := fun q => (a i (q.2, q.1.1), q.1.2)
  have hF : Continuous F := ((h.continuous i).comp (continuous_snd.prodMk
    (continuous_fst.comp continuous_fst))).prodMk (continuous_snd.comp continuous_fst)
  let q₀ : ℝ × ℝ := (0, ε i * Real.exp (s ^ 2))
  have hC : IsCompact (range fun z => F (q₀, z)) :=
    isCompact_range (hF.comp (continuous_const.prodMk continuous_id))
  have hxC : x ∉ range fun z => F (q₀, z) := by
    rintro ⟨z, rfl⟩
    refine hx ⟨i, z, rfl, ?_⟩
    change 1 ≤ ε i * (ε i * Real.exp (s ^ 2))
    rw [← mul_assoc, h.mul_self, one_mul]
    exact Real.one_le_exp (sq_nonneg s)
  obtain ⟨U, V, hU, hV, hxU, hCV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton hC (disjoint_singleton_left.2 hxC)
  have h1 : ∀ᶠ q in 𝓝 q₀, ∀ z ∈ (univ : Set Circle), F (q, z) ∈ V :=
    isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
      hF.continuousAt.eventually (hV.mem_nhds (hCV ⟨z, rfl⟩))
  have h2 : Continuous fun p : ℂ × ℝ => (‖p.1‖ * p.2, ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)) := by
    fun_prop
  have h3 : Tendsto (fun p : ℂ × ℝ => (‖p.1‖ * p.2, ε i * Real.exp (p.2 ^ 2 - ‖p.1‖ ^ 2)))
      (𝓝 (0, s)) (𝓝 q₀) := by
    have := h2.tendsto (0, s)
    simpa [q₀] using this
  exact ⟨U, hU.mem_nhds (hxU rfl), _, h3.eventually h1, fun r hr _ hrU =>
    disjoint_left.1 hUV hrU (hr _ (mem_univ _))⟩

/-- **The product with the handles**, an oriented 3-manifold without boundary. -/
theorem exists_space [T2Space S] [SecondCountableTopology S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    [IsManifold 𝓘(ℝ, ℂ) 1 S] [Finite ι] (h : IsSignedTubes a ε)
    (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SecondCountableTopology N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (_ : IsManifold (𝓡 3) 1 N) (oN : Manifold.Orientation (𝓡 3) N) (j : S × ℝ → N)
      (k : ι → ℂ × ℝ → N),
      IsInPlace lineModel lineModel (𝓡 3) (slits a ε) axis (handleMap a ε) j k ∧
        ∀ x ∉ slits a ε, (oS.prod lineOrientation).PreservesAt oN j x := by
  have hA : IsPreconnected (axisᶜ : Set (ℂ × ℝ)) := by
    have h0 := (isConnected_compl_singleton_of_one_lt_rank
      (by simp [Complex.rank_real_complex]) (0 : ℂ)).isPreconnected.prod
        (isPreconnected_univ (α := ℝ))
    exact (Set.ext fun p => by simp [axis] : ({0}ᶜ : Set ℂ) ×ˢ univ = (axisᶜ : Set (ℂ × ℝ))) ▸ h0
  let o' : Manifold.Orientation lineModel (ℂ × ℝ) :=
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ) (Module.finBasis ℝ ℂ).orientation).prod lineOrientation
  obtain ⟨N, _, _, _, _, _, _, oN, j, k, hP, hj⟩ := exists_isInPlace (I := lineModel)
    (h.isClosed_slits) (fun hι => eq_empty_of_forall_notMem fun p hp => hι.elim hp.choose)
    isClosed_axis ⟨(1, 0), one_ne_zero⟩ (fun i p hp => h.handleMap_notMem i hp)
    (fun i p hp => h.isLocalDiffeomorphAt_handleMap i hp)
    (fun i k p hp r hr => h.handleMap_inj hp hr) (fun i p hp x hx => h.exists_separation i hp hx)
    (oS.prod lineOrientation) o' fun i =>
      o'.forall_preservesAt_or_forall_neg (oS.prod lineOrientation) (n := ∞) (by simp) hA
        fun p hp => h.isLocalDiffeomorphAt_handleMap i hp
  -- the same manifold over three-space
  obtain ⟨N', _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_euclideanSpace lineModel (n := 3)
    (by simp [Complex.finrank_real_complex]) ∞ N
  have : T2Space N' := Φ.toHomeomorph.symm.isEmbedding.t2Space
  have : SecondCountableTopology N' := Φ.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have : IsManifold (𝓡 3) 1 N' := IsManifold.of_le (n := ∞) (by simp)
  have hΦ : Φ.symm ∘ Φ ∘ j = j := funext fun x => Φ.symm_apply_apply (j x)
  let oN' : Manifold.Orientation (𝓡 3) N' := oN.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
    fun x => (Φ.symm.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x).bijective
  refine ⟨N', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oN', Φ ∘ j, fun i => Φ ∘ k i, hP.comp_diffeomorph Φ, fun x hx => ?_⟩
  exact Orientation.PreservesAt.of_comp_left (g := Φ.symm)
    (Manifold.Orientation.preserves_comap oN Φ.symm _ _ _) (hΦ.symm ▸ hj x hx)
    (Φ.symm.mdifferentiable (by simp) _)
    (((hP.comp_diffeomorph Φ).isLocalDiffeomorphAt x hx).contMDiffAt.mdifferentiableAt (by simp))

end IsSignedTubes

end Sutured.DiagramModel

end
