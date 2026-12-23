/-
Tests for the Rokhlin invariant.
-/
import Canon.Manifold3.Rokhlin
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Signature.Sanity
import Canon.Manifold.Models.BoundaryFrame
import Canon.Manifold.Models.ClosedBallSpin
import Canon.Manifold.Models.ClosedBallFundamentalCycle
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Manifold3.HomologySphere.Sanity
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.Manifold.SpinReverse
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Lemmas.Manifold3.Quadric.Bordism
import Canon.Lemmas.Manifold3.Quadric.SpinBoundary
import Canon.Lemmas.Manifold3.Quadric.Signature
import Canon.Lemmas.Manifold3.EightResolution.HomologySphere
import Canon.Lemmas.Bordism.EndsEmbedding

/-!
# Tests for the Rokhlin invariant

* Example: the three-sphere, with its standard orientation and the spin structure induced by a
  spin structure of the closed unit ball of `ℝ⁴`, is the spin boundary of that ball, and the
  signature of the ball is `0` since the ball is contractible.  So the three-sphere, an integral
  homology sphere, has the Rokhlin invariant `0` modulo `16` and the Rokhlin invariant `0`
  modulo `2`.
* Value, with its sign: the disc bundle of the tangent bundle of the two-sphere, a part of the
  complex quadric, has for the complex orientation the signature `-1`, and its boundary is real
  projective 3-space with the orientation opposite to the one from the round sphere.  So that
  spin boundary has the Rokhlin invariant `-1` modulo `16`, and real projective 3-space oriented
  from the round sphere has `1` for some spin structure; these classes are neither `0` nor
  multiples of `8`.
* Value: the link of the singularity `x² = y³ + z⁵`, built by resolving the singularity, is an
  integral homology sphere and the spin boundary of the plumbing of eight spheres along `E₈`,
  whose signature is `8` or `-8`; so it has the Rokhlin invariant `1` modulo `2`, and `8` modulo
  `16` for some spin structure.
* The source's form: when the Rokhlin invariant is unique, it is the class modulo `16` of the
  signature of every compact spin 4-manifold with the given spin boundary, and for an integral
  homology sphere the class modulo `2` of one eighth of that signature.
* The two invariants: a class is the Rokhlin invariant modulo `2` of an integral homology sphere
  exactly when it is the class of an integer `k` such that some spin structure has the Rokhlin
  invariant `8 k` modulo `16` (`isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant`).
* The Rokhlin invariant does not depend on the base frame of the spin structure: moving the base
  frame along a path of frames, and the spin structure with it, keeps the invariant; when all
  frames are joined to one frame, the invariant modulo `2` is read from the spin structures at
  that frame.
* An integral homology sphere has at most one spin structure at every base frame, its fundamental
  group being perfect; so its Rokhlin invariant modulo `2` does not depend on the spin structure:
  it is read from any base frame and any spin structure there.
* Reversing the orientation changes the sign of the Rokhlin invariant, `μ(-M, σ) = -μ(M, σ)`,
  the bounding 4-manifold being taken with the opposite orientation; so the Rokhlin invariant
  modulo `2` does not depend on the orientation.
* A manifold with a Rokhlin invariant has dimension three and is compact, being homeomorphic to
  the boundary of a compact 4-manifold; so the real line, with any of its spin structures, and
  Euclidean space `ℝ³` have no Rokhlin invariant.
* The Rokhlin invariant modulo `2` of an integral homology sphere is `0` exactly when some spin
  structure has the Rokhlin invariant `0` modulo `16`, and `1` exactly when some spin structure
  has the Rokhlin invariant `8` modulo `16`.  A manifold with a Rokhlin invariant modulo `2` is an
  integral homology sphere, so the real line, `ℝ³`, the product `S¹ × S²` and real projective
  3-space have none.

That the invariant is unique is Rokhlin's theorem, and that every closed 3-manifold with a spin
structure has one is a theorem as well; neither is proved here.
-/

namespace Manifold3

open scoped Manifold ContDiff
open Module

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- The two Rokhlin invariants. The class `c` is the Rokhlin invariant modulo `2` of `M` exactly
when `M` is an integral homology sphere and, for some spin structure `σ` of `M` and some integer
`k` of class `c`, the Rokhlin invariant `μ(M, σ)` modulo `16` is the class of `8 k`: a bounding
4-manifold whose signature is `8 k` modulo `16` has a signature `8 k'` with `k'` of the class of
`k`. -/
theorem isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant (o : Manifold.Orientation I M)
    (c : ZMod 2) :
    IsRokhlinInvariantMod2 o c ↔
      IsIntegralHomologySphere I M ∧
        ∃ (_ : ConnectedSpace M) (p₀ : Manifold.OrientedFrameBundle o)
          (σ : Manifold.SpinStructureB o p₀) (k : ℤ),
          IsRokhlinInvariant σ ((8 * k : ℤ) : ZMod 16) ∧ c = (k : ZMod 2) := by
  constructor
  · rintro ⟨hM, hc, p₀, σ, W, i1, i2, i3, i4, oW, j, F, τ, k, h1, h2, h3, hb, hs, rfl⟩
    exact ⟨hM, hc, p₀, σ, k, ⟨W, i1, i2, i3, i4, oW, j, F, τ, 8 * k, h1, h2, h3, hb, hs, rfl⟩,
      rfl⟩
  · rintro ⟨hM, hc, p₀, σ, k, ⟨W, i1, i2, i3, i4, oW, j, F, τ, s, h1, h2, h3, hb, hs, h5⟩, rfl⟩
    have h0 : ((s - 8 * k : ℤ) : ZMod 16) = 0 := by
      rw [Int.cast_sub, h5, sub_self]
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - 8 * k) 16).1 h0
    have hs' : s = 8 * (k + 2 * t) := by omega
    refine ⟨hM, hc, p₀, σ, W, i1, i2, i3, i4, oW, j, F, τ, k + 2 * t, h1, h2, h3, hb, ?_, ?_⟩
    · rwa [hs'] at hs
    · have h2t : ((2 * t : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * t) 2).2 ⟨t, rfl⟩
      rw [Int.cast_add, h2t, add_zero]

section Connected

variable [ConnectedSpace M] {p₀ : Manifold.OrientedFrameBundle o}
  {σ : Manifold.SpinStructureB o p₀}

/-- A manifold with a Rokhlin invariant has dimension three. -/
theorem IsRokhlinInvariant.finrank_eq {m : ZMod 16} (h : IsRokhlinInvariant σ m) :
    finrank ℝ E = 3 := by
  obtain ⟨W, _, _, _, _, oW, j, F, τ, s, -, -, -, hb, -, -⟩ := h
  obtain ⟨-, -, -, ⟨h4, -⟩, -⟩ := hb
  have h5 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  omega

/-- A manifold with a Rokhlin invariant is compact: it is homeomorphic to the boundary of a
compact manifold. -/
theorem IsRokhlinInvariant.compactSpace {m : ZMod 16} (h : IsRokhlinInvariant σ m) :
    CompactSpace M := by
  obtain ⟨W, _, _, _, _, oW, j, F, τ, s, -, hc, -, hb, -, -⟩ := h
  obtain ⟨-, hj, hr, -, -⟩ := hb
  have hcl : IsClosed (Set.range j) := by
    rw [hr]
    exact (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  exact (Topology.IsClosedEmbedding.mk hj hcl).compactSpace

/-- The source's form. When `m` is the only class that can be a Rokhlin invariant of `(M, σ)`,
which is Rokhlin's theorem, `m` is the class modulo `16` of the signature `s` of every smooth
compact connected oriented 4-manifold `W` with a spin structure `τ` whose spin boundary is
`(M, σ)`. -/
theorem eq_intCast_signature_of_isBoundaryOf {m : ZMod 16}
    (hu : ∀ m' : ZMod 16, IsRokhlinInvariant σ m' → m' = m)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [ConnectedSpace W] [T2Space W] [CompactSpace W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : M → W}
    {F : C(Manifold.OrientedFrameBundle o, Manifold.OrientedFrameBundle oW)}
    {τ : Manifold.SpinStructureB oW (F p₀)} {s : ℤ} (hj : ContMDiff I (𝓡∂ 4) ∞ j)
    (hb : σ.IsBoundaryOf j F τ) (hs : Manifold.IsSignature 1 oW s) : m = (s : ZMod 16) :=
  (hu _ ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, oW, j, F, τ, s,
    inferInstance, inferInstance, hj, hb, hs, rfl⟩).symm

/-- The source's form modulo `2`. When `c` is the only class that can be a Rokhlin invariant
modulo `2` of the integral homology sphere `M`, and `W` is a smooth compact connected oriented
4-manifold with a spin structure, with spin boundary `M` and a spin structure of `M`, whose
signature is `8 k`, then `c` is the class of `k`: one eighth of the signature modulo `2`. -/
theorem eq_intCast_of_isSignature_eight_mul (hM : IsIntegralHomologySphere I M) {c : ZMod 2}
    (hu : ∀ c' : ZMod 2, IsRokhlinInvariantMod2 o c' → c' = c)
    {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) ∞ W] [ConnectedSpace W] [T2Space W] [CompactSpace W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : M → W}
    {F : C(Manifold.OrientedFrameBundle o, Manifold.OrientedFrameBundle oW)}
    {τ : Manifold.SpinStructureB oW (F p₀)} {k : ℤ} (hj : ContMDiff I (𝓡∂ 4) ∞ j)
    (hb : σ.IsBoundaryOf j F τ) (hs : Manifold.IsSignature 1 oW (8 * k)) : c = (k : ZMod 2) :=
  (hu _ ⟨hM, inferInstance, p₀, σ, W, inferInstance, inferInstance, inferInstance,
    inferInstance, oW, j, F, τ, k, inferInstance, inferInstance, hj, hb, hs, rfl⟩).symm

/-- If some spin structure of an integral homology sphere has the Rokhlin invariant `0` modulo
`16`, the homology sphere has the Rokhlin invariant `0` modulo `2`. -/
theorem IsRokhlinInvariant.isRokhlinInvariantMod2_zero (hM : IsIntegralHomologySphere I M)
    (h : IsRokhlinInvariant σ 0) : IsRokhlinInvariantMod2 o 0 :=
  (isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant o 0).2
    ⟨hM, inferInstance, p₀, σ, 0, by simpa using h, by simp⟩

/-- If some spin structure of an integral homology sphere has the Rokhlin invariant `8` modulo
`16`, the signature of the 4-manifold being eight times an odd number, the homology sphere has
the Rokhlin invariant `1` modulo `2`. -/
theorem IsRokhlinInvariant.isRokhlinInvariantMod2_one (hM : IsIntegralHomologySphere I M)
    (h : IsRokhlinInvariant σ 8) : IsRokhlinInvariantMod2 o 1 :=
  (isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant o 1).2
    ⟨hM, inferInstance, p₀, σ, 1, by simpa using h, by simp⟩

/-- Choice of the base frame. The Rokhlin invariant does not depend on the base frame at which
the spin structure is taken: if the frame is moved along a path of frames, the spin structure
moved along the path has the same Rokhlin invariants. -/
theorem IsRokhlinInvariant.transport {p₁ : Manifold.OrientedFrameBundle o} {m : ZMod 16}
    (h : IsRokhlinInvariant σ m) (γ : Path p₀ p₁) : IsRokhlinInvariant (σ.transport γ) m := by
  obtain ⟨W, _, _, _, _, oW, j, F, τ, s, h1, h2, h3, hb, h4, h5⟩ := h
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, oW, j, F,
    τ.transport (γ.map F.continuous), s, h1, h2, h3, hb.transport γ, h4, h5⟩

/-- Choice of the base frame. A spin structure and the spin structure obtained from it by moving
the base frame along a path have the same Rokhlin invariants. -/
theorem isRokhlinInvariant_transport_iff {p₁ : Manifold.OrientedFrameBundle o} {m : ZMod 16}
    (γ : Path p₀ p₁) : IsRokhlinInvariant (σ.transport γ) m ↔ IsRokhlinInvariant σ m := by
  refine ⟨fun h => ?_, fun h => h.transport γ⟩
  have h1 := h.transport γ.symm
  rwa [Manifold.SpinStructureB.transport_symm_transport] at h1

/-- Choice of the base frame. When every frame of an integral homology sphere is joined to the
frame `p₀` by a path of frames, the Rokhlin invariant modulo `2` can be read from the spin
structures at `p₀` alone. -/
theorem isRokhlinInvariantMod2_iff_of_joined (hM : IsIntegralHomologySphere I M)
    (p₀ : Manifold.OrientedFrameBundle o)
    (hp₀ : ∀ p : Manifold.OrientedFrameBundle o, Joined p p₀) (c : ZMod 2) :
    IsRokhlinInvariantMod2 o c ↔
      ∃ (σ : Manifold.SpinStructureB o p₀) (k : ℤ),
        IsRokhlinInvariant σ ((8 * k : ℤ) : ZMod 16) ∧ c = (k : ZMod 2) := by
  rw [isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant]
  constructor
  · rintro ⟨-, hc, p, σ, k, h, hk⟩
    obtain ⟨γ⟩ := hp₀ p
    exact ⟨Manifold.SpinStructureB.transport γ σ, k, IsRokhlinInvariant.transport h γ, hk⟩
  · rintro ⟨σ, k, h, hk⟩
    exact ⟨hM, inferInstance, p₀, σ, k, h, hk⟩

/-- An integral homology sphere has at most one spin structure at every base frame: its first
homology group is trivial, so its fundamental group has a trivial abelianisation, and the spin
structures of a connected manifold differ by classes of `H¹(M; ℤ/2)`, homomorphisms from the
fundamental group to `{1, -1}`. -/
theorem subsingleton_spinStructure (hM : IsIntegralHomologySphere I M)
    (p₀ : Manifold.OrientedFrameBundle o) : Subsingleton (Manifold.SpinStructureB o p₀) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have h1 : Subsingleton (Abelianization
      (FundamentalGroup M (Manifold.OrientedFrameBundle.proj p₀))) :=
    (Hurewicz.subsingleton_homology_one_iff (B₀ := ModuleCat.of ℤ (ULift ℤ))
      ULift.moduleEquiv (Manifold.OrientedFrameBundle.proj p₀)).1 hM.2.2.2.2.2
  exact Manifold.SpinStructureB.subsingleton_of_subsingleton_abelianization

/-- Choice of the spin structure. The Rokhlin invariant modulo `2` of an integral homology
sphere does not depend on the base frame and the spin structure: for every base frame `p₀` and
every spin structure `σ` at `p₀`, the class `c` is the Rokhlin invariant modulo `2` exactly when
the Rokhlin invariant of `σ` modulo `16` is the class of `8 k` for an integer `k` of class `c`.
Any two frames are joined by a path of frames, and there is at most one spin structure at a
frame. -/
theorem isRokhlinInvariantMod2_iff (hM : IsIntegralHomologySphere I M)
    (σ : Manifold.SpinStructureB o p₀) (c : ZMod 2) :
    IsRokhlinInvariantMod2 o c ↔
      ∃ k : ℤ, IsRokhlinInvariant σ ((8 * k : ℤ) : ZMod 16) ∧ c = (k : ZMod 2) := by
  rw [isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant]
  constructor
  · rintro ⟨-, hc, p, σ', k, h, hk⟩
    obtain ⟨γ⟩ := Manifold.OrientedFrameBundle.joined p p₀
    have hs := subsingleton_spinStructure hM p₀ (o := o)
    have h2 := IsRokhlinInvariant.transport h γ
    rw [Subsingleton.elim (Manifold.SpinStructureB.transport γ σ') σ] at h2
    exact ⟨k, h2, hk⟩
  · rintro ⟨k, h, hk⟩
    exact ⟨hM, inferInstance, p₀, σ, k, h, hk⟩

/-- Property. Reversing the orientation changes the sign of the Rokhlin invariant,
`μ(-M, σ) = -μ(M, σ)`: if `M` with the orientation `-o` and the spin structure `σ` has the
Rokhlin invariant `m`, then `M` with the orientation `o` and the corresponding spin structure,
whose value on a loop of frames is the value of `σ` on the loop of frames with `k`-th vector
negated, has the Rokhlin invariant `-m`.  The bounding 4-manifold is the same, with the opposite
orientation, and its signature changes sign. -/
theorem IsRokhlinInvariant.reverse {p₀ : Manifold.OrientedFrameBundle o} (k : Fin (finrank ℝ E))
    {σ : Manifold.SpinStructureB (-o) (Manifold.OrientedFrameBundle.negVec k p₀)} {m : ZMod 16}
    (h : IsRokhlinInvariant σ m) :
    IsRokhlinInvariant (Manifold.SpinStructureB.reverse k σ) (-m) := by
  obtain ⟨W, _, _, _, _, oW, j, F, τ, s, h1, h2, h3, hb, h4, h5⟩ := h
  obtain ⟨F', τ', hb'⟩ := hb.exists_reverse k
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, -oW, j, F', τ', -s, h1,
    h2, h3, hb', ?_, ?_⟩
  · exact Manifold.SignatureTest.isSignature_neg_iff.2 (by rwa [neg_neg])
  · rw [h5, Int.cast_neg]

end Connected

/-- Property. The Rokhlin invariant modulo `2` does not depend on the orientation,
`μ(-M) = μ(M)`: a class modulo `2` is the Rokhlin invariant of `M` with the orientation `-o`
exactly when it is the Rokhlin invariant of `M` with the orientation `o`. -/
theorem isRokhlinInvariantMod2_neg_iff (c : ZMod 2) :
    ∀ o : Manifold.Orientation I M, IsRokhlinInvariantMod2 (-o) c ↔ IsRokhlinInvariantMod2 o c := by
  have key : ∀ o : Manifold.Orientation I M, IsRokhlinInvariantMod2 (-o) c →
      IsRokhlinInvariantMod2 o c := by
    intro o h
    rw [isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant] at h ⊢
    obtain ⟨hM, hc, q₀, σ, k, hk, rfl⟩ := h
    have h3 : finrank ℝ E = 3 := hk.finrank_eq
    obtain ⟨p₀, rfl⟩ := Manifold.OrientedFrameBundle.negVec_surjective (o := o)
      ⟨0, by rw [h3]; norm_num⟩ q₀
    refine ⟨hM, hc, p₀, Manifold.SpinStructureB.reverse _ σ, -k, ?_, ?_⟩
    · have h := hk.reverse
      have e : -((8 * k : ℤ) : ZMod 16) = ((8 * -k : ℤ) : ZMod 16) := by
        push_cast
        ring
      rwa [e] at h
    · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]
  intro o
  refine ⟨key o, fun h => key (-o) ?_⟩
  rwa [Manifold.Orientation.neg_neg]

/-- The Rokhlin invariant modulo `2` of an integral homology sphere is `0` exactly when some spin
structure has the Rokhlin invariant `0` modulo `16`. -/
theorem isRokhlinInvariantMod2_zero_iff [ConnectedSpace M] (hM : IsIntegralHomologySphere I M) :
    ∀ o : Manifold.Orientation I M, IsRokhlinInvariantMod2 o 0 ↔
      ∃ (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀),
        IsRokhlinInvariant σ 0 := by
  intro o
  constructor
  · intro h
    obtain ⟨-, hc, p₀, σ, k, h, hk⟩ :=
      (isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant o 0).1 h
    refine ⟨p₀, σ, ?_⟩
    have h2 : (2 : ℤ) ∣ k := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).1 hk.symm
    obtain ⟨l, rfl⟩ := h2
    have h0 : ((8 * (2 * l) : ℤ) : ZMod 16) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨l, by ring⟩
    rwa [h0] at h
  · rintro ⟨p₀, σ, h⟩
    exact h.isRokhlinInvariantMod2_zero hM

/-- The Rokhlin invariant modulo `2` of an integral homology sphere is `1` exactly when some spin
structure has the Rokhlin invariant `8` modulo `16`. -/
theorem isRokhlinInvariantMod2_one_iff [ConnectedSpace M] (hM : IsIntegralHomologySphere I M) :
    ∀ o : Manifold.Orientation I M, IsRokhlinInvariantMod2 o 1 ↔
      ∃ (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀),
        IsRokhlinInvariant σ 8 := by
  intro o
  constructor
  · intro h
    obtain ⟨-, hc, p₀, σ, k, h, hk⟩ :=
      (isRokhlinInvariantMod2_iff_exists_isRokhlinInvariant o 1).1 h
    refine ⟨p₀, σ, ?_⟩
    have h2 : ((k - 1 : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [← hk]
      ring
    obtain ⟨l, hl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - 1) 2).1 h2
    have hk' : k = 2 * l + 1 := by omega
    have h8 : ((8 * k : ℤ) : ZMod 16) = 8 := by
      have h16 : ((8 * k - 8 : ℤ) : ZMod 16) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨l, by rw [hk']; ring⟩
      have h9 : ((8 * k : ℤ) : ZMod 16) = ((8 * k - 8 : ℤ) : ZMod 16) + 8 := by
        push_cast
        ring
      rw [h9, h16, zero_add]
    rwa [h8] at h
  · rintro ⟨p₀, σ, h⟩
    exact h.isRokhlinInvariantMod2_one hM

/-- A manifold with a Rokhlin invariant modulo `2` is an integral homology sphere. -/
theorem IsRokhlinInvariantMod2.isIntegralHomologySphere {c : ZMod 2}
    (h : IsRokhlinInvariantMod2 o c) : IsIntegralHomologySphere I M :=
  h.1

end General

/-- The real line has no Rokhlin invariant, whatever its spin structure: its dimension is not
three. -/
theorem not_isRokhlinInvariant_line :
    ∀ (p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 1))
      (σ : Manifold.SpinStructureB (Manifold.Orientation.euclidean 1) p₀) (m : ZMod 16),
      ¬ IsRokhlinInvariant σ m := by
  intro p₀ σ m h
  have h1 := h.finrank_eq
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  omega

/-- Euclidean space `ℝ³` has no Rokhlin invariant, whatever its orientation and spin structure:
it is not compact. -/
theorem not_isRokhlinInvariant_euclidean
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀) (m : ZMod 16) :
    ¬ IsRokhlinInvariant σ m := fun h =>
  not_compactSpace_iff.2 inferInstance h.compactSpace

/-- The real line has no Rokhlin invariant modulo `2`. -/
theorem not_isRokhlinInvariantMod2_line :
    ∀ c : ZMod 2, ¬ IsRokhlinInvariantMod2 (Manifold.Orientation.euclidean 1) c := by
  intro c h
  have h1 := h.isIntegralHomologySphere.1
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  omega

/-- Euclidean space `ℝ³` has no Rokhlin invariant modulo `2`, whatever its orientation: it is not
compact. -/
theorem not_isRokhlinInvariantMod2_euclidean
    (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c : ZMod 2) :
    ¬ IsRokhlinInvariantMod2 o c := fun h =>
  not_isIntegralHomologySphere_euclideanSpace h.isIntegralHomologySphere

/-- The product `S¹ × S²`, a closed connected 3-manifold that is not an integral homology sphere,
has no Rokhlin invariant modulo `2`, whatever its orientation. -/
theorem not_isRokhlinInvariantMod2_circle_prod_sphere
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (c : ZMod 2) :
    ¬ IsRokhlinInvariantMod2 o c := fun h =>
  not_isIntegralHomologySphere_circle_prod_sphere h.isIntegralHomologySphere

/-- Real projective 3-space, the orbit space of the unit quaternions under the subgroup `{1, -1}`,
is a closed connected 3-manifold with vanishing first rational homology that is not an integral
homology sphere; it has no Rokhlin invariant modulo `2`, whatever its orientation. -/
theorem not_isRokhlinInvariantMod2_projectiveSpace
    (o : Manifold.Orientation (𝓡 3) (SphereQuotient Quaternion.signSubgroup)) (c : ZMod 2) :
    ¬ IsRokhlinInvariantMod2 o c := fun h =>
  not_isIntegralHomologySphere_projectiveSpace h.isIntegralHomologySphere

section Sphere

open Manifold

attribute [local instance] connectedSpace_sphere

/-- The closed unit ball is contractible. -/
theorem contractibleSpace_closedBall (n : ℕ) : ContractibleSpace (ClosedBall n) :=
  (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).contractibleSpace
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- Value. The closed unit ball of `ℝ⁴` has signature `0`. -/
theorem isSignature_closedBall_four : IsSignature 1 (ClosedBall.orientation 4) 0 := by
  obtain ⟨z, hz⟩ := ClosedBall.exists_isFundamentalCycle 4
  obtain ⟨s, hs⟩ :=
    (SignatureTest.exists_isSignature_iff (k := 1) (o := ClosedBall.orientation 4)).2 ⟨z, hz⟩
  have := contractibleSpace_closedBall 4
  have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ (ClosedBall 4) ℝ (2 * 1)) :=
    AlgebraicTopology.subsingleton_singularCohomology_of_contractibleSpace ℝ (ClosedBall 4) ℝ
      (by norm_num)
  have h0 := SignatureTest.IsSignature.eq_zero_of_subsingleton_singularCohomology hs
  rwa [h0] at hs

/-- Example. The three-sphere, with its standard orientation and the spin structure induced by
a spin structure `τ` of the closed unit ball of `ℝ⁴`, has the Rokhlin invariant `0`: it is the
spin boundary of the ball, whose signature is `0`. -/
theorem isRokhlinInvariant_sphere {p₀ : OrientedFrameBundle (sphereOrientation 3)}
    (τ : SpinStructureB (ClosedBall.orientation 4) (ClosedBall.boundaryFrame 3 p₀)) :
    IsRokhlinInvariant (ClosedBall.boundarySpin τ) 0 :=
  ⟨ClosedBall 4, inferInstance, inferInstance, inferInstance, inferInstance,
    ClosedBall.orientation 4, ClosedBall.sphereInclusion 3, ClosedBall.boundaryFrame 3, τ, 0,
    inferInstance, inferInstance, ClosedBall.contMDiff_sphereInclusion 3,
    ClosedBall.isBoundaryOf_boundarySpin τ, isSignature_closedBall_four, by simp⟩

/-- Example. At every base frame, some spin structure of the three-sphere has the Rokhlin
invariant `0`. -/
theorem exists_isRokhlinInvariant_sphere (p₀ : OrientedFrameBundle (sphereOrientation 3)) :
    ∃ σ : SpinStructureB (sphereOrientation 3) p₀, IsRokhlinInvariant σ 0 := by
  obtain ⟨τ⟩ := ClosedBall.nonempty_spinStructure_four (ClosedBall.boundaryFrame 3 p₀)
  exact ⟨_, isRokhlinInvariant_sphere τ⟩

/-- The oriented frame bundle of the sphere `Sⁿ` is not empty: at the point `e₀` the frame with
image `e₁, …, eₙ` is positive. -/
theorem nonempty_orientedFrameBundle_sphere (n : ℕ) :
    Nonempty (OrientedFrameBundle (sphereOrientation n)) := by
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨b, hb⟩ := exists_basis_mvfderiv_coe_sphere_eq_single n x rfl
  exact ⟨⟨(x, fun i => ⟨x, b i⟩),
    ⟨b, basis_orientation_eq_sphereOrientation_of_eq_single n x rfl b hb, fun _ => rfl⟩⟩⟩

/-- Value. The three-sphere, an integral homology sphere, with its standard orientation has the
Rokhlin invariant `0` modulo `2`, as it bounds the four-ball, of signature `0`. -/
theorem isRokhlinInvariantMod2_sphere : IsRokhlinInvariantMod2 (sphereOrientation 3) 0 := by
  obtain ⟨p₀⟩ := nonempty_orientedFrameBundle_sphere 3
  obtain ⟨σ, hσ⟩ := exists_isRokhlinInvariant_sphere p₀
  exact hσ.isRokhlinInvariantMod2_zero isIntegralHomologySphere_sphere

end Sphere

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]

/-- Property. Reversing the orientation changes the sign of the Rokhlin invariant, in the form
used for values: if some spin structure of `M` with the orientation `-o` has the Rokhlin
invariant `m`, then some spin structure of `M` with the orientation `o` has the Rokhlin
invariant `-m`. -/
theorem exists_isRokhlinInvariant_neg_of_neg (o : Manifold.Orientation I M) {m : ZMod 16}
    (h : ∃ (q₀ : Manifold.OrientedFrameBundle (-o)) (σ : Manifold.SpinStructureB (-o) q₀),
      IsRokhlinInvariant σ m) :
    ∃ (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀),
      IsRokhlinInvariant σ (-m) := by
  obtain ⟨q₀, σ, hσ⟩ := h
  have h3 : finrank ℝ E = 3 := hσ.finrank_eq
  obtain ⟨p₀, rfl⟩ := Manifold.OrientedFrameBundle.negVec_surjective (o := o)
    ⟨0, by rw [h3]; norm_num⟩ q₀
  exact ⟨p₀, Manifold.SpinStructureB.reverse _ σ, hσ.reverse⟩

end Reverse

section ProjectiveSpace

/-- Value, with its sign. Let `W` be a compact connected oriented 4-manifold with an orientation
preserving embedding `j` onto the disc bundle `|b| ≤ 1/8` of the quadric
`z₁² + z₂² + z₃² = 1` in `ℂ³`, which is oriented as a complex surface; its boundary is real
projective 3-space with the orientation opposite to the one from the round sphere.  Every spin
structure `σ` of this boundary that bounds a spin structure of `W` has the Rokhlin invariant
`-1` modulo `16`, since the intersection form of `W` is negative definite of rank one: the zero
section has self-intersection `-2`. -/
theorem isRokhlinInvariant_projectiveSpace_of_discBundle
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
      { carrier := SphereQuotient Quaternion.signSubgroup, orientation := -projectiveOrientation })
    [ConnectedSpace W.carrier] (j : W.carrier → Quadric.Space)
    (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j) (hinj : Function.Injective j)
    (hr : Set.range j =
      {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔
      (j w).val.2 0 ^ 2 + (j w).val.2 1 ^ 2 + (j w).val.2 2 ^ 2 < 1 / 64)
    {p₀ : Manifold.OrientedFrameBundle (-projectiveOrientation)}
    {σ : Manifold.SpinStructureB (-projectiveOrientation) p₀}
    {F : C(Manifold.OrientedFrameBundle (-projectiveOrientation),
      Manifold.OrientedFrameBundle W.orientation)}
    {τ : Manifold.SpinStructureB W.orientation (F p₀)} (hσ : σ.IsBoundaryOf W.outEnd F τ) :
    IsRokhlinInvariant σ (-1) :=
  ⟨W.carrier, inferInstance, inferInstance, inferInstance, inferInstance, W.orientation,
    W.outEnd, F, τ, -1, inferInstance, inferInstance, BordismB.contMDiff_outEnd W, hσ,
    Quadric.isSignature W j hj hinj hr ho hint, by simp⟩

/-- Value, with its sign, for a spin structure that exists. The disc bundle `|b| ≤ 1/8` of the
quadric, with the complex orientation, has a spin structure, and the induced spin structure `σ`
of its boundary, real projective 3-space with the orientation opposite to the one from the round
sphere, has the Rokhlin invariant `-1` modulo `16`. -/
theorem exists_isRokhlinInvariant_discBundle_neg_one :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 3)
        { carrier := SphereQuotient Quaternion.signSubgroup, orientation := -projectiveOrientation })
      (j : W.carrier → Quadric.Space)
      (p₀ : Manifold.OrientedFrameBundle (-projectiveOrientation))
      (σ : Manifold.SpinStructureB (-projectiveOrientation) p₀)
      (F : C(Manifold.OrientedFrameBundle (-projectiveOrientation),
        Manifold.OrientedFrameBundle W.orientation))
      (_ : ConnectedSpace W.carrier) (τ : Manifold.SpinStructureB W.orientation (F p₀)),
      Function.Injective j ∧
        Set.range j =
          {x : Quadric.Space | x.val.2 0 ^ 2 + x.val.2 1 ^ 2 + x.val.2 2 ^ 2 ≤ 1 / 64} ∧
        (∀ w : W.carrier, W.orientation.PreservesAt Quadric.Space.orientation j w) ∧
        σ.IsBoundaryOf W.outEnd F τ ∧ IsRokhlinInvariant σ (-1) := by
  obtain ⟨W, j, hconn, hj, hinj, hr, ho, hint⟩ := Quadric.exists_bordism
  obtain ⟨p₀, σ, F, τ, hσ⟩ := Quadric.exists_isBoundaryOf W j hj ho
  exact ⟨W, j, p₀, σ, F, hconn, τ, hinj, hr, ho, hσ,
    isRokhlinInvariant_projectiveSpace_of_discBundle W j hj hinj hr ho hint hσ⟩

/-- Value. Real projective 3-space with the orientation opposite to the one from the round sphere
has the Rokhlin invariant `-1` modulo `16` for some spin structure; this class is not `0` and is
not a multiple of `8`. -/
theorem exists_isRokhlinInvariant_projectiveSpace_neg_one :
    ∃ (p₀ : Manifold.OrientedFrameBundle (-projectiveOrientation))
      (σ : Manifold.SpinStructureB (-projectiveOrientation) p₀), IsRokhlinInvariant σ (-1) := by
  obtain ⟨-, -, p₀, σ, -, -, -, -, -, -, -, hσ⟩ := exists_isRokhlinInvariant_discBundle_neg_one
  exact ⟨p₀, σ, hσ⟩

/-- Value. Real projective 3-space, oriented from the round sphere, has the Rokhlin invariant `1`
modulo `16` for some spin structure: it bounds the disc bundle with the reversed orientation, of
signature `1`. -/
theorem exists_isRokhlinInvariant_projectiveSpace_one :
    ∃ (p₀ : Manifold.OrientedFrameBundle projectiveOrientation)
      (σ : Manifold.SpinStructureB projectiveOrientation p₀), IsRokhlinInvariant σ 1 := by
  obtain ⟨p₁, σ₁, h⟩ := exists_isRokhlinInvariant_neg_of_neg projectiveOrientation
    exists_isRokhlinInvariant_projectiveSpace_neg_one
  rw [neg_neg] at h
  exact ⟨p₁, σ₁, h⟩

end ProjectiveSpace

section EightSpheres

/-- Value. The link of the singularity `x² = y³ + z⁵` is an integral homology sphere with the
Rokhlin invariant `1` modulo `2`: it is the spin boundary of the plumbing of eight spheres along
`E₈`, of signature `8` or `-8`, and both eighths are odd. -/
theorem exists_isRokhlinInvariantMod2_one :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) 1 M) (o : Manifold.Orientation (𝓡 3) M),
      IsRokhlinInvariantMod2 o 1 := by
  obtain ⟨T, hF, hR⟩ := EightResolution.exists_resolution
  obtain ⟨W, hconn, p₀, σ, F, τ, k, hσ, hk, hs⟩ := T.exists_filling hF hR
  refine ⟨T.Link, inferInstance, inferInstance, inferInstance, T.linkOrientation,
    T.isIntegralHomologySphere_link, inferInstance, p₀, σ, W.carrier, inferInstance,
    inferInstance, inferInstance, hconn, W.orientation, W.outEnd, F, τ, k, inferInstance,
    inferInstance, BordismB.contMDiff_outEnd W, hσ, hs, ?_⟩
  rcases hk with rfl | rfl
  · simp
  · rw [Int.cast_neg, Int.cast_one, ZMod.neg_eq_self_mod_two]

/-- Value. An integral homology sphere has the Rokhlin invariant `8` modulo `16` for some spin
structure, so the class modulo `2` does take both values. -/
theorem exists_isRokhlinInvariant_eight :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) 1 M) (_ : ConnectedSpace M) (o : Manifold.Orientation (𝓡 3) M)
      (p₀ : Manifold.OrientedFrameBundle o) (σ : Manifold.SpinStructureB o p₀),
      IsIntegralHomologySphere (𝓡 3) M ∧ IsRokhlinInvariant σ 8 := by
  obtain ⟨M, i1, i2, i3, o, h⟩ := exists_isRokhlinInvariantMod2_one
  have hM := h.isIntegralHomologySphere
  have hc : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨p₀, σ, hσ⟩ := (isRokhlinInvariantMod2_one_iff hM o).1 h
  exact ⟨M, i1, i2, i3, hc, o, p₀, σ, hM, hσ⟩

end EightSpheres

end Manifold3
