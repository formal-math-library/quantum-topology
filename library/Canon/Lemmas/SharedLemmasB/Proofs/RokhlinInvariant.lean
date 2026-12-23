import Canon.Bridge.Proofs.Casson.AdditiveRokhlin
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Manifold.SpinTransport
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.Rokhlin

/-!
# The Rokhlin invariant of an integral homology sphere: the definitions agree

`Canon.IsRokhlinInvariant` reads the Rokhlin invariant modulo two of an integral homology 3-sphere
on a surgery presentation with even unimodular linking matrix, and
`Manifold3.IsRokhlinInvariantMod2` on a compact spin 4-manifold that it bounds. They are one
invariant, since both are the Casson invariant modulo two. `Manifold3.IsRokhlinInvariant` is the
invariant modulo sixteen of a closed 3-manifold with a spin structure; on an integral homology
sphere it is eight times the other.

## Main results

* `SharedLemmasB.RokhlinInvariant.iff_mod2`: the two invariants modulo two agree.
* `SharedLemmasB.RokhlinInvariant.iff_spin`: the invariant modulo sixteen of the spin structure is
  eight times the invariant modulo two.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.RokhlinInvariant

attribute [local instance 2000] ZMod.commRing CommRing.toRing

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The Rokhlin invariant of an integral homology sphere modulo two, read on an even unimodular
surgery presentation, is the one read on a spin filling. -/
theorem iff_mod2 (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (c : ZMod 2) :
    Canon.IsRokhlinInvariant o.toOther c ↔ Manifold3.IsRokhlinInvariantMod2 o c := by
  have := hM.2.2.1
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_isCassonInvariant
  let S := Canon.OrientedHomologySphere.ofBundled ⟨M, o⟩ hM
  rw [Casson.isRokhlinInvariantMod2_iff_of_agree
    (lam := fun N _ _ _ _ oN hN =>
      have := hN.2.2.1
      f (Canon.OrientedHomologySphere.ofBundled ⟨N, oN⟩ hN)) hf (fun _ _ => rfl) o hM c]
  refine ⟨fun h => (hf.intCast_eq_rokhlin (M := S) h).symm, ?_⟩
  rintro rfl
  obtain ⟨μ, hμ⟩ := Canon.ClosedOrientedManifold.exists_isRokhlinInvariant
    (M := S.toClosedOrientedManifold) S.isIntegralHomologySphere
  have h := hf.intCast_eq_rokhlin (M := S) hμ
  exact h ▸ hμ

/-- On an integral homology sphere the Rokhlin invariant modulo sixteen of any spin structure is
eight times the invariant modulo two. -/
theorem iff_spin [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {p₀ : Manifold.OrientedFrameBundle o}
    (σ : Manifold.SpinStructureB o p₀) (c : ZMod 2) :
    Canon.IsRokhlinInvariant o.toOther c ↔
      ∃ k : ℤ, Manifold3.IsRokhlinInvariant σ ((8 * k : ℤ) : ZMod 16) ∧ c = (k : ZMod 2) := by
  rw [iff_mod2 o hM]
  constructor
  · rintro ⟨-, hc, p, τ, W, i1, i2, i3, i4, oW, j, F, ρ, k, h1, h2, h3, hb, hs, rfl⟩
    -- a homology sphere has one spin structure at every base frame
    have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
    have ha : Subsingleton (Abelianization
        (FundamentalGroup M (Manifold.OrientedFrameBundle.proj p₀))) :=
      (Hurewicz.subsingleton_homology_one_iff (B₀ := ModuleCat.of ℤ (ULift ℤ))
        ULift.moduleEquiv (Manifold.OrientedFrameBundle.proj p₀)).1 hM.2.2.2.2.2
    obtain ⟨γ⟩ := Manifold.OrientedFrameBundle.joined p p₀
    obtain rfl : τ.transport γ = σ :=
      (Manifold.SpinStructureB.subsingleton_of_subsingleton_abelianization).elim _ _
    exact ⟨k, ⟨W, i1, i2, i3, i4, oW, j, F, ρ.transport (γ.map F.continuous), 8 * k, h1, h2, h3,
      hb.transport γ, hs, rfl⟩, rfl⟩
  · rintro ⟨k, ⟨W, i1, i2, i3, i4, oW, j, F, τ, s, h1, h2, h3, hb, hs, h5⟩, rfl⟩
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (s - 8 * k) 16).1
      (by rw [Int.cast_sub, h5, sub_self])
    obtain rfl : s = 8 * (k + 2 * t) := by omega
    refine ⟨hM, inferInstance, p₀, σ, W, i1, i2, i3, i4, oW, j, F, τ, k + 2 * t, h1, h2, h3, hb,
      hs, ?_⟩
    rw [Int.cast_add, (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * t) 2).2 ⟨t, rfl⟩, add_zero]

end SharedLemmasB.RokhlinInvariant
