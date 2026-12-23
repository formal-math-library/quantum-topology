/-
Punctured bordered surfaces are carried to punctured bordered surfaces by orientation-preserving
diffeomorphisms, also between surfaces living in different universes.
-/
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Surface.PuncturedBorderedOfEmbedding
import Mathlib.Topology.Instances.Shrink

/-!
# Punctured bordered surfaces and diffeomorphisms

Being a punctured bordered surface (`Surface.IsPuncturedBordered`) is a property of the oriented
diffeomorphism type: if `M` is a punctured bordered surface and `Θ` is an orientation-preserving
diffeomorphism from `M` onto `S`, then `S` is a punctured bordered surface.

The statement allows `M` and `S` to live in different universes.  The definition asks for the
compact surface in the universe of the surface itself, so the compact surface `K` of `M` has to
be replaced by a copy in the universe of `S`: `K` is the union of a copy of `S` and a finite set,
hence small, and `Shrink K` with the smooth structure and the orientation pulled back from `K`
serves.

## Main results

* `Surface.IsPuncturedBordered.of_diffeomorph`: the transfer.
-/

open Set Function TopologicalSpace

open scoped Manifold ContDiff

universe u v

namespace Surface

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] {oM : Manifold.Orientation (𝓡∂ 2) M}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}

/-- **Punctured bordered surfaces are invariant under orientation-preserving diffeomorphisms.**
If `M` is a punctured bordered surface and `Θ` is a diffeomorphism from `M` onto the oriented
surface `S` which preserves the orientations, then `S` is a punctured bordered surface.  The two
surfaces may live in different universes. -/
theorem IsPuncturedBordered.of_diffeomorph (hM : IsPuncturedBordered oM)
    (Θ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hΘ : oM.Preserves o Θ) : IsPuncturedBordered o := by
  obtain ⟨K, _, _, _, oK, P, U, e, hK, hT2, hP, hPne, hbd, hU, he⟩ := hM
  have hmemU : ∀ y : K, y ∈ U ↔ y ∉ P := fun y => by
    rw [← SetLike.mem_coe, hU]
    rfl
  -- the compact surface is small in the universe of `S`
  have hsmall : Small.{u} K := by
    have : Small.{u} P := @Countable.toSmall _ hP.countable.to_subtype
    refine small_of_surjective
      (f := Sum.elim (fun x : S => (e (Θ.symm x) : K)) (fun p : P => (p : K))) fun y => ?_
    by_cases hy : y ∈ P
    · exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
    · refine ⟨Sum.inl (Θ (e.symm ⟨y, (hmemU y).2 hy⟩)), ?_⟩
      simp
  -- a copy of the compact surface in the universe of `S`
  let ψ : Shrink.{u} K ≃ₜ K := (Shrink.homeomorph K).symm
  let _ : ChartedSpace (EuclideanHalfSpace 2) (Shrink.{u} K) := ψ.chartedSpacePullback
  have : IsManifold (𝓡∂ 2) ∞ (Shrink.{u} K) := ψ.isManifold_pullback (𝓡∂ 2) ∞
  let d : Shrink.{u} K ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ K := ψ.diffeomorphPullback (𝓡∂ 2) ∞
  let oK' : Manifold.Orientation (𝓡∂ 2) (Shrink.{u} K) :=
    oK.comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have hoK' : oK'.Preserves oK d := Manifold.Orientation.preserves_comap oK _ _ _
  have : CompactSpace (Shrink.{u} K) := ψ.symm.compactSpace
  have : T2Space (Shrink.{u} K) := ψ.symm.t2Space
  -- the inclusion of `S`
  have hval : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (fun x : M => (e x : K)) := fun x =>
    IsLocalDiffeomorphAt.comp (hf := e.isLocalDiffeomorph x)
      (hg := Manifold.isLocalDiffeomorph_subtype_val U (e x))
  have hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ fun x : S => d.symm (e (Θ.symm x) : K) :=
    fun x => IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := Θ.symm.isLocalDiffeomorph x)
        (hg := hval (Θ.symm x)))
      (hg := d.symm.isLocalDiffeomorph _)
  have hjo : o.Preserves oK' fun x : S => d.symm (e (Θ.symm x) : K) := by
    intro x
    have h1 : o.PreservesAt oK ((fun z : M => (e z : K)) ∘ Θ.symm) x :=
      Manifold.Orientation.PreservesAt.comp (f := Θ.symm) (g := fun z : M => (e z : K))
        (he (Θ.symm x)) (hΘ.diffeomorph_symm x)
        ((hval (Θ.symm x)).mdifferentiableAt (by simp)) (Θ.symm.mdifferentiable (by simp) x)
    have h2 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) ((fun z : M => (e z : K)) ∘ Θ.symm) x :=
      (IsLocalDiffeomorphAt.comp (hf := Θ.symm.isLocalDiffeomorph x)
        (hg := hval (Θ.symm x))).mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.comp (f := (fun z : M => (e z : K)) ∘ Θ.symm)
      (g := d.symm) (hoK'.diffeomorph_symm _) h1 (d.symm.mdifferentiable (by simp) _) h2
  have hbdK : d ⁻¹' (𝓡∂ 2).boundary K = (𝓡∂ 2).boundary (Shrink.{u} K) :=
    IsLocalDiffeomorph.preimage_boundary (by simp) d.isLocalDiffeomorph
  refine isPuncturedBordered_of_isLocalDiffeomorph oK' hj ?_ hjo (P := d ⁻¹' P)
    (hP.preimage d.injective.injOn) ?_ ?_ ?_
  · intro x x' h
    have h1 : (e (Θ.symm x) : K) = e (Θ.symm x') := d.symm.injective h
    exact Θ.symm.injective (e.injective (Subtype.ext h1))
  · obtain ⟨p, hp⟩ := hPne
    exact ⟨d.symm p, by simpa using hp⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h1 : (e (Θ.symm x) : K) ∉ P := (hmemU _).1 (e (Θ.symm x)).2
      simpa using h1
    · intro hy
      have hy' : d y ∉ P := hy
      refine ⟨Θ (e.symm ⟨d y, (hmemU _).2 hy'⟩), ?_⟩
      simp
  · intro y hy
    have hy' : d y ∈ (𝓡∂ 2).boundary K := by
      rw [← hbdK] at hy
      exact hy
    obtain ⟨p, hpc, hpP⟩ := hbd (d y) hy'
    have himg : d '' (𝓡∂ 2).boundary (Shrink.{u} K) = (𝓡∂ 2).boundary K := by
      rw [← hbdK]
      exact image_preimage_eq _ d.surjective
    have h1 := d.toHomeomorph.image_connectedComponentIn hy
    have h2 : p ∈ d.toHomeomorph '' connectedComponentIn ((𝓡∂ 2).boundary (Shrink.{u} K)) y := by
      rw [h1]
      have h3 : (d.toHomeomorph : Shrink.{u} K → K) '' (𝓡∂ 2).boundary (Shrink.{u} K) =
          (𝓡∂ 2).boundary K := himg
      rw [h3]
      exact hpc
    obtain ⟨z, hz, rfl⟩ := h2
    exact ⟨z, hz, hpP⟩

end Surface
