/-
Fundamental group of a surgery along parallels: a homomorphism of the group of the link that
kills the parallels factors through the group of the new manifold.
-/
import Canon.Lemmas.Manifold3.SurgeryGroupLink

/-!
# Homomorphisms that kill the parallels factor through a surgery along parallels

Let the oriented manifold `M` be obtained from a path-connected Hausdorff 3-manifold `Y` by
oriented Dehn surgery with coefficient `0 / 1` on every component of a link.  The embedding of
the link complement in `M` is onto on fundamental groups and kills the parallels
(`Manifold3.IsOrientedDehnSurgery.exists_continuousMap_complementOf_surjective_killsLoop`).
Conversely, a homomorphism from the fundamental group of the link complement that kills the
parallel `z ↦ T i (arg z, 1)` of every component factors through the fundamental group of `M`:
the new solid tori form a tube around the link of their cores in `M`, whose meridians are these
parallels, and filling solid tori kills exactly their meridians.
-/

open scoped Manifold ContDiff Topology
open Set unitInterval FundamentalGroup TopologicalSpace

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G : Type*} [Group G]

/-- Every homomorphism from the fundamental group of a space factors through the isomorphism of
fundamental groups induced by a homeomorphism onto another space. -/
theorem exists_monoidHom_comp_map_homeomorph (f : X ≃ₜ Y) {x₀ : X}
    (φ : FundamentalGroup X x₀ →* G) :
    ∃ ψ : FundamentalGroup Y (f x₀) →* G,
      ψ.comp (FundamentalGroup.map (f : C(X, Y)) x₀) = φ := by
  let E : FundamentalGroup X x₀ ≃* FundamentalGroup Y (f x₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map (f : C(X, Y)) x₀) (map_homeomorph_bijective f x₀)
  refine ⟨φ.comp E.symm.toMonoidHom, ?_⟩
  ext c
  exact congrArg φ (E.symm_apply_apply c)

/-- If `ψ ∘ f_*` kills a free loop `γ`, for a homeomorphism `f`, then `ψ` kills `f ∘ γ`. -/
theorem KillsLoop.of_comp_map_homeomorph (f : X ≃ₜ Y) {x₀ : X} {γ : C(Circle, X)}
    {ψ : FundamentalGroup Y (f x₀) →* G}
    (h : KillsLoop (ψ.comp (FundamentalGroup.map (f : C(X, Y)) x₀)) γ) :
    KillsLoop ψ ((f : C(X, Y)).comp γ) := by
  intro g hg
  obtain ⟨c, rfl⟩ := (map_homeomorph_bijective f x₀).2 g
  exact h c ((representsLoop_map_homeomorph_iff f).1 hg)

end FundamentalGroup

namespace Manifold3.SurgeryData

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- For gluing data of a surgery with coefficient `0 / 1` on the `i`-th component, the point
`T i (arg z, 1)` of the parallel of that component is sent to the point `h i (0, z)` of the
meridian of the new solid torus. -/
theorem apply_eq_of_coe_eq_parallel
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (hp : p i = 0) (hq : q i = 1) (y : L.complement) (z : Circle)
    (hy : (y : Y) = T i ((z : ℂ).arg, 1)) : e y = h i (0, z) := by
  have h1 := hglue i y 0 0 (z : ℂ).arg (by
    rw [hy, hp, hq]
    congr 2
    · push_cast
      ring
    · simp)
  have h5 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h5
  rw [h1, Complex.ofReal_zero, zero_add, h5]

/-- **Homomorphisms that kill the parallels factor through a surgery with coefficient `0 / 1`.**
For gluing data of a surgery along a link with coefficient `0 / 1` on every component, with a
path-connected new manifold, a homomorphism from the fundamental group of the link complement
that kills the parallel `z ↦ T i (arg z, 1)` of every component factors through the homomorphism
induced by the embedding of the complement: the parallels are the meridians of the new solid
tori, and filling solid tori kills exactly their meridians. -/
theorem exists_monoidHom_comp_map_of_killsLoop_parallel [IsManifold (𝓡 3) ∞ M]
    [PathConnectedSpace M] (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ) (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hp : ∀ i, p i = 0) (hq : ∀ i, q i = 1) (y : L.complement) {G : Type*} [Group G]
    (φ : FundamentalGroup L.complement y →* G)
    (hφ : ∀ (i : Fin n) (γ : C(Circle, L.complement)),
      (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, 1)) → KillsLoop φ γ) :
    ∃ ψ : FundamentalGroup M (e y) →* G,
      ψ.comp (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y) = φ := by
  obtain ⟨K, T', hT'⟩ := exists_tube he hhs hbh hdet hglue
  have hK : ∀ i t, K i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov hglue hK
  have hr' : range e = (K.complementOf Finset.univ : Set M) := by
    rw [K.complementOf_univ]
    exact hr
  let Φ : L.complement ≃ₜ K.complementOf Finset.univ :=
    he.toHomeomorph.trans (Homeomorph.setCongr hr')
  let Ψ : K.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr K.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  obtain ⟨φ', hφ'⟩ := exists_monoidHom_comp_map_homeomorph Φ φ
  -- the homomorphism kills the meridians of the new solid tori
  have hmer : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ (∅ : Finset (Fin n)) →
      KillsLoop φ' (T'.meridianOf Finset.univ i) := by
    intro i _ _
    obtain ⟨γ₁, hγ₁⟩ := exists_parallel_complementOf_univ T i (one_ne_zero (α := ℂ))
    have hset : ((L.complementOf Finset.univ : Opens Y) : Set Y) = (L.complement : Set Y) := by
      rw [L.complementOf_univ]
    let Θ : L.complementOf Finset.univ ≃ₜ L.complement := Homeomorph.setCongr hset
    let γ : C(Circle, L.complement) := (Θ : C(L.complementOf Finset.univ, L.complement)).comp γ₁
    have hγ : ∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, 1) := fun z => hγ₁ z
    have h1 : KillsLoop (φ'.comp (FundamentalGroup.map
        (Φ : C(L.complement, K.complementOf Finset.univ)) y)) γ := by
      rw [hφ']
      exact hφ i γ hγ
    have h2 : (Φ : C(L.complement, K.complementOf Finset.univ)).comp γ =
        T'.meridianOf Finset.univ i := by
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      rw [Knot.Tube.coe_meridianOf, hT']
      exact apply_eq_of_coe_eq_parallel hglue i (hp i) (hq i) (γ z) z (hγ z)
    rw [← h2]
    exact KillsLoop.of_comp_map_homeomorph Φ h1
  obtain ⟨ψ', hψ'⟩ := T'.exists_monoidHom_comp_map_inclusionOf
    (Finset.empty_subset Finset.univ) φ' hmer
  obtain ⟨ψ, hψ⟩ := exists_monoidHom_comp_map_homeomorph Ψ ψ'
  refine ⟨ψ, ?_⟩
  rw [← hφ', ← hψ', ← hψ]
  ext c
  induction c using Quotient.inductionOn with
  | _ l => rfl

end Manifold3.SurgeryData

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The fundamental group of a surgery along parallels, with its universal property.**  Let
the oriented manifold `M` be obtained from a path-connected Hausdorff 3-manifold `Y` by oriented
Dehn surgery with coefficient `0 / 1` on every component of a link.  Then there is a continuous
map `e` from the complement of all components to `M` which induces a surjection of fundamental
groups at every base point, whose induced homomorphisms kill every parallel
`z ↦ T i (arg z, w)`, `w ≠ 0`, and such that every homomorphism from the fundamental group of
the complement to a group that kills the parallel `z ↦ T i (arg z, 1)` of every component
factors through the homomorphism induced by `e`. -/
theorem IsOrientedDehnSurgery.exists_continuousMap_complementOf_factor
    [PathConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oM) :
    ∃ e : C(L.complementOf Finset.univ, M),
      (∀ y, Function.Surjective (FundamentalGroup.map e y)) ∧
      (∀ (i : Fin n) (w : ℂ), w ≠ 0 → ∀ γ : C(Circle, L.complementOf Finset.univ),
        (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) →
          ∀ y, KillsLoop (FundamentalGroup.map e y) γ) ∧
      ∀ (y : L.complementOf Finset.univ) {G : Type*} [Group G]
        (φ : FundamentalGroup (L.complementOf Finset.univ) y →* G),
        (∀ (i : Fin n) (γ : C(Circle, L.complementOf Finset.univ)),
          (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, 1)) → KillsLoop φ γ) →
        ∃ ψ : FundamentalGroup M (e y) →* G, ψ.comp (FundamentalGroup.map e y) = φ := by
  have hpc := hs.pathConnectedSpace
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have hset : ((L.complementOf Finset.univ : Opens Y) : Set Y) = (L.complement : Set Y) := by
    rw [L.complementOf_univ]
  let Θ : L.complementOf Finset.univ ≃ₜ L.complement := Homeomorph.setCongr hset
  let Θc : C(L.complementOf Finset.univ, L.complement) := Θ
  let e₀ : C(L.complement, M) := ⟨e, he.continuous⟩
  refine ⟨e₀.comp Θc, fun y => ?_, fun i w hw γ hγ y => ?_, fun y G _ φ hφ => ?_⟩
  · intro g
    obtain ⟨c, hc⟩ := SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding hhs hbh
      hcov hdet hglue (Θ y) g
    obtain ⟨c', rfl⟩ := (map_homeomorph_bijective Θ y).2 c
    exact ⟨c', by rw [map_comp_apply]; exact hc⟩
  · intro g hg
    rw [map_comp_apply]
    exact SurgeryData.killsLoop_map_of_parallel he.continuous (fun i => (hhs i).continuous)
      hglue i rfl rfl (hdet i) hw (Θc.comp γ) (fun z => hγ z) (Θ y) _ (hg.map Θc)
  · obtain ⟨φ₀, hφ₀⟩ := exists_monoidHom_comp_map_homeomorph Θ φ
    have hkill : ∀ (i : Fin n) (γ : C(Circle, L.complement)),
        (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, 1)) → KillsLoop φ₀ γ := by
      intro i γ hγ
      have h1 : KillsLoop φ
          ((Θ.symm : C(L.complement, L.complementOf Finset.univ)).comp γ) :=
        hφ i _ fun z => hγ z
      rw [← hφ₀] at h1
      have h2 := KillsLoop.of_comp_map_homeomorph Θ h1
      have h3 : (Θ : C(L.complementOf Finset.univ, L.complement)).comp
          ((Θ.symm : C(L.complement, L.complementOf Finset.univ)).comp γ) = γ :=
        ContinuousMap.ext fun z => Θ.apply_symm_apply _
      rwa [h3] at h2
    obtain ⟨ψ, hψ⟩ := SurgeryData.exists_monoidHom_comp_map_of_killsLoop_parallel he.isEmbedding
      hhs hbh hcov hdet hglue (fun _ => rfl) (fun _ => rfl) (Θ y) φ₀ hkill
    refine ⟨ψ, ?_⟩
    rw [← hφ₀, ← hψ]
    ext c
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, map_comp_apply]
    rfl

end Manifold3
