/-
Fundamental group of a surgery along a link: loops come from the link complement, and the slopes
are killed.
-/
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.HomologySphere
import Canon.Manifold3.OrientedSurgery

/-!
# The fundamental group of a surgery along a link

For the gluing data of a Dehn surgery along a link with any number of components
(`Manifold3.IsOrientedDehnSurgery`), the embedding `e` of the link complement into the new
manifold is onto on fundamental groups, because the loops of the new manifold can be pushed off
the cores of the new solid tori; and it kills the slopes, which bound the meridian discs of the
new solid tori.  For the coefficient `0 / 1` the slopes are the parallels of the tube.  The
statements on loops are free of base points (`FundamentalGroup.KillsLoop`), as is needed for
links with several components.

## Main statements

* `Manifold3.SurgeryData.pathConnectedSpace_of_isPathConnected`,
  `Manifold3.IsOrientedDehnSurgery.pathConnectedSpace`: the new manifold is path-connected.
* `Manifold3.SurgeryData.map_surjective_of_pathConnectedSpace`: `e` is onto on fundamental groups.
* `Manifold3.SurgeryData.killsLoop_map_of_parallel`: for the coefficient `0 / 1`, the parallels
  `z ↦ T i (arg z, w)` are killed.
* `Manifold3.IsOrientedDehnSurgery.exists_continuousMap_surjective_killsLoop` and
  `Manifold3.IsOrientedDehnSurgery.exists_continuousMap_complementOf_surjective_killsLoop`: both
  facts for an oriented surgery along the parallels of a tube.
* `Manifold3.IsOrientedDehnSurgery.isIntegralHomologySphere_of_subsingleton`: a surgery on a
  compact path-connected 3-manifold with trivial fundamental group is an integral homology
  sphere.
* `Manifold3.IsOrientedDehnSurgery.subsingleton_fundamentalGroup_of_homotopic_meridians`,
  `Manifold3.IsOrientedDehnSurgery.isIntegralHomologySphere_of_homotopic_meridians`: a criterion
  for a surgery along parallels in a simply connected manifold to be simply connected, hence an
  integral homology sphere: the meridians of some components are freely homotopic to parallels
  in the link complement, and the meridians of the other components are freely homotopic to
  parallels once the first components are filled back in.
-/

open scoped Manifold ContDiff Topology
open Set unitInterval FundamentalGroup TopologicalSpace

namespace Manifold3.SurgeryData

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {p q : Fin n → ℤ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **The result of a surgery is path-connected** when the complement of the link is: every
point of the image of the complement, and every point of a new solid torus, is joined to one
point of the image of the complement. -/
theorem pathConnectedSpace_of_isPathConnected (he : Continuous e) (hh : ∀ i, Continuous (h i))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (hL : IsPathConnected (L.complement : Set Y)) : PathConnectedSpace M := by
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1 hL
  let y₀ : L.complement := Classical.arbitrary _
  have hj : ∀ m : M, Joined (e y₀) m := by
    intro m
    have hm : m ∈ range e ∪ ⋃ i, range (h i) := hcov ▸ mem_univ m
    rcases hm with ⟨y, rfl⟩ | hm
    · exact ⟨(PathConnectedSpace.somePath y₀ y).map he⟩
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hm
      obtain ⟨y, hy⟩ := apply_mem_range hglue i 0 (one_ne_zero (α := ℂ))
      have h1 : Joined (e y₀) (h i (0, 1)) :=
        hy ▸ ⟨(PathConnectedSpace.somePath y₀ y).map he⟩
      have h2 : Joined (h i (0, 1)) (h i x) :=
        ⟨(PathConnectedSpace.somePath ((0 : ℝ), (1 : ℂ)) x).map (hh i)⟩
      exact h1.trans h2
  exact ⟨⟨e y₀⟩, fun a b => (hj a).symm.trans (hj b)⟩

/-- **Every loop of a surgered manifold comes from the link complement.**  For gluing data of a
surgery along a link, with a path-connected new manifold, the embedding of the link complement
into the new manifold induces a surjection of fundamental groups at every base point. -/
theorem map_surjective_of_pathConnectedSpace [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
    (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ) (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (y : L.complement) :
    Function.Surjective
      (FundamentalGroup.map (⟨e, he.continuous⟩ : C(L.complement, M)) y) := by
  obtain ⟨K, T', hT'⟩ := exists_tube he hhs hbh hdet hglue
  have hK : ∀ i t, K i t = h i (t, 0) := fun i t => by rw [← T'.core, hT']
  have hr := range_eq_complement he.isInducing (fun i => (hhs i).continuous) hcov hglue hK
  have hr' : range e = (K.complementOf Finset.univ : Set M) := by
    rw [K.complementOf_univ]
    exact hr
  let Φ : L.complement ≃ₜ K.complementOf Finset.univ :=
    he.toHomeomorph.trans (Homeomorph.setCongr hr')
  have hsurj := T'.map_inclusionOf_surjective (Finset.empty_subset Finset.univ) (Φ y)
  let Ψ : K.complementOf ∅ ≃ₜ M :=
    (Homeomorph.setCongr K.coe_complementOf_empty).trans (Homeomorph.Set.univ M)
  intro g
  obtain ⟨c₁, hc₁⟩ := (map_homeomorph_bijective Ψ
    (K.inclusionOf (Finset.empty_subset Finset.univ) (Φ y))).2 g
  obtain ⟨c₂, rfl⟩ := hsurj c₁
  obtain ⟨c₃, rfl⟩ := (map_homeomorph_bijective Φ y).2 c₂
  refine ⟨c₃, ?_⟩
  rw [← hc₁]
  induction c₃ using Quotient.inductionOn with
  | _ l => rfl

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A free loop of the link complement whose image in the new manifold is a circle around the
core in a meridian disc of a new solid torus is killed in the new manifold: the disc is a
null-homotopy. -/
theorem killsLoop_map_of_forall_apply_eq (he : Continuous e) (hh : ∀ i, Continuous (h i))
    (i : Fin n) (t : ℝ) (c : ℂ) (γ : C(Circle, L.complement))
    (hγ : ∀ z : Circle, e (γ z) = h i (t, c * z)) (y : L.complement) :
    KillsLoop (FundamentalGroup.map (⟨e, he⟩ : C(L.complement, M)) y) γ := by
  let g : C(ℂ, M) := ⟨fun w => h i (t, c * w), (hh i).comp (by fun_prop)⟩
  let ι : C(Circle, ℂ) := ⟨fun z => (z : ℂ), continuous_subtype_val⟩
  have h1 : (⟨e, he⟩ : C(L.complement, M)).comp γ = g.comp ((ContinuousMap.id ℂ).comp ι) :=
    ContinuousMap.ext fun z => hγ z
  have h2 : ((⟨e, he⟩ : C(L.complement, M)).comp γ).Nullhomotopic := by
    rw [h1]
    exact ((id_nullhomotopic ℂ).comp_left ι).comp_right g
  intro a ha
  exact killsLoop_of_nullhomotopic (MonoidHom.id _) h2 _ (ha.map _)

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **The parallels die in a surgery with coefficient `0 / 1`.**  For gluing data of a surgery
along a link with coefficient `0 / 1` on the `i`-th component, every parallel of that component,
a free loop `z ↦ T i (arg z, w)` of the link complement with `w ≠ 0`, is killed by the
homomorphism of fundamental groups induced by the embedding of the complement: it bounds a
meridian disc of the new solid torus. -/
theorem killsLoop_map_of_parallel (he : Continuous e) (hh : ∀ i, Continuous (h i))
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (hp : p i = 0) (hq : q i = 1) (hdet : s i * p i - q i * r i = 1) {w : ℂ}
    (hw : w ≠ 0) (γ : C(Circle, L.complement))
    (hγ : ∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) (y : L.complement) :
    KillsLoop (FundamentalGroup.map (⟨e, he⟩ : C(L.complement, M)) y) γ := by
  have hr : r i = -1 := by
    rw [hp, hq] at hdet
    linarith
  refine killsLoop_map_of_forall_apply_eq he hh i (-w.arg)
    (Complex.exp ((Real.log ‖w‖ : ℂ) - ((s i : ℝ) * (-w.arg) : ℝ) * Complex.I)) γ (fun z => ?_) y
  have h1 := hglue i (γ z) (-w.arg) (Real.log ‖w‖) ((z : ℂ).arg - (s i : ℝ) * (-w.arg)) (by
    rw [hγ, hp, hq, hr]
    congr 2
    · push_cast
      ring
    · have h2 : ((((0 : ℤ) : ℝ) * ((z : ℂ).arg - (s i : ℝ) * (-w.arg)) +
          (((-1 : ℤ) : ℝ)) * (-w.arg) : ℝ) : ℂ) = (w.arg : ℂ) := by
        push_cast
        ring
      rw [h2, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw),
        Complex.norm_mul_exp_arg_mul_I])
  rw [h1]
  congr 2
  have h3 : ((Real.log ‖w‖ : ℝ) : ℂ) +
      (((z : ℂ).arg - (s i : ℝ) * (-w.arg) : ℝ) : ℂ) * Complex.I =
      ((Real.log ‖w‖ : ℂ) - ((s i : ℝ) * (-w.arg) : ℝ) * Complex.I) +
        ((z : ℂ).arg : ℂ) * Complex.I := by
    push_cast
    ring
  have h4 : Complex.exp (((z : ℂ).arg : ℂ) * Complex.I) = z := by
    have h5 := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h5
  rw [h3, Complex.exp_add, h4]

end Manifold3.SurgeryData

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The complement of a link with a tube in a path-connected Hausdorff 3-manifold is
path-connected. -/
theorem isPathConnected_complement_of_tube [PathConnectedSpace Y] {L : Knot.Link (𝓡 3) Y n}
    (T : Knot.Tube L) : IsPathConnected (L.complement : Set Y) := by
  have h := T.isPathConnected_complementOf Finset.univ
  rwa [L.complementOf_univ] at h

/-- **The result of an oriented surgery on a path-connected manifold is path-connected.** -/
theorem IsOrientedDehnSurgery.pathConnectedSpace [PathConnectedSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T p q oM) : PathConnectedSpace M := by
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  exact SurgeryData.pathConnectedSpace_of_isPathConnected he.continuous
    (fun i => (hhs i).continuous) hcov hglue (isPathConnected_complement_of_tube T)

/-- **The fundamental group of a surgery along parallels.**  Let the oriented manifold `M` be
obtained from a path-connected Hausdorff 3-manifold `Y` by oriented Dehn surgery with coefficient
`0 / 1` on every component of a link, that is, by the surgery framed by the parallels of the tube
`T`.  Then there is a continuous map `e` from the complement of the link to `M` which induces a
surjection of fundamental groups at every base point, and whose induced homomorphisms kill every
parallel `z ↦ T i (arg z, w)`, `w ≠ 0`, of every component. -/
theorem IsOrientedDehnSurgery.exists_continuousMap_surjective_killsLoop [PathConnectedSpace Y]
    {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
    {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oM) :
    ∃ e : C(L.complement, M), (∀ y, Function.Surjective (FundamentalGroup.map e y)) ∧
      ∀ (i : Fin n) (w : ℂ), w ≠ 0 → ∀ γ : C(Circle, L.complement),
        (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) →
          ∀ y, KillsLoop (FundamentalGroup.map e y) γ := by
  have hpc := hs.pathConnectedSpace
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  refine ⟨⟨e, he.continuous⟩, fun y => SurgeryData.map_surjective_of_pathConnectedSpace
    he.isEmbedding hhs hbh hcov hdet hglue y, fun i w hw γ hγ y => ?_⟩
  exact SurgeryData.killsLoop_map_of_parallel he.continuous (fun i => (hhs i).continuous) hglue i
    rfl rfl (hdet i) hw γ hγ y

/-- **The fundamental group of a surgery along parallels**, on the complement of all components
in the form `Knot.Link.complementOf`.  Let the oriented manifold `M` be obtained from a
path-connected Hausdorff 3-manifold `Y` by oriented Dehn surgery with coefficient `0 / 1` on
every component of a link.  Then there is a continuous map `e` from the complement of all
components to `M` which induces a surjection of fundamental groups at every base point, and
whose induced homomorphisms kill every parallel `z ↦ T i (arg z, w)`, `w ≠ 0`, of every
component. -/
theorem IsOrientedDehnSurgery.exists_continuousMap_complementOf_surjective_killsLoop
    [PathConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oM) :
    ∃ e : C(L.complementOf Finset.univ, M),
      (∀ y, Function.Surjective (FundamentalGroup.map e y)) ∧
      ∀ (i : Fin n) (w : ℂ), w ≠ 0 → ∀ γ : C(Circle, L.complementOf Finset.univ),
        (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) →
          ∀ y, KillsLoop (FundamentalGroup.map e y) γ := by
  obtain ⟨e, he, hk⟩ := hs.exists_continuousMap_surjective_killsLoop
  have hset : ((L.complementOf Finset.univ : Opens Y) : Set Y) = (L.complement : Set Y) := by
    rw [L.complementOf_univ]
  let Θ : L.complementOf Finset.univ ≃ₜ L.complement := Homeomorph.setCongr hset
  let Θc : C(L.complementOf Finset.univ, L.complement) := Θ
  refine ⟨e.comp Θc, fun y => ?_, fun i w hw γ hγ y => ?_⟩
  · intro g
    obtain ⟨c, hc⟩ := he (Θ y) g
    obtain ⟨c', rfl⟩ := (map_homeomorph_bijective Θ y).2 c
    exact ⟨c', by rw [map_comp_apply]; exact hc⟩
  · intro g hg
    rw [map_comp_apply]
    exact hk i w hw (Θc.comp γ) (fun z => hγ z) (Θ y) _ (hg.map Θc)

/-- **A simply connected surgery is an integral homology sphere.**  If the oriented manifold `M`
is obtained by oriented Dehn surgery along a link in a compact path-connected Hausdorff
3-manifold, and the fundamental group of `M` at some point is trivial, then `M` is an integral
homology sphere. -/
theorem IsOrientedDehnSurgery.isIntegralHomologySphere_of_subsingleton [CompactSpace Y]
    [PathConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {p q : Fin n → ℤ} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T p q oM) (x : M)
    (hx : Subsingleton (FundamentalGroup M x)) : IsIntegralHomologySphere (𝓡 3) M := by
  have hpc := hs.pathConnectedSpace
  obtain ⟨hM, -, e, h, r, s, he, hes, heo, hhs, hho, hcov, hdet, hglue⟩ := hs
  have := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  have : CompactSpace M := SurgeryData.compactSpace he.isEmbedding hhs hbh hcov hdet hglue
  have hab : Subsingleton (Abelianization (FundamentalGroup M x)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    rw [Subsingleton.elim a' b']
  exact ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
    (Hurewicz.subsingleton_homology_one_iff ULift.moduleEquiv x).mpr hab⟩

omit [IsManifold (𝓡 3) ∞ Y] in
/-- A homomorphism that kills a free loop running once along the meridian `z ↦ T j (0, z)` of a
component, in either direction, kills the meridian. -/
theorem killsLoop_meridianOf_of_coe_eq {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L)
    {S : Finset (Fin n)} {b : L.complementOf S} {G : Type*} [Group G]
    {φ : FundamentalGroup (L.complementOf S) b →* G} (j : Fin n)
    {μ : C(Circle, L.complementOf S)} (h : KillsLoop φ μ)
    (hμ : (∀ z : Circle, (μ z : Y) = T j (0, z)) ∨
      ∀ z : Circle, (μ z : Y) = T j (0, (z⁻¹ : Circle))) :
    KillsLoop φ (T.meridianOf S j) := by
  rcases hμ with h1 | h1
  · have e1 : μ = T.meridianOf S j := ContinuousMap.ext fun z => Subtype.ext (h1 z)
    rw [← e1]
    exact h
  · refine h.inv fun z => Subtype.ext ?_
    rw [h1, inv_inv]
    rfl

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The parallel `z ↦ T i (arg z, w)` of a component of a tube, `w ≠ 0`, as a free loop in the
complement of all components. -/
theorem exists_parallel_complementOf_univ {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L) (i : Fin n)
    {w : ℂ} (hw : w ≠ 0) :
    ∃ γ : C(Circle, L.complementOf Finset.univ),
      ∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w) := by
  have hc : Continuous fun z : Circle => T i ((z : ℂ).arg, w) := by
    have h := (T.continuous_apply_int_mul_arg i 1).comp
      (Continuous.prodMk continuous_id (continuous_const (y := w)))
    refine h.congr fun z => ?_
    simp
  exact ⟨⟨fun z => ⟨T i ((z : ℂ).arg, w), T.apply_mem_complementOf_of_ne_zero _ i _ hw⟩,
    Continuous.subtype_mk hc _⟩, fun _ => rfl⟩

/-- **A criterion for a simply connected surgery along parallels.**  Let the oriented manifold
`M` be obtained from a simply connected Hausdorff 3-manifold `Y` by oriented Dehn surgery with
coefficient `0 / 1` on every component of a link with tube `T`, and let `S` be a set of
components.  Suppose that

* for every component `j` outside `S`, some parallel `z ↦ T i (arg z, w)`, `w ≠ 0`, of some
  component is freely homotopic, in the complement of the link, to a loop running once along
  the meridian `z ↦ T j (0, z)` of `j`, in either direction; and
* for every component `j` in `S`, some parallel of some component is freely homotopic, in the
  complement of the components in `S`, to a loop running once along the meridian of `j`.

Then the fundamental group of `M` is trivial at every point.  Indeed the fundamental group of
the link complement maps onto that of `M`, killing the parallels; so it kills the meridians of
the components outside `S`, and factors through the complement of the components in `S`; there
it kills the remaining meridians, so it factors through the trivial group of `Y`. -/
theorem IsOrientedDehnSurgery.subsingleton_fundamentalGroup_of_homotopic_meridians
    [SimplyConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n}
    {T : Knot.Tube L} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oM) (S : Finset (Fin n))
    (hB : ∀ j, j ∉ S → ∃ (i : Fin n) (w : ℂ) (γ μ : C(Circle, L.complementOf Finset.univ)),
      w ≠ 0 ∧ (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) ∧ γ.Homotopic μ ∧
        ((∀ z : Circle, (μ z : Y) = T j (0, z)) ∨
          ∀ z : Circle, (μ z : Y) = T j (0, (z⁻¹ : Circle))))
    (hA : ∀ j ∈ S, ∃ (i : Fin n) (w : ℂ) (γ μ : C(Circle, L.complementOf S)),
      w ≠ 0 ∧ (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) ∧ γ.Homotopic μ ∧
        ((∀ z : Circle, (μ z : Y) = T j (0, z)) ∨
          ∀ z : Circle, (μ z : Y) = T j (0, (z⁻¹ : Circle))))
    (x : M) : Subsingleton (FundamentalGroup M x) := by
  have hpc := hs.pathConnectedSpace
  obtain ⟨e, hsurj, hkill⟩ := hs.exists_continuousMap_complementOf_surjective_killsLoop
  have hU : PathConnectedSpace (L.complementOf Finset.univ) :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_complementOf Finset.univ)
  let y₀ : L.complementOf Finset.univ := Classical.arbitrary _
  -- the meridians of the components outside `S` die
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), j ∉ S →
      KillsLoop (FundamentalGroup.map e y₀) (T.meridianOf Finset.univ j) := by
    intro j _ hj
    obtain ⟨i, w, γ, μ, hw, hγ, hγμ, hμ⟩ := hB j hj
    exact killsLoop_meridianOf_of_coe_eq T j ((hkill i w hw γ hγ y₀).of_homotopic hγμ) hμ
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_inclusionOf (Finset.subset_univ S)
    (FundamentalGroup.map e y₀) h1
  -- the meridians of the components in `S` die
  have h2 : ∀ j ∈ S, KillsLoop ψ (T.meridianOf S j) := by
    intro j hj
    obtain ⟨i, w, γ, μ, hw, hγ, hγμ, hμ⟩ := hA j hj
    obtain ⟨γ₀, hγ₀⟩ := exists_parallel_complementOf_univ T i hw
    have h3 : KillsLoop (FundamentalGroup.map e y₀) γ₀ := hkill i w hw γ₀ hγ₀ y₀
    rw [← hψ] at h3
    have h4 : (L.inclusionOf (Finset.subset_univ S)).comp γ₀ = γ :=
      ContinuousMap.ext fun z => Subtype.ext ((hγ₀ z).trans (hγ z).symm)
    have h5 : KillsLoop ψ γ := by
      rw [← h4]
      exact KillsLoop.of_comp_map (x₀ := y₀) (L.inclusionOf (Finset.subset_univ S)) (ψ := ψ) h3
    exact killsLoop_meridianOf_of_coe_eq T j (h5.of_homotopic hγμ) hμ
  have h6 : ∀ g, FundamentalGroup.map e y₀ g = 1 := by
    intro g
    rw [← hψ, MonoidHom.comp_apply]
    exact T.eq_one_of_forall_meridianOf S ψ h2 _
  have h7 : Subsingleton (FundamentalGroup M (e y₀)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := hsurj y₀ a
    obtain ⟨b', rfl⟩ := hsurj y₀ b
    rw [h6, h6]
  exact (fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x (e y₀))).toEquiv.subsingleton

/-- **Surgery along parallels giving an integral homology sphere.**  Under the hypotheses of
`Manifold3.IsOrientedDehnSurgery.subsingleton_fundamentalGroup_of_homotopic_meridians`, for a
compact simply connected Hausdorff 3-manifold `Y`, the result of the surgery is an integral
homology sphere. -/
theorem IsOrientedDehnSurgery.isIntegralHomologySphere_of_homotopic_meridians
    [CompactSpace Y] [SimplyConnectedSpace Y] {oY : Manifold.Orientation (𝓡 3) Y}
    {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L} {oM : Manifold.Orientation (𝓡 3) M}
    (hs : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) oM) (S : Finset (Fin n))
    (hB : ∀ j, j ∉ S → ∃ (i : Fin n) (w : ℂ) (γ μ : C(Circle, L.complementOf Finset.univ)),
      w ≠ 0 ∧ (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) ∧ γ.Homotopic μ ∧
        ((∀ z : Circle, (μ z : Y) = T j (0, z)) ∨
          ∀ z : Circle, (μ z : Y) = T j (0, (z⁻¹ : Circle))))
    (hA : ∀ j ∈ S, ∃ (i : Fin n) (w : ℂ) (γ μ : C(Circle, L.complementOf S)),
      w ≠ 0 ∧ (∀ z : Circle, (γ z : Y) = T i ((z : ℂ).arg, w)) ∧ γ.Homotopic μ ∧
        ((∀ z : Circle, (μ z : Y) = T j (0, z)) ∨
          ∀ z : Circle, (μ z : Y) = T j (0, (z⁻¹ : Circle)))) :
    IsIntegralHomologySphere (𝓡 3) M := by
  have hpc := hs.pathConnectedSpace
  have x : M := Classical.arbitrary M
  exact hs.isIntegralHomologySphere_of_subsingleton x
    (hs.subsingleton_fundamentalGroup_of_homotopic_meridians S hB hA x)

end Manifold3
