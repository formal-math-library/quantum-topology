import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpaceChain
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffWeight
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ChainSupport

/-!
# Space read onto a manifold without a subcomplex and one point

A homeomorphism that carries the new cores of a surgery onto the zero set of a weight, a local
diffeomorphism off them, followed by a diffeomorphism that moves only points of positive weight,
reads space without the link onto the points of positive weight other than one of small weight.
Gluings at a finite stage have the same reading, and so the same invariants, outside each
neighbourhood of the cores.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_reading_offWeight`
* `Canon.Link.IsSurgeryGluing.exists_isOpen_fieldInvariant_stage_eq`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] (T : SmoothTriangulation n M) {ι : Type*}

end SmoothTriangulation

namespace Link.IsSurgeryGluing

open SphereThree FieldDegree SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Space without the link is read, after a motion of the added point to small positive weight
that fixes the points of smaller weight, onto the positive weights without that point. -/
theorem exists_reading_offWeight [CompactSpace M] [ConnectedSpace M]
    (g : L.IsSurgeryGluing o τ ψ σ) {T' : SmoothTriangulation 3 M}
    {D : Finset (Fin T'.numVertices)} (h : M ≃ₜ M)
    (hloc : ∀ x ∉ tubeCores σ, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x)
    (hK : ∀ q, T'.offWeight D q = 0 ↔ q ∈ h '' tubeCores σ) (hne : (tubeCores σ).Nonempty)
    {ε : ℝ} (hε : 0 < ε) {P : M → Prop}
    (hP : ∀ w ∈ Ioo (0 : ℝ) 1, ∀ q, T'.offWeight D q = w →
      ∃ q', T'.offWeight D q' = w ∧ P q') :
    ∃ (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (δ : ℝ), 0 < δ ∧ P (φ (h (ψ northPole))) ∧
      IsIsotopicToIdIn (𝓡 3) {q | 0 < T'.offWeight D q} φ ∧
      (∀ q, T'.offWeight D q < δ → ∀ᶠ y in 𝓝 q, φ y = y) ∧
      T'.offWeight D (φ (h (ψ northPole))) ∈ Ioo 0 ε ∧
      (∀ x ∈ L.complement,
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ ∘ h ∘ ψ ∘ toSphereThree) x) ∧
      InjOn (φ ∘ h ∘ ψ ∘ toSphereThree) L.complement ∧
      (φ ∘ h ∘ ψ ∘ toSphereThree) '' L.complement =
        {q | 0 < T'.offWeight D q} \ {φ (h (ψ northPole))} := by
  set O := T'.offWeight D
  have hO : Continuous O := continuous_offWeight D
  have hpos : ∀ q, 0 < O q ↔ q ∉ h '' tubeCores σ := fun q => by
    rw [← hK, (offWeight_nonneg D q).lt_iff_ne']
  have hcores : h '' tubeCores σ = ⋃ i, range fun t => h (σ i (t, 0)) := by
    simp only [tubeCores, image_iUnion, ← range_comp, comp_def]
  have hW : IsPreconnected {q | 0 < O q} := by
    rw [show {q | 0 < O q} = (h '' tubeCores σ)ᶜ from ext hpos, hcores]
    exact (g.isTubeSystem_solid.isPreconnected_compl_image_cores h).2
  have hpole : ψ northPole ∉ tubeCores σ := fun hc => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hc
    exact g.core_notMem i t ⟨_, L.northPole_notMem_sphereImage, e.symm⟩
  have hpW : 0 < O (h (ψ northPole)) :=
    (hpos _).2 fun hc => hpole (h.injective.mem_set_image.1 hc)
  -- a point of small positive weight
  set m := min (min ε 1) (O (h (ψ northPole))) with hm_def
  have hm : 0 < m := lt_min (lt_min hε one_pos) hpW
  obtain ⟨q₁, hq₁⟩ : ∃ q, O q = m / 2 := by
    obtain ⟨x, hx⟩ := hne
    refine intermediate_value_univ (h x) (h (ψ northPole)) hO ⟨?_, ?_⟩
    · rw [show O (h x) = 0 from (hK _).2 (mem_image_of_mem h hx)]
      linarith
    · linarith [min_le_right (min ε 1) (O (h (ψ northPole)))]
  have hmε : m ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨q₀, hq₀, hPq⟩ := hP (m / 2) ⟨half_pos hm, by linarith⟩ q₁ hq₁
  obtain ⟨f, hf, hfq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
    (isOpen_lt continuous_const hO) hW hpW (show 0 < O q₀ by linarith)
  obtain ⟨φ, rfl⟩ := hf.exists_diffeomorph
  obtain ⟨Φ, -, -, -, hΦ, K, hKc, hKW, hfix⟩ := id hf
  obtain ⟨δ, hδ, hδK⟩ := hKc.exists_forall_le' hO.continuousOn (a := 0) fun q hq => hKW hq
  have hφW : ∀ q, 0 < O (φ q) ↔ 0 < O q := fun q => by
    by_cases hq : 0 < O q
    · refine iff_of_true (by_contra fun hn => hn ?_) hq
      have e : φ q = q := φ.injective (hf.apply_of_notMem (U := {q | 0 < O q}) hn)
      rwa [e]
    · rw [hf.apply_of_notMem (U := {q | 0 < O q}) hq]
  refine ⟨φ, δ, hδ, hfq ▸ hPq, hf, fun q hq => ?_, ?_, fun x hx => ?_, ?_, ?_⟩
  · filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun hqK => (hδK q hqK).not_gt hq] with y hy
    rw [← hΦ]
    exact hfix 1 y hy
  · rw [hfq]
    rw [hq₀]
    exact ⟨by linarith, by linarith⟩
  · have hxc : ψ (toSphereThree x) ∉ tubeCores σ := fun hc => by
      obtain ⟨i, t, e⟩ := mem_iUnion.1 hc
      exact g.core_notMem i t ⟨_, (L.complementMap ⟨x, hx⟩).2, e.symm⟩
    exact ((g.isLocalDiffeomorphAt_exterior hx).comp (hg := hloc _ hxc)).comp
      (hg := φ.isLocalDiffeomorph _)
  · intro x hx y hy e
    exact toSphereThree_injective (g.exterior_injective (L.complementMap ⟨x, hx⟩).2
      (L.complementMap ⟨y, hy⟩).2 (h.injective (φ.injective e)))
  · have him : ψ ∘ toSphereThree '' L.complement =
        {x | x ∉ tubeCores σ ∧ x ≠ ψ northPole} := by
      rw [← g.range_spatial]
      ext q
      exact ⟨fun ⟨x, hx, e⟩ => ⟨⟨x, hx⟩, e⟩, fun ⟨x, e⟩ => ⟨x.1, x.2, e⟩⟩
    ext q
    rw [show φ ∘ h ∘ ψ ∘ toSphereThree '' L.complement =
      φ '' (h '' (ψ ∘ toSphereThree '' L.complement)) by simp only [image_comp], him]
    constructor
    · rintro ⟨_, ⟨x, ⟨hxc, hxp⟩, rfl⟩, rfl⟩
      exact ⟨(hφW _).2 ((hpos _).2 fun hc => hxc (h.injective.mem_set_image.1 hc)),
        fun e => hxp (h.injective (φ.injective e))⟩
    · rintro ⟨hq, hqp⟩
      obtain ⟨y, rfl⟩ := φ.surjective q
      obtain ⟨x, rfl⟩ := h.surjective y
      exact mem_image_of_mem _ (mem_image_of_mem _ ⟨fun hc =>
        (hpos _).1 ((hφW _).1 hq) (mem_image_of_mem h hc), fun e => hqp (e ▸ rfl)⟩)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A reading at a finite stage gives outside a neighbourhood of the cores the vectors of the
limit reading. -/
theorem pullVector_stage_eq {φ H h : M → M} {N : Set M} (hH : EqOn H h Nᶜ)
    {x : (EuclideanSpace ℝ (Fin 3))}
    (hx : ContinuousAt (ψ ∘ toSphereThree) x) (hxN : ψ (toSphereThree x) ∉ closure N)
    {X X' : ∀ q : M, TangentSpace (𝓡 3) q}
    (hX : (X (φ (h (ψ (toSphereThree x)))) : (EuclideanSpace ℝ (Fin 3))) = X'
        (φ (h (ψ (toSphereThree x))))) :
    pullVector (φ ∘ H ∘ ψ ∘ toSphereThree) X x = pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) X' x := by
  have hev : φ ∘ H ∘ ψ ∘ toSphereThree =ᶠ[𝓝 x] φ ∘ h ∘ ψ ∘ toSphereThree := by
    filter_upwards [hx.eventually (isClosed_closure.isOpen_compl.mem_nhds hxN)] with y hy
    exact congrArg φ (hH fun hyN => hy (subset_closure hyN))
  simp only [pullVector, differential, hev.mfderiv_eq]
  exact congrArg _ ((congrArg (fun z => (X z : (EuclideanSpace ℝ (Fin 3)))) hev.self_of_nhds).trans
      hX)

/-- For a spanning chain in space without the link some neighbourhood of the cores misses it, and
for every map of that neighbourhood's complement like the limit, gluings at the finite stage and
the limit reading have there the same invariants, also turned, for fields equal on its image. -/
theorem exists_isOpen_fieldInvariant_stage_eq (g : L.IsSurgeryGluing o τ ψ σ)
    {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2} {B : Set (EuclideanSpace ℝ (Fin 3))}
        (hB : B ⊆ L.complement)
    (hS : S ∈ chainsWithin B 2) :
    ∃ (E : Set (EuclideanSpace ℝ (Fin 3))) (N : Set M), IsOpen N ∧ tubeCores σ ⊆ N ∧ E ⊆ B ∧
      (∀ x ∈ E, ψ (toSphereThree x) ∉ closure N) ∧
      S ∈ chainsWithin E 2 ∧ ∀ (φ H h : M → M), EqOn H h Nᶜ →
      ∀ {X X' : ∀ q : M, TangentSpace (𝓡 3) q},
        (∀ x ∈ E, (X (φ (h (ψ (toSphereThree x)))) : (EuclideanSpace ℝ (Fin 3))) = X'
            (φ (h (ψ (toSphereThree x))))) →
        ∀ (w : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
            (ρ : (EuclideanSpace ℝ (Fin 3)) → ℝ) (cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2) (η : singularChains (EuclideanSpace ℝ (Fin 3)) 1),
          fieldInvariant (pullVector (φ ∘ H ∘ ψ ∘ toSphereThree) X) S cb η =
            fieldInvariant (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) X') S cb η ∧
          fieldInvariant (FieldDegree.turnedField (pullVector (φ ∘ H ∘ ψ ∘ toSphereThree) X) w ρ)
              S cb η =
            fieldInvariant (FieldDegree.turnedField
              (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) X') w ρ) S cb η := by
  obtain ⟨F, hF, hFE, hSF⟩ := exists_finite_mem_chainsOf hS
  set E : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ e ∈ F, range e
  have hEB : E ⊆ B := iUnion₂_subset fun e he => hFE e he
  have hEL : E ⊆ L.complement := hEB.trans hB
  have hsub : ∀ e ∈ F, range e ⊆ E := fun e he x hx => mem_iUnion₂.2 ⟨e, he, hx⟩
  have hSE : S ∈ chainsWithin E 2 :=
    chainsOf_le (H := chainsWithin E 2) (fun e he => toChain_mem_chainsOf (hsub e he)) hSF
  have hcE : ContinuousOn (ψ ∘ toSphereThree) E := fun x hx =>
    (g.isLocalDiffeomorphAt_exterior (hEL hx)).contMDiffAt.continuousAt.continuousWithinAt
  have hEc : IsCompact (ψ ∘ toSphereThree '' E) :=
    (hF.isCompact_biUnion fun e _ => isCompact_range e.continuous).image_of_continuousOn hcE
  have hdis : Disjoint (tubeCores σ) (ψ ∘ toSphereThree '' E) := Set.disjoint_left.2 fun q hq h' =>
      by
    obtain ⟨x, hx, rfl⟩ := h'
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hq
    exact g.core_notMem i t ⟨_, (L.complementMap ⟨x, hEL hx⟩).2, e.symm⟩
  obtain ⟨N, V, hN, hV, hTN, hEV, hNV⟩ := SeparatedNhds.of_isCompact_isCompact
    g.isTubeSystem_solid.isCompact_tubeCores hEc hdis
  have hout : ∀ x ∈ E, ψ (toSphereThree x) ∉ closure N := fun x hx =>
    Set.disjoint_right.1 (hNV.closure_left hV) (hEV (mem_image_of_mem _ hx))
  refine ⟨E, N, hN, hTN, hEB, hout, hSE, fun φ H h hH X X' hX w ρ cb η => ?_⟩
  have heq : EqOn (pullVector (φ ∘ H ∘ ψ ∘ toSphereThree) X)
      (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) X') E := fun x hx =>
    pullVector_stage_eq hH (g.isLocalDiffeomorphAt_exterior (hEL hx)).contMDiffAt.continuousAt
      (hout x hx) (hX x hx)
  have heq' : EqOn (FieldDegree.turnedField (pullVector (φ ∘ H ∘ ψ ∘ toSphereThree) X) w ρ)
      (FieldDegree.turnedField (pullVector (φ ∘ h ∘ ψ ∘ toSphereThree) X') w ρ) E := fun x hx => by
    unfold FieldDegree.turnedField
    rw [heq hx]
  unfold fieldInvariant
  rw [fieldPush_congr heq hSE, fieldPush_congr heq' hSE]
  exact ⟨rfl, rfl⟩

end Link.IsSurgeryGluing

end Canon

end
