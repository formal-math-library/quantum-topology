/-
The surface under a bordism with a structure of complex lines.
-/
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations
import Canon.Lemmas.StableMappingClass.ComplexLines.Theta
import Canon.Lemmas.StableMappingClass.HomSpaces.ComplexOrientation
import Canon.Lemmas.StableMappingClass.HomSpaces.SlabCharts
import Canon.Lemmas.StableMappingClass.Trace.Regular

/-!
# The surface under a bordism with a structure of complex lines

A bordism between two vertices of the cobordism category of complex lines is the part of a long
surface between the times of its ends.  So it is a compact surface, embedded in the slab with the
boundary at the two times, and the structure orients it.  When the bordism has positive boundary
and its outgoing end is connected the surface is connected.

## Main definitions

* `StableMappingClass.HomSpaces.graphPair`: the point of the graph space over a point and a vector.
* `StableMappingClass.HomSpaces.IsStructureOriented`: an orientation given by a structure.

## Main results

* `StableMappingClass.HomSpaces.exists_marking`
* `StableMappingClass.HomSpaces.isPreconnected_slice`
* `StableMappingClass.HomSpaces.preconnectedSpace_of_marking`
-/

open Bundle Set Filter Topology Function Module HigherBord CobordismProgram
  CobordismProgram.LongManifold
open StableMappingClass.PositiveBoundary (slice mem_slice_iff IsPositiveBordism)
open StableMappingClass.Classifying (toInfinity toInfinity_injective continuous_toInfinity
  ReferenceEmbedding Marking)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

/-- The point and vector of the graph space over a point and a vector of `ℝ^n × ℝ`. -/
def graphPair {n : ℕ} (p u : (Fin n → ℝ) × ℝ) : TotalInf 1 0 × ((ℕ → ℝ) × (Fin 1 → ℝ)) :=
  ((extendZero n p.1, (fun _ => p.2), ExtSimplex.vertex 0), (extendZero n u.1, fun _ => u.2))

variable {A B : CobObj ComplexModel ComplexFibre 2 0}

/-- The orientation is the one that the structure with graph `G` gives to the embedded surface:
bases whose images are positive on some pair form are positive. -/
def IsStructureOriented (G : Set (GraphInf ComplexModel ComplexFibre 1 0)) {S : Type}
    [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (e : ReferenceEmbedding S) (o : Manifold.Orientation (𝓡∂ 2) S) : Prop :=
  ∀ x, ∃ P : TangentSpace (𝓡∂ 2) x →ₗ[ℝ] ℕ → ℝ, Injective P ∧
    (∀ u, ∃ v, ∀ k, P v (2 * k) = -P u (2 * k + 1) ∧ P v (2 * k + 1) = P u (2 * k)) ∧
    (∀ u, ∃ q : TotalSpace ComplexModel ComplexFibre,
      (graphPair (e.toFun x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin e.dim → ℝ) × ℝ) e.toFun x u), q) ∈ G ∧
        ⇑(TangentialFibre.vec q.snd) = P u) ∧
    ∀ b : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) x),
      (∃ k, 0 < pairForm P planeRank k b) → b.orientation = o.toFun x

/-- The values of a structured family over a point and a vector are unique. -/
theorem eq_of_mem_family {Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)}
    {G : Set (GraphInf ComplexModel ComplexFibre 1 0)}
    (hG : IsStructuredFamily ComplexModel ComplexFibre 2 Ω G)
    {w : TotalInf 1 0 × ((ℕ → ℝ) × (Fin 1 → ℝ))} {q q' : TotalSpace ComplexModel ComplexFibre}
    (h : (w, q) ∈ G) (h' : (w, q') ∈ G) : q = q' := by
  obtain ⟨r, M, f, -, -, rfl⟩ := hG.exists_isFamily_zero
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
  obtain ⟨h1', h2'⟩ := Prod.ext_iff.1 hp'
  have e := h1.trans h1'.symm
  simp only [Prod.ext_iff, Total.toInf] at e
  obtain ⟨⟨e1, e2, e3⟩, e4, e5⟩ := e
  have hpp : p = p' := Subtype.ext (Prod.ext (Prod.ext (extendZero_injective r e1)
    (Prod.ext e2 e3)) (Prod.ext (extendZero_injective r e4) e5))
  subst hpp
  exact h2.symm.trans h2'

variable {r : ℕ} {M : Set (Total r 1 0)}

/-- The differential of a map into a family without parameters has vertical values. -/
theorem mfderiv_mem_verticalSpace {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {I : ModelWithCorners ℝ G H} {S : Type*} [TopologicalSpace S]
    [ChartedSpace H S] {J : S → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hmem : ∀ w, ((J w).1, (J w).2, ExtSimplex.vertex 0) ∈ M) {w : S}
    (hJ : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J w) (v : TangentSpace I w) :
    mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J w v ∈
      verticalSpace M ((J w).1, (J w).2, ExtSimplex.vertex 0) := by
  let L : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] Ambient r 1 0 :=
    (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
      (ContinuousLinearMap.inl ℝ (Fin 1 → ℝ) (Fin 1 → ℝ))
  let emb : ((Fin r → ℝ) × (Fin 1 → ℝ)) → Ambient r 1 0 := fun u =>
    L u + (0, 0, (ExtSimplex.vertex (0 : Fin 1)).1)
  have hemb : ∀ u, emb u = Total.toAmbient (u.1, u.2, ExtSimplex.vertex 0) := fun u => by
    simp [emb, L, Total.toAmbient, Prod.ext_iff]
  refine mem_tangentSpace_iff.2 fun c F ⟨hFs, _, U, hU, hxU, hMU⟩ => ?_
  have hd : HasFDerivAt (fun u => F (emb u)) ((fderiv ℝ F (emb (J w))).comp L) (J w) :=
    ((hFs.differentiable (by simp)) (emb (J w))).hasFDerivAt.comp (J w)
      (L.hasFDerivAt.add_const _)
  have hm := hd.hasMFDerivAt.comp w hJ.hasMFDerivAt
  have hzero : (fun u => F (emb u)) ∘ J =ᶠ[𝓝 w] fun _ => (0 : Fin c → ℝ) := by
    have hc : ContinuousAt (fun w' => emb (J w')) w :=
      (L.continuous.add continuous_const).continuousAt.comp hJ.continuousAt
    filter_upwards [hc.preimage_mem_nhds (hU.mem_nhds (by rw [hemb]; exact hxU))] with w' hw'
    have hin : emb (J w') ∈ Total.toAmbient '' M ∩ U := ⟨⟨_, hmem w', (hemb _).symm⟩, hw'⟩
    rw [hMU] at hin
    exact hin.1
  have h0 : HasMFDerivAt I 𝓘(ℝ, Fin c → ℝ) ((fun u => F (emb u)) ∘ J) w 0 :=
    (hasMFDerivAt_const (0 : Fin c → ℝ) w).congr_of_eventuallyEq hzero
  have h := DFunLike.congr_fun (hasMFDerivAt_unique hm h0) v
  rw [hemb] at h
  exact h

/-- A family of surfaces without parameters has local equations. -/
theorem exists_localEquation {Ω : Set ((Fin 1 → ℝ) × ExtSimplex 0)} (hM : IsFamily 2 Ω M)
    {y : (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M) :
    ∃ (c : ℕ) (G : (Fin r → ℝ) × (Fin 1 → ℝ) → Fin c → ℝ),
      c + (1 + 1) = finrank ℝ ((Fin r → ℝ) × (Fin 1 → ℝ)) ∧
        IsLocalEquation {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ M} y G := by
  have hM' : M = {x : Total r 1 0 | (x.1, x.2.1) ∈
      {y : (Fin r → ℝ) × (Fin 1 → ℝ) | (y.1, y.2, ExtSimplex.vertex 0) ∈ M}} := by
    ext x
    change x ∈ M ↔ (x.1, x.2.1, ExtSimplex.vertex 0) ∈ M
    rw [← ExtSimplex.eq_vertex_zero x.2.2]
  have h := (hM.submersion _ hy).mono (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ) (T' := ⊥)
    (fun w' hw' => ⟨0, Submodule.zero_mem _, ((Submodule.mem_bot ℝ).1 hw').symm ▸ rfl⟩)
    (fun _ _ => Submodule.zero_mem _)
  have hcomp : (0 : (Fin (0 + 1) → ℝ) →ₗ[ℝ] ℝ).comp (simplexProj r 1 0) =
      (0 : (Fin r → ℝ) × (Fin 1 → ℝ) →ₗ[ℝ] ℝ).comp
        (Ambient.toBase r 1 : Ambient r 1 0 →ₗ[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ)) :=
    LinearMap.ext fun e => rfl
  rw [hcomp, hM'] at h
  obtain ⟨-, c, G, hc, hG, -⟩ := IsSubmersiveOnAt.of_toAmbient_zero
    (x := (y.1, y.2, ExtSimplex.vertex 0)) hy h
  exact ⟨c, G, by omega, hG⟩

/-- Where a family agrees near a time with a product, the line of time is tangent to it. -/
theorem timeVector_mem_tangentSpace {Fb : Type} {X : Type} {E : X → Type}
    {f : verticalBundle M → TotalSpace Fb E} {C : Set (GraphInf Fb E 1 0)}
    (hC : ∀ c, ∀ z ∈ C, graphTranslate c z ∈ C) {y : (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M) {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ z : GraphInf Fb E 1 0, |graphTime z - y.2 0| < δ → (z ∈ bundleGraph f ↔ z ∈ C)) :
    ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
      tangentSpace {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ M} y := by
  have hγ : HasDerivAt (fun t : ℝ => y + t • ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)))
      (0, fun _ => 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ))).const_add y
  refine mem_tangentSpace_of_hasDerivAt hγ (by simp) ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  let z := ((Total.toInf ((y.1, y.2, ExtSimplex.vertex 0) : Total r 1 0),
      (extendZero r 0, (0 : Fin 1 → ℝ))),
    f ⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy, Submodule.zero_mem _⟩)
  have hz : z ∈ C := (heq z (by simpa [z, graphTime, Total.toInf] using hδ)).1
    ⟨⟨((y.1, y.2, ExtSimplex.vertex 0), 0), hy, Submodule.zero_mem _⟩, rfl⟩
  obtain ⟨q, hq⟩ := (heq (graphTranslate t z)
    (by simpa [z, graphTime, graphTranslate, Total.toInf] using ht)).2 (hC t z hz)
  have h := congrArg (fun z : GraphInf Fb E 1 0 => z.1.1) hq
  simp only [z, graphTranslate, Total.toInf, Prod.ext_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hpt : (y.1, (fun i => y.2 i + t), ExtSimplex.vertex 0) = q.1.1 :=
    Prod.ext (extendZero_injective r h1).symm (Prod.ext h2.symm h3.symm)
  have hmem : (y.1, (fun i => y.2 i + t), ExtSimplex.vertex 0) ∈ M := hpt ▸ q.2.1
  simpa [Pi.add_def] using hmem

/-- The part of a family of surfaces between two times is compact. -/
theorem isCompact_timePart
    (hM : IsFamily 2 (univ : Set ((Fin 1 → ℝ) × ExtSimplex 0)) M) (a b : ℝ) :
    IsCompact {y : (Fin r → ℝ) × (Fin 1 → ℝ) |
      (y.1, y.2, ExtSimplex.vertex 0) ∈ M ∧ y.2 0 ∈ Icc a b} := by
  let Z : Set ((Fin 1 → ℝ) × ExtSimplex 0) :=
    (fun u : ℝ => ((fun _ => u), ExtSimplex.vertex 0)) '' Icc a b
  have hZ : IsCompact Z := isCompact_Icc.image (by fun_prop)
  convert (hM.isCompact_inter Z (subset_univ _) hZ).image
    (f := fun x : Total r 1 0 => (x.1, x.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) using 1
  ext y
  constructor
  · rintro ⟨hy, hyI⟩
    exact ⟨(y.1, y.2, ExtSimplex.vertex 0), ⟨hy, y.2 0, hyI, Prod.ext (funext fun i => by
      rw [Subsingleton.elim i 0]) rfl⟩, rfl⟩
  · rintro ⟨x, ⟨hx, u, hu, he⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show (x.1, x.2.1, ExtSimplex.vertex 0) ∈ M
      rwa [← ExtSimplex.eq_vertex_zero x.2.2]
    · show x.2.1 0 ∈ Icc a b
      rw [← congrFun (congrArg Prod.fst he) 0]
      exact hu

/-- A bordism is the part of its long family between the times of its ends. -/
theorem mem_graph_iff_mem_longGraph (W : Bordism A B)
    (z : GraphInf ComplexModel ComplexFibre 1 0) :
    z ∈ W.graph ↔ z ∈ longGraph (CobHom.bordism W : A ⟶ B) ∧
      graphTime z ∈ Icc (A.time (ExtSimplex.vertex 0)) (B.time (ExtSimplex.vertex 0)) := by
  have hs : ∀ s : ExtSimplex 0, s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero
  constructor
  · intro h
    refine ⟨Or.inl (Or.inr h), ?_⟩
    have h1 := W.time_le_graphTime z h
    have h2 := W.graphTime_le_time z h
    rw [hs (graphParam z)] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h, h1, h2⟩
    refine (mem_longGraph_bordism W ?_ ?_).1 h <;> rwa [hs (graphParam z)]

/-- The slices of a graph lying over the part of a family between two times are the image of
that part. -/
theorem slice_eq_range_timePart {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}
    {G : Set (GraphInf ComplexModel ComplexFibre 1 0)} {a b : ℝ}
    (hgraph : ∀ z, z ∈ G ↔ z ∈ bundleGraph f ∧ graphTime z ∈ Icc a b) (s : ExtSimplex 0) :
    slice G s = range fun x : {y : (Fin r → ℝ) × (Fin 1 → ℝ) |
      (y.1, y.2, ExtSimplex.vertex 0) ∈ M ∧ y.2 0 ∈ Icc a b} =>
        toInfinity ((x.1.1, x.1.2 0) : (Fin r → ℝ) × ℝ) := by
  rw [ExtSimplex.eq_vertex_zero s]
  ext p
  rw [mem_slice_iff]
  constructor
  · rintro ⟨z, hz, h1, h2, h3⟩
    obtain ⟨⟨q, rfl⟩, hI⟩ := (hgraph z).1 hz
    refine ⟨⟨(q.1.1.1, q.1.1.2.1), ?_, hI⟩, Prod.ext h1 h2⟩
    show (q.1.1.1, q.1.1.2.1, ExtSimplex.vertex 0) ∈ M
    rw [← ExtSimplex.eq_vertex_zero q.1.1.2.2]
    exact q.2.1
  · rintro ⟨x, rfl⟩
    exact ⟨((Total.toInf ((x.1.1, x.1.2, ExtSimplex.vertex 0) : Total r 1 0),
          (extendZero r 0, (0 : Fin 1 → ℝ))),
        f ⟨((x.1.1, x.1.2, ExtSimplex.vertex 0), 0), x.2.1, Submodule.zero_mem _⟩),
      (hgraph _).2
        ⟨⟨⟨((x.1.1, x.1.2, ExtSimplex.vertex 0), 0), x.2.1, Submodule.zero_mem _⟩, rfl⟩, x.2.2⟩,
      rfl, rfl, ExtSimplex.eq_vertex_zero _⟩

/-- An immersion into a family with a bundle map is oriented by the complex lines. -/
theorem exists_orientation_of_bundleMap
    {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}
    (hf : IsBundleMap ComplexModel M f) {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {J : S → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hJ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ J)
    (hJM : ∀ x, ((J x).1, (J x).2, ExtSimplex.vertex 0) ∈ M)
    (hJd : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J x)) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) S, ∀ x, ∃ P : TangentSpace (𝓡∂ 2) x →ₗ[ℝ] ℕ → ℝ,
      Injective P ∧
      (∀ u, ∃ v, ∀ k, P v (2 * k) = -P u (2 * k + 1) ∧ P v (2 * k + 1) = P u (2 * k)) ∧
      (∀ u, ∃ hu : mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J x u ∈
          verticalSpace M ((J x).1, (J x).2, ExtSimplex.vertex 0),
        ⇑(TangentialFibre.vec (f ⟨(_, _), hJM x, hu⟩).snd) = P u) ∧
      ∀ b : Basis (Fin planeRank) ℝ (TangentSpace (𝓡∂ 2) x),
        (∃ k, 0 < pairForm P planeRank k b) → b.orientation = o.toFun x := by
  obtain ⟨hfc, hfL⟩ := hf
  let pt : S → M := fun x => ⟨((J x).1, (J x).2, ExtSimplex.vertex 0), hJM x⟩
  let D : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) := fun x =>
    mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J x
  have hDinj : ∀ x, Injective (D x) := hJd
  have hDv : ∀ x u, D x u ∈ verticalSpace M (pt x).1 := fun x u =>
    mfderiv_mem_verticalSpace hJM ((hJ x).mdifferentiableAt (by simp)) u
  choose bas L hL using hfL
  let P : ∀ x : S, TangentSpace (𝓡∂ 2) x →ₗ[ℝ] ℕ → ℝ := fun x =>
    TangentialFibre.coords (bas (pt x)) ∘ₗ (L (pt x)).toLinearMap ∘ₗ
      (D x).toLinearMap.codRestrict _ (hDv x)
  have hPeq : ∀ x u, ⇑(TangentialFibre.vec
      (f ⟨((pt x).1, D x u), (pt x).2, hDv x u⟩).snd) = P x u := fun x u => by
    rw [hL (pt x) ⟨D x u, hDv x u⟩]
    rfl
  have hP : ∀ x, Injective (P x) := fun x u v h => by
    have h' := (L (pt x)).injective
      (TangentialFibre.vec_injective (DFunLike.coe_injective h))
    exact hDinj x (congrArg Subtype.val h')
  have hrot : ∀ x u, ∃ v, ∀ k,
      P x v (2 * k) = -P x u (2 * k + 1) ∧ P x v (2 * k + 1) = P x u (2 * k) := by
    intro x u
    let T : TangentSpace (𝓡∂ 2) x →ₗ[ℝ] ComplexFibre (bas (pt x)) :=
      (L (pt x)).toLinearMap ∘ₗ (D x).toLinearMap.codRestrict _ (hDv x)
    have hT : Injective T := fun u v h =>
      hDinj x (congrArg Subtype.val ((L (pt x)).injective h))
    have hTfd : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) x) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
    have hTs : Surjective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_euclideanSpace_fin.trans (TangentialFibre.finrank_eq _).symm)).1 hT
    let w := TangentialFibre.vec (T u)
    obtain ⟨v, hv⟩ := hTs ⟨complexJ w, (bas (pt x)).2 w (TangentialFibre.vec_mem (T u))⟩
    have hPv : P x v = ⇑(complexJ w) :=
      congrArg (fun q => ⇑(TangentialFibre.vec q)) hv
    have hPu : P x u = ⇑w := rfl
    refine ⟨v, fun k => ?_⟩
    rw [hPv, hPu, complexJ_apply, complexJ_apply]
    simp [pairSign, pairIndex]
  have hcont : ∀ (x₀ : S) (u : EuclideanSpace ℝ (Fin 2)) (m : ℕ),
      ContinuousAt (fun x => P x (tangentCoordChange (𝓡∂ 2) x₀ x x u) m) x₀ := by
    intro x₀ u m
    have h1 : ContinuousAt (fun x => D x (tangentCoordChange (𝓡∂ 2) x₀ x x u)) x₀ :=
      ((ContinuousLinearMap.apply ℝ _ u).continuous.continuousAt.comp
        (Manifold.continuousAt_mvfderiv_comp_tangentCoordChange
          ((hJ x₀).of_le (by simp))) : _)
    have h2 : ContinuousAt (fun x =>
        (⟨((pt x).1, D x (tangentCoordChange (𝓡∂ 2) x₀ x x u)), (pt x).2, hDv x _⟩ :
          verticalBundle M)) x₀ :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.2
        (((continuous_fst.comp hJ.continuous).prodMk
          ((continuous_snd.comp hJ.continuous).prodMk
            continuous_const)).continuousAt.prodMk h1)
    have h3 := (continuous_apply m).continuousAt.comp
      (((TangentialFibre.continuous_vec complexTheta).comp hfc).continuousAt.comp h2)
    exact h3.congr (Eventually.of_forall fun x => congrFun (hPeq x _) m)
  obtain ⟨o, ho⟩ := exists_orientation_of_complexLines P hP hrot hcont
  exact ⟨o, fun x => ⟨P x, hP x, hrot x, fun u => ⟨hDv x u, hPeq x u⟩, ho x⟩⟩

/-- **The surface under a bordism.** -/
theorem exists_marking (W : Bordism A B) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking A B S)
      (o : Manifold.Orientation (𝓡∂ 2) S),
      K.base = W ∧ IsStructureOriented W.graph K.emb o := by
  set s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  set a := A.time s₀
  set b := B.time s₀
  obtain ⟨r, M, f, hM, hf, hG⟩ :=
    (isStructuredFamily_longGraph (CobHom.bordism W : A ⟶ B)).exists_isFamily_zero
  let N : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) := {y | (y.1, y.2, s₀) ∈ M}
  let H : (Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let K : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) := {y | y ∈ N ∧ H y ∈ Icc a b}
  have hs : ∀ s : ExtSimplex 0, s = s₀ := ExtSimplex.eq_vertex_zero
  -- the ends
  obtain ⟨εa, -, hεa, hA⟩ := exists_collar_longGraph_left (CobHom.bordism W : A ⟶ B)
  obtain ⟨εb, -, hεb, hB⟩ := exists_collar_longGraph_right (CobHom.bordism W : A ⟶ B)
  have hv : ∀ y ∈ K, H y = a ∨ H y = b → ∃ v ∈ tangentSpace N y, H v = 1 := by
    intro y hy hab
    refine ⟨(0, fun _ => 1), ?_, rfl⟩
    rcases hab with he | he
    · refine timeVector_mem_tangentSpace (f := f) A.translate_mem hy.1 (hεa s₀) fun z hz => ?_
      rw [hG]
      refine hA z ?_
      rw [hs (graphParam z)]
      linarith [(abs_lt.1 hz).2, show y.2 0 = a from he]
    · refine timeVector_mem_tangentSpace (f := f) B.translate_mem hy.1 (hεb s₀) fun z hz => ?_
      rw [hG]
      refine hB z ?_
      rw [hs (graphParam z)]
      linarith [(abs_lt.1 hz).1, show y.2 0 = b from he]
  have hc : ∀ x : K, ∃ C : Manifold.DomainChart (𝓡∂ 2) K, (x : _ × _) ∈ C.source ∧
      (0 < C.coord x 0 ↔ H x ∈ Ioo a b) :=
    exists_domainChart_slab (m := 1) (W.time_lt s₀) (fun _ => Iff.rfl)
      (fun y hy => exists_localEquation hM hy.1) hv
  let hch := fun x : K => (hc x).imp fun _ h => h.1
  let _ : ChartedSpace (EuclideanHalfSpace 2) K := Manifold.DomainChart.chartedSpace hch
  have _ : IsManifold (𝓡∂ 2) ∞ K := Manifold.DomainChart.isManifold hch
  have hKc : IsCompact K := isCompact_timePart hM a b
  have _ : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let Lr : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin r → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod H
  have hval := Manifold.DomainChart.contMDiff_val hch
  have hLinj : Injective Lr := fun u v h => Prod.ext (Prod.ext_iff.1 h).1
    (funext fun i => by rw [Subsingleton.elim i 0]; exact (Prod.ext_iff.1 h).2)
  let D : ∀ x : K, TangentSpace (𝓡∂ 2) x →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) := fun x =>
    mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) (Subtype.val : K → _) x
  have hDinj : ∀ x, Injective (D x) := Manifold.DomainChart.injective_mfderiv_val hch
  have hde : ∀ (x : K) (u : TangentSpace (𝓡∂ 2) x),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × ℝ) (fun x : K => Lr x) x u = Lr (D x u) := fun x u => by
    have h := (Lr.hasMFDerivAt (x := (x : _ × _))).comp x
      ((hval x).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun h.mfderiv u
  have hbd := boundary_eq_of_slabChart (fun y hy => hy.2) hc
  let e : ReferenceEmbedding K :=
    { dim := r
      toFun := fun x => Lr x
      lower := a
      upper := b
      contMDiff := Lr.contMDiff.comp hval
      injective := hLinj.comp Subtype.val_injective
      immersion := fun x u v h => hDinj x (hLinj ((hde x u).symm.trans (h.trans (hde x v))))
      mem_Ioo := fun x hx => by
        rw [hbd] at hx
        simp only [mem_ofPred_eq, not_or] at hx
        exact ⟨x.2.2.1.lt_of_ne (Ne.symm hx.1), x.2.2.2.lt_of_ne hx.2⟩ }
  have hgraph : ∀ z : GraphInf ComplexModel ComplexFibre 1 0,
      z ∈ W.graph ↔ z ∈ bundleGraph f ∧ graphTime z ∈ Icc a b := fun z => by
    rw [hG]
    exact mem_graph_iff_mem_longGraph W z
  have hslice : ∀ s, slice W.graph s = range fun x : K => toInfinity (e.toFun x) :=
    slice_eq_range_timePart hgraph
  let Kmark : Marking A B K :=
    { base := W
      emb := e
      lower_eq := rfl
      upper_eq := rfl
      boundary_time := fun x hx => by rw [hbd] at hx; exact hx
      slice_base := hslice }
  -- the orientation
  obtain ⟨o, ho⟩ := exists_orientation_of_bundleMap hf hval (fun x => x.2.1) hDinj
  refine ⟨K, _, _, inferInstance, inferInstance, inferInstance, Kmark, o, rfl, fun x => ?_⟩
  obtain ⟨P, hP, hrot, hPf, hPo⟩ := ho x
  refine ⟨P, hP, hrot, fun u => ?_, hPo⟩
  obtain ⟨hu, hPu⟩ := hPf u
  refine ⟨_, (hgraph _).2 ⟨⟨⟨((x.1.1, x.1.2, s₀), D x u), x.2.1, hu⟩, ?_⟩, x.2.2⟩, hPu⟩
  have hone : ∀ v : Fin 1 → ℝ, (fun _ => v 0) = v := fun v =>
    funext fun i => by rw [Subsingleton.elim i 0]
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · exact Prod.ext rfl (Prod.ext (hone x.1.2).symm rfl)
  · show _ = (extendZero r _, fun _ => _)
    rw [show mfderiv (𝓡∂ 2) 𝓘(ℝ, (Fin r → ℝ) × ℝ) e.toFun x u = Lr (D x u) from hde x u]
    exact Prod.ext rfl (hone _).symm

/-- A bordism with positive boundary and connected outgoing end has connected slices. -/
theorem isPreconnected_slice {W : Bordism A B} (hW : IsPositiveBordism W) (s : ExtSimplex 0)
    (hB : IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) :
    IsPreconnected (slice W.graph s) := by
  obtain ⟨ε, -, hε, hcol⟩ := W.collar_right
  have htop : slice W.graph s ∩ {p | p.2 = B.time s} =
      slice B.cylinder s ∩ {p | p.2 = B.time s} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_slice_iff]
    refine ⟨fun ⟨⟨z, hz, h1, h2, h3⟩, h⟩ => ⟨⟨z, ?_, h1, h2, h3⟩, h⟩,
      fun ⟨⟨z, hz, h1, h2, h3⟩, h⟩ => ⟨⟨z, ?_, h1, h2, h3⟩, h⟩⟩
    · exact (hcol z (by rw [h3, h2, h]) (by rw [h3, h2, h]; linarith [hε s])).1 hz
    · exact (hcol z (by rw [h3, h2, h]) (by rw [h3, h2, h]; linarith [hε s])).2 hz
  rw [← htop] at hB
  obtain ⟨z₀, hz₀⟩ := hB.nonempty
  refine isPreconnected_of_forall z₀ fun y hy => ?_
  have ha : ∀ p ∈ slice W.graph s, A.time s ≤ p.2 := by
    intro p hp
    obtain ⟨z, hz, -, h2, h3⟩ := mem_slice_iff.1 hp
    exact h2 ▸ h3 ▸ W.time_le_graphTime z hz
  have hbtop : ∀ p ∈ slice W.graph s, B.time s ≤ p.2 → p.2 = B.time s := by
    intro p hp hpb
    obtain ⟨z, hz, -, h2, h3⟩ := mem_slice_iff.1 hp
    exact le_antisymm (h2 ▸ h3 ▸ W.graphTime_le_time z hz) hpb
  obtain ⟨z, hz, hbz⟩ := hW s y hy (ha y hy)
  have hzW := (connectedComponentIn_subset _ _ hz).1
  exact ⟨connectedComponentIn (slice W.graph s ∩ {x | A.time s ≤ x.2}) y ∪
      slice W.graph s ∩ {p | p.2 = B.time s},
    union_subset ((connectedComponentIn_subset _ _).trans inter_subset_left) inter_subset_left,
    Or.inr hz₀, Or.inl (mem_connectedComponentIn ⟨hy, ha y hy⟩),
    IsPreconnected.union z hz ⟨hzW, hbtop z hzW hbz⟩ isPreconnected_connectedComponentIn
      hB.isPreconnected⟩

/-- The surface of a member with positive boundary and connected outgoing end is connected. -/
theorem preconnectedSpace_of_marking {S : Type} [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (K : Marking A B S) (hW : IsPositiveBordism K.base)
    (hB : ∀ s, IsConnected (slice B.cylinder s ∩ {p | p.2 = B.time s})) :
    PreconnectedSpace S := by
  have hc : Continuous fun p : S => toInfinity (K.emb.toFun p) :=
    continuous_toInfinity.comp K.emb.contMDiff.continuous
  have hemb := hc.isClosedEmbedding (toInfinity_injective.comp K.emb.injective)
  refine ⟨hemb.isInducing.isPreconnected_image.1 ?_⟩
  rw [image_univ, ← K.slice_base (ExtSimplex.vertex 0)]
  exact isPreconnected_slice hW _ (hB _)

end StableMappingClass.HomSpaces
