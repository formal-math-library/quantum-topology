/-
Every loose web can be moved to a web whose half-edges leave in different directions.
-/
import Canon.Lemmas.Skein.SLnWeb.Separation
import Canon.Lemmas.Skein.SLnWeb.VertexPassage

/-!
# From loose webs to webs

In a loose web the half-edges at a vertex may leave in the same direction, as on the page.  Here
they are moved apart, near the vertices and through loose webs.

## Main results

* `Skein.IsLooseWebParam.exists_vertexSeparation`: the motion near one vertex.
* `Skein.IsLooseWebParam.exists_isWebParam`: every loose web can be moved to a web of the library.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [IsManifold I ∞ S] in
/-- The velocity of a path counted from one of its ends. -/
theorem curveVelocity_comp_fromEnd {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : ContMDiffOn 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (F t).proj) (Icc 0 1)) (b : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (fun t => F (fromEnd b t)) (Icc 0 1) t : E × ℝ) =
      fromEndSign b • curveVelocity F (Icc 0 1) (fromEnd b t) := by
  have hI : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one) t ht
  have h1 := ((hF _ (fromEnd_mem b ht)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fromEnd b) (Icc 0 1) t
      (ContinuousLinearMap.toSpanSingleton ℝ (fromEndSign b)) :=
    (hasDerivAt_fromEnd b t).hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h3 := (h1.comp t h2 fun t ht => fromEnd_mem b ht).mfderivWithin hI
  show (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ((fun t => (F t).proj) ∘ fromEnd b) (Icc 0 1) t
    (1 : ℝ) : E × ℝ) = _
  rw [h3]
  have h4 : ∀ A : ℝ →L[ℝ] E × ℝ, A ((1 : ℝ) • fromEndSign b) = fromEndSign b • A 1 := fun A => by
    rw [← map_smul, smul_eq_mul, smul_eq_mul, one_mul, mul_one]
  exact h4 _

/-- A framed path counted from one of its ends is a framed path. -/
theorem IsFramedCurve.comp_fromEnd {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hF : IsFramedCurve F (Icc 0 1)) (b : Bool) :
    IsFramedCurve (fun t => F (fromEnd b t)) (Icc 0 1) := by
  have hmaps : MapsTo (fromEnd b) (Icc 0 1) (Icc 0 1) := fun t ht => fromEnd_mem b ht
  refine ⟨hF.1.comp (contDiff_fromEnd b).contMDiff.contMDiffOn hmaps,
    hF.2.1.comp (continuous_fromEnd b).continuousOn hmaps, fun t ht => ?_⟩
  refine LinearIndependent.pair_iff.2 fun a r h => ?_
  have h1 : a • (fromEndSign b • curveVelocity F (Icc 0 1) (fromEnd b t)) +
      r • (F (fromEnd b t)).2 = 0 := by
    rw [← curveVelocity_comp_fromEnd hF.1 b ht]
    exact h
  rw [smul_smul] at h1
  obtain ⟨h2, h3⟩ := LinearIndependent.pair_iff.1 (hF.2.2 _ (hmaps ht)) _ _ h1
  exact ⟨(mul_eq_zero.1 h2).resolve_right (fromEndSign_ne_zero b), h3⟩

omit [IsManifold I ∞ S] in
/-- The velocity of a path read in a chart. -/
theorem hasDerivWithinAt_chart {q : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {t : ℝ}
    (hq : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (q t).proj) s t)
    {κ : S × ℝ → ℂ × ℝ}
    (hκ : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q t).proj) :
    HasDerivWithinAt (fun t => κ (q t).proj)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q t).proj (curveVelocity q s t)) s t := by
  let A : (E × ℝ) →L[ℝ] ℂ × ℝ := mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q t).proj
  let B : ℝ →L[ℝ] E × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (q t).proj) s t
  have h : HasFDerivWithinAt (fun t => κ (q t).proj) (A.comp B) s t :=
    (hκ.hasMFDerivAt.comp_hasMFDerivWithinAt t hq.hasMFDerivWithinAt).hasFDerivWithinAt
  exact h.hasDerivWithinAt

/-- The framing of a path, read in a chart, depends continuously on the time. -/
theorem continuousOn_framing_chart {κ : OpenPartialHomeomorph (S × ℝ) (ℂ × ℝ)}
    (hκ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ κ κ.source)
    {q : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} (hq : ContinuousOn q s)
    (hqs : ∀ t ∈ s, (q t).proj ∈ κ.source) :
    ContinuousOn
      (fun t => (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q t).proj (q t).2 : ℂ × ℝ)) s := by
  have h1 : ContinuousOn (fun t => tangentMapWithin (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ κ.source (q t))
      s := (hκ.continuousOn_tangentMapWithin (by simp) κ.open_source.uniqueMDiffOn).comp hq hqs
  have h2 : Continuous fun v : TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) => (v.2 : ℂ × ℝ) :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℝ)).continuous
  refine (h2.comp_continuousOn h1).congr fun t ht => ?_
  show _ = (mfderivWithin (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ κ.source (q t).proj (q t).2 : ℂ × ℝ)
  rw [mfderivWithin_of_isOpen κ.open_source (hqs t ht)]

/-- The velocity and the framing of a framed path are independent in a chart. -/
theorem IsFramedCurve.linearIndependent_chart {q : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {s : Set ℝ} (hq : IsFramedCurve q s) {t : ℝ} (ht : t ∈ s) {κ : S × ℝ → ℂ × ℝ}
    (hκ : Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q t).proj)) :
    LinearIndependent ℝ
      ![(mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q t).proj (curveVelocity q s t) : ℂ × ℝ),
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q t).proj (q t).2 : ℂ × ℝ)] := by
  refine LinearIndependent.pair_iff.2 fun a b hab =>
    LinearIndependent.pair_iff.1 (hq.2.2 t ht) a b (hκ ?_)
  rw [map_zero, map_add, map_smul, map_smul]
  exact hab

omit [IsManifold I ∞ S] in
/-- The velocity of a path depends on its germ. -/
theorem curveVelocity_eq_of_eventuallyEq
    {F G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s s' : Set ℝ} {t : ℝ}
    (h : F =ᶠ[𝓝[s] t] G) (ht : F t = G t) (hs : s =ᶠ[𝓝 t] s') :
    (curveVelocity F s t : E × ℝ) = curveVelocity G s' t := by
  have h1 : (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (F t).proj) s t : ℝ →L[ℝ] E × ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (G t).proj) s t :=
    Filter.EventuallyEq.mfderivWithin_eq (h.mono fun t ht => congrArg _ ht) (congrArg _ ht)
  have h2 : (mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (G t).proj) s t : ℝ →L[ℝ] E × ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun t => (G t).proj) s' t :=
    mfderivWithin_congr_set hs
  exact congrArg (fun L : ℝ →L[ℝ] E × ℝ => L 1) (h1.trans h2)

omit [IsManifold I ∞ S] in
/-- Independence of the velocity and the framing depends on the germ of a path. -/
theorem linearIndependent_congr {F G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s s' : Set ℝ}
    {t : ℝ} (h : F =ᶠ[𝓝[s] t] G) (ht : F t = G t) (hs : s =ᶠ[𝓝 t] s')
    (hG : LinearIndependent ℝ ![curveVelocity G s' t, (G t).2]) :
    LinearIndependent ℝ ![curveVelocity F s t, (F t).2] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 hG a b ?_
  have h1 : a • (curveVelocity F s t : E × ℝ) + b • ((F t).2 : E × ℝ) = 0 := hab
  have h2 : ((F t).2 : E × ℝ) = (G t).2 := by rw [ht]
  rw [curveVelocity_eq_of_eventuallyEq h ht hs, h2] at h1
  exact h1

/-- The velocity of a path at its start, read in the model space. -/
def startVelocity (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : E × ℝ :=
  curveVelocity F (Icc 0 1) 0

/-- **Separating the half-edges at a vertex.**  In any neighbourhood `U` of a vertex `p` of a loose
web the half-edges can be moved so that in the end they leave in different directions, seen along
the framing. The half-edge `x` is run through from its end by `K x u`, at the stage `u` of the
motion. -/
theorem IsLooseWebParam.exists_vertexSeparation [T2Space S] (hE : Module.finrank ℝ E = 2)
    (h : IsLooseWebParam n c e) {p : S × ℝ} (hp : p.1 ∈ I.interior S) {x₀ : Fin nE × Bool}
    (hx₀ : (endFrame e x₀).proj = p) {U : Set (S × ℝ)} (hU : U ∈ 𝓝 p) :
    ∃ (B : Set (S × ℝ))
      (K : Fin nE × Bool → ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (ε : ℝ),
      B ⊆ U ∧ 0 < ε ∧ ε < 1 / 2 ∧ (∀ i t, (c i t).proj ∉ B) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ B →
        ∃ b, (endFrame e (j, b)).proj = p ∧ fromEnd b t < 1 / 2) ∧
      ∀ x, (endFrame e x).proj = p →
        (ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ => (K x q.1 q.2).proj)
            (univ ×ˢ Icc 0 1) ∧
          ContinuousOn (fun q : ℝ × ℝ => K x q.1 q.2) (univ ×ˢ Icc 0 1)) ∧
        (∀ t, K x 0 t = e x.1 (fromEnd x.2 t)) ∧
        (∀ u t, ε ≤ t → K x u t = e x.1 (fromEnd x.2 t)) ∧
        (∀ u, K x u 0 = endFrame e x) ∧ (∀ u, ∀ t ∈ Icc 0 ε, (K x u t).proj ∈ B) ∧
        (∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
          LinearIndependent ℝ ![curveVelocity (K x u) (Icc 0 1) t, (K x u t).2]) ∧
        (∀ y, (endFrame e y).proj = p → ∀ u, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
          ∀ t' ∈ Icc (0 : ℝ) (1 / 2), (K x u t).proj = (K y u t').proj →
            (x = y ∧ t = t') ∨ (t = 0 ∧ t' = 0)) ∧
        ∀ y, (endFrame e y).proj = p → y ≠ x → ∀ a r : ℝ, 0 < a →
          startVelocity (K y 1) ≠ a • startVelocity (K x 1) + r • endFraming e x := by
  classical
  have hend : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hvert : ∀ y, (endFrame e y).proj = p → y.2 = x₀.2 ∧ endFrame e y = endFrame e x₀ :=
    fun y hy => (h.2.2.2.2.2.2.2 x₀ (hx₀ ▸ hp)).2 y (hy.trans hx₀.symm)
  set f : E × ℝ := endFraming e x₀ with hfdef
  have hfr : ∀ y, (endFrame e y).proj = p → endFraming e y = f := fun y hy => by
    rw [hfdef]
    unfold endFraming
    rw [(hvert y hy).2]
  have hf : f ≠ 0 := ((h.2.1 x₀.1).1.2.2 _ (hend x₀.2)).ne_zero 1
  obtain ⟨κ, D, hpκ, hκ0, hκU, hκt, hκs, hκi, hκD, hκD', hDf⟩ := exists_verticalChart hE hp hf hU
  obtain ⟨δ, hδ, hδ1, hδs⟩ := h.exists_initialSegment (κ.open_source.mem_nhds hpκ)
  obtain ⟨U', hU', hcU', heU'⟩ := h.exists_nhds_vertex x₀ hδ
  have hκp : κ.symm 0 = p := by rw [← hκ0, κ.left_inv hpκ]
  obtain ⟨r, hr, hrU'⟩ : ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball (0 : ℂ × ℝ) r, κ.symm z ∈ U' :=
    Metric.mem_nhds_iff.1 (hκi.contMDiff.continuous.continuousAt (by
      rw [hκp]
      exact hx₀ ▸ hU'))
  let X := {x : Fin nE × Bool // (endFrame e x).proj = p}
  let q : X → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun x t => e x.1.1 (fromEnd x.1.2 t)
  have hq : ∀ x, IsFramedCurve (q x) (Icc 0 1) := fun x => (h.2.1 x.1.1).1.comp_fromEnd x.1.2
  have hq0 : ∀ x, q x 0 = endFrame e x.1 := fun x => by
    show e x.1.1 (fromEnd x.1.2 0) = _
    rw [fromEnd_zero]
    rfl
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  have hqs : ∀ x, ∀ t ∈ Icc 0 δ, (q x t).proj ∈ κ.source := fun x => hδs x.1 x.2
  have hκm : ∀ m ∈ κ.source, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ m := fun m hm =>
    (hκs.contMDiffAt (κ.open_source.mem_nhds hm)).mdifferentiableAt (by simp)
  have hκd : κ.MDifferentiable (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) :=
    ⟨hκs.mdifferentiableOn (by simp), (hκi.contMDiff.mdifferentiable (by simp)).mdifferentiableOn⟩
  let γ : X → ℝ → ℂ × ℝ := fun x t => κ (q x t).proj
  let F : X → ℝ → ℂ × ℝ := fun x t =>
    mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q x t).proj (q x t).2
  have hγ : ∀ x, ContDiffOn ℝ ∞ (γ x) (Icc 0 δ) := fun x =>
    contMDiffOn_iff_contDiffOn.1 (hκs.comp ((hq x).1.mono hsub) (hqs x))
  have hF : ∀ x, ContinuousOn (F x) (Icc 0 δ) := fun x =>
    continuousOn_framing_chart hκs ((hq x).2.1.mono hsub) (hqs x)
  have hγ0 : ∀ x, γ x 0 = 0 := fun x => by
    show κ (q x 0).proj = 0
    rw [hq0, x.2, hκ0]
  have hF0 : ∀ x, F x 0 = (0, 1) := fun x => by
    have h1 : ∀ G : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), G.proj = p → (G.2 : E × ℝ) = f →
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ G.proj G.2 : ℂ × ℝ) = (0, 1) := by
      rintro ⟨m, w⟩ rfl hw
      rw [hκD.mfderiv]
      exact (congrArg D hw).trans hDf
    refine h1 (q x 0) ?_ ?_
    · rw [hq0, x.2]
    · rw [hq0]
      exact hfr x.1 x.2
  have hder : ∀ x, ∀ t ∈ Icc 0 δ, derivWithin (γ x) (Icc 0 δ) t =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q x t).proj (curveVelocity (q x) (Icc 0 1) t) :=
    fun x t ht => ((hasDerivWithinAt_chart
      (((hq x).1 t (hsub ht)).mdifferentiableWithinAt (by simp))
      (hκm _ (hqs x t ht))).mono hsub).derivWithin (uniqueDiffOn_Icc hδ t ht)
  have hlin : ∀ x, ∀ t ∈ Icc 0 δ,
      LinearIndependent ℝ ![derivWithin (γ x) (Icc 0 δ) t, F x t] := fun x t ht => by
    rw [hder x t ht]
    exact (hq x).linearIndependent_chart (hsub ht) (hκd.mfderiv_injective (hqs x t ht))
  have hinj : ∀ x y, ∀ t ∈ Icc 0 δ, ∀ t' ∈ Icc 0 δ, γ x t = γ y t' →
      (x = y ∧ t = t') ∨ (t = 0 ∧ t' = 0) := fun x y t ht t' ht' heq => by
    have h01 : ∀ b, ∀ t ∈ Icc 0 δ, fromEnd b t = 0 ∨ fromEnd b t = 1 → t = 0 := by
      rintro (_ | _) t ht (h' | h') <;> simp only [fromEnd] at h' <;> linarith [ht.2]
    rcases h.2.2.2.2.1 _ _ _ (fromEnd_mem _ (hsub ht)) _ (fromEnd_mem _ (hsub ht'))
      (κ.injOn (hqs x t ht) (hqs y t' ht') heq) with h' | h'
    · have hb : x.1.2 = y.1.2 := (hvert x.1 x.2).1.trans (hvert y.1 y.2).1.symm
      refine .inl ⟨Subtype.ext (Prod.ext h'.1 hb), ?_⟩
      have := h'.2
      rw [hb] at this
      rw [← fromEnd_fromEnd y.1.2 t, this, fromEnd_fromEnd]
    · exact .inr ⟨h01 _ t ht h'.1, h01 _ t' ht' h'.2.1⟩
  obtain ⟨Γ, Φ, ε, hε, hεδ, hΓ, hΦ, hu0, htδ, ht0, hball, hΓΦ, hΓinj, hΓdir⟩ :=
    exists_separation hδ hγ hF hγ0 hF0 hlin hinj hr
  -- the moved half-edges
  let P : X → ℝ → ℝ → TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) := fun x u t => ⟨Γ x u t, Φ x u t⟩
  let G : X → ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun x u t =>
    tangentMap 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) κ.symm (P x u t)
  have hGq : ∀ x u, ∀ t ∈ Icc 0 δ, Γ x u t = γ x t → Φ x u t = F x t → G x u t = q x t :=
    fun x u t ht h1 h2 => by
      have h3 : P x u t = tangentMap (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) κ (q x t) := by
        show (⟨Γ x u t, Φ x u t⟩ : TangentBundle 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ)) = _
        rw [h1, h2]
        rfl
      show tangentMap 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) κ.symm (P x u t) = q x t
      rw [h3, ← tangentMap_comp_at (q x t) (hκi.contMDiff.mdifferentiable (by simp) _)
        (hκm _ (hqs x t ht)), tangentMap_congr (Φ' := id), tangentMap_id]
      · rfl
      · filter_upwards [κ.open_source.mem_nhds (hqs x t ht)] with m hm
        exact κ.left_inv hm
  let K : Fin nE × Bool → ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun x u t =>
    if hx : (endFrame e x).proj = p ∧ t ∈ Icc 0 ε then G ⟨x, hx.1⟩ u t else e x.1 (fromEnd x.2 t)
  have hK1 : ∀ x (hx : (endFrame e x).proj = p) u t, 0 ≤ t → t ≤ δ → K x u t = G ⟨x, hx⟩ u t :=
    fun x hx u t ht0 ht => by
      by_cases htε : t ≤ ε
      · exact dif_pos ⟨hx, ht0, htε⟩
      · rw [hGq ⟨x, hx⟩ u t ⟨ht0, ht⟩ (htδ ⟨x, hx⟩ u t ⟨(not_le.1 htε).le, ht⟩).1
          (htδ ⟨x, hx⟩ u t ⟨(not_le.1 htε).le, ht⟩).2]
        exact dif_neg fun h' => htε h'.2.2
  have hK2 : ∀ x u t, ε ≤ t → K x u t = e x.1 (fromEnd x.2 t) := fun x u t ht => by
    by_cases hx : (endFrame e x).proj = p ∧ t ∈ Icc 0 ε
    · have h1 : t ∈ Icc ε δ := ⟨ht, hx.2.2.trans hεδ.le⟩
      rw [hK1 x hx.1 u t hx.2.1 h1.2, hGq ⟨x, hx.1⟩ u t ⟨hx.2.1, h1.2⟩ (htδ ⟨x, hx.1⟩ u t h1).1
        (htδ ⟨x, hx.1⟩ u t h1).2]
    · exact dif_neg hx
  have hloc : ∀ p ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, (p.2 < δ ∧
      (univ : Set ℝ) ×ˢ Icc 0 δ ∈ 𝓝[univ ×ˢ Icc 0 1] p) ∨ ∀ᶠ p' in 𝓝 p, ε ≤ p'.2 := fun p hp => by
    rcases lt_or_ge p.2 δ with h1 | h1
    · refine .inl ⟨h1, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((continuous_snd.tendsto p).eventually (gt_mem_nhds h1))] with p' h2 h3
      exact ⟨mem_univ _, h2.2.1, h3.le⟩
    · exact .inr (((continuous_snd.tendsto p).eventually (lt_mem_nhds (hεδ.trans_le h1))).mono
        fun p' h2 => h2.le)
  have hGvel : ∀ x u, ∀ t ∈ Icc 0 δ, (curveVelocity (G x u) (Icc 0 δ) t : E × ℝ) =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) κ.symm (Γ x u t) (derivWithin (Γ x u) (Icc 0 δ) t) :=
    fun x u t ht => by
      have h1 : ContDiffOn ℝ ∞ (Γ x u) (Icc 0 δ) := (hΓ x).comp
        ((contDiff_const.prodMk contDiff_id).contDiffOn :
          ContDiffOn ℝ ∞ (fun t => (u, t)) (Icc 0 δ))
        fun t ht => ⟨mem_univ _, ht⟩
      refine (curveVelocity_tangentMap (F := P x u) (hκi.contMDiff.mdifferentiable (by simp) _)
        ((h1.differentiableOn (by simp) t ht).mdifferentiableWithinAt)
        (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc hδ) t ht)).trans ?_
      show mfderiv 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) κ.symm (Γ x u t)
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ) (Γ x u) (Icc 0 δ) t (1 : ℝ)) = _
      rw [mfderivWithin_eq_fderivWithin]
      rfl
  have hGlin : ∀ x u, ∀ t ∈ Icc 0 δ,
      LinearIndependent ℝ ![curveVelocity (G x u) (Icc 0 δ) t, (G x u t).2] := fun x u t ht => by
    let A : (ℂ × ℝ) →L[ℝ] E × ℝ :=
      mfderiv 𝓘(ℝ, ℂ × ℝ) (I.prod 𝓘(ℝ, ℝ)) κ.symm (Γ x u t)
    have hA : Function.Injective A :=
      hκd.symm.mfderiv_injective (show Γ x u t ∈ κ.target from hκt ▸ mem_univ _)
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (hΓΦ x u t ht) a b (hA ?_)
    rw [map_zero, map_add, map_smul, map_smul]
    have h1 : a • (curveVelocity (G x u) (Icc 0 δ) t : E × ℝ) + b • ((G x u t).2 : E × ℝ) = 0 := hab
    rw [hGvel x u t ht] at h1
    exact h1
  have hKvel : ∀ x (hx : (endFrame e x).proj = p) u t, 0 ≤ t → t < δ →
      K x u =ᶠ[𝓝[Icc 0 1] t] G ⟨x, hx⟩ u ∧ Icc (0 : ℝ) 1 =ᶠ[𝓝 t] Icc 0 δ :=
    fun x hx u t ht0 ht => by
      have hδ' : δ < 1 := hδ1.trans (by norm_num)
      have h1 := gt_mem_nhds ht
      constructor
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1] with t' h2 h3
        exact hK1 x hx u t' h2.1 h3.le
      · filter_upwards [h1] with t' h2
        exact propext ⟨fun h => ⟨h.1, h2.le⟩, fun h => ⟨h.1, (h2.trans hδ').le⟩⟩
  have hfar : ∀ x, (endFrame e x).proj = p → ∀ y, (endFrame e y).proj = p → ∀ u t t', δ < t →
      t ≤ 1 / 2 → t' ∈ Icc (0 : ℝ) (1 / 2) → (K x u t).proj = (K y u t').proj → x = y ∧ t = t' :=
    fun x hx y hy u t t' ht ht1 ht' heq => by
      have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨hδ.le.trans ht.le, ht1.trans (by norm_num)⟩
      have ht01' : t' ∈ Icc (0 : ℝ) 1 := ⟨ht'.1, ht'.2.trans (by norm_num)⟩
      rw [hK2 x u t (hεδ.trans ht).le] at heq
      rcases le_total t' ε with h1 | h1
      · rw [hK1 y hy u t' ht'.1 (h1.trans hεδ.le)] at heq
        have h2 : (e x.1 (fromEnd x.2 t)).proj ∈ U' :=
          heq ▸ hrU' _ (hball ⟨y, hy⟩ u t' ⟨ht'.1, h1⟩)
        obtain ⟨b, hb, hlt⟩ := heU' x.1 _ (fromEnd_mem _ ht01) h2
        have hbx : b = x.2 := (hvert (x.1, b) (hb.trans hx₀)).1.trans (hvert x hx).1.symm
        rw [hbx, fromEnd_fromEnd] at hlt
        exact absurd hlt ht.not_gt
      · rw [hK2 y u t' h1] at heq
        have hxy : x.2 = y.2 := (hvert x hx).1.trans (hvert y hy).1.symm
        rcases h.2.2.2.2.1 _ _ _ (fromEnd_mem _ ht01) _ (fromEnd_mem _ ht01') heq with h' | h'
        · refine ⟨Prod.ext h'.1 hxy, ?_⟩
          have := h'.2
          rw [hxy] at this
          rw [← fromEnd_fromEnd y.2 t, this, fromEnd_fromEnd]
        · exfalso
          obtain h' := h'.1
          rcases x with ⟨j, _ | _⟩ <;> simp only [fromEnd] at h' <;>
            rcases h' with h' | h' <;> linarith
  refine ⟨κ.symm '' Metric.ball 0 r, K, ε, ?_, hε, hεδ.trans hδ1, fun i t hm => ?_,
    fun j t ht hm => ?_, fun x hx => ⟨⟨?_, ?_⟩, fun t => ?_, fun u t ht => hK2 x u t ht,
      fun u => ?_, fun u t ht => ?_, fun u t ht => ?_, fun y hy u t ht t' ht' heq => ?_,
      fun y hy hyx a r' ha heq => ?_⟩⟩
  · rintro _ ⟨z, -, rfl⟩
    exact hκU (κ.map_target (hκt ▸ mem_univ z))
  · obtain ⟨z, hz, heq⟩ := hm
    exact hcU' i t (heq ▸ hrU' z hz)
  · obtain ⟨z, hz, heq⟩ := hm
    obtain ⟨b, hb, hlt⟩ := heU' j t ht (heq ▸ hrU' z hz)
    exact ⟨b, hb.trans hx₀, hlt.trans hδ1⟩
  · intro p' hp'
    rcases hloc p' hp' with ⟨h1, h2⟩ | h1
    · have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × ℝ => κ.symm (Γ ⟨x, hx⟩ p.1 p.2)) (univ ×ˢ Icc 0 δ) :=
        hκi.contMDiff.comp_contMDiffOn (hΓ ⟨x, hx⟩).contMDiffOn
      refine ((h3 p' ⟨mem_univ _, hp'.2.1, h1.le⟩).mono_of_mem_nhdsWithin h2).congr_of_eventuallyEq
        ?_ (congrArg _ (hK1 x hx p'.1 p'.2 hp'.2.1 h1.le))
      filter_upwards [h2] with p'' hp''
      exact congrArg _ (hK1 x hx p''.1 p''.2 hp''.2.1 hp''.2.2)
    · refine (((hq ⟨x, hx⟩).1.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2) p'
        hp').congr_of_eventuallyEq (nhdsWithin_le_nhds (h1.mono fun p'' hp'' => ?_)) ?_
      · exact congrArg _ (hK2 x p''.1 p''.2 hp'')
      · exact congrArg _ (hK2 x p'.1 p'.2 h1.self_of_nhds)
  · have h3 : ContinuousOn (fun p : ℝ × ℝ => G ⟨x, hx⟩ p.1 p.2) (univ ×ˢ Icc 0 δ) :=
      (hκi.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ × ℝ)).symm.continuous.comp_continuousOn
          ((hΓ ⟨x, hx⟩).continuousOn.prodMk (hΦ ⟨x, hx⟩)))
    intro p' hp'
    rcases hloc p' hp' with ⟨h1, h2⟩ | h1
    · refine ((h3 p' ⟨mem_univ _, hp'.2.1, h1.le⟩).mono_of_mem_nhdsWithin h2).congr_of_eventuallyEq
        ?_ (hK1 x hx p'.1 p'.2 hp'.2.1 h1.le)
      filter_upwards [h2] with p'' hp''
      exact hK1 x hx p''.1 p''.2 hp''.2.1 hp''.2.2
    · refine (((hq ⟨x, hx⟩).2.1.comp continuous_snd.continuousOn fun p hp => hp.2) p'
        hp').congr_of_eventuallyEq (nhdsWithin_le_nhds (h1.mono fun p'' hp'' => ?_)) ?_
      · exact hK2 x p''.1 p''.2 hp''
      · exact hK2 x p'.1 p'.2 h1.self_of_nhds
  · by_cases h1 : t ∈ Icc 0 ε
    · have h2 : t ∈ Icc 0 δ := ⟨h1.1, h1.2.trans hεδ.le⟩
      rw [hK1 x hx 0 t h1.1 h2.2]
      exact hGq ⟨x, hx⟩ 0 t h2 (hu0 ⟨x, hx⟩ t h2).1 (hu0 ⟨x, hx⟩ t h2).2
    · exact dif_neg fun h' => h1 h'.2
  · rw [hK1 x hx u 0 le_rfl hδ.le, hGq ⟨x, hx⟩ u 0 (left_mem_Icc.2 hδ.le)
      ((ht0 ⟨x, hx⟩ u).1.trans (hγ0 ⟨x, hx⟩).symm) ((ht0 ⟨x, hx⟩ u).2.trans (hF0 ⟨x, hx⟩).symm)]
    exact hq0 ⟨x, hx⟩
  · rw [hK1 x hx u t ht.1 (ht.2.trans hεδ.le)]
    exact ⟨_, hball ⟨x, hx⟩ u t ht, rfl⟩
  · rcases lt_or_ge t δ with h1 | h1
    · obtain ⟨h2, h3⟩ := hKvel x hx u t ht.1 h1
      exact linearIndependent_congr h2 (hK1 x hx u t ht.1 h1.le) h3
        (hGlin ⟨x, hx⟩ u t ⟨ht.1, h1.le⟩)
    · refine linearIndependent_congr (s' := Icc 0 1) (G := q ⟨x, hx⟩) (Filter.Eventually.filter_mono
        nhdsWithin_le_nhds ((lt_mem_nhds (hεδ.trans_le h1)).mono fun t' ht' => hK2 x u t' ht'.le))
        (hK2 x u t (hεδ.le.trans h1)) Filter.EventuallyEq.rfl ((hq ⟨x, hx⟩).2.2 t ht)
  · rcases lt_or_ge δ t with h1 | h1
    · exact .inl (hfar x hx y hy u t t' h1 ht.2 ht' heq)
    rcases lt_or_ge δ t' with h1' | h1'
    · obtain ⟨h2, h3⟩ := hfar y hy x hx u t' t h1' ht'.2 ht heq.symm
      exact .inl ⟨h2.symm, h3.symm⟩
    rw [hK1 x hx u t ht.1 h1, hK1 y hy u t' ht'.1 h1'] at heq
    refine (hΓinj u ⟨x, hx⟩ ⟨y, hy⟩ t ⟨ht.1, h1⟩ t' ⟨ht'.1, h1'⟩ ?_).imp_left
      fun h' => ⟨congrArg Subtype.val h'.1, h'.2⟩
    rw [← κ.right_inv (show Γ ⟨x, hx⟩ u t ∈ κ.target from hκt ▸ mem_univ _),
      ← κ.right_inv (show Γ ⟨y, hy⟩ u t' ∈ κ.target from hκt ▸ mem_univ _)]
    exact congrArg κ heq
  · have h1 : ∀ z (hz : (endFrame e z).proj = p),
        startVelocity (K z 1) = D.symm (derivWithin (Γ ⟨z, hz⟩ 1) (Icc 0 δ) 0) := fun z hz => by
      obtain ⟨h2, h3⟩ := hKvel z hz 1 0 le_rfl hδ
      refine (curveVelocity_eq_of_eventuallyEq h2 (hK1 z hz 1 0 le_rfl hδ.le) h3).trans ?_
      rw [hGvel ⟨z, hz⟩ 1 0 (left_mem_Icc.2 hδ.le), (ht0 ⟨z, hz⟩ 1).1, hκD'.mfderiv]
      rfl
    rw [h1 y hy, h1 x hx, hfr x hx] at heq
    have h2 := congrArg (fun w => (D w).1) heq
    simp only [map_add, map_smul, D.apply_symm_apply, hDf] at h2
    refine hΓdir ⟨x, hx⟩ ⟨y, hy⟩ (fun h' => hyx (congrArg Subtype.val h').symm) a ha ?_
    simpa using h2

/-- **From loose webs to webs.**  The edges of every loose web can be moved through loose webs so
that in the end the half-edges at every vertex leave in different directions. -/
theorem IsLooseWebParam.exists_isWebParam [T2Space S] (hE : Module.finrank ℝ E = 2)
    (h : IsLooseWebParam n c e) : ∃ e', LooseMove n c e e' ∧ IsWebParam n c e' := by
  obtain ⟨U, hU, hUd⟩ := (finite_range fun x => (endFrame e x).proj).t2_separation
  -- the half-edges at every vertex
  have hpk : ∀ p : S × ℝ, ∃ (B : Set (S × ℝ))
      (K : Fin nE × Bool → ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (ε : ℝ),
      B ⊆ U p ∩ {m | m.1 ∈ I.interior S ∧ p.1 ∈ I.interior S} ∧ ε < 1 / 2 ∧
      (∀ i t, (c i t).proj ∉ B) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ B →
        ∃ b, (endFrame e (j, b)).proj = p ∧ fromEnd b t < 1 / 2) ∧
      ∀ x, (endFrame e x).proj = p →
        (ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun q : ℝ × ℝ => (K x q.1 q.2).proj)
            (univ ×ˢ Icc 0 1) ∧
          ContinuousOn (fun q : ℝ × ℝ => K x q.1 q.2) (univ ×ˢ Icc 0 1)) ∧
        (∀ t, K x 0 t = e x.1 (fromEnd x.2 t)) ∧
        (∀ u t, ε ≤ t → K x u t = e x.1 (fromEnd x.2 t)) ∧
        (∀ u, K x u 0 = endFrame e x) ∧
        (∀ u, ∀ t ∈ Icc (0 : ℝ) 1, (K x u t).proj ∈ B ∨ K x u t = e x.1 (fromEnd x.2 t)) ∧
        (∀ u, ∀ t ∈ Icc (0 : ℝ) 1,
          LinearIndependent ℝ ![curveVelocity (K x u) (Icc 0 1) t, (K x u t).2]) ∧
        (p.1 ∈ I.interior S → (∀ y, (endFrame e y).proj = p → ∀ u, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
          ∀ t' ∈ Icc (0 : ℝ) (1 / 2), (K x u t).proj = (K y u t').proj →
            (x = y ∧ t = t') ∨ (t = 0 ∧ t' = 0)) ∧
        ∀ y, (endFrame e y).proj = p → y ≠ x → ∀ a r : ℝ, 0 < a →
          startVelocity (K y 1) ≠ a • startVelocity (K x 1) + r • endFraming e x) := by
    intro p
    by_cases hp : p.1 ∈ I.interior S ∧ ∃ x, (endFrame e x).proj = p
    · obtain ⟨hp, x₀, hx₀⟩ := hp
      have hint : {m : S × ℝ | m.1 ∈ I.interior S} ∈ 𝓝 p :=
        ((I.isOpen_interior (M := S) (n := ∞) (by simp)).preimage continuous_fst).mem_nhds hp
      obtain ⟨B, K, ε, h1, hε, h2, h3, h4, h5⟩ := h.exists_vertexSeparation hE hp hx₀
        (Filter.inter_mem ((hU p).2.mem_nhds (hU p).1) hint)
      refine ⟨B, K, ε, fun m hm => ⟨(h1 hm).1, (h1 hm).2, hp⟩, h2, h3, h4, fun x hx => ?_⟩
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := h5 x hx
      exact ⟨k1, k2, k3, k4, fun u t ht => (le_total t ε).imp (fun h' => k5 u t ⟨ht.1, h'⟩)
        fun h' => k3 u t h', k6, fun _ => ⟨k7, k8⟩⟩
    · refine ⟨∅, fun x _ t => e x.1 (fromEnd x.2 t), 0, empty_subset _, by norm_num,
        fun _ _ h => h, fun _ _ _ h => absurd h (notMem_empty _), fun x hx => ?_⟩
      have hq := (h.2.1 x.1).1.comp_fromEnd x.2
      refine ⟨⟨hq.1.comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2,
        hq.2.1.comp continuous_snd.continuousOn fun p hp => hp.2⟩, fun _ => rfl,
        fun _ _ _ => rfl, fun _ => ?_, fun _ _ _ => .inr rfl, fun _ => hq.2.2,
        fun hp' => absurd ⟨hp', x, hx⟩ hp⟩
      show e x.1 (fromEnd x.2 0) = _
      rw [fromEnd_zero]
      rfl
  choose B K ε hBU hε hcB heB hK using hpk
  let k : Fin nE × Bool → ℝ → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun x =>
    K (endFrame e x).proj x
  let A : Fin nE × Bool → Set (S × ℝ) := fun x => B (endFrame e x).proj
  have hk := fun x => hK (endFrame e x).proj x rfl
  have hkq : ∀ x u t, ε (endFrame e x).proj ≤ t → k x u t = e x.1 (fromEnd x.2 t) := fun x =>
    (hk x).2.2.1
  have hk0 : ∀ x u, k x u 0 = endFrame e x := fun x => (hk x).2.2.2.1
  -- the edges, composed of their two halves
  let e' : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u j t =>
    if t ≤ 1 / 2 then k (j, false) u t else k (j, true) u (1 - t)
  have he1 : ∀ u j t, t < 1 - ε (endFrame e (j, true)).proj → e' u j t = k (j, false) u t :=
    fun u j t ht => by
      by_cases h1 : t ≤ 1 / 2
      · exact if_pos h1
      · rw [show e' u j t = k (j, true) u (1 - t) from if_neg h1,
          hkq (j, true) u (1 - t) (by linarith),
          hkq (j, false) u t (by linarith [hε (endFrame e (j, false)).proj])]
        exact congrArg (e j) (sub_sub_cancel 1 t)
  have he2 : ∀ u j t, ε (endFrame e (j, false)).proj < t → e' u j t = k (j, true) u (1 - t) :=
    fun u j t ht => by
      by_cases h1 : t ≤ 1 / 2
      · rw [show e' u j t = k (j, false) u t from if_pos h1, hkq (j, false) u t ht.le,
          hkq (j, true) u (1 - t) (by linarith [hε (endFrame e (j, true)).proj])]
        exact (congrArg (e j) (sub_sub_cancel 1 t)).symm
      · exact if_neg h1
  have hfrom : ∀ u x, ∀ t ∈ Icc (0 : ℝ) (1 / 2), e' u x.1 (fromEnd x.2 t) = k x u t := by
    rintro u ⟨j, _ | _⟩ t ht
    · exact if_pos ht.2
    · refine (he2 u j (1 - t) (by linarith [hε (endFrame e (j, false)).proj, ht.2])).trans ?_
      rw [sub_sub_cancel]
  have hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b, fromEnd b t ∈ Icc (0 : ℝ) (1 / 2) := fun t ht => by
    rcases le_total t (1 / 2) with h1 | h1
    · exact ⟨false, ht.1, h1⟩
    · exact ⟨true, sub_nonneg.2 ht.2, by show 1 - t ≤ 1 / 2; linarith⟩
  have hclaim : ∀ x y u, ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ s' ∈ Icc (0 : ℝ) (1 / 2),
      (k x u s).proj = (k y u s').proj → (k x u s).proj ∈ A x →
        (endFrame e y).proj = (endFrame e x).proj := fun x y u s hs s' hs' heq hm => by
    have hs01 : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'.1, hs'.2.trans (by norm_num)⟩
    rw [heq] at hm
    rcases (hk y).2.2.2.2.1 u s' hs01 with h1 | h1
    · by_contra hne
      exact disjoint_left.1 (hUd ⟨y, rfl⟩ ⟨x, rfl⟩ hne) (hBU _ h1).1 (hBU _ hm).1
    · rw [show k y u s' = _ from h1] at hm
      obtain ⟨b, hb, hlt⟩ := heB _ y.1 _ (fromEnd_mem _ hs01) hm
      have hby : b = y.2 := by
        by_contra hne
        rcases y with ⟨j, _ | _⟩ <;> rcases b with _ | _ <;> simp [fromEnd] at hne hlt <;>
          linarith [hs'.2]
      rw [← hb, hby]
  have hend : ∀ u x, endFrame (e' u) x = endFrame e x := fun u x => by
    show e' u x.1 (endTime x.2) = _
    rw [← fromEnd_zero, hfrom u x 0 ⟨le_rfl, by norm_num⟩, hk0]
  have hrev : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 1 - p.2) :=
    contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
  have hrevm : MapsTo (fun p : ℝ × ℝ => (p.1, 1 - p.2)) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
    fun p hp => ⟨mem_univ _, fromEnd_mem true hp.2⟩
  have hloc : ∀ j t, (∀ᶠ t' in 𝓝 t, ∀ u, e' u j t' = k (j, false) u t') ∨
      ∀ᶠ t' in 𝓝 t, ∀ u, e' u j t' = k (j, true) u (1 - t') := fun j t => by
    rcases le_total t (1 / 2) with h1 | h1
    · exact .inl ((gt_mem_nhds (show t < 1 - ε (endFrame e (j, true)).proj by
        linarith [hε (endFrame e (j, true)).proj])).mono fun t' ht' u => he1 u j t' ht')
    · exact .inr ((lt_mem_nhds ((hε (endFrame e (j, false)).proj).trans_le h1)).mono
        fun t' ht' u => he2 u j t' ht')
  have hsm : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e' p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e' p.1 j p.2) (univ ×ˢ Icc 0 1) := fun j => by
    constructor
    · intro p hp
      rcases hloc j p.2 with h1 | h1
      · exact ((hk (j, false)).1.1 p hp).congr_of_eventuallyEq
          (nhdsWithin_le_nhds (((continuous_snd.tendsto p).eventually h1).mono fun q hq =>
            congrArg _ (hq q.1))) (congrArg _ (h1.self_of_nhds p.1))
      · exact ((hk (j, true)).1.1.comp hrev.contMDiff.contMDiffOn hrevm p hp).congr_of_eventuallyEq
          (nhdsWithin_le_nhds (((continuous_snd.tendsto p).eventually h1).mono fun q hq =>
            congrArg _ (hq q.1))) (congrArg _ (h1.self_of_nhds p.1))
    · intro p hp
      rcases hloc j p.2 with h1 | h1
      · exact ((hk (j, false)).1.2 p hp).congr_of_eventuallyEq
          (nhdsWithin_le_nhds (((continuous_snd.tendsto p).eventually h1).mono fun q hq =>
            hq q.1)) (h1.self_of_nhds p.1)
      · refine ((hk (j, true)).1.2.comp hrev.continuous.continuousOn hrevm p
          hp).congr_of_eventuallyEq (nhdsWithin_le_nhds
            (((continuous_snd.tendsto p).eventually h1).mono fun q hq => hq q.1))
          (h1.self_of_nhds p.1)
  have hkfc : ∀ x u, IsFramedCurve (k x u) (Icc 0 1) := fun x u => by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    have h2 : MapsTo (fun t : ℝ => (u, t)) (Icc 0 1) (univ ×ˢ Icc 0 1) := fun t ht =>
      ⟨mem_univ _, ht⟩
    exact ⟨(hk x).1.1.comp h1.contMDiff.contMDiffOn h2,
      (hk x).1.2.comp h1.continuous.continuousOn h2, (hk x).2.2.2.2.2.1 u⟩
  have hfc : ∀ u j, IsFramedCurve (e' u j) (Icc 0 1) := fun u j => by
    have h1 : ContDiff ℝ ∞ fun t : ℝ => (u, t) := contDiff_const.prodMk contDiff_id
    have h2 : MapsTo (fun t : ℝ => (u, t)) (Icc 0 1) (univ ×ˢ Icc 0 1) := fun t ht =>
      ⟨mem_univ _, ht⟩
    refine ⟨(hsm j).1.comp h1.contMDiff.contMDiffOn h2,
      (hsm j).2.comp h1.continuous.continuousOn h2, fun t ht => ?_⟩
    rcases hloc j t with h3 | h3
    · exact linearIndependent_congr (nhdsWithin_le_nhds (h3.mono fun t' h' => h' u))
        (h3.self_of_nhds u) Filter.EventuallyEq.rfl ((hkfc (j, false) u).2.2 t ht)
    · exact linearIndependent_congr (G := fun t => k (j, true) u (fromEnd true t))
        (nhdsWithin_le_nhds (h3.mono fun t' h' => h' u)) (h3.self_of_nhds u) Filter.EventuallyEq.rfl
        (((hkfc (j, true) u).comp_fromEnd true).2.2 t ht)
  have hrep : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ b, fromEnd b t ∈ Icc (0 : ℝ) (1 / 2) ∧
      e' u j t = k (j, b) u (fromEnd b t) := fun u j t ht => by
    obtain ⟨b, hb⟩ := hcover t ht
    refine ⟨b, hb, ?_⟩
    rw [← hfrom u (j, b) _ hb, fromEnd_fromEnd]
  have hor : ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1, (∃ y, (e' u j t).proj ∈ A y) ∨ e' u j t = e j t :=
    fun u j t ht => by
      obtain ⟨b, hb, h1⟩ := hrep u j t ht
      rcases (hk (j, b)).2.2.2.2.1 u _ ⟨hb.1, hb.2.trans (by norm_num)⟩ with h2 | h2
      · exact .inl ⟨(j, b), h1 ▸ h2⟩
      · refine .inr (h1.trans (h2.trans ?_))
        rw [fromEnd_fromEnd]
  have hmain : ∀ u x y, ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ s' ∈ Icc (0 : ℝ) (1 / 2),
      (k x u s).proj = (k y u s').proj → (k x u s).proj ∈ A x →
        (x = y ∧ s = s') ∨ (s = 0 ∧ s' = 0) := fun u x y s hs s' hs' heq hm => by
    have hyx := hclaim x y u s hs s' hs' heq hm
    have hky : k y = K (endFrame e x).proj y := by
      show K (endFrame e y).proj y = _
      rw [hyx]
    rw [hky] at heq
    exact ((hk x).2.2.2.2.2.2 (hBU _ hm).2.2).1 y hyx u s hs s' hs' heq
  have hloose : ∀ u, IsLooseWebParam n c (e' u) := fun u => by
    refine ⟨h.1, fun j => ⟨hfc u j, fun t ht => ?_⟩, h.2.2.1, fun i j t t' ht' heq => ?_,
      fun j j' t ht t' ht' heq => ?_, fun x hx => ?_, fun x y hx hy h1 h2 => ?_, fun x hx => ?_⟩
    · rcases hor u j t (Ioo_subset_Icc_self ht) with ⟨y, hy⟩ | h1
      · exact (hBU _ hy).2.1
      · rw [h1]
        exact (h.2.1 j).2 t ht
    · rcases hor u j t' ht' with ⟨y, hy⟩ | h1
      · exact hcB _ i t (heq ▸ hy)
      · rw [h1] at heq
        exact h.2.2.2.1 i j t t' ht' heq
    · obtain ⟨b, hb, h1⟩ := hrep u j t ht
      obtain ⟨b', hb', h1'⟩ := hrep u j' t' ht'
      have h01 : ∀ b t, fromEnd b t = 0 → t = 0 ∨ t = 1 := by
        rintro (_ | _) t h' <;> simp only [fromEnd] at h'
        · exact .inl h'
        · exact .inr (by linarith)
      have hfin : ((j, b) = (j', b') ∧ fromEnd b t = fromEnd b' t') ∨
          (fromEnd b t = 0 ∧ fromEnd b' t' = 0) → (e' u j t).proj.1 ∈ I.interior S →
          (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1) ∧
            (e' u j t).proj.1 ∈ I.interior S) := by
        rintro (⟨h2, h3⟩ | ⟨h2, h3⟩) h4
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
          exact .inl ⟨rfl, by rw [← fromEnd_fromEnd b t, h3, fromEnd_fromEnd]⟩
        · exact .inr ⟨h01 _ _ h2, h01 _ _ h3, h4⟩
      have heq' : (k (j, b) u (fromEnd b t)).proj = (k (j', b') u (fromEnd b' t')).proj := by
        rw [← h1, ← h1', heq]
      by_cases hm : (k (j, b) u (fromEnd b t)).proj ∈ A (j, b)
      · exact hfin (hmain u _ _ _ hb _ hb' heq' hm) (h1 ▸ (hBU _ hm).2.1)
      by_cases hm' : (k (j', b') u (fromEnd b' t')).proj ∈ A (j', b')
      · refine hfin ((hmain u _ _ _ hb' _ hb heq'.symm hm').imp (fun h' => ⟨h'.1.symm, h'.2.symm⟩)
          fun h' => ⟨h'.2, h'.1⟩) ?_
        rw [heq, h1']
        exact (hBU _ hm').2.1
      · have h2 := ((hk (j, b)).2.2.2.2.1 u _ ⟨hb.1, hb.2.trans (by norm_num)⟩).resolve_left hm
        have h2' := ((hk (j', b')).2.2.2.2.1 u _
          ⟨hb'.1, hb'.2.trans (by norm_num)⟩).resolve_left hm'
        rw [fromEnd_fromEnd] at h2 h2'
        rw [h1.trans h2] at heq ⊢
        rw [h1'.trans h2'] at heq
        exact h.2.2.2.2.1 j j' t ht t' ht' heq
    · rw [hend] at hx
      rw [show endFraming (e' u) x = endFraming e x by unfold endFraming; rw [hend]]
      exact h.2.2.2.2.2.1 x hx
    · rw [hend] at hx h1 h2
      rw [hend] at hy h1 h2
      exact h.2.2.2.2.2.2.1 x y hx hy h1 h2
    · simp only [hend] at hx ⊢
      exact h.2.2.2.2.2.2.2 x hx
  have hvel : ∀ x, endVelocity (e' 1) x = fromEndSign x.2 • startVelocity (k x 1) := by
    rintro ⟨j, _ | _⟩
    · have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), e' 1 j t = k (j, false) 1 t :=
        (gt_mem_nhds (show 0 < 1 - ε (endFrame e (j, true)).proj by
          linarith [hε (endFrame e (j, true)).proj])).mono fun t ht => he1 1 j t ht
      refine (curveVelocity_eq_of_eventuallyEq (nhdsWithin_le_nhds h1) h1.self_of_nhds
        Filter.EventuallyEq.rfl).trans ?_
      exact (one_smul ℝ _).symm
    · have h1 : ∀ᶠ t in 𝓝 (1 : ℝ), e' 1 j t = k (j, true) 1 (fromEnd true t) :=
        (lt_mem_nhds ((hε (endFrame e (j, false)).proj).trans (by norm_num))).mono
          fun t ht => he2 1 j t ht
      refine (curveVelocity_eq_of_eventuallyEq (G := fun t => k (j, true) 1 (fromEnd true t))
        (nhdsWithin_le_nhds h1) h1.self_of_nhds Filter.EventuallyEq.rfl).trans ?_
      rw [curveVelocity_comp_fromEnd (hkfc (j, true) 1).1 true (right_mem_Icc.2 zero_le_one)]
      have h2 : ∀ s, s = 0 → (curveVelocity (k (j, true) 1) (Icc 0 1) s : E × ℝ) =
          startVelocity (k (j, true) 1) := by
        rintro _ rfl
        rfl
      exact congrArg (fromEndSign true • ·) (h2 _ (sub_self 1))
  refine ⟨e' 1, ⟨e', fun j => ⟨?_, ?_⟩, ?_, rfl, fun u _ => ⟨hloose u, hend u⟩⟩,
    isWebParam_iff_isLooseWebParam.2 ⟨hloose 1, fun x hx y hxy hyx a r ha heq => ?_⟩⟩
  · exact (hsm j).1
  · exact (hsm j).2
  · funext j t
    by_cases h1 : t ≤ 1 / 2
    · exact (if_pos h1).trans ((hk (j, false)).2.1 t)
    · refine (if_neg h1).trans (((hk (j, true)).2.1 (1 - t)).trans ?_)
      exact congrArg (e j) (sub_sub_cancel 1 t)
  · rw [hend] at hx
    rw [hend, hend] at hxy
    have hb : y.2 = x.2 := ((h.2.2.2.2.2.2.2 x hx).2 y hxy).1
    have hky : k y = K (endFrame e x).proj y := by
      show K (endFrame e y).proj y = _
      rw [hxy]
    rw [hvel, hvel, hb, show endFraming (e' 1) x = endFraming e x by unfold endFraming; rw [hend],
      hky] at heq
    refine ((hk x).2.2.2.2.2.2 hx).2 y hxy hyx a ((fromEndSign x.2)⁻¹ * r) ha ?_
    refine smul_right_injective (E × ℝ) (fromEndSign_ne_zero x.2) ?_
    show fromEndSign x.2 • startVelocity (K (endFrame e x).proj y 1) = fromEndSign x.2 • _
    rw [heq, smul_add, smul_comm a, mul_smul, smul_inv_smul₀ (fromEndSign_ne_zero x.2)]

end Skein
