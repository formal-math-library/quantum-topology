/-
Transverse meetings persist under small motions.
-/
import Canon.Lemmas.TopologicalFour.Immersion.SignStable

/-!
# Meetings under small motions

Let `F : L × A → M` and `G : L × B → M` be smooth families of maps of manifolds of complementary
dimensions, and `Q` a compact set of pairs of points.  If at the parameter `l₀` the meetings in
`Q` are transverse pairs of interior points lying in the interior of `Q`, then they are finite in
number, and for nearby parameters the meetings in `Q` are transverse and move continuously with
the parameter, each keeping its sign.

## Main results

* `TopologicalFour.exists_meeting_germ`: one meeting moves continuously.
* `TopologicalFour.exists_meetings_germs`: all meetings in a compact set.
* `TopologicalFour.eventually_intersectionSign_eq`: the sign is kept along a continuous meeting.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] {F : L × A → M} {G : L × B → M}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ EM] [IsManifold IM ∞ M] [FiniteDimensional ℝ V] in
/-- The inverse of a chart onto a whole vector space has injective differential. -/
theorem injective_mfderiv_chart_symm {d : OpenPartialHomeomorph M V} (hdt : d.target = univ)
    (hdo : ContMDiffOn IM 𝓘(ℝ, V) ∞ d d.source) (hdi : ContMDiff 𝓘(ℝ, V) IM ∞ d.symm) (v : V) :
    Injective (mfderiv 𝓘(ℝ, V) IM d.symm v) :=
  injective_mfderiv_of_leftInverse (g := d)
    ((hdo.contMDiffAt (d.open_source.mem_nhds
      (d.map_target (hdt ▸ mem_univ v)))).mdifferentiableAt (by simp))
    (hdi.mdifferentiable (by simp) v) (Eventually.of_forall fun w => d.right_inv (hdt ▸ mem_univ w))

omit [FiniteDimensional ℝ EA] [IsManifold IA ∞ A] [FiniteDimensional ℝ EB] [IsManifold IB ∞ B]
  [FiniteDimensional ℝ EM] [IsManifold IM ∞ M]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
/-- Reading two maps in vector spaces: the pair of differentials of the readings is the sum of
the differentials, composed with the differentials of the coordinates. -/
theorem sumDeriv_comp {α : V → A} {β : W → B} {q : P → M} {f : A → M} {g : B → M}
    {φ : V → P} {ψ : W → P} {v : V} {w : W} (hφ : f ∘ α =ᶠ[𝓝 v] q ∘ φ)
    (hψ : g ∘ β =ᶠ[𝓝 w] q ∘ ψ) (hvw : φ v = ψ w) (hα : MDiffAt α v) (hβ : MDiffAt β w)
    (hq : MDiffAt q (φ v)) (hf : MDiffAt f (α v)) (hg : MDiffAt g (β w))
    (hφd : DifferentiableAt ℝ φ v) (hψd : DifferentiableAt ℝ ψ w) (x : V × W) :
    Manifold.sumDeriv IA IB IM f g (α v) (β w)
        ((show EA from mfderiv 𝓘(ℝ, V) IA α v x.1), (show EB from mfderiv 𝓘(ℝ, W) IB β w x.2)) =
      (show EM from mfderiv 𝓘(ℝ, P) IM q (φ v)
        ((fderiv ℝ φ v).coprod (fderiv ℝ ψ w) x)) := by
  have h1 : mfderiv 𝓘(ℝ, V) IM (f ∘ α) v = mfderiv 𝓘(ℝ, V) IM (q ∘ φ) v := hφ.mfderiv_eq
  rw [mfderiv_comp v hf hα, mfderiv_comp v hq hφd.mdifferentiableAt, mfderiv_eq_fderiv] at h1
  have h2 : mfderiv 𝓘(ℝ, W) IM (g ∘ β) w = mfderiv 𝓘(ℝ, W) IM (q ∘ ψ) w := hψ.mfderiv_eq
  rw [mfderiv_comp w hg hβ, mfderiv_comp w (hvw ▸ hq) hψd.mdifferentiableAt,
    mfderiv_eq_fderiv] at h2
  have aux : ∀ {z z' : P}, z = z' →
      (mfderiv 𝓘(ℝ, P) IM q z : P → EM) = (mfderiv 𝓘(ℝ, P) IM q z' : P → EM) := by
    rintro z z' rfl
    rfl
  rw [Manifold.sumDeriv_apply, ContinuousLinearMap.coprod_apply]
  refine Eq.trans ?_ (map_add (mfderiv 𝓘(ℝ, P) IM q (φ v)) _ _).symm
  refine congrArg₂ (fun a b : EM => a + b) (congrArg (fun T : V →L[ℝ] EM => T x.1) h1) ?_
  exact (congrArg (fun T : W →L[ℝ] EM => T x.2) h2).trans
    (congrFun (aux (z := ψ w) (z' := φ v) hvw.symm) _)

omit [FiniteDimensional ℝ V] in
/-- The partial differential of a function on a product, as a composite. -/
theorem fderiv_partial {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : X × V → Y} {z : X × V}
    (hh : DifferentiableAt ℝ h z) :
    fderiv ℝ (fun v => h (z.1, v)) z.2 = (fderiv ℝ h z).comp (ContinuousLinearMap.inr ℝ X V) :=
  (hh.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))).fderiv.trans
    (by ext; simp)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [FiniteDimensional ℝ P] in
/-- The sum of the partial differentials of two functions of a parameter and a point is
continuous. -/
theorem continuousOn_coprod_partial {φ : L × V → P} {ψ : L × W → P} {Ω : Set (L × V)}
    {Ω' : Set (L × W)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hφ : ContDiffOn ℝ ∞ φ Ω)
    (hψ : ContDiffOn ℝ ∞ ψ Ω') :
    ContinuousOn (fun q : L × V × W => (fderiv ℝ (fun v => φ (q.1, v)) q.2.1).coprod
      (fderiv ℝ (fun w => ψ (q.1, w)) q.2.2))
      {q : L × V × W | (q.1, q.2.1) ∈ Ω ∧ (q.1, q.2.2) ∈ Ω'} := by
  have h1 : ContinuousOn (fun z : L × V => (fderiv ℝ φ z).comp (ContinuousLinearMap.inr ℝ L V)) Ω :=
    (hφ.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_comp continuousOn_const
  have h2 : ContinuousOn (fun z : L × W => (fderiv ℝ ψ z).comp (ContinuousLinearMap.inr ℝ L W)) Ω' :=
    (hψ.continuousOn_fderiv_of_isOpen hΩ' (by simp)).clm_comp continuousOn_const
  have h1' : ContinuousOn (fun z : L × V => fderiv ℝ (fun v => φ (z.1, v)) z.2) Ω :=
    h1.congr fun z hz =>
      fderiv_partial ((hφ.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp))
  have h2' : ContinuousOn (fun z : L × W => fderiv ℝ (fun w => ψ (z.1, w)) z.2) Ω' :=
    h2.congr fun z hz =>
      fderiv_partial ((hψ.contDiffAt (hΩ'.mem_nhds hz)).differentiableAt (by simp))
  have e1 := (h1'.comp (f := fun q : L × V × W => (q.1, q.2.1))
    (s := {q : L × V × W | (q.1, q.2.1) ∈ Ω ∧ (q.1, q.2.2) ∈ Ω'}) (by fun_prop)
    fun q hq => hq.1).clm_comp (continuousOn_const (c := ContinuousLinearMap.fst ℝ V W))
  have e2 := (h2'.comp (f := fun q : L × V × W => (q.1, q.2.2))
    (s := {q : L × V × W | (q.1, q.2.1) ∈ Ω ∧ (q.1, q.2.2) ∈ Ω'}) (by fun_prop)
    fun q hq => hq.2).clm_comp (continuousOn_const (c := ContinuousLinearMap.snd ℝ V W))
  exact (e1.add e2).congr fun q _ => by ext <;> simp

/-- Coordinates at a meeting: charts onto vector spaces around the two points and their common
image, and the two families read in them. -/
theorem exists_coordinates [FiniteDimensional ℝ L]
    (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM ∞ F) (hG : ContMDiff (𝓘(ℝ, L).prod IB) IM ∞ G)
    {l₀ : L} {a : A} {b : B} (ha : IA.IsInteriorPoint a) (hb : IB.IsInteriorPoint b)
    (hi : IM.IsInteriorPoint (F (l₀, a))) (hab : F (l₀, a) = G (l₀, b)) :
    ∃ (c : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin (finrank ℝ EA))))
      (c' : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin (finrank ℝ EB))))
      (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (finrank ℝ EM))))
      (Ω : Set (L × EuclideanSpace ℝ (Fin (finrank ℝ EA))))
      (Ω' : Set (L × EuclideanSpace ℝ (Fin (finrank ℝ EB)))),
      a ∈ c.source ∧ b ∈ c'.source ∧ c.target = univ ∧ c'.target = univ ∧ e.target = univ ∧
      ContMDiffOn IA 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) ∞ c c.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EA))) IA ∞ c.symm ∧
      ContMDiffOn IB 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EB))) ∞ c' c'.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EB))) IB ∞ c'.symm ∧
      ContMDiffOn IM 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) ∞ e e.source ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ EM))) IM ∞ e.symm ∧
      IsOpen Ω ∧ IsOpen Ω' ∧ (l₀, c a) ∈ Ω ∧ (l₀, c' b) ∈ Ω' ∧
      (∀ z, z ∈ Ω ↔ F (z.1, c.symm z.2) ∈ e.source) ∧
      (∀ z, z ∈ Ω' ↔ G (z.1, c'.symm z.2) ∈ e.source) ∧
      ContDiffOn ℝ ∞ (fun z => e (F (z.1, c.symm z.2))) Ω ∧
      ContDiffOn ℝ ∞ (fun z => e (G (z.1, c'.symm z.2))) Ω' := by
  let la : EuclideanSpace ℝ (Fin (finrank ℝ EA)) ≃L[ℝ] EA :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let lb : EuclideanSpace ℝ (Fin (finrank ℝ EB)) ≃L[ℝ] EB :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  let lm : EuclideanSpace ℝ (Fin (finrank ℝ EM)) ≃L[ℝ] EM :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin
  obtain ⟨e, hxe, -, -, het, heo, hei, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint lm hi univ_mem
  obtain ⟨c, hac, -, -, hct, hco, hci, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint la ha univ_mem
  obtain ⟨c', hbc, -, -, hc't, hc'o, hc'i, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint lb hb univ_mem
  have hF' := hF.comp ((contDiff_fst.contMDiff).prodMk (hci.comp contDiff_snd.contMDiff) :
    ContMDiff 𝓘(ℝ, L × EuclideanSpace ℝ (Fin (finrank ℝ EA))) (𝓘(ℝ, L).prod IA) ∞
      fun z : L × EuclideanSpace ℝ (Fin (finrank ℝ EA)) => (z.1, c.symm z.2))
  have hG' := hG.comp ((contDiff_fst.contMDiff).prodMk (hc'i.comp contDiff_snd.contMDiff) :
    ContMDiff 𝓘(ℝ, L × EuclideanSpace ℝ (Fin (finrank ℝ EB))) (𝓘(ℝ, L).prod IB) ∞
      fun z : L × EuclideanSpace ℝ (Fin (finrank ℝ EB)) => (z.1, c'.symm z.2))
  refine ⟨c, c', e, _, _, hac, hbc, hct, hc't, het, hco, hci, hc'o, hc'i, heo, hei,
    e.open_source.preimage hF'.continuous, e.open_source.preimage hG'.continuous,
    by simpa [c.left_inv hac] using hxe, by simpa [c'.left_inv hbc, ← hab] using hxe,
    fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_⟩
  · exact (heo.comp hF'.contMDiffOn fun z hz => hz).contDiffOn
  · exact (heo.comp hG'.contMDiffOn fun z hz => hz).contDiffOn

/-- **A transverse meeting moves continuously** with the parameter, and is the only meeting
nearby. -/
theorem exists_meeting_germ [FiniteDimensional ℝ L]
    (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM ∞ F) (hG : ContMDiff (𝓘(ℝ, L).prod IB) IM ∞ G)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EM) {l₀ : L} {a : A} {b : B}
    (ha : IA.IsInteriorPoint a) (hb : IB.IsInteriorPoint b)
    (hi : IM.IsInteriorPoint (F (l₀, a))) (hab : F (l₀, a) = G (l₀, b))
    (h : Surjective (Manifold.sumDeriv IA IB IM (fun y => F (l₀, y)) (fun y => G (l₀, y)) a b)) :
    ∃ s : L → A × B, ContinuousAt s l₀ ∧ s l₀ = (a, b) ∧
      (∀ᶠ l in 𝓝 l₀, F (l, (s l).1) = G (l, (s l).2) ∧
        Surjective (Manifold.sumDeriv IA IB IM (fun y => F (l, y)) (fun y => G (l, y))
          (s l).1 (s l).2)) ∧
      ∃ U ∈ 𝓝 (a, b), ∀ᶠ l in 𝓝 l₀, ∀ p ∈ U, F (l, p.1) = G (l, p.2) → p = s l := by
  obtain ⟨c, c', e, Ω, Ω', hac, hbc, hct, hc't, het, hco, hci, hc'o, hc'i, heo, hei, hΩ, hΩ',
    hz₀, hz₀', hΩi, hΩ'i, hφs, hψs⟩ := exists_coordinates hF hG ha hb hi hab
  set φ := fun z : L × EuclideanSpace ℝ (Fin (finrank ℝ EA)) => e (F (z.1, c.symm z.2))
  set ψ := fun z : L × EuclideanSpace ℝ (Fin (finrank ℝ EB)) => e (G (z.1, c'.symm z.2))
  set Φ := fun z : L × EuclideanSpace ℝ (Fin (finrank ℝ EA)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ EB)) => (z.1, φ (z.1, z.2.1) - ψ (z.1, z.2.2))
  set Z := {z : L × EuclideanSpace ℝ (Fin (finrank ℝ EA)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ EB)) | (z.1, z.2.1) ∈ Ω ∧ (z.1, z.2.2) ∈ Ω'}
  have hZ : IsOpen Z := (hΩ.preimage (by fun_prop)).inter (hΩ'.preimage (by fun_prop))
  set z₀ := (l₀, c a, c' b)
  have hz : z₀ ∈ Z := ⟨hz₀, hz₀'⟩
  have hΦs : ContDiffOn ℝ ∞ Φ Z := contDiff_fst.contDiffOn.prodMk
    ((hφs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn fun z hz => hz.1).sub
      (hψs.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)).contDiffOn fun z hz => hz.2))
  have hΦa := hΦs.contDiffAt (hZ.mem_nhds hz)
  set D := fderiv ℝ Φ z₀
  have hΦd : HasFDerivAt Φ D z₀ := (hΦa.differentiableAt (by simp)).hasFDerivAt
  have hφd : DifferentiableAt ℝ φ (l₀, c a) :=
    (hφs.contDiffAt (hΩ.mem_nhds hz₀)).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ ψ (l₀, c' b) :=
    (hψs.contDiffAt (hΩ'.mem_nhds hz₀')).differentiableAt (by simp)
  have hφv : DifferentiableAt ℝ (fun v => φ (l₀, v)) (c a) :=
    hφd.comp (c a) ((differentiableAt_const l₀).prodMk differentiableAt_id)
  have hψw : DifferentiableAt ℝ (fun w => ψ (l₀, w)) (c' b) :=
    hψd.comp (c' b) ((differentiableAt_const l₀).prodMk differentiableAt_id)
  have hfst : HasFDerivAt (fun z : L × EuclideanSpace ℝ (Fin (finrank ℝ EA)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ EB)) => z.1) ((ContinuousLinearMap.fst ℝ L _).comp D) z₀ :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := Φ z₀)).comp z₀ hΦd
  have hD1 : ∀ u, (D u).1 = u.1 := fun u => congrArg (fun T => T u)
    (hfst.unique (hasFDerivAt_fst (𝕜 := ℝ) (p := z₀)))
  have hD2 : ∀ x, (D (0, x)).2 =
      fderiv ℝ (fun v => φ (l₀, v)) (c a) x.1 - fderiv ℝ (fun w => ψ (l₀, w)) (c' b) x.2 := by
    intro x
    have h1 := (ContinuousLinearMap.snd ℝ L (EuclideanSpace ℝ (Fin (finrank ℝ EM)))).hasFDerivAt.comp
      (c a, c' b) (hΦd.comp (c a, c' b) ((hasFDerivAt_const l₀ (c a, c' b)).prodMk
        (hasFDerivAt_id (c a, c' b))))
    have h2 := (hφv.hasFDerivAt.comp (c a, c' b) (hasFDerivAt_fst (𝕜 := ℝ) (p := (c a, c' b)))).sub
      (hψw.hasFDerivAt.comp (c a, c' b) (hasFDerivAt_snd (𝕜 := ℝ) (p := (c a, c' b))))
    simpa using congrArg (fun T => T x) (h1.unique h2)
  have hab' : φ (l₀, c a) = ψ (l₀, c' b) := by
    simp [φ, ψ, c.left_inv hac, c'.left_inv hbc, hab]
  have hFd : ∀ l, MDifferentiable IA IM fun y => F (l, y) := fun l =>
    (hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hGd : ∀ l, MDifferentiable IB IM fun y => G (l, y) := fun l =>
    (hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have hevF : ∀ l, ∀ v, (l, v) ∈ Ω →
      (fun y => F (l, y)) ∘ c.symm =ᶠ[𝓝 v] e.symm ∘ fun v => φ (l, v) := fun l v hv => by
    filter_upwards [(hΩ.preimage (Continuous.prodMk_right l)).mem_nhds hv] with u hu
    exact (e.left_inv ((hΩi _).1 hu)).symm
  have hevG : ∀ l, ∀ w, (l, w) ∈ Ω' →
      (fun y => G (l, y)) ∘ c'.symm =ᶠ[𝓝 w] e.symm ∘ fun w => ψ (l, w) := fun l w hw => by
    filter_upwards [(hΩ'.preimage (Continuous.prodMk_right l)).mem_nhds hw] with u hu
    exact (e.left_inv ((hΩ'i _).1 hu)).symm
  have hT : Surjective ((fderiv ℝ (fun v => φ (l₀, v)) (c a)).coprod
      (fderiv ℝ (fun w => ψ (l₀, w)) (c' b))) := by
    have hsa := surjective_of_injective_clm (E := EuclideanSpace ℝ (Fin (finrank ℝ EA))) (F := EA)
      (by simp) (injective_mfderiv_chart_symm hct hco hci (c a))
    have hsb := surjective_of_injective_clm (E := EuclideanSpace ℝ (Fin (finrank ℝ EB))) (F := EB)
      (by simp) (injective_mfderiv_chart_symm hc't hc'o hc'i (c' b))
    rw [← c.left_inv hac, ← c'.left_inv hbc] at h
    intro y
    obtain ⟨⟨u, u'⟩, hu⟩ := h (mfderiv 𝓘(ℝ, _) IM e.symm (φ (l₀, c a)) y)
    obtain ⟨x, rfl⟩ := hsa u
    obtain ⟨x', rfl⟩ := hsb u'
    refine ⟨(x, x'), injective_mfderiv_chart_symm het heo hei (φ (l₀, c a)) ?_⟩
    exact (sumDeriv_comp (hevF l₀ _ hz₀) (hevG l₀ _ hz₀') hab'
      (hci.mdifferentiable (by simp) _) (hc'i.mdifferentiable (by simp) _)
      (hei.mdifferentiable (by simp) _) (hFd l₀ _) (hGd l₀ _) hφv hψw (x, x')).symm.trans hu
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ EA)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ EB))) =
      finrank ℝ (EuclideanSpace ℝ (Fin (finrank ℝ EM))) := by
    simp [hdim]
  have hTi : Injective ((fderiv ℝ (fun v => φ (l₀, v)) (c a)).coprod
      (fderiv ℝ (fun w => ψ (l₀, w)) (c' b))) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((fderiv ℝ (fun v => φ (l₀, v)) (c a)).coprod
        (fderiv ℝ (fun w => ψ (l₀, w)) (c' b))).toLinearMap) hrank).2 hT
  have hDi : Injective D := (injective_iff_map_eq_zero _).2 fun u hu => by
    obtain ⟨δ, v, w⟩ := u
    have hδ : δ = 0 := by simpa [hu] using (hD1 (δ, v, w)).symm
    subst hδ
    have h2 := hD2 (v, w)
    rw [hu] at h2
    have h3 : ((fderiv ℝ (fun v => φ (l₀, v)) (c a)).coprod
        (fderiv ℝ (fun w => ψ (l₀, w)) (c' b))) (v, -w) = 0 := by
      simpa [← sub_eq_add_neg] using h2.symm
    simpa using hTi (h3.trans (map_zero _).symm)
  have hDr : finrank ℝ (L × EuclideanSpace ℝ (Fin (finrank ℝ EA)) ×
      EuclideanSpace ℝ (Fin (finrank ℝ EB))) =
      finrank ℝ (L × EuclideanSpace ℝ (Fin (finrank ℝ EM))) := by
    simp [hdim]
  have hDs := surjective_of_injective_clm hDr hDi
  let D' := (LinearEquiv.ofBijective D.toLinearMap ⟨hDi, hDs⟩).toContinuousLinearEquiv
  have hΦ' : HasStrictFDerivAt Φ (D' : _ →L[ℝ] _) z₀ :=
    (hΦa.hasStrictFDerivAt (by simp)).congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)
  set Λ := hΦ'.toOpenPartialHomeomorph Φ
  have hΛ : z₀ ∈ Λ.source := hΦ'.mem_toOpenPartialHomeomorph_source
  have hΦ₀ : Φ z₀ = (l₀, 0) := Prod.ext rfl (sub_eq_zero.2 hab')
  have ht₀ : (l₀, (0 : EuclideanSpace ℝ (Fin (finrank ℝ EM)))) ∈ Λ.target :=
    hΦ₀ ▸ Λ.map_source hΛ
  have hσ₀ : Λ.symm (l₀, 0) = z₀ := by
    rw [← hΦ₀]
    exact Λ.left_inv hΛ
  set s : L → A × B := fun l => (c.symm (Λ.symm (l, 0)).2.1, c'.symm (Λ.symm (l, 0)).2.2)
  have hσc : ContinuousAt (fun l : L => Λ.symm (l, 0)) l₀ :=
    (Λ.continuousAt_symm ht₀).comp_of_eq (by fun_prop) rfl
  have hs : ContinuousAt s l₀ :=
    (hci.continuous.continuousAt.comp hσc.snd.fst).prodMk
      (hc'i.continuous.continuousAt.comp hσc.snd.snd)
  have hs₀ : s l₀ = (a, b) := by simp [s, hσ₀, z₀, c.left_inv hac, c'.left_inv hbc]
  -- the meetings found are meetings
  have hmeet : ∀ᶠ l in 𝓝 l₀, F (l, (s l).1) = G (l, (s l).2) := by
    filter_upwards [(by fun_prop : ContinuousAt (fun l : L => (l,
        (0 : EuclideanSpace ℝ (Fin (finrank ℝ EM))))) l₀).eventually_mem (Λ.open_target.mem_nhds ht₀),
      hσc.eventually_mem (hZ.mem_nhds (hσ₀ ▸ hz))] with l hl hlZ
    have hfix : Φ (Λ.symm (l, 0)) = (l, 0) := Λ.right_inv hl
    have h1 : (Λ.symm (l, 0)).1 = l := (Prod.ext_iff.1 hfix).1
    have h2 := sub_eq_zero.1 (Prod.ext_iff.1 hfix).2
    have h3 := hlZ
    simp only [Z, mem_ofPred_eq, h1, hΩi, hΩ'i] at h3
    simp only [φ, ψ, h1] at h2
    exact e.injOn h3.1 h3.2 h2
  refine ⟨s, hs, hs₀, ?_, ?_⟩
  · -- transversality is open along the meeting
    have hcurve : ContinuousAt (fun l : L => (Λ.symm (l, 0)).2) l₀ := hσc.snd
    have hTc := continuousOn_coprod_partial hΩ hΩ' hφs hψs
    filter_upwards [hmeet,
      ((hTc.continuousAt (hZ.mem_nhds hz)).comp_of_eq (continuousAt_id.prodMk hcurve)
        (by simp [z₀, hσ₀])).eventually_mem (isOpen_surjective.mem_nhds (by simpa [hσ₀, z₀] using hT)),
      (continuousAt_id.prodMk hcurve).eventually_mem (hZ.mem_nhds (by simpa [hσ₀] using hz))]
      with l hl hsurj hlZ
    refine ⟨hl, ?_⟩
    obtain ⟨hlΩ, hlΩ'⟩ := hlZ
    have h1 := (hφs.contDiffAt (hΩ.mem_nhds hlΩ)).differentiableAt (by simp)
    have h2 := (hψs.contDiffAt (hΩ'.mem_nhds hlΩ')).differentiableAt (by simp)
    have hq : φ (l, (Λ.symm (l, 0)).2.1) = ψ (l, (Λ.symm (l, 0)).2.2) := congrArg e hl
    have hv : DifferentiableAt ℝ (fun v => φ (l, v)) (Λ.symm (l, 0)).2.1 :=
      h1.comp _ ((differentiableAt_const l).prodMk differentiableAt_id)
    have hw : DifferentiableAt ℝ (fun w => ψ (l, w)) (Λ.symm (l, 0)).2.2 :=
      h2.comp _ ((differentiableAt_const l).prodMk differentiableAt_id)
    intro y
    have hsm := surjective_of_injective_clm (E := EuclideanSpace ℝ (Fin (finrank ℝ EM))) (F := EM)
      (by simp) (injective_mfderiv_chart_symm het heo hei (φ (l, (Λ.symm (l, 0)).2.1)))
    obtain ⟨y', hy'⟩ := hsm y
    obtain ⟨x, hx⟩ := hsurj y'
    refine ⟨(_, _), ((sumDeriv_comp (hevF l _ hlΩ) (hevG l _ hlΩ') hq
      (hci.mdifferentiable (by simp) _) (hc'i.mdifferentiable (by simp) _)
      (hei.mdifferentiable (by simp) _) (hFd l _) (hGd l _) hv hw x).trans ?_)⟩
    rw [← hy', ← hx]
    rfl
  · obtain ⟨N₁, hN₁, U₁, hU₁, hsub⟩ := mem_nhds_prod_iff.1
      ((Λ.open_source.inter hZ).mem_nhds ⟨hΛ, hz⟩)
    refine ⟨(c.source ×ˢ c'.source) ∩ Prod.map c c' ⁻¹' U₁, inter_mem
      (prod_mem_nhds (c.open_source.mem_nhds hac) (c'.open_source.mem_nhds hbc))
      (((c.continuousAt hac).prodMap (c'.continuousAt hbc)).preimage_mem_nhds hU₁), ?_⟩
    filter_upwards [hN₁] with l hl
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hU⟩ hxy
    obtain ⟨hsrc, hxZ⟩ := hsub (show (l, c x, c' y) ∈ N₁ ×ˢ U₁ from ⟨hl, hU⟩)
    have hΛxy : Λ (l, c x, c' y) = (l, 0) := by
      refine Prod.ext rfl (sub_eq_zero.2 ?_)
      simp [φ, ψ, c.left_inv hx, c'.left_inv hy]
      exact congrArg e hxy
    have h4 := Λ.left_inv hsrc
    rw [hΛxy] at h4
    simp [s, h4, c.left_inv hx, c'.left_inv hy]

/-- **The sign of a meeting which moves continuously is kept.** -/
theorem eventually_intersectionSign_eq [FiniteDimensional ℝ L]
    (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM ∞ F) (hG : ContMDiff (𝓘(ℝ, L).prod IB) IM ∞ G)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EM) {l₀ : L} {s : L → A × B}
    (hs : ContinuousAt s l₀) (ha : IA.IsInteriorPoint (s l₀).1) (hb : IB.IsInteriorPoint (s l₀).2)
    (hi : IM.IsInteriorPoint (F (l₀, (s l₀).1)))
    (hmeet : ∀ᶠ l in 𝓝 l₀, F (l, (s l).1) = G (l, (s l).2))
    (h : Surjective (Manifold.sumDeriv IA IB IM (fun y => F (l₀, y)) (fun y => G (l₀, y))
      (s l₀).1 (s l₀).2))
    (oA : Manifold.Orientation IA A) (oB : Manifold.Orientation IB B)
    (oM : Manifold.Orientation IM M) :
    ∀ᶠ l in 𝓝 l₀, Manifold.intersectionSign oA oB oM (fun y => F (l, y)) (fun y => G (l, y))
        (s l).1 (s l).2 =
      Manifold.intersectionSign oA oB oM (fun y => F (l₀, y)) (fun y => G (l₀, y))
        (s l₀).1 (s l₀).2 := by
  have hab := hmeet.self_of_nhds
  obtain ⟨c, c', e, Ω, Ω', hac, hbc, hct, hc't, het, hco, hci, hc'o, hc'i, heo, hei, hΩ, hΩ',
    hz₀, hz₀', hΩi, hΩ'i, hφs, hψs⟩ := exists_coordinates hF hG ha hb hi hab
  have : IsManifold IA 1 A := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IB 1 B := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold IM 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o₁, ho₁⟩ := exists_orientation_chart oA (by simp) hct hco hci
  obtain ⟨o₂, ho₂⟩ := exists_orientation_chart oB (by simp) hc't hc'o hc'i
  obtain ⟨o₃, ho₃⟩ := exists_orientation_chart oM (by simp) het heo hei
  have hv : ContinuousAt (fun l => c (s l).1) l₀ := (c.continuousAt hac).comp_of_eq hs.fst rfl
  have hw : ContinuousAt (fun l => c' (s l).2) l₀ := (c'.continuousAt hbc).comp_of_eq hs.snd rfl
  have hφd : ∀ l v, (l, v) ∈ Ω →
      DifferentiableAt ℝ (fun z => e (F (z.1, c.symm z.2))) (l, v) :=
    fun l v h => (hφs.contDiffAt (hΩ.mem_nhds h)).differentiableAt (by simp)
  have hψd : ∀ l v, (l, v) ∈ Ω' →
      DifferentiableAt ℝ (fun z => e (G (z.1, c'.symm z.2))) (l, v) :=
    fun l v h => (hψs.contDiffAt (hΩ'.mem_nhds h)).differentiableAt (by simp)
  have hgood : ∀ᶠ l in 𝓝 l₀, (l, c (s l).1) ∈ Ω ∧ (l, c' (s l).2) ∈ Ω' ∧
      (s l).1 ∈ c.source ∧ (s l).2 ∈ c'.source ∧ F (l, (s l).1) = G (l, (s l).2) :=
    ((continuousAt_id.prodMk hv).eventually_mem (hΩ.mem_nhds hz₀)).and
      (((continuousAt_id.prodMk hw).eventually_mem (hΩ'.mem_nhds hz₀')).and
      ((hs.fst.eventually_mem (c.open_source.mem_nhds hac)).and
        ((hs.snd.eventually_mem (c'.open_source.mem_nhds hbc)).and hmeet)))
  -- each sign is read in the coordinates
  have hread : ∀ l, (l, c (s l).1) ∈ Ω → (l, c' (s l).2) ∈ Ω' → (s l).1 ∈ c.source →
      (s l).2 ∈ c'.source → F (l, (s l).1) = G (l, (s l).2) →
      Manifold.intersectionSign oA oB oM (fun y => F (l, y)) (fun y => G (l, y)) (s l).1 (s l).2 =
        Manifold.intersectionSign (Manifold.Orientation.ofModel 𝓘(ℝ, _) o₁)
          (Manifold.Orientation.ofModel 𝓘(ℝ, _) o₂) (Manifold.Orientation.ofModel 𝓘(ℝ, _) o₃)
          (fun v => e (F (l, c.symm v))) (fun w => e (G (l, c'.symm w)))
          (c (s l).1) (c' (s l).2) := by
    intro l h1 h2 h3 h4 h5
    have hev1 : (fun y => F (l, y)) ∘ c.symm =ᶠ[𝓝 (c (s l).1)]
        e.symm ∘ fun v => e (F (l, c.symm v)) := by
      filter_upwards [(hΩ.preimage (Continuous.prodMk_right l)).mem_nhds h1] with u hu
      exact (e.left_inv ((hΩi _).1 hu)).symm
    have hev2 : (fun y => G (l, y)) ∘ c'.symm =ᶠ[𝓝 (c' (s l).2)]
        e.symm ∘ fun w => e (G (l, c'.symm w)) := by
      filter_upwards [(hΩ'.preimage (Continuous.prodMk_right l)).mem_nhds h2] with u hu
      exact (e.left_inv ((hΩ'i _).1 hu)).symm
    have key := intersectionSign_eq_of_coordinates (oA := oA) (oB := oB) (oN := oM) hev1 hev2
      (by simp [c.left_inv h3, c'.left_inv h4, h5]) (ho₁ _) (ho₂ _) (ho₃ _)
      (hci.mdifferentiable (by simp) _) (hc'i.mdifferentiable (by simp) _)
      (hei.mdifferentiable (by simp) _)
      ((hF.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _)
      ((hG.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _)
      ((hφd l _ h1).comp _ ((differentiableAt_const l).prodMk differentiableAt_id)).mdifferentiableAt
      ((hψd l _ h2).comp _ ((differentiableAt_const l).prodMk differentiableAt_id)).mdifferentiableAt
    rw [c.left_inv h3, c'.left_inv h4] at key
    exact key
  obtain ⟨g1, g2, g3, g4, g5⟩ := hgood.self_of_nhds
  have hd₁ : DifferentiableAt ℝ (fun v => e (F (l₀, c.symm v))) (c (s l₀).1) :=
    (hφd l₀ _ g1).comp (c (s l₀).1) ((differentiableAt_const l₀).prodMk differentiableAt_id)
  have hd₂ : DifferentiableAt ℝ (fun w => e (G (l₀, c'.symm w))) (c' (s l₀).2) :=
    (hψd l₀ _ g2).comp (c' (s l₀).2) ((differentiableAt_const l₀).prodMk differentiableAt_id)
  have hbij : Bijective ((fderiv ℝ (fun v => e (F (l₀, c.symm v))) (c (s l₀).1)).coprod
      (fderiv ℝ (fun w => e (G (l₀, c'.symm w))) (c' (s l₀).2))) := by
    have hne := (hread l₀ g1 g2 g3 g4 g5).symm.trans_ne
      (Manifold.intersectionSign_ne_zero_iff.2 ⟨g5, ?_⟩)
    · have hb := (Manifold.intersectionSign_ne_zero_iff.1 hne).2
      rwa [Manifold.sumDeriv_model hd₁.hasFDerivAt hd₂.hasFDerivAt] at hb
    · exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [finrank_prod, hdim])).2 h, h⟩
  have hlim : Tendsto (fun l => (fderiv ℝ (fun v => e (F (l, c.symm v))) (c (s l).1)).coprod
      (fderiv ℝ (fun w => e (G (l, c'.symm w))) (c' (s l).2))) (𝓝 l₀)
      (𝓝 ((fderiv ℝ (fun v => e (F (l₀, c.symm v))) (c (s l₀).1)).coprod
        (fderiv ℝ (fun w => e (G (l₀, c'.symm w))) (c' (s l₀).2)))) := by
    have hc := (continuousOn_coprod_partial hΩ hΩ' hφs hψs).continuousAt
      (x := (l₀, c (s l₀).1, c' (s l₀).2))
      (((hΩ.preimage (by fun_prop)).inter (hΩ'.preimage (by fun_prop))).mem_nhds ⟨g1, g2⟩)
    exact (hc.comp_of_eq (continuousAt_id.prodMk (hv.prodMk hw)) rfl : ContinuousAt _ l₀)
  have hgd : ∀ᶠ l in 𝓝 l₀, DifferentiableAt ℝ (fun v => e (F (l, c.symm v))) (c (s l).1) ∧
      DifferentiableAt ℝ (fun w => e (G (l, c'.symm w))) (c' (s l).2) :=
    hgood.mono fun l hl =>
      ⟨(hφd l _ hl.1).comp _ ((differentiableAt_const l).prodMk differentiableAt_id),
        (hψd l _ hl.2.1).comp _ ((differentiableAt_const l).prodMk differentiableAt_id)⟩
  have hsign := eventually_intersectionSign_model_eq o₁ o₂ o₃
    (φ := fun l v => e (F (l, c.symm v))) (ψ := fun l w => e (G (l, c'.symm w)))
    (v := fun l => c (s l).1) (w := fun l => c' (s l).2)
    (φ₀ := fun v => e (F (l₀, c.symm v))) (ψ₀ := fun w => e (G (l₀, c'.symm w)))
    (hgood.mono fun l hl => by simp [c.left_inv hl.2.2.1, c'.left_inv hl.2.2.2.1, hl.2.2.2.2])
    (by simp [c.left_inv g3, c'.left_inv g4, g5]) (hgd.mono fun _ h => h.1)
    (hgd.mono fun _ h => h.2) hd₁ hd₂ hbij hlim
  filter_upwards [hsign, hgood] with l hl hl'
  rw [hread l hl'.1 hl'.2.1 hl'.2.2.1 hl'.2.2.2.1 hl'.2.2.2.2, hread l₀ g1 g2 g3 g4 g5, hl]

/-- **Meetings persist under small motions.**  The meetings of `F (l₀, ·)` and `G (l₀, ·)` in the
compact set `Q` are finitely many, and each moves continuously with the parameter to a transverse
meeting in `Q`; nearby parameters have no other meetings in `Q`. -/
theorem exists_meetings_germs [FiniteDimensional ℝ L] [T2Space A] [T2Space B] [T2Space M]
    (hF : ContMDiff (𝓘(ℝ, L).prod IA) IM ∞ F) (hG : ContMDiff (𝓘(ℝ, L).prod IB) IM ∞ G)
    (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EM) {l₀ : L} {Q : Set (A × B)}
    (hQ : IsCompact Q)
    (hmeet : ∀ p ∈ Q, F (l₀, p.1) = G (l₀, p.2) →
      Q ∈ 𝓝 p ∧ IA.IsInteriorPoint p.1 ∧ IB.IsInteriorPoint p.2 ∧
        IM.IsInteriorPoint (F (l₀, p.1)) ∧
        Surjective (Manifold.sumDeriv IA IB IM (fun y => F (l₀, y)) (fun y => G (l₀, y))
          p.1 p.2)) :
    ∃ (S : Finset (A × B)) (s : A × B → L → A × B),
      (∀ p, p ∈ S ↔ p ∈ Q ∧ F (l₀, p.1) = G (l₀, p.2)) ∧
      (∀ p ∈ S, ContinuousAt (s p) l₀ ∧ s p l₀ = p) ∧
      ∀ᶠ l in 𝓝 l₀, InjOn (fun p => s p l) S ∧
        {q | q ∈ Q ∧ F (l, q.1) = G (l, q.2)} = (fun p => s p l) '' S ∧
        ∀ p ∈ S, Surjective (Manifold.sumDeriv IA IB IM (fun y => F (l, y)) (fun y => G (l, y))
          (s p l).1 (s p l).2) := by
  set Q₀ := {p | p ∈ Q ∧ F (l₀, p.1) = G (l₀, p.2)} with hQ₀
  have hQ₀c : IsCompact Q₀ := hQ.inter_right (isClosed_eq
    (hF.continuous.comp (by fun_prop)) (hG.continuous.comp (by fun_prop)))
  have hgerm : ∀ p, p ∈ Q₀ → ∃ (t : L → A × B) (U : Set (A × B)),
      ContinuousAt t l₀ ∧ t l₀ = p ∧ U ∈ 𝓝 p ∧
      ∀ᶠ l in 𝓝 l₀, (F (l, (t l).1) = G (l, (t l).2) ∧
        Surjective (Manifold.sumDeriv IA IB IM (fun y => F (l, y)) (fun y => G (l, y))
          (t l).1 (t l).2)) ∧ ∀ q ∈ U, F (l, q.1) = G (l, q.2) → q = t l := by
    rintro ⟨a, b⟩ ⟨hp, hab⟩
    obtain ⟨-, ha, hb, hi, h⟩ := hmeet _ hp hab
    obtain ⟨t, ht, ht₀, hm, U, hU, hu⟩ := exists_meeting_germ hF hG hdim ha hb hi hab h
    exact ⟨t, U, ht, ht₀, hU, hm.and hu⟩
  rcases Q₀.eq_empty_or_nonempty with he | ⟨p₀, hp₀⟩
  · refine ⟨∅, fun p _ => p, fun p => ⟨fun h => absurd h (Finset.notMem_empty p),
      fun h => absurd (show p ∈ Q₀ from h) (by simp [he])⟩, by simp, ?_⟩
    have hev : ∀ᶠ l in 𝓝 l₀, ∀ q ∈ Q, F (l, q.1) ≠ G (l, q.2) :=
      hQ.eventually_forall_of_forall_eventually fun q hq =>
        (isOpen_ne_fun (hF.continuous.comp (by fun_prop)) (hG.continuous.comp (by fun_prop))).mem_nhds
          fun h => (he.subset (show q ∈ Q₀ from ⟨hq, h⟩) : q ∈ (∅ : Set _))
    filter_upwards [hev] with l hl
    refine ⟨by simp, ?_, by simp⟩
    simpa [eq_empty_iff_forall_notMem] using hl
  have : Nonempty (A × B) := ⟨p₀⟩
  choose! t U ht ht₀ hU hmU using hgerm
  obtain ⟨T, hTQ, hcover⟩ := hQ₀c.elim_nhds_subcover (fun p => interior (U p))
    fun p hp => interior_mem_nhds.2 (hU p hp)
  have hfin : Q₀.Finite := T.finite_toSet.subset fun q hq => by
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hcover hq)
    have hp' := (hmU p (hTQ p hp)).self_of_nhds.2 q (interior_subset hqp) hq.2
    rw [hp', ht₀ p (hTQ p hp)]
    exact hp
  refine ⟨hfin.toFinset, t, fun p => hfin.mem_toFinset,
    fun p hp => ⟨ht p (hfin.mem_toFinset.1 hp), ht₀ p (hfin.mem_toFinset.1 hp)⟩, ?_⟩
  have hinj : ∀ᶠ l in 𝓝 l₀, ∀ p ∈ Q₀, ∀ p' ∈ Q₀, p ≠ p' → t p l ≠ t p' l :=
    (hfin.eventually_all).2 fun p hp => (hfin.eventually_all).2 fun p' hp' => by
      by_cases hpp : p = p'
      · exact Eventually.of_forall fun _ h => absurd hpp h
      · exact (((ht p hp).prodMk (ht p' hp')).eventually_mem
          (isClosed_diagonal.isOpen_compl.mem_nhds
            (show (t p l₀, t p' l₀) ∉ diagonal (A × B) by
              rw [ht₀ p hp, ht₀ p' hp']; exact hpp))).mono fun l hl _ => hl
  have hrest : ∀ᶠ l in 𝓝 l₀, ∀ q ∈ Q \ ⋃ p ∈ Q₀, interior (U p), F (l, q.1) ≠ G (l, q.2) :=
    (hQ.diff (isOpen_biUnion fun _ _ => isOpen_interior)).eventually_forall_of_forall_eventually
      fun q hq => (isOpen_ne_fun (hF.continuous.comp (by fun_prop))
        (hG.continuous.comp (by fun_prop))).mem_nhds fun h =>
        hq.2 (mem_biUnion (show q ∈ Q₀ from ⟨hq.1, h⟩)
          (mem_interior_iff_mem_nhds.2 (hU q ⟨hq.1, h⟩)))
  have hin : ∀ᶠ l in 𝓝 l₀, ∀ p ∈ Q₀, t p l ∈ Q :=
    (hfin.eventually_all).2 fun p hp => (ht p hp).eventually_mem (by
      rw [ht₀ p hp]
      exact (hmeet p hp.1 hp.2).1)
  filter_upwards [hinj, hrest, hin, (hfin.eventually_all).2 hmU] with l hl₁ hl₂ hl₃ hl₄
  rw [hfin.coe_toFinset]
  refine ⟨fun p hp p' hp' h => by_contra fun hne => hl₁ p hp p' hp' hne h, ?_,
    fun p hp => (hl₄ p (hfin.mem_toFinset.1 hp)).1.2⟩
  ext q
  refine ⟨fun ⟨hq, hqe⟩ => ?_, ?_⟩
  · have hqU : q ∈ ⋃ p ∈ Q₀, interior (U p) := by_contra fun h => hl₂ q ⟨hq, h⟩ hqe
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 hqU
    exact ⟨p, hp, ((hl₄ p hp).2 q (interior_subset hqp) hqe).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hl₃ p hp, (hl₄ p hp).1.1⟩

end TopologicalFour
