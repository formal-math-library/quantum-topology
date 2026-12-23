/-
The class of a curve with one more point that may meet the marks.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionCommutes
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.SectionLaws
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Limit
import Canon.Lemmas.StableMappingClass.Recon.Pinching.Continuity

/-!
# A moving point

A metric, marks and one further point of a surface give a curve with one more mark, or the section
at a mark when the point is that mark.  This class depends continuously on the three, with no
condition on the point, and forgetting the point gives the curve of the metric and the marks.

## Main definitions

* `StableMappingClass.Recon.pointClass`: the class.

## Main results

* `StableMappingClass.Recon.continuous_pointClass`: it is continuous.
* `StableMappingClass.Recon.forgetClass_pointClass`: forgetting the point.
* `StableMappingClass.Recon.forgetClass_moduliSection`: sections are right inverses of forgetting.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold
open StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

/-- **Sections are right inverses of forgetting**, on the spaces of stable curves. -/
theorem forgetClass_moduliSection {g m : ℕ} (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (pt : StableNodalCurve.Moduli 0 3) (x : StableNodalCurve.Moduli g (m + 1)) :
    forgetClass h (moduliSection g i pt x) = x := by
  obtain ⟨B, hB, hBc, hB0⟩ := exists_threePointedSphere
  have := subsingleton_moduli_zero_three
  rw [Subsingleton.elim pt (.mk B)]
  change forgetClass h (relabelMap g (Equiv.swap i.castSucc (Fin.last m).castSucc)
    (glueSepMap (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
      (relabelMap g (Equiv.swap i (Fin.last m)) x, .mk B))) = x
  rw [← extendPerm_swap, forgetClass_relabelMap_extendPerm]
  obtain ⟨C, hC⟩ := exists_mk_eq (relabelMap g (Equiv.swap i (Fin.last m)) x)
  rw [← hC, forgetClass_glueSepMap_sphere h C hB hBc hB0, hC, ← relabelMap_mul,
    Equiv.swap_mul_self, relabelMap_one]

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X] {k n : ℕ} (o : Manifold.Orientation (𝓡 2) X)

/-- A curve of a metric and marks has no pairs of points. -/
theorem isPresented_structCurve {g : MetricField X} (hg : IsMetric g)
    (hgen : Surface.genus X = k) {m : Fin n → X} (hm : Injective m) (hst : 3 ≤ 2 * k + n) :
    IsPresented (structCurve o hg hgen m hm hst) ∅ (toIsothermal o hg ∘ m) := by
  refine ⟨biholRefl _, ?_, fun _ => rfl⟩
  rw [image_empty, eq_comm, eq_empty_iff_forall_notMem]
  rintro _ ⟨j, rfl⟩
  exact Fin.elim0 j

open Classical in
/-- The class of the curve of a metric, marks and one more point `x`: the curve with `x` as last
mark, or, for `x` a mark, the section at it. -/
def pointClass {g : MetricField X} (hg : IsMetric g) (hgen : Surface.genus X = k)
    {m : Fin (n + 1) → X} (hm : Injective m) (hst : 3 ≤ 2 * k + (n + 1))
    (pt : StableNodalCurve.Moduli 0 3) (x : X) : StableNodalCurve.Moduli k (n + 2) :=
  if h : x ∈ range m then
    moduliSection k h.choose pt (StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst))
  else StableNodalCurve.Moduli.mk
    (structCurve o hg hgen (Fin.snoc m x) (Fin.snoc_injective_of_injective hm h) (by omega))

variable {o}

/-- At a mark the class is the section. -/
theorem pointClass_of_eq {g : MetricField X} {hg : IsMetric g} {hgen : Surface.genus X = k}
    {m : Fin (n + 1) → X} {hm : Injective m} {hst : 3 ≤ 2 * k + (n + 1)}
    {pt : StableNodalCurve.Moduli 0 3} {x : X} {i : Fin (n + 1)} (hx : m i = x) :
    pointClass o hg hgen hm hst pt x =
      moduliSection k i pt (StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst)) := by
  rw [pointClass, dif_pos ⟨i, hx⟩]
  congr
  exact hm ((⟨i, hx⟩ : x ∈ range m).choose_spec.trans hx.symm)

/-- Off the marks it is the curve with one more mark. -/
theorem pointClass_of_notMem {g : MetricField X} {hg : IsMetric g} {hgen : Surface.genus X = k}
    {m : Fin (n + 1) → X} {hm : Injective m} {hst : 3 ≤ 2 * k + (n + 1)}
    {pt : StableNodalCurve.Moduli 0 3} {x : X} (hx : x ∉ range m) :
    pointClass o hg hgen hm hst pt x = StableNodalCurve.Moduli.mk
      (structCurve o hg hgen (Fin.snoc m x) (Fin.snoc_injective_of_injective hm hx) (by omega)) :=
  dif_neg hx

/-- Forgetting the last of the marks of a curve of a metric. -/
theorem forgetClass_mk_structCurve {g : MetricField X} (hg : IsMetric g)
    (hgen : Surface.genus X = k) {m : Fin (n + 1) → X} (hm : Injective m)
    (hst : 3 ≤ 2 * k + (n + 1)) (h : 2 < 2 * k + n) :
    forgetClass h (StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst)) =
      StableNodalCurve.Moduli.mk (structCurve o hg hgen (m ∘ Fin.castSucc)
        (hm.comp (Fin.castSucc_injective n)) (by omega)) := by
  refine forgetClass_eq h ⟨id, mdifferentiable_id, (Homeomorph.refl _).isOpenEmbedding,
    Or.inl ⟨surjective_id, ?_, fun _ => rfl⟩⟩
  ext e
  exact ⟨fun ⟨j, _⟩ => Fin.elim0 j, fun ⟨_, ⟨j, _⟩, _⟩ => Fin.elim0 j⟩

/-- **Forgetting the point gives the curve of the metric and the marks.** -/
theorem forgetClass_pointClass {g : MetricField X} (hg : IsMetric g)
    (hgen : Surface.genus X = k) {m : Fin (n + 1) → X} (hm : Injective m)
    (hst : 3 ≤ 2 * k + (n + 1)) (pt : StableNodalCurve.Moduli 0 3) (x : X)
    (h : 2 < 2 * k + (n + 1)) :
    forgetClass h (pointClass o hg hgen hm hst pt x) =
      StableNodalCurve.Moduli.mk (structCurve o hg hgen m hm hst) := by
  by_cases hx : x ∈ range m
  · obtain ⟨i, hi⟩ := hx
    rw [pointClass_of_eq hi, forgetClass_moduliSection]
  rw [pointClass_of_notMem hx, forgetClass_mk_structCurve hg hgen _ _ h]
  congr 1
  simp only [Fin.snoc_comp_castSucc]

/-- **The class depends continuously on the metric, the marks and the point**, which may run into
a mark. -/
theorem continuous_pointClass (o : Manifold.Orientation (𝓡 2) X) {P : Type*} [TopologicalSpace P]
    {g : P → MetricField X}
    (hg : ∀ x₀, ContinuousOn (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target))
    (hmet : ∀ p, IsMetric (g p)) (hgen : Surface.genus X = k) {m : P → Fin (n + 1) → X}
    (hm : Continuous m) (hinj : ∀ p, Injective (m p)) (hst : 3 ≤ 2 * k + (n + 1))
    (pt : StableNodalCurve.Moduli 0 3) {z : P → X} (hz : Continuous z) :
    Continuous fun p => pointClass o (hmet p) hgen (hinj p) hst pt (z p) := by
  set F : P → StableNodalCurve.Moduli k (n + 2) := fun p =>
    pointClass o (hmet p) hgen (hinj p) hst pt (z p) with hF
  have hmj : ∀ j, Continuous fun p => m p j := fun j => (continuous_apply j).comp hm
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  by_cases h₀ : z p₀ ∈ range (m p₀)
  swap
  · -- off the marks
    set U : Set P := {p | z p ∉ range (m p)}
    have hU : IsOpen U := by
      rw [show U = ⋂ j, {p | m p j ≠ z p} by ext; simp [U]]
      exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (hmj j) hz
    have hg' : ∀ x₀, ContinuousOn (fun w : U × Plane => metricInChart (g w.1) x₀ w.2)
        (univ ×ˢ (extChartAt (𝓡 2) x₀).target) := fun x₀ =>
      ContinuousOn.comp (g := fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
        (f := fun w : U × Plane => ((w.1 : P), w.2)) (hg x₀)
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun w hw => ⟨trivial, hw.2⟩
    have hc : Continuous fun p : U => F p := by
      refine (continuous_mk_structCurve o (g := fun p : U => g p) hg' (fun p => hmet p) hgen
        (m := fun p : U => (Fin.snoc (m p) (z p) : Fin (n + 2) → X))
        ((hm.comp continuous_subtype_val).finSnoc (A := fun _ => X)
          (hz.comp continuous_subtype_val))
        (fun p => Fin.snoc_injective_of_injective (hinj p) p.2) (by omega)).congr
        fun p => (pointClass_of_notMem p.2).symm
    exact (continuousOn_iff_continuous_domRestrict.2 hc).continuousAt (hU.mem_nhds h₀)
  -- at a mark
  obtain ⟨i, hi⟩ := h₀
  have hF₀ : F p₀ = moduliSection k i pt
      (StableNodalCurve.Moduli.mk (structCurve o (hmet p₀) hgen (m p₀) (hinj p₀) hst)) :=
    pointClass_of_eq hi
  set S : Set P := {p | m p i = z p} with hS
  change Tendsto F (𝓝 p₀) (𝓝 (F p₀))
  rw [← nhdsWithin_univ p₀, ← union_compl_self S, nhdsWithin_union, tendsto_sup, hF₀]
  refine ⟨?_, ?_⟩
  · refine Tendsto.congr' (eventually_nhdsWithin_of_forall fun p hp => (pointClass_of_eq hp).symm)
      ?_
    exact (((moduliSection k i pt).continuous.comp
      (continuous_mk_structCurve o hg hmet hgen hm hinj hst)).tendsto p₀).mono_left
        nhdsWithin_le_nhds
  -- the point runs into the mark: carry the marks back to those at `p₀`
  obtain ⟨G, hG, hmove⟩ := exists_markFamily (I := 𝓡 2) (hinj p₀)
    fun j => BoundarylessManifold.isInteriorPoint
  choose Φ hΦ hor using hG.exists_diffeomorph
  set v : P → Fin (n + 1) → Plane := fun p j =>
    extChartAt (𝓡 2) (m p₀ j) (m p j) - extChartAt (𝓡 2) (m p₀ j) (m p₀ j)
  have hv : ContinuousAt v p₀ := continuousAt_pi.2 fun j =>
    (ContinuousAt.comp_of_eq (g := extChartAt (𝓡 2) (m p₀ j)) (f := fun p => m p j)
      (continuousAt_extChartAt _) (hmj j).continuousAt rfl).sub continuousAt_const
  have hv0 : v p₀ = 0 := funext fun j => sub_self _
  set good : Set P := {p | (∀ j, G (v p) (m p₀ j) = m p j) ∧ z p ∉ range (m p)}
  have hgood : good ∈ 𝓝[Sᶜ] p₀ := by
    have hne : ∀ᶠ p in 𝓝 p₀, ∀ j, j ≠ i → m p j ≠ z p := eventually_all.2 fun j => by
      by_cases hj : j = i
      · exact Eventually.of_forall fun _ h => absurd hj h
      · exact ((isOpen_ne_fun (hmj j) hz).eventually_mem
          (show m p₀ j ≠ z p₀ from fun h => hj (hinj p₀ (h.trans hi.symm)))).mono
            fun p hp _ => hp
    filter_upwards [nhdsWithin_le_nhds (hm.continuousAt.eventually hmove),
      nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with p hp hp' hpS
    refine ⟨hp, ?_⟩
    rintro ⟨j, hj⟩
    rcases eq_or_ne j i with rfl | hji
    exacts [hpS hj, hp' j hji hj]
  refine Tendsto.mono_left ?_ (nhdsWithin_le_of_mem hgood)
  have hlim : 𝓝[good] p₀ = map ((↑) : good → P) (comap (↑) (𝓝 p₀)) := by
    rw [map_comap, Subtype.range_coe]
    rfl
  rw [hlim, tendsto_map'_iff]
  set w : good → X := fun p => (Φ (v p)).symm (z p) with hw
  have hwz : ∀ p, G (v p.1) (w p) = z p := fun p => by
    rw [← hΦ]
    exact (Φ (v p)).apply_symm_apply _
  have hwlim : Tendsto w (comap (↑) (𝓝 p₀)) (𝓝 (m p₀ i)) := by
    refine tendsto_nhds.2 fun N hN hiN => tendsto_comap.eventually (p := fun p =>
      ∀ y ∈ Nᶜ, G (v p) y ≠ z p) ?_ |>.mono fun p hp => not_not.1 fun hc => hp _ hc (hwz p)
    refine hN.isClosed_compl.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    have hGc : ContinuousAt (fun q : P × X => G (v q.1) q.2) (p₀, y) :=
      ContinuousAt.comp_of_eq (f := fun q : P × X => (v q.1, q.2))
        hG.contMDiff.continuous.continuousAt
        ((hv.comp (f := Prod.fst) (x := (p₀, y)) continuousAt_fst).prodMk continuousAt_snd) rfl
    have hzc : ContinuousAt (fun q : P × X => z q.1) (p₀, y) :=
      (hz.comp continuous_fst).continuousAt
    refine (hGc.prodMk hzc).eventually (p := fun q : X × X => q.1 ≠ q.2)
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem ?_)
    change G (v p₀) y ≠ z p₀
    rw [hv0, hG.zero, ← hi]
    exact fun h => hy (h ▸ hiN)
  have hwinj : ∀ p, Injective (Fin.snoc (m p₀) (w p) : Fin (n + 2) → X) := fun p => by
    refine Fin.snoc_injective_of_injective (hinj p₀) ?_
    rintro ⟨j, hj⟩
    exact p.2.2 ⟨j, by rw [← p.2.1 j, hj, hwz]⟩
  have hsinj : ∀ p : good, Injective (Fin.snoc (m p.1) (z p.1) : Fin (n + 2) → X) := fun p =>
    Fin.snoc_injective_of_injective (hinj p) p.2.2
  have hst' : 3 ≤ 2 * k + (n + 2) := by omega
  have hne : ∀ p, w p ≠ m p₀ i := fun p h =>
    p.2.2 ⟨i, by rw [← p.2.1 i, ← h, hwz]⟩
  have key : Tendsto (fun p : good => StableNodalCurve.Moduli.mk
      (structCurve o (hmet p₀) hgen _ (hwinj p) hst')) (comap (↑) (𝓝 p₀))
      (𝓝 (moduliSection k i pt (StableNodalCurve.Moduli.mk
        (structCurve o (hmet p₀) hgen (m p₀) (hinj p₀) hst)))) := by
    refine tendsto_mk_of_collision (C := structCurve o (hmet p₀) hgen (m p₀) (hinj p₀) hst) rfl i
      pt (w := fun p => toIsothermal o (hmet p₀) (w p))
      (tendsto_nhdsWithin_iff.2 ⟨((toIsothermal o (hmet p₀)).continuous.tendsto _).comp hwlim,
        Eventually.of_forall fun p => (toIsothermal o (hmet p₀)).injective.ne (hne p)⟩)
      (Eventually.of_forall fun p => ?_)
    change IsPresented _ ∅ (Fin.snoc (toIsothermal o (hmet p₀) ∘ m p₀) _)
    rw [← Fin.comp_snoc]
    exact isPresented_structCurve o (hmet p₀) hgen (hwinj p) hst'
  obtain ⟨C₀, hC₀⟩ := exists_mk_eq (moduliSection k i pt
    (StableNodalCurve.Moduli.mk (structCurve o (hmet p₀) hgen (m p₀) (hinj p₀) hst)))
  rw [← hC₀] at key ⊢
  refine Tendsto.congr (fun p => (pointClass_of_notMem p.2.2).symm)
    (tendsto_mk_iff.2 fun K ε hK hd hε => ?_)
  set δ := min (ε / 4) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) one_half_pos
  have hδ₁ : δ ≤ ε / 4 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 2 := min_le_right _ _
  filter_upwards [tendsto_mk_iff.1 key K δ hK hd hδ, tendsto_comap.eventually
    (eventually_forms_close hg ((hmet p₀).pos 0 trivial) hG hv hv0 hδ)] with p hp hclose
  obtain ⟨K', -, -, hcomp⟩ := exists_isDeformationWithin_comp hp hK hd
  have hdef := isDeformationWithin_structCurve (hmet p₀) (hmet p.1) hgen (hwinj p) (hsinj p) hst'
    (Φ (v p)) (hor (v p) o) (fun j => by
      rw [hΦ]
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_last, hwz]
      | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, p.2.1])
    hδ.le (by rw [hΦ]; exact hclose) K'
  refine (hcomp δ _ hdef (by nlinarith)).mono Subset.rfl ?_
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul hδ₂ hδ₂ hδ.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end StableMappingClass.Recon
