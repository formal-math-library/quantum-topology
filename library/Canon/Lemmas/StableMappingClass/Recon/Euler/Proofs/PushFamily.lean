/-
The family of metrics and marks along an isotopy of a closed surface.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Diffeomorphisms
import Canon.Lemmas.StableMappingClass.Recon.Isothermal.Invariance
import Canon.Lemmas.StableMappingClass.Recon.Structures.MetricSimplices
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The torus of an isotopy

Let `k` be an isotopy of a surface from the identity to `F`, with `F` fixing a point, and `v` a
loop there.  The metrics from `g₀` to its pullback by `F`, with the points `(k t)⁻¹ (v s)`, are a
torus of curves with one mark.  It is homotopic, through the pullbacks of `g₀` by `k t`, to the
loop `s ↦ (g₀, v s)`: that is the whole effect of pushing the point.

## Main definitions

* `StableMappingClass.Recon.endsMetric`: the metrics from `g₀` to its pullback.
* `StableMappingClass.Recon.endsSimplex`: a simplex of them.

## Main results

* `StableMappingClass.Recon.exists_isotopy_homotopy`: the homotopy.
-/

open Set Function Filter HigherBord
open Real (smoothTransition)
open scoped Manifold ContDiff Topology Simplicial

noncomputable section

namespace StableMappingClass.Recon

open Classifying (simplexPoint contDiff_simplexPoint)

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X]

/-- The pullback along the identity. -/
theorem pullbackField_id (g : MetricField X) : pullbackField id g = g := by
  funext x
  ext u v
  show g x ((mfderiv (𝓡 2) (𝓡 2) (id : X → X) x : Plane →L[ℝ] Plane) u)
    ((mfderiv (𝓡 2) (𝓡 2) (id : X → X) x : Plane →L[ℝ] Plane) v) = g x u v
  rw [mfderiv_id]
  rfl

/-- The metrics from `g₀` to its pullback along `F`, with the area of `g₀`. -/
def endsMetric (g₀ : MetricField X) (F : X → X) (t : ℝ) : MetricField X :=
  normalise g₀ fun x => (1 - smoothTransition t) • g₀ x +
    smoothTransition t • pullbackField F g₀ x

/-- The metrics from those of `endsMetric` to the pullbacks along an isotopy. -/
def isotopyMetric (g₀ : MetricField X) (F : X → X) (k : ℝ → X → X) (w : ℝ × ℝ) :
    MetricField X :=
  normalise g₀ fun x => (1 - smoothTransition w.1) • ((1 - smoothTransition w.2) • g₀ x +
    smoothTransition w.2 • pullbackField F g₀ x) +
      smoothTransition w.1 • pullbackField (k w.2) g₀ x

/-- At the start of the homotopy they are the metrics between the ends. -/
theorem isotopyMetric_zero (g₀ : MetricField X) (F : X → X) (k : ℝ → X → X) (t : ℝ) :
    isotopyMetric g₀ F k (0, t) = endsMetric g₀ F t :=
  congrArg (normalise g₀) (funext fun x => by
    ext u v; simp only [add_apply, smul_apply, smul_eq_mul]; simp)

/-- At the end of the homotopy they are the pullbacks along the isotopy. -/
theorem isotopyMetric_one (g₀ : MetricField X) (F : X → X) (k : ℝ → X → X) (t : ℝ) :
    isotopyMetric g₀ F k (1, t) = normalise g₀ (pullbackField (k t) g₀) :=
  congrArg (normalise g₀) (funext fun x => by
    ext u v; simp only [add_apply, smul_apply, smul_eq_mul]; simp)

/-- They start at `g₀`. -/
theorem isotopyMetric_left (g₀ : MetricField X) (F : X → X) {k : ℝ → X → X} (hk0 : k 0 = id)
    (σ : ℝ) : isotopyMetric g₀ F k (σ, 0) = normalise g₀ g₀ :=
  congrArg (normalise g₀) (funext fun x => by
    ext u v; simp only [add_apply, smul_apply, smul_eq_mul]; simp [hk0, pullbackField_id]; ring)

/-- They end at the pullback along the end of the isotopy. -/
theorem isotopyMetric_right (g₀ : MetricField X) {F : X → X} {k : ℝ → X → X} (hk1 : k 1 = F)
    (σ : ℝ) : isotopyMetric g₀ F k (σ, 1) = normalise g₀ (pullbackField F g₀) :=
  congrArg (normalise g₀) (funext fun x => by
    ext u v; simp only [add_apply, smul_apply, smul_eq_mul]; simp [hk1]; ring)

/-- At height zero it is `g₀`. -/
theorem endsMetric_zero (g₀ : MetricField X) (F : X → X) :
    endsMetric g₀ F 0 = normalise g₀ g₀ :=
  congrArg (normalise g₀) (funext fun x => by
    ext u v; simp only [add_apply, smul_apply, smul_eq_mul]; simp)

/-- At height one it is the pullback. -/
theorem endsMetric_one (g₀ : MetricField X) (F : X → X) :
    endsMetric g₀ F 1 = normalise g₀ (pullbackField F g₀) :=
  congrArg (normalise g₀) (funext fun x => by
    ext u v; simp only [add_apply, smul_apply, smul_eq_mul]; simp)

variable [IsManifold (𝓡 2) ∞ X] {o : Manifold.Orientation (𝓡 2) X}

/-- Diffeomorphisms have injective differentials. -/
theorem injective_planeDeriv_of_mem_diffeoGroup {F : X ≃ₜ X}
    (hF : F ∈ Surface.diffeoGroup o (∅ : Set X)) (x : X) : Injective (planeDeriv F x) :=
  let D : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ X :=
    ⟨F.toEquiv, Surface.contMDiff_of_mem_diffeoGroup hF,
      Surface.contMDiff_symm_of_mem_diffeoGroup hF⟩
  (D.mfderivToContinuousLinearEquiv (by simp) x).injective

variable {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)

omit [IsManifold (𝓡 2) ∞ X] in
include hg₀ in
/-- The areas of `g₀` are positive. -/
theorem formDet_base_pos (x : X) : 0 < formDet (g₀ x) :=
  formDet_pos ((hg₀ ℝ).symm 0 trivial x) ((hg₀ ℝ).pos 0 trivial x)

variable {F : X ≃ₜ X} (hF : F ∈ Surface.diffeoGroup o (∅ : Set X))

include hg₀ hF in
/-- The metrics between the ends form a family. -/
theorem isMetricFamilyOn_endsMetric :
    IsMetricFamilyOn (univ : Set ℝ) (endsMetric g₀ F) :=
  (hg₀ ℝ).normalise ((hg₀ ℝ).convexCombination
    ((hg₀ ℝ).pullback isOpen_univ (f := fun (_ : ℝ) => (F : X → X))
      ((Surface.contMDiff_of_mem_diffeoGroup hF).comp contMDiff_snd).contMDiffOn
      fun _ _ => injective_planeDeriv_of_mem_diffeoGroup hF)
    smoothTransition.contDiff.contDiffOn (fun _ _ => smoothTransition.nonneg _)
    fun _ _ => smoothTransition.le_one _)

variable {k : ℝ → X ≃ₜ X} (hk : ∀ t, k t ∈ Surface.diffeoGroup o (∅ : Set X))
  (hks : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × X => k p.1 p.2)

include hg₀ hF hk hks in
/-- The metrics of the homotopy form a family. -/
theorem isMetricFamilyOn_isotopyMetric :
    IsMetricFamilyOn (univ : Set (ℝ × ℝ)) (isotopyMetric g₀ F fun t => k t) := by
  have h1 := (hg₀ (ℝ × ℝ)).pullback isOpen_univ (f := fun (_ : ℝ × ℝ) => (F : X → X))
    ((Surface.contMDiff_of_mem_diffeoGroup hF).comp contMDiff_snd).contMDiffOn
    fun _ _ => injective_planeDeriv_of_mem_diffeoGroup hF
  have h2 := (hg₀ (ℝ × ℝ)).pullback isOpen_univ (f := fun w : ℝ × ℝ => (k w.2 : X → X))
    (hks.comp (((contDiff_snd (n := ∞)).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)).contMDiffOn
    fun w _ => injective_planeDeriv_of_mem_diffeoGroup (hk w.2)
  exact (hg₀ (ℝ × ℝ)).normalise (((hg₀ (ℝ × ℝ)).convexCombination h1
    (smoothTransition.contDiff.comp contDiff_snd).contDiffOn (fun _ _ => smoothTransition.nonneg _)
    fun _ _ => smoothTransition.le_one _).convexCombination h2
    (smoothTransition.contDiff.comp contDiff_fst).contDiffOn (fun _ _ => smoothTransition.nonneg _)
    fun _ _ => smoothTransition.le_one _)

variable [T2Space X] [CompactSpace X]

omit [T2Space X] [CompactSpace X] in
include hg₀ hF in
/-- A simplex of metrics between the ends, along the barycentric combination of the heights. -/
theorem good_endsMetric {l : ℕ} (c : Fin (l + 1) → ℝ) :
    (metricClass g₀).good l fun x s => endsMetric g₀ F (∑ i, s.1 i * c i) x := by
  have hfam := isMetricFamilyOn_endsMetric hg₀ hF
  refine ⟨hfam.comp_param (σ := fun v => ∑ i, (simplexPoint v).1 i * c i) ?_ (mapsTo_univ _ _),
    fun x s => formDet_normalise (formDet_base_pos hg₀ x) ?_⟩
  · exact (ContDiff.sum fun i _ => (((contDiff_apply ℝ ℝ i).comp contDiff_simplexPoint)).mul
      contDiff_const).contDiffOn
  · have h := ((hg₀ ℝ).convexCombination
      ((hg₀ ℝ).pullback isOpen_univ (f := fun (_ : ℝ) => (F : X → X))
        ((Surface.contMDiff_of_mem_diffeoGroup hF).comp contMDiff_snd).contMDiffOn
        fun _ _ => injective_planeDeriv_of_mem_diffeoGroup hF)
      smoothTransition.contDiff.contDiffOn (fun _ _ => smoothTransition.nonneg _)
      fun _ _ => smoothTransition.le_one _)
    exact formDet_pos (h.symm (∑ i, s.1 i * c i) trivial x) (h.pos _ trivial x)

/-- A simplex of metrics between the ends. -/
def endsSimplex {l : ℕ} (c : Fin (l + 1) → ℝ) : (metricClass g₀).toSSet _⦋l⦌ :=
  ⟨fun x s => endsMetric g₀ F (∑ i, s.1 i * c i) x, good_endsMetric hg₀ hF c⟩

omit [T2Space X] [CompactSpace X] in
/-- An operator takes a simplex of metrics to that of the heights of its vertices. -/
theorem endsSimplex_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (c : Fin (d.unop.len + 1) → ℝ) :
    (metricClass g₀).toSSet.map θ (endsSimplex hg₀ hF c) =
      endsSimplex hg₀ hF (c ∘ θ.unop.toOrderHom) := by
  refine Subtype.ext (funext fun x => funext fun s => ?_)
  show endsMetric g₀ F (∑ i, (ExtSimplex.map θ.unop.toOrderHom s).1 i * c i) x =
    endsMetric g₀ F (∑ i, s.1 i * c (θ.unop.toOrderHom i)) x
  refine congrArg (fun r => endsMetric g₀ F r x) ?_
  rw [ExtSimplex.map_val]
  simp only [ExtSimplex.pushforward, ContinuousLinearMap.pi_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_mul]
  classical
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => {θ.unop.toOrderHom j})]
  · simp
  · intro i j
    simp [eq_comm]

variable {Y : Type} [TopologicalSpace Y] {m : ∀ g : MetricField X, IsMetric g → X → Y}
  (hinv : ∀ {g g' : MetricField X} (hg : IsMetric g) (hg' : IsMetric g') (f : X ≃ₜ X),
    IsConformal o o g g' f → ∀ x, m g hg x = m g' hg' (f x))
  (hcont : ∀ {P : Type} [TopologicalSpace P] (g : P → MetricField X) (hmet : ∀ p, IsMetric (g p)),
    (∀ x₀, ContinuousOn (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
      (univ ×ˢ (extChartAt (𝓡 2) x₀).target)) →
    ∀ c : C(P, X), Continuous fun p => m (g p) (hmet p) (c p))

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [TopologicalSpace Y] in
/-- The value at equal metrics and points is the same. -/
theorem apply_congr_metric {g g' : MetricField X} (e : g = g') {hg : IsMetric g}
    {hg' : IsMetric g'} {x x' : X} (hx : x = x') : m g hg x = m g' hg' x' := by
  subst e hx
  rfl

omit [T2Space X] [CompactSpace X] [TopologicalSpace Y] in
include hg₀ hinv in
/-- An invariant function of a metric and a point takes the value at a pullback of `g₀` at the
image. -/
theorem apply_normalise_pullback {f : X ≃ₜ X} (hf : f ∈ Surface.diffeoGroup o (∅ : Set X))
    {g : MetricField X} {hg : IsMetric g} (e : g = normalise g₀ (pullbackField f g₀))
    (hm₀ : IsMetric g₀) (x : X) : m g hg x = m g₀ hm₀ (f x) := by
  subst e
  refine hinv _ _ f ⟨(Surface.contMDiff_of_mem_diffeoGroup hf).of_le (by simp), hf.1.1.2.2,
    fun y => ⟨_, Real.sqrt_pos.2 (div_pos (formDet_base_pos hg₀ y) ?_), rfl⟩⟩ x
  exact formDet_pos (fun u v => (hg₀ ℝ).symm 0 trivial _ _ _) fun u hu =>
    (hg₀ ℝ).pos 0 trivial _ _ fun h0 =>
      hu (injective_planeDeriv_of_mem_diffeoGroup hf y (h0.trans (map_zero _).symm))

omit [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X] [T2Space X]
  [CompactSpace X] in
/-- A family over the unit interval with equal ends, depending on a second time through its
fractional part, repeats to a doubly periodic one. -/
theorem exists_doublyPeriodic (h : ℝ → ℝ → ℝ → Y)
    (hc : Continuous fun w : (ℝ × ℝ) × ℝ => h w.1.1 w.2 (Int.fract w.1.2))
    (h01 : ∀ σ s, h σ 0 s = h σ 1 s) :
    ∃ H : C(ℝ × (ℝ × ℝ), Y), (∀ σ t s, H (σ, (t + 1, s)) = H (σ, (t, s))) ∧
      (∀ σ t s, H (σ, (t, s + 1)) = H (σ, (t, s))) ∧
      (∀ σ t s, H (σ, (t, s)) = h σ (Int.fract t) (Int.fract s)) ∧
      ∀ σ (t : unitInterval) s, H (σ, ((t : ℝ), s)) = h σ t (Int.fract s) := by
  have hH := (hc.continuousOn (s := univ ×ˢ Icc 0 1)).comp_fract'
    (f := fun (a : ℝ × ℝ) (t : ℝ) => h a.1 t (Int.fract a.2)) fun a => h01 _ _
  refine ⟨⟨_, hH.comp ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
    (continuous_fst.comp continuous_snd))⟩, fun σ t s => ?_, fun σ t s => ?_, fun σ t s => rfl,
    fun σ t s => ?_⟩
  · simp only [ContinuousMap.coe_mk, comp_apply, Int.fract_add_one]
  · simp only [ContinuousMap.coe_mk, comp_apply, Int.fract_add_one]
  · show h σ (Int.fract (t : ℝ)) (Int.fract s) = _
    rcases t.2.2.eq_or_lt with e | e
    · rw [e, Int.fract_one, h01]
    · rw [Int.fract_eq_self.2 ⟨t.2.1, e⟩]

include hg₀ hF hk hks hinv hcont in
/-- **The torus of an isotopy contracts to a circle**: a doubly periodic family from the metrics
between the ends, with the points carried back along the isotopy, to a loop of points on `g₀`. -/
theorem exists_isotopy_homotopy (hk0 : k 0 = 1) (hk1 : k 1 = F) {p : X} (v : Path p p) :
    ∃ (H : C(ℝ × (ℝ × ℝ), Y)) (ℓ : C(ℝ, Y)),
      (∀ σ t s, H (σ, (t + 1, s)) = H (σ, (t, s))) ∧
      (∀ σ t s, H (σ, (t, s + 1)) = H (σ, (t, s))) ∧ (∀ t s, H (1, (t, s)) = ℓ s) ∧
      ∀ t s : unitInterval, H (0, ((t : ℝ), (s : ℝ))) = m (endsMetric g₀ F t)
        ((isMetricFamilyOn_endsMetric hg₀ hF).isMetric trivial) ((k t).symm (v s)) := by
  have hfam := isMetricFamilyOn_isotopyMetric hg₀ hF hk hks
  have hm₀ : IsMetric g₀ := hg₀ ℝ
  have hv : Continuous fun s : ℝ => v.extend (Int.fract s) :=
    v.continuous_extend.continuousOn.comp_fract'' (by simp)
  have hsymm : Continuous fun w : X × ℝ => (k w.2).symm w.1 :=
    StableMappingClass.Classifying.continuous_symm_family
      (hks.continuous.comp (continuous_snd.prodMk continuous_fst))
  let h : ℝ → ℝ → ℝ → Y := fun σ t s =>
    m (isotopyMetric g₀ F (fun t => k t) (σ, t)) (hfam.isMetric trivial)
      ((k t).symm (v.extend s))
  have hh : Continuous fun w : (ℝ × ℝ) × ℝ => h w.1.1 w.2 (Int.fract w.1.2) := by
    refine hcont (fun w : (ℝ × ℝ) × ℝ => isotopyMetric g₀ F (fun t => k t) (w.1.1, w.2))
      (fun w => hfam.isMetric trivial) (fun x₀ => ?_)
      ⟨fun w => (k w.2).symm (v.extend (Int.fract w.1.2)),
        hsymm.comp ((hv.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)⟩
    have hp : Continuous fun w : ((ℝ × ℝ) × ℝ) × Plane => ((w.1.1.1, w.1.2), w.2) := by fun_prop
    exact ContinuousOn.comp
      (g := fun w : (ℝ × ℝ) × Plane =>
        metricInChart (isotopyMetric g₀ F (fun t => k t) w.1) x₀ w.2)
      (f := fun w : ((ℝ × ℝ) × ℝ) × Plane => ((w.1.1.1, w.1.2), w.2))
      (hfam.contDiffOn x₀).continuousOn hp.continuousOn fun w hw => ⟨trivial, hw.2⟩
  have h01 : ∀ σ s, h σ 0 s = h σ 1 s := fun σ s => by
    have e0 : isotopyMetric g₀ F (fun t => k t) (σ, (0 : ℝ)) = g₀ :=
      (isotopyMetric_left g₀ F (k := fun t => k t) (by funext x; simp [hk0]) σ).trans
        (normalise_eq_self (formDet_base_pos hg₀) fun _ => rfl)
    have e1 : isotopyMetric g₀ F (fun t => k t) (σ, (1 : ℝ)) =
        normalise g₀ (pullbackField F g₀) :=
      isotopyMetric_right g₀ (by simp [hk1]) σ
    simp only [h]
    rw [apply_congr_metric (m := m) e0 (hg' := hm₀) rfl,
      apply_normalise_pullback hg₀ hinv hF e1 hm₀, hk0, hk1, Homeomorph.apply_symm_apply]
    rfl
  obtain ⟨H, H₁, H₂, Hf, HI⟩ := exists_doublyPeriodic h hh h01
  refine ⟨H, ⟨fun s => m g₀ hm₀ (v.extend (Int.fract s)), ?_⟩, H₁, H₂, fun t s => ?_,
    fun t s => ?_⟩
  · exact hcont (fun _ : ℝ => g₀) (fun _ => hm₀) (fun x₀ =>
      ContinuousOn.comp (g := fun w : ℝ × Plane => metricInChart g₀ x₀ w.2) (f := id)
        (hm₀.contDiffOn x₀).continuousOn continuous_id.continuousOn fun _ hw => hw) ⟨_, hv⟩
  · rw [Hf]
    simp only [h, ContinuousMap.coe_mk]
    have e := isotopyMetric_one g₀ F (fun t => k t) (Int.fract t)
    rw [apply_normalise_pullback hg₀ hinv (hk (Int.fract t)) e hm₀,
      Homeomorph.apply_symm_apply]
  · rw [HI]
    refine apply_congr_metric (isotopyMetric_zero g₀ F _ _) (congrArg _ ?_)
    rcases s.2.2.eq_or_lt with e | e
    · rw [show s = 1 from Subtype.ext e]
      simp
    · rw [Int.fract_eq_self.2 ⟨s.2.1, e⟩, v.extend_apply s.2]

end StableMappingClass.Recon
