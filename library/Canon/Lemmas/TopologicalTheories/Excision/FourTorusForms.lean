/-
Forms on the four-torus as functions on space.
-/
import Canon.Lemmas.TopologicalTheories.Excision.DivCurl
import Canon.Lemmas.TopologicalTheories.Excision.FourTorus
import Canon.Lemmas.TopologicalTheories.Excision.SkewTriples

/-!
# Forms on the four-torus

Forms on the four-torus with values in the trivial adjoint bundle are smooth periodic functions on
space with values in triples.

## Main results

* `FarTopology.Excision.FourTorus.isOneForm_formOf`, `FarTopology.Excision.FourTorus.exists_formOf`:
  the 1-forms.
* `FarTopology.Excision.FourTorus.valueOf_spec`, `FarTopology.Excision.FourTorus.exists_valueOf`:
  the pairs of a section and a self-dual 2-form.
-/

noncomputable section

namespace FarTopology.Excision.FourTorus

open scoped Manifold ContDiff Topology Matrix
open Set Filter
open InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel InstantonWeb.EmptyModel
open EllipticTorus (IsPeriodic IsSmoothPeriodic)

/-! ### Forms as periodic functions -/

/-- Quadruples of functions on space with values in triples. -/
abbrev Components : Type := Fin 4 → (Fin 4 → ℝ) → Fin 3 → ℝ

open Classical in
/-- The 1-form with the components `F`. -/
def formOf : Components →ₗ[ℝ] FrameOneForm torusAtlas where
  toFun F i z μ := if z ∈ torusAtlas.domain i then ofTriple (F μ z.ofLp) else 0
  map_add' F G := funext fun i => funext fun z => funext fun μ => by
    by_cases hz : z ∈ torusAtlas.domain i <;> simp [hz]
  map_smul' r F := funext fun i => funext fun z => funext fun μ => by
    by_cases hz : z ∈ torusAtlas.domain i <;> simp [hz, smul_zero_end]

open Classical in
/-- The section and self-dual 2-form with the components `g`. -/
def valueOf : Components →ₗ[ℝ] FrameZeroForm torusAtlas × FrameTwoForm torusAtlas where
  toFun g := (fun i z => if z ∈ torusAtlas.domain i then ofTriple (g 0 z.ofLp) else 0,
    fun i z μ ν => if z ∈ torusAtlas.domain i then
      ofTriple (sdMatrix (g 1 z.ofLp) (g 2 z.ofLp) (g 3 z.ofLp) μ ν) else 0)
  map_add' F G := Prod.ext
    (funext fun i => funext fun z => by by_cases hz : z ∈ torusAtlas.domain i <;> simp [hz])
    (funext fun i => funext fun z => funext fun μ => funext fun ν => by
      by_cases hz : z ∈ torusAtlas.domain i <;> simp [hz]
      fin_cases μ <;> fin_cases ν <;> simp [sdMatrix] <;> abel)
  map_smul' r F := Prod.ext
    (funext fun i => funext fun z => by
      by_cases hz : z ∈ torusAtlas.domain i <;> simp [hz, smul_zero_end])
    (funext fun i => funext fun z => funext fun μ => funext fun ν => by
      by_cases hz : z ∈ torusAtlas.domain i <;> simp [hz, smul_zero_end]
      fin_cases μ <;> fin_cases ν <;> simp [sdMatrix, smul_zero_end])

/-- The smooth periodic components. -/
def periodicComponents : Submodule ℝ Components where
  carrier := {F | IsSmoothPeriodic F}
  add_mem' hF hG k := ⟨fun x n => by simp [(hF k).1 x n, (hG k).1 x n], (hF k).2.add (hG k).2⟩
  zero_mem' _ := ⟨fun _ _ => rfl, contDiff_const⟩
  smul_mem' r _ hF k := ⟨fun x n => by simp [(hF k).1 x n], (hF k).2.const_smul r⟩

/-- Periodic functions take one value at lifts of one point. -/
theorem apply_lift {f : (Fin 4 → ℝ) → Fin 3 → ℝ} (hf : IsPeriodic f) {i j : torusAtlas.Index}
    {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4} (hl : torusAtlas.IsLift i j U ψ) {r : Coord 4}
    (hr : r ∈ U) : f (ψ r).ofLp = f r.ofLp := by
  choose n hn using exists_periods hl hr
  rw [show (ψ r).ofLp = r.ofLp + fun k => (n k : ℝ) from funext hn]
  exact hf _ n

/-- Smooth components are smooth on space. -/
theorem contDiff_ofLp {f : (Fin 4 → ℝ) → Fin 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun z : Coord 4 => ofTriple (f z.ofLp) :=
  ofTriple.contDiff.comp (hf.comp (EuclideanSpace.equiv (Fin 4) ℝ).contDiff)

/-- Smooth periodic components give a 1-form. -/
theorem isOneForm_formOf {F : Components} (hF : IsSmoothPeriodic F) :
    torusBundle.IsOneForm (formOf F) := by
  refine ⟨fun i μ => (contDiff_ofLp (hF μ).2).contDiffOn.congr fun z hz => if_pos hz,
    fun i z hz => funext fun μ => if_neg hz, fun i z μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  · dsimp [formOf]
    split_ifs
    exacts [star_ofTriple _, by rw [star_zero_end, neg_zero]]
  · have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simp [torusBundle, formOf, jacobian_lift hl hr, Matrix.one_apply, h1, h2,
      fun ν => apply_lift (hF ν).1 hl hr, zero_smul_end]

/-- The self-dual part of an antisymmetric form in flat coordinates. -/
theorem selfDual_matrix (v : FrameTwoForm torusAtlas) (i : torusAtlas.Index) (z : Coord 4)
    (ha : ∀ a b, v i z b a = -v i z a b) (μ ν : Fin 4) :
    selfDual torusMetric v i z μ ν = sdMatrix ((2 : ℝ)⁻¹ • (v i z 0 1 + v i z 2 3))
      ((2 : ℝ)⁻¹ • (v i z 0 2 - v i z 1 3)) ((2 : ℝ)⁻¹ • (v i z 0 3 + v i z 1 2)) μ ν := by
  have hd : ∀ a, v i z a a = 0 := fun a => by
    have h : (2 : ℝ) • v i z a a = 0 :=
      (two_smul ℝ (v i z a a)).trans (eq_neg_iff_add_eq_zero.1 (ha a a))
    exact ((smul_eq_zero (R := ℝ) (M := End3)).1 h).resolve_left two_ne_zero
  simp only [selfDual, torusMetric, Matrix.det_one, Real.sqrt_one, mul_one, det_arrangement,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, ite_smul, zero_smul_end, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  fin_cases μ <;> fin_cases ν <;>
    simp [sdMatrix, Fin.sum_univ_four, arrangementSign, zero_smul_end, smul_zero_end, hd, ha 0 1,
      ha 0 2, ha 0 3, ha 1 2, ha 1 3, ha 2 3] <;> module

/-- Smooth periodic components give a section and a self-dual 2-form. -/
theorem valueOf_spec {g : Components} (hg : IsSmoothPeriodic g) :
    torusBundle.IsZeroForm (valueOf g).1 ∧ torusBundle.IsTwoForm (valueOf g).2 ∧
      ∀ i, ∀ z ∈ torusAtlas.domain i, ∀ μ ν,
        selfDual torusMetric (valueOf g).2 i z μ ν = (valueOf g).2 i z μ ν := by
  refine ⟨⟨fun i => (contDiff_ofLp (hg 0).2).contDiffOn.congr fun z hz => if_pos hz,
      fun i z hz => if_neg hz, fun i z => ?_, fun i j U ψ hl r hr _ => ?_⟩,
    ⟨fun i μ ν => ?_, fun i z hz => funext fun μ => funext fun ν => if_neg hz,
      fun i z μ ν => ?_, fun i z μ ν => ?_, fun i j U ψ hl r hr _ μ ν => ?_⟩,
    fun i z hz μ ν => ?_⟩
  · dsimp [valueOf]
    split_ifs
    exacts [star_ofTriple _, by rw [star_zero_end, neg_zero]]
  · have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simp [torusBundle, valueOf, h1, h2, apply_lift (hg 0).1 hl hr]
  · refine ((contDiff_ofLp (f := fun x => sdMatrix (g 1 x) (g 2 x) (g 3 x) μ ν)
      ?_).contDiffOn).congr fun z hz => if_pos hz
    fin_cases μ <;> fin_cases ν <;> simp [sdMatrix] <;>
      first
        | exact contDiff_const
        | exact (hg _).2
        | exact (hg _).2.neg
  · dsimp [valueOf]
    split_ifs
    exacts [star_ofTriple _, by rw [star_zero_end, neg_zero]]
  · dsimp [valueOf]
    split_ifs
    exacts [by rw [sdMatrix_swap, map_neg], neg_zero.symm]
  · have h1 : r ∈ torusAtlas.domain i := hl.2.1 hr
    have h2 : ψ r ∈ torusAtlas.domain j := hl.2.2.1 hr
    simp [torusBundle, valueOf, jacobian_lift hl hr, Matrix.one_apply, h1, h2,
      fun k => apply_lift (hg k).1 hl hr, zero_smul_end]
  · rw [selfDual_matrix _ _ _ fun a b => by
      simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz]
      rw [sdMatrix_swap, map_neg]]
    simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz, ofTriple_sdMatrix]
    fin_cases μ <;> fin_cases ν <;> simp [sdMatrix] <;> module

/-- Charts related by periods carry equal components. -/
theorem oneForm_translate {u : FrameOneForm torusAtlas} (hu : torusBundle.IsOneForm u)
    {c c' z p : Coord 4} (hz : z ∈ Metric.ball c (1 / 4)) (hz' : z + p ∈ Metric.ball c' (1 / 4))
    (hp : ∀ k, ∃ n : ℤ, p k = n) : u c' (z + p) = u c z := by
  funext μ
  have hl : torusAtlas.IsLift c c'
      (Metric.ball c (1 / 4) ∩ (fun z => z + p) ⁻¹' Metric.ball c' (1 / 4)) (fun z => z + p) :=
    ⟨Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop)), inter_subset_left,
      fun _ hz => hz.2, by fun_prop, fun r _ => Manifold.FlatTorus.proj_eq_proj_iff.2 fun k => by
        obtain ⟨n, hn⟩ := hp k
        exact ⟨-n, by simp [hn]⟩⟩
  have h := hu.2.2.2 c c' _ _ hl z ⟨hz, hz'⟩ (isFree_empty _) μ
  simpa [torusBundle, jacobian_lift hl (r := z) ⟨hz, hz'⟩, Matrix.one_apply, zero_smul_end] using h

/-- Every 1-form has smooth periodic components. -/
theorem exists_formOf {u : FrameOneForm torusAtlas} (hu : torusBundle.IsOneForm u) :
    ∃ F, IsSmoothPeriodic F ∧ u = formOf F := by
  let e := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  have hG : ∀ (c z : Coord 4), z ∈ Metric.ball c (1 / 4) → u z z = u c z := fun c z hz => by
    simpa using oneForm_translate hu (c := c) (c' := z) (p := 0) hz
      (by simp) fun k => ⟨0, by simp⟩
  refine ⟨fun μ x => toTriple (u (e x) (e x) μ), fun μ => ⟨fun x n => ?_, ?_⟩, ?_⟩
  · have h := oneForm_translate hu (c := e x) (c' := e (x + fun k => (n k : ℝ))) (z := e x)
      (p := e fun k => (n k : ℝ)) (Metric.mem_ball_self (by norm_num))
      (by rw [← map_add]; exact Metric.mem_ball_self (by norm_num)) fun k => ⟨n k, rfl⟩
    rw [← map_add] at h
    exact congrArg toTriple (congrFun h μ)
  · refine ContDiff.comp ?_ e.contDiff (g := fun z : Coord 4 => toTriple (u z z μ))
    refine contDiff_iff_contDiffAt.2 fun c => ?_
    refine ContDiffAt.congr_of_eventuallyEq (f := fun z => toTriple (u c z μ))
      (toTriple.contDiff.contDiffAt.comp c
        ((hu.1 c μ).contDiffAt (Metric.ball_mem_nhds c (by norm_num)))) ?_
    filter_upwards [Metric.ball_mem_nhds c (show (0 : ℝ) < 1 / 4 by norm_num)] with z hz
    rw [hG c z hz]
  · funext c z μ
    by_cases hz : z ∈ torusAtlas.domain c
    · simp only [formOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz]
      show u c z μ = ofTriple (toTriple (u z z μ))
      rw [hG c z hz, ofTriple_toTriple (hu.2.2.1 c z μ)]
    · simp only [formOf, LinearMap.coe_mk, AddHom.coe_mk, if_neg hz]
      exact congrFun (hu.2.1 c z hz) μ

/-- The components of a value are determined by it. -/
theorem valueOf_injective : Function.Injective valueOf := by
  intro g g' h
  funext k x
  let z : Coord 4 := WithLp.toLp 2 x
  have hz : z ∈ torusAtlas.domain z := Metric.mem_ball_self (by norm_num)
  have h0 := congrFun (congrFun (congrArg Prod.fst h) z) z
  have h1 := fun ν => congrFun (congrFun (congrFun (congrFun (congrArg Prod.snd h) z) z) 0) ν
  simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz] at h0 h1
  have hi : Function.Injective ofTriple := Function.LeftInverse.injective toTriple_ofTriple
  fin_cases k
  · exact hi h0
  · exact hi (by simpa [sdMatrix] using h1 1)
  · exact hi (by simpa [sdMatrix] using h1 2)
  · exact hi (by simpa [sdMatrix] using h1 3)

/-- Values are those with smooth periodic components. -/
theorem exists_valueOf {v : FrameZeroForm torusAtlas × FrameTwoForm torusAtlas}
    (hv : torusBundle.IsZeroForm v.1) (hv' : torusBundle.IsTwoForm v.2)
    (hsd : ∀ i, ∀ z ∈ torusAtlas.domain i, ∀ μ ν,
      selfDual torusMetric v.2 i z μ ν = v.2 i z μ ν) :
    ∃ g, IsSmoothPeriodic g ∧ v = valueOf g := by
  obtain ⟨h0s, h0z, h0a, h0t⟩ := hv
  obtain ⟨h2s, h2z, h2a, h2n, h2t⟩ := hv'
  have hu : torusBundle.IsOneForm fun i z (k : Fin 4) =>
      ![v.1 i z, v.2 i z 0 1, v.2 i z 0 2, v.2 i z 0 3] k := by
    refine ⟨fun i k => ?_, fun i z hz => funext fun k => ?_, fun i z k => ?_,
      fun i j U ψ hl r hr hf k => ?_⟩
    · fin_cases k
      exacts [h0s i, h2s i 0 1, h2s i 0 2, h2s i 0 3]
    · fin_cases k <;> simp [h0z i z hz, h2z i z hz]
    · fin_cases k <;> simp [h0a, h2a]
    · have a0 := h0t i j U ψ hl r hr hf
      have a2 := fun ν => h2t i j U ψ hl r hr hf 0 ν
      simp [torusBundle, jacobian_lift hl hr, Matrix.one_apply, zero_smul_end] at a0 a2
      fin_cases k <;>
        simp [torusBundle, jacobian_lift hl hr, Matrix.one_apply, zero_smul_end, a0, a2]
  obtain ⟨g, hg, he⟩ := exists_formOf hu
  refine ⟨g, hg, Prod.ext (funext fun i => funext fun z => ?_)
    (funext fun i => funext fun z => funext fun μ => funext fun ν => ?_)⟩
  · simpa [formOf, valueOf] using congrFun (congrFun (congrFun he i) z) 0
  · by_cases hz : z ∈ torusAtlas.domain i
    · have e := fun k => congrFun (congrFun (congrFun he i) z) k
      simp only [formOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz] at e
      have t := fun a b => (hsd i z hz a b).symm.trans (selfDual_matrix v.2 i z (h2n i z) a b)
      simp only [valueOf, LinearMap.coe_mk, AddHom.coe_mk, if_pos hz, ofTriple_sdMatrix, ← e]
      have t1 : v.2 i z 0 1 = (2 : ℝ)⁻¹ • (v.2 i z 0 1 + v.2 i z 2 3) := t 0 1
      have t2 : v.2 i z 0 2 = (2 : ℝ)⁻¹ • (v.2 i z 0 2 - v.2 i z 1 3) := t 0 2
      have t3 : v.2 i z 0 3 = (2 : ℝ)⁻¹ • (v.2 i z 0 3 + v.2 i z 1 2) := t 0 3
      exact (t μ ν).trans (congr (congr (congr (congr (congrArg sdMatrix t1.symm) t2.symm)
        t3.symm) rfl) rfl)
    · simp [valueOf, hz, h2z i z hz]

end FarTopology.Excision.FourTorus

end
