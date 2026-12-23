/-
Fibred charts of a holomorphic submersion with one-dimensional fibres.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Fibred charts

Near every point a holomorphic submersion `π` whose source has one dimension more than its target
has a holomorphic chart with values in pairs whose second entry is `π`.  Shifted by a holomorphic
function of the base and scaled, such charts give coordinates `(z, b)` on products of the unit
disc and a ball round a base point, with any given section as `z = 0`.

## Main results

* `StableMappingClass.Moduli.exists_fibredChart`
* `StableMappingClass.Moduli.exists_discChart`
* `StableMappingClass.Moduli.exists_sectionDiscChart`
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
  {E : Type*} [TopologicalSpace E] [ChartedSpace V E] [IsManifold 𝓘(ℂ, V) ω E] {π : E → P}

/-- A fibred chart at a point of a submersion. -/
theorem exists_fibredChart {U : Set E} (hU : IsOpen U) (hπ : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, P) π U)
    {x : E} (hx : x ∈ U) (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π x))
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) :
    ∃ Φ : OpenPartialHomeomorph E (ℂ × P), x ∈ Φ.source ∧ Φ.source ⊆ U ∧ Φ x = (0, π x) ∧
      (∀ y ∈ Φ.source, (Φ y).2 = π y) ∧
      MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Φ Φ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Φ.symm Φ.target := by
  have := FiniteDimensional.complete ℂ V
  have := FiniteDimensional.complete ℂ (ℂ × P)
  set c := chartAt V x with hc
  have hxc : x ∈ c.source := mem_chart_source V x
  set W := c.target ∩ c.symm ⁻¹' U
  have hW : IsOpen W := c.isOpen_inter_preimage_symm hU
  set q : V → P := π ∘ c.symm
  have hq : DifferentiableOn ℂ q W := mdifferentiableOn_iff_differentiableOn.1
    (hπ.comp (((contMDiffOn_chart_symm (n := ω) (x := x)).mdifferentiableOn (by simp)).mono
      inter_subset_left) fun _ h => h.2)
  have hw : c x ∈ W := ⟨c.map_source hxc, by simpa [c.left_inv hxc] using hx⟩
  have hder : mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π x = fderiv ℂ q (c x) := by
    rw [((hπ x hx).mdifferentiableAt (hU.mem_nhds hx)).mfderiv]
    simp [writtenInExtChartAt, q, hc, fderivWithin_univ, chartAt_self_eq]
    rfl
  set A := fderiv ℂ q (c x) with hA_def
  have hA : Function.Surjective A := by rw [← hder]; exact hsurj
  have hk : Module.finrank ℂ (LinearMap.ker A.toLinearMap) = 1 := by
    have := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [LinearMap.range_eq_top.2 hA, finrank_top] at this
    omega
  obtain ⟨⟨v, hv⟩, hv0, hspan⟩ := finrank_eq_one_iff'.1 hk
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℂ) hv0'
  have hinj : Function.Injective (φ.prod A).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun w hw' => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw'
    obtain ⟨a, ha⟩ := hspan ⟨w, h2⟩
    have hwv : a • v = w := congrArg Subtype.val ha
    have h1' : φ w = 0 := h1
    rw [← hwv, map_smul, hφ, smul_eq_mul, mul_one] at h1'
    rw [← hwv, h1', zero_smul]
  set A' : V ≃L[ℂ] ℂ × P := (LinearEquiv.ofBijective (φ.prod A).toLinearMap ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hdim, Module.finrank_prod, Module.finrank_self, add_comm])).1
      hinj⟩).toContinuousLinearEquiv
  set f : V → ℂ × P := fun u => (φ (u - c x), q u)
  have hf : DifferentiableOn ℂ f W :=
    ((φ.differentiable.comp (differentiable_id.sub_const _)).differentiableOn).prodMk hq
  have hfc : ContDiffAt ℂ 1 f (c x) :=
    ((contDiffOn_of_differentiableOn hW hf).contDiffAt (hW.mem_nhds hw)).of_le (by simp)
  have hf' : HasFDerivAt f (A' : V →L[ℂ] ℂ × P) (c x) := by
    have h := (φ.hasFDerivAt.comp (c x) ((hasFDerivAt_id (c x)).sub_const (c x))).prodMk
      ((hq _ hw).differentiableAt (hW.mem_nhds hw)).hasFDerivAt
    exact h
  set g := hfc.toOpenPartialHomeomorph f hf' one_ne_zero
  have hgf : (g : V → ℂ × P) = f := hfc.toOpenPartialHomeomorph_coe hf' one_ne_zero
  -- where the derivative stays invertible
  set W' := W ∩ fderiv ℂ f ⁻¹' range ((↑) : (V ≃L[ℂ] ℂ × P) → (V →L[ℂ] ℂ × P))
  have hW' : IsOpen W' :=
    (differentiableOn_fderiv hW hf).continuousOn.isOpen_inter_preimage hW
      ContinuousLinearEquiv.isOpen
  set g' := g.restrOpen W' hW'
  set Φ := (c.restrOpen U hU).trans g'
  have hΦs : Φ.source = c.source ∩ U ∩ c ⁻¹' (g.source ∩ W') := by
    simp [Φ, g']
  have hxΦ : x ∈ Φ.source := by
    rw [hΦs]
    exact ⟨⟨hxc, hx⟩, hfc.mem_toOpenPartialHomeomorph_source hf' one_ne_zero, hw,
      ⟨A', hf'.fderiv.symm⟩⟩
  have hΦf : (Φ : E → ℂ × P) = f ∘ c := by
    funext y
    simp [Φ, g', hgf]
  refine ⟨Φ, hxΦ, fun y hy => (hΦs ▸ hy).1.2, ?_, fun y hy => ?_, ?_, ?_⟩
  · simp [hΦf, f, q, c.left_inv hxc]
  · simp [hΦf, f, q, c.left_inv (hΦs ▸ hy).1.1]
  · rw [hΦf]
    refine (mdifferentiableOn_iff_differentiableOn.2 hf).comp
      ((contMDiffOn_chart (n := ω) (x := x)).mdifferentiableOn (by simp) |>.mono
        fun y hy => (hΦs ▸ hy).1.1) fun y hy => (hΦs ▸ hy).2.2.1
  · have hsymm : ∀ p ∈ Φ.target, p ∈ g'.target ∧ g'.symm p ∈ c.target := fun p hp => by
      have h : p ∈ g'.target ∧ g'.symm p ∈ (c.restrOpen U hU).target := hp
      exact ⟨h.1, (by simpa using h.2 : g'.symm p ∈ c.target ∧ _).1⟩
    refine ((contMDiffOn_chart_symm (n := ω) (x := x)).mdifferentiableOn (by simp)).comp
      (mdifferentiableOn_iff_differentiableOn.2 fun p hp => ?_) fun p hp => (hsymm p hp).2
    obtain ⟨hpt, -⟩ := hsymm p hp
    have hmem : g'.symm p ∈ W' := by
      have h := g'.map_target hpt
      rw [OpenPartialHomeomorph.restrOpen_source] at h
      exact h.2
    obtain ⟨e, he⟩ := hmem.2
    have hg'f : (g' : V → ℂ × P) = f := hgf
    exact (g'.hasFDerivAt_symm (f' := e) hpt (by
      rw [he, hg'f]
      exact ((hf _ hmem.1).differentiableAt (hW.mem_nhds hmem.1)).hasFDerivAt)).differentiableAt
        |>.differentiableWithinAt

/-- A shear of the first coordinate by a function of the base, scaled and recentred. -/
def shear (O : Set P) (hO : IsOpen O) (a : P → ℂ) (ha : ContinuousOn a O) (r : ℂ) (hr : r ≠ 0)
    (b₀ : P) : OpenPartialHomeomorph (ℂ × P) (ℂ × P) where
  toFun p := ((p.1 - a p.2) / r, p.2 - b₀)
  invFun p := (r * p.1 + a (p.2 + b₀), p.2 + b₀)
  source := Prod.snd ⁻¹' O
  target := (fun p => p.2 + b₀) ⁻¹' O
  map_source' p hp := by simpa using hp
  map_target' p hp := hp
  left_inv' p _ := by simp [mul_div_cancel₀ _ hr]
  right_inv' p _ := by simp [hr]
  open_source := hO.preimage continuous_snd
  open_target := hO.preimage (by fun_prop)
  continuousOn_toFun :=
    ((continuousOn_fst.sub (ha.comp continuousOn_snd fun _ h => h)).div_const r).prodMk
      (continuousOn_snd.sub continuousOn_const)
  continuousOn_invFun :=
    (((continuous_const.mul continuous_fst).continuousOn).add
      (ha.comp (continuous_snd.add continuous_const).continuousOn fun _ h => h)).prodMk
      (continuous_snd.add continuous_const).continuousOn

omit [NormedSpace ℂ P] [FiniteDimensional ℂ P] in
theorem shear_apply {O : Set P} {hO : IsOpen O} {a : P → ℂ} {ha : ContinuousOn a O} {r : ℂ}
    {hr : r ≠ 0} {b₀ : P} (p : ℂ × P) :
    shear O hO a ha r hr b₀ p = ((p.1 - a p.2) / r, p.2 - b₀) := rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ P] [IsManifold 𝓘(ℂ, V) ω E] in
/-- A chart whose second coordinate is `π` gives, after a shear and a scaling, coordinates on a
product of the unit disc with a ball round the base point. -/
theorem exists_shearedChart {Φ : OpenPartialHomeomorph E (ℂ × P)} {x : E} (hx : x ∈ Φ.source)
    (hsnd : ∀ y ∈ Φ.source, (Φ y).2 = π y)
    (hd : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Φ Φ.source)
    (hd' : MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Φ.symm Φ.target)
    {O : Set P} (hO : IsOpen O) {a : P → ℂ} (ha : DifferentiableOn ℂ a O) (hxO : π x ∈ O)
    (hax : a (π x) = (Φ x).1) :
    ∃ (Ψ : OpenPartialHomeomorph E (ℂ × P)) (r : ℂ), r ≠ 0 ∧ x ∈ Ψ.source ∧
      Ψ.source ⊆ Φ.source ∧ Ψ x = (0, 0) ∧
      (∀ y ∈ Ψ.source, π y ∈ O ∧ Ψ y = (((Φ y).1 - a (π y)) / r, π y - π x)) ∧
      MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ Ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Ψ.symm Ψ.target ∧
      ∃ δ > (0 : ℝ), ball (0 : ℂ) 1 ×ˢ ball (0 : P) δ ⊆ Ψ.target := by
  set b₀ := π x
  have hfin : ((fun p : ℂ × P => (p.1 + a (p.2 + b₀), p.2 + b₀)) ⁻¹' Φ.target) ∩
      (fun p => p.2 + b₀) ⁻¹' O ∈ 𝓝 ((0 : ℂ), (0 : P)) := by
    have hc : ContinuousAt (fun p : ℂ × P => (p.1 + a (p.2 + b₀), p.2 + b₀)) (0, 0) :=
      (continuousAt_fst.add (((ha.continuousOn).continuousAt (by
        simpa using hO.mem_nhds hxO)).comp' (by fun_prop))).prodMk (by fun_prop)
    refine inter_mem (hc.preimage_mem_nhds (Φ.open_target.mem_nhds ?_))
      ((hO.preimage (by fun_prop)).mem_nhds (by simpa using hxO))
    rw [show ((0 : ℂ) + a ((0 : P) + b₀), (0 : P) + b₀) = Φ x by
      rw [zero_add, zero_add]; exact Prod.ext hax (hsnd x hx).symm]
    exact Φ.map_source hx
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hfin
  set r : ℂ := ((ε : ℝ) : ℂ)
  have hr : r ≠ 0 := Complex.ofReal_ne_zero.2 hε.ne'
  set S := shear O hO a ha.continuousOn r hr b₀
  set Ψ := Φ.trans S
  have hΨs : ∀ y, y ∈ Ψ.source ↔ y ∈ Φ.source ∧ π y ∈ O := fun y => by
    rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, and_congr_right_iff]
    intro hy
    change (Φ y).2 ∈ O ↔ _
    rw [hsnd y hy]
  refine ⟨Ψ, r, hr, (hΨs x).2 ⟨hx, hxO⟩, fun y hy => ((hΨs y).1 hy).1, ?_, fun y hy => ?_, ?_, ?_,
    ε, hε, fun p hp => ?_⟩
  · change S (Φ x) = _
    rw [shear_apply, hsnd x hx, hax]
    simp [b₀]
  · refine ⟨((hΨs y).1 hy).2, ?_⟩
    change S (Φ y) = _
    rw [shear_apply, hsnd y ((hΨs y).1 hy).1]
  · have hS : DifferentiableOn ℂ (fun p : ℂ × P => ((p.1 - a p.2) / r, p.2 - b₀))
        (Prod.snd ⁻¹' O) := fun p hp => by
      have ha' := (ha.differentiableAt (hO.mem_nhds hp)).comp p (differentiableAt_snd (𝕜 := ℂ))
      simp only [div_eq_mul_inv]
      exact (((differentiableAt_fst.sub ha').mul_const r⁻¹).prodMk
        (differentiableAt_snd.sub_const _)).differentiableWithinAt
    exact (mdifferentiableOn_iff_differentiableOn.2 hS).comp
      (hd.mono fun y hy => ((hΨs y).1 hy).1) fun y hy => hy.2
  · have hS : DifferentiableOn ℂ (fun p : ℂ × P => (r * p.1 + a (p.2 + b₀), p.2 + b₀))
        ((fun p => p.2 + b₀) ⁻¹' O) :=
      fun p hp => by
      have ha' := (ha.differentiableAt (hO.mem_nhds hp)).comp p
        ((differentiableAt_snd (𝕜 := ℂ)).add_const b₀)
      exact (((differentiableAt_fst.const_mul r).add ha').prodMk
        (differentiableAt_snd.add_const _)).differentiableWithinAt
    exact hd'.comp ((mdifferentiableOn_iff_differentiableOn.2 hS).mono fun p hp => hp.1)
      fun p hp => hp.2
  · have hmem : (r * p.1, p.2) ∈ ball ((0 : ℂ), (0 : P)) ε := by
      rw [← ball_prod_same]
      refine ⟨?_, hp.2⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
      exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 hp.1)
    have h := hεs hmem
    exact ⟨h.2, h.1⟩

/-- Disc coordinates at a point, inside a given neighbourhood. -/
theorem exists_discChart {U : Set E} (hU : IsOpen U)
    (hπ : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, P) π U) {x : E} (hx : x ∈ U)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π x))
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) :
    ∃ Ψ : OpenPartialHomeomorph E (ℂ × P), x ∈ Ψ.source ∧ Ψ.source ⊆ U ∧ Ψ x = (0, 0) ∧
      (∀ y ∈ Ψ.source, (Ψ y).2 = π y - π x) ∧
      MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ Ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Ψ.symm Ψ.target ∧
      ∃ δ > (0 : ℝ), ball (0 : ℂ) 1 ×ˢ ball (0 : P) δ ⊆ Ψ.target := by
  obtain ⟨Φ, hxΦ, hΦU, hΦx, hsnd, hd, hd'⟩ := exists_fibredChart hU hπ hx hsurj hdim
  obtain ⟨Ψ, r, -, h1, h2, h3, h4, h5⟩ := exists_shearedChart hxΦ hsnd hd hd' isOpen_univ
    (a := fun _ => (Φ x).1) (differentiableOn_const _) (mem_univ _) rfl
  exact ⟨Ψ, h1, h2.trans hΦU, h3, fun y hy => by rw [(h4 y hy).2], h5⟩

/-- Disc coordinates at a value of a section in which the section is the centre of the disc. -/
theorem exists_sectionDiscChart {U : Set E} (hU : IsOpen U)
    (hπ : MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, P) π U) {s : P → E} {B : Set P} (hB : IsOpen B)
    (hs : MDifferentiableOn 𝓘(ℂ, P) 𝓘(ℂ, V) s B) (hπs : ∀ b ∈ B, π (s b) = b) {b₀ : P}
    (hb₀ : b₀ ∈ B) (hx : s b₀ ∈ U)
    (hsurj : Function.Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, P) π (s b₀)))
    (hdim : Module.finrank ℂ V = Module.finrank ℂ P + 1) :
    ∃ Ψ : OpenPartialHomeomorph E (ℂ × P), s b₀ ∈ Ψ.source ∧ Ψ.source ⊆ U ∧
      (∀ y ∈ Ψ.source, π y ∈ B ∧ (Ψ y).2 = π y - b₀ ∧ ((Ψ y).1 = 0 ↔ y = s (π y))) ∧
      Ψ (s b₀) = (0, 0) ∧
      MDifferentiableOn 𝓘(ℂ, V) 𝓘(ℂ, ℂ × P) Ψ Ψ.source ∧
      MDifferentiableOn 𝓘(ℂ, ℂ × P) 𝓘(ℂ, V) Ψ.symm Ψ.target ∧
      ∃ δ > (0 : ℝ), ball (0 : ℂ) 1 ×ˢ ball (0 : P) δ ⊆ Ψ.target := by
  obtain ⟨Φ, hxΦ, hΦU, hΦx, hsnd, hd, hd'⟩ := exists_fibredChart hU hπ hx hsurj hdim
  set O := B ∩ s ⁻¹' Φ.source
  have hO : IsOpen O := hs.continuousOn.isOpen_inter_preimage hB Φ.open_source
  have ha : DifferentiableOn ℂ (fun b => (Φ (s b)).1) O :=
    differentiableOn_fst.comp (t := univ)
      (mdifferentiableOn_iff_differentiableOn.1 (hd.comp (hs.mono inter_subset_left)
        fun _ h => h.2))
      (mapsTo_univ _ _)
  obtain ⟨Ψ, r, hr, h1, h2, h3, h4, h5⟩ := exists_shearedChart hxΦ hsnd hd hd' hO ha
    (by rw [hπs b₀ hb₀]; exact ⟨hb₀, hxΦ⟩) (by rw [hπs b₀ hb₀])
  refine ⟨Ψ, h1, h2.trans hΦU, fun y hy => ?_, h3, h5⟩
  obtain ⟨hyO, hy'⟩ := h4 y hy
  refine ⟨hyO.1, by rw [hy', hπs b₀ hb₀], ?_⟩
  rw [hy', div_eq_zero_iff, sub_eq_zero, or_iff_left hr]
  refine ⟨fun h => Φ.injOn (h2 hy) hyO.2 (Prod.ext h ?_), fun h => by rw [← h]⟩
  rw [hsnd y (h2 hy), hsnd _ hyO.2, hπs _ hyO.1]

end StableMappingClass.Moduli
