/-
Second order jets of a polynomial perturbation of a family of projections, in charts.
-/
import Canon.Lemmas.GenericProjection.AffineFamily
import Canon.Lemmas.GenericProjection.Jet
import Canon.Lemmas.SurfaceKnot.Family
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Jets of perturbed projections

A family of projections is given in countably many charts by maps of (time, point of the plane) to
three-space, together with the positions of the points in space-time.  It is perturbed by a
polynomial map of the position, times a weight depending on the time.  The jets of order two of
the perturbed maps at points with distinct positions are free, and parametric transversality then
excludes, for almost every perturbation, every overdetermined condition on these jets.

* `SurfaceKnot.ChartData`: the data.
* `SurfaceKnot.ChartData.exists_jets_eq`: the jets at distinct points are free.
* `SurfaceKnot.ChartData.ae_system_ne_zero`, `SurfaceKnot.ChartData.ae_system_countable`: systems
  of equations on the jets with more, or as many, equations as unknowns.
-/

noncomputable section

open Set Filter Topology Module MeasureTheory GenericProjection
open scoped ContDiff

-- the space of jets is a product of spaces of iterated linear maps
set_option maxSynthPendingDepth 3

namespace SurfaceKnot

/-- A jet of order two of a map of time and plane into three-space. -/
abbrev Jet2 : Type := E3 × (ℝ × E2 →L[ℝ] E3) × (ℝ × E2 →L[ℝ] ℝ × E2 →L[ℝ] E3)

/-- The jet of order two of a map at a point. -/
def jet2 (f : ℝ × E2 → E3) (z : ℝ × E2) : Jet2 := (f z, fderiv ℝ f z, fderiv ℝ (fderiv ℝ f) z)

/-- The value of a jet. -/
def jetVal : Jet2 →L[ℝ] E3 := ContinuousLinearMap.fst ℝ E3 _

/-- The derivative of a jet along a vector of the plane. -/
def jetDir (v : E2) : Jet2 →L[ℝ] E3 :=
  (ContinuousLinearMap.apply ℝ E3 ((0 : ℝ), v)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ E3 _))

/-- The time derivative of a jet. -/
def jetVel : Jet2 →L[ℝ] E3 :=
  (ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : E2))).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ E3 _))

/-- The second derivative of a jet along a vector of the plane. -/
def jetSec (w : E2) : Jet2 →L[ℝ] E3 :=
  (ContinuousLinearMap.apply ℝ E3 ((0 : ℝ), w)).comp
    ((ContinuousLinearMap.apply ℝ (ℝ × E2 →L[ℝ] E3) ((0 : ℝ), w)).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ E3 _)))

@[simp] theorem jetVal_apply (J : Jet2) : jetVal J = J.1 := rfl

@[simp] theorem jetDir_apply (v : E2) (J : Jet2) : jetDir v J = J.2.1 (0, v) := rfl

@[simp] theorem jetVel_apply (J : Jet2) : jetVel J = J.2.1 (1, 0) := rfl

@[simp] theorem jetSec_apply (w : E2) (J : Jet2) : jetSec w J = J.2.2 (0, w) (0, w) := rfl

/-- The jet of a sum is the sum of the jets. -/
theorem jet2_add {f g : ℝ × E2 → E3} {z : ℝ × E2} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) : jet2 (fun y => f y + g y) z = jet2 f z + jet2 g z := by
  obtain ⟨f1, f2⟩ := eventually_differentiableAt hf
  obtain ⟨g1, g2⟩ := eventually_differentiableAt hg
  have h : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 z] fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [f1, g1] with y h1 h2 using fderiv_fun_add h1 h2
  simp only [jet2, h.fderiv_eq, h.eq_of_nhds, fderiv_fun_add f2 g2]
  rfl

/-- The jet of a multiple is the multiple of the jet. -/
theorem jet2_smul {f : ℝ × E2 → E3} {z : ℝ × E2} (r : ℝ) (hf : ContDiffAt ℝ 2 f z) :
    jet2 (fun y => r • f y) z = r • jet2 f z := by
  obtain ⟨f1, f2⟩ := eventually_differentiableAt hf
  have h : fderiv ℝ (fun y => r • f y) =ᶠ[𝓝 z] fun y => r • fderiv ℝ f y := by
    filter_upwards [f1] with y h1 using fderiv_fun_const_smul h1 r
  simp only [jet2, h.fderiv_eq, h.eq_of_nhds, fderiv_fun_const_smul f2 r]
  rfl

/-- The jet is continuously differentiable where the map is smooth. -/
theorem contDiffOn_jet2 {f : ℝ × E2 → E3} {U : Set (ℝ × E2)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ 1 (jet2 f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  have h2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) U := h1.fderiv_of_isOpen hU (by simp)
  exact (hf.of_le (by simp)).prodMk ((h1.of_le (by simp)).prodMk (h2.of_le (by simp)))

/-- Coordinates of three-space. -/
def toE3 : (Fin 3 → ℝ) →L[ℝ] E3 := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap

/-- A family of projections in countably many charts, with the positions in space-time. -/
structure ChartData (ι : Type*) where
  /-- The domains. -/
  domain : ι → Set (ℝ × E2)
  /-- The domains are open. -/
  isOpen_domain : ∀ i, IsOpen (domain i)
  /-- The projections before the perturbation. -/
  base : ι → ℝ × E2 → E3
  /-- They are smooth. -/
  contDiffOn_base : ∀ i, ContDiffOn ℝ ∞ (base i) (domain i)
  /-- The positions in space-time. -/
  pos : ι → ℝ × E2 → Fin 5 → ℝ
  /-- They are smooth. -/
  contDiffOn_pos : ∀ i, ContDiffOn ℝ ∞ (pos i) (domain i)
  /-- They are immersions. -/
  immersive : ∀ i, ∀ z ∈ domain i, Function.Injective (fderiv ℝ (pos i) z)
  /-- The weight of the perturbation at a time. -/
  weight : ℝ → ℝ
  /-- It is smooth. -/
  contDiff_weight : ContDiff ℝ ∞ weight

/-- The degree of the perturbing polynomial maps in each variable: enough to interpolate the jets
of order two at five points. -/
def degreeBound : ℕ := 9 * 5 + 2

/-- The coefficients of the perturbing polynomial maps. -/
abbrev Coeff : Type := PolyCoeff (Fin 5) (Fin 3) degreeBound

namespace ChartData

variable {ι : Type*} (C : ChartData ι)

/-- The perturbation in a chart. -/
def pert (i : ι) (c : Coeff) (z : ℝ × E2) : E3 :=
  C.weight z.1 • toE3 (polyMap c (C.pos i z))

/-- The perturbed projection in a chart. -/
def map (i : ι) (c : Coeff) (z : ℝ × E2) : E3 := C.base i z + C.pert i c z

/-- The perturbation is smooth. -/
theorem contDiffOn_pert (i : ι) (c : Coeff) : ContDiffOn ℝ ∞ (C.pert i c) (C.domain i) := by
  have h1 : ContDiff ℝ ∞ (polyMap c) := contDiff_polyMap_apply c
  have h2 : ContDiffOn ℝ ∞ (polyMap c ∘ C.pos i) (C.domain i) :=
    ContDiff.comp_contDiffOn h1 (C.contDiffOn_pos i)
  have h3 : ContDiffOn ℝ ∞ (toE3 ∘ (polyMap c ∘ C.pos i)) (C.domain i) :=
    ContDiff.comp_contDiffOn (g := toE3) toE3.contDiff h2
  have h4 : ContDiffOn ℝ ∞ (fun z : ℝ × E2 => C.weight z.1) (C.domain i) :=
    (C.contDiff_weight.comp contDiff_fst).contDiffOn
  refine (ContDiffOn.smul h4 h3).congr fun z _ => ?_
  simp only [pert, Pi.smul_apply', Function.comp_apply]

/-- The perturbed projection is smooth. -/
theorem contDiffOn_map (i : ι) (c : Coeff) : ContDiffOn ℝ ∞ (C.map i c) (C.domain i) :=
  (C.contDiffOn_base i).add (C.contDiffOn_pert i c)

open Classical in
/-- The jet of the perturbation at a point of the domain, as a linear map of the coefficients. -/
def pertJet (i : ι) (z : ℝ × E2) : Coeff →L[ℝ] Jet2 :=
  if hz : z ∈ C.domain i then
    have hC : ∀ c, ContDiffAt ℝ 2 (C.pert i c) z := fun c =>
      ((C.contDiffOn_pert i c).contDiffAt ((C.isOpen_domain i).mem_nhds hz)).of_le
        (WithTop.coe_le_coe.2 le_top)
    LinearMap.toContinuousLinearMap
      { toFun := fun c => jet2 (C.pert i c) z
        map_add' := fun a b => by
          rw [← jet2_add (hC a) (hC b)]
          congr 1
          funext y
          simp [pert, polyMap_add, smul_add]
        map_smul' := fun r a => by
          rw [RingHom.id_apply, ← jet2_smul r (hC a)]
          congr 1
          funext y
          simp [pert, polyMap_smul, smul_comm r] }
  else 0

/-- The linear map of the coefficients gives the jets of the perturbation. -/
theorem jet2_pert {i : ι} {z : ℝ × E2} (hz : z ∈ C.domain i) (c : Coeff) :
    jet2 (C.pert i c) z = C.pertJet i z c := by
  simp [pertJet, hz]

variable {n : ℕ}

/-- The points in time and plane of a configuration of `n` points at one time. -/
def pt (x : ℝ × (Fin n → E2)) (i : Fin n) : ℝ × E2 := (x.1, x.2 i)

/-- Configurations of points in given charts, at a time of non-zero weight, with distinct
positions. -/
def good (k : Fin n → ι) : Set (ℝ × (Fin n → E2)) :=
  {x | (∀ i, pt x i ∈ C.domain (k i)) ∧ C.weight x.1 ≠ 0 ∧
    Function.Injective fun i => C.pos (k i) (pt x i)}

/-- The configurations form an open set. -/
theorem isOpen_good (k : Fin n → ι) : IsOpen (C.good k) := by
  have hpt : ∀ i, Continuous fun x : ℝ × (Fin n → E2) => pt x i := fun i => by
    unfold pt
    fun_prop
  let U : Set (ℝ × (Fin n → E2)) := ⋂ i, (fun x => pt x i) ⁻¹' C.domain (k i)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => (C.isOpen_domain _).preimage (hpt i)
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨h1, h2, h3⟩
  have hxU : U ∈ 𝓝 x := hU.mem_nhds (mem_iInter.2 h1)
  have hw : ∀ᶠ y in 𝓝 x, C.weight y.1 ≠ 0 :=
    (C.contDiff_weight.continuous.comp continuous_fst).continuousAt.eventually_ne h2
  have hi : ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, i ≠ j → C.pos (k i) (pt y i) ≠ C.pos (k j) (pt y j) := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    rcases eq_or_ne i j with h | h
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · have hc : ∀ l, ContinuousAt (fun y : ℝ × (Fin n → E2) => C.pos (k l) (pt y l)) x := fun l =>
        ((C.contDiffOn_pos (k l)).continuousOn.continuousAt
          ((C.isOpen_domain _).mem_nhds (h1 l))).comp (f := fun y => pt y l) (hpt l).continuousAt
      filter_upwards [((hc i).sub (hc j)).eventually_ne (y := 0) (sub_ne_zero.2 (h3.ne h))]
        with y hy _
      exact sub_ne_zero.1 hy
  filter_upwards [hxU, hw, hi] with y hy1 hy2 hy3
  exact ⟨mem_iInter.1 hy1, hy2, fun i j h => by
    by_contra hne
    exact hy3 i j hne h⟩

/-- The jets of the perturbed projections at a configuration. -/
def jets (c : Coeff) (k : Fin n → ι) (x : ℝ × (Fin n → E2)) (i : Fin n) : Jet2 :=
  jet2 (C.map (k i) c) (pt x i)

/-- The jets of the projections before the perturbation. -/
def baseJets (k : Fin n → ι) (x : ℝ × (Fin n → E2)) (i : Fin n) : Jet2 :=
  jet2 (C.base (k i)) (pt x i)

/-- The jets of the perturbation at a configuration. -/
def pertJets (k : Fin n → ι) (x : ℝ × (Fin n → E2)) : Coeff →L[ℝ] (Fin n → Jet2) :=
  ContinuousLinearMap.pi fun i => C.pertJet (k i) (pt x i)

/-- The jets depend affinely on the coefficients. -/
theorem jets_eq {k : Fin n → ι} {x : ℝ × (Fin n → E2)} (hx : x ∈ C.good k) (c : Coeff) :
    C.jets c k x = C.baseJets k x + C.pertJets k x c := by
  funext i
  have h2 : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hn := (C.isOpen_domain (k i)).mem_nhds (hx.1 i)
  simp only [jets, baseJets, pertJets, Pi.add_apply, ContinuousLinearMap.pi_apply,
    ← C.jet2_pert (hx.1 i) c]
  exact jet2_add (((C.contDiffOn_base _).contDiffAt hn).of_le h2)
    (((C.contDiffOn_pert _ c).contDiffAt hn).of_le h2)

/-- **Freedom of jets.**  At up to five points with distinct positions and a time of non-zero
weight, the perturbation has any prescribed jets with symmetric second derivatives. -/
theorem exists_jets_eq (hn : n ≤ 5) {k : Fin n → ι} {x : ℝ × (Fin n → E2)} (hx : x ∈ C.good k)
    (J : Fin n → Jet2) (hJ : ∀ i u v, (J i).2.2 u v = (J i).2.2 v u) :
    ∃ c, C.pertJets k x c = J := by
  let q : Fin n → ℝ × E2 → E3 := fun i z =>
    (J i).1 + (J i).2.1 (z - pt x i) + (2⁻¹ : ℝ) • (J i).2.2 (z - pt x i) (z - pt x i)
  have hq : ∀ i, ContDiff ℝ 2 (q i) := fun i => by
    simp only [q]
    fun_prop
  have hqj : ∀ i, jet2 (q i) (pt x i) = J i := by
    intro i
    have h1 : fderiv ℝ (q i) = fun z => (J i).2.1 + (J i).2.2 (z - pt x i) := by
      funext z
      have hs : HasFDerivAt (fun y : ℝ × E2 => y - pt x i) (ContinuousLinearMap.id ℝ _) z :=
        (hasFDerivAt_id z).sub_const _
      have ha : HasFDerivAt (fun y : ℝ × E2 => (J i).2.2 (y - pt x i)) (J i).2.2 z :=
        ((J i).2.2.hasFDerivAt.comp z hs).congr_fderiv (by simp)
      have hl : HasFDerivAt (fun y : ℝ × E2 => (J i).2.1 (y - pt x i)) (J i).2.1 z :=
        ((J i).2.1.hasFDerivAt.comp z hs).congr_fderiv (by simp)
      refine (((hl.const_add ((J i).1)).add ((ha.clm_apply hs).const_smul (2⁻¹ : ℝ))).congr_fderiv
        ?_).fderiv
      refine ContinuousLinearMap.ext fun u => ?_
      simp only [add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply, hJ i u, ← two_smul ℝ]
      simp
    have h2 : fderiv ℝ (fderiv ℝ (q i)) (pt x i) = (J i).2.2 := by
      rw [h1]
      exact ((((J i).2.2.hasFDerivAt.comp (pt x i)
        ((hasFDerivAt_id (pt x i)).sub_const (pt x i))).congr_fderiv (by simp)).const_add
          ((J i).2.1)).fderiv
    rw [jet2, h2, h1]
    simp [q]
  let t : Fin n → ℝ × E2 → Fin 3 → ℝ := fun i z =>
    EuclideanSpace.equiv (Fin 3) ℝ ((C.weight z.1)⁻¹ • q i z)
  have hwi : ∀ i, ContDiffAt ℝ 2 (fun z : ℝ × E2 => C.weight z.1) (pt x i) := fun i =>
    ((C.contDiff_weight.of_le (WithTop.coe_le_coe.2 le_top)).comp contDiff_fst).contDiffAt
  have ht : ∀ i, ContDiffAt ℝ 2 (t i) (pt x i) := fun i =>
    (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contDiffAt.comp _
      (((hwi i).inv hx.2.1).smul (hq i).contDiffAt)
  have hpos : ∀ i, ContDiffAt ℝ 2 (C.pos (k i)) (pt x i) := fun i =>
    ((C.contDiffOn_pos _).contDiffAt ((C.isOpen_domain _).mem_nhds (hx.1 i))).of_le
      (WithTop.coe_le_coe.2 le_top)
  obtain ⟨c, hc⟩ := exists_polyMap_flat_sub (D := degreeBound)
    (by simp only [Fintype.card_fin, degreeBound]; omega) (fun i => C.pos (k i)) (pt x) hpos
    (fun i => C.immersive _ _ (hx.1 i)) hx.2.2 t ht
  refine ⟨c, funext fun i => ?_⟩
  rw [← hqj i, pertJets, ContinuousLinearMap.pi_apply, ← C.jet2_pert (hx.1 i)]
  have hf := Flat.bilinear ((ContinuousLinearMap.lsmul ℝ ℝ (E := E3)).flip.comp toE3) (hc i) (hwi i)
  have hne : ∀ᶠ z in 𝓝 (pt x i), C.weight z.1 ≠ 0 :=
    (hwi i).continuousAt.eventually_ne hx.2.1
  have h2 := ((C.contDiffOn_pert (k i) c).contDiffAt
    ((C.isOpen_domain _).mem_nhds (hx.1 i))).of_le (m := 2) (WithTop.coe_le_coe.2 le_top)
  have heq : (fun z => C.weight z.1 • toE3 (t i z)) =ᶠ[𝓝 (pt x i)] q i := by
    filter_upwards [hne] with z hz
    simp [t, toE3, smul_smul, mul_inv_cancel₀ hz]
  have hflat : Flat (fun z => C.pert (k i) c z - C.weight z.1 • toE3 (t i z)) (pt x i) := by
    refine (congrArg (fun f => Flat f (pt x i)) (funext fun z => ?_)).mp hf
    simp [pert, map_sub]
  have ht' : ContDiffAt ℝ 2 (fun z => C.weight z.1 • toE3 (t i z)) (pt x i) :=
    (hwi i).smul (toE3.contDiff.contDiffAt.comp _ (ht i))
  obtain ⟨e1, e2, e3⟩ := hflat.jet_eq h2 ht'
  simp only [jet2, e1, e2, e3, heq.eq_of_nhds, heq.fderiv_eq, (heq.fderiv).fderiv_eq]

/-! ### Systems of equations on jets -/

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The standing hypotheses on a system of equations on the jets at a configuration of points,
with auxiliary unknowns: open domain, smooth coefficients, equations free in the jets. -/
structure IsSystem (k : Fin n → ι) (Ω : Set ((ℝ × (Fin n → E2)) × V))
    (Φ : (ℝ × (Fin n → E2)) × V → (Fin n → Jet2) →L[ℝ] Y) : Prop where
  isOpen : IsOpen Ω
  subset : ∀ x ∈ Ω, x.1 ∈ C.good k
  contDiffOn : ∀ J, ContDiffOn ℝ 1 (fun x => Φ x J) Ω
  free : ∀ x ∈ Ω, ∀ y, ∃ J : Fin n → Jet2,
    (∀ i u v, (J i).2.2 u v = (J i).2.2 v u) ∧ Φ x J = y

variable {k : Fin n → ι} {Ω : Set ((ℝ × (Fin n → E2)) × V)}
  {Φ : (ℝ × (Fin n → E2)) × V → (Fin n → Jet2) →L[ℝ] Y}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Y] in
/-- The system is affine in the coefficients, with smooth data and onto linear part. -/
theorem IsSystem.affine (h : C.IsSystem k Ω Φ) (hn : n ≤ 5) :
    ContDiffOn ℝ 1 (fun x => Φ x (C.baseJets k x.1)) Ω ∧
      ContDiffOn ℝ 1 (fun x => (Φ x).comp (C.pertJets k x.1)) Ω ∧
      (∀ x ∈ Ω, Function.Surjective ((Φ x).comp (C.pertJets k x.1))) ∧
      ∀ c, ∀ x ∈ Ω, Φ x (C.jets c k x.1) =
        Φ x (C.baseJets k x.1) + (Φ x).comp (C.pertJets k x.1) c := by
  have hΦ : ContDiffOn ℝ 1 Φ Ω := contDiffOn_clm_apply.2 h.contDiffOn
  have hpt : ∀ i, ContDiff ℝ 1 fun x : (ℝ × (Fin n → E2)) × V => pt x.1 i := fun i => by
    unfold pt
    fun_prop
  have hmap : ∀ i, MapsTo (fun x : (ℝ × (Fin n → E2)) × V => pt x.1 i) Ω (C.domain (k i)) :=
    fun i x hx => (h.subset x hx).1 i
  have hb : ContDiffOn ℝ 1 (fun x : (ℝ × (Fin n → E2)) × V => C.baseJets k x.1) Ω :=
    contDiffOn_pi.2 fun i => (contDiffOn_jet2 (C.isOpen_domain _) (C.contDiffOn_base _)).comp
      (hpt i).contDiffOn (hmap i)
  have hp : ∀ c, ContDiffOn ℝ 1 (fun x : (ℝ × (Fin n → E2)) × V => C.pertJets k x.1 c) Ω :=
    fun c => contDiffOn_pi.2 fun i => by
      refine ((contDiffOn_jet2 (C.isOpen_domain _) (C.contDiffOn_pert _ c)).comp
        (hpt i).contDiffOn (hmap i)).congr fun x hx => ?_
      simp [pertJets, C.jet2_pert (hmap i hx)]
  refine ⟨hΦ.clm_apply hb, contDiffOn_clm_apply.2 fun c => hΦ.clm_apply (hp c), ?_, ?_⟩
  · intro x hx y
    obtain ⟨J, hJ, hy⟩ := h.free x hx y
    obtain ⟨c, hc⟩ := C.exists_jets_eq hn (h.subset x hx) J hJ
    exact ⟨c, by simp [hc, hy]⟩
  · intro c x hx
    rw [C.jets_eq (h.subset x hx), map_add]
    rfl

/-- For almost every perturbation an overdetermined system on the jets has no solution. -/
theorem ae_system_ne_zero (h : C.IsSystem k Ω Φ) (hn : n ≤ 5)
    (hdim : 1 + 2 * n + finrank ℝ V < finrank ℝ Y) :
    ∀ᵐ c : Coeff, ∀ x ∈ Ω, Φ x (C.jets c k x.1) ≠ 0 := by
  obtain ⟨hS, hL, hsurj, heq⟩ := h.affine C hn
  filter_upwards [ae_affine_ne_zero volume h.isOpen hS hL
      (by simp [Module.finrank_pi_fintype, mul_comm] at hdim ⊢; omega)
    hsurj] with c hc x hx
  rw [heq c x hx]
  exact hc x hx

/-- For almost every perturbation a square system on the jets has solutions at countably many
times only. -/
theorem ae_system_countable (h : C.IsSystem k Ω Φ) (hn : n ≤ 5)
    (hdim : 1 + 2 * n + finrank ℝ V = finrank ℝ Y) :
    ∀ᵐ c : Coeff, {t : ℝ | ∃ x ∈ Ω, x.1.1 = t ∧ Φ x (C.jets c k x.1) = 0}.Countable := by
  obtain ⟨hS, hL, hsurj, heq⟩ := h.affine C hn
  have hX : finrank ℝ ((ℝ × (Fin n → E2)) × V) = 1 + 2 * n + finrank ℝ V := by
    simp [Module.finrank_pi_fintype, mul_comm]
  filter_upwards [ae_affine_countable volume h.isOpen hS hL (hX.trans hdim) hsurj] with c hc
  refine (hc.image fun x => x.1.1).mono ?_
  rintro t ⟨x, hx, rfl, h0⟩
  exact ⟨x, ⟨hx, by rwa [heq c x hx] at h0⟩, rfl⟩

end ChartData

end SurfaceKnot
