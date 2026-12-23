/-
An oriented surgery along a tube is a Dehn surgery of topological spaces: the new solid tori
form a tube of the link of their cores.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.DehnSurgery
import Mathlib.Algebra.Order.Round

/-!
# From gluing data along open collars to Dehn filling

A surgery along a tube `T` of a link `L` in a 3-manifold `Y` may be described by gluing data in
the new manifold `M`: an open embedding `e` of the complement of `L` and maps `h i` of `ℝ × ℂ`
which parametrize the new solid tori and are matched with `e` on the punctured tube by the
gluing rule (see `Canon.Lemmas.Manifold3.OrientedSurgeryUnique`).  This file shows, for a
Hausdorff manifold `M`, that the maps `h i` are periodic in the first variable and otherwise
injective, so that they form a tube of the link of their cores, and that `M` is the union of the
image of the exterior of `L` and of the closed unit solid tori of this tube, glued along the
boundary tori: `M` is a Dehn filling of the exterior with the slopes `p i / q i`.  In particular
`M` is compact if `Y` is.

## Main results

* `Manifold3.SurgeryData.apply_add_two_pi`, `Manifold3.SurgeryData.eq_of_apply_eq`: the
  parametrizations of the new solid tori are periodic and injective modulo the period.
* `Manifold3.SurgeryData.coreLink`, `Manifold3.SurgeryData.coreTube`: a family of solid tori is
  a tube of the link of its cores.
* `Manifold3.SurgeryData.exists_tube`: the new solid tori of a surgery form a tube.
* `Manifold3.SurgeryData.isDehnSurgeryVia`, `Manifold3.SurgeryData.isDehnSurgery`: the gluing
  data give a Dehn surgery of topological spaces with the same coefficients.
* `Manifold3.SurgeryData.compactSpace`: the result of a surgery on a compact manifold is compact.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Manifold3.SurgeryData

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Knot.Link (𝓡 3) Y n}

/-- The gluing point does not change when the parameter `t` along the core of the new solid
torus increases by `2π`. -/
theorem gluePoint_add_two_pi (T : Knot.Tube L) (i : Fin n) (p q r s : ℤ) (t u θ : ℝ) :
    gluePoint T i p q r s (t + 2 * Real.pi) u θ = gluePoint T i p q r s t u θ := by
  apply Subtype.ext
  rw [coe_gluePoint, coe_gluePoint]
  have h1 : (q : ℝ) * θ + (s : ℝ) * (t + 2 * Real.pi) =
      (q : ℝ) * θ + (s : ℝ) * t + (s : ℝ) * (2 * Real.pi) := by ring
  have h2 : Complex.exp ((u : ℂ) +
      (((p : ℝ) * θ + (r : ℝ) * (t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((u : ℂ) + (((p : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨r, ?_⟩
    push_cast
    ring
  rw [h1, h2, T.apply_add_int_mul]

section Data

variable {T : Knot.Tube L} {p q : Fin n → ℤ} {M : Type*}
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}

/-- Off the cores, two points of the new solid tori with the same image lie in the same solid
torus, have the same disc coordinate, and their core coordinates differ by a multiple of
`2π`. -/
theorem eq_of_apply_exp_eq (he : Function.Injective e)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {i j : Fin n} {t u θ t' u' θ' : ℝ}
    (hx : h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      h j (t', Complex.exp ((u' : ℂ) + (θ' : ℂ) * Complex.I))) :
    i = j ∧ Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) =
        Complex.exp ((u' : ℂ) + (θ' : ℂ) * Complex.I) ∧
      ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  rw [apply_exp hglue, apply_exp hglue] at hx
  have h1 := congrArg (Subtype.val : L.complement → Y) (he hx)
  rw [coe_gluePoint, coe_gluePoint] at h1
  obtain ⟨hij, h2, k, hk⟩ := T.injective h1
  subst hij
  refine ⟨rfl, ?_⟩
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have hre : u = u' := by
    have := congrArg Complex.re hm
    simpa using this
  have him : (p i : ℝ) * θ + (r i : ℝ) * t = (p i : ℝ) * θ' + (r i : ℝ) * t' +
      m * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa using this
  have hd : (s i : ℝ) * p i - q i * r i = 1 := by exact_mod_cast hdet i
  have ht : t - t' = ((p i * k - q i * m : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linear_combination (-(t - t')) * hd + (p i : ℝ) * hk - (q i : ℝ) * him
  have hθ : θ = θ' + ((s i * m - r i * k : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linear_combination (-(θ - θ')) * hd - (r i : ℝ) * hk + (s i : ℝ) * him
  refine ⟨?_, _, ht⟩
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨s i * m - r i * k, ?_⟩
  rw [hre, hθ]
  push_cast
  ring

variable [TopologicalSpace M]

/-- In a Hausdorff manifold, the parametrizations of the new solid tori have period `2π` in the
first variable: off the cores by the gluing rule, and on the cores by continuity. -/
theorem apply_add_two_pi [T2Space M] (hh : ∀ i, Continuous (h i))
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (t : ℝ) (w : ℂ) : h i (t + 2 * Real.pi, w) = h i (t, w) := by
  have h1 : (fun w : ℂ => h i (t + 2 * Real.pi, w)) = fun w : ℂ => h i (t, w) := by
    refine Continuous.ext_on (dense_compl_singleton (0 : ℂ))
      ((hh i).comp (continuous_const.prodMk continuous_id))
      ((hh i).comp (continuous_const.prodMk continuous_id)) ?_
    intro w hw
    obtain ⟨u, θ, rfl⟩ := exists_exp_eq (w := w) hw
    change h i (t + 2 * Real.pi, _) = h i (t, _)
    rw [apply_exp hglue, apply_exp hglue, gluePoint_add_two_pi]
  exact congrFun h1 w

/-- Two points of the new solid tori with the same image lie in the same solid torus, have the
same disc coordinate, and their core coordinates differ by a multiple of `2π`.  On the cores
this rests on the inverse function theorem: the parametrizations are open maps. -/
theorem eq_of_apply_eq [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    {i j : Fin n} {t t' : ℝ} {w w' : ℂ} (hx : h i (t, w) = h j (t', w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
  have hhc : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  -- the case of points off the cores
  have key : ∀ {i j : Fin n} {t t' : ℝ} {w w' : ℂ}, w ≠ 0 → h i (t, w) = h j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    intro i j t t' w w' hw hx
    have hw' : w' ≠ 0 := by
      rintro rfl
      apply core_notMem_range he.isInducing hhc hglue j t'
      rw [← hx]
      exact apply_mem_range hglue i t hw
    obtain ⟨u, θ, rfl⟩ := exists_exp_eq hw
    obtain ⟨u', θ', rfl⟩ := exists_exp_eq hw'
    exact eq_of_apply_exp_eq he.injective hdet hglue hx
  by_cases hw : w = 0
  · have hw' : w' = 0 := by
      by_contra hw'
      exact hw' ((key hw' hx.symm).2.1.trans hw)
    subst hw hw'
    -- points near the first core point have the same images as points near the second one
    have claim : ∀ δ : ℝ, 0 < δ → i = j ∧ ∃ k : ℤ, |t - t' - k * (2 * Real.pi)| < δ := by
      intro δ hδ
      have hV : {x : ℝ × ℂ | |x.1 - t'| < δ} ∈ 𝓝 ((t', 0) : ℝ × ℂ) := by
        have hc : Continuous fun x : ℝ × ℂ => |x.1 - t'| := by fun_prop
        exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hδ)
      have hN : h j '' {x : ℝ × ℂ | |x.1 - t'| < δ} ∈ 𝓝 (h i (t, 0)) := by
        rw [hx, ← Manifold.map_nhds_eq_of_bijective_mfderiv ((hhs j (t', 0)).of_le (by simp))
          (hbh j (t', 0))]
        exact image_mem_map hV
      have h1 : Tendsto (fun u : ℝ => h i (t, Complex.exp ((u : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)))
          atBot (𝓝 (h i (t, 0))) :=
        ((hhc i).tendsto (t, 0)).comp (tendsto_const_nhds.prodMk_nhds (tendsto_exp_atBot 0))
      obtain ⟨u, ⟨a, w''⟩, ha, hu⟩ := (h1.eventually hN).exists
      obtain ⟨hij, -, k, hk⟩ := key (Complex.exp_ne_zero _) hu.symm
      refine ⟨hij, k, ?_⟩
      have ha' : |a - t'| < δ := ha
      have h2 : t - t' - k * (2 * Real.pi) = a - t' := by linarith
      rw [h2]
      exact ha'
    refine ⟨(claim 1 one_pos).1, rfl, ?_⟩
    by_contra hne
    have hpos : 0 < |t - t' - (round ((t - t') / (2 * Real.pi)) : ℤ) * (2 * Real.pi)| := by
      rw [abs_pos]
      intro h0
      exact hne ⟨_, sub_eq_zero.1 h0⟩
    obtain ⟨-, k, hk⟩ := claim _ hpos
    have h3 := round_le ((t - t') / (2 * Real.pi)) k
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have h4 : ∀ z : ℤ, |t - t' - z * (2 * Real.pi)| =
        |(t - t') / (2 * Real.pi) - z| * (2 * Real.pi) := by
      intro z
      rw [← abs_of_pos hpi, ← abs_mul, abs_of_pos hpi]
      congr 1
      field_simp
    rw [h4, h4] at hk
    nlinarith
  · exact key hw hx

end Data

section Core

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The link of the cores of a family of solid tori: if the maps `h i` of `ℝ × ℂ` are smooth
with injective differentials, periodic in the first variable and otherwise injective, then the
curves `t ↦ h i (t, 0)` form a link. -/
def coreLink [IsManifold (𝓡 3) ∞ M] [T2Space M] (h : Fin n → ℝ × ℂ → M)
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (h i))
    (hper : ∀ i t w, h i (t + 2 * Real.pi, w) = h i (t, w))
    (hinj : ∀ i x, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (h i) x))
    (heq : ∀ i j t t' w w', h i (t, w) = h j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) : Knot.Link (𝓡 3) M n where
  toFun i t := h i (t, 0)
  contMDiff' i := Knot.Tube.contMDiff_comp_curve (hs i) contDiff_id contDiff_const
  periodic' i t := hper i t 0
  mfderiv_ne_zero' i t :=
    Knot.Tube.mfderiv_comp_ne_zero (hs i) (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ))
      (Or.inl one_ne_zero) (hinj i _)
  injective' i j t t' ht := ⟨(heq i j t t' 0 0 ht).1, (heq i j t t' 0 0 ht).2.2⟩

/-- A family of solid tori is a tube of the link of its cores. -/
def coreTube [IsManifold (𝓡 3) ∞ M] [T2Space M] (h : Fin n → ℝ × ℂ → M)
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (h i))
    (hper : ∀ i t w, h i (t + 2 * Real.pi, w) = h i (t, w))
    (hinj : ∀ i x, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (h i) x))
    (heq : ∀ i j t t' w w', h i (t, w) = h j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi)) :
    Knot.Tube (coreLink h hs hper hinj heq) where
  toFun := h
  contMDiff' := hs
  periodic' := hper
  mfderiv_injective' := hinj
  injective' := heq
  core' _ _ := rfl

end Core

section Link

variable {T : Knot.Tube L} {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {e : L.complement → M} {h : Fin n → ℝ × ℂ → M} {r s : Fin n → ℤ}

/-- In a Hausdorff manifold, the new solid tori of a surgery form a tube of a link, the link of
their cores. -/
theorem exists_tube [IsManifold (𝓡 3) ∞ M] [T2Space M] (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    ∃ (K : Knot.Link (𝓡 3) M n) (T' : Knot.Tube K), ∀ i x, T' i x = h i x := by
  have hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (h i) := by
    intro i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hhs i
  have hinj : ∀ i x,
      Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (h i) x) := by
    intro i x
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (hbh i x).1
  exact ⟨_, coreTube h hs (apply_add_two_pi (fun i => (hhs i).continuous) hglue) hinj
    (fun i j t t' w w' hx => eq_of_apply_eq he hhs hbh hdet hglue hx), fun i x => rfl⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- A point of a new solid torus off the core is the image of a point of the old tube at the
same distance from the core. -/
theorem exists_tube_eq
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) {x : ℝ × ℂ} (hx : x.2 ≠ 0) :
    ∃ (y : L.complement) (t₁ : ℝ) (w₁ : ℂ),
      h i x = e y ∧ (y : Y) = T i (t₁, w₁) ∧ ‖w₁‖ = ‖x.2‖ := by
  obtain ⟨t, w⟩ := x
  obtain ⟨u, θ, rfl⟩ := exists_exp_eq hx
  refine ⟨_, _, _, apply_exp hglue i t u θ, coe_gluePoint T i _ _ _ _ t u θ, ?_⟩
  simp [Complex.norm_exp]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The image of a point of the old tube off the link is a point of the new solid torus at the
same distance from the core. -/
theorem exists_apply_eq (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) (y : L.complement) {t₁ : ℝ} {w₁ : ℂ} (hy : (y : Y) = T i (t₁, w₁)) :
    ∃ x : ℝ × ℂ, e y = h i x ∧ ‖x.2‖ = ‖w₁‖ := by
  have hw : w₁ ≠ 0 := by
    rintro rfl
    rw [T.core] at hy
    exact (L.mem_complement (y : Y)).1 y.2 i t₁ hy.symm
  obtain ⟨u, φ, rfl⟩ := exists_exp_eq hw
  have hd : (s i : ℝ) * p i - q i * r i = 1 := by exact_mod_cast hdet i
  refine ⟨((p i : ℝ) * t₁ - (q i : ℝ) * φ,
    Complex.exp ((u : ℂ) + (((s i : ℝ) * φ - (r i : ℝ) * t₁ : ℝ) : ℂ) * Complex.I)), ?_, ?_⟩
  · apply hglue
    rw [hy]
    have h1 : (q i : ℝ) * ((s i : ℝ) * φ - (r i : ℝ) * t₁) +
        (s i : ℝ) * ((p i : ℝ) * t₁ - (q i : ℝ) * φ) = t₁ := by
      linear_combination t₁ * hd
    have h2 : (p i : ℝ) * ((s i : ℝ) * φ - (r i : ℝ) * t₁) +
        (r i : ℝ) * ((p i : ℝ) * t₁ - (q i : ℝ) * φ) = φ := by
      linear_combination φ * hd
    rw [h1, h2]
  · simp [Complex.norm_exp]

/-- The exterior of a link with respect to a tube lies in the complement of the link. -/
theorem exterior_subset_complement (T : Knot.Tube L) {x : Y} (hx : x ∈ T.exterior) :
    x ∈ L.complement := by
  rw [L.mem_complement]
  intro i t hit
  apply hx
  rw [← hit, ← T.core i t, T.apply_mem_openTube_iff]
  simp

/-- The embedding of the exterior of the link into the surgered manifold: the restriction of
the embedding `e` of the complement. -/
def exteriorMap (T : Knot.Tube L) (e : L.complement → M) (x : T.exterior) : M :=
  e ⟨x.1, exterior_subset_complement T x.2⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The restriction of an embedding of the complement to the exterior is an embedding. -/
theorem isEmbedding_exteriorMap (he : Topology.IsEmbedding e) :
    Topology.IsEmbedding (exteriorMap T e) := by
  have h1 : Continuous fun x : T.exterior =>
      (⟨x.1, exterior_subset_complement T x.2⟩ : L.complement) :=
    continuous_subtype_val.subtype_mk _
  exact he.comp (Topology.IsEmbedding.of_comp h1 continuous_subtype_val
    Topology.IsEmbedding.subtypeVal)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Every point of the surgered manifold lies in the image of the exterior or in the interior
of a new solid torus. -/
theorem mem_range_exteriorMap_or (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (m : M) : m ∈ range (exteriorMap T e) ∨ ∃ i x, ‖x.2‖ < 1 ∧ h i x = m := by
  have hm : m ∈ range e ∪ ⋃ i, range (h i) := by
    rw [hcov]
    exact mem_univ m
  rcases hm with ⟨y, rfl⟩ | hm
  · by_cases hy : (y : Y) ∈ T.exterior
    · exact Or.inl ⟨⟨y, hy⟩, rfl⟩
    · right
      have hy' : (y : Y) ∈ T.openTube := not_not.1 hy
      obtain ⟨i, ⟨t₁, w₁⟩, ⟨-, hw₁⟩, hTy⟩ := mem_iUnion.1 hy'
      obtain ⟨x, hx1, hx2⟩ := exists_apply_eq hdet hglue i y hTy.symm
      refine ⟨i, x, ?_, hx1.symm⟩
      rw [hx2]
      simpa using hw₁
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hm
    by_cases hx : ‖x.2‖ < 1
    · exact Or.inr ⟨i, x, hx, rfl⟩
    · left
      have hx0 : x.2 ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hx
        exact hx one_pos
      obtain ⟨y, t₁, w₁, hy1, hy2, hy3⟩ := exists_tube_eq hglue i hx0
      have hy : (y : Y) ∈ T.exterior := by
        rw [hy2, T.apply_mem_exterior_iff, hy3]
        exact not_lt.1 hx
      exact ⟨⟨y, hy⟩, hy1.symm⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The interiors of the new solid tori do not meet the image of the exterior. -/
theorem apply_notMem_range_exteriorMap (he : Topology.IsEmbedding e)
    (hh : ∀ i, Continuous (h i))
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    (i : Fin n) {x : ℝ × ℂ} (hx : ‖x.2‖ < 1) : h i x ∉ range (exteriorMap T e) := by
  rintro ⟨x₀, hx₀⟩
  have hx0 : x.2 ≠ 0 := by
    intro h0
    apply core_notMem_range he.isInducing hh hglue i x.1
    refine ⟨⟨x₀.1, exterior_subset_complement T x₀.2⟩, ?_⟩
    rw [← h0]
    exact hx₀
  obtain ⟨y, t₁, w₁, hy1, hy2, hy3⟩ := exists_tube_eq hglue i hx0
  have hyx : (⟨x₀.1, exterior_subset_complement T x₀.2⟩ : L.complement) = y :=
    he.injective (hx₀.trans hy1)
  have h1 : (x₀ : Y) = T i (t₁, w₁) := by
    rw [← hy2, ← hyx]
  have h2 := x₀.2
  rw [h1, T.apply_mem_exterior_iff, hy3] at h2
  exact not_lt.2 h2 hx

/-- The image of the exterior is closed in the surgered manifold: its complement is the union of
the interiors of the new solid tori. -/
theorem isClosed_range_exteriorMap (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    IsClosed (range (exteriorMap T e)) := by
  have hh : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  have h1 : (range (exteriorMap T e))ᶜ = ⋃ i, h i '' {x : ℝ × ℂ | ‖x.2‖ < 1} := by
    ext m
    constructor
    · intro hm
      rcases mem_range_exteriorMap_or hcov hdet hglue m with h2 | ⟨i, x, hx, rfl⟩
      · exact absurd h2 hm
      · exact mem_iUnion.2 ⟨i, x, hx, rfl⟩
    · intro hm
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hm
      exact apply_notMem_range_exteriorMap he hh hglue i hx
  rw [← isOpen_compl_iff, h1]
  refine isOpen_iUnion fun i => ?_
  have ho : IsOpenMap (h i) :=
    Manifold.isOpenMap_of_bijective_mfderiv ((hhs i).of_le (by simp)) (hbh i)
  have hc : Continuous fun x : ℝ × ℂ => ‖x.2‖ := by fun_prop
  exact ho _ (isOpen_lt hc continuous_const)

/-- An oriented surgery is a Dehn surgery of topological spaces.  Given gluing data for the
surgery with coefficients `p i / q i` along the tube `T`, in a Hausdorff manifold, and a tube
`T'` there whose parametrizations are the maps `h i`, the restriction of `e` to the exterior of
the link and the closed unit solid tori of `T'` are gluing maps of a Dehn surgery along `T` with
the same coefficients. -/
theorem isDehnSurgeryVia [T2Space M] {K : Knot.Link (𝓡 3) M n} (T' : Knot.Tube K)
    (hT' : ∀ i x, T' i x = h i x) (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    IsDehnSurgeryVia T p q (exteriorMap T e) (fun i => T'.solidTorusMap i) := by
  have hh : ∀ i, Continuous (h i) := fun i => (hhs i).continuous
  have hsolid : ∀ i (x : ℝ × ℂ) (hx : ‖x.2‖ ≤ 1),
      T'.solidTorusMap i (⟨x.2, mem_closedBall_zero_iff.2 hx⟩, Circle.exp x.1) = h i x := by
    intro i x hx
    rw [T'.solidTorusMap_exp, hT']
  have hval : ∀ i (v : Metric.closedBall (0 : ℂ) 1 × Circle),
      T'.solidTorusMap i v = h i (Complex.arg (v.2 : ℂ), (v.1 : ℂ)) := fun i v => hT' i _
  refine ⟨fun i u => ⟨tubeCurve T i (p i) (q i) u, tubeCurve_mem_exterior T i (p i) (q i) u⟩,
    fun i u => rfl, ?_⟩
  refine ⟨⟨isEmbedding_exteriorMap he, isClosed_range_exteriorMap he hhs hbh hcov hdet hglue⟩,
    fun i => T'.isClosedEmbedding_solidTorusMap i,
    fun i k hik => T'.disjoint_range_solidTorusMap hik, ?_, ?_, ?_, ?_⟩
  · ext m
    refine ⟨fun _ => mem_univ m, fun _ => ?_⟩
    rcases mem_range_exteriorMap_or hcov hdet hglue m with h2 | ⟨i, x, hx, rfl⟩
    · exact Or.inl h2
    · exact Or.inr (mem_iUnion.2 ⟨i, _, hsolid i x hx.le⟩)
  · intro i
    ext m
    constructor
    · rintro ⟨⟨x₀, rfl⟩, ⟨v, hv⟩⟩
      replace hv : h i (Complex.arg (v.2 : ℂ), (v.1 : ℂ)) = exteriorMap T e x₀ :=
        (hval i v).symm.trans hv
      have hv0 : (v.1 : ℂ) ≠ 0 := by
        intro h0
        apply core_notMem_range he.isInducing hh hglue i (Complex.arg (v.2 : ℂ))
        refine ⟨⟨x₀.1, exterior_subset_complement T x₀.2⟩, ?_⟩
        have h1 : h i (Complex.arg (v.2 : ℂ), (0 : ℂ)) =
            h i (Complex.arg (v.2 : ℂ), (v.1 : ℂ)) := by rw [h0]
        exact (h1.trans hv).symm
      obtain ⟨y, t₁, w₁, hy1, hy2, hy3⟩ :=
        exists_tube_eq hglue i (x := (Complex.arg (v.2 : ℂ), (v.1 : ℂ))) hv0
      have hyx : (⟨x₀.1, exterior_subset_complement T x₀.2⟩ : L.complement) = y :=
        he.injective (hv.symm.trans hy1)
      have h1 : (x₀ : Y) = T i (t₁, w₁) := by
        rw [← hy2, ← hyx]
      have h2 : 1 ≤ ‖w₁‖ := by
        have h3 := x₀.2
        rwa [h1, T.apply_mem_exterior_iff] at h3
      have h3 : ‖w₁‖ ≤ 1 := by
        rw [hy3]
        exact mem_closedBall_zero_iff.1 v.1.2
      refine ⟨x₀, ?_, rfl⟩
      change (x₀ : Y) ∈ T.boundaryTorus i
      rw [h1, T.apply_mem_boundaryTorus_iff]
      exact ⟨rfl, le_antisymm h3 h2⟩
    · rintro ⟨x₀, hx₀, rfl⟩
      refine ⟨⟨x₀, rfl⟩, ?_⟩
      obtain ⟨⟨t₁, w₁⟩, ⟨-, hw₁⟩, hT⟩ := hx₀
      obtain ⟨x, hx1, hx2⟩ := exists_apply_eq hdet hglue i
        ⟨x₀.1, exterior_subset_complement T x₀.2⟩ hT.symm
      have hx3 : ‖x.2‖ ≤ 1 := by
        rw [hx2]
        exact (mem_sphere_zero_iff_norm.1 hw₁).le
      exact ⟨_, (hsolid i x hx3).trans hx1.symm⟩
  · intro i
    ext m
    constructor
    · rintro ⟨v, hv1, rfl⟩
      have hv1' : ‖(v.1 : ℂ)‖ = 1 := hv1
      have hv0 : (v.1 : ℂ) ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hv1'
        exact zero_ne_one hv1'
      obtain ⟨y, t₁, w₁, hy1, hy2, hy3⟩ :=
        exists_tube_eq hglue i (x := (Complex.arg (v.2 : ℂ), (v.1 : ℂ))) hv0
      have hb : (y : Y) ∈ T.boundaryTorus i := by
        rw [hy2, T.apply_mem_boundaryTorus_iff]
        exact ⟨rfl, hy3.trans hv1'⟩
      exact ⟨⟨y, T.boundaryTorus_subset_exterior i hb⟩, hb, hy1.symm.trans (hval i v).symm⟩
    · rintro ⟨x₀, hx₀, rfl⟩
      obtain ⟨⟨t₁, w₁⟩, ⟨-, hw₁⟩, hT⟩ := hx₀
      obtain ⟨x, hx1, hx2⟩ := exists_apply_eq hdet hglue i
        ⟨x₀.1, exterior_subset_complement T x₀.2⟩ hT.symm
      have hx3 : ‖x.2‖ = 1 := by
        rw [hx2]
        exact mem_sphere_zero_iff_norm.1 hw₁
      refine ⟨(⟨x.2, mem_closedBall_zero_iff.2 hx3.le⟩, Circle.exp x.1), hx3, ?_⟩
      exact (hsolid i x hx3.le).trans hx1.symm
  · intro i u
    change T'.solidTorusMap i (solidTorusMeridian u) =
      e ⟨tubeCurve T i (p i) (q i) u,
        exterior_subset_complement T (tubeCurve_mem_exterior T i (p i) (q i) u)⟩
    rw [hval]
    obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Circle.exp θ = u := ⟨Complex.arg (u : ℂ), Circle.exp_arg u⟩
    have h1 : ((solidTorusMeridian (Circle.exp θ)).1 : ℂ) =
        Complex.exp (((0 : ℝ) : ℂ) + (θ : ℂ) * Complex.I) := by
      simp [solidTorusMeridian, Circle.coe_exp]
    have h0 : Complex.arg (((solidTorusMeridian (Circle.exp θ)).2 : Circle) : ℂ) = 0 := by
      simp [solidTorusMeridian]
    rw [h0, h1, apply_exp hglue]
    congr 1
    apply Subtype.ext
    rw [coe_gluePoint]
    change _ = tubeCurve T i (p i) (q i) (Circle.exp θ)
    rw [tubeCurve_exp]
    simp

/-- An oriented surgery is a Dehn surgery of topological spaces: a Hausdorff manifold with
gluing data for the surgery with coefficients `p i / q i` along the tube `T` is obtained from
the exterior of the link by Dehn filling along the curves of slope `p i / q i`, as soon as that
exterior is a 3-manifold with boundary. -/
theorem isDehnSurgery_of_isTopologicalManifold [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (hN : TopManifold.IsTopologicalManifold 3 T.exterior) (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    IsDehnSurgery T p q M := by
  obtain ⟨K, T', hT'⟩ := exists_tube he hhs hbh hdet hglue
  exact (isDehnSurgeryVia T' hT' he hhs hbh hcov hdet hglue).isDehnSurgery_of_isTopologicalManifold
    hN

/-- An oriented surgery is a Dehn surgery of topological spaces: a Hausdorff manifold with
gluing data for the surgery with coefficients `p i / q i` along the tube `T`, in a second
countable manifold, is obtained from the exterior of the link by Dehn filling along the curves
of slope `p i / q i`. -/
theorem isDehnSurgery [IsManifold (𝓡 3) ∞ M]
    [SecondCountableTopology Y] [T2Space M] (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    IsDehnSurgery T p q M :=
  isDehnSurgery_of_isTopologicalManifold T.isTopologicalManifold_exterior he hhs hbh hcov hdet
    hglue

/-- The result of a surgery on a compact manifold is compact, if it is Hausdorff: it is covered
by the image of the exterior of the link and finitely many closed solid tori. -/
theorem compactSpace [IsManifold (𝓡 3) ∞ M]
    [CompactSpace Y] [T2Space M] (he : Topology.IsEmbedding e)
    (hhs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (h i))
    (hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x))
    (hcov : (range e ∪ ⋃ i, range (h i)) = univ)
    (hdet : ∀ i, s i * p i - q i * r i = 1)
    (hglue : ∀ (i : Fin n) (y : L.complement) (t u θ : ℝ),
      (y : Y) = T i ((q i : ℝ) * θ + (s i : ℝ) * t,
        Complex.exp ((u : ℂ) + (((p i : ℝ) * θ + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = h i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) :
    CompactSpace M := by
  obtain ⟨K, T', hT'⟩ := exists_tube he hhs hbh hdet hglue
  obtain ⟨c, -, hj, hg, -, hcov', -⟩ := isDehnSurgeryVia T' hT' he hhs hbh hcov hdet hglue
  have : CompactSpace T.exterior := isCompact_iff_compactSpace.1 T.isClosed_exterior.isCompact
  rw [← isCompact_univ_iff, ← hcov']
  exact (isCompact_range hj.continuous).union
    (isCompact_iUnion fun i => isCompact_range (hg i).continuous)

end Link

end Manifold3.SurgeryData
