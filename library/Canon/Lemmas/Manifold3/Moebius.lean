/-
The Möbius band in the open solid torus is one-sided.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# The Möbius band in the open solid torus

The open solid torus is `ℂ × Circle`. The Möbius band `Manifold3.moebiusBand` is the image of
`ℝ × Circle` under `(r, u) ↦ (r u, u²)`. It is a closed subset, and it is one-sided: every
continuous push-off of the band meets the band again (`moebiusBand_pushoff_meets`), so the band
has no bicollar (`moebiusBand_not_bicollared`) and not even a collar on one side
(`moebiusBand_not_collared`). No neighbourhood condition on the collar is needed. The same holds
for the band `moebiusBandIn D` inside a solid torus `D × Circle` with `0 ∈ D`, such as the closed
solid torus over the closed unit disc.

The proof pushes the core circle off itself: if the pushed core missed the band, the identity of
the circle would be the square of a continuous self-map of the circle.
-/

open Topology Set

namespace Manifold3

/-- The Möbius band inside the open solid torus `ℂ × Circle`: the image of `ℝ × Circle` under
`(r, u) ↦ (r u, u²)`, which identifies `(r, u)` with `(-r, -u)`. Its core is `{0} × Circle`, and
over the point `u²` of the circle it is the real line through `u` in the disc coordinate. -/
def moebiusBand : Set (ℂ × Circle) :=
  range fun p : ℝ × Circle => (((p.1 : ℂ) * (p.2 : ℂ)), p.2 ^ 2)

/-- Membership in the Möbius band, spelled out. -/
theorem mem_moebiusBand_iff {z : ℂ} {w : Circle} :
    (z, w) ∈ moebiusBand ↔ ∃ r : ℝ, ∃ u : Circle, z = r * u ∧ w = u ^ 2 := by
  constructor
  · rintro ⟨⟨r, u⟩, h⟩
    exact ⟨r, u, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · rintro ⟨r, u, rfl, rfl⟩
    exact ⟨(r, u), rfl⟩

/-- Every point of the circle is a square. -/
theorem exists_circle_sq_eq (w : Circle) : ∃ u : Circle, u ^ 2 = w := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  refine ⟨Circle.exp (t / 2), ?_⟩
  rw [pow_two, ← Circle.exp_add]
  congr 1
  ring

/-- The core circle `{0} × Circle` lies in the Möbius band. -/
theorem zero_mem_moebiusBand (w : Circle) : ((0 : ℂ), w) ∈ moebiusBand := by
  obtain ⟨u, rfl⟩ := exists_circle_sq_eq w
  exact mem_moebiusBand_iff.mpr ⟨0, u, by simp, rfl⟩

/-- The identity of the circle is not the square of a continuous self-map of the circle. -/
theorem not_exists_continuous_circle_sqrt :
    ¬ ∃ g : Circle → Circle, Continuous g ∧ ∀ x, g x ^ 2 = x := by
  rintro ⟨g, hg, hsq⟩
  have hA : IsClosed (range g) := (isCompact_range hg).isClosed
  have hB : IsClosed (range fun x => -g x) := (isCompact_range hg.neg).isClosed
  have hcover : (univ : Set Circle) ⊆ range g ∪ range fun x => -g x := by
    intro y _
    have h1 : g (y ^ 2) ^ 2 = y ^ 2 := hsq _
    have h2 : ((g (y ^ 2) : Circle) : ℂ) ^ 2 = (y : ℂ) ^ 2 := by
      have := congrArg (fun c : Circle => (c : ℂ)) h1
      simpa using this
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h
    · left
      exact ⟨y ^ 2, Circle.ext h⟩
    · right
      refine ⟨y ^ 2, Circle.ext ?_⟩
      simp [h]
  have hne := isPreconnected_closed_iff.mp (isPreconnected_univ (α := Circle)) _ _ hA hB hcover
    ⟨g 1, mem_univ _, mem_range_self 1⟩ ⟨-g 1, mem_univ _, ⟨1, rfl⟩⟩
  obtain ⟨y, -, ⟨a, ha⟩, ⟨b, hb⟩⟩ := hne
  have hb' : -g b = y := hb
  have hab : a = b := by
    rw [← hsq a, ← hsq b, ha, ← hb']
    simp
  subst hab
  rw [← hb'] at ha
  exact Circle.neg_ne_self (g a) ha.symm

/-- A continuous map into the circle that omits the point `-1` has a continuous square root. -/
theorem exists_continuous_sqrt_of_ne_neg_one {X : Type*} [TopologicalSpace X] (q : X → Circle)
    (hq : Continuous q) (h : ∀ x, q x ≠ -1) :
    ∃ r : X → Circle, Continuous r ∧ ∀ x, r x ^ 2 = q x := by
  refine ⟨fun x => Circle.exp (Complex.arg (q x : ℂ) / 2), ?_, fun x => ?_⟩
  · refine Circle.exp.continuous.comp (Continuous.div_const ?_ 2)
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hslit : ((q x : Circle) : ℂ) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra hcon
      push Not at hcon
      obtain ⟨hre, him⟩ := hcon
      have hn : Complex.normSq (q x : ℂ) = 1 := Circle.normSq_coe _
      rw [Complex.normSq_apply, him] at hn
      have hre2 : (q x : ℂ).re = -1 := by nlinarith
      apply h x
      apply Circle.ext
      apply Complex.ext <;> simp [hre2, him]
    have hc : ContinuousAt (fun y => ((q y : Circle) : ℂ)) x :=
      (continuous_subtype_val.comp hq).continuousAt
    exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hslit) hc
  · rw [pow_two, ← Circle.exp_add, add_halves]
    exact Circle.exp_arg _

/-- A continuous map into the circle that omits some point has a continuous square root. -/
theorem exists_continuous_sqrt_of_ne {X : Type*} [TopologicalSpace X] (q : X → Circle)
    (hq : Continuous q) (a : Circle) (h : ∀ x, q x ≠ a) :
    ∃ r : X → Circle, Continuous r ∧ ∀ x, r x ^ 2 = q x := by
  obtain ⟨s, hs⟩ := exists_circle_sq_eq (-a)
  obtain ⟨r, hr, hr2⟩ := exists_continuous_sqrt_of_ne_neg_one (fun x => q x / (-a))
    (hq.div_const _) (fun x hx => h x (by
      have : q x = -1 * -a := div_eq_iff_eq_mul.mp hx
      rw [this, neg_mul_neg, one_mul]))
  refine ⟨fun x => s * r x, continuous_const.mul hr, fun x => ?_⟩
  rw [mul_pow, hs, hr2]
  simp

/-- Every continuous deformation of the core circle of the open solid torus meets the Möbius
band: if `Φ : Circle × J → ℂ × Circle` is continuous and `Φ (x, j0) = (0, x)`, then for every
parameter `j` near `j0` some point `Φ (x, j)` lies on the band. -/
theorem moebiusBand_core_pushoff_meets {J : Type*} [TopologicalSpace J] {j0 : J}
    (Φ : Circle × J → ℂ × Circle) (hΦ : Continuous Φ) (hΦ0 : ∀ x, Φ (x, j0) = (0, x)) :
    ∀ᶠ j in 𝓝 j0, ∃ x : Circle, Φ (x, j) ∈ moebiusBand := by
  -- near `j0` the circle coordinate of the pushed core is never antipodal to the start
  let O : Set (Circle × J) := {p | (Φ p).2 / p.1 ≠ -1}
  have hO : IsOpen O := by
    have hc : Continuous fun p : Circle × J => (Φ p).2 / p.1 :=
      (continuous_snd.comp hΦ).div' continuous_fst
    exact isClosed_singleton.isOpen_compl.preimage hc
  have hcore : (univ : Set Circle) ×ˢ ({j0} : Set J) ⊆ O := by
    rintro ⟨x, j⟩ ⟨-, hj⟩
    rw [mem_singleton_iff] at hj
    subst hj
    change (Φ (x, j)).2 / x ≠ -1
    rw [hΦ0]
    simp only [div_self']
    intro h1
    have : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
    norm_num at this
  obtain ⟨U, V, -, hVo, hU, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hcore
  have hVmem : V ∈ 𝓝 j0 := hVo.mem_nhds (hV rfl)
  filter_upwards [hVmem] with j hj
  by_contra hno
  push Not at hno
  -- the pushed core at level `j` misses the band
  have hmiss : ∀ x : Circle, Φ (x, j) ∉ moebiusBand := hno
  have hz0 : ∀ x : Circle, (Φ (x, j)).1 ≠ 0 := by
    intro x h0
    apply hmiss x
    have : Φ (x, j) = (0, (Φ (x, j)).2) := Prod.ext h0 rfl
    rw [this]
    exact zero_mem_moebiusBand _
  have hcontz : Continuous fun x : Circle => (Φ (x, j)).1 :=
    continuous_fst.comp (hΦ.comp (continuous_id.prodMk continuous_const))
  have hcontw : Continuous fun x : Circle => (Φ (x, j)).2 :=
    continuous_snd.comp (hΦ.comp (continuous_id.prodMk continuous_const))
  -- the direction of the disc coordinate
  let u : Circle → Circle := fun x => ⟨(Φ (x, j)).1 / ‖(Φ (x, j)).1‖, by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm]
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr (hz0 x))]⟩
  have hu : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    refine hcontz.div ?_ fun x => ?_
    · exact Complex.continuous_ofReal.comp hcontz.norm
    · exact_mod_cast norm_ne_zero_iff.mpr (hz0 x)
  have hucoe : ∀ x, (u x : ℂ) = (Φ (x, j)).1 / ‖(Φ (x, j)).1‖ := fun x => rfl
  -- the two circle-valued maps that omit a point
  have hv : ∀ x, u x ^ 2 / (Φ (x, j)).2 ≠ 1 := by
    intro x h1
    apply hmiss x
    have hw : (Φ (x, j)).2 = u x ^ 2 := (div_eq_one.mp h1).symm
    have hnz : ((‖(Φ (x, j)).1‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (hz0 x)
    have : Φ (x, j) = ((Φ (x, j)).1, (Φ (x, j)).2) := rfl
    rw [this]
    exact mem_moebiusBand_iff.mpr ⟨‖(Φ (x, j)).1‖, u x, by rw [hucoe]; field_simp, hw⟩
  have hp : ∀ x, (Φ (x, j)).2 / x ≠ -1 := fun x =>
    hUV (show (x, j) ∈ U ×ˢ V from ⟨hU (mem_univ x), hj⟩)
  obtain ⟨rv, hrv, hrv2⟩ := exists_continuous_sqrt_of_ne (fun x => u x ^ 2 / (Φ (x, j)).2)
    ((hu.pow 2).div' hcontw) 1 hv
  obtain ⟨rp, hrp, hrp2⟩ := exists_continuous_sqrt_of_ne (fun x => (Φ (x, j)).2 / x)
    (hcontw.div' continuous_id) (-1) hp
  refine not_exists_continuous_circle_sqrt ⟨fun x => u x / (rv x * rp x),
    hu.div' (hrv.mul hrp), fun x => ?_⟩
  rw [div_pow, mul_pow, hrv2, hrp2, div_mul_div_cancel, div_div_self']

/-- Every continuous push-off of the Möbius band meets the band again: if `b` is a continuous
family of maps of the band into the open solid torus, indexed by a space `J`, which is the
inclusion at the parameter `j0`, then for every parameter `j` near `j0` some point of the band
is mapped into the band. (For a two-sided surface a bicollar pushes the surface off itself.) -/
theorem moebiusBand_pushoff_meets {J : Type*} [TopologicalSpace J] {j0 : J}
    (b : moebiusBand × J → ℂ × Circle) (hb : Continuous b) (hb0 : ∀ s, b (s, j0) = s) :
    ∀ᶠ j in 𝓝 j0, ∃ s : moebiusBand, b (s, j) ∈ moebiusBand := by
  let κ : Circle → moebiusBand := fun x => ⟨(0, x), zero_mem_moebiusBand x⟩
  have hκ : Continuous κ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have h := moebiusBand_core_pushoff_meets (j0 := j0) (fun p : Circle × J => b (κ p.1, p.2))
    (hb.comp ((hκ.comp continuous_fst).prodMk continuous_snd)) (fun x => hb0 (κ x))
  filter_upwards [h] with j hj
  obtain ⟨x, hx⟩ := hj
  exact ⟨κ x, hx⟩

/-- A family of maps `b : S × J → V` that is the inclusion of `S` at a non-isolated parameter
`j0`, and that maps some point of `S` into `S` for every parameter near `j0`, is not
injective. -/
theorem not_injective_of_eventually_meets {V J : Type*} [TopologicalSpace J] {S : Set V} {j0 : J}
    (hj0 : j0 ∈ closure ({j0}ᶜ : Set J)) (b : S × J → V) (hb0 : ∀ s, b (s, j0) = s)
    (hev : ∀ᶠ j in 𝓝 j0, ∃ s : S, b (s, j) ∈ S) : ¬ Function.Injective b := by
  intro hinj
  obtain ⟨T, hT, hTsub⟩ := Filter.eventually_iff_exists_mem.mp hev
  obtain ⟨W, hWT, hWo, hjW⟩ := mem_nhds_iff.mp hT
  obtain ⟨j, hjW', hjne⟩ := mem_closure_iff.mp hj0 W hWo hjW
  obtain ⟨s, hs⟩ := hTsub j (hWT hjW')
  have h1 : b (⟨b (s, j), hs⟩, j0) = b (s, j) := hb0 _
  have h2 : j0 = j := congrArg Prod.snd (hinj h1)
  exact hjne h2.symm

/-- The point `0` of the interval `[-1, 1]` is not isolated. -/
theorem zero_mem_closure_compl_Icc :
    (⟨0, by constructor <;> norm_num⟩ : Icc (-1 : ℝ) 1) ∈
      closure ({⟨0, by constructor <;> norm_num⟩}ᶜ : Set (Icc (-1 : ℝ) 1)) := by
  rw [closure_subtype]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Subtype.val ''
      ({⟨0, by constructor <;> norm_num⟩}ᶜ : Set (Icc (-1 : ℝ) 1)) := by
    intro x hx
    refine ⟨⟨x, by linarith [hx.1], hx.2⟩, ?_, rfl⟩
    intro h
    exact hx.1.ne' (congrArg Subtype.val h)
  refine closure_mono hsub ?_
  rw [closure_Ioc (by norm_num)]
  exact ⟨le_refl _, by norm_num⟩

/-- The point `0` of the unit interval is not isolated. -/
theorem zero_mem_closure_compl_unitInterval :
    (0 : unitInterval) ∈ closure ({0}ᶜ : Set unitInterval) := by
  rw [closure_subtype]
  have hsub : Ioc (0 : ℝ) 1 ⊆ Subtype.val '' ({(0 : unitInterval)}ᶜ : Set unitInterval) := by
    intro x hx
    refine ⟨⟨x, hx.1.le, hx.2⟩, ?_, rfl⟩
    intro h
    exact hx.1.ne' (congrArg Subtype.val h)
  refine closure_mono hsub ?_
  rw [closure_Ioc (by norm_num)]
  exact ⟨le_refl _, by norm_num⟩

/-- No continuous family of maps of the Möbius band into the open solid torus that is the
inclusion at a non-isolated parameter `j0` is injective. -/
theorem moebiusBand_pushoff_not_injective {J : Type*} [TopologicalSpace J] {j0 : J}
    (hj0 : j0 ∈ closure ({j0}ᶜ : Set J)) (b : moebiusBand × J → ℂ × Circle) (hb : Continuous b)
    (hb0 : ∀ s, b (s, j0) = s) : ¬ Function.Injective b :=
  not_injective_of_eventually_meets hj0 b hb0 (moebiusBand_pushoff_meets b hb hb0)

/-- The Möbius band is not bicollared in the open solid torus: no topological embedding of
`moebiusBand × [-1, 1]` restricts to the inclusion on the level `0`. -/
theorem moebiusBand_not_bicollared :
    ¬ ∃ b : moebiusBand × Icc (-1 : ℝ) 1 → ℂ × Circle,
      IsEmbedding b ∧ ∀ (x : moebiusBand) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → b (x, t) = x := by
  rintro ⟨b, hb, hb0⟩
  exact moebiusBand_pushoff_not_injective zero_mem_closure_compl_Icc b hb.continuous
    (fun s => hb0 s _ rfl) hb.injective

/-- The Möbius band has not even a collar on one side in the open solid torus: no topological
embedding of `moebiusBand × [0, 1]` restricts to the inclusion on the level `0`. -/
theorem moebiusBand_not_collared :
    ¬ ∃ b : moebiusBand × unitInterval → ℂ × Circle, IsEmbedding b ∧ ∀ x, b (x, 0) = x := by
  rintro ⟨b, hb, hb0⟩
  exact moebiusBand_pushoff_not_injective zero_mem_closure_compl_unitInterval b hb.continuous
    hb0 hb.injective

/-- The Möbius band is not two-sided in the open solid torus, whatever subset `B` is taken as
the boundary: there is no homeomorphism `h` of `moebiusBand × [-1, 1]` onto a neighbourhood of
the band with `h (x, 0) = x` that meets `B` in the part over the points of the band in `B`. -/
theorem moebiusBand_not_twoSided (B : Set (ℂ × Circle)) :
    ¬ ∃ h : moebiusBand × Icc (-1 : ℝ) 1 → ℂ × Circle, IsEmbedding h ∧
      (∀ (x : moebiusBand) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ moebiusBand ∧ h '' {p | (p.1 : ℂ × Circle) ∈ B} = range h ∩ B := by
  rintro ⟨h, hh, h0, -, -⟩
  exact moebiusBand_not_bicollared ⟨h, hh, h0⟩

/-- The Möbius band inside the solid torus `D × Circle` over a set `D` of complex numbers, for
instance the closed unit disc: the points of `D × Circle` that lie on `moebiusBand`. -/
def moebiusBandIn (D : Set ℂ) : Set (D × Circle) :=
  {p | ((p.1 : ℂ), p.2) ∈ moebiusBand}

/-- Every continuous push-off of the Möbius band of a solid torus `D × Circle`, `0 ∈ D`, meets
the band again. -/
theorem moebiusBandIn_pushoff_meets {D : Set ℂ} (hD : (0 : ℂ) ∈ D) {J : Type*}
    [TopologicalSpace J] {j0 : J} (b : moebiusBandIn D × J → D × Circle) (hb : Continuous b)
    (hb0 : ∀ s, b (s, j0) = s) :
    ∀ᶠ j in 𝓝 j0, ∃ s : moebiusBandIn D, b (s, j) ∈ moebiusBandIn D := by
  let κ : Circle → moebiusBandIn D := fun x => ⟨(⟨0, hD⟩, x), zero_mem_moebiusBand x⟩
  have hκ : Continuous κ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let ι : D × Circle → ℂ × Circle := fun p => ((p.1 : ℂ), p.2)
  have hι : Continuous ι := by fun_prop
  have h := moebiusBand_core_pushoff_meets (j0 := j0) (fun p : Circle × J => ι (b (κ p.1, p.2)))
    (hι.comp (hb.comp ((hκ.comp continuous_fst).prodMk continuous_snd)))
    (fun x => by
      change ι (b (κ x, j0)) = (0, x)
      rw [hb0])
  filter_upwards [h] with j hj
  obtain ⟨x, hx⟩ := hj
  exact ⟨κ x, hx⟩

/-- The Möbius band of a solid torus `D × Circle`, `0 ∈ D`, is not bicollared: no topological
embedding of `moebiusBandIn D × [-1, 1]` restricts to the inclusion on the level `0`. -/
theorem moebiusBandIn_not_bicollared {D : Set ℂ} (hD : (0 : ℂ) ∈ D) :
    ¬ ∃ b : moebiusBandIn D × Icc (-1 : ℝ) 1 → D × Circle,
      IsEmbedding b ∧ ∀ (x : moebiusBandIn D) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → b (x, t) = x := by
  rintro ⟨b, hb, hb0⟩
  exact not_injective_of_eventually_meets zero_mem_closure_compl_Icc b (fun s => hb0 s _ rfl)
    (moebiusBandIn_pushoff_meets hD b hb.continuous (fun s => hb0 s _ rfl)) hb.injective

/-- The Möbius band of a solid torus `D × Circle`, `0 ∈ D`, has no collar on one side. -/
theorem moebiusBandIn_not_collared {D : Set ℂ} (hD : (0 : ℂ) ∈ D) :
    ¬ ∃ b : moebiusBandIn D × unitInterval → D × Circle, IsEmbedding b ∧ ∀ x, b (x, 0) = x := by
  rintro ⟨b, hb, hb0⟩
  exact not_injective_of_eventually_meets zero_mem_closure_compl_unitInterval b hb0
    (moebiusBandIn_pushoff_meets hD b hb.continuous hb0) hb.injective

/-- The Möbius band of a solid torus `D × Circle`, `0 ∈ D`, is not two-sided, whatever subset
`B` is taken as the boundary: it has no bicollar neighbourhood. -/
theorem moebiusBandIn_not_twoSided {D : Set ℂ} (hD : (0 : ℂ) ∈ D) (B : Set (D × Circle)) :
    ¬ ∃ h : moebiusBandIn D × Icc (-1 : ℝ) 1 → D × Circle, IsEmbedding h ∧
      (∀ (x : moebiusBandIn D) (t : Icc (-1 : ℝ) 1), (t : ℝ) = 0 → h (x, t) = x) ∧
      range h ∈ 𝓝ˢ (moebiusBandIn D) ∧ h '' {p | (p.1 : D × Circle) ∈ B} = range h ∩ B := by
  rintro ⟨h, hh, h0, -, -⟩
  exact moebiusBandIn_not_bicollared hD ⟨h, hh, h0⟩

/-- The Möbius band, by an equation: `(z, w)` lies on it exactly when `z² w̄` is a non-negative
real number. -/
theorem mem_moebiusBand_iff_conj {z : ℂ} {w : Circle} :
    (z, w) ∈ moebiusBand ↔
      (z ^ 2 * (starRingEnd ℂ) (w : ℂ)).im = 0 ∧ 0 ≤ (z ^ 2 * (starRingEnd ℂ) (w : ℂ)).re := by
  have hww : ∀ c : Circle, (c : ℂ) * (starRingEnd ℂ) (c : ℂ) = 1 := by
    intro c
    rw [Complex.mul_conj, Circle.normSq_coe]
    simp
  rw [mem_moebiusBand_iff]
  constructor
  · rintro ⟨r, u, rfl, rfl⟩
    have : ((r : ℂ) * (u : ℂ)) ^ 2 * (starRingEnd ℂ) ((u ^ 2 : Circle) : ℂ) =
        ((r ^ 2 : ℝ) : ℂ) := by
      have h := hww (u ^ 2)
      rw [Circle.coe_pow] at h ⊢
      rw [mul_pow, mul_assoc, h]
      simp
    rw [this]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  · rintro ⟨him, hre⟩
    obtain ⟨u, rfl⟩ := exists_circle_sq_eq w
    set ρ : ℝ := (z ^ 2 * (starRingEnd ℂ) ((u ^ 2 : Circle) : ℂ)).re with hρ
    have hval : z ^ 2 * (starRingEnd ℂ) ((u ^ 2 : Circle) : ℂ) = (ρ : ℂ) :=
      Complex.ext (by rw [Complex.ofReal_re]) (by rw [Complex.ofReal_im]; exact him)
    have hz2 : z ^ 2 = (ρ : ℂ) * (u : ℂ) ^ 2 := by
      have h := hww (u ^ 2)
      rw [Circle.coe_pow] at h hval
      calc z ^ 2 = z ^ 2 * ((u : ℂ) ^ 2 * (starRingEnd ℂ) ((u : ℂ) ^ 2)) := by rw [h, mul_one]
        _ = z ^ 2 * (starRingEnd ℂ) ((u : ℂ) ^ 2) * (u : ℂ) ^ 2 := by ring
        _ = (ρ : ℂ) * (u : ℂ) ^ 2 := by rw [hval]
    have hsq : z ^ 2 = (((Real.sqrt ρ : ℝ) : ℂ) * (u : ℂ)) ^ 2 := by
      rw [hz2, mul_pow]
      congr 1
      rw [← Complex.ofReal_pow, Real.sq_sqrt hre]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨Real.sqrt ρ, u, h, rfl⟩
    · exact ⟨-Real.sqrt ρ, u, by rw [h]; push_cast; ring, rfl⟩

/-- The Möbius band is a closed subset of the open solid torus. -/
theorem isClosed_moebiusBand : IsClosed moebiusBand := by
  have hc : Continuous fun p : ℂ × Circle => p.1 ^ 2 * (starRingEnd ℂ) (p.2 : ℂ) :=
    (continuous_fst.pow 2).mul
      (Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_snd))
  have hEq : moebiusBand = {p : ℂ × Circle | (p.1 ^ 2 * (starRingEnd ℂ) (p.2 : ℂ)).im = 0} ∩
      {p : ℂ × Circle | 0 ≤ (p.1 ^ 2 * (starRingEnd ℂ) (p.2 : ℂ)).re} := by
    ext ⟨z, w⟩
    exact mem_moebiusBand_iff_conj
  rw [hEq]
  exact (isClosed_eq (Complex.continuous_im.comp hc) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp hc))

end Manifold3
