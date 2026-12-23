/-
The Seifert fibration of the result of a surgery on a torus knot.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.Manifold3.SeifertFibred.Sphere
import Canon.Lemmas.Manifold3.TorusKnotSurgery.EquivariantTube
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Manifold.Orientation.ModelChange

/-!
# Surgery on a torus knot gives a Seifert fibred manifold

Let a manifold `M` contain the complement of the torus knot `T(p, q)` and a solid torus, glued to
the untwisted tube of the knot with the matrix `(Q s; m r)`, `m ≠ 0`. The orbit map of the circle
action of which the knot is an orbit extends to a continuous map of `M` onto the 2-sphere: on the
core of the new solid torus it takes the value of the knot. Its point inverses are the fibres of a
Seifert fibration, of type `(-r, m)` around the new core.

## Main results

* `Manifold3.TorusKnotSurgery.exists_fibreMap`: the map onto the sphere.
* `Manifold3.TorusKnotSurgery.exists_nhds_core`: the fibred solid torus around the new core.
* `Manifold3.TorusKnotSurgery.exists_nhds_range`: fibred solid tori in the complement of the knot.
* `Manifold3.TorusKnotSurgery.exists_seifertFibration_of_fibreMap`: the Seifert fibration and
  its base.
-/

open scoped Manifold ContDiff Topology
open Real Set Metric Knot Manifold3.WeightedAction Manifold3.SurgeryData

noncomputable section

namespace Manifold3.TorusKnotSurgery

variable {p q : ℤ} {hpq : Int.gcd p q = 1} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {e : (torusKnot p q hpq).complement → M} {h : ℝ × ℂ → M} {m Q r s : ℤ}

/-- The gluing rule along the untwisted tube: `h (t, exp (u + θ i))` is the image under `e` of the
point of parameters `(Q θ + s t, exp (u + (m θ + r t) i))` of the tube. -/
def IsGlued (e : (torusKnot p q hpq).complement → M) (h : ℝ × ℂ → M) (m Q r s : ℤ) : Prop :=
  ∀ (y : (torusKnot p q hpq).complement) (t u θ : ℝ),
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = TorusKnotTube.tube p q hpq 0 0
      ((Q : ℝ) * θ + (s : ℝ) * t,
        Complex.exp ((u : ℂ) + (((m : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
    e y = h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))

omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The gluing rule, for the constant families used by the lemmas on surgery data. -/
theorem IsGlued.family (hg : IsGlued e h m Q r s) :
    ∀ (i : Fin 1) (y : (torusKnot p q hpq).complement) (t u θ : ℝ),
      (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = TorusKnotTube.tube p q hpq 0 i
        (((fun _ : Fin 1 => Q) i : ℝ) * θ + ((fun _ : Fin 1 => s) i : ℝ) * t,
          Complex.exp ((u : ℂ) + ((((fun _ : Fin 1 => m) i : ℝ) * θ +
            ((fun _ : Fin 1 => r) i : ℝ) * t : ℝ) : ℂ) * Complex.I)) →
      e y = (fun _ : Fin 1 => h) i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  intro i
  rw [Subsingleton.elim i 0]
  exact hg

/-- A map `Ψ` of `M` is a fibre map for the gluing data if it is the orbit map on the complement
of the knot and the value of the knot on the new core. -/
def IsFibreMap (e : (torusKnot p q hpq).complement → M) (h : ℝ × ℂ → M)
    (Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  (∀ y, Ψ (e y) = orbitMap q p y) ∧ ∀ t : ℝ, Ψ (h (t, 0)) = discValue hpq 0

variable (he : Topology.IsOpenEmbedding e) (hhs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ h)
  (hbh : ∀ x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) h x))
  (hcov : range e ∪ range h = univ) (hdet : s * m - Q * r = 1) (hg : IsGlued e h m Q r s)
  (hp : p ≠ 0) (hq : q ≠ 0)

include he hhs hbh hdet hg in
/-- The new solid torus as an open embedding of `ℂ × S¹`. -/
theorem exists_coreMap : ∃ g : ℂ × Circle → M, Topology.IsOpenEmbedding g ∧
    ∀ (t : ℝ) (w : ℂ), g (w, Circle.exp t) = h (t, w) := by
  obtain ⟨K, T', hT'⟩ := exists_tube (T := TorusKnotTube.tube p q hpq 0) (h := fun _ => h)
    (p := fun _ => m) (q := fun _ => Q) (r := fun _ => r) (s := fun _ => s) he.isEmbedding
    (fun _ => hhs) (fun _ => hbh) (fun _ => hdet) hg.family
  refine ⟨(fun x : Circle × ℂ => T' 0 (Complex.arg (x.1 : ℂ), x.2)) ∘ Prod.swap,
    T'.isOpenEmbedding_apply_arg.comp (Homeomorph.prodComm _ _).isOpenEmbedding, fun t w => ?_⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk]
  rw [T'.apply_arg_exp 0 t w, hT']

include he hhs hg in
omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The new core misses the complement of the knot. -/
theorem core_notMem_range (t : ℝ) : h (t, 0) ∉ range e :=
  SurgeryData.core_notMem_range (T := TorusKnotTube.tube p q hpq 0) (h := fun _ => h)
    (p := fun _ => m) (q := fun _ => Q) (r := fun _ => r) (s := fun _ => s) he.isInducing
    (fun _ => hhs.continuous) hg.family 0 t

include hg hp hq in
omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A fibre map off the new core, in exponential coordinates. -/
theorem IsFibreMap.apply_exp {Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hΨ : IsFibreMap e h Ψ) (t u θ : ℝ) :
    Ψ (h (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
      discValue hpq (Complex.exp ((u : ℂ) + (((m : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
  have hy : TorusKnotTube.tube p q hpq 0 0 ((Q : ℝ) * θ + (s : ℝ) * t,
      Complex.exp ((u : ℂ) + (((m : ℝ) * θ + (r : ℝ) * t : ℝ) : ℂ) * Complex.I)) ∈
      (torusKnot p q hpq).complement := by
    by_contra hy
    rw [← orbitMap_eq_discValue_zero_iff hpq hp hq, orbitMap_tube hpq hp hq] at hy
    exact Complex.exp_ne_zero _ (discValue_injective hpq hp hq hy)
  rw [← hg ⟨_, hy⟩ t u θ rfl, hΨ.1, orbitMap_tube hpq hp hq]

include hg hp hq in
omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- A fibre map on the whole new solid torus: a disc coordinate `w` of the new torus goes to the
disc coordinate `‖w‖ dir(w) ^ m a ^ r` of the old one. -/
theorem IsFibreMap.apply_coreMap {Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hΨ : IsFibreMap e h Ψ) {g : ℂ × Circle → M}
    (hgh : ∀ (t : ℝ) (w : ℂ), g (w, Circle.exp t) = h (t, w)) (w : ℂ) (a : Circle) :
    Ψ (g (w, a)) = discValue hpq ((‖w‖ : ℂ) * (dir w ^ m * ((a ^ r : Circle) : ℂ))) := by
  obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = a := ⟨_, Circle.exp_arg a⟩
  rw [hgh]
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hΨ.2]
  obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
    ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw]⟩
  rw [hΨ.apply_exp hg hp hq]
  congr 1
  have hn : (‖Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)‖ : ℂ) = Complex.exp (u : ℂ) := by
    rw [Complex.norm_exp]
    simp
  have hd : dir (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) = (Circle.exp θ : ℂ) := by
    rw [dir, hn, Complex.exp_add, Circle.coe_exp, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  rw [hd, hn, ← Circle.coe_zpow, ← Circle.coe_mul, ← Circle.exp_zsmul, ← Circle.exp_zsmul,
    ← Circle.exp_add, Circle.coe_exp, ← Complex.exp_add, zsmul_eq_mul, zsmul_eq_mul]

include hg hp hq in
omit [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The fibre map keeps the distance from the core. -/
theorem IsFibreMap.exists_discValue {Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hΨ : IsFibreMap e h Ψ) {g : ℂ × Circle → M}
    (hgh : ∀ (t : ℝ) (w : ℂ), g (w, Circle.exp t) = h (t, w)) (x : ℂ × Circle) :
    ∃ w' : ℂ, ‖w'‖ = ‖x.1‖ ∧ Ψ (g x) = discValue hpq w' := by
  refine ⟨_, ?_, hΨ.apply_coreMap hg hp hq hgh x.1 x.2⟩
  rcases eq_or_ne x.1 0 with h0 | h0
  · simp [h0]
  · rw [norm_mul, norm_mul, norm_zpow, norm_dir h0, one_zpow, Circle.norm_coe, one_mul, mul_one,
      Complex.norm_real, norm_norm]

include he hhs hbh hcov hdet hg hp hq in
/-- There is a continuous fibre map of `M` onto the sphere. -/
theorem exists_fibreMap : ∃ Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    IsFibreMap e h Ψ ∧ Continuous Ψ ∧ Function.Surjective Ψ := by
  classical
  let Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun a =>
    if ha : a ∈ range e then orbitMap q p ha.choose else discValue hpq 0
  have h1 : ∀ y, Ψ (e y) = orbitMap q p y := fun y => by
    have hy : e y ∈ range e := mem_range_self y
    simp only [Ψ, dif_pos hy]
    rw [he.injective hy.choose_spec]
  have h2 : ∀ t : ℝ, Ψ (h (t, 0)) = discValue hpq 0 := fun t =>
    dif_neg (core_notMem_range he hhs hg t)
  obtain ⟨g, hgo, hgh⟩ := exists_coreMap he hhs hbh hdet hg
  refine ⟨Ψ, ⟨h1, h2⟩, continuous_iff_continuousAt.2 fun a => ?_, fun P => ?_⟩
  · by_cases ha : a ∈ range e
    · obtain ⟨y, rfl⟩ := ha
      rw [← he.continuousAt_iff]
      have : Ψ ∘ e = fun y : (torusKnot p q hpq).complement =>
          orbitMap q p (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := funext h1
      rw [this]
      exact ((continuous_orbitMap q p).comp continuous_subtype_val).continuousAt
    · obtain ⟨x, hx⟩ : a ∈ range h := (eq_univ_iff_forall.1 hcov a).resolve_left ha
      have hga : g (x.2, Circle.exp x.1) = a := by rw [hgh]; exact hx
      have hx0 : x.2 = 0 := by
        by_contra hne
        obtain ⟨y, t₁, w₁, hey, -⟩ := exists_tube_eq (T := TorusKnotTube.tube p q hpq 0)
          (h := fun _ => h) (p := fun _ => m) (q := fun _ => Q) (r := fun _ => r)
          (s := fun _ => s) hg.family 0 (x := x) hne
        exact ha ⟨y, hey.symm.trans hx⟩
      rw [ContinuousAt]
      rw [show Ψ a = discValue hpq 0 from dif_neg ha]
      intro V hV
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((continuous_discValue hpq).continuousAt hV)
      have hmem : g '' {x : ℂ × Circle | ‖x.1‖ < δ} ∈ 𝓝 a := by
        rw [← hga]
        refine (hgo.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const)).mem_nhds ?_
        exact mem_image_of_mem g (show ‖x.2‖ < δ by rw [hx0, norm_zero]; exact hδ)
      change Ψ ⁻¹' V ∈ 𝓝 a
      refine Filter.mem_of_superset hmem ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨w', hw', hΨz⟩ := IsFibreMap.exists_discValue hg hp hq ⟨h1, h2⟩ hgh z
      change Ψ (g z) ∈ V
      rw [hΨz]
      exact hball (show w' ∈ ball (0 : ℂ) δ by rw [mem_ball_zero_iff, hw']; exact hz)
  · obtain ⟨y, rfl⟩ := orbitMap_surjective (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm P
    by_cases hy : y ∈ (torusKnot p q hpq).complement
    · exact ⟨e ⟨y, hy⟩, h1 _⟩
    · exact ⟨h (0, 0), (h2 0).trans ((orbitMap_eq_discValue_zero_iff hpq hp hq y).2 hy).symm⟩

include hdet in
/-- The points of equal value are the orbits of the action `θ • (w, a) = (θ ^ (-r) w, θ ^ m a)`. -/
theorem discCoord_eq_iff (hm : m ≠ 0) (w w' : ℂ) (a a' : Circle) :
    (‖w‖ : ℂ) * (dir w ^ m * ((a ^ r : Circle) : ℂ)) =
        (‖w'‖ : ℂ) * (dir w' ^ m * ((a' ^ r : Circle) : ℂ)) ↔
      ∃ τ : Circle, w' = ((τ ^ (-r) : Circle) : ℂ) * w ∧ a' = τ ^ m * a := by
  have hn : ∀ (z : ℂ) (b : Circle), ‖(‖z‖ : ℂ) * (dir z ^ m * ((b ^ r : Circle) : ℂ))‖ = ‖z‖ := by
    intro z b
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [norm_mul, norm_mul, norm_zpow, norm_dir hz, one_zpow, Circle.norm_coe, one_mul, mul_one,
        Complex.norm_real, norm_norm]
  constructor
  · intro heq
    have hnorm : ‖w'‖ = ‖w‖ := by
      have := congrArg norm heq
      rwa [hn, hn, eq_comm] at this
    rcases eq_or_ne w 0 with rfl | hw
    · obtain ⟨τ, hτ⟩ := exists_zpow_eq hm (a' / a)
      refine ⟨τ, ?_, by rw [hτ, div_mul_cancel]⟩
      rw [mul_zero, ← norm_eq_zero, hnorm, norm_zero]
    have hw' : w' ≠ 0 := fun h0 => hw (by rw [← norm_eq_zero, ← hnorm, h0, norm_zero])
    let D : Circle := ⟨dir w, mem_sphere_zero_iff_norm.2 (norm_dir hw)⟩
    let D' : Circle := ⟨dir w', mem_sphere_zero_iff_norm.2 (norm_dir hw')⟩
    have hDD : D ^ m * a ^ r = D' ^ m * a' ^ r := by
      refine Circle.ext ?_
      rw [hnorm] at heq
      have := mul_left_cancel₀ (by simpa using hw : (‖w‖ : ℂ) ≠ 0) heq
      simpa only [Circle.coe_mul, Circle.coe_zpow] using this
    have hA : (D' / D) ^ m = ((a' / a) ^ r)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, div_zpow, div_zpow, div_mul_div_comm, ← hDD, div_self']
    have hAr : (a' / a) ^ r = ((D' / D) ^ m)⁻¹ := by rw [hA, inv_inv]
    refine ⟨(a' / a) ^ s * (D' / D) ^ Q, ?_, ?_⟩
    · have hF : D' / D = ((a' / a) ^ s * (D' / D) ^ Q) ^ (-r) := by
        rw [mul_zpow, ← zpow_mul (a' / a), mul_comm s, zpow_mul, zpow_neg (a' / a), hAr, inv_inv,
          ← zpow_mul, ← zpow_mul, ← zpow_add,
          show m * s + Q * -r = 1 by linarith, zpow_one]
      rw [← hF, Circle.coe_div]
      have e1 : w = (‖w‖ : ℂ) * D :=
        (mul_div_cancel₀ w (by simpa using hw : (‖w‖ : ℂ) ≠ 0)).symm
      have e2 : w' = (‖w‖ : ℂ) * D' := by
        rw [← hnorm]
        exact (mul_div_cancel₀ w' (by simpa using hw' : (‖w'‖ : ℂ) ≠ 0)).symm
      rw [e2]
      conv_rhs => rw [e1]
      rw [mul_left_comm, div_mul_cancel₀ _ (Circle.coe_ne_zero D)]
    · have hA' : a' / a = ((a' / a) ^ s * (D' / D) ^ Q) ^ m := by
        rw [mul_zpow, ← zpow_mul (D' / D), mul_comm Q, zpow_mul (D' / D), hA, inv_zpow,
          ← zpow_neg, ← zpow_mul, ← zpow_mul, ← zpow_add,
          show s * m + r * -Q = 1 by linarith, zpow_one]
      rw [← hA', div_mul_cancel]
  · rintro ⟨τ, rfl, rfl⟩
    rw [norm_mul, Circle.norm_coe, one_mul, dir_mul, mul_zpow, mul_zpow, Circle.coe_mul,
      ← Circle.coe_zpow]
    have hτ : (τ ^ (-r)) ^ m * (τ ^ m) ^ r = 1 := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, show -r * m + m * r = 0 by ring, zpow_zero]
    rw [mul_mul_mul_comm (((τ ^ (-r)) ^ m : Circle) : ℂ), ← Circle.coe_mul, hτ, Circle.coe_one,
      one_mul]

include he hhs hbh hcov hdet hg hp hq in
/-- Around the new core the fibres of a fibre map form a fibred solid torus of type `(-r, m)`. -/
theorem exists_nhds_core (hm : m ≠ 0) {Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hΨ : IsFibreMap e h Ψ) {x : M} (hx : Ψ x = discValue hpq 0) :
    ∃ (N : Set M) (eN : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (Setoid.ker Ψ).r y x} ∧ (∀ a ∈ N, ∀ b, (Setoid.ker Ψ).r a b → b ∈ N) ∧
        IsCoprime (-r) m ∧
        ∀ a b : N, (Setoid.ker Ψ).r a b ↔ (fibredSolidTorus (-r) m).r (eN a) (eN b) := by
  obtain ⟨g, hgo, hgh⟩ := exists_coreMap he hhs hbh hdet hg
  have hval := hΨ.apply_coreMap hg hp hq hgh
  have hinj := discValue_injective hpq hp hq
  have hrange : ∀ z, (∃ w, Ψ z = discValue hpq w) →
      ∃ x : ℂ × Circle, g x = z := by
    intro z ⟨w, hw⟩
    rcases eq_univ_iff_forall.1 hcov z with ⟨y, rfl⟩ | ⟨x', rfl⟩
    · rw [hΨ.1] at hw
      obtain ⟨t, ht⟩ := exists_tube_eq_of_orbitMap_eq hpq hp hq hw
      obtain ⟨x', hx', -⟩ := exists_apply_eq (T := TorusKnotTube.tube p q hpq 0)
        (h := fun _ => h) (p := fun _ => m) (q := fun _ => Q) (r := fun _ => r)
        (s := fun _ => s) (fun _ => hdet) hg.family 0 y ht
      exact ⟨(x'.2, Circle.exp x'.1), by rw [hgh, hx']⟩
    · exact ⟨(x'.2, Circle.exp x'.1), hgh _ _⟩
  let f : closedBall (0 : ℂ) 1 × Circle → M := g ∘ Prod.map Subtype.val id
  have hf : Topology.IsEmbedding f :=
    hgo.isEmbedding.comp (Topology.IsEmbedding.subtypeVal.prodMap .id)
  refine ⟨range f, hf.toHomeomorph.symm, ?_, ?_, ⟨Q, s, by linarith⟩, ?_⟩
  · refine mem_nhdsSet_iff_exists.2 ⟨g '' {z | ‖z.1‖ < 1},
      hgo.isOpenMap _ (isOpen_lt continuous_fst.norm continuous_const), ?_, ?_⟩
    · intro z hz
      obtain ⟨⟨w, a⟩, rfl⟩ := hrange z ⟨0, (show Ψ z = Ψ x from hz).trans hx⟩
      have := ((show Ψ _ = Ψ x from hz).trans hx)
      rw [hval] at this
      refine mem_image_of_mem g ?_
      change ‖w‖ < 1
      by_contra hw
      have hw0 : w ≠ 0 := fun h0 => hw (by simp [h0])
      have := congrArg norm (hinj this)
      rw [norm_mul, norm_mul, norm_zpow, norm_dir hw0, one_zpow, Circle.norm_coe, one_mul,
        mul_one, Complex.norm_real, norm_norm, norm_zero] at this
      exact hw0 (norm_eq_zero.1 this)
    · rintro _ ⟨⟨w, a⟩, hw, rfl⟩
      exact ⟨(⟨w, mem_closedBall_zero_iff.2 (le_of_lt (show ‖w‖ < 1 from hw))⟩, a), rfl⟩
  · rintro _ ⟨⟨w, a⟩, rfl⟩ b hb
    obtain ⟨⟨w', a'⟩, rfl⟩ := hrange b
      ⟨_, (show Ψ (f (w, a)) = Ψ b from hb).symm.trans (hval (w : ℂ) a)⟩
    have hEq := (hval (w : ℂ) a).symm.trans
      ((show Ψ (g ((w : ℂ), a)) = Ψ (g (w', a')) from hb).trans (hval w' a'))
    obtain ⟨τ, hτ, -⟩ := (discCoord_eq_iff hdet hm _ _ _ _).1 (hinj hEq)
    refine ⟨(⟨w', mem_closedBall_zero_iff.2 ?_⟩, a'), rfl⟩
    rw [hτ, norm_mul, Circle.norm_coe, one_mul]
    exact mem_closedBall_zero_iff.1 w.2
  · rintro ⟨_, ⟨u, rfl⟩⟩ ⟨_, ⟨v, rfl⟩⟩
    have hs' : ∀ u, hf.toHomeomorph.symm ⟨f u, mem_range_self u⟩ = u := fun u =>
      hf.toHomeomorph.symm_apply_apply u
    rw [hs', hs']
    change Ψ (g ((u.1 : ℂ), u.2)) = Ψ (g ((v.1 : ℂ), v.2)) ↔ _
    rw [hval, hval, hinj.eq_iff, discCoord_eq_iff hdet hm]
    rfl

include he hp hq in
omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Around a point of the complement of the knot the fibres of a fibre map are those of the
action, carried over by `e`. -/
theorem exists_nhds_range {Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hΨ : IsFibreMap e h Ψ) (hcov : range e ∪ range h = univ)
    (hcore : ∀ t (w : ℂ), h (t, w) ∉ range e → w = 0) (y : (torusKnot p q hpq).complement) :
    ∃ (N : Set M) (P R : ℤ) (eN : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {z | (Setoid.ker Ψ).r z (e y)} ∧ (∀ a ∈ N, ∀ b, (Setoid.ker Ψ).r a b → b ∈ N) ∧
        IsCoprime P R ∧ R ≠ 0 ∧
        ∀ a b : N, (Setoid.ker Ψ).r a b ↔ (fibredSolidTorus P R).r (eN a) (eN b) := by
  have hab : IsCoprime q p := (Int.isCoprime_iff_gcd_eq_one.2 hpq).symm
  obtain ⟨S, hS⟩ := exists_seifertFibration_sphere hab hq hp
  have hrel : ∀ a b, S.fibres.r a b ↔ orbitMap q p a = orbitMap q p b := fun a b =>
    (hS a b).trans (orbitMap_eq_iff hab hq hp).symm
  have hsat : ∀ a ∈ ((torusKnot p q hpq).complement : Set _), ∀ b,
      S.fibres.r a b → b ∈ ((torusKnot p q hpq).complement : Set _) := by
    intro a ha b hb
    by_contra hb'
    exact (orbitMap_eq_discValue_zero_iff hpq hp hq a).1
      (((hrel a b).1 hb).trans ((orbitMap_eq_discValue_zero_iff hpq hp hq b).2 hb')) ha
  obtain ⟨N, P, R, eN, hN, hNsat, hPR, hR, heN⟩ := exists_nhds_restrict S.exists_nhds _
    (torusKnot p q hpq).complement.isOpen hsat y
  have hev : ∀ z, Ψ z = Ψ (e y) → z ∈ range e := by
    intro z hz
    by_contra hze
    obtain ⟨⟨t, w⟩, rfl⟩ := (eq_univ_iff_forall.1 hcov z).resolve_left hze
    obtain rfl := hcore t w hze
    rw [hΨ.2, hΨ.1, eq_comm, orbitMap_eq_discValue_zero_iff hpq hp hq] at hz
    exact hz y.2
  let i : N ≃ₜ (e '' N : Set M) :=
    (he.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe_subtype, ofPred_mem_eq]))
  have hi : ∀ u : N, (i u : M) = e u := fun u => rfl
  refine ⟨e '' N, P, R, i.symm.trans eN, ?_, ?_, hPR, hR, ?_⟩
  · rw [mem_nhdsSet_iff_forall]
    intro z hz
    obtain ⟨y', rfl⟩ := hev z hz
    refine he.isOpenMap.image_mem_nhds (mem_nhdsSet_iff_forall.1 hN y' ?_)
    change S.fibres.r (y' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) y
    rw [hrel, ← hΨ.1, ← hΨ.1]
    exact hz
  · rintro _ ⟨u, hu, rfl⟩ b hb
    have hb' : Ψ (e u) = Ψ b := hb
    obtain ⟨v, rfl⟩ : b ∈ range e := by
      by_contra hbe
      obtain ⟨⟨t, w⟩, rfl⟩ := (eq_univ_iff_forall.1 hcov b).resolve_left hbe
      obtain rfl := hcore t w hbe
      rw [hΨ.2, hΨ.1, orbitMap_eq_discValue_zero_iff hpq hp hq] at hb'
      exact hb' u.2
    refine mem_image_of_mem e (hNsat u hu v ?_)
    change S.fibres.r (u : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) v
    rw [hrel, ← hΨ.1, ← hΨ.1]
    exact hb'
  · intro a b
    obtain ⟨u, rfl⟩ := i.surjective a
    obtain ⟨v, rfl⟩ := i.surjective b
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    change Ψ (i u) = Ψ (i v) ↔ _
    rw [hi, hi, hΨ.1, hΨ.1, ← hrel]
    exact heN u v

include he hhs hbh hcov hdet hg hp hq in
/-- **Surgery on a torus knot gives a Seifert fibred manifold over the sphere.** For `m ≠ 0` the
point inverses of a continuous fibre map onto the sphere are the fibres of a Seifert fibration
whose base is the sphere. -/
theorem exists_seifertFibration_of_fibreMap [CompactSpace M] (hm : m ≠ 0)
    (oM : Manifold.Orientation (𝓡 3) M) {Ψ : M → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hΨ : IsFibreMap e h Ψ) (hΨc : Continuous Ψ) (hΨs : Function.Surjective Ψ) :
    ∃ S : SeifertFibration M, S.fibres = Setoid.ker Ψ ∧
      Nonempty (Quotient S.fibres ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hsc : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hM : IsOrientableManifold M := by
    let d := Manifold.OverHalfSpace.diffeomorph 3 M 1
    have : T2Space (Manifold.OverHalfSpace 3 M) := d.toHomeomorph.symm.isEmbedding.t2Space
    have : SecondCountableTopology (Manifold.OverHalfSpace 3 M) :=
      d.toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact (IsOrientableManifold.of_isOrientable
      ⟨Manifold.OverHalfSpace.orientation 3 oM⟩).of_homeomorph d.toHomeomorph.symm
  have hcore : ∀ t (w : ℂ), h (t, w) ∉ range e → w = 0 := by
    intro t w hw
    by_contra hne
    obtain ⟨y, t₁, w₁, hey, -⟩ := exists_tube_eq (T := TorusKnotTube.tube p q hpq 0)
      (h := fun _ => h) (p := fun _ => m) (q := fun _ => Q) (r := fun _ => r)
      (s := fun _ => s) hg.family 0 (x := (t, w)) hne
    exact hw ⟨y, hey.symm⟩
  refine ⟨SeifertFibration.ofLocalModels hM (Setoid.ker Ψ) fun x => ?_, rfl, ?_⟩
  · rcases eq_univ_iff_forall.1 hcov x with ⟨y, rfl⟩ | ⟨⟨t, w⟩, rfl⟩
    · exact exists_nhds_range he hp hq hΨ hcov hcore y
    · rcases eq_or_ne w 0 with rfl | hw
      · obtain ⟨N, eN, h1, h2, h3, h4⟩ :=
          exists_nhds_core he hhs hbh hcov hdet hg hp hq hm hΨ (hΨ.2 t)
        exact ⟨N, -r, m, eN, h1, h2, h3, hm, h4⟩
      · obtain ⟨y, hy⟩ : h (t, w) ∈ range e := not_not.1 (mt (hcore t w) hw)
        rw [← hy]
        exact exists_nhds_range he hp hq hΨ hcov hcore y
  · let φ : Quotient (Setoid.ker Ψ) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      Quotient.lift Ψ fun _ _ hab => hab
    have hφ : Function.Bijective φ :=
      ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ hab => Quotient.sound hab,
        fun P => let ⟨x, hx⟩ := hΨs P; ⟨Quotient.mk _ x, hx⟩⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)
      (hΨc.quotient_lift _)⟩

end Manifold3.TorusKnotSurgery
