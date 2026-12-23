import Canon.Models.SingularExcision
import Canon.AlgebraicTopology.SingularHomology.Excision
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.Equiv

open CategoryTheory CategoryTheory.Limits Set

noncomputable section

namespace ConvexLocalHomology

universe u

variable (R : Type u) [CommRing R]

section Local

variable {M : Type u} [TopologicalSpace M]

/-- Local homology `H_k(M, M ∖ K; R)` of the subset `K` of `M`, on Mathlib's singular chains. -/
abbrev LH (M : Type u) [TopologicalSpace M] (K : Set M) (k : ℕ) : ModuleCat.{u} R :=
  TopPair.singularHomology R (TopPair.ofSubset (Kᶜ : Set (TopCat.of M))) k

/-- The inclusion of pairs `(M, M ∖ L) → (M, M ∖ K)` for `K ⊆ L`. -/
def pairRestrict {K L : Set M} (h : K ⊆ L) :
    TopPair.ofSubset (Lᶜ : Set (TopCat.of M)) ⟶ TopPair.ofSubset (Kᶜ : Set (TopCat.of M)) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨Set.inclusion (compl_subset_compl.2 h),
    continuous_inclusion (compl_subset_compl.2 h)⟩) (by ext; rfl)

/-- The restriction `H_k(M, M ∖ L; R) → H_k(M, M ∖ K; R)` for `K ⊆ L`. -/
def restrict {K L : Set M} (h : K ⊆ L) (k : ℕ) : LH R M L k →ₗ[R] LH R M K k :=
  (TopPair.singularHomologyMap R (pairRestrict h) k).hom

end Local

section Chains

/-- A homotopy equivalence `X ≃ₕ Y` induces a quasi-isomorphism of singular chain complexes
`C_*(X; R) → C_*(Y; R)`. -/
theorem quasiIso_map_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    QuasiIso ((TopCat.singularChainComplex R).map (TopCat.ofHom e.toFun)) := by
  let F := TopCat.singularChainComplex R
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom e.toFun
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom e.invFun
  have H₁ : TopCat.Homotopy (f ≫ g) (𝟙 _) := e.left_inv.some
  have H₂ : TopCat.Homotopy (g ≫ f) (𝟙 _) := e.right_inv.some
  let E : HomotopyEquiv (F.obj (TopCat.of X)) (F.obj (TopCat.of Y)) :=
    { hom := F.map f
      inv := F.map g
      homotopyHomInvId := (Homotopy.ofEq (F.map_comp f g).symm).trans
        ((H₁.singularChainComplexFunctorObjMap (ModuleCat.of R R)).trans
          (Homotopy.ofEq (F.map_id _)))
      homotopyInvHomId := (Homotopy.ofEq (F.map_comp g f).symm).trans
        ((H₂.singularChainComplexFunctorObjMap (ModuleCat.of R R)).trans
          (Homotopy.ofEq (F.map_id _))) }
  exact E.quasiIso_hom

/-- The identity of a space induces a quasi-isomorphism of singular chain complexes. -/
theorem quasiIso_map_id (X : TopCat.{u}) :
    QuasiIso ((TopCat.singularChainComplex R).map (𝟙 X)) := by
  rw [CategoryTheory.Functor.map_id]
  infer_instance

/-- The singular chain map of the inclusion of a pair's subspace is a monomorphism. -/
theorem mono_map (P : TopPair.{u}) : Mono ((TopCat.singularChainComplex R).map P.map) :=
  SingularExcision.mono_chainComplexMap (ModuleCat.of R R) _
    (SingularExcision.toSSet_map_app_injective _ P.isEmbedding_map.injective)

/-- A map of pairs `g : (X, A) → (Y, B)` whose two components induce quasi-isomorphisms of
singular chains induces isomorphisms `H_n(X, A; R) ≅ H_n(Y, B; R)` in every degree. -/
theorem isIso_singularHomologyMap_of_quasiIso {P Q : TopPair.{u}} (g : P ⟶ Q)
    (h₁ : QuasiIso ((TopCat.singularChainComplex R).map g.hom.left))
    (h₂ : QuasiIso ((TopCat.singularChainComplex R).map g.hom.right)) (n : ℕ) :
    IsIso (TopPair.singularHomologyMap R g n) := by
  let F := TopCat.singularChainComplex R
  have := mono_map R P
  have := mono_map R Q
  have w : F.map P.map ≫ F.map g.hom.right = F.map g.hom.left ≫ F.map Q.map := by
    rw [← Functor.map_comp, ← Functor.map_comp, TopPair.Hom.w]
  let φ : ShortComplex.mk (F.map P.map) (cokernel.π _) (cokernel.condition _) ⟶
      ShortComplex.mk (F.map Q.map) (cokernel.π _) (cokernel.condition _) :=
    { τ₁ := F.map g.hom.left
      τ₂ := F.map g.hom.right
      τ₃ := cokernel.map _ _ (F.map g.hom.left) (F.map g.hom.right) w
      comm₁₂ := w.symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  have := HomologicalComplex.HomologySequence.quasiIso_τ₃ φ
    (SingularExcision.shortExact_cokernel _) (SingularExcision.shortExact_cokernel _) h₁ h₂
  exact (inferInstance : IsIso (HomologicalComplex.homologyMap φ.τ₃ n))

end Chains

section Radial

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) (ρ : ℝ)

/-- The factor `max 1 (ρ / ‖y - x‖)` by which the ray from `x` through `y` is stretched so
that its end lies at distance at least `ρ` from `x`. -/
def radialScale (y : E) : ℝ := max 1 (ρ / ‖y - x‖)

/-- The point `x + ((1 - t) c + t) (y - x)`, `c = radialScale x ρ y`: at `t = 1` it is `y`, at
`t = 0` it is `y` pushed along the ray from `x` to distance at least `ρ` from `x`. -/
def radialLine (t : ℝ) (y : E) : E := x + ((1 - t) * radialScale x ρ y + t) • (y - x)

omit [NormedSpace ℝ E] in
/-- For `t ≤ 1` the stretching factor of `radialLine` is at least `1`. -/
theorem one_le_radialCoeff {t : ℝ} (h1 : t ≤ 1) (y : E) :
    1 ≤ (1 - t) * radialScale x ρ y + t := by
  have : 1 ≤ radialScale x ρ y := le_max_left _ _
  nlinarith

/-- If `S` is star-shaped about `x` and `y ∉ S`, then no point `x + s (y - x)` with `s ≥ 1`
further out on the ray lies in `S`. -/
theorem not_mem_of_starConvex {S : Set E} (hS : StarConvex ℝ x S) {y : E} (hy : y ∉ S)
    {s : ℝ} (hs : 1 ≤ s) : x + s • (y - x) ∉ S := by
  intro h
  apply hy
  have hs0 : 0 < s := by linarith
  have hmem := hS h (a := 1 - s⁻¹) (b := s⁻¹) (sub_nonneg.2 (inv_le_one_of_one_le₀ hs))
    (inv_nonneg.2 hs0.le) (by ring)
  convert hmem using 1
  rw [smul_add, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, sub_smul, one_smul]
  abel

/-- At `t = 0` the radial line ends at distance at least `ρ` from `x`. -/
theorem le_norm_radialLine_zero {y : E} (hy : y ≠ x) : ρ ≤ ‖radialLine x ρ 0 y - x‖ := by
  have hn : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  have hc : 0 ≤ radialScale x ρ y := le_trans zero_le_one (le_max_left _ _)
  rw [radialLine, sub_zero, one_mul, add_zero, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hc]
  calc ρ = ρ / ‖y - x‖ * ‖y - x‖ := (div_mul_cancel₀ _ hn.ne').symm
    _ ≤ radialScale x ρ y * ‖y - x‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) hn.le

/-- At `t = 1` the radial line is the identity. -/
theorem radialLine_one (y : E) : radialLine x ρ 1 y = y := by
  rw [radialLine, sub_self, zero_mul, zero_add, one_smul, add_sub_cancel]

/-- The radial line is continuous in `(t, y)` away from `y = x`. -/
theorem continuous_radialLine {Z : Type*} [TopologicalSpace Z] {t : Z → ℝ} {f : Z → E}
    (ht : Continuous t) (hf : Continuous f) (h : ∀ z, f z ≠ x) :
    Continuous fun z => radialLine x ρ (t z) (f z) := by
  have hs : Continuous fun z => radialScale x ρ (f z) :=
    continuous_const.max (continuous_const.div (continuous_norm.comp (hf.sub continuous_const))
      fun z => norm_ne_zero_iff.2 (sub_ne_zero.2 (h z)))
  exact continuous_const.add ((((continuous_const.sub ht).mul hs).add ht).smul
    (hf.sub continuous_const))

variable {x}

/-- For `S` star-shaped about `x ∈ S`, the radial line from a point of `E ∖ S` stays in
`E ∖ S` for `t ≤ 1`. -/
theorem radialLine_mem_compl {S : Set E} (hS : StarConvex ℝ x S) {t : ℝ} (h1 : t ≤ 1) {y : E}
    (hy : y ∈ Sᶜ) : radialLine x ρ t y ∈ Sᶜ :=
  not_mem_of_starConvex x hS hy (one_le_radialCoeff x ρ h1 y)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A point of `E ∖ S` is not `x` when `x ∈ S`. -/
theorem ne_of_mem_compl {S : Set E} (hx : x ∈ S) (y : (Sᶜ : Set E)) : (y : E) ≠ x :=
  fun h => y.2 (h ▸ hx)

/-- The radial push `E ∖ S → E ∖ S`, `y ↦ radialLine x ρ 0 y`, for `S` star-shaped about
`x ∈ S`. -/
def radialPush {S : Set E} (hx : x ∈ S) (hS : StarConvex ℝ x S) : C((Sᶜ : Set E), (Sᶜ : Set E)) :=
  ⟨fun y => ⟨radialLine x ρ 0 y, radialLine_mem_compl ρ hS zero_le_one y.2⟩,
    (continuous_radialLine x ρ continuous_const continuous_subtype_val
      (ne_of_mem_compl hx)).subtype_mk _⟩

/-- The straight-line homotopy along rays from `x`, inside `E ∖ S`, from the radial push to the
identity, for `S` star-shaped about `x ∈ S`. -/
def radialHomotopy {S : Set E} (hx : x ∈ S) (hS : StarConvex ℝ x S) :
    ContinuousMap.Homotopy (radialPush ρ hx hS) (ContinuousMap.id _) where
  toFun p := ⟨radialLine x ρ p.1 p.2, radialLine_mem_compl ρ hS p.1.2.2 p.2.2⟩
  continuous_toFun := (continuous_radialLine x ρ (continuous_subtype_val.comp continuous_fst)
    (continuous_subtype_val.comp continuous_snd) fun p => ne_of_mem_compl hx p.2).subtype_mk _
  map_zero_left _ := rfl
  map_one_left y := Subtype.ext (radialLine_one x ρ y)

variable {K K' : Set E}

/-- **(a)** For `K ⊆ K'` both star-shaped about `x ∈ K`, and `K'` inside the ball `B(x, ρ)`,
the inclusion `E ∖ K' → E ∖ K` is a homotopy equivalence; its inverse is the radial push
from `x` to distance at least `ρ`. -/
def complHomotopyEquiv (hK : StarConvex ℝ x K) (hK' : StarConvex ℝ x K') (hx : x ∈ K)
    (hKK' : K ⊆ K') (hρ : K' ⊆ Metric.ball x ρ) :
    ContinuousMap.HomotopyEquiv (K'ᶜ : Set E) (Kᶜ : Set E) where
  toFun := ⟨inclusion (compl_subset_compl.2 hKK'), continuous_inclusion _⟩
  invFun := ⟨fun y => ⟨radialLine x ρ 0 y, fun h => not_le.2 (mem_ball_iff_norm.1 (hρ h))
      (le_norm_radialLine_zero x ρ (ne_of_mem_compl hx y))⟩,
    (continuous_radialLine x ρ continuous_const continuous_subtype_val
      (ne_of_mem_compl hx)).subtype_mk _⟩
  left_inv := ⟨radialHomotopy ρ (hKK' hx) hK'⟩
  right_inv := ⟨radialHomotopy ρ hx hK⟩

/-- The forward map of `complHomotopyEquiv` is the inclusion `E ∖ K' → E ∖ K`. -/
theorem complHomotopyEquiv_apply (hK : StarConvex ℝ x K) (hK' : StarConvex ℝ x K')
    (hx : x ∈ K) (hKK' : K ⊆ K') (hρ : K' ⊆ Metric.ball x ρ) (y : (K'ᶜ : Set E)) :
    complHomotopyEquiv ρ hK hK' hx hKK' hρ y = inclusion (compl_subset_compl.2 hKK') y :=
  rfl

/-- **(a)**, ball form: for `K` star-shaped about `x ∈ K` and inside `B(x, ρ)`, the inclusion
`E ∖ B(x, ρ) → E ∖ K` is a homotopy equivalence. -/
def ballComplHomotopyEquiv (hK : StarConvex ℝ x K) (hx : x ∈ K)
    (hρ : K ⊆ Metric.ball x ρ) :
    ContinuousMap.HomotopyEquiv ((Metric.ball x ρ)ᶜ : Set E) (Kᶜ : Set E) :=
  complHomotopyEquiv ρ hK ((convex_ball x ρ).starConvex (hρ hx)) hx hρ subset_rfl

end Radial

section Main

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {K K' : Set E}

/-- **(b)** For `K ⊆ K'` both star-shaped about `x ∈ K`, `K'` bounded, the restriction
`H_k(E, E ∖ K'; R) → H_k(E, E ∖ K; R)` is an isomorphism in every degree `k`. -/
theorem isIso_singularHomologyMap_pairRestrict (hK : StarConvex ℝ x K)
    (hK' : StarConvex ℝ x K') (hx : x ∈ K) (hKK' : K ⊆ K') (hb : Bornology.IsBounded K')
    (k : ℕ) : IsIso (TopPair.singularHomologyMap R (pairRestrict (M := E) hKK') k) := by
  obtain ⟨ρ, hρ⟩ := hb.subset_ball x
  have h₁ := quasiIso_map_of_homotopyEquiv R (complHomotopyEquiv ρ hK hK' hx hKK' hρ)
  exact isIso_singularHomologyMap_of_quasiIso R (pairRestrict hKK') h₁ (quasiIso_map_id R _) k

/-- **(b)**, as a statement about `restrict`: for `K ⊆ K'` both star-shaped about `x ∈ K`,
`K'` bounded, `H_k(E, E ∖ K'; R) → H_k(E, E ∖ K; R)` is bijective. -/
theorem bijective_restrict_of_starConvex (hK : StarConvex ℝ x K) (hK' : StarConvex ℝ x K')
    (hx : x ∈ K) (hKK' : K ⊆ K') (hb : Bornology.IsBounded K') (k : ℕ) :
    Function.Bijective (restrict R (M := E) hKK' k) := by
  have := isIso_singularHomologyMap_pairRestrict R hK hK' hx hKK' hb k
  exact (asIso (TopPair.singularHomologyMap R (pairRestrict (M := E) hKK') k)).toLinearEquiv
    |>.bijective

/-- **(c)** For `K` compact and convex in a real normed space `E` and `x ∈ K`, the restriction
`H_k(E, E ∖ K; R) → H_k(E, E ∖ x; R)` is bijective in every degree `k`. -/
theorem bijective_restrict_of_convex (hK : Convex ℝ K) (hKc : IsCompact K) (hx : x ∈ K)
    (k : ℕ) : Function.Bijective (restrict R (M := E) (singleton_subset_iff.2 hx) k) :=
  bijective_restrict_of_starConvex R (starConvex_singleton x) (hK.starConvex hx) rfl _
    hKc.isBounded k

/-- **(c)** as a linear equivalence `H_k(E, E ∖ K; R) ≃ H_k(E, E ∖ x; R)`, whose underlying map
is the restriction, for `K` compact convex and `x ∈ K`. -/
def convexRestrictEquiv (hK : Convex ℝ K) (hKc : IsCompact K) (hx : x ∈ K) (k : ℕ) :
    LH R E K k ≃ₗ[R] LH R E {x} k :=
  LinearEquiv.ofBijective _ (bijective_restrict_of_convex R hK hKc hx k)

end Main

section Body

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set E} {x : E}

/-- The gauge of the convex body `D` about the point `x`: `y ↦ gauge (D - x) (y - x)`. It is
`≤ 1` exactly on `D` and `= 1` exactly on the frontier of `D` (for `x` interior). -/
def bodyGauge (D : Set E) (x : E) (y : E) : ℝ :=
  gauge (Homeomorph.addLeft x ⁻¹' D) (y - x)

/-- `D - x` is convex when `D` is. -/
theorem convex_translate (hD : Convex ℝ D) (x : E) : Convex ℝ (Homeomorph.addLeft x ⁻¹' D) :=
  hD.translate_preimage_right x

omit [NormedSpace ℝ E] in
/-- `D - x` is a neighbourhood of `0` when `x` is an interior point of `D`. -/
theorem translate_mem_nhds (hx : x ∈ interior D) : Homeomorph.addLeft x ⁻¹' D ∈ nhds 0 :=
  (Homeomorph.addLeft x).continuous.continuousAt.preimage_mem_nhds
    (by rw [show Homeomorph.addLeft x 0 = x from add_zero x]; exact mem_interior_iff_mem_nhds.1 hx)

/-- The gauge of `D` about `x` is continuous. -/
theorem continuous_bodyGauge (hD : Convex ℝ D) (hx : x ∈ interior D) :
    Continuous (bodyGauge D x) :=
  (continuous_gauge (convex_translate hD x) (translate_mem_nhds hx)).comp
    (continuous_id.sub continuous_const)

/-- For `D` closed and convex with `x` interior, `bodyGauge D x y ≤ 1` iff `y ∈ D`. -/
theorem bodyGauge_le_one_iff (hD : Convex ℝ D) (hDc : IsClosed D) (hx : x ∈ interior D)
    (y : E) : bodyGauge D x y ≤ 1 ↔ y ∈ D := by
  rw [bodyGauge, gauge_le_one_iff_mem_closure (convex_translate hD x) (translate_mem_nhds hx),
    ← Homeomorph.preimage_closure, hDc.closure_eq, mem_preimage,
    show Homeomorph.addLeft x (y - x) = y from add_sub_cancel x y]

/-- For `D` convex with `x` interior, `bodyGauge D x y = 1` iff `y` lies on the frontier. -/
theorem bodyGauge_eq_one_iff (hD : Convex ℝ D) (hx : x ∈ interior D) (y : E) :
    bodyGauge D x y = 1 ↔ y ∈ frontier D := by
  rw [bodyGauge, gauge_eq_one_iff_mem_frontier (convex_translate hD x) (translate_mem_nhds hx),
    ← Homeomorph.preimage_frontier, mem_preimage,
    show Homeomorph.addLeft x (y - x) = y from add_sub_cancel x y]

/-- For `D` compact convex with `x` interior, `bodyGauge D x y > 0` for `y ≠ x`. -/
theorem bodyGauge_pos (hDc : IsCompact D) (hx : x ∈ interior D) {y : E}
    (hy : y ≠ x) : 0 < bodyGauge D x y :=
  (gauge_pos (absorbent_nhds_zero (translate_mem_nhds hx))
    ((NormedSpace.isVonNBounded_iff ℝ).2
      ((Homeomorph.addLeft x).isCompact_preimage.2 hDc).isBounded)).2 (sub_ne_zero.2 hy)

/-- Scaling along the ray from `x` scales the gauge: `bodyGauge D x (x + c (y - x)) =
c · bodyGauge D x y` for `c ≥ 0`. -/
theorem bodyGauge_ray {c : ℝ} (hc : 0 ≤ c) (y : E) :
    bodyGauge D x (x + c • (y - x)) = c * bodyGauge D x y := by
  rw [bodyGauge, bodyGauge, add_sub_cancel_left, gauge_smul_of_nonneg hc, smul_eq_mul]

/-- The frontier of `D`, as a subset of the subspace `D`. -/
abbrev bodyFrontier (D : Set E) : Set (TopCat.of D) := {y | (y : E) ∈ frontier D}

/-- `D ∖ x`, as a subset of the subspace `D`, in the form used by excision. -/
abbrev bodyPunctured (D : Set E) (x : E) : Set (TopCat.of D) :=
  SingularExcision.interIn (TopCat.of E) ({x}ᶜ : Set E) D

omit [NormedSpace ℝ E] in
/-- The frontier of `D` misses the interior point `x`. -/
theorem bodyFrontier_subset (hx : x ∈ interior D) : bodyFrontier D ⊆ bodyPunctured D x :=
  fun _ hy h => (disjoint_left.1 disjoint_interior_frontier hx) (mem_singleton_iff.1 h ▸ hy)

/-- For `y ∈ D ∖ x` and `t ≤ 1`, the point `x + ((1 - t) / g + t) (y - x)`, `g` the gauge
of `y`, lies in `D ∖ x`: at `t = 0` it is the point where the ray through `y` leaves `D`. -/
theorem bodyLine_mem (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (y : bodyPunctured D x) :
    x + ((1 - t) * (bodyGauge D x y)⁻¹ + t) • ((y : E) - x) ∈ D ∧
      x + ((1 - t) * (bodyGauge D x y)⁻¹ + t) • ((y : E) - x) ≠ x := by
  have hy : ((y : D) : E) ≠ x := y.2
  have hp := bodyGauge_pos hDc hx hy
  have hle : bodyGauge D x y ≤ 1 := (bodyGauge_le_one_iff hD hDc.isClosed hx _).2 (y : D).2
  have hinv : 1 ≤ (bodyGauge D x y)⁻¹ := (one_le_inv₀ hp).2 hle
  have hc : 1 ≤ (1 - t) * (bodyGauge D x y)⁻¹ + t := by nlinarith
  refine ⟨(bodyGauge_le_one_iff hD hDc.isClosed hx _).1 ?_, ?_⟩
  · rw [bodyGauge_ray (by linarith), add_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
    nlinarith
  · exact not_mem_of_starConvex x (starConvex_singleton x) hy hc

/-- The radial retraction `D ∖ x → ∂D`, `y ↦ x + (y - x) / g(y)`, `g` the gauge of `D`
about `x`. -/
def bodyRetract (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) :
    C(bodyPunctured D x, bodyFrontier D) where
  toFun y := ⟨⟨x + (bodyGauge D x y)⁻¹ • ((y : E) - x), by
      have h := (bodyLine_mem hD hDc hx le_rfl zero_le_one y).1
      rwa [sub_zero, one_mul, add_zero] at h⟩, by
      change _ ∈ frontier D
      rw [← bodyGauge_eq_one_iff hD hx,
        bodyGauge_ray (inv_nonneg.2 (bodyGauge_pos hDc hx y.2).le),
        inv_mul_cancel₀ (bodyGauge_pos hDc hx y.2).ne']⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_const.add (Continuous.smul ?_ ?_)
    · exact ((continuous_bodyGauge hD hx).comp (continuous_subtype_val.comp
        continuous_subtype_val)).inv₀ fun y => (bodyGauge_pos hDc hx y.2).ne'
    · exact (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const

/-- The inclusion `∂D → D ∖ x` for `x` interior. -/
def bodyIncl (hx : x ∈ interior D) : C(bodyFrontier D, bodyPunctured D x) :=
  ⟨inclusion (bodyFrontier_subset hx), continuous_inclusion _⟩

/-- The radial retraction is the identity on `∂D`. -/
theorem bodyRetract_comp_incl (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) :
    (bodyRetract hD hDc hx).comp (bodyIncl hx) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun y => Subtype.ext (Subtype.ext ?_)
  change x + (bodyGauge D x ((y : D) : E))⁻¹ • (((y : D) : E) - x) = ((y : D) : E)
  rw [(bodyGauge_eq_one_iff hD hx _).2 y.2, inv_one, one_smul, add_sub_cancel]

/-- The straight-line homotopy inside `D ∖ x`, along rays from `x`, from the radial retraction
onto `∂D` to the identity. -/
def bodyHomotopy (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) :
    ContinuousMap.Homotopy ((bodyIncl hx).comp (bodyRetract hD hDc hx)) (ContinuousMap.id _) where
  toFun p := ⟨⟨x + ((1 - p.1) * (bodyGauge D x p.2)⁻¹ + p.1) • (((p.2 : D) : E) - x),
    (bodyLine_mem hD hDc hx p.1.2.1 p.1.2.2 p.2).1⟩,
    (bodyLine_mem hD hDc hx p.1.2.1 p.1.2.2 p.2).2⟩
  continuous_toFun := by
    have ht : Continuous fun p : unitInterval × bodyPunctured D x => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    have hy : Continuous fun p : unitInterval × bodyPunctured D x => ((p.2 : D) : E) :=
      continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
    have hg : Continuous fun p : unitInterval × bodyPunctured D x =>
        (bodyGauge D x ((p.2 : D) : E))⁻¹ :=
      ((continuous_bodyGauge hD hx).comp hy).inv₀ fun p => (bodyGauge_pos hDc hx p.2.2).ne'
    exact Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.add
      ((((continuous_const.sub ht).mul hg).add ht).smul (hy.sub continuous_const))) _) _
  map_zero_left y := by
    refine Subtype.ext (Subtype.ext ?_)
    change x + ((1 - 0) * (bodyGauge D x ((y : D) : E))⁻¹ + 0) • (((y : D) : E) - x) =
      x + (bodyGauge D x ((y : D) : E))⁻¹ • (((y : D) : E) - x)
    rw [sub_zero, one_mul, add_zero]
  map_one_left y := by
    refine Subtype.ext (Subtype.ext ?_)
    change x + ((1 - 1) * (bodyGauge D x ((y : D) : E))⁻¹ + 1) • (((y : D) : E) - x) =
      ((y : D) : E)
    rw [sub_self, zero_mul, zero_add, one_smul, add_sub_cancel]

/-- For `D` compact convex with `x` interior, the inclusion `∂D → D ∖ x` is a homotopy
equivalence, with the radial retraction as inverse. -/
def bodyHomotopyEquiv (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) :
    ContinuousMap.HomotopyEquiv (bodyFrontier D) (bodyPunctured D x) where
  toFun := bodyIncl hx
  invFun := bodyRetract hD hDc hx
  left_inv := by
    rw [bodyRetract_comp_incl hD hDc hx]
  right_inv := ⟨bodyHomotopy hD hDc hx⟩

/-- The inclusion of pairs `(D, ∂D) → (D, D ∖ x)`. -/
def bodyPairMap (hx : x ∈ interior D) :
    TopPair.ofSubset (bodyFrontier D) ⟶ TopPair.ofSubset (bodyPunctured D x) :=
  TopPair.ofHom (𝟙 _) (TopCat.ofHom (bodyIncl hx)) (by ext; rfl)

/-- For `D` compact convex with `x` interior, `H_k(D, ∂D; R) → H_k(D, D ∖ x; R)` is an
isomorphism in every degree. -/
theorem isIso_bodyPairMap (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap R (bodyPairMap hx) k) := by
  exact isIso_singularHomologyMap_of_quasiIso R (bodyPairMap hx)
    (quasiIso_map_of_homotopyEquiv R (bodyHomotopyEquiv hD hDc hx)) (quasiIso_map_id R _) k

omit [NormedSpace ℝ E] in
/-- Excision: for `x` an interior point of `D`, `H_k(D, D ∖ x; R) → H_k(E, E ∖ x; R)` is an
isomorphism in every degree. -/
theorem isIso_bodyExcision (hx : x ∈ interior D) (k : ℕ) :
    IsIso (TopPair.singularHomologyMap R
      (SingularExcision.pairIncl (TopCat.of E) ({x}ᶜ : Set E) D) k) := by
  refine SingularExcision.isIso_singularHomologyMap_pairIncl R (TopCat.of E) _ _ ?_ k
  rw [isOpen_compl_singleton.interior_eq]
  exact eq_univ_of_forall fun y => (em (y = x)).elim (fun h => Or.inr (h ▸ hx)) Or.inl

/-- **(d)** For `D` a compact convex set with `x` in its interior, `H_k(D, ∂D; R) ≅
H_k(E, E ∖ x; R)`. The isomorphism is the composite of the maps induced by the inclusions of
pairs `(D, ∂D) → (D, D ∖ x) → (E, E ∖ x)`. -/
def convexBodyIso (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) (k : ℕ) :
    TopPair.singularHomology R (TopPair.ofSubset (bodyFrontier D)) k ≅ LH R E {x} k :=
  haveI := isIso_bodyPairMap R hD hDc hx k
  haveI := isIso_bodyExcision R hx k
  asIso (TopPair.singularHomologyMap R (bodyPairMap hx) k) ≪≫
    asIso (TopPair.singularHomologyMap R
      (SingularExcision.pairIncl (TopCat.of E) ({x}ᶜ : Set E) D) k)

/-- **(d)** as a linear equivalence `H_k(D, ∂D; R) ≃ H_k(E, E ∖ x; R)`, for `D` compact convex
and `x` interior. -/
def convexBodyEquiv (hD : Convex ℝ D) (hDc : IsCompact D) (hx : x ∈ interior D) (k : ℕ) :
    TopPair.singularHomology R (TopPair.ofSubset (bodyFrontier D)) k ≃ₗ[R] LH R E {x} k :=
  (convexBodyIso R hD hDc hx k).toLinearEquiv

end Body

end ConvexLocalHomology
