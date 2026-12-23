/-
The limit forms of a family on a face of a piece.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.Manifold3.KKT.Families.OfPropagator
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceFormsExtension
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceShape
import Canon.Lemmas.Manifold3.KKT.Stokes.FamilyPiece
import Canon.Lemmas.Manifold3.KKT.Transfer.OnePiece
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# The forms of a family on a face

In the coordinates at one scale of a division into blocks the forms of a family in the coordinates
of a piece converge as the scale tends to zero, boundedly on compact sets of offsets without
collisions.  For a pair inside a finite block the limit is the boundary data at the parameter, the
place of the block and the framed direction of the difference of the offsets; for a pair of finite
blocks it is the family at the two places; at the block of the point at infinity it is the solid
angle of a direction made of the offsets there.

## Main definitions

* `Manifold3.KKT.BlockMap.faceDirection`: the direction at the block of the point at infinity.
* `Manifold3.KKT.BlockMap.blockPoint`: parameter, place and framed direction inside a block.
* `Manifold3.KKT.BlockMap.faceForms`: the limit forms of the pairs of points.

## Main results

* `Manifold3.KKT.BlockMap.hasScaledLimit_faceForms`: the convergence.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

/-- A direction that does not depend on the parameter, composed with a map of the other
coordinates. -/
theorem constantDirectionValue_comp {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : P → EuclideanSpace ℝ (Fin 3)} {L : W → P}
    {t : ℝ} {q : W} (hG : DifferentiableAt ℝ G (L q)) (hL : DifferentiableAt ℝ L q) :
    (constantDirectionValue G (t, L q)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ L q)) =
      constantDirectionValue (fun x => G (L x)) (t, q) := by
  ext v
  simp only [constantDirectionValue, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show (fun x => G (L x)) = G ∘ L from rfl, fderiv_comp q hG hL]
  rfl

/-- The opposite direction has the opposite value. -/
theorem constantDirectionValue_neg {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : P → EuclideanSpace ℝ (Fin 3)) (w : ℝ × P) :
    constantDirectionValue (fun x => -G x) w = -constantDirectionValue G w := by
  refine ContinuousAlternatingMap.ext_fin_two fun u v => ?_
  simp only [constantDirectionValue, fderiv_fun_neg, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e : ∀ D : P →L[ℝ] EuclideanSpace ℝ (Fin 3),
      ⇑(D.comp (ContinuousLinearMap.snd ℝ ℝ P)) ∘ ![u, v] = ![D u.2, D v.2] := fun D => by
    funext i; fin_cases i <;> rfl
  rw [e, e, neg_apply, neg_apply, SolidAngle.apply_neg]

section Places

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {z : Fin m → M}

/-- The derivative of the coordinates about a place is injective on the balls. -/
theorem mfderiv_placeMap_ne_zero (he : IsEndParametrisation o e) (hr : r ≤ 1)
    (hε : IsRadius e r z ε) (v : Fin m) {u : E3}
    (hu : u ∈ Metric.closedBall (placeCentre e (z v)) ε) {w : E3} (hw : w ≠ 0) :
    (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) u w : E3) ≠ 0 := by
  by_cases hv : z v = e 0
  · obtain ⟨A, hA, -⟩ := he.2.2 u (norm_lt_of_mem_ball hr hε (a := some v) hv hu).2
    rw [hv, placeMap_infinity]
    exact fun h => hw (A.map_eq_zero_iff.1 ((hA w).trans h))
  · have ht : u ∈ (extChartAt (𝓡 3) (z v)).target := hε.mem_target (some v) hv u hu
    rw [placeMap_finite hv, mfderiv_chart_symm (z v) ht]
    intro h
    have hs := (extChartAt (𝓡 3) (z v)).map_target ht
    have hp := mem_extChartAt_source (I := 𝓡 3) ((extChartAt (𝓡 3) (z v)).symm u)
    refine hw ?_
    rw [← tangentCoordChange_self (I := 𝓡 3) (v := w) hs, ← tangentCoordChange_comp ⟨⟨hs, hp⟩, hs⟩]
    exact (congrArg _ h).trans (map_zero _)

/-- The framed direction at a point read in a chart. -/
theorem framedDirection_of_eq {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    {x₀ y : M} {u w : EuclideanSpace ℝ (Fin 3)} (h : (extChartAt (𝓡 3) x₀).symm u = y) :
    framedDirection x₀ τ (u, w) = (τ y).symm (tangentCoordChange (𝓡 3) x₀ y y w) := by
  subst h
  rfl

end Places

namespace BlockMap

variable {m : ℕ} {ι : Type*} {cl : Option (Fin m) → ι} (f : BlockMap cl)

/-- The direction at the block of the point at infinity: opposite to the offset of a first point
there, that of the offset of a second one, and for two points there that of the difference of the
inversions of their offsets. -/
def faceDirection (a b : Option (Fin m)) (q : Fin m → E3) : E3 :=
  if f.first a = none then
    (if f.first b = none then fasterInfinityDirection 1 (f.offset a q) (f.offset b q)
      else -f.offset a q)
  else f.offset b q

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  (e : E3 → M) (z : Fin m → M)
  (τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
  (B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)
  (Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ)

/-- A point of the piece in the coordinates at a scale. -/
def scaledPoint (v : Fin m) (p : ℝ × (Fin m → E3)) : M :=
  placeMap e (z v) (f.scaleMap p.1 p.2 v)

/-- The parameter, the place of the block of `a` and the framed direction from `a` to `b`. -/
def blockPoint (a b : Fin m) (p : ℝ × (Fin m → E3)) : ℝ × (M × EuclideanSpace ℝ (Fin 3)) :=
  (p.1, placeMap e (z a) (position (f.first (some a)) p.2),
    (τ (placeMap e (z a) (position (f.first (some a)) p.2))).symm
      (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z a)) (position (f.first (some a)) p.2)
        (f.offsetVector (some b, some a) p.2)))

/-- The boundary data pulled back to a block. -/
def blockTwoForm (a b : Fin m) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel (f.blockPoint e z τ a b) B w

/-- The limit two-form of the pair `a`, `b`. -/
def faceTwoForm (a b : Fin m) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ :=
  if f.first (some a) = none ∨ f.first (some b) = none then
    constantDirectionValue (f.faceDirection (some a) (some b)) w
  else if f.first (some a) = f.first (some b) then f.blockTwoForm e z τ B a b w
  else familyPull Ω (fun q => f.scaledPoint e z a (0, q)) (fun q => f.scaledPoint e z b (0, q)) w

/-- The limit forms of the pairs of points. -/
def faceForms (a b : Fin m) (w : ℝ × (Fin m → E3)) :
    (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ :=
  twoFormBilin (f.faceTwoForm e z τ B Ω a b w)

variable {e z τ B Ω} [IsManifold (𝓡 3) ∞ M] [DecidableEq ι]
  {o : Manifold.Orientation (𝓡 3) M} {r ε : ℝ} {U : Set (Fin m → E3)} {q : Fin m → E3}

omit [IsManifold (𝓡 3) ∞ M] [DecidableEq ι] in
theorem scaledPoint_zero (v : Fin m) :
    f.scaledPoint e z v (0, q) = placeMap e (z v) (position (f.first (some v)) q) := by
  simp [scaledPoint, scaleMap]

omit [IsManifold (𝓡 3) ∞ M] in
theorem offsetVector_ne_zero (hq : q ∈ f.genericSet U) {a b : Option (Fin m)} (hab : a ≠ b)
    (h : f.first a = f.first b) : f.offsetVector (a, b) q ≠ 0 :=
  hq.2.1 _ (Finset.mem_filter.2 ⟨(mem_clusterPairs cl).2 ⟨hab, f.cluster_eq h⟩, h⟩)

omit [DecidableEq ι] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
theorem place_eq_of_first_eq
    (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b) {a b : Option (Fin m)}
    (h : f.first a = f.first b) : place e z a = place e z b :=
  (hcl a b).1 (f.cluster_eq h)

variable (hε : IsRadius e r z ε) (hU : ∀ x ∈ U, ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε)
  (hq : q ∈ f.genericSet U)
include hε hU hq

omit [IsManifold (𝓡 3) ∞ M] in
/-- The configuration of the first members is in the balls. -/
theorem position_first_mem_ball (a : Option (Fin m)) :
    position (f.first a) q ∈ Metric.closedBall (placeCentre e (place e z a)) ε := by
  rcases a with _ | v
  · rw [f.first_none, position_apply, show place e z none = e 0 from rfl, placeCentre_infinity]
    exact Metric.mem_closedBall_self hε.pos.le
  · have h := hU _ hq.1 v
    show position _ q ∈ Metric.closedBall (placeCentre e (z v)) ε
    simpa [scaleMap] using h

/-- Points of different blocks are apart at scale zero. -/
theorem placeMap_first_ne (he : IsEndParametrisation o e) (hr : r ≤ 1)
    (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b) {c d : Option (Fin m)}
    (h : f.first c ≠ f.first d) :
    placeMap e (place e z c) (position (f.first c) q) ≠
      placeMap e (place e z d) (position (f.first d) q) := by
  have hc := f.position_first_mem_ball hε hU hq c
  have hd := f.position_first_mem_ball hε hU hq d
  by_cases hp : place e z c = place e z d
  · intro heq
    rw [← hp] at hd heq
    refine hq.2.2 (c, d) (Finset.mem_filter.2
      ⟨(mem_clusterPairs cl).2 ⟨fun e' => h (e' ▸ rfl), (hcl c d).2 hp⟩, h⟩) ?_
    show position c (f.scaleMap 0 q) - position d (f.scaleMap 0 q) = 0
    rw [position_scaleMap, position_scaleMap, placeMap_injective he hr hε hc hd heq]
    simp
  · exact hε.ne_of_place_ne c d hp _ hc _ hd

/-- A point outside the block of the point at infinity is away from it at scale zero. -/
theorem scaledPoint_zero_ne_infinity (he : IsEndParametrisation o e) (hr : r ≤ 1)
    (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b) {v : Fin m}
    (hv : f.first (some v) ≠ none) : f.scaledPoint e z v (0, q) ≠ e 0 := by
  have h := f.placeMap_first_ne hε hU hq he hr hcl (c := some v) (d := none)
    (by rwa [f.first_none])
  rw [scaledPoint_zero]
  simpa [f.first_none, position_apply, show place e z none = e 0 from rfl, placeMap_infinity,
    show place e z (some v) = z v from rfl] using h

/-- The points are smooth functions of the scale and the offsets near scale zero. -/
theorem eventually_contMDiffAt_scaledPoint (he : IsEndParametrisation o e) (hr : r ≤ 1) (v : Fin m) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), q),
      ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (z v)) (f.scaleMap p.1 p.2 v) ∧
      ContMDiffAt 𝓘(ℝ, ℝ × (Fin m → E3)) (𝓡 3) ∞ (f.scaledPoint e z v) p := by
  have hS : ContDiff ℝ ∞ fun p : ℝ × (Fin m → E3) => f.scaleMap p.1 p.2 v := by
    have e' : (fun p : ℝ × (Fin m → E3) => f.scaleMap p.1 p.2 v) =
        fun p => position (f.first (some v)) p.2 + p.1 • f.offset (some v) p.2 := by
      funext p; simp [scaleMap]
    rw [e']
    exact ((position _).contDiff.comp contDiff_snd).add
      (contDiff_fst.smul ((f.offset _).contDiff.comp contDiff_snd))
  have h0 := f.position_first_mem_ball hε hU hq (some v)
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), q),
      ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (z v)) (f.scaleMap p.1 p.2 v) := by
    refine (hS.continuous.tendsto' _ (position (f.first (some v)) q) ?_).eventually
      (eventually_contMDiffAt_placeMap he hr hε (a := some v) h0)
    simp [scaleMap]
  exact hev.mono fun p hp => ⟨hp, hp.comp p hS.contMDiff.contMDiffAt⟩

end BlockMap

/-! ### The limits of the pairs -/

section Limits

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin m → M} {U : Set (Fin m → E3)} {q₀ : Fin m → E3}
  (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε)
  (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b)
  (hU : ∀ x ∈ U, ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε) (f : BlockMap cl)
  (hq : q₀ ∈ f.genericSet U)
include hΩ hε hcl hU hq

/-- A point in the block at infinity, the other outside it. -/
theorem hasPairLimit_infinity_finite {a b : Fin m} (ha : f.first (some a) = none)
    (hb : f.first (some b) ≠ none) :
    HasPairLimit Ω (f.scaledPoint e z a) (f.scaledPoint e z b)
      (constantDirectionValue (f.faceDirection (some a) (some b))) q₀ := by
  obtain ⟨he, hr0, hr, -⟩ := hΩ.frame
  set x₀ := f.scaledPoint e z b (0, q₀) with hx₀
  have hza : z a = e 0 := f.place_eq_of_first_eq hcl (a := some a) (b := none)
    (ha.trans f.first_none.symm)
  have hXe : ∀ p : ℝ × (Fin m → E3), f.scaledPoint e z a p = e (p.1 • f.offset (some a) p.2) :=
    fun p => by simp [BlockMap.scaledPoint, BlockMap.scaleMap, hza, placeMap_infinity, ha,
      position_apply]
  have hball : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ‖p.1 • f.offset (some a) p.2‖ < r :=
    ((continuous_fst.smul ((f.offset _).continuous.comp continuous_snd)).norm.tendsto' _ 0
      (by simp)).eventually_lt_const hr0
  have hY := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr b
  have hX := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr a
  have hYc := (hY.self_of_nhds.2).continuousAt
  have hXc := (hX.self_of_nhds.2).continuousAt
  have hY0 : x₀ ≠ e 0 := f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl hb
  have hsrc : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.scaledPoint e z b p ∈ (extChartAt (𝓡 3) x₀).source :=
    hYc.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀))
  have hYne : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.scaledPoint e z b p ≠ e 0 :=
    hYc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hY0)
  have hne : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀),
      f.scaledPoint e z b p ≠ e (p.1 • f.offset (some a) p.2) := by
    refine Filter.Eventually.mono ((hYc.prodMk hXc).preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ?_)) fun p hp => hXe p ▸ hp
    show x₀ ≠ _
    rw [hXe]
    simpa using hY0
  have hoff : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.offset (some a) p.2 ≠ 0 :=
    (((f.offset _).continuous.comp continuous_snd).isOpen_preimage _
      isOpen_compl_singleton).mem_nhds (f.offset_ne_zero hq (by simp [ha]))
  refine hasPairLimit_of_extendsAs (hΩ.firstInfinity x₀)
    (L := fun p => (p.1, f.offset (some a) p.2, extChartAt (𝓡 3) x₀ (f.scaledPoint e z b p)))
    ?_ ?_ (Eventually.of_forall fun p hp i => hp) ?_ ?_ 0 (Eventually.of_forall fun q => rfl) ?_
  · filter_upwards [hY, hsrc] with p hp hs
    rw [extChartAt_source] at hs
    exact contDiffAt_fst.prodMk ((((f.offset _).contDiff.comp contDiff_snd).contDiffAt).prodMk
      (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hs).comp p hp.2)))
  · filter_upwards [hball, hsrc, hYne, hne, hoff] with p h1 h2 h3 h4 h5 hp
    exact ⟨hp, h5, h1, (extChartAt (𝓡 3) x₀).map_source h2,
      by rwa [(extChartAt (𝓡 3) x₀).left_inv h2], by rwa [(extChartAt (𝓡 3) x₀).left_inv h2]⟩
  · filter_upwards [hsrc] with p h2
    exact Prod.ext (hXe p) ((extChartAt (𝓡 3) x₀).left_inv h2).symm
  · filter_upwards [hball, hsrc] with p h1 h2 hp
    exact mdifferentiableAt_pair (fun q : ℝ × E3 × E3 => q.1 • q.2.1)
      (fun q : ℝ × E3 × E3 => q.2.2) (by fun_prop) (by fun_prop)
      ((he.1 ⟨_, mem_ball_zero_iff.2 (h1.trans_le hr)⟩).mdifferentiableAt (by simp))
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds
          ((extChartAt (𝓡 3) x₀).map_source h2))).mdifferentiableAt (by simp))
  · have hL0 : ∀ᶠ q in 𝓝 q₀, DifferentiableAt ℝ (fun x : Fin m → E3 => ((0 : ℝ),
        f.offset (some a) x, extChartAt (𝓡 3) x₀ (f.scaledPoint e z b (0, x)))) q := by
      have hc : Tendsto (fun q : Fin m → E3 => ((0 : ℝ), q)) (𝓝 q₀) (𝓝 ((0 : ℝ), q₀)) :=
        (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
      filter_upwards [hc.eventually hY, hc.eventually hsrc] with q hp hs
      rw [extChartAt_source] at hs
      exact (differentiableAt_const _).prodMk ((f.offset _).differentiableAt.prodMk
        (((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' hs).comp ((0 : ℝ), q) hp.2)
          ).differentiableAt (by simp)).comp q
            ((differentiableAt_const _).prodMk differentiableAt_id)))
    filter_upwards [hL0] with q hd t
    rw [constantDirectionValue_comp (by fun_prop) hd]
    have e' : f.faceDirection (some a) (some b) = fun x => -f.offset (some a) x := by
      funext x; simp [BlockMap.faceDirection, ha, hb]
    rw [e']

omit [T2Space M] hε hU in
/-- Two points in the block at infinity. -/
theorem hasPairLimit_infinity {a b : Fin m} (hab : a ≠ b) (ha : f.first (some a) = none)
    (hb : f.first (some b) = none) :
    HasPairLimit Ω (f.scaledPoint e z a) (f.scaledPoint e z b)
      (constantDirectionValue (f.faceDirection (some a) (some b))) q₀ := by
  obtain ⟨he, hr0, hr, -⟩ := hΩ.frame
  have hz : ∀ {c : Fin m}, f.first (some c) = none → ∀ p : ℝ × (Fin m → E3),
      f.scaledPoint e z c p = e (p.1 • f.offset (some c) p.2) := fun {c} hc p => by
    have hzc : z c = e 0 := f.place_eq_of_first_eq hcl (a := some c) (b := none)
      (hc.trans f.first_none.symm)
    simp [BlockMap.scaledPoint, BlockMap.scaleMap, hzc, placeMap_infinity, hc, position_apply]
  have hball : ∀ c, ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ‖p.1 • f.offset (some c) p.2‖ < r := fun c =>
    ((continuous_fst.smul ((f.offset _).continuous.comp continuous_snd)).norm.tendsto' _ 0
      (by simp)).eventually_lt_const hr0
  have hoff : ∀ {c}, f.first (some c) = none → ∀ᶠ p in 𝓝 ((0 : ℝ), q₀),
      f.offset (some c) p.2 ≠ 0 := fun {c} hc =>
    (((f.offset _).continuous.comp continuous_snd).isOpen_preimage _
      isOpen_compl_singleton).mem_nhds (f.offset_ne_zero hq (by simp [hc]))
  have hne : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.offsetVector (some a, some b) p.2 ≠ 0 :=
    (((f.offsetVector _).continuous.comp continuous_snd).isOpen_preimage _
      isOpen_compl_singleton).mem_nhds
        (f.offsetVector_ne_zero hq (fun h => hab (Option.some_inj.1 h)) (ha.trans hb.symm))
  refine hasPairLimit_of_extendsAs hΩ.fasterInfinity
    (L := fun p => (p.1, 1, f.offset (some a) p.2, f.offset (some b) p.2)) ?_ ?_
    (Eventually.of_forall fun p hp i => ?_) (Eventually.of_forall fun p => ?_) ?_ 0
    (Eventually.of_forall fun q => rfl) ?_
  · exact Eventually.of_forall fun p => (contDiff_fst.prodMk (contDiff_const.prodMk
      (((f.offset _).contDiff.comp contDiff_snd).prodMk
        ((f.offset _).contDiff.comp contDiff_snd)))).contDiffAt
  · filter_upwards [hball a, hball b, hoff ha, hoff hb, hne] with p h1 h2 h3 h4 h5 hp
    exact ⟨hp, zero_le_one, h3, h4, fun h => h5 (by
      rw [BlockMap.offsetVector, sub_apply, sub_eq_zero]; simpa using h),
      by simpa using h1, h2⟩
  · fin_cases i
    · exact hp
    · exact one_pos
  · rw [hz ha, hz hb, mul_one]
  · filter_upwards [hball a, hball b] with p h1 h2 hp
    refine mdifferentiableAt_pair (fun q : ℝ × ℝ × E3 × E3 => (q.1 * q.2.1) • q.2.2.1)
      (fun q : ℝ × ℝ × E3 × E3 => q.1 • q.2.2.2) (by fun_prop) (by fun_prop)
      ((he.1 ⟨_, mem_ball_zero_iff.2 ?_⟩).mdifferentiableAt (by simp))
      ((he.1 ⟨_, mem_ball_zero_iff.2 (h2.trans_le hr)⟩).mdifferentiableAt (by simp))
    simpa using h1.trans_le hr
  · refine Eventually.of_forall fun q t => ?_
    refine Eq.trans ?_ (constantDirectionValue_comp
      (G := fun q : ℝ × ℝ × E3 × E3 => fasterInfinityDirection q.2.1 q.2.2.1 q.2.2.2)
      (L := fun x : Fin m → E3 => ((0 : ℝ), (1 : ℝ), f.offset (some a) x, f.offset (some b) x))
      ?_ (by fun_prop)).symm
    · have e' : f.faceDirection (some a) (some b) =
          fun x => fasterInfinityDirection 1 (f.offset (some a) x) (f.offset (some b) x) := by
        funext x; simp [BlockMap.faceDirection, ha, hb]
      rw [e']
    · exact ((((differentiableAt_fst.comp _ differentiableAt_snd).mul
        ((differentiableAt_fst.comp _ (differentiableAt_snd.comp _ differentiableAt_snd)).norm_sq
          ℝ)).smul (differentiableAt_snd.comp _ (differentiableAt_snd.comp _ differentiableAt_snd))).sub
        (((differentiableAt_snd.comp _ (differentiableAt_snd.comp _ differentiableAt_snd)).norm_sq
          ℝ).smul (differentiableAt_fst.comp _ (differentiableAt_snd.comp _ differentiableAt_snd))))

/-- A point outside the block at infinity, the other in it. -/
theorem hasPairLimit_finite_infinity {a b : Fin m} (ha : f.first (some a) ≠ none)
    (hb : f.first (some b) = none) :
    HasPairLimit Ω (f.scaledPoint e z a) (f.scaledPoint e z b)
      (constantDirectionValue (f.faceDirection (some a) (some b))) q₀ := by
  obtain ⟨he, hr0, hr, -⟩ := hΩ.frame
  have hzb : z b = e 0 := f.place_eq_of_first_eq hcl (a := some b) (b := none)
    (hb.trans f.first_none.symm)
  have hXe : ∀ p : ℝ × (Fin m → E3), f.scaledPoint e z b p = e (p.1 • f.offset (some b) p.2) :=
    fun p => by simp [BlockMap.scaledPoint, BlockMap.scaleMap, hzb, placeMap_infinity, hb,
      position_apply]
  have hball : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ‖p.1 • f.offset (some b) p.2‖ < r :=
    ((continuous_fst.smul ((f.offset _).continuous.comp continuous_snd)).norm.tendsto' _ 0
      (by simp)).eventually_lt_const hr0
  have hA := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr a
  have hB := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr b
  have hAc := (hA.self_of_nhds.2).continuousAt
  have hA0 := f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl ha
  have hAne : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.scaledPoint e z a p ≠ e 0 :=
    hAc.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hA0)
  have hne : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.scaledPoint e z b p ≠ f.scaledPoint e z a p := by
    refine ((hB.self_of_nhds.2).continuousAt.prodMk hAc).preimage_mem_nhds
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds ?_)
    show f.scaledPoint e z b (0, q₀) ≠ _
    rw [hXe]
    simpa using hA0.symm
  have hoff : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.offset (some b) p.2 ≠ 0 :=
    (((f.offset _).continuous.comp continuous_snd).isOpen_preimage _
      isOpen_compl_singleton).mem_nhds (f.offset_ne_zero hq (by simp [hb]))
  refine ((hasPairLimit_infinity_finite hΩ hε hcl hU f hq hb ha).swap ?_).congr
    (Eventually.of_forall fun q t => ?_)
  · filter_upwards [hA, hB, hball, hAne, hne, hoff] with p h1 h2 h3 h4 h5 h6 hp
    have hι : MDifferentiableAt 𝓘(ℝ, Fin m → E3) 𝓘(ℝ, ℝ × (Fin m → E3))
        (fun q : Fin m → E3 => (p.1, q)) p.2 :=
      ((differentiableAt_const _).prodMk differentiableAt_id).mdifferentiableAt
    refine ⟨MDifferentiableAt.comp (g := f.scaledPoint e z b) (f := fun q => (p.1, q)) p.2
        (h2.2.mdifferentiableAt (by simp)) hι,
      MDifferentiableAt.comp (g := f.scaledPoint e z a) (f := fun q => (p.1, q)) p.2
        (h1.2.mdifferentiableAt (by simp)) hι,
      fun t s s' u v u' v' => hΩ.antisymm t _ _ h5 ?_ h4 s s' u v u' v'⟩
    rw [hXe]
    intro h
    exact smul_ne_zero hp.ne' h6 (he.2.1 (mem_ball_zero_iff.2 (h3.trans_le hr))
      (Metric.mem_ball_self one_pos) h)
  · have e₁ : f.faceDirection (some b) (some a) = fun x => -f.offset (some b) x := by
      funext x; simp [BlockMap.faceDirection, ha, hb]
    have e₂ : f.faceDirection (some a) (some b) = fun x => f.offset (some b) x := by
      funext x; simp [BlockMap.faceDirection, ha]
    rw [e₁, e₂, constantDirectionValue_neg, neg_neg]

/-- Two points in one finite block. -/
theorem hasPairLimit_block {a b : Fin m} (hab : a ≠ b) (ha : f.first (some a) ≠ none)
    (heq : f.first (some a) = f.first (some b)) :
    HasPairLimit Ω (f.scaledPoint e z a) (f.scaledPoint e z b)
      (f.blockTwoForm e z τ B a b) q₀ := by
  obtain ⟨he, hr0, hr, -⟩ := hΩ.frame
  have hzab : z b = z a := (f.place_eq_of_first_eq hcl heq).symm
  set P := placeMap e (z a) with hP
  set c₀ := position (f.first (some a)) q₀ with hc₀
  set x₀ := P c₀ with hx₀
  have hmem : c₀ ∈ Metric.closedBall (placeCentre e (z a)) ε :=
    f.position_first_mem_ball hε hU hq (some a)
  have hPs : ∀ᶠ u in 𝓝 c₀, ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ P u ∧
      P u ∈ (extChartAt (𝓡 3) x₀).source := by
    have h1 := eventually_contMDiffAt_placeMap he hr hε (a := some a) hmem
    exact h1.and (h1.self_of_nhds.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source x₀)))
  have hφ : ∀ᶠ u in 𝓝 c₀, ContDiffAt ℝ ∞ (extChartAt (𝓡 3) x₀ ∘ P) u :=
    hPs.mono fun u hu => contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by simpa only [extChartAt_source] using hu.2)).comp u hu.1)
  obtain ⟨g, hg, hgφ⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt hφ
  obtain ⟨V, hVall, hVo, hcV⟩ := eventually_nhds_iff.1 (hgφ.and hPs)
  have hgd : ∀ u ∈ V, fderiv ℝ g u = placeDeriv e (z a) x₀ u := fun u hu => by
    have h1 : g =ᶠ[𝓝 u] extChartAt (𝓡 3) x₀ ∘ P :=
      eventually_of_mem (hVo.mem_nhds hu) fun w hw => (hVall w hw).1
    rw [h1.fderiv_eq]
    have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) P u :=
      (hVall u hu).2.1.mdifferentiableAt (by simp)
    have hD := Manifold.hasFDerivAt_extChartAt_comp (𝓡 3) hd (hVall u hu).2.2
    exact HasFDerivAt.fderiv (𝕜 := ℝ) (E := E3) (F := E3) hD
  obtain ⟨Δ, hΔ, hΔid, hΔ0⟩ := exists_polarLift hg
  let δ : (Fin m → E3) →L[ℝ] E3 := f.offsetVector (some b, some a)
  let u : ℝ × (Fin m → E3) → E3 := fun p => f.scaleMap p.1 p.2 a
  have hu : ∀ p : ℝ × (Fin m → E3),
      u p = position (f.first (some a)) p.2 + p.1 • f.offset (some a) p.2 := fun p => by
    simp [u, BlockMap.scaleMap]
  have hub : ∀ p : ℝ × (Fin m → E3), f.scaleMap p.1 p.2 b = u p + p.1 • δ p.2 := fun p => by
    simp only [hu, δ, BlockMap.offsetVector, BlockMap.scaleMap, ContinuousLinearMap.pi_apply,
      add_apply, smul_apply, sub_apply, smul_sub, heq]
    abel
  have hud : ContDiff ℝ ∞ u := by
    rw [funext hu]
    exact ((position _).contDiff.comp contDiff_snd).add
      (contDiff_fst.smul ((f.offset _).contDiff.comp contDiff_snd))
  have hu0 : ∀ q, u (0, q) = position (f.first (some a)) q := fun q => by simp [hu]
  let L : ℝ × (Fin m → E3) → E3 × ℝ × E3 := fun p => (g (u p), p.1, Δ (u p, p.1, δ p.2))
  have hL : ContDiff ℝ ∞ L := (hg.comp hud).prodMk (contDiff_fst.prodMk
    (hΔ.comp (hud.prodMk (contDiff_fst.prodMk (δ.contDiff.comp contDiff_snd)))))
  have hpol : ∀ p, polarMap (L p) = (g (u p), g (u p + p.1 • δ p.2)) := fun p => by
    refine Prod.ext rfl ?_
    show g (u p) + p.1 • Δ (u p, p.1, δ p.2) = _
    have h := hΔid (u p, p.1, δ p.2)
    simp only at h
    rw [h]
    exact add_sub_cancel _ _
  have hnear : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), u p ∈ V ∧ u p + p.1 • δ p.2 ∈ V := by
    have h1 : Tendsto u (𝓝 ((0 : ℝ), q₀)) (𝓝 c₀) := hud.continuous.tendsto' _ _ (hu0 q₀)
    have h2 : Tendsto (fun p : ℝ × (Fin m → E3) => u p + p.1 • δ p.2) (𝓝 ((0 : ℝ), q₀)) (𝓝 c₀) :=
      (hud.continuous.add (continuous_fst.smul (δ.continuous.comp continuous_snd))).tendsto' _ _
        (by simp [hu0, hc₀])
    exact (h1.eventually (hVo.mem_nhds hcV)).and (h2.eventually (hVo.mem_nhds hcV))
  have hsymm : ∀ w ∈ V, (extChartAt (𝓡 3) x₀).symm (g w) = P w ∧
      g w ∈ (extChartAt (𝓡 3) x₀).target := fun w hw => by
    obtain ⟨h1, -, h2⟩ := hVall w hw
    rw [h1]
    exact ⟨(extChartAt (𝓡 3) x₀).left_inv h2, (extChartAt (𝓡 3) x₀).map_source h2⟩
  have hXP : ∀ p, f.scaledPoint e z a p = P (u p) := fun p => rfl
  have hYP : ∀ p, f.scaledPoint e z b p = P (u p + p.1 • δ p.2) := fun p => by
    rw [← hub]
    show placeMap e (z b) _ = _
    rw [hzab]
  have hδ : δ q₀ ≠ 0 :=
    f.offsetVector_ne_zero hq (fun h => hab (Option.some_inj.1 h).symm) heq.symm
  have hΔne : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), (L p).2.2 ≠ 0 := by
    refine (hL.continuous.snd.snd.isOpen_preimage _ isOpen_compl_singleton).mem_nhds ?_
    show Δ (u (0, q₀), 0, δ q₀) ≠ 0
    rw [hu0, ← hc₀, hΔ0, hgd c₀ hcV]
    intro h
    have h' := tangentCoordChange_placeDeriv (e := e) (x := z a) (c := x₀) (u := c₀)
      (hVall c₀ hcV).2.2 (δ q₀)
    rw [h, map_zero] at h'
    exact mfderiv_placeMap_ne_zero he hr hε a hmem hδ h'.symm
  have hA := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr a
  have hB := f.eventually_contMDiffAt_scaledPoint hε hU hq he hr b
  have hb : f.first (some b) ≠ none := heq ▸ ha
  have hXne : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), f.scaledPoint e z a p ≠ e 0 ∧
      f.scaledPoint e z b p ≠ e 0 :=
    Filter.Eventually.and
      (hA.self_of_nhds.2.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds (f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl ha)))
      (hB.self_of_nhds.2.continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds (f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl hb)))
  refine hasPairLimit_of_extendsAs (hΩ.diagonal x₀) (L := L)
    (Eventually.of_forall fun p => hL.contDiffAt) ?_ (Eventually.of_forall fun p hp i => hp)
    ?_ ?_ 0 (Eventually.of_forall fun q => rfl) ?_
  · filter_upwards [hnear, hΔne, hXne] with p h1 h2 h3 hp
    refine ⟨⟨(hsymm _ h1.1).2, ?_, hp, h2⟩, ?_, ?_⟩
    · rw [hpol]; exact (hsymm _ h1.2).2
    · rw [hpol]; exact ((hsymm _ h1.1).1.trans (hXP p).symm).trans_ne h3.1
    · rw [hpol]; exact ((hsymm _ h1.2).1.trans (hYP p).symm).trans_ne h3.2
  · filter_upwards [hnear] with p h1
    rw [hpol, hXP, hYP, (hsymm _ h1.1).1, (hsymm _ h1.2).1]
  · filter_upwards [hnear] with p h1 hp
    have hd : ∀ w ∈ (extChartAt (𝓡 3) x₀).target,
        MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm w := fun w hw =>
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hw)).mdifferentiableAt (by simp)
    refine mdifferentiableAt_pair (fun q : E3 × ℝ × E3 => q.1)
      (fun q : E3 × ℝ × E3 => q.1 + q.2.1 • q.2.2) (by fun_prop) (by fun_prop)
      (hd _ (hsymm _ h1.1).2) (hd _ ?_)
    show (polarMap (L p)).2 ∈ _
    rw [hpol]
    exact (hsymm _ h1.2).2
  · have hq0 : Tendsto (fun q : Fin m → E3 => ((0 : ℝ), q)) (𝓝 q₀) (𝓝 ((0 : ℝ), q₀)) :=
      (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
    filter_upwards [hq0.eventually hnear.eventually_nhds, hq0.eventually hXne] with q hqV hqne t
    let ψ : ℝ × (Fin m → E3) → ℝ × E3 × ℝ × E3 := fun v => (v.1, L (0, v.2))
    have hL0 : DifferentiableAt ℝ (fun x : Fin m → E3 => L (0, x)) q :=
      (hL.differentiable (by simp)).differentiableAt.comp q
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have hψ : HasFDerivAt ψ
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (fun x => L (0, x)) q)) (t, q) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (f := Prod.snd) (g := fun x => L (0, x)) (t, q)
        hL0.hasFDerivAt hasFDerivAt_snd)
    have hfp : MDifferentiableAt 𝓘(ℝ, ℝ × E3 × ℝ × E3) familyModel (framedPoint τ x₀) (ψ (t, q)) :=
      (mdifferentiableAt_framedPoint hΩ.frame x₀ (hsymm _ hqV.self_of_nhds.1).2
        (((hsymm _ hqV.self_of_nhds.1).1.trans (hXP _).symm).trans_ne hqne.1)).1
    have hev : f.blockPoint e z τ a b =ᶠ[𝓝 (t, q)] framedPoint τ x₀ ∘ ψ := by
      have hs : Tendsto (fun v : ℝ × (Fin m → E3) => ((0 : ℝ), v.2)) (𝓝 (t, q))
          (𝓝 ((0 : ℝ), q)) := (continuous_const.prodMk continuous_snd).tendsto' _ _ rfl
      filter_upwards [hs.eventually hqV] with v hv
      obtain ⟨hv, -⟩ := hv
      have hΔv : Δ (u (0, v.2), 0, δ v.2) = placeDeriv e (z a) x₀ (u (0, v.2)) (δ v.2) := by
        rw [hΔ0, hgd _ hv]
      show (v.1, P (position (f.first (some a)) v.2), _) =
        (v.1, (extChartAt (𝓡 3) x₀).symm (g (u (0, v.2))),
          framedDirection x₀ τ (g (u (0, v.2)), Δ (u (0, v.2), 0, δ v.2)))
      rw [framedDirection_of_eq (hsymm _ hv).1, hΔv, (hsymm _ hv).1]
      refine Prod.ext rfl (Prod.ext (congrArg P (hu0 v.2).symm) ?_)
      have hpd := tangentCoordChange_placeDeriv (e := e) (x := z a) (c := x₀) (u := u (0, v.2))
        (hVall _ hv).2.2 (δ v.2)
      rw [← hu0 v.2]
      exact (congrArg (τ (P (u (0, v.2)))).symm hpd).symm
    have hchain := hev.mfderiv_eq.trans (mfderiv_comp (t, q) hfp hψ.differentiableAt.mdifferentiableAt)
    rw [mfderiv_eq_fderiv, hψ.fderiv] at hchain
    let B' : ℝ × (M × E3) → (ℝ × E3 × E3) [⋀^Fin 2]→L[ℝ] ℝ := fun v => B v
    show (B' (f.blockPoint e z τ a b (t, q))).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, ℝ × (Fin m → E3)) familyModel (f.blockPoint e z τ a b) (t, q) :
          ℝ × (Fin m → E3) →L[ℝ] ℝ × E3 × E3) =
      ((B' (framedPoint τ x₀ (ψ (t, q)))).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, ℝ × E3 × ℝ × E3) familyModel (framedPoint τ x₀) (ψ (t, q)) :
          ℝ × E3 × ℝ × E3 →L[ℝ] ℝ × E3 × E3)).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (fun x => L (0, x)) q))
    rw [hchain, hev.self_of_nhds]
    rfl

/-- **The pull-backs of a family by a pair converge to the limit form.** -/
theorem hasPairLimit_faceTwoForm {a b : Fin m} (hab : a ≠ b) :
    HasPairLimit Ω (f.scaledPoint e z a) (f.scaledPoint e z b) (f.faceTwoForm e z τ B Ω a b)
      q₀ := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  by_cases ha : f.first (some a) = none
  · by_cases hb : f.first (some b) = none
    · exact (hasPairLimit_infinity hΩ hcl f hq hab ha hb).congr
        (Eventually.of_forall fun q t => by rw [BlockMap.faceTwoForm, if_pos (Or.inl ha)])
    · exact (hasPairLimit_infinity_finite hΩ hε hcl hU f hq ha hb).congr
        (Eventually.of_forall fun q t => by rw [BlockMap.faceTwoForm, if_pos (Or.inl ha)])
  by_cases hb : f.first (some b) = none
  · exact (hasPairLimit_finite_infinity hΩ hε hcl hU f hq ha hb).congr
      (Eventually.of_forall fun q t => by rw [BlockMap.faceTwoForm, if_pos (Or.inr hb)])
  by_cases heq : f.first (some a) = f.first (some b)
  · exact (hasPairLimit_block hΩ hε hcl hU f hq hab ha heq).congr
      (Eventually.of_forall fun q t => by
        rw [BlockMap.faceTwoForm, if_neg (not_or.2 ⟨ha, hb⟩), if_pos heq])
  have hsm := fun v => (f.eventually_contMDiffAt_scaledPoint hε hU hq he hr v).mono fun p hp => hp.2
  have hne := f.placeMap_first_ne hε hU hq he hr hcl heq
  refine (hasPairLimit_of_apart
    ((isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)).inter
      ((isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).inter
        (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)))
    hΩ.smooth (hsm a) (hsm b) (fun t => ⟨?_, f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl ha,
      f.scaledPoint_zero_ne_infinity hε hU hq he hr hcl hb⟩) fun t t' x y h => h).congr
    (Eventually.of_forall fun q t => by
      rw [BlockMap.faceTwoForm, if_neg (not_or.2 ⟨ha, hb⟩), if_neg heq])
  show f.scaledPoint e z a (0, q₀) ≠ f.scaledPoint e z b (0, q₀)
  rw [f.scaledPoint_zero, f.scaledPoint_zero]
  exact hne

omit [T2Space M] hcl in
/-- Near scale zero the scaled form of an edge is the pull-back by the pair of points. -/
theorem eventually_scaledForms_eq (D : Diagram (Fin m) Empty) (h : Fin m × Fin 3) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ∀ t : ℝ, ∀ u v : ℝ × (Fin m → E3),
      f.scaledForms (pieceForms Ω e z D) p.1 h (t, p.2) u v =
        familyPull Ω (fun x => f.scaledPoint e z h.1 (p.1, x))
          (fun x => f.scaledPoint e z (D.slotPair h).1 (p.1, x)) (t, p.2) ![u, v] := by
  obtain ⟨he, -, hr, -⟩ := hΩ.frame
  filter_upwards [f.eventually_contMDiffAt_scaledPoint hε hU hq he hr h.1,
    f.eventually_contMDiffAt_scaledPoint hε hU hq he hr (D.slotPair h).1] with p h1 h2 t u v
  have hd : ∀ w : Fin m, ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap e (z w)) (f.scaleMap p.1 p.2 w) →
      MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3) (fun x : Fin m → E3 => pieceMap e z x w)
        (f.scaleMap p.1 p.2) := fun w hw =>
    ((hw.comp (f.scaleMap p.1 p.2) (contDiff_apply ℝ E3 w).contMDiff.contMDiffAt)).mdifferentiableAt
      (by simp)
  have hcomp := familyPull_comp (Ω := Ω) (t := t) (g := f.scaleMap p.1) (q := p.2)
    (hd h.1 h1.1) (hd _ h2.1) (f.scaleMap p.1).differentiableAt
  rw [ContinuousLinearMap.fderiv] at hcomp
  simp only [BlockMap.scaledForms, pullForms, pieceForms, ContinuousLinearMap.bilinearComp_apply,
    twoFormBilin_apply]
  refine Eq.trans ?_ (DFunLike.congr_fun hcomp ![u, v]).symm
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

end Limits

namespace BlockMap

variable {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r ε : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {B : (q : ℝ × (M × EuclideanSpace ℝ (Fin 3))) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Ω : (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {z : Fin m → M} {U : Set (Fin m → E3)}

/-- **The forms of a family converge on the faces of a piece.** -/
theorem hasScaledLimit_faceForms (hΩ : IsFamily o e r τ B Ω) (hε : IsRadius e r z ε)
    (hcl : ∀ a b, cl a = cl b ↔ place e z a = place e z b)
    (hU : ∀ x ∈ U, ∀ v, x v ∈ Metric.closedBall (placeCentre e (z v)) ε) (f : BlockMap cl)
    {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) {I : Set ℝ} (hI : IsCompact I) :
    f.HasScaledLimit D.tailSlots (pieceForms Ω e z D)
      (pairForms D.slotPair (f.faceForms e z τ B Ω)) I U := by
  have hlim : ∀ q ∈ f.genericSet U, ∀ h : Fin m × Fin 3,
      HasPairLimit Ω (f.scaledPoint e z h.1) (f.scaledPoint e z (D.slotPair h).1)
        (f.faceTwoForm e z τ B Ω h.1 (D.slotPair h).1) q := fun q hq h =>
    hasPairLimit_faceTwoForm hΩ hε hcl hU f hq (slot_ends_ne hD h)
  refine ⟨fun t _ q hq h _ u v => ?_, fun t _ h _ q hq => ?_, fun Q hQ hQU => ?_⟩
  · have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        familyPull Ω (fun x => f.scaledPoint e z h.1 (s, x))
          (fun x => f.scaledPoint e z (D.slotPair h).1 (s, x)) (t, q) ![u, v] =
        f.scaledForms (pieceForms Ω e z D) s h (t, q) u v :=
      (((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), q) rfl).eventually
        (eventually_scaledForms_eq hΩ hε hU f hq D h)).filter_mono nhdsWithin_le_nhds |>.mono
          fun s hs => (hs t u v).symm
    refine Tendsto.congr' hev ?_
    rw [show pairForms D.slotPair (f.faceForms e z τ B Ω) h (t, q) u v =
      f.faceTwoForm e z τ B Ω h.1 (D.slotPair h).1 (t, q) ![u, v] from twoFormBilin_apply _ u v]
    exact ((continuous_eval_const ![u, v]).tendsto _).comp ((hlim q hq h).tendsto t)
  · have hlin := isBoundedLinearMap_twoFormBilin (X := ℝ × (Fin m → E3))
    exact ((IsBoundedLinearMap.continuous (𝕜 := ℝ) (E := (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ)
      (F := (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ) hlin).continuousAt.comp
        ((hlim q hq h).continuousAt t)).continuousWithinAt
  · refine hQ.induction_on
      (p := fun s => ∃ C : ℝ, ∀ᶠ s' in 𝓝[>] (0 : ℝ), ∀ t ∈ I, ∀ q ∈ s, ∀ h ∈ D.tailSlots, ∀ u v,
        |f.scaledForms (pieceForms Ω e z D) s' h (t, q) u v| ≤ C * ‖u‖ * ‖v‖)
      ⟨0, Eventually.of_forall fun _ t _ q hq => absurd hq (notMem_empty q)⟩
      (fun s s' hss ⟨C, hC⟩ => ⟨C, hC.mono fun _ hs t ht q hq => hs t ht q (hss hq)⟩)
      (fun s s' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', (hC.and hC').mono fun _ hs t ht q hq h hh u v =>
        hq.elim (fun h1 => (hs.1 t ht q h1 h hh u v).trans (by gcongr; exact le_max_left _ _))
          fun h1 => (hs.2 t ht q h1 h hh u v).trans (by gcongr; exact le_max_right _ _)⟩)
      fun q₀ hq₀ => ?_
    choose V hV C hC using fun h : Fin m × Fin 3 => (hlim q₀ (hQU hq₀) h).bounded hI
    have heq := eventually_all.2 fun h : Fin m × Fin 3 =>
      eventually_scaledForms_eq hΩ hε hU f (hQU hq₀) D h
    rw [nhds_prod_eq] at heq
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 heq
    refine ⟨(⋂ h, V h) ∩ {q | pb q}, mem_nhdsWithin_of_mem_nhds (inter_mem (iInter_mem.2 hV) hpb),
      ∑ h, |C h|, ?_⟩
    filter_upwards [eventually_all.2 hC, hpa.filter_mono nhdsWithin_le_nhds] with s hs hpas
      t ht q hq h _ u v
    rw [hab hpas hq.2 h t u v, ← twoFormBilin_apply]
    refine (abs_twoFormBilin_le _ u v).trans (by
      gcongr
      exact ((hs h t ht q (mem_iInter.1 hq.1 h)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun h => |C h|) (fun h _ => abs_nonneg _) (Finset.mem_univ h)))

end BlockMap

end Manifold3.KKT

end
