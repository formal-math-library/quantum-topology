/-
The Kirby diagram of an attaching link whose level is the unit sphere of four-space.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Kirby.PushOffLinking
import Canon.Lemmas.Published5.Cerf.Ball
import Canon.Lemmas.Published5.Cerf.SphereBand
import Canon.Published5.Cerf.Parallel

/-!
# Attaching links on the unit sphere

If the level of an attaching link on four-space is the unit sphere, then there is no 1-handle, and
the components with their parallels are a framed link in the sphere, that is, a Kirby diagram
without dots.  Every framed link arises in this way.

## Main definitions

* `Published5.Cerf.Ball.framedLink`: an attaching link as a framed link in the sphere.
* `Published5.Cerf.Ball.diagram`: its Kirby diagram.
* `Published5.Cerf.Ball.ofTube`: a link in the sphere with a tube as an attaching link.

## Main results

* `Published5.Cerf.Ball.sphereLinkingNumber_eq_framing`: the framings may be computed with any two
  parallels.
* `Published5.Cerf.Ball.framedLink_ofTube`: every link in the sphere is an attaching link.
-/

open Manifold Metric Set
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace Published5.Cerf.Ball

/-! ### A disc in the unit disc -/

/-- A diffeomorphism of the plane onto a disc in the open unit disc, which takes `1` to `2 / 3`. -/
def shrink (w : ℂ) : ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) (√(8 / 9)) w

/-- A formula for the map onto the smaller disc. -/
theorem shrink_eq (w : ℂ) : shrink w = ((√(8 / 9) / √(1 + ‖w‖ ^ 2) : ℝ) : ℂ) * w := by
  have h : (0 : ℝ) < √(8 / 9) := by positivity
  unfold shrink OpenPartialHomeomorph.univBall
  rw [dif_pos h]
  simp [OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.unitBallBall]
  ring

/-- The map onto the smaller disc is smooth. -/
theorem contDiff_shrink : ContDiff ℝ ∞ shrink := OpenPartialHomeomorph.contDiff_univBall

/-- The map onto the smaller disc is injective. -/
theorem shrink_injective : Function.Injective shrink := ThinTube.injective_univBall

/-- The map onto the smaller disc is immersed. -/
theorem fderiv_shrink_injective (w : ℂ) : Function.Injective (fderiv ℝ shrink w) :=
  ThinTube.injective_fderiv_univBall (by positivity) w

/-- The map onto the smaller disc fixes the centre. -/
theorem shrink_zero : shrink 0 = 0 := by rw [shrink_eq, mul_zero]

/-- The size of the image of a point in the smaller disc. -/
theorem norm_shrink_sq (w : ℂ) : ‖shrink w‖ ^ 2 * (1 + ‖w‖ ^ 2) = 8 / 9 * ‖w‖ ^ 2 := by
  rw [shrink_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- The smaller disc lies in the unit disc. -/
theorem norm_shrink_le (w : ℂ) : ‖shrink w‖ ≤ 1 := by
  have h := norm_shrink_sq w
  by_contra hn
  push Not at hn
  have h1 : 1 < ‖shrink w‖ ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖w‖]

/-- The open unit disc is carried into the disc of the radius `2 / 3`. -/
theorem norm_shrink_lt {w : ℂ} (hw : ‖w‖ < 1) : ‖shrink w‖ < 2 / 3 := by
  have h := norm_shrink_sq w
  have h2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  by_contra hn
  push Not at hn
  have h3 : 4 / 9 ≤ ‖shrink w‖ ^ 2 := by nlinarith
  nlinarith [sq_nonneg ‖w‖]

/-- The map onto the smaller disc takes `1` to `2 / 3`. -/
theorem shrink_one : shrink 1 = 2 / 3 := by
  have h : √(8 / 9) / √(1 + ‖(1 : ℂ)‖ ^ 2) = 2 / 3 := by
    rw [← Real.sqrt_div (by norm_num), norm_one,
      show (8 / 9 / (1 + 1 ^ 2) : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [shrink_eq, h]
  push_cast
  ring

/-- The points of the smaller disc. -/
theorem exists_shrink_eq {v : ℂ} (hv : ‖v‖ ^ 2 < 8 / 9) : ∃ w, shrink w = v := by
  have h : v ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) (√(8 / 9))).target := by
    rw [OpenPartialHomeomorph.univBall_target _ (by positivity), mem_ball_zero_iff]
    exact Real.lt_sqrt_of_sq_lt hv
  exact ⟨_, OpenPartialHomeomorph.right_inv _ h⟩

/-- The map onto the smaller disc commutes with the reflection in the real axis. -/
theorem shrink_conj (w : ℂ) : shrink ((starRingEnd ℂ) w) = (starRingEnd ℂ) (shrink w) := by
  rw [shrink_eq, shrink_eq, map_mul, Complex.conj_ofReal, Complex.norm_conj]

/-! ### The framed link of an attaching link -/

variable {L : AttachingLink (EuclideanSpace ℝ (Fin 4))} (hL : ∀ x, L.cut x = 0 → ‖x‖ = 1)

/-- The solid tori as maps into the sphere. -/
def solid (i : Fin L.numTubes) (p : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨L.tube i p, mem_sphere_zero_iff_norm.2 (hL _ (L.isTubeFamily.apply_eq_zero i p))⟩

/-- The solid tori are smooth in the sphere. -/
theorem contMDiff_solid (i : Fin L.numTubes) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (solid hL i) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (L.isTubeFamily.contMDiff i) _

/-- The solid tori are immersed in the sphere. -/
theorem mfderiv_solid_injective (i : Fin L.numTubes) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (solid hL i) (t, w)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (L.tube i) (t, w) = _ :=
    mfderiv_comp (t, w)
      (g := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
      (contMDiff_coe_sphere.contMDiffAt.mdifferentiableAt one_ne_zero)
      ((contMDiff_solid hL i).mdifferentiableAt (by simp))
  have h2 := L.isTubeFamily.mfderiv_injective i t w hw
  rw [h] at h2
  exact Function.Injective.of_comp h2

/-- Distinct points of the solid tori have distinct images in the sphere. -/
theorem solid_injective {i j : Fin L.numTubes} {s t : ℝ} {w w' : ℂ} (hw : ‖w‖ ≤ 1)
    (hw' : ‖w'‖ ≤ 1) (h : solid hL i (s, w) = solid hL j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) :=
  L.isTubeFamily.injective i j s t w w' hw hw' (congrArg Subtype.val h)

/-- The parallels of the components as knots in the sphere. -/
def ring (i : Fin L.numTubes) (w : closedBall (0 : ℂ) 1) :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 where
  toFun _ t := solid hL i (t, w)
  contMDiff' _ := (contMDiff_solid hL i).comp (contMDiff_id.prodMk contMDiff_const)
  periodic' _ t := Subtype.ext (L.isTubeFamily.periodic i t w)
  mfderiv_ne_zero' _ t := Knot.Tube.mfderiv_comp_ne_zero (contMDiff_solid hL i) (hasDerivAt_id t)
    (hasDerivAt_const t (w : ℂ)) (Or.inl one_ne_zero)
    (mfderiv_solid_injective hL i t (mem_closedBall_zero_iff.1 w.2))
  injective' _ _ _ _ h := ⟨Subsingleton.elim _ _, (solid_injective hL
    (mem_closedBall_zero_iff.1 w.2) (mem_closedBall_zero_iff.1 w.2) h).2.2⟩

/-- The points of a parallel in the sphere are those of the parallel in four-space. -/
theorem mem_carrier_ring (i : Fin L.numTubes) (w : closedBall (0 : ℂ) 1)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ (ring hL i w).carrier ↔ (x : EuclideanSpace ℝ (Fin 4)) ∈ (L.parallel i w).carrier := by
  rw [Kirby.carrier_knot, Kirby.carrier_knot]
  exact exists_congr fun t => Subtype.ext_iff

/-- The attaching link as a link in the sphere. -/
def link : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) L.numTubes where
  toFun i t := solid hL i (t, 0)
  contMDiff' i := (contMDiff_solid hL i).comp (contMDiff_id.prodMk contMDiff_const)
  periodic' i t := Subtype.ext (L.isTubeFamily.periodic i t 0)
  mfderiv_ne_zero' i t := Knot.Tube.mfderiv_comp_ne_zero (contMDiff_solid hL i) (hasDerivAt_id t)
    (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_solid_injective hL i t (by simp))
  injective' i j s t h := by
    obtain ⟨h1, -, h2⟩ := solid_injective hL (by simp) (by simp) h
    exact ⟨h1, h2⟩

/-- The tube of the link that the solid tori give. -/
def tube : Knot.Tube (link hL) where
  toFun i p := solid hL i (p.1, shrink p.2)
  contMDiff' i := (contMDiff_solid hL i).comp
    (contMDiff_fst.prodMk (contDiff_shrink.contMDiff.comp contMDiff_snd))
  periodic' i t w := Subtype.ext (L.isTubeFamily.periodic i t (shrink w))
  mfderiv_injective' i := by
    rintro ⟨t, w⟩
    have h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (fun p => solid hL i (p.1, shrink p.2)) (t, w) =
        _ := mfderiv_comp (t, w) (g := solid hL i) (f := Prod.map id shrink)
      ((contMDiff_solid hL i).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap
        ((contDiff_shrink.differentiable (by simp)) w).mdifferentiableAt)
    rw [h]
    refine (mfderiv_solid_injective hL i t (norm_shrink_le w)).comp ?_
    rw [mfderiv_prodMap mdifferentiableAt_id
      ((contDiff_shrink.differentiable (by simp)) w).mdifferentiableAt, mfderiv_id,
      mfderiv_eq_fderiv]
    exact Function.Injective.prodMap Function.injective_id (fderiv_shrink_injective w)
  injective' i j s t w w' h := by
    obtain ⟨h1, h2, h3⟩ := solid_injective hL (norm_shrink_le w) (norm_shrink_le w') h
    exact ⟨h1, shrink_injective h2, h3⟩
  core' i t := by
    show solid hL i (t, shrink 0) = _
    rw [shrink_zero]
    rfl

/-- The attaching link as a framed link: the framing of a component is its linking number with a
parallel on its solid torus. -/
def framedLink : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) L.numTubes :=
  ⟨link hL, fun i => ((tube hL).corePair i).sphereLinkingNumber 0 1⟩

/-- The Kirby diagram of an attaching link whose level is the unit sphere: its framed link, without
dots. -/
def diagram : HandleCalculus.KirbyDiagram where
  numComponents := L.numTubes
  link := framedLink hL
  dotted := ∅
  framing_dotted _ h := h.elim
  exists_discs := ⟨fun _ _ => ⟨EuclideanSpace.single 0 1, by simp⟩, fun _ h => h.elim,
    fun _ h => h.elim⟩

/-- The linking number of a component with any parallel is its framing. -/
theorem sphereLinkingNumber_eq_framing {k : Fin L.numTubes}
    {P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2} {v : ℂ}
    (hv : ‖v‖ ^ 2 < 8 / 9) (hv0 : v ≠ 0) (h0 : ∀ t, P 0 t = solid hL k (t, 0))
    (h1 : ∀ t, P 1 t = solid hL k (t, v)) :
    P.sphereLinkingNumber 0 1 = (framedLink hL).framing k := by
  obtain ⟨w, rfl⟩ := exists_shrink_eq hv
  have hw : (0 : ℂ) ≠ w := fun h => hv0 (by rw [← h, shrink_zero])
  have hP : P = (tube hL).curvePair k k 0 w (Or.inr hw) := Knot.Link.ext fun a t => by
    fin_cases a
    · exact (h0 t).trans ((tube hL).core k t).symm
    · exact h1 t
  rw [hP]
  exact (tube hL).sphereLinkingNumber_curvePair_self k hw

/-! ### Framed links as attaching links -/

variable {n : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The tube of a link in the unit sphere gives solid tori in the level. -/
theorem isTubeFamily_tube (T : Knot.Tube K) :
    IsTubeFamily emptyLink.cut fun i p => (T i p : EuclideanSpace ℝ (Fin 4)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨fun i => contMDiff_coe_sphere.comp (T.contMDiff i),
    fun i t w => congrArg Subtype.val (T.periodic i t w), fun i p => ?_, fun i t w _ => ?_,
    fun i j s t w w' _ _ h => T.injective (Subtype.ext h)⟩
  · show ‖(T i p : EuclideanSpace ℝ (Fin 4))‖ ^ 2 - 1 = 0
    rw [norm_eq_of_mem_sphere (T i p)]
    norm_num
  · have h : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (fun p => (T i p : EuclideanSpace ℝ (Fin 4)))
        (t, w) = _ := mfderiv_comp (t, w)
      (g := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
      (contMDiff_coe_sphere.contMDiffAt.mdifferentiableAt one_ne_zero)
      ((T.contMDiff i).mdifferentiableAt (by simp))
    rw [h]
    exact (injective_mvfderiv_subtypeVal_sphere (T i (t, w))).comp (T.mfderiv_injective i (t, w))

/-- A link in the unit sphere with a tube as an attaching link, along which 2-handles can be
attached to the unit ball. -/
def ofTube (T : Knot.Tube K) : AttachingLink (EuclideanSpace ℝ (Fin 4)) :=
  emptyLink.withTubes (isTubeFamily_tube T)

/-- The level of this attaching link is the unit sphere. -/
theorem norm_eq_one_of_ofTube (T : Knot.Tube K) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : (ofTube T).cut x = 0) : ‖x‖ = 1 :=
  norm_eq_one hx

/-- The framed link of this attaching link is the given one, with the framings that the tube
gives. -/
theorem framedLink_ofTube (T : Knot.Tube K) :
    framedLink (fun _ => norm_eq_one_of_ofTube T) =
      ⟨K, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩ := by
  have hK : link (fun _ => norm_eq_one_of_ofTube T) = K :=
    Knot.Link.ext fun i t => Subtype.ext (congrArg Subtype.val (T.core i t))
  have hf : (framedLink fun _ => norm_eq_one_of_ofTube T).framing =
      fun i => (T.corePair i).sphereLinkingNumber 0 1 := funext fun i => by
    have h0 : (0 : ℂ) ≠ 2 / 3 := by norm_num
    rw [← T.sphereLinkingNumber_curvePair_self i h0]
    exact (sphereLinkingNumber_eq_framing (fun _ => norm_eq_one_of_ofTube T) (v := 2 / 3)
      (by norm_num) (by norm_num) (fun _ => rfl) fun _ => rfl).symm
  show Knot.IntFramedLink.mk (link fun _ => norm_eq_one_of_ofTube T)
    (framedLink fun _ => norm_eq_one_of_ofTube T).framing = _
  rw [hf]
  congr 1

end Published5.Cerf.Ball
