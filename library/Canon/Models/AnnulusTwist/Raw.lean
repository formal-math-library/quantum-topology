import Canon.Skein.Link.Framed
import Canon.Geometry.Manifold.Instances.TorusAnnulus
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

namespace AnnulusTwist

open Set unitInterval Topology
open scoped Manifold ContDiff

/-- The edge `e_{i+1}` of the triangle `T = Δ²`, from the vertex `v_i` to `v_{i+1}`: word for word
the marked-surface module's `triangleEdge`, declared again so that the models need not import that
module. -/
def rawTriangleEdge (i : Fin 3) : C(I, stdSimplex ℝ (Fin 3)) where
  toFun t := ⟨(1 - (t : ℝ)) • Pi.single i 1 + (t : ℝ) • Pi.single (i + 1) 1,
    convex_stdSimplex ℝ (Fin 3) (single_mem_stdSimplex ℝ i) (single_mem_stdSimplex ℝ (i + 1))
      (by linarith [t.2.2]) t.2.1 (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

/-- The carrier: the annulus `Circle × [-1, 1]`. -/
abbrev F : Type := Circle × Icc (-1 : ℝ) 1

/-- The model of the annulus: the circle's model times the interval's. -/
abbrev model := (𝓡 1).prod (𝓡∂ 1)

/-- The height clamped into `[-1, 1]` (the clamp is idle on every height that the formulas below
produce from points of the annulus). -/
def hgt (h : ℝ) : Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num) h

/-- The point of the annulus with angle `θ` and height `h`. -/
def pt (θ h : ℝ) : F := (Circle.exp θ, hgt h)

/-- The angle `θ = arg z` of a point `(z, h)`, in `(-π, π]`. -/
def ang (x : F) : ℝ := Complex.arg (x.1 : ℂ)

/-- The slope `c = 1/2` of the tent. -/
def c : ℝ := 1 / 2

/-- The tent `μ θ = c · max 0 (1/2 - |θ|)`, supported on `|θ| ≤ 1/2`. -/
def tent (θ : ℝ) : ℝ := c * max 0 (1 / 2 - |θ|)

/-- The increasing piecewise-linear map of `[-1, 1]` with `ρ(-1) = -1`, `ρ(-1/2) = -1/3`,
`ρ(1/2) = -1/6`, `ρ(1) = 1` (linear between these points and beyond them). -/
def rho (θ : ℝ) : ℝ :=
  if θ ≤ -1 / 2 then -1 + 4 / 3 * (θ + 1)
  else if θ ≤ 1 / 2 then -1 / 4 + θ / 6
  else -1 / 6 + 7 / 3 * (θ - 1 / 2)

/-- The displacement `δ = ρ - id` on `[-1, 1]`, zero outside. -/
def delta (θ : ℝ) : ℝ := if |θ| ≤ 1 then rho θ - θ else 0

/-- The ramp `b h = min 2 (max 0 (-4 h - 1))`: `2` for `h ≤ -3/4`, `0` for `h ≥ -1/4`, linear
between them, `1` at `-1/2`; with it `τ_1` is a Dehn twist in the collar `[-3/4, -1/4]`. -/
def bump (h : ℝ) : ℝ := min 2 (max 0 (-4 * h - 1))

/-- The vertical squeeze `V_s (θ, h) = (θ, h - s μ(θ) h⁺)`. -/
def V (s : ℝ) (x : F) : F := (x.1, hgt (x.2 - s * tent (ang x) * max (x.2 : ℝ) 0))

/-- The horizontal slide `U_s (z, h) = (z · exp (i s h⁺ δ(θ)), h)`. -/
def U (s : ℝ) (x : F) : F := (x.1 * Circle.exp (s * max (x.2 : ℝ) 0 * delta (ang x)), x.2)

/-- The inclusion of the annulus into the completed annulus, `g = V_1`. -/
def g : F → F := V 1

/-- The embedding `i = U_1`. -/
def iMap : F → F := U 1

/-- The isotopy `J (t, x) = V_{1-t} (U_t x)` from `g` to `i`. -/
def Jfun (t : ℝ) (x : F) : F := V (1 - t) (U t x)

/-- The square round the edge: `(s, t) ↦ (exp (i (2s - 1)), t)`, onto the window. -/
def Dfun (p : I × I) : F := pt (2 * p.1 - 1) p.2

/-- The edge of the annulus: the arc `|θ| ≤ 1/2` of the top circle, `t ↦ (exp (i (t - 1/2)), 1)`. -/
def aEdge (t : I) : F := pt (t - 1 / 2) 1

/-- The first edge of the completed annulus: `t ↦ (exp (i (-1/3 + t/6)), 1)`. -/
def aPrime (t : I) : F := pt (-1 / 3 + t / 6) 1

/-- The second edge of the completed annulus: `t ↦ (exp (i (1 + t)/6), 1)`. -/
def aSecond (t : I) : F := pt ((1 + t) / 6) 1

/-- The triangle glued on the edge, in barycentric coordinates `x = (x₀, x₁, x₂)`: with vertices
`V₀ = (1/2, 1)`, `V₁ = (-1/2, 1)`, apex `C = (0, 1 - c/2)` and `N = (0, 1)`, it is
`(x₀ - x₁) V₀ + 2 x₁ C + x₂ N` if `x₀ ≥ x₁` and `(x₁ - x₀) V₁ + 2 x₀ C + x₂ N` if `x₁ ≥ x₀`. -/
def tri (x : stdSimplex ℝ (Fin 3)) : F :=
  if x.1 1 ≤ x.1 0 then
    pt ((x.1 0 - x.1 1) * (1 / 2)) ((x.1 0 - x.1 1) + 2 * x.1 1 * (1 - c / 2) + x.1 2)
  else
    pt ((x.1 1 - x.1 0) * (-1 / 2)) ((x.1 1 - x.1 0) + 2 * x.1 0 * (1 - c / 2) + x.1 2)

/-- The twist in the collar below the window, `τ_s (z, h) = (z · exp (i π s b(h)), h)`. -/
def tau (s : ℝ) (x : F) : F := (x.1 * Circle.exp (Real.pi * s * bump x.2), x.2)

/-- The core loop at height `-1/2`, `z ↦ (z, -1/2)`. -/
def gam (z : Circle) : F := (z, hgt (-1 / 2))

/-- The isotopy from `g` to `i ∘ τ`: `J'' (t, x) = J (t, τ_t x)`. -/
def J2fun (t : ℝ) (x : F) : F := Jfun t (tau t x)

/-- The core loop, bundled as a continuous map. -/
def gamC : C(Circle, F) := ⟨gam, by unfold gam; fun_prop⟩

def owed_continuous_U : Prop := Continuous fun p : I × F => U p.1 p.2

def owed_continuous_V : Prop := Continuous fun p : I × F => V p.1 p.2

def owed_injective_U : Prop := ∀ s : I, Function.Injective (U s)

def owed_injective_V : Prop := ∀ s : I, Function.Injective (V s)

def owed_stationary : Prop := ∀ x, x ∉ range Dfun → ∀ t ∈ Icc (0 : ℝ) 1, Jfun t x = g x

def owed_D : Prop :=
  Continuous Dfun ∧ Function.Injective Dfun ∧ range aEdge ⊆ interior (range Dfun)

def owed_tri : Prop := Continuous tri ∧ Function.Injective tri

def owed_cover : Prop := range g ∪ range tri = univ

def owed_meet : Prop :=
  ∀ x y, g x = tri y ↔ ∃ t : I, x = aEdge (σ t) ∧ y = rawTriangleEdge 0 t

def owed_boundary : Prop :=
  ∀ t, aEdge t ∈ model.boundary F ∧ aPrime t ∈ model.boundary F ∧ aSecond t ∈ model.boundary F

def owed_tau : Prop :=
  (Continuous fun p : I × F => tau p.1 p.2) ∧ ∀ s : I, Function.Bijective (tau s)

def owed_essential : Prop := ¬ gamC.Nullhomotopic

def owed_orientation : Prop :=
  ∃ o : ManifoldOrientation (model.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1),
    (SkeinCube.orientedCharts o).Nonempty

def owed_L1 : Prop :=
  ∀ (o : ManifoldOrientation (model.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)) (K : C(I × F, F)),
    (∀ s, IsEmbedding (K.curry s)) → K.curry 0 = ContinuousMap.id F →
    ∀ β ∈ SkeinCube.orientedCharts o,
      ((K.curry 1).prodMap (ContinuousMap.id _)).comp β ∈ isotopicBalls (F × Icc (-1 : ℝ) 1) β

/-- A tame ball moved by an isotopy through embeddings that starts at the identity stays joined,
through tame balls, to where it started. -/
theorem prodMap_comp_mem_isotopicBalls {X : Type*} [TopologicalSpace X] (K : C(I × X, X))
    (hK : ∀ s, IsEmbedding (K.curry s)) (hK0 : K.curry 0 = ContinuousMap.id X)
    {β : C(SkeinCube, X × Icc (-1 : ℝ) 1)} (hβ : IsTameBall (X × Icc (-1 : ℝ) 1) β) :
    ((K.curry 1).prodMap (ContinuousMap.id _)).comp β ∈ isotopicBalls (X × Icc (-1 : ℝ) 1) β := by
  obtain ⟨T, hT, rfl⟩ := hβ
  refine ⟨⟨fun q => (K (q.1, (T (SkeinCube.halfBall q.2)).1), (T (SkeinCube.halfBall q.2)).2),
    by fun_prop⟩, fun t => ⟨((K.curry t).prodMap (ContinuousMap.id _)).comp T,
      ((hK t).prodMap IsEmbedding.id).comp hT, rfl⟩, fun x => ?_, fun x => rfl⟩
  have h0 : ∀ y, K (0, y) = y := fun y => congrArg (fun f : C(X, X) => f y) hK0
  simp [h0]

/-- (L1) for the annulus, from the general lemma. -/
theorem owed_L1_holds : owed_L1 := fun o _K hK hK0 _β hβ =>
  prodMap_comp_mem_isotopicBalls _K hK hK0 (SkeinCube.isTameBall_of_mem_orientedCharts o hβ)

/-- The clamp is idle on `[-1, 1]`. -/
theorem coe_hgt {h : ℝ} (h1 : -1 ≤ h) (h2 : h ≤ 1) : (hgt h : ℝ) = h := by
  simp [hgt, projIcc_of_mem _ ⟨h1, h2⟩]

/-- The clamp of the height of a point is the point's height. -/
theorem hgt_coe (y : Icc (-1 : ℝ) 1) : hgt y = y := by
  simp [hgt]

/-- The angle of `pt θ h` is `θ` for `θ ∈ (-π, π]`. -/
theorem ang_pt {θ h : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) : ang (pt θ h) = θ := by
  simp only [ang, pt, Circle.coe_exp, Complex.arg_exp_mul_I]
  rw [toIocMod_eq_self]
  constructor <;> linarith

/-- Two points given by equal coordinates are equal. -/
theorem pt_congr {θ θ' h h' : ℝ} (hθ : θ = θ') (hh : h = h') : pt θ h = pt θ' h' := by
  rw [hθ, hh]

/-- The slide `U_0` is the identity. -/
theorem U_zero (x : F) : U 0 x = x := by
  simp [U]

/-- The squeeze `V_0` is the identity. -/
theorem V_zero (x : F) : V 0 x = x := by
  simp [V, hgt_coe]

/-- The twist `τ_0` is the identity. -/
theorem tau_zero (x : F) : tau 0 x = x := by
  simp [tau]

/-- The coordinates of the side `e₁` of the triangle. -/
theorem triangleEdge_zero_coord (t : I) : (rawTriangleEdge 0 t).1 0 = 1 - t ∧
    (rawTriangleEdge 0 t).1 1 = t ∧ (rawTriangleEdge 0 t).1 2 = 0 := by
  simp [rawTriangleEdge]

/-- The coordinates of the side `e₂` of the triangle. -/
theorem triangleEdge_one_coord (t : I) : (rawTriangleEdge 1 t).1 0 = 0 ∧
    (rawTriangleEdge 1 t).1 1 = 1 - t ∧ (rawTriangleEdge 1 t).1 2 = t := by
  simp [rawTriangleEdge]

/-- The coordinates of the side `e₃` of the triangle. -/
theorem triangleEdge_two_coord (t : I) : (rawTriangleEdge 2 t).1 0 = t ∧
    (rawTriangleEdge 2 t).1 1 = 0 ∧ (rawTriangleEdge 2 t).1 2 = 1 - t := by
  simp [rawTriangleEdge]

/-- `ρ` takes the four values and is strictly increasing on `[-1, 1]`. -/
theorem pin_rho : rho (-1) = -1 ∧ rho (-1 / 2) = -1 / 3 ∧ rho (1 / 2) = -1 / 6 ∧ rho 1 = 1 ∧
    StrictMonoOn rho (Icc (-1) 1) := by
  refine ⟨by norm_num [rho], by norm_num [rho], by norm_num [rho], by norm_num [rho], ?_⟩
  intro a _ b _ hab
  unfold rho
  split_ifs <;> linarith

/-- The squeezed edge is glued to the side `e₁` of the triangle: `g (a (1 - t)) = T (e₁ t)`. -/
theorem pin_edge_glue : ∀ t : I, g (aEdge (σ t)) = tri (rawTriangleEdge 0 t) := by
  intro t
  have ht0 := t.2.1
  have ht1 := t.2.2
  obtain ⟨e0, e1, e2⟩ := triangleEdge_zero_coord t
  have hs : ((σ t : I) : ℝ) = 1 - t := rfl
  have hang : ang (aEdge (σ t)) = 1 - t - 1 / 2 := by
    rw [aEdge, hs, ang_pt] <;> linarith [Real.pi_gt_three]
  have h1 : ((aEdge (σ t)).2 : ℝ) = 1 := coe_hgt (by norm_num) le_rfl
  simp only [g, V, tri, e0, e1, e2, hang, h1]
  rw [max_eq_left zero_le_one]
  split_ifs with hc
  · refine pt_congr (by simp; ring) ?_
    rw [tent, c, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · refine pt_congr (by simp; ring) ?_
    rw [tent, c, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring

/-- `i` sends the edge onto `a'`: `i (a t) = a' t`. -/
theorem pin_i_edge : ∀ t : I, iMap (aEdge t) = aPrime t := by
  intro t
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hang : ang (aEdge t) = t - 1 / 2 := by
    rw [aEdge, ang_pt] <;> linarith [Real.pi_gt_three]
  have h1 : ((aEdge t).2 : ℝ) = 1 := coe_hgt (by norm_num) le_rfl
  have hd : delta (t - 1 / 2) = -1 / 3 + t / 6 - (t - 1 / 2) := by
    rw [delta, if_pos (abs_le.2 ⟨by linarith, by linarith⟩), rho]
    split_ifs <;> linarith
  simp only [iMap, U, hang, h1, hd]
  refine Prod.ext ?_ rfl
  simp only [aEdge, aPrime, pt, ← Circle.exp_add]
  congr 1
  rw [max_eq_left zero_le_one]
  ring

/-- `a'` is the middle third of the side `e₂` of the triangle, as the field `edge_edgeEquiv`
spells it. -/
theorem pin_aPrime : ∀ t : I, aPrime t = tri (rawTriangleEdge 1
    ⟨(1 + t) / 3, by linarith [t.2.1], by linarith [t.2.2]⟩) := by
  intro t
  have ht0 := t.2.1
  have ht1 := t.2.2
  obtain ⟨e0, e1, e2⟩ := triangleEdge_one_coord
    ⟨(1 + t) / 3, by linarith [t.2.1], by linarith [t.2.2]⟩
  simp only [tri, e0, e1, e2]
  rw [if_neg (by linarith)]
  exact pt_congr (by ring) (by ring)

/-- `a''` is the middle third of the side `e₃` of the triangle, as the field `edge_edgeEquiv`
spells it. -/
theorem pin_aSecond : ∀ t : I, aSecond t = tri (rawTriangleEdge 2
    ⟨(1 + t) / 3, by linarith [t.2.1], by linarith [t.2.2]⟩) := by
  intro t
  have ht0 := t.2.1
  have ht1 := t.2.2
  obtain ⟨e0, e1, e2⟩ := triangleEdge_two_coord
    ⟨(1 + t) / 3, by linarith [t.2.1], by linarith [t.2.2]⟩
  simp only [tri, e0, e1, e2]
  rw [if_pos (by linarith)]
  exact pt_congr (by ring) (by ring)

/-- The twist moves every point of the core loop, and off the square. -/
theorem pin_tau_gam : ∀ z, tau 1 (gam z) ≠ gam z ∧ tau 1 (gam z) ∉ range Dfun := by
  intro z
  have hh : ((hgt (-1 / 2) : Icc (-1 : ℝ) 1) : ℝ) = -1 / 2 := coe_hgt (by norm_num) (by norm_num)
  have hb : bump (hgt (-1 / 2)) = 1 := by
    rw [bump, hh]; norm_num
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := congrArg (fun x : F => ((x.1 : Circle) : ℂ)) h
    simp only [tau, gam, hb, mul_one, Circle.coe_mul, Circle.coe_exp] at h1
    rw [Complex.exp_pi_mul_I] at h1
    have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
    apply hz
    linear_combination -h1 / 2
  · rintro ⟨p, hp⟩
    have h2 := congrArg (fun x : F => (x.2 : ℝ)) hp
    simp only [Dfun, pt, tau, gam, hh] at h2
    rw [coe_hgt (by linarith [p.2.2.1]) (by linarith [p.2.2.2])] at h2
    linarith [p.2.2.1]

def Jcont (hU : owed_continuous_U) (hV : owed_continuous_V) : C(I × F, F) :=
  ⟨fun p => Jfun p.1 p.2, hV.comp ((continuous_symm.comp continuous_fst).prodMk hU)⟩

end AnnulusTwist
