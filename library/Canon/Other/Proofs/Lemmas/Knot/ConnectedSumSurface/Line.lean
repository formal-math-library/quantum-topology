import Canon.Other.Proofs.Lemmas.Manifold.Torus.Lift
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.TwoSidedLift
import Canon.Other.Proofs.Manifold.SolidTorus
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Paths in a surface whose boundary is a family of parallel lines

Let a two-sided surface meet a torus in the boundary of a space in the images of the lines
`v = β u + k (2π / N)` of the covering plane, with the product neighbourhood vertical there. If
the surface is injective on fundamental groups and boundary injective, then a path of it that is
homotopic in the space to the image of a path of the plane ends on the line where it starts, and
is homotopic in the surface to the segment of that line.

## Main results

* `Canon.ConnectedSumSurface.LineSurface.exists_homotopic_line`
* `Canon.ConnectedSumSurface.LineSurface.isLineInjective`
* `Canon.ConnectedSumSurface.LineSurface.snd_eq_of_homotopic`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval
open Canon.TorusExamples (expPair expPair_add continuous_expPair eq_of_expPair_eq)

namespace Canon.ConnectedSumSurface

variable (X : Type) [TopologicalSpace X]

/-- A two-sided surface whose trace on a torus is a family of parallel lines. -/
structure LineSurface where
  /-- The torus. -/
  torus : C(Torus, X)
  isEmbedding_torus : IsEmbedding torus
  /-- The surface. -/
  carrier : Set X
  isCompact_carrier : IsCompact carrier
  /-- The product neighbourhood. -/
  width : carrier × Ioo (-1 : ℝ) 1 → X
  isOpenEmbedding_width : IsOpenEmbedding width
  width_zero : ∀ x : carrier, width (x, ⟨0, by simp⟩) = x
  /-- The height of the base line. -/
  shape : C(ℝ, ℝ)
  /-- The slope. -/
  slope : ℝ
  shape_add : ∀ u, shape (u + 2 * π) = shape u + 2 * π * slope
  /-- The number of lines in one turn of the meridian. -/
  num : ℕ
  num_pos : 0 < num
  mem_iff : ∀ w : ℝ × ℝ, torus (expPair w) ∈ carrier ↔
    ∃ k : ℤ, w.2 = shape w.1 + k * (2 * π / num)
  /-- The speed of the product neighbourhood on the torus. -/
  speed : Torus → ℝ
  continuousOn_speed : ContinuousOn speed (torus ⁻¹' carrier)
  speed_ne_zero : ∀ z ∈ torus ⁻¹' carrier, speed z ≠ 0
  /-- How far the product neighbourhood is vertical on the torus. -/
  reach : ℝ
  reach_pos : 0 < reach
  width_torus : ∀ z (hz : torus z ∈ carrier) (t : Ioo (-1 : ℝ) 1), |(t : ℝ)| < reach →
    width (⟨torus z, hz⟩, t) = torus (z.1, z.2 * Circle.exp (speed z * t))

namespace LineSurface

variable {X} (P : LineSurface X)

/-- The covering plane, mapped to the space. -/
def plane : C(ℝ × ℝ, X) := P.torus.comp ⟨expPair, continuous_expPair⟩

/-- The line with the index `k`, as a curve in the plane. -/
def linePoint (k : ℤ) : C(ℝ, ℝ × ℝ) :=
  ⟨fun u => (u, P.shape u + k * (2 * π / P.num)), by fun_prop⟩

theorem plane_linePoint_mem (k : ℤ) (u : ℝ) : P.plane (P.linePoint k u) ∈ P.carrier :=
  (P.mem_iff _).2 ⟨k, rfl⟩

/-- The line with the index `k`, as a curve in the surface. -/
def line (k : ℤ) : C(ℝ, P.carrier) :=
  ⟨fun u => ⟨P.plane (P.linePoint k u), P.plane_linePoint_mem k u⟩, by fun_prop⟩

/-- The height over the base line, in units of the gap between two lines. -/
def level (w : ℝ × ℝ) : ℝ := (w.2 - P.shape w.1) / (2 * π / P.num)

theorem continuous_level : Continuous P.level := by
  unfold level
  fun_prop

theorem gap_pos : 0 < 2 * π / P.num := div_pos Real.two_pi_pos (Nat.cast_pos.2 P.num_pos)

theorem mem_iff_level (w : ℝ × ℝ) : P.plane w ∈ P.carrier ↔ ∃ k : ℤ, P.level w = k := by
  refine (P.mem_iff w).trans (exists_congr fun k => ?_)
  rw [level, div_eq_iff P.gap_pos.ne', sub_eq_iff_eq_add']

theorem level_linePoint (k : ℤ) (u : ℝ) : P.level (P.linePoint k u) = k := by
  simp [level, linePoint, P.gap_pos.ne']

theorem eq_linePoint {k : ℤ} {w : ℝ × ℝ} (h : P.level w = k) : P.linePoint k w.1 = w := by
  rw [level, div_eq_iff P.gap_pos.ne', sub_eq_iff_eq_add'] at h
  exact Prod.ext rfl h.symm

theorem shape_add_int (u : ℝ) (a : ℤ) :
    P.shape (u + a * (2 * π)) = P.shape u + a * (2 * π * P.slope) := by
  have h : Function.Periodic (fun x => P.shape x - P.slope * x) (2 * π) := fun x => by
    show P.shape (x + 2 * π) - P.slope * (x + 2 * π) = P.shape x - P.slope * x
    rw [P.shape_add]
    ring
  have := h.int_mul a u
  linarith

/-- The plane path whose first coordinate and whose level change at constant speed. -/
def bendPoint (u₀ du : ℝ) (k n : ℤ) : C(ℝ, ℝ × ℝ) :=
  ⟨fun s => (u₀ + s * du, P.shape (u₀ + s * du) + (k + s * n) * (2 * π / P.num)), by fun_prop⟩

theorem level_bendPoint (u₀ du : ℝ) (k n : ℤ) (s : ℝ) :
    P.level (P.bendPoint u₀ du k n s) = k + s * n := by
  simp [level, bendPoint, P.gap_pos.ne']

/-- The bent path, in the space. -/
def bendPath (u₀ u₁ : ℝ) (k k' : ℤ) :
    Path (P.line k u₀ : X) (P.line k' u₁) where
  toFun t := P.plane (P.bendPoint u₀ (u₁ - u₀) k (k' - k) t)
  continuous_toFun := by fun_prop
  source' := by simp [line, bendPoint, linePoint]
  target' := by
    simp only [line, bendPoint, linePoint, ContinuousMap.coe_mk, Set.Icc.coe_one, one_mul,
      Int.cast_sub, add_sub_cancel]

/-- A path of the line followed by a null loop is homotopic to any path of the line with the same
ends. -/
theorem homotopic_append_null {Y : Type*} [TopologicalSpace Y] (f : C(ℝ, Y)) {u v w : ℝ}
    (e : f w = f v) (δ : Path u v) (ν : Path v w) (ρ : Path u w)
    (h : ((ν.map f.continuous).cast rfl e.symm).Homotopic (Path.refl _)) :
    ((δ.map f.continuous).cast rfl e).Homotopic (ρ.map f.continuous) := by
  have key : ∀ (y : Y) (e : y = f v) (S : Path (f v) y),
      (S.cast rfl e.symm).Homotopic (Path.refl _) →
      ((δ.map f.continuous).cast rfl e).Homotopic ((δ.map f.continuous).trans S) := by
    rintro y rfl S hS
    exact Path.Homotopic.trans (⟨(Path.Homotopy.transRefl (δ.map f.continuous)).symm⟩ :
      (δ.map f.continuous).Homotopic _) ((Path.Homotopic.refl _).hcomp hS.symm)
  refine (key _ e _ h).trans ?_
  rw [← Path.map_trans]
  exact (SimplyConnectedSpace.paths_homotopic _ ρ).map f

/-- The segment of a line, in the surface. -/
def linePath (k : ℤ) (u u' : ℝ) : Path (P.line k u) (P.line k u') :=
  (PathConnectedSpace.somePath u u').map (P.line k).continuous

/-- The surface is boundary injective at the torus. -/
def IsBoundaryInjective : Prop :=
  ∀ ⦃a b : P.carrier⦄ (α : Path a b) (β : Path (a : X) b), (∀ t, β t ∈ range P.torus) →
    (α.map continuous_subtype_val).Homotopic β →
    ∃ δ : Path a b, (∀ t, (δ t : X) ∈ range P.torus) ∧ α.Homotopic δ

/-- A path in the surface that is homotopic in the space to the image of a path of the plane is
homotopic in the surface to the segment of one line between the first coordinates of its ends. -/
def IsLineInjective : Prop :=
  ∀ ⦃a b : P.carrier⦄ (α : Path a b) (L : C(I, ℝ × ℝ)) (hL0 : P.plane (L 0) = a)
    (hL1 : P.plane (L 1) = b),
    (α.map continuous_subtype_val).Homotopic ⟨P.plane.comp L, hL0, hL1⟩ →
      ∃ k : ℤ, P.level (L 0) = k ∧
        ∃ (e₀ : P.line k (L 0).1 = a) (e₁ : P.line k (L 1).1 = b),
          α.Homotopic ((P.linePath k (L 0).1 (L 1).1).cast e₀.symm e₁.symm)

/-- A path of the torus lifts to the plane from any point over its start. -/
theorem exists_plane_lift (β : C(I, X)) (hβ : ∀ t, β t ∈ range P.torus) {w : ℝ × ℝ}
    (hw : P.plane w = β 0) : ∃ L : C(I, ℝ × ℝ), L 0 = w ∧ ∀ t, P.plane (L t) = β t := by
  choose z hz using hβ
  have hzc : Continuous z := P.isEmbedding_torus.isInducing.continuous_iff.2 (by
    simpa [Function.comp_def, hz] using β.continuous)
  have hz0 : z 0 = expPair w := P.isEmbedding_torus.injective (by rw [hz, ← hw]; rfl)
  obtain ⟨L₁, h1, h10⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (z t).1, hzc.fst⟩ w.1 (congrArg Prod.fst hz0)
  obtain ⟨L₂, h2, h20⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (z t).2, hzc.snd⟩ w.2 (congrArg Prod.snd hz0)
  refine ⟨⟨fun t => (L₁ t, L₂ t), by fun_prop⟩, Prod.ext h10 h20, fun t => ?_⟩
  refine (congrArg P.torus ?_).trans (hz t)
  exact Prod.ext (congrFun h1 t) (congrFun h2 t)

/-- A path in the surface and the torus follows one line. -/
theorem exists_line_lift (k : ℤ) (u : ℝ) {b : P.carrier} (δ : Path (P.line k u) b)
    (hδ : ∀ t, (δ t : X) ∈ range P.torus) :
    ∃ L : C(I, ℝ), L 0 = u ∧ ∀ t, P.line k (L t) = δ t := by
  obtain ⟨L, hL0, hL⟩ := P.exists_plane_lift ⟨fun t => (δ t : X), δ.continuous.subtype_val⟩ hδ
    (w := P.linePoint k u) (congrArg Subtype.val δ.source.symm)
  have hint : ∀ t, ∃ j : ℤ, P.level (L t) = j := fun t => by
    rw [← P.mem_iff_level, hL]
    exact (δ t).2
  have hk : ∀ t, P.level (L t) = k := fun t => by
    refine ((isPreconnected_univ (α := I)).constant_of_mapsTo
      (T := range ((↑) : ℤ → ℝ)) Int.isClosedEmbedding_coe_real.isDiscrete_range
      (f := fun t => P.level (L t)) (P.continuous_level.comp L.continuous).continuousOn
      (fun t _ => (hint t).imp fun _ e => e.symm) (mem_univ t) (mem_univ 0)).trans ?_
    rw [hL0]
    exact P.level_linePoint k u
  refine ⟨⟨fun t => (L t).1, by fun_prop⟩, by simp [hL0, linePoint], fun t => Subtype.ext ?_⟩
  show P.plane (P.linePoint k (L t).1) = _
  rw [P.eq_linePoint (hk t)]
  exact hL t

/-- Two homotopic paths of the torus turn the same number of times in a coordinate that extends
to the space. -/
theorem snd_eq_of_homotopic
    (f : C(X, Circle)) (hf : ∀ z, f (P.torus z) = z.2) {a b : X} (γ γ' : Path a b)
    (L L' : C(I, ℝ × ℝ)) (h0 : L 0 = L' 0) (hL : ∀ t, P.plane (L t) = γ t)
    (hL' : ∀ t, P.plane (L' t) = γ' t) (h : γ.Homotopic γ') : (L 1).2 = (L' 1).2 := by
  have key : ∀ (δ : Path a b) (K : C(I, ℝ × ℝ)), (∀ t, P.plane (K t) = δ t) → ∀ t,
      Circle.exp (K t).2 = f (δ t) := fun δ K hK t => by
    rw [← hK]
    exact (hf (expPair (K t))).symm
  have hmap := h.map f
  have h1 := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel
    (γ₀ := (γ.map f.continuous).toContinuousMap) (γ₁ := (γ'.map f.continuous).toContinuousMap)
    hmap (L 0).2 (key γ L hL 0).symm (by
      rw [h0]
      exact (key γ' L' hL' 0).symm)
  let A : C(I, ℝ) := ⟨fun t => (L t).2, by fun_prop⟩
  let A' : C(I, ℝ) := ⟨fun t => (L' t).2, by fun_prop⟩
  have hA : ∀ t, Circle.exp (A t) = (γ.map f.continuous).toContinuousMap t := key γ L hL
  have hA' : ∀ t, Circle.exp (A' t) = (γ'.map f.continuous).toContinuousMap t := key γ' L' hL'
  have hA0 : A 0 = (L 0).2 := rfl
  have hA'0 : A' 0 = (L 0).2 := by simp [A', h0]
  exact (congrArg (fun g : C(I, ℝ) => g 1)
      ((Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext hA, hA0⟩)).trans
    (h1.trans (congrArg (fun g : C(I, ℝ) => g 1)
      ((Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext hA', hA'0⟩)).symm)

/-- Along a line the speed has one sign. -/
theorem speed_pos_iff (k : ℤ) (u u' : ℝ) :
    0 < P.speed (expPair (P.linePoint k u)) ↔ 0 < P.speed (expPair (P.linePoint k u')) :=
  TwoSidedLift.pos_iff_of_isPreconnected
    (f := fun u => P.speed (expPair (P.linePoint k u)))
    (P.continuousOn_speed.comp_continuous (continuous_expPair.comp (P.linePoint k).continuous)
      (P.plane_linePoint_mem k))
    isPreconnected_univ (fun u _ => P.speed_ne_zero _ (P.plane_linePoint_mem k u))
    (mem_univ u) (mem_univ u')

section Covering

variable {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [T2Space X] [LocallyPathConnectedSpace P.carrier] {p : E → X} (hp : IsCoveringMap p)
  (hsurj : Function.Surjective p) (hb : P.IsBoundaryInjective)

include hp hb in
/-- A bent segment whose lift closes stays on one line. -/
theorem eq_of_closed (Λ : C(ℝ × ℝ, E)) (hΛ : ∀ w, p (Λ w) = P.plane w) {u₀ u₁ : ℝ} {k k' : ℤ}
    (hcl : Λ (P.linePoint k' u₁) = Λ (P.linePoint k u₀)) (hlt : k ≤ k') : k = k' := by
  by_contra hne
  obtain ⟨n, hn, hkn⟩ : ∃ n : ℕ, 0 < n ∧ k' - k = n :=
    ⟨(k' - k).toNat, by omega, by omega⟩
  set du := u₁ - u₀
  set pt := P.bendPoint u₀ du k (k' - k)
  let g : C(ℝ, X) := P.plane.comp pt
  let L : C(ℝ, E) := Λ.comp pt
  have hpL : ∀ s, p (L s) = g s := fun s => hΛ _
  have hpt0 : pt 0 = P.linePoint k u₀ := by simp [pt, bendPoint, linePoint]
  have hpt1 : pt 1 = P.linePoint k' u₁ := by
    simp [pt, bendPoint, linePoint, du]
  have hd : expPair (pt 1) = expPair (pt 0) := P.isEmbedding_torus.injective (by
    show P.plane _ = P.plane _
    rw [hpt0, hpt1, ← hΛ, ← hΛ, hcl])
  obtain ⟨a, ha⟩ : ∃ a : ℤ, du = a * (2 * π) := by
    obtain ⟨a, ha⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hd)
    refine ⟨a, ?_⟩
    simp [pt, bendPoint] at ha
    exact ha
  have hgper : ∀ s, g (s + 1) = g s := by
    intro s
    have hpt : pt (s + 1) = pt s + (pt 1 - pt 0) := by
      refine Prod.ext ?_ ?_
      · simp [pt, bendPoint]; ring
      · simp only [pt, bendPoint, ContinuousMap.coe_mk, Prod.snd_add, Prod.snd_sub, one_mul,
          zero_mul, add_zero, add_mul, ← add_assoc]
        rw [ha, P.shape_add_int, P.shape_add_int]
        ring
    show P.torus (expPair (pt (s + 1))) = P.torus (expPair (pt s))
    rw [hpt, expPair_add, show expPair (pt 1 - pt 0) = 1 from mul_eq_right.1
      (show expPair (pt 1 - pt 0) * expPair (pt 0) = expPair (pt 0) by
        rw [← expPair_add, sub_add_cancel, hd]), mul_one]
  have hLper : ∀ s, L (s + 1) = L s := congrFun (hp.eq_of_comp_eq
    (g₁ := fun s => L (s + 1)) (g₂ := fun s => L s) (by fun_prop) (map_continuous L)
    (funext fun s => by simp [hpL, hgper]) 0 (by
      show Λ (pt (0 + 1)) = Λ (pt 0)
      rw [zero_add, hpt1, hpt0, hcl]))
  -- the walls of the surface, and their side functions
  have hC := P.isCompact_carrier
  have hc := P.isOpenEmbedding_width
  have hc0 := P.width_zero
  let x : ℕ → E := fun i => L (i / n)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlev : ∀ s, P.level (pt s) = k + s * n := fun s => by
    rw [P.level_bendPoint, hkn]
    norm_num
  have hxC : ∀ i, p (x i) ∈ P.carrier := fun i => by
    rw [hpL]
    exact (P.mem_iff_level _).2 ⟨k + i, by rw [hlev]; push_cast; field_simp⟩
  have hoff : ∀ i : ℕ, ∀ s : ℝ, (i : ℝ) / n < s → s < (i + 1 : ℝ) / n → p (L s) ∉ P.carrier := by
    intro i s h1 h2 hs
    rw [hpL] at hs
    obtain ⟨j, hj⟩ := (P.mem_iff_level _).1 hs
    rw [hlev] at hj
    rw [div_lt_iff₀ hnR] at h1
    rw [lt_div_iff₀ hnR] at h2
    have h3 : (k + i : ℤ) < j := by exact_mod_cast (by push_cast; linarith : ((k + i : ℤ) : ℝ) < j)
    have h4 : j < k + i + 1 := by
      exact_mod_cast (by push_cast; linarith : (j : ℝ) < ((k + i + 1 : ℤ) : ℝ))
    omega
  let W : ℕ → Set E := fun i => connectedComponentIn (p ⁻¹' P.carrier) (x i)
  have hside : ∀ S : Set E, ∃ f : C(E, ℝ), ∀ y, p y ∈ P.carrier →
      S = connectedComponentIn (p ⁻¹' P.carrier) y →
      TwoSidedLift.IsSide (C := P.carrier) P.width p y f := by
    intro S
    by_cases hS : ∃ y, p y ∈ P.carrier ∧ S = connectedComponentIn (p ⁻¹' P.carrier) y
    · obtain ⟨y, hy, rfl⟩ := hS
      obtain ⟨f, h1, h2⟩ := TwoSidedLift.exists_sideFun hC hc hc0 hp hy
      exact ⟨f, fun _ _ he => ⟨fun z => he ▸ h1 z, he ▸ h2⟩⟩
    · exact ⟨0, fun y hy he => absurd ⟨y, hy, he⟩ hS⟩
  choose f hf using hside
  let ν : ℕ → Prop := fun i => 0 < P.speed (expPair (pt (i / n)))
  let mid : ℕ → ℝ := fun i => ((i : ℝ) + 1 / 2) / n
  -- the sign of the height next to a junction
  have hheight : ∀ i : ℕ, ∀ᶠ s in 𝓝 ((i : ℝ) / n),
      ((i : ℝ) / n < s → (0 < TwoSidedLift.height P.width (p (L s)) ↔ ν i)) ∧
      (s < (i : ℝ) / n → (0 < TwoSidedLift.height P.width (p (L s)) ↔ ¬ ν i)) := by
    intro i
    set s₀ := (i : ℝ) / n
    obtain ⟨K, hK⟩ : ∃ K : ℤ, P.level (pt s₀) = K :=
      (P.mem_iff_level _).1 ((hpL s₀) ▸ hxC i :)
    have hKi : (K : ℝ) = k + s₀ * n := hK.symm.trans (hlev s₀)
    let z : ℝ → Torus := fun s => expPair (P.linePoint K (pt s).1)
    let sp : ℝ → ℝ := fun s => P.speed (z s)
    have hz : ∀ s, P.torus (z s) ∈ P.carrier := fun s => P.plane_linePoint_mem K _
    have hspc : Continuous sp :=
      P.continuousOn_speed.comp_continuous (continuous_expPair.comp
        ((P.linePoint K).continuous.comp (by fun_prop))) hz
    have hsp : ∀ s, sp s ≠ 0 := fun s => P.speed_ne_zero _ (hz s)
    let t : ℝ → ℝ := fun s => (s - s₀) * n * (2 * π / P.num) / sp s
    have htc : Continuous t :=
      (by fun_prop : Continuous fun s => (s - s₀) * n * (2 * π / P.num)).div hspc hsp
    have ht0 : t s₀ = 0 := by simp [t]
    have hnear : ∀ᶠ s in 𝓝 s₀, ∃ h : t s ∈ Ioo (-1 : ℝ) 1,
        P.width (⟨P.torus (z s), hz s⟩, ⟨t s, h⟩) = g s := by
      filter_upwards [(htc.tendsto' s₀ 0 ht0).eventually
        (Metric.ball_mem_nhds (0 : ℝ) (lt_min one_pos P.reach_pos))] with s hs
      rw [Real.dist_eq, sub_zero, lt_min_iff] at hs
      refine ⟨abs_lt.1 hs.1, ?_⟩
      rw [P.width_torus (z s) (hz s) ⟨t s, abs_lt.1 hs.1⟩ hs.2]
      show P.torus _ = P.torus (expPair (pt s))
      congr 1
      refine Prod.ext rfl ?_
      show Circle.exp _ * Circle.exp (sp s * t s) = Circle.exp (pt s).2
      rw [← Circle.exp_add]
      congr 1
      have hlv := hlev s
      rw [level, div_eq_iff P.gap_pos.ne'] at hlv
      simp only [t, linePoint, ContinuousMap.coe_mk]
      rw [mul_div_cancel₀ _ (hsp s)]
      linear_combination -hlv + (2 * π / P.num) * hKi
    filter_upwards [hnear] with s ⟨h, hs⟩
    have hh : TwoSidedLift.height P.width (p (L s)) = t s := by
      rw [hpL, ← hs, TwoSidedLift.height_apply hc.injective]
    have hν : 0 < sp s ↔ ν i := by
      refine (P.speed_pos_iff K _ (pt s₀).1).trans ?_
      simp only [ν]
      rw [P.eq_linePoint hK]
    have hpos : 0 < 2 * π / (P.num : ℝ) := P.gap_pos
    rw [hh]
    refine ⟨fun hlt => ?_, fun hlt => ?_⟩
    · rw [← hν, div_pos_iff]
      have : 0 < (s - s₀) * n * (2 * π / P.num) := by
        have := sub_pos.2 hlt
        positivity
      exact ⟨fun h => h.elim And.right fun h => absurd h.1 this.not_gt, fun h => Or.inl ⟨this, h⟩⟩
    · rw [← hν, div_pos_iff]
      have : (s - s₀) * n * (2 * π / P.num) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 hlt) hnR) hpos
      exact ⟨fun h h' => h.elim (fun h => absurd h.1 this.not_gt) fun h => h.2.not_gt h',
        fun h => Or.inr ⟨this, lt_of_le_of_ne (not_lt.1 h) (hsp s)⟩⟩
  -- a piece is on one side of every wall
  have hpiece : ∀ y, p y ∈ P.carrier → ∀ i : ℕ, ∀ s,
      ((i : ℝ) / n ≤ s ∧ s ≤ (i + 1 : ℝ) / n) →
      L s ∉ connectedComponentIn (p ⁻¹' P.carrier) y →
      (0 < f (connectedComponentIn (p ⁻¹' P.carrier) y) (L s) ↔
        0 < f (connectedComponentIn (p ⁻¹' P.carrier) y) (L (mid i))) := by
    intro y hy i s hs hsS
    have hmid : (i : ℝ) / n < mid i ∧ mid i < (i + 1 : ℝ) / n := by
      constructor <;> (simp only [mid]; gcongr; linarith)
    refine TwoSidedLift.pos_iff_of_isPreconnected (map_continuous _)
      ((isPreconnected_uIcc (a := s) (b := mid i)).image _ L.continuous.continuousOn) ?_
      (mem_image_of_mem _ left_mem_uIcc) (mem_image_of_mem _ right_mem_uIcc)
    rintro _ ⟨r, hr, rfl⟩ h0
    have hrS := ((hf _ y hy rfl).1 _).1 h0
    rcases eq_or_ne r s with rfl | hrs
    · exact hsS hrS
    · have hrC := connectedComponentIn_subset _ _ hrS
      refine hoff i r ?_ ?_ hrC
      · rcases le_total s (mid i) with h' | h'
        · rw [uIcc_of_le h'] at hr
          exact hs.1.trans_lt (lt_of_le_of_ne hr.1 hrs.symm)
        · rw [uIcc_of_ge h'] at hr
          exact hmid.1.trans_le hr.1
      · rcases le_total s (mid i) with h' | h'
        · rw [uIcc_of_le h'] at hr
          exact hr.2.trans_lt hmid.2
        · rw [uIcc_of_ge h'] at hr
          exact (lt_of_le_of_ne hr.2 hrs).trans_le hs.2
  -- near a junction on the wall the sides are read off the speed
  have hjunction : ∀ y, p y ∈ P.carrier → ∀ i : ℕ,
      x i ∈ connectedComponentIn (p ⁻¹' P.carrier) y →
      (0 < f (connectedComponentIn (p ⁻¹' P.carrier) y) (L (mid i)) ↔ ν i) ∧
      ∀ j : ℕ, j + 1 = i →
        (0 < f (connectedComponentIn (p ⁻¹' P.carrier) y) (L (mid j)) ↔ ¬ ν i) := by
    intro y hy i hi
    have hev := ((map_continuous L).tendsto ((i : ℝ) / n)).eventually
      ((hf _ y hy rfl).2 (x i) hi)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((hev.and (hheight i)))
    set d := min (δ / 2) (1 / (2 * n))
    have hd : 0 < d := lt_min (by positivity) (by positivity)
    have hdn : d ≤ 1 / (2 * n) := min_le_right _ _
    have hmem : ∀ v, |v - (i : ℝ) / n| = d → v ∈ Metric.ball ((i : ℝ) / n) δ := fun v hv => by
      rw [Metric.mem_ball, Real.dist_eq, hv]
      linarith [min_le_left (δ / 2) (1 / (2 * n : ℝ))]
    have hw : (1 : ℝ) / n = 2 * (1 / (2 * n)) := by ring
    have hconv : ∀ v, v ∈ Metric.ball ((i : ℝ) / n) δ →
        (0 < f (connectedComponentIn (p ⁻¹' P.carrier) y) (L v) ↔
          0 < TwoSidedLift.height P.width (p (L v))) := fun v hv => by
      have := (hball hv).1
      rw [← sign_eq_one_iff, this, sign_eq_one_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · set v := (i : ℝ) / n + d
      have hv := hmem v (by simp [v, abs_of_pos hd])
      have hlt : (i : ℝ) / n < v := by simp [v, hd]
      have hle : v ≤ (i + 1 : ℝ) / n := by
        rw [add_div]; simp only [v]; linarith
      rw [← hpiece y hy i v ⟨hlt.le, hle⟩ (fun hm => hoff i v hlt
        (lt_of_lt_of_le (show v < (i : ℝ) / n + 1 / n by simp only [v]; linarith)
          (le_of_eq (add_div _ _ _).symm)) (connectedComponentIn_subset (p ⁻¹' P.carrier) y hm))]
      rw [hconv v hv]
      exact (hball hv).2.1 hlt
    · set v := (i : ℝ) / n - d
      have hv := hmem v (by simp [v, abs_of_pos hd])
      have hlt : v < (i : ℝ) / n := by simp [v, hd]
      have hji : (i : ℝ) / n = (j : ℝ) / n + 1 / n := by
        rw [← hj, ← add_div]; push_cast; ring
      have hgt : (j : ℝ) / n < v := by simp only [v]; linarith
      rw [← hpiece y hy j v ⟨hgt.le, by rw [add_div]; linarith⟩ (fun hm => hoff j v hgt
        (by rw [add_div]; linarith) (connectedComponentIn_subset (p ⁻¹' P.carrier) y hm))]
      rw [hconv v hv]
      exact (hball hv).2.2 hlt
  -- two consecutive junctions are on one wall
  have hper : ∀ i, x (i + n) = x i := fun i => by
    simp only [x]
    rw [Nat.cast_add, add_div, div_self hnR.ne', hLper]
  let Wall := {S : Set E // ∃ y, p y ∈ P.carrier ∧ S = connectedComponentIn (p ⁻¹' P.carrier) y}
  obtain ⟨i, hi⟩ := TwoSidedLift.exists_return_of_flips (ι := Wall) hn
    (fun i => ⟨W i, x i, hxC i, rfl⟩) (fun S i => 0 < f S.1 (L (mid i)))
    (fun i => Subtype.ext (by simp only [W, hper]))
    (fun S i => by
      obtain ⟨_, y, hy, rfl⟩ := S
      have hiff : (⟨W (i + 1), x (i + 1), hxC (i + 1), rfl⟩ : Wall) =
          ⟨connectedComponentIn (p ⁻¹' P.carrier) y, y, hy, rfl⟩ ↔
          x (i + 1) ∈ connectedComponentIn (p ⁻¹' P.carrier) y :=
        ⟨fun h => (congrArg Subtype.val h).subset (mem_connectedComponentIn (hxC (i + 1))),
          fun h => Subtype.ext (connectedComponentIn_eq h).symm⟩
      rw [ne_eq, hiff]
      have e1 : x (i + 1) = L ((i + 1 : ℝ) / n) := by simp [x]
      by_cases hm : x (i + 1) ∈ connectedComponentIn (p ⁻¹' P.carrier) y
      · obtain ⟨h1, h2⟩ := hjunction y hy (i + 1) hm
        rw [h1, h2 i rfl]
        simp [hm]
      · rw [iff_true_right hm, ← hpiece y hy i _ ⟨by gcongr; linarith, le_rfl⟩ (e1 ▸ hm),
          ← hpiece y hy (i + 1) _ ⟨by push_cast; exact le_rfl, by gcongr; linarith⟩
            (e1 ▸ hm)])
    (fun S i j hij hiS => by
      have hij' : W i = W j := congrArg Subtype.val hij
      obtain ⟨_, y, hy, rfl⟩ := S
      have hmiss : ∀ z ∈ W i, z ∉ connectedComponentIn (p ⁻¹' P.carrier) y := fun z hz h =>
        hiS (Subtype.ext ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq h).symm))
      have hi' : x i ∈ W i := mem_connectedComponentIn (hxC i)
      have hj' : x j ∈ W i := hij'.symm ▸ mem_connectedComponentIn (hxC j)
      have hb' : ∀ j : ℕ, x j ∈ W i →
          (0 < f (connectedComponentIn (p ⁻¹' P.carrier) y) (L (mid j)) ↔
            0 < f (connectedComponentIn (p ⁻¹' P.carrier) y) (x j)) := fun j hj =>
        (hpiece y hy j _ ⟨le_rfl, by gcongr; linarith⟩ (hmiss _ hj)).symm
      rw [hb' i hi', hb' j hj']
      exact TwoSidedLift.pos_iff_of_isPreconnected (map_continuous _)
        isPreconnected_connectedComponentIn
        (fun v hv h => hmiss v hv (((hf _ y hy rfl).1 v).1 h)) hi' hj')
  have hi' : x (i + 1) ∈ W i := by
    rw [show W i = W (i + 1) from congrArg Subtype.val hi]
    exact mem_connectedComponentIn (hxC (i + 1))
  -- then the two lines are one circle, and the speed has one sign on both
  have hν : ν i ↔ ν (i + 1) := by
    have : LocallyPathConnectedSpace (p ⁻¹' P.carrier) :=
      locallyPathConnectedSpace_of_isLocalHomeomorph
        (((isCoveringMap_iff_isCoveringMapOn_univ.1 hp).mono (subset_univ P.carrier)
          ).isCoveringMap_restrictPreimage).isLocalHomeomorph
    simp only [W] at hi'
    rw [connectedComponentIn_eq_image (show x i ∈ p ⁻¹' P.carrier from hxC i),
      ← pathComponent_eq_connectedComponent] at hi'
    obtain ⟨⟨y, hy⟩, ⟨η⟩, hy'⟩ := hi'
    change y = x (i + 1) at hy'
    subst hy'
    set u : ℕ → ℝ := fun j => (pt (j / n)).1
    have hline : ∀ j : ℕ, (P.line (k + j) (u j) : X) = p (x j) := fun j => by
      rw [hpL]
      show P.plane (P.linePoint _ _) = P.plane (pt (j / n))
      rw [P.eq_linePoint (by rw [hlev]; push_cast; field_simp)]
    let π' : C(p ⁻¹' P.carrier, P.carrier) :=
      ⟨P.carrier.restrictPreimage p, (hp.continuous.comp continuous_subtype_val).subtype_mk _⟩
    let α : Path (P.line (k + i) (u i)) (P.line (k + (i + 1 : ℕ)) (u (i + 1))) :=
      (η.map π'.continuous).cast (Subtype.ext (hline i)) (Subtype.ext (hline (i + 1)))
    let β : Path (P.line (k + i) (u i) : X) (P.line (k + (i + 1 : ℕ)) (u (i + 1))) :=
      ⟨⟨fun t => g (((i : ℝ) + t) / n), by fun_prop⟩, by rw [hline]; simp [x, hpL], by
        rw [hline]; simp [x, hpL]⟩
    obtain ⟨δ, hδ, -⟩ := hb α β (fun t => mem_range_self _) (by
      let Γ : Path (x i) (x (i + 1)) := ⟨⟨fun t => L (((i : ℝ) + t) / n), by fun_prop⟩,
        by simp [x], by simp [x]⟩
      have h := ((SimplyConnectedSpace.paths_homotopic (η.map continuous_subtype_val) Γ).map
        (⟨p, hp.continuous⟩ : C(E, X))).pathCast (hline i) (hline (i + 1))
      convert h using 1 <;> ext t
      · rfl
      · exact (hpL _).symm)
    obtain ⟨M, hM0, hM⟩ := P.exists_line_lift _ _ δ hδ
    have hend : expPair (P.linePoint (k + i) (M 1)) = expPair (pt ((i + 1 : ℕ) / n)) :=
      P.isEmbedding_torus.injective (by
        have := congrArg Subtype.val ((hM 1).trans δ.target)
        rw [hline, hpL] at this
        exact this)
    simp only [ν]
    rw [← hend, ← P.eq_linePoint (k := k + i) (w := pt ((i : ℝ) / n))
      (by rw [hlev]; push_cast; field_simp)]
    exact P.speed_pos_iff _ _ _
  obtain ⟨h1, -⟩ := hjunction (x i) (hxC i) i (mem_connectedComponentIn (hxC i))
  obtain ⟨-, h2⟩ := hjunction (x i) (hxC i) (i + 1) hi'
  exact iff_not_self ((h1.symm.trans (h2 i rfl)).trans (not_congr hν.symm))

include hp hsurj hb in
/-- A path in the surface that is homotopic in the space to a path of the plane ends on the line
where it starts and is homotopic in the surface to the segment of that line. -/
theorem exists_homotopic_line (hinj : IsPi1Injective P.carrier) {k k' : ℤ} {u u' : ℝ}
    (α : Path (P.line k u) (P.line k' u'))
    (h : (α.map continuous_subtype_val).Homotopic (P.bendPath u u' k k')) :
    ∃ e : k' = k, (α.cast rfl (by rw [e])).Homotopic (P.linePath k u u') := by
  obtain ⟨δ, hδ, hαδ⟩ := hb α (P.bendPath u u' k k') (fun t => mem_range_self _) h
  obtain ⟨L, hL0, hL⟩ := P.exists_line_lift _ _ δ hδ
  obtain ⟨e₀, he₀⟩ := hsurj (P.plane (P.linePoint k u))
  obtain ⟨Λ, ⟨hΛ0, hΛ'⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts P.plane (P.linePoint k u) e₀ he₀
  have hΛ : ∀ w, p (Λ w) = P.plane w := congrFun hΛ'
  -- the two paths of the plane lift to paths with one end
  have hend : Λ (P.linePoint k' u') = Λ (P.linePoint k (L 1)) := by
    let δX := δ.map continuous_subtype_val
    let A : C(I, E) := Λ.comp ((P.linePoint k).comp L)
    let B : C(I, E) :=
      Λ.comp ((P.bendPoint u (u' - u) k (k' - k)).comp ⟨Subtype.val, continuous_subtype_val⟩)
    have hA : ∀ t, p (A t) = δX t := fun t =>
      (hΛ _).trans (congrArg Subtype.val (hL t))
    have hB : ∀ t, p (B t) = P.bendPath u u' k k' t := fun t => hΛ _
    have hA0 : A 0 = e₀ := by simp [A, hL0, hΛ0]
    have hB0 : B 0 = e₀ := by simp [B, bendPoint, ← hΛ0, linePoint]
    have h1 := hp.liftPath_apply_one_eq_of_homotopicRel
      (γ₀ := δX.toContinuousMap) (γ₁ := (P.bendPath u u' k k').toContinuousMap)
      ((hαδ.map ⟨Subtype.val, continuous_subtype_val⟩).symm.trans h) e₀
      ((Path.source _).trans he₀.symm) ((Path.source _).trans he₀.symm)
    rw [← ((hp.eq_liftPath_iff' _).2 ⟨funext hA, hA0⟩),
      ← ((hp.eq_liftPath_iff' _).2 ⟨funext hB, hB0⟩)] at h1
    rw [show P.linePoint k' u' = P.bendPoint u (u' - u) k (k' - k) 1 by
      simp [bendPoint, linePoint]]
    exact h1.symm
  obtain rfl : k = k' := by
    rcases le_total k k' with hle | hle
    · exact P.eq_of_closed hp hb Λ hΛ hend hle
    · exact (P.eq_of_closed hp hb Λ hΛ hend.symm hle).symm
  refine ⟨rfl, ?_⟩
  -- the loop that is left in the line is null in the surface
  have e : P.line k u' = P.line k (L 1) := δ.target.symm.trans (hL 1).symm
  let ν := PathConnectedSpace.somePath (L 1) u'
  have hnull : ((ν.map (P.line k).continuous).cast rfl e.symm).Homotopic (Path.refl _) := by
    refine Path.Homotopic.Quotient.eq.1 ((fundamentalGroup_map_injective_iff _ _).1 (hinj _)
      (Path.Homotopic.Quotient.mk _) (Path.Homotopic.Quotient.eq.2 ?_))
    have hloop := ((SimplyConnectedSpace.paths_homotopic
      ((ν.map (Λ.comp (P.linePoint k)).continuous).cast rfl hend.symm) (Path.refl _)).map
        (⟨p, hp.continuous⟩ : C(E, X))).pathCast
      (show (P.line k (L 1) : X) = p (Λ (P.linePoint k (L 1))) from (hΛ _).symm)
      (show (P.line k (L 1) : X) = p (Λ (P.linePoint k (L 1))) from (hΛ _).symm)
    convert hloop using 1 <;> first | rfl | (ext t; exact (hΛ _).symm)
  let δ₀ : Path u (L 1) := ⟨L, hL0, rfl⟩
  have hδ₀ : δ = (δ₀.map (P.line k).continuous).cast rfl e :=
    Path.ext (funext fun t => (hL t).symm)
  exact hαδ.trans (hδ₀ ▸ homotopic_append_null (P.line k) e δ₀ ν _ hnull)

include hp hsurj hb in
/-- A surface injective on fundamental groups and boundary injective is line injective. -/
theorem isLineInjective (hinj : IsPi1Injective P.carrier) : P.IsLineInjective := by
  intro a b α L hL0 hL1 h
  obtain ⟨k, hk⟩ := (P.mem_iff_level (L 0)).1 (hL0 ▸ a.2)
  obtain ⟨k', hk'⟩ := (P.mem_iff_level (L 1)).1 (hL1 ▸ b.2)
  have e₀ : P.line k (L 0).1 = a :=
    Subtype.ext ((congrArg P.plane (P.eq_linePoint hk)).trans hL0)
  have e₁ : P.line k' (L 1).1 = b :=
    Subtype.ext ((congrArg P.plane (P.eq_linePoint hk')).trans hL1)
  let B : Path (L 0) (L 1) :=
    ⟨(P.bendPoint (L 0).1 ((L 1).1 - (L 0).1) k (k' - k)).comp
      ⟨Subtype.val, continuous_subtype_val⟩, by
        simpa [bendPoint, linePoint] using P.eq_linePoint hk, by
        simpa [bendPoint, linePoint] using P.eq_linePoint hk'⟩
  obtain ⟨e, he⟩ := P.exists_homotopic_line hp hsurj hb hinj (α.cast e₀ e₁) (by
    have hplane := ((SimplyConnectedSpace.paths_homotopic ⟨L, rfl, rfl⟩ B).map P.plane).pathCast
      hL0.symm hL1.symm
    have := (h.trans hplane).pathCast (congrArg Subtype.val e₀) (congrArg Subtype.val e₁)
    convert this using 1 <;> ext t <;> rfl)
  subst e
  refine ⟨k', hk, e₀, e₁, ?_⟩
  convert he.pathCast e₀.symm e₁.symm using 1
  ext t
  rfl

end Covering

end LineSurface

end Canon.ConnectedSumSurface

end
