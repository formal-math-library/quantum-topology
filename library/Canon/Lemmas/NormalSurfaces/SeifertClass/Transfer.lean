/-
Euler numbers under an equivariant map of covers by the plane times the circle.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreCoverLemmas
import Canon.Lemmas.NormalSurfaces.SeifertClass.InvariantsUpToSign
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The transfer of Euler numbers

Far from the axis an equivariant map `H` of covers winds `d` times about the axis.  Then the turning
of its images of the marked paths about the second centre differs from `d` times the turning of
the paths about the first by differences of a function and by a function of finite support, whose
totals along words are crossed and have no Euler number.  So a lift to words of the map of deck
groups takes the totals of Euler number `-1` to one of Euler number `-d`.

## Main results

* `NormalSurfaces.SeifertClass.MarkedCover.eulerNumber_turningTotal`: the Euler number `-1`.
* `NormalSurfaces.SeifertClass.MarkedCover.eulerNumber_turningTotal_comp`: the transfer.
-/

open Manifold3 Filter Topology
open scoped Manifold unitInterval

universe u v

noncomputable section

namespace NormalSurfaces.SeifertClass

variable {M : Type u} [TopologicalSpace M]

namespace FibreCover

variable {S : SeifertFibration M} {X G : Type*} [Group G] (P : FibreCover S G) {π : X → G}
  {y : ℂ} {a₀ : ℂ × Circle} (edge : ∀ x, Path a₀ (P.deck (π x) a₀))

/-- The turnings about a point of the translates of marked paths. -/
def turningCochain (y : ℂ) (x : X) (q : G) : ℝ :=
  turning y fun t => (P.deck q (edge x t)).1

/-- A word turns, read from `q`, by the change of an angle on the translate by `q` of a large
disc, when there is one. -/
theorem exists_radius_wordSum_eq (W : FreeGroup X) :
    ∃ R, ∀ R' ≥ R, ∀ q u, P.IsAngle y q R' u →
      wordSum π (P.turningCochain edge y) W q =
        u (P.planeMap (FreeGroup.lift π W) a₀.1) - u a₀.1 := by
  induction W using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun R' _ q u _ => by simp [wordSum_one]⟩
  | of x =>
    obtain ⟨R, hR⟩ := (isCompact_range (continuous_fst.comp (edge x).continuous)).isBounded
      |>.subset_closedBall (0 : ℂ)
    refine ⟨R, fun R' hR' q u hu => ?_⟩
    have h := hu (fun t => (edge x t).1) (by fun_prop) fun t =>
      Metric.closedBall_subset_closedBall hR' (hR ⟨t, rfl⟩)
    simpa [wordSum_of, turningCochain, P.fst_deck] using h
  | inv_of x ih =>
    obtain ⟨R, hR⟩ := ih
    set g := FreeGroup.lift π (FreeGroup.of x)
    obtain ⟨R₁, hR₁⟩ := ((isCompact_closedBall (0 : ℂ) R).image
      (P.continuous_planeMap g⁻¹)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max R R₁, fun R' hR' q u hu => ?_⟩
    have hu' : P.IsAngle y (q * g⁻¹) R fun z => u (P.planeMap g⁻¹ z) := fun δ hδ hs => by
      simp only [P.planeMap_mul]
      exact hu _ (by fun_prop) fun t => Metric.closedBall_subset_closedBall
        ((le_max_right R R₁).trans hR') (hR₁ ⟨_, hs t, rfl⟩)
    rw [wordSum_inv, hR R le_rfl _ _ hu', map_inv, ← P.planeMap_mul, inv_mul_cancel,
      P.planeMap_one]
    ring
  | mul v w hv hw =>
    obtain ⟨Rv, hRv⟩ := hv
    obtain ⟨Rw, hRw⟩ := hw
    set g := FreeGroup.lift π v
    obtain ⟨R₁, hR₁⟩ := ((isCompact_closedBall (0 : ℂ) Rw).image
      (P.continuous_planeMap g)).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max Rv R₁, fun R' hR' q u hu => ?_⟩
    have hu' : P.IsAngle y (q * g) Rw fun z => u (P.planeMap g z) := fun δ hδ hs => by
      simp only [P.planeMap_mul]
      exact hu _ (by fun_prop) fun t => Metric.closedBall_subset_closedBall
        ((le_max_right Rv R₁).trans hR') (hR₁ ⟨_, hs t, rfl⟩)
    rw [wordSum_mul, hRv _ ((le_max_left Rv R₁).trans hR') q u hu, hRw Rw le_rfl _ _ hu',
      map_mul, P.planeMap_mul]
    ring

/-- A word that is trivial in the deck group turns only finitely often. -/
theorem finite_turning_ne_zero {W : FreeGroup X} (hW : FreeGroup.lift π W = 1) :
    {q | wordSum π (P.turningCochain edge y) W q ≠ 0}.Finite := by
  obtain ⟨R, hR⟩ := P.exists_radius_wordSum_eq edge (y := y) W
  refine eventually_cofinite.1 ((P.eventually_exists_angle y R).mono fun q ⟨u, hu⟩ => ?_)
  rw [hR R le_rfl q u hu, hW, P.planeMap_one, sub_self]

/-- A word that is trivial in the deck group turns by whole turns. -/
theorem exists_int_wordSum (hne : ∀ x q t, (P.deck q (edge x t)).1 ≠ y) {W : FreeGroup X}
    (hW : FreeGroup.lift π W = 1) (q : G) :
    ∃ k : ℤ, wordSum π (P.turningCochain edge y) W q = k := by
  suffices h : ∀ q, ∃ k : ℤ, wordSum π (P.turningCochain edge y) W q =
      ((P.planeMap (q * FreeGroup.lift π W) a₀.1 - y).arg - (P.planeMap q a₀.1 - y).arg) /
        (2 * Real.pi) + k by
    simpa [hW] using h q
  clear hW q
  induction W using FreeGroup.induction_on with
  | C1 => exact fun q => ⟨0, by simp [wordSum_one]⟩
  | of x =>
    intro q
    obtain ⟨m, hm⟩ := exists_turning_eq (γ := fun t => (P.deck q (edge x t)).1)
      (continuous_fst.comp ((P.continuous_deck q).comp (edge x).continuous)) (hne x q)
    refine ⟨m, ?_⟩
    simpa [wordSum_of, turningCochain, P.fst_deck, P.planeMap_mul] using hm
  | inv_of x ih =>
    intro q
    obtain ⟨k, hk⟩ := ih (q * (FreeGroup.lift π (FreeGroup.of x))⁻¹)
    refine ⟨-k, ?_⟩
    rw [wordSum_inv, hk, map_inv, inv_mul_cancel_right]
    push_cast
    ring
  | mul v w hv hw =>
    intro q
    obtain ⟨k, hk⟩ := hv q
    obtain ⟨k', hk'⟩ := hw (q * FreeGroup.lift π v)
    refine ⟨k + k', ?_⟩
    rw [wordSum_mul, hk, hk', map_mul, mul_assoc]
    push_cast
    ring

/-- The images of the translated paths of the first cover under an equivariant map of winding
`d` turn by `d` times the turning of the paths and the differences of a function of the vertices,
outside a finite set. -/
theorem eventually_turning_map {N : Type v} [TopologicalSpace N] {S' : SeifertFibration N}
    {G' : Type*} [Group G'] (P' : FibreCover S' G') {H : ℂ × Circle → ℂ × Circle}
    (θ : G → G') (heq : ∀ q a, H (P.deck q a) = P'.deck (θ q) (H a)) {y' : ℂ} {d : ℤ}
    {L : ℂ × Circle → ℂ} {R : ℝ} (hL : ContinuousOn L {a | a.1 ≠ y})
    (hwind : ∀ a : ℂ × Circle, R ≤ ‖a.1 - y‖ →
      (H a).1 - y' = (a.1 - y) ^ d * Complex.exp (L a))
    (x : X) :
    ∀ᶠ q in cofinite, turning y' (fun t => P'.planeMap (θ q) (H (edge x t)).1) =
      d * P.turningCochain edge y x q +
        ((L (P.deck (q * π x) a₀)).im - (L (P.deck q a₀)).im) / (2 * Real.pi) := by
  refine eventually_cofinite.2 ((P.finite_planeMap_image_inter
    (A := Set.range fun t => (edge x t).1) (B := Metric.closedBall y (max R 1))
    (isCompact_range (by fun_prop))
    (isCompact_closedBall _ _)).subset fun q hq => ?_)
  by_contra hne
  refine hq ?_
  have hfar : ∀ t, max R 1 < ‖(P.deck q (edge x t)).1 - y‖ := fun t => by
    refine not_le.1 fun h => hne ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, mem_closedBall_iff_norm.2 ?_⟩
    rwa [P.fst_deck] at h
  have hne' : ∀ t, (P.deck q (edge x t)).1 ≠ y := fun t h => by
    have := (lt_max_of_lt_right one_pos).trans (hfar t)
    simp [h] at this
  have hc : Continuous fun t => P.deck q (edge x t) :=
    (P.continuous_deck q).comp (edge x).continuous
  obtain ⟨l, hl⟩ := exists_log_path (γ := fun t => (P.deck q (edge x t)).1)
    (continuous_fst.comp hc) hne'
  have hLc : Continuous fun t => L (P.deck q (edge x t)) := hL.comp_continuous hc hne'
  rw [turningCochain, turning_eq l hl,
    turning_eq ⟨fun t => d * l t + L (P.deck q (edge x t)),
      (continuous_const.mul l.continuous).add hLc⟩ fun t => ?_]
  · simp [P.deck_mul]
    ring
  · simp only [ContinuousMap.coe_mk]
    rw [← P'.fst_deck, ← heq, hwind _ ((le_max_left R 1).trans (hfar t).le),
      Complex.exp_add, Complex.exp_int_mul]
    exact congrArg (· ^ d * _) (hl t)

end FibreCover

variable {ε : Bool} {g r : ℕ} {α : Fin r → ℕ}

/-- The class of a word in the orbifold group. -/
theorem lift_of_eq_mk (W : FreeGroup (Gen ε g r)) :
    FreeGroup.lift (PresentedGroup.of (rels := orbifoldRels ε g α)) W =
      PresentedGroup.mk _ W :=
  DFunLike.congr_fun (FreeGroup.ext_hom (FreeGroup.lift _) (PresentedGroup.mk _) fun a => by
    simp [PresentedGroup.of]) W

/-- The relators are trivial in the orbifold group. -/
theorem lift_of_eq_one {W : FreeGroup (Gen ε g r)}
    (hW : W ∈ relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r)) :
    FreeGroup.lift (PresentedGroup.of (rels := orbifoldRels ε g α)) W = 1 := by
  rw [lift_of_eq_mk, ← mem_relators_iff]
  exact hW

namespace MarkedCover

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {β : Fin r → ℤ} {b : ℤ}
  (P : MarkedCover o S ε g α β b)

/-- The total turning about the centre along a word, a whole number on the relators. -/
def turningTotal (W : FreeGroup (Gen ε g r)) : ℚ :=
  round (signedTotal (orbifoldSign ε g α) PresentedGroup.of
    (P.turningCochain P.edge P.centre) W)

/-- On the relators the total is not rounded. -/
theorem signedTotal_eq_turningTotal {W : FreeGroup (Gen ε g r)}
    (hW : FreeGroup.lift (PresentedGroup.of (rels := orbifoldRels ε g α)) W = 1) :
    signedTotal (orbifoldSign ε g α) PresentedGroup.of (P.turningCochain P.edge P.centre) W =
      (P.turningTotal W : ℝ) := by
  choose k hk using fun q => P.exists_int_wordSum P.edge (y := P.centre)
    (fun x q t h => P.edge_ne x q 1 t (h.trans (P.planeMap_one _).symm)) hW q
  have hfin : (Function.support fun q => (orbifoldSign ε g α q : ℤ) * k q).Finite :=
    (P.finite_turning_ne_zero P.edge (y := P.centre) hW).subset fun q hq => by
      simpa [hk q] using right_ne_zero_of_mul hq
  have h : signedTotal (orbifoldSign ε g α) PresentedGroup.of
      (P.turningCochain P.edge P.centre) W =
      ((∑ᶠ q, (orbifoldSign ε g α q : ℤ) * k q : ℤ) : ℝ) := by
    rw [show ((∑ᶠ q, (orbifoldSign ε g α q : ℤ) * k q : ℤ) : ℝ) =
        Int.castAddHom ℝ _ from rfl,
      AddMonoidHom.map_finsum _ hfin]
    exact finsum_congr fun q => by simp [hk q]
  rw [turningTotal, h, round_intCast, Rat.cast_intCast]

/-- The totals are additive and equivariant on the relators. -/
theorem isEquivariant_turningTotal :
    IsEquivariant (wordSign ε g r)
      (relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r)) P.turningTotal := by
  have hfin := fun {W : FreeGroup (Gen ε g r)} =>
    P.finite_turning_ne_zero P.edge (y := P.centre) (W := W)
  refine ⟨fun u hu v hv => ?_, fun u n hn => ?_⟩ <;>
    rw [← (Rat.cast_injective (α := ℝ)).eq_iff]
  · have h := signedTotal_mul (orbifoldSign ε g α) _ _ (hfin (lift_of_eq_one hu))
      (hfin (lift_of_eq_one hv))
    rw [P.signedTotal_eq_turningTotal (lift_of_eq_one (mul_mem hu hv)),
      P.signedTotal_eq_turningTotal (lift_of_eq_one hu),
      P.signedTotal_eq_turningTotal (lift_of_eq_one hv), lift_of_eq_one hu] at h
    simpa using h
  · have hn1 := lift_of_eq_one hn
    rw [← P.signedTotal_eq_turningTotal (by simp [hn1]), Rat.cast_mul,
      ← P.signedTotal_eq_turningTotal hn1, charValue, ← orbifoldSign_mk (α := α),
      ← lift_of_eq_mk]
    push_cast
    set c := P.turningCochain P.edge P.centre
    set w := FreeGroup.lift PresentedGroup.of u with hw
    rw [signedTotal, signedTotal, mul_finsum' _ _
      ((hfin hn1).subset fun q hq => right_ne_zero_of_mul hq),
      ← finsum_comp_equiv (Equiv.mulRight w)
      (f := fun p => ((orbifoldSign ε g α w : ℤ) : ℝ) *
        (((orbifoldSign ε g α p : ℤ) : ℝ) * wordSum PresentedGroup.of c n p))]
    refine finsum_congr fun p => ?_
    rw [wordSum_mul, wordSum_mul, wordSum_inv, map_mul, hn1, mul_one, ← hw,
      mul_inv_cancel_right]
    rcases Int.units_eq_one_or (orbifoldSign ε g α w) with h | h <;> simp [h]

/-- The Euler number of the totals. -/
theorem eulerNumber_turningTotal :
    eulerNumber (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) P.turningTotal = -1 := by
  have hb : P.turningTotal (baseWord ε g r) = -1 := by
    have h : signedTotal (orbifoldSign ε g α) PresentedGroup.of
        (P.turningCochain P.edge P.centre) (baseWord ε g r) = -1 := P.signedTotal_baseWord
    rw [turningTotal, h]
    norm_num
  have hc : ∀ i, P.turningTotal (coneWord ε g α i) = 0 := fun i => by
    have h : signedTotal (orbifoldSign ε g α) PresentedGroup.of
        (P.turningCochain P.edge P.centre) (coneWord ε g α i) = 0 := P.signedTotal_coneWord i
    rw [turningTotal, h]
    simp
  simp only [eulerNumber, hb, show ∀ i, P.turningTotal (FreeGroup.of (cone i) ^ α i) = 0 from hc]
  simp

/-- The turnings of the images differ from `d` times the turnings by a function of finite support
and by the differences of a function. -/
theorem exists_defect {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {o' : Manifold.Orientation (𝓡 3) N} {S' : SeifertFibration N} {ε' : Bool} {g' r' : ℕ}
    {α' : Fin r' → ℕ} {β' : Fin r' → ℤ} {b' : ℤ} (P' : MarkedCover o' S' ε' g' α' β' b')
    {H : ℂ × Circle → ℂ × Circle} (hH : Continuous H)
    (θ : OrbifoldGroup ε g α ≃* OrbifoldGroup ε' g' α')
    (heq : ∀ q a, H (P.deck q a) = P'.deck (θ q) (H a)) {d : ℤ}
    {L : ℂ × Circle → ℂ} {R : ℝ} (hL : ContinuousOn L {a | a.1 ≠ P.centre})
    (hwind : ∀ a : ℂ × Circle, R ≤ ‖a.1 - P.centre‖ →
      (H a).1 - P'.centre = (a.1 - P.centre) ^ d * Complex.exp (L a))
    (Φ : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε' g' r'))
    (hΦ : ∀ W, θ (FreeGroup.lift PresentedGroup.of W) =
      FreeGroup.lift PresentedGroup.of (Φ W)) :
    ∃ D : Gen ε g r → OrbifoldGroup ε g α → ℝ, (∀ x, {q | D x q ≠ 0}.Finite) ∧
      ∀ W, FreeGroup.lift (PresentedGroup.of : Gen ε g r → OrbifoldGroup ε g α) W = 1 → ∀ q,
        wordSum PresentedGroup.of (P'.turningCochain P'.edge P'.centre) (Φ W) (θ q) =
          wordSum PresentedGroup.of D W q +
            d * wordSum PresentedGroup.of (P.turningCochain P.edge P.centre) W q := by
  let π : Gen ε g r → OrbifoldGroup ε g α := PresentedGroup.of
  let π' : Gen ε' g' r' → OrbifoldGroup ε' g' α' := PresentedGroup.of
  set c₁ := P.turningCochain P.edge P.centre
  set c₂ := P'.turningCochain P'.edge P'.centre
  set a₀ := P.basePoint
  set a₀' := P'.basePoint
  let seg : I → ℂ := fun t => (H a₀).1 + ((t : ℝ) : ℂ) * (a₀'.1 - (H a₀).1)
  let K : OrbifoldGroup ε g α → ℝ := fun q =>
    turning P'.centre fun t => P'.planeMap (θ q) (seg t)
  let U : OrbifoldGroup ε g α → ℝ := fun q =>
    (L (P.deck q a₀)).im / (2 * Real.pi) + K q
  let D : Gen ε g r → OrbifoldGroup ε g α → ℝ := fun x q =>
    wordSum π' c₂ (Φ (FreeGroup.of x)) (θ q) - (d * c₁ x q + (U (q * π x) - U q))
  have hmap : ∀ W, θ (FreeGroup.lift π W) = FreeGroup.lift π' (Φ W) := hΦ
  have hD : ∀ x, {q | D x q ≠ 0}.Finite := fun x => by
    obtain ⟨R₀, hR₀⟩ :=
      P'.exists_radius_wordSum_eq P'.edge (y := P'.centre) (Φ (FreeGroup.of x))
    obtain ⟨R₁, hR₁⟩ := (((isCompact_range (f := seg) (by fun_prop)).image
      (P'.continuous_planeMap (θ (π x)))).union ((isCompact_range (f := seg) (by fun_prop)).union
      (isCompact_range (f := fun t => (H (P.edge x t)).1) (by fun_prop)))).isBounded
      |>.subset_closedBall (0 : ℂ)
    refine eventually_cofinite.1 ?_
    filter_upwards [θ.injective.tendsto_cofinite.eventually
      (P'.eventually_exists_angle P'.centre (max R₀ R₁)),
      P.eventually_turning_map P.edge P'.toFibreCover θ heq hL hwind x] with q ⟨u, hu⟩ hT
    have hball : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.closedBall 0 (max R₀ R₁) :=
      Metric.closedBall_subset_closedBall (le_max_right R₀ R₁)
    have hK := hu seg (by fun_prop) fun t => hball (hR₁ (Or.inr (Or.inl ⟨t, rfl⟩)))
    have hK' := hu (fun t => P'.planeMap (θ (π x)) (seg t)) (by fun_prop) fun t =>
      hball (hR₁ (Or.inl ⟨_, ⟨t, rfl⟩, rfl⟩))
    have hS := hR₀ _ (le_max_left R₀ R₁) _ u hu
    have hH' := hu (fun t => (H (P.edge x t)).1) (by fun_prop) fun t =>
      hball (hR₁ (Or.inr (Or.inr ⟨t, rfl⟩)))
    rw [hT] at hH'
    simp only [Path.source, Path.target, heq, P'.fst_deck] at hH'
    simp only [seg, Set.Icc.coe_zero, Set.Icc.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
      zero_mul, one_mul, add_zero, add_sub_cancel] at hK hK'
    show D x q = 0
    simp only [D, U, K, map_mul, P'.planeMap_mul] at hK hK' hS ⊢
    rw [hS, ← hmap, FreeGroup.lift_apply_of, hK, hK']
    rw [sub_div] at hH'
    linarith
  have hsum : ∀ W q, wordSum π' c₂ (Φ W) (θ q) = wordSum π D W q +
      d * wordSum π c₁ W q + (U (q * FreeGroup.lift π W) - U q) := fun W q => by
    show wordSum π' c₂ (Φ W) (θ.toMonoidHom q) = _
    rw [← wordSum_comp π π' c₂ Φ θ.toMonoidHom
        (fun x => by simpa using hmap (FreeGroup.of x)) W q,
      ← wordSum_coboundary π U W q, ← wordSum_add_smul,
      ← one_mul (wordSum π (fun x q' => U (q' * π x) - U q') W q), ← wordSum_add_smul]
    refine congrArg (fun c => wordSum π c W q) (funext fun x => funext fun q' => ?_)
    simp only [D, MulEquiv.coe_toMonoidHom]
    ring
  exact ⟨D, hD, fun W hW q => by rw [hsum W q, show FreeGroup.lift π W = 1 from hW, mul_one,
    sub_self, add_zero]⟩

/-- **The transfer.**  An equivariant map of winding `d` far from the axis, read on words by any
lift of the map of deck groups, multiplies the Euler number by `d`. -/
theorem eulerNumber_turningTotal_comp {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]
    {o' : Manifold.Orientation (𝓡 3) N} {S' : SeifertFibration N} {ε' : Bool} {g' r' : ℕ}
    {α' : Fin r' → ℕ} {β' : Fin r' → ℤ} {b' : ℤ} (P' : MarkedCover o' S' ε' g' α' β' b')
    {H : ℂ × Circle → ℂ × Circle} (hH : Continuous H)
    (θ : OrbifoldGroup ε g α ≃* OrbifoldGroup ε' g' α')
    (heq : ∀ q a, H (P.deck q a) = P'.deck (θ q) (H a))
    (hsgn : ∀ q, orbifoldSign ε' g' α' (θ q) = orbifoldSign ε g α q) {d : ℤ}
    {L : ℂ × Circle → ℂ} {R : ℝ} (hL : ContinuousOn L {a | a.1 ≠ P.centre})
    (hwind : ∀ a : ℂ × Circle, R ≤ ‖a.1 - P.centre‖ →
      (H a).1 - P'.centre = (a.1 - P.centre) ^ d * Complex.exp (L a))
    (Φ : FreeGroup (Gen ε g r) →* FreeGroup (Gen ε' g' r'))
    (hΦ : ∀ x, θ (PresentedGroup.of x) = PresentedGroup.mk _ (Φ (FreeGroup.of x)))
    (hα : ∀ i, 0 < α i) :
    eulerNumber (fun i => FreeGroup.of (cone i)) α (baseWord ε g r)
      (P'.turningTotal ∘ Φ) = -(d : ℚ) := by
  let π : Gen ε g r → OrbifoldGroup ε g α := PresentedGroup.of
  let π' : Gen ε' g' r' → OrbifoldGroup ε' g' α' := PresentedGroup.of
  set c₁ := P.turningCochain P.edge P.centre
  set c₂ := P'.turningCochain P'.edge P'.centre
  have hmap : ∀ W, θ (FreeGroup.lift π W) = FreeGroup.lift π' (Φ W) := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom (θ.toMonoidHom.comp (FreeGroup.lift π))
      ((FreeGroup.lift π').comp Φ) fun x => by simpa [π, π', lift_of_eq_mk] using hΦ x) W
  obtain ⟨D, hD, hsum⟩ := P.exists_defect P' hH θ heq hL hwind Φ hmap
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have hp' : ∀ z : ℚ, p (z : ℝ) = z := fun z => LinearMap.congr_fun hp z
  let δ : FreeGroup (Gen ε g r) → ℚ := fun W => p (signedTotal (orbifoldSign ε g α) π D W)
  have hδ : IsCrossed (wordSign ε g r) δ := fun u v => by
    simp only [δ, signedTotal_mul _ π D (finite_wordSum_ne_zero π hD u)
      (finite_wordSum_ne_zero π hD v), map_add, ← orbifoldSign_mk (α := α), ← lift_of_eq_mk,
      charValue]
    rcases Int.units_eq_one_or (orbifoldSign ε g α (FreeGroup.lift π u)) with h | h <;>
      simp [h, π]
  have key : ∀ W ∈ relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r),
      P'.turningTotal (Φ W) = (d : ℚ) * P.turningTotal W + δ W := fun W hW => by
    have h1 : FreeGroup.lift π W = 1 := lift_of_eq_one hW
    have h1' : FreeGroup.lift π' (Φ W) = 1 := by rw [← hmap, h1, map_one]
    have hfin := finite_wordSum_ne_zero π hD W
    have hfin₁ := P.finite_turning_ne_zero P.edge (y := P.centre) h1
    have h : signedTotal (orbifoldSign ε' g' α') π' c₂ (Φ W) =
        (d : ℝ) * signedTotal (orbifoldSign ε g α) π c₁ W +
          signedTotal (orbifoldSign ε g α) π D W := by
      rw [signedTotal, signedTotal, signedTotal, ← finsum_comp_equiv θ.toEquiv,
        mul_finsum' _ _ (hfin₁.subset fun q hq => right_ne_zero_of_mul hq),
        ← finsum_add_distrib ((hfin₁.subset fun q hq => right_ne_zero_of_mul hq).subset
          fun q hq => right_ne_zero_of_mul hq) (hfin.subset fun q hq => right_ne_zero_of_mul hq)]
      refine finsum_congr fun q => ?_
      rw [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, hsgn, hsum W h1]
      ring
    rw [P.signedTotal_eq_turningTotal h1, P'.signedTotal_eq_turningTotal h1'] at h
    have h' := congrArg p h
    rwa [map_add, hp', ← Rat.cast_intCast, ← Rat.cast_mul, hp'] at h'
  have he := P.eulerNumber_turningTotal
  have h0 := (isConeData_relators (r := r) (α := α) ε g hα).eulerNumber_of_isCrossed hδ
  have hR : baseWord ε g r ∈ relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) :=
    Subgroup.subset_normalClosure (Set.mem_insert _ _)
  have hc : ∀ i, FreeGroup.of (cone i) ^ α i ∈
      relators (fun i => FreeGroup.of (cone i)) α (baseWord ε g r) := fun i =>
    Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩)
  simp only [eulerNumber, Function.comp_apply] at he h0 ⊢
  simp only [key _ hR, key _ (hc _), add_div, mul_div_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  linear_combination (d : ℚ) * he + h0

end MarkedCover

end NormalSurfaces.SeifertClass
