/-
Signs of the classes of discs that are given by a map of the surface to the circle.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassTwist
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.PointLabels

/-!
# Characters of loops of discs

A map from a closed surface to the circle makes a character of the classes of discs.  On a class
from a common point to itself it is the parity of the winding of the map along the turns of the
class round the lower circles.  Conversely, signs of classes that multiply, and that are one on
constant domains, are those of a map up to signs of the ends.

## Main results

* `RefinedNotions.SignedNaturality.exists_disc_classTwist_of_even`: maps with even windings.
* `RefinedNotions.SignedNaturality.disc_classTwist_eq_of_hasTurns`: the sign of a loop.
* `RefinedNotions.SignedNaturality.exists_disc_eq_classTwist`: characters are those of maps.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Bruschlinsky
open FloerTheory.AbsoluteGrading FurtherProofs.FloerNaturality
open FloerAnalysis.Degeneration (Gen Cls)
open scoped Manifold Real

namespace RefinedNotions.SignedNaturality

open EdgeSigns

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S}

omit [Nonempty S] in
/-- **Maps with even windings** along the loops that both families have in common have signs that
are given by the ends. -/
theorem exists_disc_classTwist_of_even (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {W : C(S, Circle)} {A : Set (Fin d → Circle → S)}
    (hW : ∀ l ∈ windingSpan (range (range ∘ a)) ⊓ windingSpan (range (range ∘ b)),
      Even (l (cls W))) (haA : a ∈ A) (hbA : b ∉ A) : ∃ ε : Gen a b → ℤˣ,
    ∀ {x y : Gen a b} (φ : Cls a b x y), (classTwist W A).disc φ = ε x * ε y :=
  exists_sign_of_ends (fun φ ψ => ClassCharacter.disc_juxtapose _ φ ψ) fun φ φ' => by
    obtain ⟨l, hl, e⟩ := exists_winding_disc ha hb φ φ'
    rw [e W A haA hbA, Int.negOnePow_even _ (hW l hl), one_mul]

/-- **The sign of a loop of discs**: the parity of the winding along its turns. -/
theorem disc_classTwist_eq_of_hasTurns (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x : Gen a b} {φ : Cls a b x x} {f : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {p : Fin d → ℤ} (hp : HasTurns a b f p)
    (W : C(S, Circle)) {A : Set (Fin d → Circle → S)} (haA : a ∈ A) (hbA : b ∉ A) :
    (classTwist W A).disc φ = (circleSum a ha.continuous p (cls W)).negOnePow := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hπ := ModelDisk.neg_pi_div_two_le_pi_div_two
  obtain ⟨v, hv⟩ := exists_isBoundaryLift ha (u := u) (t₀ := -(π / 2)) (t₁ := π / 2)
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  -- the turns along the edge
  have hends : SymmetricProductSpace.mk (fun k => a k (Circle.exp (v k (π / 2)))) =
      SymmetricProductSpace.mk (fun k => a k (Circle.exp (v k (-(π / 2))))) := by
    rw [hv.2 _ (right_mem_Icc.2 hπ), hv.2 _ (left_mem_Icc.2 hπ),
      ModelDisk.exp_neg_pi_div_two_mul_I, ModelDisk.exp_pi_div_two_mul_I', diskExtension,
      diskExtension, dif_pos (by simp), dif_pos (by simp)]
    exact (hu.2.1 _ rfl).trans (hu.1 _ rfl).symm
  choose n hn using fun k => Circle.exp_eq_exp.1
    (congrFun ((isClosedEmbedding_mk_curves ha).injective hends) k)
  obtain rfl : n = p := HasTurns.unique ha hb hab (fun k θ hθ => by
    have := hasJump_lower ha hb hu hv (fun w hwa hwb => hasWindingAt_of_isDomain hu hf hwa hwb)
      k θ hθ
    rwa [hn k, DomainDetermines.crossCount_add_int_mul] at this) hp
  -- the angles
  obtain ⟨Θ, hΘ⟩ := Bubble.exists_angle_closedBall ((ClassExistence.productMap W).comp u)
  choose H hH using fun k => Circle.exists_lift (W.comp ⟨a k, ha.continuous k⟩)
  have hturn : Θ (arc true (-1) 1 1) = Θ (arc true (-1) 1 (-1)) +
      (circleSum a ha.continuous n (cls W) : ℤ) * (2 * π) := by
    have := Bubble.turn_eq_sum hπ hv hH hΘ (z₀ := arc true (-1) 1 (-1)) (z₁ := arc true (-1) 1 1)
      ((coe_arc_bottom (by norm_num) le_rfl).trans
        ModelDisk.exp_neg_pi_div_two_mul_I.symm)
      ((coe_arc_top le_rfl (by norm_num)).trans ModelDisk.exp_pi_div_two_mul_I'.symm)
    rw [circleSum_cls, Int.cast_sum, Finset.sum_mul]
    refine (sub_eq_iff_eq_add'.1 this).trans (congrArg _ (Finset.sum_congr rfl fun k _ => ?_))
    rw [hn, Circle.lift_add_int_mul (H k).continuous (hH k)]
    push_cast
    ring
  refine (congrArg₂ (· * ·) (edgeSign_edgeMap_of_mem (isEdge_disc true) haA hu hΘ)
    (edgeSign_edgeMap_of_notMem (isEdge_disc false) hbA _)).trans ?_
  rw [mul_one, hturn, halfSign_exp_add, mul_left_comm, Int.units_mul_self, mul_one]

/-- **Loops with given turns** round the lower circles, when these are turns of the upper ones. -/
theorem exists_loop_hasTurns {z : S} (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : Crosses a b) (x : Gen a b)
    {p : Fin d → ℤ}
    (hp : circleSum a ha.isCurveFamily.continuous p ∈ windingSpan (range (range ∘ b))) :
    ∃ (φ : Cls a b x x) (f : S → ℤ), IsDomain (range ∘ a) (range ∘ b) φ f ∧ HasTurns a b f p := by
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨φ, -, -⟩ := FloerTheory.TriangleEdges.exists_trivial_loop ha' hb' hab x.2
    obtain ⟨f, hf⟩ := exists_isDomain φ
    exact ⟨φ, f, hf, fun k => k.elim0⟩
  obtain ⟨q, hq⟩ := exists_circleSum_eq (fun k => (hb.1 k).isEmbedding) (neg_mem hp)
  obtain ⟨φ, hφ⟩ := FloerTheory.TriangleEdges.exists_loop_of_combination hS (by omega) ha' hb' x.2
    (p := p) (q := q) fun u => by
      simpa [circleSum_cls] using
        LinearMap.congr_fun ((add_comm _ _).trans (eq_neg_iff_add_eq_zero.1 hq)) (cls u)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact ⟨φ, f, hf, (hφ f hf).1⟩

section Character

variable {χ : ∀ {x y : Gen a b}, Cls a b x y → ℤˣ}
  (hmul : ∀ {x y w : Gen a b} (φ : Cls a b x y) (ψ : Cls a b y w),
    χ (x := x) (y := w) (juxtapose φ ψ) = χ φ * χ ψ)
include hmul

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Signs of classes that multiply are one on the constant class. -/
theorem sign_refl_eq_one (x : Gen a b) :
    χ (x := x) (y := x) ((WhitneyPath.classEquiv x.2 x.2).symm (.refl _)) = 1 := by
  have h : juxtapose ((WhitneyPath.classEquiv x.2 x.2).symm (.refl _))
      ((WhitneyPath.classEquiv x.2 x.2).symm (.refl _)) =
        (WhitneyPath.classEquiv x.2 x.2).symm (.refl _) := by
    rw [Equiv.eq_symm_apply, classEquiv_juxtapose x.2 x.2 x.2, Equiv.apply_symm_apply,
      Path.Homotopic.Quotient.trans_refl]
  exact mul_eq_left.1 ((hmul (x := x) (y := x) (w := x) _ _).symm.trans
    (congrArg (χ (x := x) (y := x)) h))

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Signs of classes that multiply agree on a class and its inverse. -/
theorem sign_eq_of_juxtapose {x y : Gen a b} {φ : Cls a b x y} {ψ : Cls a b y x}
    (h : juxtapose φ ψ = (WhitneyPath.classEquiv x.2 x.2).symm (.refl _)) : χ ψ = χ φ := by
  have := (hmul φ ψ).symm.trans ((congrArg (χ (x := x) (y := x)) h).trans (sign_refl_eq_one hmul x))
  exact mul_left_cancel (this.trans (Int.units_mul_self _).symm)

variable (hone : ∀ {x : Gen a b} (φ : Cls a b x x) {f : S → ℤ} {k : ℤ},
  IsDomain (range ∘ a) (range ∘ b) φ f → (∀ p ∈ offCurves (range ∘ a) (range ∘ b), f p = k) →
    χ φ = 1)
  {z : S} [CompactSpace S] (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
  (hb : IsAttachingFamily b z) (hab : Crosses a b)
include hone hS ha hb hab

/-- The sign of a loop of discs depends on its turns round the lower circles only. -/
theorem sign_eq_of_hasTurns {x : Gen a b} {φ φ' : Cls a b x x} {f f' : S → ℤ} {p : Fin d → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) (hp : HasTurns a b f p)
    (hf' : IsDomain (range ∘ a) (range ∘ b) φ' f') (hp' : HasTurns a b f' p) : χ φ = χ φ' := by
  have : ConnectedSpace S := hS.connectedSpace
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  obtain ⟨ψ, hψ, -, hd, -⟩ := exists_inverse_class ha' hb' hab x.2 x.2 φ'
  have hg := isDomain_juxtapose x.2 x.2 x.2 hf (hd f' hf')
  rw [← sub_eq_add_neg] at hg
  have hev := fun w hw => hg.eventually_eq ha' hb' (p := w) hw
  have h0 := hp.sub hp'
  rw [sub_self] at h0
  obtain ⟨-, q, -, hq⟩ := exists_hasTurns ha' hb' hg
  have hsum := h0.circleSum_add_eq_zero ha' hb' hab hev hq
  obtain ⟨δ, hδ, hd⟩ := FurtherProofs.GradingAgreement.exists_dual_system hS hb
  obtain ⟨v, hv, -⟩ := hd.exists_dual_classes hb hδ
  obtain rfl : q = 0 := funext fun k => by
    have := LinearMap.congr_fun hsum (v k)
    simpa [circleSum, LinearMap.sum_apply, hv] using this
  have key := hone _ hg fun w hw => eq_of_forall_hasJump_zero ha' hb' hab hev h0 hq hw
    (FloerTheory.mem_offCurves_of_notMem (fun k h => ha.2.2.2 (mem_iUnion.2 ⟨k, h⟩)) fun k h =>
      hb.2.2.2 (mem_iUnion.2 ⟨k, h⟩))
  rw [hmul (x := x) (y := x) (w := x), sign_eq_of_juxtapose hmul hψ] at key
  exact mul_right_cancel (key.trans (Int.units_mul_self _).symm)

/-- **Signs of loops that multiply** are those of a map to the circle. -/
theorem exists_forall_loop_eq (x : Gen a b) : ∃ W : C(S, Circle), ∀ (A : Set (Fin d → Circle → S)),
    a ∈ A → b ∉ A → ∀ φ : Cls a b x x, χ φ = (classTwist W A).disc φ := by
  have ha' := ha.isCurveFamily
  have hb' := hb.isCurveFamily
  let P : Submodule ℤ (Fin d → ℤ) := (windingSpan (range (range ∘ b))).comap
    (Fintype.linearCombination ℤ fun k => degree ⟨a k, ha'.continuous k⟩)
  choose φ f hf hp using fun p : P => exists_loop_hasTurns hS ha hb hab x p.2
  -- the signs of the loops with given turns, and a lift to the integers
  let s : P →+ Additive ℤˣ := AddMonoidHom.mk' (fun p => .ofMul (χ (φ p))) fun p q => by
    have := sign_eq_of_hasTurns hmul hone hS ha hb hab (hf (p + q)) (hp (p + q))
      (isDomain_juxtapose x.2 x.2 x.2 (hf p) (hf q)) ((hp p).add (hp q))
    exact congrArg Additive.ofMul (this.trans (hmul (x := x) (y := x) (w := x) _ _))
  let r : ℤ →+ Additive ℤˣ := AddMonoidHom.mk' (fun n => .ofMul n.negOnePow) fun m n =>
    congrArg Additive.ofMul (Int.negOnePow_add m n)
  have hr : Function.Surjective r.toIntLinearMap := fun u => by
    rcases Int.units_eq_one_or u.toMul with h | h
    · exact ⟨0, congrArg Additive.ofMul (Int.negOnePow_zero.trans h.symm)⟩
    · exact ⟨1, congrArg Additive.ofMul (Int.negOnePow_one.trans h.symm)⟩
  have : Module.Free ℤ P := Module.free_of_finite_type_torsion_free'
  obtain ⟨t, ht⟩ := Module.projective_lifting_property r.toIntLinearMap s.toIntLinearMap hr
  classical
  obtain ⟨κ, hκ⟩ := exists_forall_circleSum_eq hS ha hb
    (c := fun p => if h : p ∈ P then t ⟨p, h⟩ else 0) fun p q hp hq => by
      have hp' : p ∈ P := hp
      have hq' : q ∈ P := hq
      simp only [dif_pos hp', dif_pos hq', dif_pos (add_mem hp' hq')]
      exact map_add t ⟨p, hp'⟩ ⟨q, hq'⟩
  obtain ⟨W, rfl⟩ := cls_surjective κ
  refine ⟨W, fun A haA hbA ψ => ?_⟩
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨p, q, hp₁, hq⟩ := exists_hasTurns ha' hb' hg
  have hsum := hp₁.circleSum_add_eq_zero ha' hb' hab (fun w hw => hg.eventually_eq ha' hb' hw) hq
  have hmem : circleSum a ha'.continuous p ∈ windingSpan (range (range ∘ b)) :=
    eq_neg_of_add_eq_zero_left hsum ▸
      neg_mem (circleSum_mem_windingSpan (fun k => (hb.1 k).isEmbedding) q)
  have hpP : p ∈ P := hmem
  rw [disc_classTwist_eq_of_hasTurns ha' hb' hab hg hp₁ W haA hbA, hκ p hmem, dif_pos hpP,
    sign_eq_of_hasTurns hmul hone hS ha hb hab hg hp₁ (hf ⟨p, hpP⟩) (hp ⟨p, hpP⟩)]
  exact congrArg Additive.toMul (LinearMap.congr_fun ht ⟨p, hpP⟩).symm

/-- **Signs of classes that multiply** are those of a map to the circle, up to signs of the ends,
for points that are joined by discs. -/
theorem exists_disc_eq_classTwist {G : Set (Gen a b)}
    (hG : ∀ x ∈ G, ∀ y ∈ G, Nonempty (Cls a b x y)) :
    ∃ (W : C(S, Circle)) (ε : Gen a b → ℤˣ), ∀ (A : Set (Fin d → Circle → S)), a ∈ A → b ∉ A →
      ∀ x ∈ G, ∀ y ∈ G, ∀ φ : Cls a b x y, χ φ = ε x * ε y * (classTwist W A).disc φ := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨x₀, h₀⟩
  · exact ⟨1, 1, fun _ _ _ x hx => hx.elim⟩
  obtain ⟨W, hW⟩ := exists_forall_loop_eq hmul hone hS ha hb hab x₀
  let η := fun y (hy : y ∈ G) => (hG x₀ h₀ y hy).some
  refine ⟨W, fun y => if hy : y ∈ G then χ (η y hy) * (classTwist W {a}).disc (η y hy) else 1,
    fun A haA hbA x hx y hy φ => ?_⟩
  have hba : b ∉ ({a} : Set (Fin d → Circle → S)) := fun h => hbA (mem_singleton_iff.1 h ▸ haA)
  obtain ⟨ψ, hψ, -⟩ := exists_inverse_class ha.isCurveFamily hb.isCurveFamily hab x₀.2 y.2 (η y hy)
  have h := hW {a} rfl hba (juxtapose (juxtapose (η x hx) φ) ψ)
  have hmul' := fun {x y w : Gen a b} (φ : Cls a b x y) (ψ : Cls a b y w) =>
    (classTwist W {a}).disc_juxtapose φ ψ
  rw [hmul (x := x₀) (y := y) (w := x₀), hmul (x := x₀) (y := x) (w := y),
    sign_eq_of_juxtapose hmul hψ, hmul' (x := x₀) (y := y) (w := x₀),
    hmul' (x := x₀) (y := x) (w := y), sign_eq_of_juxtapose hmul' hψ] at h
  simp only [dif_pos hx, dif_pos hy]
  rw [disc_classTwist_congr (A := A) (B := {a}) (iff_of_true haA rfl)
    (iff_of_false hbA hba)]
  exact (by decide : ∀ p q r p' q' r' : ℤˣ, p * q * r = p' * q' * r' →
    q = p * p' * (r * r') * q') _ _ _ _ _ _ h

end Character

end RefinedNotions.SignedNaturality
