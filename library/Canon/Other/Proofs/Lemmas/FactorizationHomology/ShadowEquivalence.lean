import Canon.Other.Proofs.Lemmas.FactorizationHomology.DevelopedDiscs
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PointShadow
import Canon.Other.Proofs.Lemmas.Manifold.Plane.OrientationFamily
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscGerms
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Families of discs and families of framed points

On a surface with a developing map, a continuous map from families of discs to families of framed
points which takes the centres, and frames round discs by positive multiples of their factors,
induces an equivalence of fundamental groupoids: every loop of framed points is followed by small
round discs, and a loop of discs with null-homotopic shadow is straightened into round discs,
which follow the null homotopy.

## Main definitions

* `Canon.IsShadowFraming`

## Main results

* `Canon.IsShadowFraming.isEquivalence_map`
* `Canon.GluingPattern.isEquivalence_shadow`
-/

open Set Metric Function Filter Topology CategoryTheory
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} {r : ℕ} {D : C(S, ℂ)}

namespace FramedPoints

theorem continuous_fst (i : Fin r) : Continuous fun c : FramedPoints S r => (c.1 i).1 :=
  _root_.continuous_fst.comp ((continuous_apply i).comp continuous_subtype_val)

theorem continuous_snd (i : Fin r) : Continuous fun c : FramedPoints S r => (c.1 i).2 :=
  _root_.continuous_snd.comp ((continuous_apply i).comp continuous_subtype_val)

/-- Families with the same points and framings on the same rays are joined through such
families. -/
theorem joined_of_sameRay {a b : FramedPoints S r}
    (h : ∀ i, (b.1 i).1 = (a.1 i).1 ∧ ∃ c : ℝ, 0 < c ∧ (b.1 i).2 = c * (a.1 i).2) :
    Joined a b := by
  choose hx c hc hv using h
  refine ⟨{
    toFun := fun u => ⟨fun i => ((a.1 i).1, ((1 - (u : ℝ) + u * c i : ℝ) : ℂ) * (a.1 i).2), a.2.1,
      fun i => mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (a.2.2 i)⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    source' := Subtype.ext (funext fun i => Prod.ext rfl (by simp))
    target' := Subtype.ext (funext fun i => Prod.ext (hx i).symm (by simp [hv])) }⟩
  rcases u.2.1.eq_or_lt with e | e
  · simp [← e]
  · nlinarith [u.2.2, mul_pos e (hc i)]

/-- Paths with the same ends, the same points and framings on the same rays are homotopic. -/
theorem homotopic_of_sameRay {a b : FramedPoints S r} {p q : Path a b}
    (h : ∀ t i, ((q t).1 i).1 = ((p t).1 i).1 ∧
      ∃ c : ℝ, 0 < c ∧ ((q t).1 i).2 = c * ((p t).1 i).2) : p.Homotopic q := by
  choose hx c hc hv using h
  refine ⟨{
    toFun := fun z => ⟨fun i => (((p z.2).1 i).1,
        (1 - (z.1 : ℝ) : ℝ) * ((p z.2).1 i).2 + (z.1 : ℝ) * ((q z.2).1 i).2), (p z.2).2.1, ?_⟩
    continuous_toFun := ?_
    map_zero_left := fun t => Subtype.ext (funext fun i => Prod.ext rfl (by simp))
    map_one_left := fun t => Subtype.ext (funext fun i => Prod.ext (hx t i).symm (by simp))
    prop' := fun u t ht => ?_ }⟩
  · intro i
    dsimp only
    rw [hv, ← mul_assoc, ← add_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) ((p z.2).2.2 i)
    rcases z.1.2.1.eq_or_lt with e | e
    · simp [← e]
    · nlinarith [z.1.2.2, mul_pos e (hc z.2 i)]
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hp : ∀ {f : Path a b}, Continuous fun z : I × I => (f z.2).1 i := fun {f} =>
      (continuous_apply i).comp
        (continuous_subtype_val.comp (f.continuous.comp _root_.continuous_snd))
    exact hp.fst.prodMk ((Continuous.mul (by fun_prop) hp.snd).add
      (Continuous.mul (by fun_prop) hp.snd))
  · refine Subtype.ext (funext fun i => Prod.ext rfl ?_)
    have hpq : q t = p t := by
      rcases ht with rfl | rfl
      · rw [p.source, q.source]
      · rw [p.target, q.target]
    change ((1 - (u : ℝ) : ℝ) : ℂ) * _ + ((u : ℝ) : ℂ) * ((q t).1 i).2 = _
    rw [hpq]
    push_cast
    exact (by ring : (1 - ((u : ℝ) : ℂ)) * ((p t).1 i).2 + ((u : ℝ) : ℂ) * ((p t).1 i).2 =
      ((p t).1 i).2)

end FramedPoints

/-- A continuous map from families of discs to families of framed points which takes the centres
and frames discs that are round in the developed coordinate by positive multiples of their
factors. -/
structure IsShadowFraming (D : C(S, ℂ)) (φ : C(DiscEmbeddings o r, FramedPoints S r)) : Prop where
  point_eq : ∀ e i, ((φ e).1 i).1 = e.centres i
  framing_of_round : ∀ e x a, DiscEmbeddings.IsRoundAt D e x a →
    ∀ i, ∃ c : ℝ, 0 < c ∧ ((φ e).1 i).2 = c * a i

section Paths

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The two ends of a square with equal sides are loops conjugate by the side. -/
private theorem homotopic_conj_of_square {G : I → I → X}
    (hG : Continuous fun z : I × I => G z.1 z.2) {p : Path x x} {q : Path y y} (k : Path x y)
    (h0 : ∀ t, G 0 t = p t) (h1 : ∀ t, G 1 t = q t) (ha : ∀ u, G u 0 = k u)
    (hb : ∀ u, G u 1 = k u) : p.Homotopic (k.trans (q.trans k.symm)) := by
  have h : ((Path.refl x).trans (p.trans (Path.refl x))).Homotopic
      (k.trans (q.trans k.symm)) := by
    refine ⟨{
      toFun := fun z => G
        (projIcc 0 1 zero_le_one ((z.1 : ℝ) * min 1 (min (2 * (z.2 : ℝ)) (4 - 4 * (z.2 : ℝ)))))
        (projIcc 0 1 zero_le_one (4 * (z.2 : ℝ) - 2))
      continuous_toFun :=
        hG.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)).prodMk
          ((continuous_projIcc (h := zero_le_one (α := ℝ))).comp (by fun_prop)))
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun u t ht => ?_ }⟩
    · simp only [Icc.coe_zero, zero_mul, projIcc_left, Path.coe_toContinuousMap, Path.trans_apply,
        Path.refl_apply]
      split_ifs with h₁ h₂
      · rw [projIcc_of_le_left _ (by linarith)]
        exact (h0 0).trans p.source
      · exact (congrArg (G 0) (Subtype.ext (by
          rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]; ring))).trans (h0 _)
      · rw [projIcc_of_right_le _ (by linarith)]
        exact (h0 1).trans p.target
    · simp only [Icc.coe_one, one_mul, Path.coe_toContinuousMap, Path.trans_apply, Path.symm_apply,
        Function.comp_apply]
      split_ifs with h₁ h₂
      · rw [projIcc_of_le_left _ (by linarith : 4 * (t : ℝ) - 2 ≤ 0),
          min_eq_left (by linarith : 2 * (t : ℝ) ≤ 4 - 4 * t),
          min_eq_right (by linarith : 2 * (t : ℝ) ≤ 1)]
        exact (congrArg (G · 0) (Subtype.ext (by
          rw [projIcc_of_mem _ ⟨by linarith [t.2.1], by linarith⟩]))).trans (ha _)
      · rw [min_eq_left (le_min (by linarith) (by linarith)),
          projIcc_of_mem _ (show (1 : ℝ) ∈ Icc 0 1 by simp)]
        exact (congrArg (G 1) (Subtype.ext (by
          rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]; ring))).trans (h1 _)
      · rw [projIcc_of_right_le _ (by linarith : 1 ≤ 4 * (t : ℝ) - 2),
          min_eq_right (by linarith : (4 : ℝ) - 4 * t ≤ 2 * t),
          min_eq_right (by linarith : (4 : ℝ) - 4 * t ≤ 1)]
        exact (congrArg (G · 1) (Subtype.ext (by
          rw [projIcc_of_mem _ ⟨by linarith [t.2.2], by linarith⟩]
          simp only [unitInterval.coe_symm_eq]
          ring))).trans (hb _)
    · rcases ht with rfl | rfl
      · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.source]
        rw [show ((u : ℝ) * min 1 (min (2 * ((0 : I) : ℝ)) (4 - 4 * ((0 : I) : ℝ)))) = 0 by simp,
          projIcc_left, projIcc_of_le_left _ (by simp)]
        exact (h0 0).trans p.source
      · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.target]
        rw [show ((u : ℝ) * min 1 (min (2 * ((1 : I) : ℝ)) (4 - 4 * ((1 : I) : ℝ)))) = 0 by simp,
          projIcc_left, projIcc_of_right_le _ (by norm_num)]
        exact (h0 1).trans p.target
  exact ((((Path.Homotopic.refl _).hcomp ⟨Path.Homotopy.transRefl p⟩).trans
    ⟨Path.Homotopy.reflTrans p⟩).symm).trans h

/-- A loop which conjugates to a null-homotopic one is null-homotopic. -/
private theorem homotopic_refl_of_conj {p : Path x x} {q : Path y y} {k : Path x y}
    (h : p.Homotopic (k.trans (q.trans k.symm))) (hp : p.Homotopic (Path.refl x)) :
    q.Homotopic (Path.refl y) := by
  have e : FundamentalGroupoid.fromPath (.mk k) ≫ FundamentalGroupoid.fromPath (.mk q) ≫
      inv (FundamentalGroupoid.fromPath (.mk k)) = 𝟙 _ := by
    rw [← Groupoid.inv_eq_inv]
    exact Quotient.sound (h.symm.trans hp)
  rw [← FundamentalGroupoid.fromPath_eq_iff_homotopic]
  change FundamentalGroupoid.fromPath (.mk q) = 𝟙 _
  simpa using congrArg (fun f => inv (FundamentalGroupoid.fromPath (.mk k)) ≫ f ≫
    FundamentalGroupoid.fromPath (.mk k)) e

/-- A conjugate of a null-homotopic loop is null-homotopic. -/
private theorem homotopic_refl_conj {p : Path x x} {q : Path y y} {k : Path x y}
    (h : p.Homotopic (k.trans (q.trans k.symm))) (hq : q.Homotopic (Path.refl y)) :
    p.Homotopic (Path.refl x) :=
  h.trans (((Path.Homotopic.refl k).hcomp
    ((hq.hcomp (Path.Homotopic.refl _)).trans ⟨Path.Homotopy.reflTrans _⟩)).trans
      ⟨(Path.Homotopy.reflTransSymm k).symm⟩)

end Paths

namespace IsShadowFraming

variable [T2Space S] {φ : C(DiscEmbeddings o r, FramedPoints S r)}
  (hD : IsDevelopingMap o D) (hσ : IsShadowFraming D φ)

omit [T2Space S] in
/-- A linear map is orientation preserving. -/
private theorem isPositive_mul {a : ℂ} (ha : a ≠ 0) (p : ℂ) :
    IsPlaneOrientationPreservingAt (fun z => a * z) p :=
  (isPlaneOrientationPreservingAt_affine ha 0 p).congr (.of_forall fun z => by simp)

include hD in
/-- Small round discs with prescribed directions follow a compact family of framed points. -/
private theorem exists_round_family {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (γ : C(T, FramedPoints S r)) :
    ∃ R : ℝ, 0 < R ∧ ∀ ρ : Fin r → T → ℝ, (∀ i, Continuous (ρ i)) →
      (∀ i t, ρ i t ∈ Ioo 0 R) → ∃ E : C(T, DiscEmbeddings o r), ∀ t,
        (E t).IsRoundAt D (fun i => ((γ t).1 i).1)
          fun i => (ρ i t : ℂ) * (((γ t).1 i).2 / ‖((γ t).1 i).2‖) := by
  obtain ⟨W⟩ := exists_sheets hD.isLocalHomeomorph (c := fun t i => ((γ t).1 i).1)
    (fun i => (FramedPoints.continuous_fst i).comp γ.continuous) fun t => (γ t).2.1
  refine ⟨W.radius, W.radius_pos, fun ρ hρ hρ' => ?_⟩
  have hw : ∀ i t, ‖(ρ i t : ℂ) * (((γ t).1 i).2 / ‖((γ t).1 i).2‖)‖ = ρ i t := fun i t => by
    rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hρ' i t).1.le,
      norm_norm, div_self (norm_ne_zero_iff.2 ((γ t).2.2 i)), mul_one]
  have hw0 : ∀ i t, (ρ i t : ℂ) * (((γ t).1 i).2 / ‖((γ t).1 i).2‖) ≠ 0 := fun i t =>
    norm_ne_zero_iff.1 ((hw i t).symm ▸ (hρ' i t).1.ne')
  obtain ⟨E, hE⟩ := hD.exists_discFamily W (ContinuousMap.id T)
    (fun i p => (ρ i p.1 : ℂ) * (((γ p.1).1 i).2 / ‖((γ p.1).1 i).2‖) * p.2)
    (fun i => by
      have hv := (FramedPoints.continuous_snd i).comp γ.continuous
      refine (Continuous.mul ?_ _root_.continuous_snd).continuousOn
      exact (((Complex.continuous_ofReal.comp (hρ i)).mul (hv.div
        (Complex.continuous_ofReal.comp hv.norm) fun t => Complex.ofReal_ne_zero.2
          (norm_ne_zero_iff.2 ((γ t).2.2 i)))).comp _root_.continuous_fst))
    (fun i t => (mul_right_injective₀ (hw0 i t)).injOn) (fun i t => by simp)
    (fun i t z hz => by
      rw [mem_ball_zero_iff, norm_mul, hw]
      nlinarith [(hρ' i t).1, (hρ' i t).2, mem_ball_zero_iff.1 hz])
    (fun i t z _ => isPositive_mul (hw0 i t) z)
  exact ⟨E, hE⟩

include hD hσ in
/-- Every family of framed points is joined to the shadow of round discs. -/
private theorem exists_round_joined (c : FramedPoints S r) :
    ∃ (e : DiscEmbeddings o r) (x : Fin r → S) (a : Fin r → ℂ),
      e.IsRoundAt D x a ∧ Joined (φ e) c := by
  obtain ⟨R, hR, hfam⟩ := exists_round_family hD (ContinuousMap.const Unit c)
  obtain ⟨E, hE⟩ := hfam (fun _ _ => R / 2) (fun _ => continuous_const) fun _ _ =>
    ⟨half_pos hR, half_lt_self hR⟩
  refine ⟨E (), _, _, hE (), FramedPoints.joined_of_sameRay fun i => ⟨?_, ?_⟩⟩
  · rw [hσ.point_eq, (hE () i).1]
    rfl
  · obtain ⟨k, hk, hk'⟩ := hσ.framing_of_round _ _ _ (hE ()) i
    have hn : 0 < ‖(c.1 i).2‖ := norm_pos_iff.2 (c.2.2 i)
    refine ⟨‖(c.1 i).2‖ / (k * (R / 2)), by positivity, ?_⟩
    rw [hk']
    simp only [ContinuousMap.const_apply]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hn.ne', Complex.ofReal_ne_zero.2 hk.ne',
      Complex.ofReal_ne_zero.2 (half_pos hR).ne']
    rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hR.ne')]

omit [T2Space S] in
/-- The factor of a shrink along the unit interval. -/
private theorem shrinkFactor_mem {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (u : I) :
    1 - (u : ℝ) + u * ρ ∈ Ioc (0 : ℝ) 1 := by
  constructor
  · rcases u.2.1.eq_or_lt with e | e
    · simp [← e]
    · nlinarith [u.2.2, mul_pos e hρ.1]
  · nlinarith [u.2.1, mul_nonneg u.2.1 (sub_nonneg.2 hρ.2)]

omit [T2Space S] in
/-- A loop of discs shrunk by a factor is conjugate to it along the shrink of its base, whose discs
are round when the base is. -/
private theorem exists_shrink_loop {e₀ : DiscEmbeddings o r} {x : Fin r → S} {a : Fin r → ℂ}
    (h₀ : e₀.IsRoundAt D x a) (ℓ : Path e₀ e₀) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    ∃ (e₁ : DiscEmbeddings o r) (k : Path e₀ e₁) (q : Path e₁ e₁),
      ℓ.Homotopic (k.trans (q.trans k.symm)) ∧
      (∀ u, (k u).IsRoundAt D x fun i => ((1 - (u : ℝ) + u * ρ : ℝ) : ℂ) * a i) ∧
      ∀ t i (z : PlaneDisc), (q t).1 (i, z) = (ℓ t).discMap i (ρ * z) := by
  obtain ⟨g, hg⟩ := DiscEmbeddings.exists_shrink
    ((⟨ℓ, ℓ.continuous⟩ : C(I, DiscEmbeddings o r)).comp ContinuousMap.snd)
    (s := fun p : I × I => 1 - (p.1 : ℝ) + p.1 * ρ) (by fun_prop)
    fun p => shrinkFactor_mem hρ p.1
  have hext : ∀ {e e' : DiscEmbeddings o r},
      (∀ i (z : PlaneDisc), e.1 (i, z) = e'.1 (i, z)) → e = e' := fun h =>
    Subtype.ext (ContinuousMap.ext fun p => h p.1 p.2)
  have hg0 : ∀ t, g (0, t) = ℓ t := fun t => hext fun i z => by
    rw [hg]
    simp [DiscEmbeddings.discMap_coe]
  have hside : ∀ u, g (u, 1) = g (u, 0) := fun u => hext fun i z => by
    rw [hg, hg]
    simp
  have hround : ∀ u, (g (u, 0)).IsRoundAt D x fun i => ((1 - (u : ℝ) + u * ρ : ℝ) : ℂ) * a i :=
    fun u => h₀.of_shrink (shrinkFactor_mem hρ u) fun i z => by
      rw [hg]
      simp
  refine ⟨g (1, 0),
    { toFun := fun u => g (u, 0)
      continuous_toFun := g.continuous.comp (by fun_prop)
      source' := (hg0 0).trans ℓ.source
      target' := rfl },
    { toFun := fun t => g (1, t)
      continuous_toFun := g.continuous.comp (by fun_prop)
      source' := rfl
      target' := hside 1 },
    homotopic_conj_of_square (G := fun u t => g (u, t)) g.continuous _ hg0 (fun _ => rfl)
      (fun _ => rfl) hside, hround, fun t i z => ?_⟩
  change (g (1, t)).1 (i, z) = _
  rw [hg]
  simp

include hD hσ in
/-- A loop of round discs with null-homotopic shadow is null-homotopic. -/
private theorem homotopic_refl_of_round {e₀ : DiscEmbeddings o r} (ℓ : Path e₀ e₀)
    {x : I → Fin r → S} {a : I → Fin r → ℂ} (ha : ∀ i, Continuous fun t => a t i)
    (ha0 : ∀ t i, a t i ≠ 0) (hℓ : ∀ t, (ℓ t).IsRoundAt D (x t) (a t))
    (h : (ℓ.map φ.continuous).Homotopic (Path.refl (φ e₀))) : ℓ.Homotopic (Path.refl e₀) := by
  have h₀ : e₀.IsRoundAt D (x 0) (a 0) := by simpa using hℓ 0
  have he₁ : e₀.IsRoundAt D (x 1) (a 1) := by simpa using hℓ 1
  obtain ⟨Γ⟩ := h
  obtain ⟨R, hR, hfam⟩ := exists_round_family hD (⟨fun p => Γ p, Γ.continuous⟩ :
    C(I × I, FramedPoints S r))
  choose M hM using fun i => (isCompact_univ (X := I)).exists_bound_of_continuousOn
    (ha i).continuousOn
  have hM0 : 0 ≤ ∑ i, |M i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  set ε := min 1 (R / (∑ i, |M i| + 1))
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hsmall : ∀ t i, ε * ‖a t i‖ < R := fun t i => by
    have h1 : ‖a t i‖ < ∑ i, |M i| + 1 := lt_add_of_le_of_pos ((hM i t (mem_univ t)).trans
      ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (M i))
        (Finset.mem_univ i)))) one_pos
    calc ε * ‖a t i‖ < ε * (∑ i, |M i| + 1) := mul_lt_mul_of_pos_left h1 hε.1
      _ ≤ R / (∑ i, |M i| + 1) * (∑ i, |M i| + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = R := div_mul_cancel₀ _ (by positivity)
  have hρm : ∀ i (p : I × I),
      (1 - (p.1 : ℝ)) * (ε * ‖a p.2 i‖) + p.1 * (ε * ‖a 0 i‖) ∈ Ioo 0 R := fun i p =>
    convex_Ioo 0 R ⟨mul_pos hε.1 (norm_pos_iff.2 (ha0 _ _)), hsmall _ _⟩
      ⟨mul_pos hε.1 (norm_pos_iff.2 (ha0 _ _)), hsmall _ _⟩ (by linarith [p.1.2.2]) p.1.2.1
      (sub_add_cancel 1 _)
  obtain ⟨E, hE⟩ := hfam (fun i p => (1 - (p.1 : ℝ)) * (ε * ‖a p.2 i‖) + p.1 * (ε * ‖a 0 i‖))
    (fun i => by have := ha i; fun_prop) hρm
  obtain ⟨e₁, k, q, hkq, hk, hq⟩ := exists_shrink_loop h₀ ℓ hε
  refine homotopic_refl_conj hkq ?_
  -- the framings read from round discs
  have hdir : ∀ {e : DiscEmbeddings o r} {y : Fin r → S} {b : Fin r → ℂ}, e.IsRoundAt D y b →
      (∀ i, b i ≠ 0) → ∀ i (s : ℝ), (((s * ‖b i‖ : ℝ)) : ℂ) *
        (((φ e).1 i).2 / ‖((φ e).1 i).2‖) = s * b i := fun {e y b} he hb i s => by
    obtain ⟨c, hc, hc'⟩ := hσ.framing_of_round e y b he i
    rw [hc', norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hc.ne',
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hb i))]
  have hbase : e₁.IsRoundAt D (x 0) fun i => (ε : ℂ) * a 0 i := by simpa using hk 1
  have hend : ∀ p : I × I, p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1 → E p = e₁ := fun p hp => by
    refine (hE p).eq hD.isLocalHomeomorph ?_
    have hΓ : Γ p = φ e₀ := by
      rcases hp with h | h | h <;> obtain ⟨u, t⟩ := p <;> simp only at h <;> subst h
      exacts [Γ.apply_one t, Γ.source u, Γ.target u]
    have hval : ∀ i, (1 - (p.1 : ℝ)) * (ε * ‖a p.2 i‖) + p.1 * (ε * ‖a 0 i‖) = ε * ‖a 0 i‖ :=
      fun i => by
        rcases hp with h | h | h <;> rw [h]
        · simp
        · ring
        · rw [show a 1 = a 0 from he₁.factor_eq h₀]; ring
    intro i
    change e₁.centres i = ((Γ p).1 i).1 ∧
      ∀ z : PlaneDisc, D (e₁.1 (i, z)) = D ((Γ p).1 i).1 + _ * z
    simp only [ContinuousMap.coe_mk, hval, hΓ, hσ.point_eq, (h₀ i).1, hdir h₀ (ha0 0) i ε]
    exact hbase i
  have hstart : ∀ t, E (0, t) = q t := fun t => by
    refine (hE (0, t)).eq hD.isLocalHomeomorph ?_
    have hqt := (hℓ t).of_shrink hε (e' := q t) (hq t)
    intro i
    change (q t).centres i = ((Γ (0, t)).1 i).1 ∧
      ∀ z : PlaneDisc, D ((q t).1 (i, z)) = D ((Γ (0, t)).1 i).1 + _ * z
    simp only [ContinuousMap.coe_mk, Γ.apply_zero, Path.coe_toContinuousMap, Path.map_coe,
      Function.comp_apply, Icc.coe_zero,
      sub_zero, one_mul, zero_mul, add_zero, hσ.point_eq, (hℓ t i).1,
      hdir (hℓ t) (ha0 t) i ε]
    exact hqt i
  exact ⟨{
    toFun := fun p => E p
    continuous_toFun := E.continuous
    map_zero_left := hstart
    map_one_left := fun t => hend (1, t) (.inl rfl)
    prop' := fun u t ht => by
      rcases ht with rfl | rfl
      · exact (hend (u, 0) (.inr (.inl rfl))).trans q.source.symm
      · exact (hend (u, 1) (.inr (.inr rfl))).trans q.target.symm }⟩

include hD in
/-- A loop of small discs at round ones is homotopic to a loop of round discs. -/
private theorem exists_round_homotopic {e₁ : DiscEmbeddings o r} {x₁ : Fin r → S}
    {a₁ : Fin r → ℂ} (h₁ : e₁.IsRoundAt D x₁ a₁) (q : Path e₁ e₁) (f : Fin r → I → ℂ → ℂ)
    {c : I → Fin r → S} (W : Sheets D c) (hcq : ∀ t i, (q t).centres i = c t i)
    (hfc : ∀ i, ContinuousOn (fun p : I × ℂ => f i p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hfi : ∀ i t, InjOn (f i t) (closedBall 0 1)) (hf0 : ∀ i t, f i t 0 = 0)
    (hfb : ∀ i t, MapsTo (f i t) (closedBall 0 1) (closedBall 0 (W.radius / 2)))
    (hfq : ∀ i t (z : PlaneDisc), D ((q t).1 (i, z)) = D (c t i) + f i t z) :
    ∃ (q' : Path e₁ e₁) (x : I → Fin r → S) (a : I → Fin r → ℂ),
      (∀ i, Continuous fun t => a t i) ∧ (∀ t i, a t i ≠ 0) ∧
      (∀ t, (q' t).IsRoundAt D (x t) (a t)) ∧ q.Homotopic q' := by
  have hlin : ∀ i (t : I), q t = e₁ → IsLinearOnDisc (f i t) (a₁ i) := fun i t ht z hz => by
    have := hfq i t ⟨z, hz⟩
    rw [← hcq, ht, (h₁ i).2, (h₁ i).1] at this
    exact (add_left_cancel this).symm
  choose a hac ha0 H hH hH0 hH1 hHl hHb using fun i =>
    exists_discFamiliesHomotopic_linear (hfc i) (hfi i) (hf0 i) (hlin i 0 q.source)
  have hHp : ∀ i (p : I × I), ∀ z ∈ ball (0 : ℂ) 1,
      IsPlaneOrientationPreservingAt (H i p.1 p.2) z := fun i p z hz => by
    have hpos : 0 < (1 - ‖z‖) / 2 := by linarith [mem_ball_zero_iff.1 hz]
    have hsub : closedBall z ((1 - ‖z‖) / 2) ⊆ ball (0 : ℂ) 1 := fun w hw => by
      have := norm_le_norm_add_norm_sub' w z
      rw [mem_closedBall, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      linarith
    refine isPlaneOrientationPreservingAt_of_family (H := fun u : I => H i u p.2) (a := 1) hpos
      ((hH i).continuousOn.comp (f := fun w : I × ℂ => (((w.1, p.2) : I × I), w.2))
        (by fun_prop) fun w hw => ⟨mem_univ _, hsub hw.2⟩)
      (fun u => ((hH i).injOn (u, p.2)).mono hsub) ?_
    refine (isPositive_mul (ha0 i p.2) z).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hH1 i p.2 hw).symm
  obtain ⟨E, hE⟩ := hD.exists_discFamily (X := I × I) W ContinuousMap.snd
    (fun i p => H i p.1.1 p.1.2 p.2) (fun i => (hH i).continuousOn) (fun i p => (hH i).injOn p)
    (fun i p => (hH i).apply_zero p)
    (fun i p z hz => closedBall_subset_ball (half_lt_self W.radius_pos)
      (hHb i _ p.1.2 p.2 _ (hfb i p.2) hz))
    hHp
  have hend : ∀ u t, q t = e₁ → E (u, t) = e₁ := fun u t ht =>
    DiscEmbeddings.eq_of_develop_eq hD.isLocalHomeomorph
      (fun i => ((hE (u, t) i).1).trans
        ((hcq t i).symm.trans (congrArg (fun e => DiscEmbeddings.centres e i) ht)))
      fun i z => by
        rw [(hE (u, t) i).2, (h₁ i).2, show (ContinuousMap.snd (u, t) : I) = t from rfl, ← hcq, ht,
          (h₁ i).1]
        exact congrArg _ (hHl i _ u.2 t _ (hlin i t ht) z.2)
  let q' : Path e₁ e₁ :=
    { toFun := fun t => E (1, t)
      continuous_toFun := E.continuous.comp (by fun_prop)
      source' := hend 1 0 q.source
      target' := hend 1 1 q.target }
  refine ⟨q', c, fun t i => a i t, hac, fun t i => ha0 i t,
    fun t i => ⟨(hE (1, t) i).1, fun z => ?_⟩, ⟨{
      toFun := fun p => E p
      continuous_toFun := E.continuous
      map_zero_left := fun t => DiscEmbeddings.eq_of_develop_eq hD.isLocalHomeomorph
        (fun i => (hE (0, t) i).1.trans (hcq t i).symm) fun i z => by
          rw [(hE (0, t) i).2, Path.coe_toContinuousMap, hfq]
          exact congrArg _ (hH0 i t z.2)
      map_one_left := fun t => rfl
      prop' := fun u t ht => by
        rcases ht with rfl | rfl
        · exact (hend u 0 q.source).trans q.source.symm
        · exact (hend u 1 q.target).trans q.target.symm }⟩⟩
  change D ((E (1, t)).1 (i, z)) = _
  rw [(hE (1, t) i).2]
  exact congrArg _ (hH1 i t z.2)

include hD hσ in
/-- A loop at round discs with null-homotopic shadow is null-homotopic. -/
private theorem homotopic_refl {e₀ : DiscEmbeddings o r} {x : Fin r → S} {a : Fin r → ℂ}
    (h₀ : e₀.IsRoundAt D x a) (ℓ : Path e₀ e₀)
    (h : (ℓ.map φ.continuous).Homotopic (Path.refl (φ e₀))) : ℓ.Homotopic (Path.refl e₀) := by
  let L : C(I, DiscEmbeddings o r) := ⟨ℓ, ℓ.continuous⟩
  have hcc : ∀ i, Continuous fun t => (ℓ t).centres i := fun i =>
    ((DiscEmbeddings.continuousOn_uncurry_discMap L i).comp_continuous
      (continuous_id.prodMk continuous_const)
      fun t => ⟨mem_univ _, mem_ball_self one_pos⟩).congr fun t => (ℓ t).discMap_zero i
  obtain ⟨W⟩ := exists_sheets hD.isLocalHomeomorph (c := fun t i => (ℓ t).centres i) hcc
    fun t => (ℓ t).injective_centres
  have hev : ∀ᶠ w : ℂ in 𝓝 0, ∀ t ∈ (univ : Set I), w ∈ ball (0 : ℂ) 1 ∧ ∀ i,
      D ((ℓ t).discMap i w) - D ((ℓ t).centres i) ∈ ball 0 (W.radius / 2) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
    refine ((isOpen_ball.preimage _root_.continuous_fst).eventually_mem
      (mem_ball_self one_pos)).and (eventually_all.2 fun i => ?_)
    have hd : ContinuousAt (fun p : I × ℂ => (ℓ p.1).discMap i p.2) (t, 0) :=
      (DiscEmbeddings.continuousOn_uncurry_discMap L i).continuousAt
        (prod_mem_nhds univ_mem (ball_mem_nhds 0 one_pos))
    have hc : ContinuousAt (fun p : ℂ × I => D ((ℓ p.2).discMap i p.1) - D ((ℓ p.2).centres i))
        (0, t) :=
      (D.continuous.continuousAt.comp (x := ((0 : ℂ), t))
        (hd.comp (f := fun p : ℂ × I => (p.2, p.1)) (x := ((0 : ℂ), t))
          continuous_swap.continuousAt)).sub
        ((D.continuous.comp ((hcc i).comp _root_.continuous_snd)).continuousAt)
    exact hc.eventually_mem (isOpen_ball.mem_nhds
      (by simp [DiscEmbeddings.discMap_zero, half_pos W.radius_pos]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ρ := min (δ / 2) (1 / 2)
  have hρ : ρ ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδ) one_half_pos, (min_le_right _ _).trans one_half_lt_one.le⟩
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t, (ρ : ℂ) * z ∈ ball (0 : ℂ) 1 ∧ ∀ i,
      D ((ℓ t).discMap i (ρ * z)) - D ((ℓ t).centres i) ∈ ball 0 (W.radius / 2) :=
    fun z hz t => hball (by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      nlinarith [min_le_left (δ / 2) (1 / 2 : ℝ), mem_closedBall_zero_iff.1 hz, hρ.1])
        t (mem_univ t)
  let f : Fin r → I → ℂ → ℂ := fun i t z =>
    D ((ℓ t).discMap i (ρ * z)) - D ((ℓ t).centres i)
  have hfi : ∀ i t, InjOn (f i t) (closedBall 0 1) := fun i t => by
    have hg : ContinuousOn (fun z => (ℓ t).discMap i (ρ * z)) (closedBall 0 1) :=
      ((ℓ t).continuousOn_discMap i).comp (by fun_prop) fun z hz => (hmem z hz t).1
    have hlift : EqOn (fun z => W.sheet i (t, f i t z)) (fun z => (ℓ t).discMap i (ρ * z))
        (closedBall 0 1) := by
      refine eqOn_of_develop_eq hD.isLocalHomeomorph (convex_closedBall (0 : ℂ) 1).isPreconnected
        ((W.continuousOn_sheet i).comp (continuousOn_const.prodMk
          ((D.continuous.comp_continuousOn hg).sub continuousOn_const)) fun z hz => ⟨mem_univ _,
            ball_subset_ball (half_le_self W.radius_pos.le) ((hmem z hz t).2 i)⟩) hg
        (fun z hz => ?_) (mem_closedBall_self zero_le_one) ?_
      · rw [W.develop_sheet i t _ (ball_subset_ball (half_le_self W.radius_pos.le)
          ((hmem z hz t).2 i)), add_sub_cancel]
      · simp [f, DiscEmbeddings.discMap_zero, W.sheet_zero]
    intro z hz w hw e
    have := (hlift hz).symm.trans ((congrArg (fun v => W.sheet i (t, v)) e).trans (hlift hw))
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ.1.ne')
      ((ℓ t).injOn_discMap i (hmem z hz t).1 (hmem w hw t).1 this)
  obtain ⟨e₁, k, q, hkq, hk, hq⟩ := exists_shrink_loop h₀ ℓ hρ
  have hqc : ∀ t i, (q t).centres i = (ℓ t).centres i := fun t i => by
    change (q t).1 (i, planeDiscCentre) = _
    rw [hq, show ((planeDiscCentre : PlaneDisc) : ℂ) = 0 from rfl, mul_zero,
      DiscEmbeddings.discMap_zero]
  refine homotopic_refl_conj hkq ?_
  have hnull : (q.map φ.continuous).Homotopic (Path.refl (φ e₁)) :=
    homotopic_refl_of_conj (k := k.map φ.continuous)
      (by simpa [Path.map_trans, Path.map_symm] using hkq.map φ) h
  have hbase : e₁.IsRoundAt D x fun i => (ρ : ℂ) * a i := by simpa using hk 1
  obtain ⟨q', y, b, hb, hb0, hround, hqq'⟩ := exists_round_homotopic hD hbase q f W hqc
    (fun i => ((D.continuous.comp_continuousOn
      ((DiscEmbeddings.continuousOn_uncurry_discMap L i).comp
        (f := fun p : I × ℂ => (p.1, (ρ : ℂ) * p.2)) (by fun_prop)
        fun p hp => ⟨mem_univ _, (hmem _ hp.2 p.1).1⟩))).sub
      (D.continuous.comp ((hcc i).comp _root_.continuous_fst)).continuousOn)
    hfi (fun i t => by simp [f, DiscEmbeddings.discMap_zero])
    (fun i t z hz => ball_subset_closedBall ((hmem z hz t).2 i))
    (fun i t z => by rw [hq, add_sub_cancel])
  exact hqq'.trans (homotopic_refl_of_round hD hσ q' hb hb0 hround
    ((hqq'.map φ).symm.trans hnull))

include hD hσ in
/-- Every loop at the shadow of round discs is the shadow of a loop of discs. -/
private theorem exists_loop {e₀ : DiscEmbeddings o r} {x : Fin r → S} {a : Fin r → ℂ}
    (h₀ : e₀.IsRoundAt D x a) (γ : Path (φ e₀) (φ e₀)) :
    ∃ ℓ : Path e₀ e₀, (ℓ.map φ.continuous).Homotopic γ := by
  have ha0 : ∀ i, a i ≠ 0 := fun i h => by
    obtain ⟨c, -, hc⟩ := hσ.framing_of_round _ _ _ h₀ i
    exact (φ e₀).2.2 i (by rw [hc, h, mul_zero])
  obtain ⟨R, hR, hfam⟩ := exists_round_family hD ⟨γ, γ.continuous⟩
  set ε := min 1 (R / (∑ i, ‖a i‖ + 1))
  have hM0 : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hsmall : ∀ i, ε * ‖a i‖ < R := fun i => by
    have h1 : ‖a i‖ < ∑ i, ‖a i‖ + 1 := lt_add_of_le_of_pos
      (Finset.single_le_sum (fun i _ => norm_nonneg (a i)) (Finset.mem_univ i)) one_pos
    calc ε * ‖a i‖ < ε * (∑ i, ‖a i‖ + 1) := mul_lt_mul_of_pos_left h1 hε.1
      _ ≤ R / (∑ i, ‖a i‖ + 1) * (∑ i, ‖a i‖ + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = R := div_mul_cancel₀ _ (by positivity)
  obtain ⟨E, hE⟩ := hfam (fun i _ => ε * ‖a i‖) (fun i => continuous_const)
    fun i t => ⟨mul_pos hε.1 (norm_pos_iff.2 (ha0 i)), hsmall i⟩
  obtain ⟨e₁, k, -, -, hk, -⟩ := exists_shrink_loop h₀ (Path.refl e₀) hε
  have hbase : e₁.IsRoundAt D x fun i => (ε : ℂ) * a i := by simpa using hk 1
  have hend : ∀ t, γ t = φ e₀ → E t = e₁ := fun t ht => by
    refine (hE t).eq hD.isLocalHomeomorph fun i => ?_
    change e₁.centres i = ((γ t).1 i).1 ∧ ∀ z : PlaneDisc, D (e₁.1 (i, z)) = D ((γ t).1 i).1 + _ * z
    obtain ⟨c, hc, hc'⟩ := hσ.framing_of_round _ _ _ h₀ i
    have hv : ((ε * ‖a i‖ : ℝ) : ℂ) * (((γ t).1 i).2 / ‖((γ t).1 i).2‖) = ε * a i := by
      rw [ht, hc', norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 hc.ne',
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (ha0 i))]
    simp only [ContinuousMap.coe_mk, hv]
    rw [ht, hσ.point_eq, (h₀ i).1]
    exact hbase i
  let q : Path e₁ e₁ :=
    { toFun := fun t => E t
      continuous_toFun := E.continuous
      source' := hend 0 γ.source
      target' := hend 1 γ.target }
  refine ⟨k.trans (q.trans k.symm), ((FramedPoints.homotopic_of_sameRay fun t i => ?_).symm.trans
    ((((Path.Homotopic.refl _).hcomp ⟨Path.Homotopy.transRefl γ⟩).trans
      ⟨Path.Homotopy.reflTrans γ⟩)) :)⟩
  have hshadow : ∀ {e : DiscEmbeddings o r} {y : Fin r → S} {b : Fin r → ℂ} {c : FramedPoints S r}
      , e.IsRoundAt D y b → y i = (c.1 i).1 → (∃ s : ℝ, 0 < s ∧ b i = s * (c.1 i).2) →
      ((φ e).1 i).1 = (c.1 i).1 ∧ ∃ c' : ℝ, 0 < c' ∧ ((φ e).1 i).2 = c' * (c.1 i).2 :=
    fun {e y b c} he hy ⟨s, hs, hb⟩ => by
      obtain ⟨k, hk, hk'⟩ := hσ.framing_of_round e y b he i
      exact ⟨by rw [hσ.point_eq, (he i).1, hy], k * s, mul_pos hk hs,
        by rw [hk', hb]; push_cast; ring⟩
  obtain ⟨c₀, hc₀, hc₀'⟩ := hσ.framing_of_round _ _ _ h₀ i
  have hx : x i = ((φ e₀).1 i).1 := by rw [hσ.point_eq, (h₀ i).1]
  have hk' : ∀ u : I, ((1 - (u : ℝ) + u * ε : ℝ) : ℂ) * a i =
      ((1 - (u : ℝ) + u * ε) / c₀ : ℝ) * ((φ e₀).1 i).2 := fun u => by
    rw [hc₀']
    push_cast
    field_simp [Complex.ofReal_ne_zero.2 hc₀.ne']
  have hmid : ∀ u, ((φ (E u)).1 i).1 = ((γ u).1 i).1 ∧
      ∃ c' : ℝ, 0 < c' ∧ ((φ (E u)).1 i).2 = c' * ((γ u).1 i).2 := fun u =>
    hshadow (hE u) rfl ⟨ε * ‖a i‖ / ‖((γ u).1 i).2‖,
      div_pos (mul_pos hε.1 (norm_pos_iff.2 (ha0 i))) (norm_pos_iff.2 ((γ u).2.2 i)), by
        simp only [ContinuousMap.coe_mk]
        push_cast
        ring⟩
  simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.refl_apply, Path.symm_apply]
  split_ifs
  · exact hshadow (hk _) hx ⟨_, div_pos (shrinkFactor_mem hε _).1 hc₀, hk' _⟩
  · exact hmid _
  · exact hshadow (hk _) hx ⟨_, div_pos (shrinkFactor_mem hε _).1 hc₀, hk' _⟩

include hD hσ in
/-- A framing of the discs on a connected surface induces an equivalence of fundamental
groupoids. -/
theorem isEquivalence_map [ConnectedSpace S] :
    (FundamentalGroupoid.map φ).IsEquivalence := by
  have := pathConnectedSpace_discEmbeddings hD.manifoldInterior_eq o r
  obtain ⟨e₀, x, a, h₀, -⟩ := exists_round_joined hD hσ
    (φ (PathConnectedSpace.nonempty (X := DiscEmbeddings o r)).some)
  set F := FundamentalGroupoid.map φ
  let P : ∀ y : FundamentalGroupoid (DiscEmbeddings o r), FundamentalGroupoid.mk e₀ ⟶ y := fun y =>
    FundamentalGroupoid.fromPath (.mk (PathConnectedSpace.somePath e₀ y.as))
  have hloop : ∀ L : FundamentalGroupoid.mk e₀ ⟶ FundamentalGroupoid.mk e₀,
      F.map L = 𝟙 _ → L = 𝟙 _ := fun L hL => by
    obtain ⟨ℓ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective L
    exact Quotient.sound (homotopic_refl hD hσ h₀ ℓ (Quotient.exact hL))
  have hfaithful : F.Faithful := ⟨fun {y y'} f g hfg => by
    have h1 := hloop (P y ≫ f ≫ inv g ≫ inv (P y)) (by simp [hfg])
    rw [← cancel_epi (P y), ← cancel_mono (inv g ≫ inv (P y))]
    simpa using h1⟩
  have hfull : F.Full := ⟨fun {y y'} m => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
      (F.map (P y) ≫ m ≫ inv (F.map (P y')))
    obtain ⟨ℓ, hℓ⟩ := exists_loop hD hσ h₀ γ
    have hL : F.map (FundamentalGroupoid.fromPath (.mk ℓ)) =
        F.map (P y) ≫ m ≫ inv (F.map (P y')) := (Quotient.sound hℓ).trans hγ
    exact ⟨inv (P y) ≫ FundamentalGroupoid.fromPath (.mk ℓ) ≫ P y', by
      rw [Functor.map_comp, Functor.map_comp, hL, Functor.map_inv]
      simp⟩⟩
  have hesurj : F.EssSurj := ⟨fun c => by
    obtain ⟨e, -, -, -, hj⟩ := exists_round_joined hD hσ c.as
    exact ⟨⟨e⟩, ⟨(Groupoid.isoEquivHom (F.obj ⟨e⟩) c).symm
      (FundamentalGroupoid.fromPath (.mk hj.somePath))⟩⟩⟩
  exact ⟨hfaithful, hfull, hesurj⟩

end IsShadowFraming

namespace GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- The shadow is an equivalence of fundamental groupoids. -/
instance isEquivalence_shadow (r : ℕ) :
    (FundamentalGroupoid.map (P.shadow r)).IsEquivalence :=
  IsShadowFraming.isEquivalence_map (D := P.develop) (φ := P.shadow r)
    ⟨P.isLocalHomeomorph_develop, eq_univ_of_forall P.mem_manifoldInterior,
      P.isPlaneOrientationPreservingAt_develop⟩
    ⟨P.shadow_point, fun e x a he i =>
      P.shadow_framing_of_affine fun z => by rw [(he i).2, (he i).1]⟩

end GluingPattern

end Canon

end
