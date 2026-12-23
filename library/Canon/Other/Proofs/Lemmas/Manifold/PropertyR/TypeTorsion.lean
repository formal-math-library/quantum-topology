import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.AllTypes
import Canon.Other.Proofs.Lemmas.Topology.GaugeWinding
import Canon.Other.Proofs.Lemmas.Topology.TileCocycle
import Mathlib.Data.ZMod.Basic

/-!
# Faces in a simply connected space do not represent all types

In a simply connected space less some axes of cylinders, let disjoint surfaces be given as the
connected zero sets of functions on open sets, each meeting no other surface, with closed union.
The row of a surface records how often the meridian of each axis crosses it. A weighting of the
surfaces that crosses every meridian a multiple of `q` times is congruent to one that crosses none,
because the covering it defines extends over the axes and is trivial. So the rows span only
saturated sublattices, and by Parry's lemma they do not represent all types.

## Main definitions

* `Canon.LocalGauges.crossingGauges`: the gauges of crossings of surfaces.

## Main results

* `Canon.LocalGauges.exists_lift_of_crossing`
* `Canon.not_allTypes_of_faces`
-/

noncomputable section

open Topology Filter Set

namespace Canon

namespace LocalGauges

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G H : Type*} [Group G] [Group H]
  {κ : Type*}

/-- Gauges carried by a homomorphism of the groups of values. -/
protected def map (L : LocalGauges X G κ) (φ : G →* H) : LocalGauges X H κ where
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  exists_mem := L.exists_mem
  gauge i x := φ (L.gauge i x)
  eventually_eq i j x hx := by
    filter_upwards [L.eventually_eq i j x hx] with y h
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, h]

theorem IsPotential.map {L : LocalGauges X G κ} {s : X → G} (hs : L.IsPotential s) (φ : G →* H) :
    (L.map φ).IsPotential fun x => φ (s x) := fun i x hx => by
  filter_upwards [hs i x hx] with y h
  simp only [LocalGauges.map]
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, h]

theorem monodromy_map {G H : Type*} [CommGroup G] [CommGroup H] (L : LocalGauges X G κ)
    (φ : G →* H) (γ : C(ℝ, X)) : (L.map φ).monodromy γ = φ (L.monodromy γ) := by
  obtain ⟨F, hF⟩ := exists_potential_path (L := L) γ
  rw [monodromy_eq (L := L.map φ) (H := fun t => φ (F t)) (hF.map φ), monodromy_eq hF, map_mul,
    map_inv]

variable {T : Type*} [DecidableEq T]

open Classical in
/-- The gauges that count crossings of surfaces given, in open sets `U t` meeting no other of
them, as the zeros of functions `d t`, in the direction of growing `d t`: one member of the cover
is the complement of the surfaces and the others are the `U t`. -/
def crossingGauges {U : T → Set Y} {d : T → Y → ℝ} (hU : ∀ t, IsOpen (U t))
    (hd : ∀ t, ContinuousOn (d t) (U t)) (hcl : IsClosed (⋃ t, U t ∩ d t ⁻¹' {0}))
    (hsep : ∀ t t', ∀ y ∈ U t, y ∈ U t' → d t' y = 0 → t = t') :
    LocalGauges Y (Multiplicative (T → ℤ)) (Option T) where
  baseSet
    | none => (⋃ t, U t ∩ d t ⁻¹' {0})ᶜ
    | some t => U t
  isOpen_baseSet
    | none => hcl.isOpen_compl
    | some t => hU t
  exists_mem y := by
    by_cases hy : y ∈ ⋃ t, U t ∩ d t ⁻¹' {0}
    · obtain ⟨t, ht, -⟩ := mem_iUnion.1 hy
      exact ⟨some t, ht⟩
    · exact ⟨none, hy⟩
  gauge
    | none => 1
    | some t => fun y => Multiplicative.ofAdd (Pi.single t (if 0 < d t y then 1 else 0))
  eventually_eq i k y hy := by
    have hside : ∀ t, y ∈ U t → d t y ≠ 0 → ∀ᶠ z in 𝓝 y, (0 < d t z ↔ 0 < d t y) := by
      intro t ht h0
      have hc := (hd t).continuousAt ((hU t).mem_nhds ht)
      rcases lt_or_gt_of_ne h0 with h | h
      · filter_upwards [hc.eventually_lt_const h] with z hz
        simp [h.not_gt, hz.not_gt]
      · filter_upwards [hc.eventually_const_lt h] with z hz
        simp [h, hz]
    rcases i with _ | t <;> rcases k with _ | t'
    · exact Eventually.of_forall fun _ => rfl
    · filter_upwards [hside t' hy.2 fun h => hy.1 (mem_iUnion.2 ⟨t', hy.2, h⟩)] with z hz
      simp [hz]
    · filter_upwards [hside t hy.1 fun h => hy.2 (mem_iUnion.2 ⟨t, hy.1, h⟩)] with z hz
      simp [hz]
    · by_cases e : t = t'
      · subst e
        exact Eventually.of_forall fun _ => by simp
      filter_upwards [hside t hy.1 fun h => e (hsep t' t y hy.2 hy.1 h).symm,
        hside t' hy.2 fun h => e (hsep t t' y hy.1 hy.2 h)] with z h₁ h₂
      simp [h₁, h₂]

omit [DecidableEq T] in
/-- Gauges with trivial monodromy round the axis of a cylinder have a potential on the cylinder
less its axis. -/
theorem exists_potential_punctured_cylinder {G : Type*} [CommGroup G] {L : LocalGauges Y G κ}
    (e : C({p : ℂ × ℝ // p.1 ≠ 0}, Y)) {γ : C(ℝ, Y)}
    (hγ : ∀ θ, γ θ = e ⟨((Circle.exp θ : ℂ), 0), Circle.coe_ne_zero _⟩)
    (h₁ : L.monodromy γ = 1) : ∃ h, (L.comap e).IsPotential h := by
  let P : C(ℝ × ℝ × ℝ, {p : ℂ × ℝ // p.1 ≠ 0}) :=
    ⟨fun y => ⟨((Real.exp y.2.1 : ℂ) * Circle.exp y.1, y.2.2),
      mul_ne_zero (by simp) (Circle.coe_ne_zero _)⟩, by fun_prop⟩
  obtain ⟨F, hF⟩ := (L.comap (e.comp P)).exists_global
  replace hF : (L.comap (e.comp P)).IsPotential F := hF
  let T : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) := ⟨(· + (2 * Real.pi, 0, 0)), by fun_prop⟩
  have hPT : ∀ y, P (y + (2 * Real.pi, 0, 0)) = P y := fun y => Subtype.ext (by
    simp [P, Circle.exp_add, -Circle.coe_exp, -Complex.ofReal_exp])
  have hper : ∀ y, F (y + (2 * Real.pi, 0, 0)) = F y := fun y => by
    have h := IsPotential.translate hF T (ContinuousMap.ext fun y => congrArg e (hPT y)) y 0
    let line : C(ℝ, ℝ × ℝ × ℝ) := ⟨fun θ => (θ, 0, 0), by fun_prop⟩
    have hl := IsPotential.comp hF line
    rw [show (e.comp P).comp line = γ from ContinuousMap.ext fun θ => by
      simp [P, line, hγ, -Circle.coe_exp]] at hl
    rw [monodromy_eq hl] at h₁
    simp only [T, ContinuousMap.coe_mk] at h
    rw [show (0 : ℝ × ℝ × ℝ) + (2 * Real.pi, 0, 0) = line (2 * Real.pi) by simp [line],
      show (0 : ℝ × ℝ × ℝ) = line 0 by rfl, h₁, mul_inv_eq_one] at h
    exact h
  have hint : ∀ (θ u x : ℝ) (n : ℤ), F (θ + n * (2 * Real.pi), u, x) = F (θ, u, x) := by
    intro θ u x n
    have : Function.Periodic (fun θ => F (θ, u, x)) (2 * Real.pi) := fun θ => by
      simpa using hper (θ, u, x)
    exact this.int_mul n θ
  refine ⟨fun p => F (Complex.arg p.1.1, Real.log ‖p.1.1‖, p.1.2), fun i p hp => ?_⟩
  -- a continuous choice of the coordinates near the point
  let g : {p : ℂ × ℝ // p.1 ≠ 0} → ℝ × ℝ × ℝ := fun q =>
    (Complex.arg (q.1.1 / p.1.1) + Complex.arg p.1.1, Real.log ‖q.1.1‖, q.1.2)
  have hg : ContinuousAt g p := by
    have h₁ : ContinuousAt (fun q : {p : ℂ × ℝ // p.1 ≠ 0} => Complex.arg (q.1.1 / p.1.1)) p :=
      (Complex.continuousAt_arg (by rw [div_self p.2]; exact Complex.one_mem_slitPlane)).comp
        (f := fun q : {p : ℂ × ℝ // p.1 ≠ 0} => q.1.1 / p.1.1) (by fun_prop)
    exact (h₁.add continuousAt_const).prodMk
      (((by fun_prop : ContinuousAt (fun q : {p : ℂ × ℝ // p.1 ≠ 0} => ‖q.1.1‖) p).log
        (norm_ne_zero_iff.2 p.2)).prodMk (by fun_prop))
  have hPg : ∀ q, P (g q) = q := fun q => Subtype.ext (Prod.ext (by
    show (Real.exp (Real.log ‖q.1.1‖) : ℂ) * (Circle.exp _ : ℂ) = q.1.1
    rw [Real.exp_log (norm_pos_iff.2 q.2), Circle.coe_exp]
    simp only [g]
    push_cast
    rw [add_mul, Complex.exp_add]
    have h₁ := Complex.norm_mul_exp_arg_mul_I (q.1.1 / p.1.1)
    have h₂ := Complex.norm_mul_exp_arg_mul_I p.1.1
    rw [norm_div] at h₁
    push_cast at h₁
    calc (‖q.1.1‖ : ℂ) * (Complex.exp ((q.1.1 / p.1.1).arg * Complex.I) *
          Complex.exp (p.1.1.arg * Complex.I))
        = ((‖q.1.1‖ : ℂ) / ‖p.1.1‖ * Complex.exp ((q.1.1 / p.1.1).arg * Complex.I)) *
            ((‖p.1.1‖ : ℂ) * Complex.exp (p.1.1.arg * Complex.I)) := by
          field_simp [norm_ne_zero_iff.2 p.2]
      _ = q.1.1 := by rw [h₁, h₂, div_mul_cancel₀ _ p.2]) rfl)
  have hFg : ∀ q, F (g q) = F (Complex.arg q.1.1, Real.log ‖q.1.1‖, q.1.2) := fun q => by
    obtain ⟨n, hn⟩ : ∃ n : ℤ, Complex.arg (q.1.1 / p.1.1) + Complex.arg p.1.1 =
        Complex.arg q.1.1 + n * (2 * Real.pi) := by
      have h := Complex.arg_mul_coe_angle (div_ne_zero q.2 p.2) p.2
      rw [div_mul_cancel₀ _ p.2] at h
      obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
        ((Real.Angle.coe_add _ _).trans h.symm)
      exact ⟨n, by linarith⟩
    simp only [g]
    rw [hn, hint]
  have hi := hg.eventually (hF i (g p) (show e (P (g p)) ∈ L.baseSet i by rw [hPg]; exact hp))
  filter_upwards [hi] with q hq
  simp only [comap, ContinuousMap.comp_apply, hPg, hFg] at hq ⊢
  exact hq

section Lift

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {J : Type*}
  {j : Y → X} {σ : J → ℂ × ℝ → X} {r : T → J → ℤ} [Fintype T] {U : T → Set Y} {d : T → Y → ℝ}

/-- A weighting of surfaces in a simply connected space less axes which crosses every
meridian a multiple of `q` times is congruent to a weighting, zero where it is zero, which crosses
no meridian. -/
theorem exists_lift_of_crossing (hU : ∀ t, IsOpen (U t))
    (hd : ∀ t, ContinuousOn (d t) (U t)) (hcl : IsClosed (⋃ t, U t ∩ d t ⁻¹' {0}))
    (hsep : ∀ t t', ∀ y ∈ U t, y ∈ U t' → d t' y = 0 → t = t')
    (hS : ∀ t, IsPreconnected (U t ∩ d t ⁻¹' {0})) (hj : IsOpenEmbedding j)
    (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσd : Pairwise fun i k => Disjoint (range (σ i)) (range (σ k)))
    (hcover : ∀ x, x ∈ range j ∨ ∃ i s, x = σ i (0, s))
    (e : J → C({p : ℂ × ℝ // p.1 ≠ 0}, Y)) (he : ∀ i p, j (e i p) = σ i p.1)
    (haxis : ∀ i s, σ i (0, s) ∉ range j)
    (γ : J → C(ℝ, Y))
    (hγ : ∀ i θ, γ i θ = e i ⟨((Circle.exp θ : ℂ), 0), Circle.coe_ne_zero _⟩)
    (hmer : ∀ i, (crossingGauges hU hd hcl hsep).monodromy (γ i) =
      Multiplicative.ofAdd fun t => r t i)
    (q : ℕ) [NeZero q] (a : T → ℤ) (ha : ∀ i, (q : ℤ) ∣ ∑ t, a t * r t i) :
    ∃ b : T → ℤ, (∀ t, (q : ℤ) ∣ a t - b t) ∧ (∀ t, a t = 0 → b t = 0) ∧
      ∀ i, ∑ t, b t * r t i = 0 := by
  classical
  set L := crossingGauges hU hd hcl hsep
  let wA : (T → ℤ) →+ ZMod q :=
    { toFun := fun v => ((∑ t, a t * v t : ℤ) : ZMod q)
      map_zero' := by simp
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib] }
  let A := L.map wA.toMultiplicative
  -- the weighting modulo `q` extends over the axes
  have hh : ∀ i, ∃ h, (A.comap (e i)).IsPotential h := fun i =>
    exists_potential_punctured_cylinder (e i) (hγ i) <| by
      rw [monodromy_map, hmer]
      exact congrArg Multiplicative.ofAdd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (ha i))
  choose h hh using hh
  have hmem : ∀ {i : J} {p : ℂ × ℝ}, σ i p ∈ range j → p.1 ≠ 0 := fun {i p} hp h0 =>
    haxis i p.2 (by rwa [show ((0 : ℂ), p.2) = p from Prod.ext h0.symm rfl])
  let H : J → X → Multiplicative (ZMod q) := fun i =>
    Function.extend (fun p : {p : ℂ × ℝ // p.1 ≠ 0} => σ i p.1) (h i) 1
  have hH : ∀ i p, H i (σ i p.1) = h i p := fun i =>
    ((hσ i).injective.comp Subtype.val_injective).extend_apply _ _
  have he' : ∀ i y (p : {p : ℂ × ℝ // p.1 ≠ 0}), σ i p.1 = j y → y = e i p := fun i y p hp =>
    hj.injective (hp.symm.trans (he i p).symm)
  have hmix : ∀ i k y, y ∈ A.baseSet k → j y ∈ range (σ i) → ∀ᶠ z in 𝓝 (j y),
      H i z * (Function.extend j (A.gauge k) 1 z)⁻¹ =
        H i (j y) * (Function.extend j (A.gauge k) 1 (j y))⁻¹ := by
    rintro i k y hy ⟨p, hp⟩
    have hp0 := hmem (i := i) ⟨y, hp.symm⟩
    have hpo : IsOpenEmbedding fun p : {p : ℂ × ℝ // p.1 ≠ 0} => σ i p.1 :=
      (hσ i).comp ((isOpen_ne_fun continuous_fst continuous_const).isOpenEmbedding_subtypeVal)
    obtain rfl := he' i y ⟨p, hp0⟩ hp
    rw [he, ← hpo.map_nhds_eq, eventually_map]
    filter_upwards [hh i k _ hy] with z hz
    simp only [comap] at hz
    have e₂ : Function.extend j (A.gauge k) 1 (σ i p) = A.gauge k (e i ⟨p, hp0⟩) := by
      rw [show σ i p = j (e i ⟨p, hp0⟩) from (he i ⟨p, hp0⟩).symm, hj.injective.extend_apply]
    simp only [← he, hj.injective.extend_apply]
    simp only [he, hH, show H i (σ i p) = h i ⟨p, hp0⟩ from hH i ⟨p, hp0⟩, e₂]
    exact hz
  let L' : LocalGauges X (Multiplicative (ZMod q)) (Option T ⊕ J) :=
    { baseSet := Sum.elim (fun k => j '' A.baseSet k) fun i => range (σ i)
      isOpen_baseSet := Sum.rec (fun k => hj.isOpenMap _ (A.isOpen_baseSet k))
        fun i => (hσ i).isOpen_range
      exists_mem := fun x => by
        rcases hcover x with ⟨y, rfl⟩ | ⟨i, s, rfl⟩
        · obtain ⟨k, hk⟩ := A.exists_mem y
          exact ⟨.inl k, mem_image_of_mem j hk⟩
        · exact ⟨.inr i, mem_range_self _⟩
      gauge := Sum.elim (fun k => Function.extend j (A.gauge k) 1) H
      eventually_eq := fun i k x hx => by
        rcases i with i | i <;> rcases k with k | k
        · obtain ⟨⟨y, hy, rfl⟩, y', hy', e'⟩ := hx
          obtain rfl := hj.injective e'
          rw [← hj.map_nhds_eq, eventually_map]
          filter_upwards [A.eventually_eq i k y' ⟨hy, hy'⟩] with z hz
          simpa [hj.injective.extend_apply] using hz
        · obtain ⟨⟨y, hy, rfl⟩, hy'⟩ := hx
          filter_upwards [hmix k i y hy hy'] with z hz
          have := congrArg (·⁻¹) hz
          simpa [mul_comm] using this
        · obtain ⟨hy', y, hy, rfl⟩ := hx
          exact hmix i k y hy hy'
        · obtain rfl : i = k := by
            by_contra hik
            exact disjoint_left.1 (hσd hik) hx.1 hx.2
          exact Eventually.of_forall fun _ => by simp }
  obtain ⟨S, hSL⟩ := L'.exists_global
  have hs : A.IsPotential fun y => S (j y) := fun k y hy => by
    have := hj.continuous.continuousAt.eventually (hSL (.inl k) (j y) (mem_image_of_mem j hy))
    simpa [L', hj.injective.extend_apply] using this
  -- the potential lifts to the integers
  let val : Multiplicative (ZMod q) → ℤ := fun z => ((Multiplicative.toAdd z).val : ℤ)
  -- the ratio of the potential to the gauge near a surface
  let lo : T → Y → Multiplicative (ZMod q) := fun t y => S (j y) * (A.gauge (some t) y)⁻¹
  let b : T → ℤ := fun t => if hC : (U t ∩ d t ⁻¹' {0}).Nonempty then
    val (lo t hC.some * Multiplicative.ofAdd (a t : ZMod q)) - val (lo t hC.some) else a t
  have hone : ∀ t (n : ℤ), wA (Pi.single t n) = ((a t * n : ℤ) : ZMod q) := fun t n =>
    congrArg Int.cast ((Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)).trans
      (by simp))
  have hgauge : ∀ t y, A.gauge (some t) y =
      if 0 < d t y then Multiplicative.ofAdd (a t : ZMod q) else 1 := fun t y => by
    by_cases hy : 0 < d t y <;> simp [A, L, LocalGauges.map, crossingGauges, hy, hone]
  let wB : (T → ℤ) →+ ℤ :=
    { toFun := fun v => ∑ t, b t * v t
      map_zero' := by simp
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib] }
  have hwB : ∀ t (n : ℤ), wB (Pi.single t n) = b t * n := fun t n =>
    (Finset.sum_eq_single t (fun s _ hs => by simp [hs]) (by simp)).trans (by simp)
  have hb : (L.map wB.toMultiplicative).IsPotential
      fun y => Multiplicative.ofAdd (val (S (j y))) := by
    rintro (_ | t) y hy
    · filter_upwards [hs none y hy] with z hz
      simp only [A, LocalGauges.map, L, crossingGauges, Pi.one_apply, map_one, inv_one,
        mul_one] at hz ⊢
      rw [hz]
    · have hval : ∀ z, S (j z) = lo t z *
          if 0 < d t z then Multiplicative.ofAdd (a t : ZMod q) else 1 := fun z => by
        rw [← hgauge t z, inv_mul_cancel_right]
      by_cases h0 : d t y = 0
      · -- the ratio is constant along the surface
        have hne : (U t ∩ d t ⁻¹' {0}).Nonempty := ⟨y, hy, h0⟩
        have hlo : lo t y = lo t hne.some := hs.eq_of_isPreconnected (hS t) (i := some t)
          (inter_subset_left : U t ∩ d t ⁻¹' {0} ⊆ U t) ⟨hy, h0⟩ hne.some_mem
        filter_upwards [hs (some t) y hy] with z hz
        have hz' : lo t z = lo t hne.some := hlo ▸ hz
        simp only [LocalGauges.map, L, crossingGauges, hval z, hval y, hz', hlo]
        by_cases h₁ : 0 < d t z <;> simp [h₁, h0, hwB, b, hne]
      · have hc := (hd t).continuousAt ((hU t).mem_nhds hy)
        have hz : ∀ᶠ z in 𝓝 y, (0 < d t z ↔ 0 < d t y) := by
          rcases lt_or_gt_of_ne h0 with h | h
          · filter_upwards [hc.eventually_lt_const h] with z hz
            simp [h.not_gt, hz.not_gt]
          · filter_upwards [hc.eventually_const_lt h] with z hz
            simp [h, hz]
        filter_upwards [hs (some t) y hy, hz] with z hz₁ hz₂
        have hz' : lo t z = lo t y := hz₁
        simp only [LocalGauges.map, L, crossingGauges, hval z, hval y, hz', hz₂]
  refine ⟨b, fun t => ?_, fun t h0 => ?_, fun i => ?_⟩
  · rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [b]
    split_ifs with hC
    · simp [val]
    · rfl
  · simp only [b]
    split_ifs with hC <;> simp [h0]
  · have h1 := monodromy_eq_one (γ := γ i) hb (by
      rw [hγ, hγ]
      exact congrArg (e i) (Subtype.ext (by simp [-Circle.coe_exp])))
    rw [monodromy_map, hmer] at h1
    exact congrArg Multiplicative.toAdd h1

end Lift

end LocalGauges

open Classical in
/-- Surfaces in a simply connected space less axes, each crossed at least twice in all by
the meridians, do not represent all types. -/
theorem not_allTypes_of_faces {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {T J : Type*} [Fintype T] [Fintype J]
    {U : T → Set Y} {d : T → Y → ℝ} (hU : ∀ t, IsOpen (U t))
    (hd : ∀ t, ContinuousOn (d t) (U t)) (hcl : IsClosed (⋃ t, U t ∩ d t ⁻¹' {0}))
    (hsep : ∀ t t', ∀ y ∈ U t, y ∈ U t' → d t' y = 0 → t = t')
    (hS : ∀ t, IsPreconnected (U t ∩ d t ⁻¹' {0}))
    {j : Y → X} (hj : IsOpenEmbedding j) {σ : J → ℂ × ℝ → X} (hσ : ∀ i, IsOpenEmbedding (σ i))
    (hσd : Pairwise fun i k => Disjoint (range (σ i)) (range (σ k)))
    (hcover : ∀ x, x ∈ range j ∨ ∃ i s, x = σ i (0, s)) (haxis : ∀ i s, σ i (0, s) ∉ range j)
    (e : J → C({p : ℂ × ℝ // p.1 ≠ 0}, Y)) (he : ∀ i p, j (e i p) = σ i p.1)
    (γ : J → C(ℝ, Y))
    (hγ : ∀ i θ, γ i θ = e i ⟨((Circle.exp θ : ℂ), 0), Circle.coe_ne_zero _⟩)
    {r : T → J → ℤ}
    (hmer : ∀ i, (LocalGauges.crossingGauges hU hd hcl hsep).monodromy (γ i) =
      Multiplicative.ofAdd fun t => r t i)
    (hnorm : ∀ t, 2 ≤ ∑ i, |r t i|) :
    ¬ ∀ τ : J → ℤˣ, ∃ t, (∀ i, 0 ≤ (τ i : ℤ) * r t i) ∨ ∀ i, (τ i : ℤ) * r t i ≤ 0 := by
  intro htypes
  obtain ⟨W, hW, v, k, hk, hkv, hv⟩ := exists_span_not_saturated_of_allTypes
    (Finset.univ.image r) (by simpa using hnorm) fun τ => by
      obtain ⟨t, ht⟩ := htypes τ
      exact ⟨r t, Finset.mem_image_of_mem r (Finset.mem_univ t), ht⟩
  refine hv ?_
  obtain ⟨f, hf⟩ := Submodule.mem_span_finset'.1 hkv
  have hpre : ∀ u : W, ∃ t, r t = u := fun u => by
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 (hW u.2)
    exact ⟨t, ht⟩
  choose pre hpre using hpre
  -- the coefficients as a weighting of the surfaces
  let a : T → ℤ := Function.extend pre f 0
  have hinj : Function.Injective pre := fun u u' h => Subtype.ext (by rw [← hpre u, h, hpre u'])
  have hsum : ∀ g : T → ℤ, (∀ t, t ∉ range pre → g t = 0) →
      ∑ t, g t • r t = ∑ u : W, g (pre u) • (u : J → ℤ) := fun g hg => by
    rw [Fintype.sum_of_injective pre hinj (fun u => g (pre u) • (u : J → ℤ)) (fun t => g t • r t)
      (fun t ht => by simp [hg t ht]) fun u => by rw [hpre u]]
  have ha : ∑ t, a t • r t = k • v := by
    rw [hsum a fun t ht => Function.extend_apply' _ _ _ ht, ← hf]
    simp [a, hinj.extend_apply]
  have : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.2 hk⟩
  obtain ⟨b, hab, hb0, hb⟩ := LocalGauges.exists_lift_of_crossing hU hd hcl hsep hS hj hσ hσd
    hcover e he haxis γ hγ hmer k.natAbs a fun i => by
      rw [Int.natAbs_dvd]
      have := congrFun ha i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      exact ⟨v i, this⟩
  have hdvd : ∀ t, k ∣ a t - b t := fun t => Int.natAbs_dvd.1 (hab t)
  choose c hc using hdvd
  have hc0 : ∀ t, t ∉ range pre → c t = 0 := fun t ht => by
    have h0 : a t = 0 := Function.extend_apply' _ _ _ ht
    have := hc t
    rw [h0, hb0 t h0, sub_zero, eq_comm, mul_eq_zero] at this
    exact this.resolve_left hk
  have hv' : v = ∑ t, c t • r t := by
    refine funext fun i => mul_left_cancel₀ hk ?_
    have := congrFun ha i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [← this, ← sub_zero (∑ t, a t * r t i), ← hb i, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [← sub_mul, hc t, mul_assoc]
  rw [hv', hsum c hc0]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span u.2)

end Canon
