/-
The intersection pairing on the chains of the dual cells of the cusps.
-/
import Canon.Lemmas.SpineCalculus.CuspDuality
import Canon.Lemmas.SpineCalculus.OneLoop.CuspBases
import Mathlib.Analysis.Complex.Basic

/-!
# The pairing of chains

Two chains pair to the sum over the truncation triangles of the determinant of their fluxes
through two successive sides.  On cycles this is twice the intersection number up to sign: it
kills the circles and the two cycles on each cusp can be chosen to pair to two.

## Main results

* `SpineCalculus.OneLoop.chainPairing_cuspCircle_intCast`: circles pair to zero with cycles.
* `SpineCalculus.OneLoop.nonempty_chainBases`: the normalised bases.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The determinant of two fluxes through the second and third side at a wedge. -/
def wedgeDet {R : Type*} [CommRing R] (g g' : T.Tet → Fin 4 → Fin 4 → R) (s : T.Wedge) : R :=
  g s.1 (s.2.1 0) (s.2.1 2) * g' s.1 (s.2.1 0) (s.2.1 3) -
    g s.1 (s.2.1 0) (s.2.1 3) * g' s.1 (s.2.1 0) (s.2.1 2)

/-- The pairing of two chains: a third of the sum over all wedges of the determinants of their
fluxes, that is, the sum over the triangles. -/
def chainPairing : (FaceCorner T → ℂ) →ₗ[ℂ] (FaceCorner T → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun c c' => (1 / 3) * ∑ s : T.Wedge, wedgeDet (chainFlux c) (chainFlux c') s)
    (fun c d c' => by
      simp only [map_add, wedgeDet, Pi.add_apply, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring)
    (fun r c c' => by
      simp only [map_smul, wedgeDet, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun s _ => by ring)
    (fun c c' d' => by
      simp only [map_add, wedgeDet, Pi.add_apply, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun s _ => by ring)
    fun r c c' => by
      simp only [map_smul, wedgeDet, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun s _ => by ring

/-- The pairing as a sum over the wedges. -/
theorem chainPairing_apply (c c' : FaceCorner T → ℂ) :
    chainPairing c c' = (1 / 3) * ∑ s : T.Wedge, wedgeDet (chainFlux c) (chainFlux c') s :=
  rfl

/-- The pairing is alternating. -/
theorem chainPairing_swap (c c' : FaceCorner T → ℂ) :
    chainPairing c c' = -chainPairing c' c := by
  simp only [chainPairing_apply, wedgeDet, ← mul_neg, ← sum_neg_distrib]
  exact congrArg _ (sum_congr rfl fun s _ => by ring)

/-- A chain pairs to zero with itself. -/
theorem chainPairing_self (c : FaceCorner T → ℂ) : chainPairing c c = 0 := by
  simp [chainPairing_apply, wedgeDet, mul_comm]

/-- Chains on different cusps pair to zero. -/
theorem chainPairing_eq_zero_of_cusp {c c' : FaceCorner T → ℂ} {k k' : T.Cusp}
    (hc : ∀ x, cornerCusp x ≠ k → c x = 0) (hc' : ∀ x, cornerCusp x ≠ k' → c' x = 0)
    (h : k ≠ k') : chainPairing c c' = 0 := by
  rw [chainPairing_apply, sum_eq_zero, mul_zero]
  intro s _
  by_cases hs : T.cuspAt s.1 (s.2.1 0) = k
  · have hs' : T.cuspAt s.1 (s.2.1 0) ≠ k' := hs ▸ h
    simp [wedgeDet, chainFlux_eq_zero_of_cusp hc' hs']
  · simp [wedgeDet, chainFlux_eq_zero_of_cusp hc hs]

/-- The determinants of integral fluxes from corner weights add up to three times their sum over
the sides. -/
theorem sum_wedgeDet_sideFlux (h : T.IsOrientedIdeal) (v v' : T.Tet → Fin 4 → Fin 4 → ℤ) :
    ∑ s : T.Wedge, wedgeDet (T.sideFlux v) (T.sideFlux v') s =
      3 * ∑ t, ∑ a, ∑ b, v t a b * T.sideFlux v' t a b := by
  rw [← cuspPairing_wedgeWeight h]
  set K := cuspDarts h with hK
  set w := wedgeWeight v
  set w' := wedgeWeight v'
  let f : T.Wedge → ℤ := fun s => w s * sideFluxMap K w' s
  have hdet : ∀ s, wedgeDet (T.sideFlux v) (T.sideFlux v') s =
      f s + f (K.next s) + f (K.next (K.next s)) := by
    intro s
    have e1 : ∀ u : T.Tet → Fin 4 → Fin 4 → ℤ, T.sideFlux u s.1 (s.2.1 0) (s.2.1 2) =
        sideFluxMap K (wedgeWeight u) (K.next s) := fun u => by
      rw [sideFluxMap_wedgeWeight]
      simp [hK, cuspDarts, turnWedge, Perm.mul_apply]
    have e2 : ∀ u : T.Tet → Fin 4 → Fin 4 → ℤ, T.sideFlux u s.1 (s.2.1 0) (s.2.1 3) =
        sideFluxMap K (wedgeWeight u) (K.next (K.next s)) := fun u => by
      rw [sideFluxMap_wedgeWeight]
      simp [hK, cuspDarts, turnWedge, Perm.mul_apply]
    simp only [wedgeDet, e1, e2, f]
    simp only [sideFluxMap_apply, K.next_three, w, w']
    ring
  have hnext : ∀ F : T.Wedge → ℤ, ∑ s, F (K.next s) = ∑ s, F s := fun F =>
    Equiv.sum_comp K.next F
  simp only [hdet, sum_add_distrib, hnext fun s => f (K.next s), hnext f, cuspPairing_apply, f]
  ring

/-- **The pairing of integral cycles** is the pairing of weights with the first as flux against
the second. -/
theorem chainPairing_intCast (h : T.IsOrientedIdeal) {c c' : FaceCorner T → ℤ}
    {v v' : T.Tet → Fin 4 → Fin 4 → ℤ} (hv : T.sideFlux v = chainFlux c)
    (hv' : T.sideFlux v' = chainFlux c') :
    chainPairing (fun x => (c x : ℂ)) (fun x => (c' x : ℂ)) =
      ((∑ t, ∑ a, ∑ b, v t a b * chainFlux c' t a b : ℤ) : ℂ) := by
  have e : ∑ s : T.Wedge, wedgeDet (chainFlux fun x => (c x : ℂ))
      (chainFlux fun x => (c' x : ℂ)) s =
      ((∑ s : T.Wedge, wedgeDet (chainFlux c) (chainFlux c') s : ℤ) : ℂ) := by
    simp [wedgeDet, intCast_chainFlux]
  rw [chainPairing_apply, e, ← hv, ← hv', sum_wedgeDet_sideFlux h]
  push_cast
  ring

/-- Integral cycles pair evenly. -/
theorem exists_chainPairing_eq_two_mul (h : T.IsOrientedIdeal) {c c' : FaceCorner T → ℤ}
    (hc : cornerBoundary T ℤ c = 0) (hc' : cornerBoundary T ℤ c' = 0) :
    ∃ z : ℤ, chainPairing (fun x => (c x : ℂ)) (fun x => (c' x : ℂ)) = 2 * (z : ℂ) := by
  obtain ⟨v, hv⟩ := exists_sideFlux_eq (chainFlux_mem_peripheralCycles h.1 hc)
  obtain ⟨v', hv'⟩ := exists_sideFlux_eq (chainFlux_mem_peripheralCycles h.1 hc')
  obtain ⟨z, hz⟩ := two_dvd_sum_mul h (chainFlux_mem_peripheralCycles h.1 hc')
    (w := v) (hv.symm ▸ chainFlux_mem_peripheralCycles h.1 hc)
  refine ⟨z, ?_⟩
  rw [chainPairing_intCast h hv hv', show ∑ t, ∑ a, ∑ b, v t a b * chainFlux c' t a b = 2 * z by
    simpa only [mul_comm] using hz]
  push_cast
  rfl

/-- An integral cycle pairs to zero with every circle. -/
theorem chainPairing_cuspCircle_intCast (h : T.IsOrientedIdeal) {c : FaceCorner T → ℤ}
    (hc : cornerBoundary T ℤ c = 0) (v : T.CuspVertex) :
    chainPairing (fun x => (c x : ℂ)) (cuspCircle T ℂ v) = 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_sideFlux_eq (chainFlux_mem_peripheralCycles h.1 hc)
  have hcirc : chainFlux (cuspCircle T ℤ v) =
      T.sideFlux (T.vertexWeight (-Pi.single v 1)) := by
    rw [← chainFlux_sum_smul_cuspCircle_eq_sideFlux h]
    simp [Pi.single_apply]
  rw [← intCast_cuspCircle, chainPairing_intCast h hw hcirc.symm, Int.cast_eq_zero]
  simpa only [mul_comm] using sum_mul_eq_zero_of_mem_peripheralBoundaries h
    (φ := chainFlux (cuspCircle T ℤ v)) ⟨-Pi.single v 1, hcirc.symm⟩
    (hw.symm ▸ chainFlux_mem_peripheralCycles h.1 hc)

/-- A normalised pair of integral bases: boundaries of some chains with one point per cusp, and
those chains with the circles and two cycles on each cusp, which pair to two. -/
structure ChainBases (v₀ : T.Cusp → T.CuspVertex) (p : T.Cusp → T.Tet × Fin 4) where
  /-- The number of the chains. -/
  n : ℕ
  /-- The chains with the basis of boundaries. -/
  s : Fin n → FaceCorner T → ℤ
  /-- The first cycle on each cusp. -/
  m : T.Cusp → FaceCorner T → ℤ
  /-- The second cycle on each cusp. -/
  l : T.Cusp → FaceCorner T → ℤ
  /-- The number of chains. -/
  card_eq : n + Fintype.card T.Cusp = Fintype.card (T.Tet × Fin 4)
  /-- The boundaries and points are a basis. -/
  pointBasis : Function.Bijective (Fintype.linearCombination ℤ (pointFamily s p))
  /-- The first cycles are cycles on their cusps. -/
  cycle_m : ∀ k, cornerBoundary T ℤ (m k) = 0 ∧ ∀ x, cornerCusp x ≠ k → m k x = 0
  /-- The second cycles are cycles on their cusps. -/
  cycle_l : ∀ k, cornerBoundary T ℤ (l k) = 0 ∧ ∀ x, cornerCusp x ≠ k → l k x = 0
  /-- The segments have the basis of circles, cycles and chains. -/
  segmentBasis : ∀ [Fintype (OtherVertex v₀)],
    Function.Bijective (Fintype.linearCombination ℤ (segmentFamily v₀ m l s))
  /-- The two cycles on a cusp pair to two. -/
  pairing : ∀ k, chainPairing (fun x => (m k x : ℂ)) (fun x => (l k x : ℂ)) = 2

open Classical in
/-- Every cycle is a combination of circles and the two cycles of each cusp. -/
theorem exists_cycle_coords {R : Type*} [CommRing R] {v₀ : T.Cusp → T.CuspVertex}
    {p : T.Cusp → T.Tet × Fin 4} {n : ℕ} {s : Fin n → FaceCorner T → ℤ}
    {m l : T.Cusp → FaceCorner T → ℤ} (hT : T.IsTorusCusped)
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k)
    (hn : n + Fintype.card T.Cusp = Fintype.card (T.Tet × Fin 4))
    (hp : Function.Bijective (Fintype.linearCombination ℤ (pointFamily s p)))
    (hb : Function.Bijective (Fintype.linearCombination ℤ (segmentFamily v₀ m l s)))
    (hm : ∀ k, cornerBoundary T ℤ (m k) = 0) (hl : ∀ k, cornerBoundary T ℤ (l k) = 0)
    {c : FaceCorner T → R} (hc : cornerBoundary T R c = 0) :
    ∃ (γ : OtherVertex v₀ → R) (a b : T.Cusp → R),
      c = ∑ v, γ v • cuspCircle T R v.1 +
        ∑ k, (a k • (fun x => (m k x : R)) + b k • fun x => (l k x : R)) := by
  obtain ⟨q, hq⟩ := (bijective_linearCombination_intCast (R := R) hb.2
    (card_segmentFamily hT hv₀ hn)).2 c
  have e : c = ∑ v, q (Sum.inl (Sum.inl v)) • cuspCircle T R v.1 +
      ∑ k, (q (Sum.inl (Sum.inr (Sum.inl k))) • (fun x => (m k x : R)) +
        q (Sum.inl (Sum.inr (Sum.inr k))) • fun x => (l k x : R)) +
      ∑ i, q (Sum.inr i) • fun x => (s i x : R) := by
    rw [← hq]
    simp [Fintype.linearCombination_apply, segmentFamily, Fintype.sum_sum_type, sum_add_distrib,
      intCast_cuspCircle, add_assoc]
  have h0 := congrArg (cornerBoundary T R) e
  simp only [hc, map_add, map_sum, map_smul, intCast_cornerBoundary, hm, hl,
    cornerBoundary_cuspCircle hT.1] at h0
  have hzero : (fun _ => ((0 : ℤ) : R)) = (0 : T.Tet × Fin 4 → R) := by
    funext y; simp
  simp only [Pi.zero_apply, hzero, smul_zero, sum_const_zero, add_zero, zero_add] at h0
  have hi := (bijective_linearCombination_intCast (R := R) hp.2 (by simpa using hn)).1
    (a₁ := Sum.elim (fun i => q (Sum.inr i)) 0) (a₂ := 0) (by
      rw [map_zero, h0]
      simp [Fintype.linearCombination_apply, pointFamily, Fintype.sum_sum_type])
  refine ⟨fun v => q (Sum.inl (Sum.inl v)), fun k => q (Sum.inl (Sum.inr (Sum.inl k))),
    fun k => q (Sum.inl (Sum.inr (Sum.inr k))), e.trans ?_⟩
  rw [Finset.sum_eq_zero (f := fun i => q (Sum.inr i) • fun x => (s i x : R)) fun i _ => by
    rw [show q (Sum.inr i) = 0 from congrFun hi (Sum.inl i), zero_smul], add_zero]

open Classical in
/-- **Normalised bases exist.** -/
theorem nonempty_chainBases (hT : T.IsTorusCusped) {v₀ : T.Cusp → T.CuspVertex}
    (hv₀ : ∀ k, CuspVertex.cusp T (v₀ k) = k) {p : T.Cusp → T.Tet × Fin 4}
    (hp : ∀ k, T.cuspAt (p k).1 (p k).2 = k) : Nonempty (ChainBases v₀ p) := by
  obtain ⟨n, s, hn, hs⟩ := exists_boundary_chains hp
  obtain ⟨m, l, hm, hl, hb⟩ := exists_cusp_cycles hT hv₀ hp hn hs
  let E := LinearEquiv.ofBijective _ hb
  have hE : ∀ i, E.symm (segmentFamily v₀ m l s i) = Pi.single i 1 := fun i => by
    rw [LinearEquiv.symm_apply_eq]
    simp [E, Fintype.linearCombination_apply_single]
  have hdvd : ∀ k, ∃ ε : ℤ, ε * ε = 1 ∧
      chainPairing (fun x => (m k x : ℂ)) (fun x => (l k x : ℂ)) = 2 * (ε : ℂ) := fun k => by
    let L : (FaceCorner T → ℤ) →ₗ[ℤ] ℤ :=
      (LinearMap.proj (Sum.inl (Sum.inr (Sum.inl k)))).comp E.symm.toLinearMap
    have hL : ∀ v, L (cuspCircle T ℤ v) = 0 := fun v => by
      have hoth : ∀ w : OtherVertex v₀, L (cuspCircle T ℤ w.1) = 0 := fun w => by
        show E.symm (segmentFamily v₀ m l s (Sum.inl (Sum.inl w))) _ = 0
        simp [hE]
      by_cases hv : v = v₀ (CuspVertex.cusp T v)
      · rw [hv, cuspCircle_eq_neg_sum hT.1 hv₀, map_neg, map_sum,
          Finset.sum_eq_zero fun w _ => hoth w, neg_zero]
      · exact hoth ⟨v, hv⟩
    let f₀ : T.peripheralCycles →+ ℤ := AddMonoidHom.mk' (fun φ => L (chainOfFlux φ.1))
      fun a b => by rw [← map_add]; rfl
    let f : T.PeripheralHomology →+ ℤ := QuotientAddGroup.lift _ f₀ fun φ hφ => by
      obtain ⟨u, hu⟩ := AddSubgroup.mem_addSubgroupOf.1 hφ
      have : chainOfFlux φ.1 = ∑ v, (-u) v • cuspCircle T ℤ v := chainFlux_injective (by
        rw [chainFlux_chainOfFlux φ.2, chainFlux_sum_smul_cuspCircle_eq_sideFlux hT.1, neg_neg,
          ← hu])
      show L _ = 0
      simp [this, hL, -zsmul_eq_mul]
    obtain ⟨w, hw, hpair⟩ := exists_weight_sum_mul_eq_two_mul hT.1 f
    set z := chainOfFlux (T.sideFlux w) with hzdef
    have hz : ∀ c, cornerBoundary T ℤ c = 0 →
        chainPairing (fun x => (z x : ℂ)) (fun x => (c x : ℂ)) = 2 * (L c : ℂ) := fun c hc => by
      obtain ⟨v, hv⟩ := exists_sideFlux_eq (chainFlux_mem_peripheralCycles hT.1.1 hc)
      rw [chainPairing_intCast hT.1 (chainFlux_chainOfFlux hw).symm hv]
      have h2 := hpair ⟨_, chainFlux_mem_peripheralCycles hT.1.1 hc⟩
      rw [show ∑ t, ∑ a, ∑ b, w t a b * chainFlux c t a b = 2 * L c from
        (by simpa only [mul_comm] using h2 :
          ∑ t, ∑ a, ∑ b, w t a b * chainFlux c t a b = 2 * f (QuotientAddGroup.mk _)).trans (by
          show 2 * L (chainOfFlux (chainFlux c)) = _
          rw [show chainOfFlux (chainFlux c) = c from chainFlux_injective
            (chainFlux_chainOfFlux (chainFlux_mem_peripheralCycles hT.1.1 hc))])]
      push_cast
      rfl
    obtain ⟨γ, a, b, hab⟩ := exists_cycle_coords (R := ℤ) hT hv₀ hn hs hb (fun k => (hm k).1)
      (fun k => (hl k).1) (cornerBoundary_chainOfFlux hw)
    have hone : L (m k) = 1 := by
      show E.symm (segmentFamily v₀ m l s (Sum.inl (Sum.inr (Sum.inl k)))) _ = 1
      simp [hE]
    have hcalc : chainPairing (fun x => (z x : ℂ)) (fun x => (m k x : ℂ)) =
        (b k : ℂ) * chainPairing (fun x => (l k x : ℂ)) (fun x => (m k x : ℂ)) := by
      have ez : (fun x => (z x : ℂ)) = ∑ v, (γ v : ℂ) • cuspCircle T ℂ v.1 +
          ∑ j, ((a j : ℂ) • (fun x => (m j x : ℂ)) + (b j : ℂ) • fun x => (l j x : ℂ)) := by
        funext x
        have := congrArg (Int.cast : ℤ → ℂ) (congrFun hab x)
        simpa [hzdef, Finset.sum_apply, ← intCast_cuspCircle (R := ℂ)] using this
      rw [ez]
      simp only [map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun v _ => by
          rw [chainPairing_swap, chainPairing_cuspCircle_intCast hT.1 (hm k).1, neg_zero,
            mul_zero], zero_add, Finset.sum_eq_single k, chainPairing_self, mul_zero, zero_add]
      · intro j _ hj
        rw [chainPairing_eq_zero_of_cusp (k := j) (k' := k) (fun x hx => by simp [(hm j).2 x hx])
          (fun x hx => by simp [(hm k).2 x hx]) hj,
          chainPairing_eq_zero_of_cusp (k := j) (k' := k) (fun x hx => by simp [(hl j).2 x hx])
          (fun x hx => by simp [(hm k).2 x hx]) hj, mul_zero, mul_zero, add_zero]
      · simp
    obtain ⟨e, he⟩ := exists_chainPairing_eq_two_mul hT.1 (hm k).1 (hl k).1
    rw [hz _ (hm k).1, hone, chainPairing_swap, he] at hcalc
    have h1 : (b k * -e : ℤ) = 1 := by
      have : ((2 * (b k * -e) : ℤ) : ℂ) = ((2 * 1 : ℤ) : ℂ) := by
        push_cast at hcalc ⊢
        linear_combination -hcalc
      have := Int.cast_injective this
      omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans h1) with h2 | h2
    · exact ⟨-1, by norm_num, by rw [he, show e = -1 by omega]⟩
    · exact ⟨1, by norm_num, by rw [he, show e = 1 by omega]⟩
  choose ε hε hval using hdvd
  refine ⟨⟨n, s, m, fun k => ε k • l k, hn, hs, hm,
    fun k => ⟨by rw [map_smul, (hl k).1, smul_zero], fun x hx => by simp [(hl k).2 x hx]⟩,
    fun {_} => ?_, fun k => ?_⟩⟩
  · have hsurj : Function.Surjective
        (Fintype.linearCombination ℤ (segmentFamily v₀ m (fun k => ε k • l k) s)) := by
      rw [← LinearMap.range_eq_top, eq_top_iff]
      rintro c -
      obtain ⟨q, rfl⟩ := hb.2 c
      rw [Fintype.linearCombination_apply]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
      rcases i with (v | k | k) | i
      · exact ⟨Pi.single (Sum.inl (Sum.inl v)) 1, by
          simp [segmentFamily, Fintype.linearCombination_apply_single]⟩
      · exact ⟨Pi.single (Sum.inl (Sum.inr (Sum.inl k))) 1, by
          simp [segmentFamily, Fintype.linearCombination_apply_single]⟩
      · exact ⟨Pi.single (Sum.inl (Sum.inr (Sum.inr k))) (ε k), by
          rw [Fintype.linearCombination_apply_single]
          simp only [segmentFamily, Sum.elim_inl, Sum.elim_inr, smul_smul, hε, one_smul]⟩
      · exact ⟨Pi.single (Sum.inr i) 1, by
          simp [segmentFamily, Fintype.linearCombination_apply_single]⟩
    simpa using bijective_linearCombination_intCast (R := ℤ) hsurj (card_segmentFamily hT hv₀ hn)
  · rw [show (fun x => (((ε k • l k) x : ℤ) : ℂ)) = (ε k : ℂ) • fun x => (l k x : ℂ) by
      funext x; simp, map_smul, hval, smul_eq_mul]
    have : ((ε k : ℂ) * ε k) = 1 := by exact_mod_cast hε k
    linear_combination 2 * this

end SpineCalculus.OneLoop

end
