import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.IntersectionNumber
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.ClassDegree
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.DifferenceWord
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.HandleDegree
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Jump
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Meetings
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Twist

/-!
# The change of the intersection number under a twist

Isotopies join the reglued second handlebody to one squeezed near the representations where the
commutator of the first handle is `-1`, so away from those nothing changes. Near them the
classes of meetings are counted in the gauge, where the squeeze changes the degree by twice that of
the handle map of the difference.

## Main results

* `Canon.CassonHeegaard.tupleDegree_gaugeSystem_eq_of_isotopy`
* `Canon.CassonHeegaard.IsSplittingPair.intersectionNumber_twistRight`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped ContDiff commutatorElement

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

/-- A homotopy of the first map keeps the degree of the gauge system while no meeting has half
the trace of the commutator equal to `d - 1`. -/
theorem tupleDegree_gaugeSystem_eq_of_isotopy {i₀ : Fin g} (hi₀ : (i₀ : ℕ) = 0) {d : ℝ}
    (hd : d ≤ 1) {F : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    {H : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hF : IsSmoothFamily F)
    (hH : IsSmoothFamily fun _ => H) (hFr : ∀ t z, relatorValue (F t z) = 1)
    (hHr : ∀ z, relatorValue (H z) = 1)
    (hno : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, F t z = H z →
      halfTrace ⁅F t z (i₀, 0), F t z (i₀, 1)⁆ ≠ d - 1) :
    tupleDegree (gaugeSystem (F 0) H) (gaugeRegion i₀ d (F 0) H) 1 =
      tupleDegree (gaugeSystem (F 1) H) (gaugeRegion i₀ d (F 1) H) 1 := by
  have := CharacterVariety.compactSpace_suTwo
  have hF' : Continuous (Function.uncurry F) := hF.continuous_uncurry
  have hH' : Continuous (Function.uncurry fun _ : ℝ => H) := hH.continuous.comp continuous_snd
  refine tupleDegree_eq_of_homotopy (Φ := fun t => gaugeSystem (F t) H) (γ := fun _ => 1)
    (hF.gaugeSystem hH) (contDiff_quaternionTuple_of_isSmoothFamily fun j => isSmoothValue_const 1)
    (isOpen_gaugeRegion (H := fun _ => H) (d := d) (i₀ := i₀) hF' hH') ?_
  have hK := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := SUTwoTuple (Fin g × Fin 2)))).inter_right
      ((isClosed_closedGaugeRegion (H := fun _ => H) (d := d) (i₀ := i₀) hF' hH').inter
        (isClosed_eq (continuous_gaugeSystem (H := fun _ => H) hF' hH')
          (continuous_const (y := (1 : SUTwoTuple (Fin g × Fin 2))))))
  convert hK using 1
  ext ⟨t, z⟩
  constructor
  · rintro ⟨ht, hz, e⟩
    exact ⟨⟨ht, trivial⟩, gaugeRegion_subset_closedGaugeRegion d _ _ hz, e⟩
  · rintro ⟨⟨ht, -⟩, hz, e⟩
    obtain ⟨huv, hI⟩ := eq_of_gaugeSystem_eq_one hi₀ hd (hFr t z) (hHr z) hz e
    exact ⟨ht, ⟨lt_of_le_of_ne hz.1 (hno t ht z huv), ⟨hI.2.1, hI.2.2⟩, huv ▸ hI.2.1,
      huv ▸ hI.2.2⟩, e⟩

/-- Half the trace of the commutator of a handle of a surface map does not change under
conjugation. -/
theorem IsSurfaceMap.halfTrace_commutator_conjugate
    {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSurfaceMap f) (i : Fin g)
    (k : SUTwoGroup) (v : SUTwoTuple (Fin g)) :
    halfTrace ⁅f (conjugate k v) (i, 0), f (conjugate k v) (i, 1)⁆ =
      halfTrace ⁅f v (i, 0), f v (i, 1)⁆ := by
  rw [hf.map_conjugate, show ⁅conjugate k (f v) (i, 0), conjugate k (f v) (i, 1)⁆ =
      k * ⁅f v (i, 0), f v (i, 1)⁆ * k⁻¹ by
    simp only [conjugate, commutatorElement_def]; group, halfTrace_conj]

/-- Half the trace of the commutator of a handle of a surface map is continuous. -/
theorem IsSurfaceMap.continuous_halfTrace_commutator
    {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSurfaceMap f) (i : Fin g) :
    Continuous fun v => halfTrace ⁅f v (i, 0), f v (i, 1)⁆ :=
  continuous_halfTrace.comp (by
    simp only [commutatorElement_def]
    have h := fun j : Fin g × Fin 2 => (continuous_apply j).comp hf.continuous
    exact (((h (i, 0)).mul (h (i, 1))).mul (h (i, 0)).inv).mul (h (i, 1)).inv)

/-- Reducible tuples are not over the sphere of radius `d`. -/
theorem IsSurfaceMap.halfTrace_commutator_ne
    {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSurfaceMap f) (i : Fin g)
    {d : ℝ} (hd : d ≤ 1) {v : SUTwoTuple (Fin g)} (hv : ¬IsIrreducibleTuple v) :
    halfTrace ⁅f v (i, 0), f v (i, 1)⁆ ≠ d - 1 := fun e => by
  have hC : ⁅f v (i, 0), f v (i, 1)⁆ = 1 :=
    commutatorElement_eq_one_iff_commute.2 (not_not.1 fun hnc =>
      hv ((hf.isIrreducibleTuple_iff v).1
        ((CassonHeegaard.isIrreducibleTuple_iff _).2 ⟨_, _, hnc⟩)))
  rw [hC, halfTrace_one] at e
  linarith

/-- At the tuples whose commutator is away from the ball the squeezed twist changes nothing. -/
theorem squeezedTwist_one_eq_self {i₀ : Fin g} (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : 0 < d ∧ d ≤ 1)
    {x : SUTwoTuple (Fin g × Fin 2)} (hx : d - 1 ≤ halfTrace ⁅x (i₀, 0), x (i₀, 1)⁆) :
    squeezedTwist d hd 1 x = x :=
  squeezedTwist_eq_self fun i hi => by
    obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
    exact hx

/-- The classes of the twisted pair count as those of any isotoped pair with the second map
squeezed. -/
theorem IsSplittingPair.sum_twist_eq (h : IsSplittingPair wU wV) {d : ℝ} (hd : 0 < d ∧ d ≤ 1)
    {Φ' Θ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ' : IsAmbientIsotopy Φ') (hΘ : IsAmbientIsotopy Θ) {m m' : ℤ}
    (hm : HasClassSum (Φ' 1 ∘ restriction wU) (restriction (CassonHeegaard.twistRight 1 wV))
      (irreduciblePairs g) m)
    (hm' : HasClassSum (Θ 1 ∘ restriction wU)
      (fun v => squeezedTwist d hd 1 (restriction wV v)) (irreduciblePairs g) m') : m = m' := by
  have sU := isSurfaceMap_restriction h.closure_range_left h.relator_left
  have sV := isSurfaceMap_restriction h.closure_range_right h.relator_right
  have ha : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set Ξ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) := fun r x =>
    Θ (Real.smoothTransition (2 * r - 1))
      (Φ' (Real.smoothTransition (2 * r) - Real.smoothTransition (2 * r - 1)) x) with hΞdef
  have hΞ : IsAmbientIsotopy Ξ := hΘ.comp hΦ' (ha.sub hb) hb
    (by simp [Real.smoothTransition.zero_of_nonpos])
    (Real.smoothTransition.zero_of_nonpos (by norm_num))
  have hpath : ContDiff ℝ ∞ fun t : ℝ => (1 + t) / 2 :=
    (contDiff_const.add contDiff_id).div_const 2
  have hhalf : ∀ t : ℝ, 2 * ((1 + t) / 2) - 1 = t := fun t => by ring
  have hfs : IsSmoothFamily fun t u => Ξ ((1 + t) / 2) (restriction wU u) := fun j =>
    ((hΞ.isSmoothFamily.comp (ψ := Ξ) (φ := fun _ => restriction wU) sU.smooth) j).reparam hpath
  have hhs : IsSmoothFamily fun t v => squeezedTwist d hd t (restriction wV v) :=
    IsSmoothFamily.squeezedTwist (δ := fun _ => d) (σ := fun t => t) sV.smooth contDiff_const
      contDiff_id fun _ => hd
  refine (hfs.isEquivariantFamily fun t => sU.comp hΞ _).classSum_eq
    (hhs.isEquivariantFamily fun t => sV.squeezedTwist hd t) isOpen_irreduciblePairs
    (fun p hp k => conjugate_mem_irreduciblePairs hp k) (fun p hp => hp) ?_ ?_ ?_
  · have hK3 := ((isCompact_squeezedTwist_meetings (d := d) (hd := hd) h hΞ).inter_right
      (isClosed_eq (continuous_fst.comp continuous_fst)
        ((continuous_const.add (continuous_snd.comp continuous_fst)).div_const 2) :
        IsClosed {q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
          q.1.1 = (1 + q.1.2) / 2})).image
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    convert hK3 using 1
    ext ⟨t, x⟩
    constructor
    · rintro ⟨ht, ⟨hu, hv⟩, e⟩
      exact ⟨(((1 + t) / 2, t), x),
        ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht, hu, hv, e⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨⟨r, t'⟩, y⟩, ⟨⟨-, ht, hu, hv, e⟩, he⟩, hq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain rfl : r = (1 + t') / 2 := he
      exact ⟨ht, ⟨hu, hv⟩, e⟩
  · have e0 : (fun u => Ξ ((1 + (0 : ℝ)) / 2) (restriction wU u)) = Φ' 1 ∘ restriction wU :=
      funext fun u => by
        simp only [hΞdef, hhalf]
        rw [Real.smoothTransition.zero_of_nonpos le_rfl,
          Real.smoothTransition.one_of_one_le (by norm_num), sub_zero, hΘ.zero]
        rfl
    have e0' : (fun v => squeezedTwist d hd 0 (restriction wV v)) =
        restriction (CassonHeegaard.twistRight 1 wV) :=
      funext fun v => by rw [squeezedTwist_zero, restriction_twistRight]
    rw [e0, e0']
    exact hm
  · have e1 : (fun u => Ξ ((1 + (1 : ℝ)) / 2) (restriction wU u)) = Θ 1 ∘ restriction wU :=
      funext fun u => by
        simp only [hΞdef, hhalf]
        rw [Real.smoothTransition.one_of_one_le le_rfl,
          Real.smoothTransition.one_of_one_le (by norm_num), sub_self, hΦ'.zero]
        rfl
    rw [e1]
    exact hm'

/-- Outside the ball the classes do not see the squeeze. -/
theorem IsSplittingPair.sum_outside_eq (h : IsSplittingPair wU wV) {i₀ : Fin g}
    (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : 0 < d ∧ d ≤ 1)
    {Φ Ψ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hΦ : IsAmbientIsotopy Φ) (hΨ : IsAmbientIsotopy Ψ)
    (hΨsphere : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
      Ψ t (Φ 1 (restriction wU u)) = squeezedTwist d hd 1 (restriction wV v) →
        halfTrace ⁅restriction wV v (i₀, 0), restriction wV v (i₀, 1)⁆ ≠ d - 1)
    {m m' : ℤ}
    (hm : HasClassSum (Φ 1 ∘ restriction wU) (restriction wV) (irreduciblePairs g ∩
      {p | d - 1 < halfTrace ⁅restriction wV p.2 (i₀, 0), restriction wV p.2 (i₀, 1)⁆}) m)
    (hm' : HasClassSum (Ψ 1 ∘ Φ 1 ∘ restriction wU)
      (fun v => squeezedTwist d hd 1 (restriction wV v)) (irreduciblePairs g ∩
      {p | d - 1 < halfTrace ⁅restriction wV p.2 (i₀, 0), restriction wV p.2 (i₀, 1)⁆}) m') :
    m = m' := by
  have sU := isSurfaceMap_restriction h.closure_range_left h.relator_left
  have sV := isSurfaceMap_restriction h.closure_range_right h.relator_right
  have sT := sV.squeezedTwist hd 1
  have hccont := sV.continuous_halfTrace_commutator i₀
  have hcc := sV.halfTrace_commutator_conjugate i₀
  have ha : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  set Θ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) := fun r x =>
    Ψ (Real.smoothTransition (2 * r - 1)) (Φ (Real.smoothTransition (2 * r)) x) with hΘdef
  have hΘ : IsAmbientIsotopy Θ := hΨ.comp hΦ ha hb
    (by simp [Real.smoothTransition.zero_of_nonpos])
    (Real.smoothTransition.zero_of_nonpos (by norm_num))
  have hpath : ContDiff ℝ ∞ fun t : ℝ => (1 + t) / 2 :=
    (contDiff_const.add contDiff_id).div_const 2
  have hhalf : ∀ t : ℝ, 2 * ((1 + t) / 2) - 1 = t := fun t => by ring
  have hΘpath : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Θ ((1 + t) / 2) x = Ψ (Real.smoothTransition t) (Φ 1 x) := fun t ht x => by
    simp only [hΘdef, hhalf]
    rw [Real.smoothTransition.one_of_one_le (x := 2 * ((1 + t) / 2)) (by linarith [ht.1])]
  have hfs : IsSmoothFamily fun t u => Θ ((1 + t) / 2) (restriction wU u) := fun j =>
    ((hΘ.isSmoothFamily.comp (ψ := Θ) (φ := fun _ => restriction wU) sU.smooth) j).reparam hpath
  refine (hfs.isEquivariantFamily fun t => sU.comp hΘ _).classSum_eq
    (sT.smooth.isEquivariantFamily fun _ => sT) (W := irreduciblePairs g ∩
      {p | d - 1 < halfTrace ⁅restriction wV p.2 (i₀, 0), restriction wV p.2 (i₀, 1)⁆})
    (isOpen_irreduciblePairs.inter (isOpen_lt continuous_const (hccont.comp continuous_snd)))
    (fun p hp k => ⟨conjugate_mem_irreduciblePairs hp.1 k, lt_of_lt_of_eq hp.2 (hcc k p.2).symm⟩)
    (fun p hp => hp.1) ?_ ?_ ?_
  · have hcl : IsClosed {q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
        (q.1.2 = 1 ∧ 1 / 2 ≤ q.1.1) ∧ d - 1 ≤
          halfTrace ⁅restriction wV q.2.2 (i₀, 0), restriction wV q.2.2 (i₀, 1)⁆} :=
      ((isClosed_eq (continuous_snd.comp continuous_fst) continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.comp continuous_fst))).inter
        (isClosed_le continuous_const (hccont.comp (continuous_snd.comp continuous_snd)))
    have hK4 := ((isCompact_squeezedTwist_meetings (d := d) (hd := hd) h hΘ).inter_right hcl).image
      (show Continuous fun q : (ℝ × ℝ) × SUTwoTuple (Fin g) × SUTwoTuple (Fin g) =>
        (2 * q.1.1 - 1, q.2) by fun_prop)
    convert hK4 using 1
    ext ⟨t, x⟩
    constructor
    · rintro ⟨ht, ⟨⟨hu, hv⟩, hx⟩, e⟩
      exact ⟨(((1 + t) / 2, 1), x),
        ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp, hu, hv, e⟩,
          ⟨rfl, by linarith [ht.1]⟩, le_of_lt hx⟩, Prod.ext (hhalf t) rfl⟩
    · rintro ⟨⟨⟨r, s₁⟩, y⟩, ⟨⟨hr, -, hu, hv, e⟩, ⟨h1, hr2⟩, hx⟩, hq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
      obtain rfl : s₁ = 1 := h1
      have hr' : (1 + (2 * r - 1)) / 2 = r := by ring
      have ht : 2 * r - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr2], by linarith [hr.2]⟩
      have e' := e
      rw [← hr', hΘpath _ ht] at e'
      refine ⟨ht, ⟨⟨hu, hv⟩, lt_of_le_of_ne hx (Ne.symm (hΨsphere _
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ _ _ e'))⟩, ?_⟩
      show Θ ((1 + (2 * r - 1)) / 2) _ = _
      rw [hr']
      exact e
  · have e0 : (fun u => Θ ((1 + (0 : ℝ)) / 2) (restriction wU u)) = Φ 1 ∘ restriction wU :=
      funext fun u => by
        rw [hΘpath 0 (by simp), Real.smoothTransition.zero_of_nonpos le_rfl, hΨ.zero]
        rfl
    rw [e0]
    refine hm.congr_right fun u v huv _ => ?_
    exact mem_of_superset ((isOpen_lt continuous_const hccont).mem_nhds huv.2) fun x hx =>
      (squeezedTwist_one_eq_self hi₀ hd (le_of_lt hx)).symm
  · have e1 : (fun u => Θ ((1 + (1 : ℝ)) / 2) (restriction wU u)) =
        Ψ 1 ∘ Φ 1 ∘ restriction wU := funext fun u => by
      rw [hΘpath 1 (by simp), Real.smoothTransition.one_of_one_le le_rfl]
      rfl
    rw [e1]
    exact hm'

/-- The classes split into those outside the ball and a degree in the gauge. -/
theorem sum_eq_outside_add_mul_tupleDegree {i₀ : Fin g} (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : d ≤ 1)
    {σ : ℤ}
    (hσ : ∀ x : SUTwoTuple (Fin g × Fin 2), InGauge (x (i₀, 0)) (x (i₀, 1)) →
      halfTrace ⁅x (i₀, 0), x (i₀, 1)⁆ < d - 1 → (differentialMatrix handleMap x).det ≠ 0 ∧
        (SignType.sign (differentialMatrix handleMap x).det : ℤ) = σ)
    {f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)} (hf : IsSurfaceMap f)
    (hh : IsSurfaceMap h) (hfr : ∀ u, relatorValue (f u) = 1) (hhr : ∀ v, relatorValue (h v) = 1)
    {c : SUTwoTuple (Fin g) → ℝ} (hC : ∀ v, halfTrace ⁅h v (i₀, 0), h v (i₀, 1)⁆ = c v)
    {S : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
    {r : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ}
    (hS : ∀ p ∈ S, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
      HasLocalSign f h p.1 p.2 (r p))
    (hcl : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v → f u = h v →
      ∃! p, p ∈ S ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v)
    (hne : ∀ u v, f u = h v → c v ≠ d - 1)
    [DecidablePred (· ∈ irreduciblePairs g ∩ {p | d - 1 < c p.2})] :
    ∑ p ∈ S, r p = ∑ p ∈ S with p ∈ irreduciblePairs g ∩ {p | d - 1 < c p.2}, r p +
      σ * tupleDegree (gaugeSystem (fun z => f (leftTuple z)) fun z => h (rightTuple z))
        (gaugeRegion i₀ d (fun z => f (leftTuple z)) fun z => h (rightTuple z)) 1 := by
  have hcc : ∀ k v, c (conjugate k v) = c v := fun k v => by
    rw [← hC, ← hC]
    exact hh.halfTrace_commutator_conjugate i₀ k v
  have hCf : ∀ {u v}, f u = h v → halfTrace ⁅f u (i₀, 0), f u (i₀, 1)⁆ = c v := fun {u v} e => by
    rw [e, hC]
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ irreduciblePairs g ∩ {p | d - 1 < c p.2})]
  congr 1
  refine sum_eq_mul_tupleDegree_gaugeSystem hi₀ hd hσ hf hh hfr hhr (fun p hp => ?_)
    fun u v hu hv hlt e => ?_
  · obtain ⟨hpS, hpW⟩ := Finset.mem_filter.1 hp
    obtain ⟨hu, hv, hs⟩ := hS p hpS
    exact ⟨(hCf hs.1).trans_lt (lt_of_le_of_ne (not_lt.1 fun hlt => hpW ⟨⟨hu, hv⟩, hlt⟩)
      (hne _ _ hs.1)), hs⟩
  · rw [hCf e] at hlt
    obtain ⟨p, ⟨hp, k, hk1, hk2⟩, huniq⟩ := hcl u v hu hv e
    refine ⟨p, ⟨Finset.mem_filter.2 ⟨hp, fun hpW => ?_⟩, k, hk1, hk2⟩, fun q ⟨hq, hqk⟩ =>
      huniq q ⟨(Finset.mem_filter.1 hq).1, hqk⟩⟩
    rw [← hk2, hcc] at hlt
    exact lt_asymm hlt hpW.2

/-- An isotopy keeps the meetings with the squeezed twist off the sphere and makes them
transverse. -/
theorem IsSplittingPair.exists_isotopy_squeezed (h : IsSplittingPair wU wV) {i₀ : Fin g}
    (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : 0 < d ∧ d ≤ 1)
    {Φ : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hΦ : IsAmbientIsotopy Φ)
    (hsphere : ∀ u v, Φ 1 (restriction wU u) = restriction wV v →
      halfTrace ⁅restriction wV v (i₀, 0), restriction wV v (i₀, 1)⁆ ≠ d - 1) :
    ∃ Ψ, IsAmbientIsotopy Ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
        Ψ t (Φ 1 (restriction wU u)) = squeezedTwist d hd 1 (restriction wV v) →
          halfTrace ⁅restriction wV v (i₀, 0), restriction wV v (i₀, 1)⁆ ≠ d - 1) ∧
      ∃ (R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g)))
        (s : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) → ℤ),
        (∀ p ∈ R, IsIrreducibleTuple p.1 ∧ IsIrreducibleTuple p.2 ∧
          HasLocalSign (Ψ 1 ∘ Φ 1 ∘ restriction wU)
            (fun v => squeezedTwist d hd 1 (restriction wV v)) p.1 p.2 (s p)) ∧
        ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v →
          Ψ 1 (Φ 1 (restriction wU u)) = squeezedTwist d hd 1 (restriction wV v) →
          ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v := by
  have sV := isSurfaceMap_restriction h.closure_range_right h.relator_right
  have sf := (isSurfaceMap_restriction h.closure_range_left h.relator_left).comp hΦ 1
  have sT := sV.squeezedTwist hd 1
  have hK : IsCompact {x : SUTwoTuple (Fin g) × SUTwoTuple (Fin g) |
      IsIrreducibleTuple x.1 ∧ IsIrreducibleTuple x.2 ∧
        Φ 1 (restriction wU x.1) = squeezedTwist d hd 1 (restriction wV x.2)} := by
    have hK2 := ((isCompact_squeezedTwist_meetings (d := d) (hd := hd) h hΦ).inter_right
      ((isClosed_singleton (x := ((1 : ℝ), (1 : ℝ)))).preimage continuous_fst)).image continuous_snd
    convert hK2 using 1
    ext x
    constructor
    · rintro ⟨hu, hv, e⟩
      exact ⟨((1, 1), x), ⟨⟨by simp, by simp, hu, hv, e⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨ts, y⟩, ⟨⟨-, -, hu, hv, e⟩, he⟩, rfl⟩
      obtain rfl : ts = (1, 1) := he
      exact ⟨hu, hv, e⟩
  obtain ⟨Ψ, hΨ, hΨN, hR⟩ := sf.exists_isAmbientIsotopy_signs sT hK
    (N := {x | halfTrace ⁅restriction wV x.2 (i₀, 0), restriction wV x.2 (i₀, 1)⁆ ≠ d - 1})
    (isOpen_ne_fun ((sV.continuous_halfTrace_commutator i₀).comp continuous_snd) continuous_const)
    fun x hx he => hsphere x.1 x.2 (hx.2.2.trans (squeezedTwist_one_eq_self hi₀ hd he.ge)) he
  refine ⟨Ψ, hΨ, fun t ht u v e => ?_, hR⟩
  rcases em (IsIrreducibleTuple v) with hv | hv
  · exact hΨN t ht u v (((sf.comp hΨ t).isIrreducibleTuple_iff u).1
      (show IsIrreducibleTuple (Ψ t (Φ 1 (restriction wU u))) from
        e ▸ (sT.isIrreducibleTuple_iff v).2 hv)) hv e
  · exact sV.halfTrace_commutator_ne i₀ hd.2 hv

/-- A radius at which the handle map has one sign and which the meetings avoid. -/
theorem exists_radius {i₀ : Fin g} {h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hh : IsSurfaceMap h) {f : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)}
    (hf : IsSurfaceMap f) {R : Finset (SUTwoTuple (Fin g) × SUTwoTuple (Fin g))}
    (hcl : ∀ u v, IsIrreducibleTuple u → IsIrreducibleTuple v → f u = h v →
      ∃! p, p ∈ R ∧ ∃ k, conjugate k p.1 = u ∧ conjugate k p.2 = v) {d₀ : ℝ}
    (hd₀ : 0 < d₀ ∧ d₀ ≤ 1) :
    ∃ d, (0 < d ∧ d ≤ 1) ∧ d ≤ d₀ ∧
      ∀ u v, f u = h v → halfTrace ⁅h v (i₀, 0), h v (i₀, 1)⁆ ≠ d - 1 := by
  set c := fun v => halfTrace ⁅h v (i₀, 0), h v (i₀, 1)⁆ with hcdef
  obtain ⟨d, ⟨hdd₀, hdR⟩, hd0⟩ : ∃ d : ℝ,
      (d ≤ d₀ ∧ ∀ p ∈ R, c p.2 ≠ -1 → d - 1 < c p.2) ∧ 0 < d :=
    ((((eventually_le_nhds hd₀.1).and
      ((R.finite_toSet.eventually_all).2 fun p _ => show ∀ᶠ d in 𝓝 (0 : ℝ),
          c p.2 ≠ -1 → d - 1 < c p.2 from by
        by_cases hp : c p.2 = -1
        · exact Eventually.of_forall fun _ h' => absurd hp h'
        · have h1 : -1 < c p.2 := lt_of_le_of_ne (halfTrace_mem_Icc _).1 (Ne.symm hp)
          exact (eventually_lt_nhds (show (0 : ℝ) < c p.2 + 1 by linarith)).mono
            fun _ h' _ => by linarith)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨d, ⟨hd0, hdd₀.trans hd₀.2⟩, hdd₀, fun u v e he => ?_⟩
  rcases em (IsIrreducibleTuple v) with hv | hv
  · obtain ⟨p, ⟨hp, k, -, rfl⟩, -⟩ :=
      hcl u v ((hf.isIrreducibleTuple_iff u).1 (e ▸ (hh.isIrreducibleTuple_iff v).2 hv)) hv e
    rw [hh.halfTrace_commutator_conjugate] at he
    have := hdR p hp (by rw [hcdef]; simp only [he]; linarith)
    simp only [hcdef, he] at this
    linarith
  · exact hh.halfTrace_commutator_ne i₀ (hdd₀.trans hd₀.2) hv he

/-- Two homotopies of the first map and the squeeze of the second change the degree in the gauge
by twice the sign of the handle map times a determinant of exponent sums. -/
theorem tupleDegree_squeezed_eq {i₀ : Fin g} (hi₀ : (i₀ : ℕ) = 0) {d : ℝ} (hd : 0 < d ∧ d ≤ 1)
    {σ : ℤ}
    (hσ : ∀ x : SUTwoTuple (Fin g × Fin 2), InGauge (x (i₀, 0)) (x (i₀, 1)) →
      halfTrace ⁅x (i₀, 0), x (i₀, 1)⁆ < d - 1 →
      (SignType.sign (differentialMatrix handleMap x).det : ℤ) = σ)
    {G P : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    {Q : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hG : IsSmoothFamily G)
    (hP : IsSmoothFamily P) (hQ : IsSmoothFamily fun _ => Q)
    (hGr : ∀ z, relatorValue (G 1 z) = 1) (hPr : ∀ t z, relatorValue (P t z) = 1)
    (hQr : ∀ z, relatorValue (Q z) = 1) (hGP : P 0 = G 1)
    (hG1 : ∀ z, G 1 z = Q z → halfTrace ⁅Q z (i₀, 0), Q z (i₀, 1)⁆ ≠ d - 1)
    (hP1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, P t z = squeezedTwist d hd 1 (Q z) →
      halfTrace ⁅Q z (i₀, 0), Q z (i₀, 1)⁆ ≠ d - 1)
    {w : Fin g × Fin 2 → FreeGroup (Fin g × Fin 2)} (hw : differenceMap (G 0) Q = wordMap w) :
    tupleDegree (gaugeSystem (P 1) fun z => squeezedTwist d hd 1 (Q z))
        (gaugeRegion i₀ d (P 1) fun z => squeezedTwist d hd 1 (Q z)) 1 =
      tupleDegree (gaugeSystem (G 1) Q) (gaugeRegion i₀ d (G 1) Q) 1 +
        2 * (σ * (exponentMatrix w).det) := by
  have hG₁ : IsSmoothFamily fun _ => G 1 := fun j => (hG j).reparam contDiff_const
  rw [← tupleDegree_gaugeSystem_eq_of_isotopy hi₀ hd.2 (F := P) hP
    (IsSmoothFamily.squeezedTwist hQ contDiff_const contDiff_const fun _ => hd) hPr
    (fun z => (relatorValue_squeezedTwist 1 _).trans (hQr z)) (fun t ht z e => by
      rw [e, commutator_squeezedTwist]
      exact hP1 t ht z e),
    hGP, tupleDegree_gaugeSystem_squeezedTwist hi₀ hd hG₁ hQ hGr hQr fun z hz e => by
      obtain ⟨huv, -⟩ := eq_of_gaugeSystem_eq_one hi₀ hd.2 (hGr z) (hQr z) hz e
      rw [huv]
      exact hG1 z huv,
    tupleDegree_handleMap_differenceMap hi₀ hd.1 hσ hG hQ hw]

/-- One regluing by the twist changes the intersection number by twice the twist determinant. -/
theorem IsSplittingPair.intersectionNumber_twistRight_one (h : IsSplittingPair wU wV)
    (hg : 0 < g) :
    intersectionNumber wU (CassonHeegaard.twistRight 1 wV) - intersectionNumber wU wV =
      2 * (-1) ^ g * twistDet wU wV := by
  classical
  set i₀ : Fin g := ⟨0, hg⟩
  have hi₀ : (i₀ : ℕ) = 0 := rfl
  obtain ⟨d₀, hd₀, σ, hσ1, hσ⟩ := exists_sign_det_handleMap hg
  obtain ⟨Φ, n, hΦ, hn⟩ := h.exists_isAmbientIsotopy_hasIntersectionNumber
  obtain ⟨Φ', n', hΦ', hn'⟩ := (h.twistRight 1).exists_isAmbientIsotopy_hasIntersectionNumber
  rw [h.intersectionNumber_eq hn, (h.twistRight 1).intersectionNumber_eq hn']
  obtain ⟨-, -, -, R, s, hR, hcl, rfl⟩ := hn
  obtain ⟨-, -, -, R'', s'', hR'', hcl'', rfl⟩ := hn'
  rw [homologyMatrix_twistRight]
  have sU := isSurfaceMap_restriction h.closure_range_left h.relator_left
  have sV := isSurfaceMap_restriction h.closure_range_right h.relator_right
  have relV : ∀ v, relatorValue (restriction wV v) = 1 := fun v =>
    relatorValue_restriction h.relator_right v
  have sf₁ := sU.comp hΦ 1
  have relf₁ : ∀ u, relatorValue (Φ 1 (restriction wU u)) = 1 := fun u =>
    (hΦ.relatorValue_map 1 _).trans (relatorValue_restriction h.relator_left u)
  obtain ⟨d, hd, hdd₀, hsphere⟩ := exists_radius (i₀ := i₀) sV sf₁ hcl hd₀
  have hσd : ∀ x : SUTwoTuple (Fin g × Fin 2), InGauge (x (i₀, 0)) (x (i₀, 1)) →
      halfTrace ⁅x (i₀, 0), x (i₀, 1)⁆ < d - 1 → (differentialMatrix handleMap x).det ≠ 0 ∧
        (SignType.sign (differentialMatrix handleMap x).det : ℤ) = σ := fun x hx hxd => by
    have hs := hσ x hx (hxd.trans_le (by linarith))
    refine ⟨fun h0 => ?_, hs⟩
    rw [h0, sign_zero] at hs
    rcases hσ1 with e | e <;> simp [e] at hs
  obtain ⟨Ψ, hΨ, hΨsphere, R', s', hR', hcl'⟩ := h.exists_isotopy_squeezed hi₀ hd hΦ hsphere
  set T := fun v => squeezedTwist d hd 1 (restriction wV v) with hTdef
  have sT : IsSurfaceMap T := sV.squeezedTwist hd 1
  have hTC : ∀ v, halfTrace ⁅T v (i₀, 0), T v (i₀, 1)⁆ =
      halfTrace ⁅restriction wV v (i₀, 0), restriction wV v (i₀, 1)⁆ := fun v => by
    simp only [hTdef, commutator_squeezedTwist]
  have hWc := fun p (hp : p ∈ irreduciblePairs g ∩
      {p | d - 1 < halfTrace ⁅restriction wV p.2 (i₀, 0), restriction wV p.2 (i₀, 1)⁆}) k =>
    (⟨conjugate_mem_irreduciblePairs hp.1 k,
      lt_of_lt_of_eq hp.2 (sV.halfTrace_commutator_conjugate i₀ k p.2).symm⟩ :
      (conjugate k p.1, conjugate k p.2) ∈ irreduciblePairs g ∩
      {p | d - 1 < halfTrace ⁅restriction wV p.2 (i₀, 0), restriction wV p.2 (i₀, 1)⁆})
  have hout := h.sum_outside_eq hi₀ hd hΦ hΨ hΨsphere
    (HasClassSum.restrict (fun p hp => (hR p hp).2.2) hcl (fun p hp => hp.1) hWc)
    (HasClassSum.restrict (fun p hp => (hR' p hp).2.2) hcl' (fun p hp => hp.1) hWc)
  have hb : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hΘ := hΨ.comp hΦ
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id) :
      ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (2 * r)) hb
    (by simp [Real.smoothTransition.zero_of_nonpos])
    (Real.smoothTransition.zero_of_nonpos (by norm_num))
  have hall := h.sum_twist_eq hd hΦ' hΘ (m := ∑ p ∈ R'', s'' p) (m' := ∑ p ∈ R', s' p)
    ⟨R'', s'', fun p hp => ⟨⟨(hR'' p hp).1, (hR'' p hp).2.1⟩, (hR'' p hp).2.2⟩,
      fun u v huv e => hcl'' u v huv.1 huv.2 e, rfl⟩ (by
    norm_num [Real.smoothTransition.one_of_one_le, Function.comp_def]
    exact ⟨R', s', fun p hp => ⟨⟨(hR' p hp).1, (hR' p hp).2.1⟩, (hR' p hp).2.2⟩,
      fun u v huv e => hcl' u v huv.1 huv.2 e, rfl⟩)
  have hFs : IsSmoothFamily fun _ z => restriction wU (leftTuple (g := g) z) :=
    sU.smooth.comp isSmoothFamily_leftTuple
  have hHs : IsSmoothFamily fun _ z => restriction wV (rightTuple (g := g) z) :=
    sV.smooth.comp isSmoothFamily_rightTuple
  have hdeg := tupleDegree_squeezed_eq hi₀ hd (fun x hx hxd => (hσd x hx hxd).2)
    (G := fun t z => Φ t (restriction wU (leftTuple z)))
    (P := fun t z => Ψ t (Φ 1 (restriction wU (leftTuple z))))
    (Q := fun z => restriction wV (rightTuple z)) (hΦ.isSmoothFamily.comp hFs)
    (hΨ.isSmoothFamily.comp (sf₁.smooth.comp isSmoothFamily_leftTuple)) hHs (fun z => relf₁ _)
    (fun t z => (hΨ.relatorValue_map t _).trans (relf₁ _)) (fun z => relV _)
    (funext fun z => hΨ.zero _) (fun z e => hsphere _ _ e) (fun t ht z e => hΨsphere t ht _ _ e)
    (w := differenceWord wU wV) (by simp only [hΦ.zero]; exact (wordMap_differenceWord wU wV).symm)
  rw [det_exponentMatrix_differenceWord] at hdeg
  have hσσ : σ * σ = 1 := by rcases hσ1 with e | e <;> simp [e]
  have h1 := sum_eq_outside_add_mul_tupleDegree hi₀ hd.2 hσd sf₁ sV relf₁ relV (fun v => rfl) hR
    hcl hsphere
  have h2 := sum_eq_outside_add_mul_tupleDegree hi₀ hd.2 hσd (sf₁.comp hΨ 1) sT
    (fun u => (hΨ.relatorValue_map 1 _).trans (relf₁ u))
    (fun v => (relatorValue_squeezedTwist 1 _).trans (relV v)) hTC hR' hcl'
    fun u v e => hΨsphere 1 (by simp) u v e
  rw [hall, h1, h2, hout, twistDet]
  simp only [Function.comp_apply, hTdef] at hdeg ⊢
  rw [hdeg]
  linear_combination (2 * (homologyMatrix wU wV).det.sign * (-1 : ℤ) ^ g *
    (homologyMatrix wU fun j => if (j.1 : ℕ) = 0 then 1 else wV j).det) * hσσ

/-- Regluing the second handlebody by the `k`th power of the twist changes the intersection number
by `2 * k * (-1) ^ g` times the twist determinant. -/
theorem IsSplittingPair.intersectionNumber_twistRight (h : IsSplittingPair wU wV) (hg : 0 < g)
    (k : ℤ) :
    intersectionNumber wU (CassonHeegaard.twistRight k wV) - intersectionNumber wU wV =
      2 * k * (-1) ^ g * twistDet wU wV := by
  rw [sub_eq_zsmul_of_twist_step (N := intersectionNumber wU)
    (fun w hw => hw.intersectionNumber_twistRight_one hg) h k]
  ring

end Canon.CassonHeegaard

end
