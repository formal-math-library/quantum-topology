import Canon.Lemmas.OblomkovRozansky.HyperQuasiIso
import Canon.Lemmas.OblomkovRozansky.InvariantCech
import Canon.Lemmas.OblomkovRozansky.TripleCohomologyFinite.Invariant
import Canon.Lemmas.StatementNotions.OblomkovRozansky.LineBundle
import Canon.OblomkovRozansky.FreeHilbertCohomology
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The hypercohomology of the line bundles on the free flag Hilbert scheme of two points

Every class is that of a Čech cochain without forms and with values fixed by the radical
(`exists_invariant_representative`), and an invariant section gives a class
(`exists_section_class`).  For `n = 2` this makes the hypercohomology of the line bundle of degree
`m` that of `O(m)` on the projective line with coefficients in the polynomials in the two diagonal
entries: sections in `t = 2 k`, even, for `0 ≤ k ≤ m`, first cohomology in `t = 2 k + 1`, odd, for
`m < k < 0`, and nothing else.

## Main results

* `StatementNotions.FreeHilbertTwo.finrank_sections`, `finrank_first`: the dimensions.
* `StatementNotions.FreeHilbertTwo.subsingleton_of_degree`: the vanishing in the other degrees.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky FreeTriple PeriodicComplex

namespace StatementNotions.FreeHilbertTwo

/-- The erasures and initial segments of an ordered pair. -/
theorem pair_facts {n : ℕ} {c c' : ChartIndex n} (h : c < c') :
    ({c, c'} : Finset (ChartIndex n)).erase c = {c'} ∧
      ({c, c'} : Finset (ChartIndex n)).erase c' = {c} ∧
      ({c, c'} : Finset (ChartIndex n)).filter (· < c) = ∅ ∧
      ({c, c'} : Finset (ChartIndex n)).filter (· < c') = {c} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext v <;>
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty] <;> grind

/-! ### Invariant cochains -/

section Invariant

variable {n : ℕ} (P : PeriodicComplex n)

/-- A form of degree zero is closed exactly if the root subgroups fix its value. -/
theorem ceMap_single_iff_fixed (J : Finset (ChartIndex n)) (v : P.Local J) :
    ceMap (P.isRationalRep_localRep J) (Pi.single ∅ v) = 0 ↔
      ∀ a c, P.localRep J (rootSubgroup a c) v = v := by
  rw [ceMap_single_eq_zero_iff]
  refine forall_congr' fun a => ⟨fun h c => rootSubgroup_apply_eq_self _ h c, fun h => ?_⟩
  rw [rootLie_eq, funext h, curveDeriv_const]

/-- A cycle of a degree is the same as a cochain of that degree killed by the differential. -/
theorem differential_cycle {q t : ℤ} {ε : ZMod 2} (c : P.hyperCycles q t ε) :
    P.hyperDifferential (c : P.Cochain) = 0 :=
  (coverProjection_hyperDifferential fun T => (c.2.1 ∅ T).1 rfl).symm.trans c.2.2

/-- **Every class has a representative without forms with invariant values.** -/
theorem exists_invariant_representative {q t : ℤ} {ε : ZMod 2} (z : P.Hypercohomology q t ε) :
    ∃ c : P.hyperCycles q t ε, Submodule.Quotient.mk c = z ∧
      (∀ J T, T ≠ ∅ → (c : P.Cochain) J T = 0) ∧
      ∀ J a s, P.localRep J (rootSubgroup a s) ((c : P.Cochain) J ∅) = (c : P.Cochain) J ∅ := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨y, hy, hw, hce⟩ := exists_invariant_cycle x.2.1 (differential_cycle P x)
  have hb : (P.coverProjection * P.hyperDifferential) y ∈ P.hyperBoundaries q t ε := ⟨y, hy, rfl⟩
  have e : (P.coverProjection * P.hyperDifferential) y = P.hyperDifferential y :=
    coverProjection_hyperDifferential fun T => (hy ∅ T).1 rfl
  have hsup : ∀ J T, T ≠ ∅ → ((x : P.Cochain) - P.hyperDifferential y) J T = 0 := fun J T hT => by
    rw [← hw, formsPart_apply, if_neg (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hT))]
  refine ⟨x - ⟨_, P.hyperBoundaries_le_hyperCycles q t ε hb⟩, ?_, fun J T hT => ?_,
    fun J a s => ?_⟩
  · rw [Submodule.Quotient.mk_sub]
    exact sub_eq_self.2 ((Submodule.Quotient.mk_eq_zero _).2 hb)
  · show ((x : P.Cochain) - (P.coverProjection * P.hyperDifferential) y) J T = 0
    rw [e, hsup J T hT]
  · show P.localRep J (rootSubgroup a s)
      (((x : P.Cochain) - (P.coverProjection * P.hyperDifferential) y) J ∅) =
        ((x : P.Cochain) - (P.coverProjection * P.hyperDifferential) y) J ∅
    rw [e]
    refine (ceMap_single_iff_fixed P J _).1 ?_ a s
    convert hce J
    funext T
    by_cases hT : T = ∅
    · subst hT; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hT, hsup J T hT]

/-- The alternating restrictions of one section on every chart cancel. -/
theorem sum_restriction_eq_zero (m : P.carrier) {y : ∀ J, P.Local J}
    (h1 : ∀ J, J.card = 1 → y J = P.toLocal J m) (h0 : ∀ J, J.card ≠ 1 → y J = 0)
    (J : Finset (ChartIndex n)) :
    ∑ i ∈ J, (-1 : ℂ) ^ (J.filter (· < i)).card • P.restriction (J.erase i) J (y (J.erase i)) =
      0 := by
  by_cases hJ : J.card = 2
  · obtain ⟨c, c', hlt, rfl⟩ : ∃ c c', c < c' ∧ J = {c, c'} := by
      obtain ⟨c, c', hne, rfl⟩ := Finset.card_eq_two.1 hJ
      rcases lt_or_gt_of_ne hne with h | h
      exacts [⟨c, c', h, rfl⟩, ⟨c', c, h, Finset.pair_comm c c'⟩]
    have hres : ∀ v, v ∈ ({c, c'} : Finset (ChartIndex n)) →
        P.restriction {v} {c, c'} (y {v}) = P.toLocal {c, c'} m := fun v hv => by
      rw [h1 _ (Finset.card_singleton v), LinearMap.coe_restrictScalars]
      exact LocalizedCech.restrict_apply (fun w : ChartIndex n => chartFunction w) P.toLocal
        (Finset.singleton_subset_iff.2 hv) m
    obtain ⟨e1, e2, f1, f2⟩ := pair_facts hlt
    rw [Finset.sum_pair hlt.ne, e1, e2, f1, f2, hres c' (by simp), hres c (by simp),
      Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_smul, neg_one_smul,
      add_neg_cancel]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [h0 _ fun e => hJ (by rw [← Finset.card_erase_add_one hi, e]), map_zero, smul_zero]

/-- **An invariant homogeneous closed section gives a class, with it on every chart.** -/
theorem exists_section_class {q t : ℤ} {ε : ZMod 2} {m : P.carrier}
    (hroot : ∀ a c, P.rep (rootSubgroup a c) m = m)
    (ht : ∀ s : StrongGroup Unit n 1, P.rep (strongIncl Unit n 1 s) m =
      ((s.2.2.1 : ℂ) ^ (-q) * (s.2.2.2 : ℂ) ^ (-t)) • m)
    (hs : P.sign m = (-1 : ℂ) ^ ε.val • m) (hd : P.differential m = 0) :
    ∃ c : P.hyperCycles q t ε, ∀ w, (c : P.Cochain) {w} ∅ = P.toLocal {w} m := by
  classical
  let x : P.Cochain := fun J => if J.card = 1 then Pi.single ∅ (P.toLocal J m) else 0
  have hx1 : ∀ J, J.card = 1 → x J = Pi.single ∅ (P.toLocal J m) := fun J h => if_pos h
  have hx : x ∈ P.gradedCochains q t ε := fun J T => by
    by_cases hJ : J.card = 1
    swap
    · rw [show x J = 0 from if_neg hJ]
      exact ⟨fun _ => rfl, by simp, fun s => by simp⟩
    rw [hx1 J hJ]
    by_cases hT : T = ∅
    swap
    · rw [Pi.single_eq_of_ne hT]
      exact ⟨fun _ => rfl, by simp, fun s => by simp⟩
    subst hT
    rw [Pi.single_eq_same]
    refine ⟨fun e => absurd hJ (by simp [e]), ?_, fun s => ?_⟩
    · rw [show P.localMap J P.sign (P.toLocal J m) = P.toLocal J (P.sign m) from
        LocalizedCech.localEnd_apply _ _ _ _ _, hs, LinearMap.map_smul_of_tower, hJ,
        Finset.card_empty]
      congr 1
      ring
    · rw [localRep_toLocal, ht, LinearMap.map_smul_of_tower, monomialWeight, Finset.prod_empty,
        MonoidHom.one_apply, Units.val_one, one_smul, hJ]
      simp
  refine ⟨⟨x, hx, ?_⟩, fun w => ?_⟩
  · show (P.coverProjection * P.hyperDifferential) x = 0
    rw [Module.End.mul_apply, coverProjection_hyperDifferential fun T => (hx ∅ T).1 rfl]
    funext J T
    have hd' : P.localMap J P.differential (x J T) = 0 := by
      by_cases hJ : J.card = 1
      · rw [hx1 J hJ]
        by_cases hT : T = ∅
        · rw [hT, Pi.single_eq_same, show P.localMap J P.differential (P.toLocal J m) =
            P.toLocal J (P.differential m) from LocalizedCech.localEnd_apply _ _ _ _ _, hd,
            map_zero]
        · rw [Pi.single_eq_of_ne hT, map_zero]
      · rw [show x J = 0 from if_neg hJ, Pi.zero_apply, map_zero]
    have hce : ceMap (P.isRationalRep_localRep J) (x J) = 0 := by
      by_cases hJ : J.card = 1
      · rw [hx1 J hJ, ceMap_single_iff_fixed]
        exact fun a c => by rw [localRep_toLocal, hroot]
      · rw [show x J = 0 from if_neg hJ, map_zero]
    rw [hyperDifferential_apply, hd', hce, Pi.zero_apply, smul_zero, smul_zero, zero_add, add_zero]
    by_cases hT : T = ∅
    · subst hT
      exact sum_restriction_eq_zero P m (y := fun K => x K ∅)
        (fun K hK => by rw [hx1 K hK, Pi.single_eq_same])
        (fun K hK => by rw [show x K = 0 from if_neg hK, Pi.zero_apply]) J
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hzero : x (J.erase i) T = 0 := by
        by_cases hK : (J.erase i).card = 1
        · rw [hx1 _ hK, Pi.single_eq_of_ne hT]
        · rw [show x (J.erase i) = 0 from if_neg hK, Pi.zero_apply]
      rw [hzero, map_zero, smul_zero]
  · show x {w} ∅ = _
    rw [hx1 _ (Finset.card_singleton w), Pi.single_eq_same]

set_option synthInstance.maxHeartbeats 100000 in
/-- A map with a map back, composing with it both ways to the multiplication with a function that
is nowhere zero on the stable locus, is a quasi-isomorphism there. -/
theorem stableQuasiIsos_of_inverse {Q : PeriodicComplex n} (f : P ⟶ Q)
    (g : Q.carrier →ₗ[functions n] P.carrier) (v : functions n)
    (hv : ∀ p ∈ stableLocus n, evalAt p v ≠ 0)
    (hg : ∀ x, g (Q.differential x) = P.differential (g x))
    (hfg : ∀ x, f.linear (g x) = v • x) (hgf : ∀ x, g (f.linear x) = v • x) :
    stableQuasiIsos n f := fun p hp => by
  let G : Q.Homology →ₗ[functions n] P.Homology := endomorphismHomologyMap g hg
  have hFG : ∀ y, homologyMap f (G y) = v • y := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (hfg x.1))
  have hGF : ∀ y, G (homologyMap f y) = v • y := fun y => by
    induction y using Submodule.Quotient.induction_on with
    | H x => exact congrArg Submodule.Quotient.mk (Subtype.ext (hgf x.1))
  let u : nonvanishing p := ⟨v, isUnit_iff_ne_zero.2 (hv p hp)⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · induction y using LocalizedModule.induction_on with
    | h x s =>
      rw [LocalizedModule.map_mk] at hy
      obtain ⟨c, hc⟩ := LocalizedModule.mk_eq.1 (hy.trans (LocalizedModule.zero_mk s).symm)
      refine (LocalizedModule.mk_eq.2 ⟨c * u, ?_⟩).trans (LocalizedModule.zero_mk s)
      have e := congrArg G hc
      simp only [Submonoid.smul_def, map_smul, map_zero, smul_zero, hGF] at e
      simp only [Submonoid.smul_def, smul_zero, mul_smul, u, smul_comm v]
      simpa only [smul_comm v] using e
  · induction y using LocalizedModule.induction_on with
    | h x s =>
      refine ⟨LocalizedModule.mk (G x) (u * s), ?_⟩
      rw [LocalizedModule.map_mk, hFG]
      exact LocalizedModule.mk_cancel_common_left u s x

end Invariant

/-! ### The complex of the two charts -/

variable {m : ℤ}

/-- The intersection of the two charts. -/
abbrev both : Finset (ChartIndex 2) :=
  {chart 0, chart 1}

theorem chart_ne : chart 0 ≠ chart 1 := fun e => by
  simpa using chart_injective e

theorem card_both : both.card = 2 :=
  Finset.card_pair chart_ne

theorem eq_empty_or_chart_or_both (J : Finset (ChartIndex 2)) :
    J = ∅ ∨ (∃ a, J = {chart a}) ∨ J = both := by
  by_cases h0 : chart 0 ∈ J <;> by_cases h1 : chart 1 ∈ J
  · refine Or.inr (Or.inr (Finset.ext fun w => ?_))
    obtain ⟨a, rfl⟩ := eq_chart w
    fin_cases a <;> simp [h0, h1]
  · refine Or.inr (Or.inl ⟨0, Finset.ext fun w => ?_⟩)
    obtain ⟨a, rfl⟩ := eq_chart w
    fin_cases a <;> simp [h0, h1, chart_ne.symm]
  · refine Or.inr (Or.inl ⟨1, Finset.ext fun w => ?_⟩)
    obtain ⟨a, rfl⟩ := eq_chart w
    fin_cases a <;> simp [h0, h1, chart_ne]
  · refine Or.inl (Finset.ext fun w => ?_)
    obtain ⟨a, rfl⟩ := eq_chart w
    fin_cases a <;> simp [h0, h1]

theorem singleton_subset_both (a : Fin 2) : ({chart a} : Finset (ChartIndex 2)) ⊆ both := by
  fin_cases a <;> simp

theorem localMap_sign (J : Finset (ChartIndex 2)) (z : (lineBundle m).Local J) :
    (lineBundle m).localMap J (lineBundle m).sign z = z := by
  induction z using LocalizedModule.induction_on with
  | h x s => exact LocalizedModule.map_mk _ _ x s

theorem localMap_differential (J : Finset (ChartIndex 2)) (z : (lineBundle m).Local J) :
    (lineBundle m).localMap J (lineBundle m).differential z = 0 := by
  rw [show (lineBundle m).localMap J (lineBundle m).differential = 0 from map_zero _,
    LinearMap.zero_apply]

/-- A component of the wrong parity vanishes. -/
theorem eq_zero_of_parity {q t : ℤ} {ε : ZMod 2} {x : (lineBundle m).Cochain}
    (hx : x ∈ (lineBundle m).gradedCochains q t ε) (J : Finset (ChartIndex 2))
    (T : Finset (Root 2 1)) (h : Odd (ε.val + J.card + 1 + T.card)) : x J T = 0 := by
  have e := (hx J T).2.1
  rw [localMap_sign, h.neg_one_pow, neg_one_smul] at e
  have h2 : (2 : ℂ) • x J T = 0 := by
    rw [two_smul]; nth_rw 1 [e]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- An invariant component is a section of the weight of its degree. -/
theorem isWeight_component {q t : ℤ} {ε : ZMod 2} {x : (lineBundle m).Cochain}
    (hx : x ∈ (lineBundle m).gradedCochains q t ε) (J : Finset (ChartIndex 2))
    (hfix : ∀ a c, (lineBundle m).localRep J (rootSubgroup a c) (x J ∅) = x J ∅) :
    IsWeight q (t + 1 - J.card) (x J ∅) := by
  refine ⟨fun c => hfix root c, fun s => ?_⟩
  have e := (hx J ∅).2.2 s
  rw [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul] at e
  rw [e]
  congr 3
  ring

theorem isWeight_fixed {J : Finset (ChartIndex 2)} {q t : ℤ} {z : (lineBundle m).Local J}
    (hz : IsWeight q t z) (a : Root 2 1) (c : ℂ) :
    (lineBundle m).localRep J (rootSubgroup a c) z = z := by
  rw [eq_root a]
  exact hz.1 c

theorem isWeight_restriction {I J : Finset (ChartIndex 2)} (hIJ : I ⊆ J) {q t : ℤ}
    {z : (lineBundle m).Local I} (hz : IsWeight q t z) :
    IsWeight q t ((lineBundle m).restriction I J z) :=
  ⟨fun c => by rw [← restriction_localRep hIJ, hz.1],
    fun s => by rw [← restriction_localRep hIJ, hz.2, map_smul]⟩

theorem sliceValue_restriction {I J : Finset (ChartIndex 2)} (hIJ : I ⊆ J)
    (z : (lineBundle m).Local I) (x₀ x₁ : ℂ) :
    sliceValue ((lineBundle m).restriction I J z) x₀ x₁ = sliceValue z x₀ x₁ :=
  value_restriction hIJ z (by rw [cover_slicePoint]; exact one_ne_zero)

theorem sliceValue_sub {J : Finset (ChartIndex 2)} (y z : (lineBundle m).Local J) (x₀ x₁ : ℂ) :
    sliceValue (y - z) x₀ x₁ = sliceValue y x₀ x₁ - sliceValue z x₀ x₁ :=
  map_sub (valueMap (slicePoint x₀ x₁ 1 1)) y z

theorem sliceValue_smul {J : Finset (ChartIndex 2)} (c : ℂ) (z : (lineBundle m).Local J)
    (x₀ x₁ : ℂ) : sliceValue (c • z) x₀ x₁ = c * sliceValue z x₀ x₁ :=
  value_smul _ c z

/-- The differential of a cochain without forms on the intersection of the charts. -/
theorem exists_differential_both :
    ∃ σ : ℂ, σ ≠ 0 ∧ ∀ (x : (lineBundle m).Cochain), x both ∅ = 0 →
      (lineBundle m).hyperDifferential x both ∅ =
        σ • ((lineBundle m).restriction {chart 1} both (x {chart 1} ∅) -
          (lineBundle m).restriction {chart 0} both (x {chart 0} ∅)) := by
  refine ⟨if chart 0 < chart 1 then 1 else -1, by split_ifs <;> norm_num, fun x hx => ?_⟩
  have hce : ceMap ((lineBundle m).isRationalRep_localRep both) (x both) ∅ = 0 :=
    ceMap_eq_zero_of_card _ fun U hU => by simp at hU
  rw [hyperDifferential_apply, localMap_differential, hce, smul_zero, smul_zero, zero_add,
    add_zero, Finset.sum_pair chart_ne]
  rcases lt_or_gt_of_ne chart_ne with h | h
  · obtain ⟨e1, e2, f1, f2⟩ := pair_facts h
    rw [if_pos h, e1, e2, f1, f2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one,
      one_smul, one_smul, neg_one_smul, sub_eq_add_neg]
  · obtain ⟨e1, e2, f1, f2⟩ := pair_facts h
    rw [show both = ({chart 1, chart 0} : Finset _) from Finset.pair_comm _ _, if_neg h.not_gt, e1,
      e2, f1, f2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, one_smul,
      neg_one_smul, neg_one_smul, neg_sub, neg_add_eq_sub]

/-- A cochain without forms and without a component on one chart or both is zero. -/
theorem eq_zero_of_components {x : (lineBundle m).Cochain} (h0 : ∀ T, x ∅ T = 0)
    (hf : ∀ J T, T ≠ ∅ → x J T = 0) (h1 : ∀ a, x {chart a} ∅ = 0) (h2 : x both ∅ = 0) :
    x = 0 := by
  funext J T
  by_cases hT : T = ∅
  swap
  · exact hf J T hT
  subst hT
  rcases eq_empty_or_chart_or_both J with rfl | ⟨a, rfl⟩ | rfl
  exacts [h0 ∅, h1 a, h2]

/-- The value at the normalised triples agrees on the two charts for a cycle. -/
theorem sliceValue_agree {q t : ℤ} {ε : ZMod 2} (c : (lineBundle m).hyperCycles q t ε)
    (h : (c : (lineBundle m).Cochain) both ∅ = 0) (x₀ x₁ : ℂ) :
    sliceValue ((c : (lineBundle m).Cochain) {chart 1} ∅) x₀ x₁ =
      sliceValue ((c : (lineBundle m).Cochain) {chart 0} ∅) x₀ x₁ := by
  obtain ⟨σ, hσ, hD⟩ := exists_differential_both (m := m)
  have e := hD _ h
  rw [differential_cycle] at e
  have e' := (smul_eq_zero.1 e.symm).resolve_left hσ
  rw [← sliceValue_restriction (singleton_subset_both 1) _ x₀ x₁,
    ← sliceValue_restriction (singleton_subset_both 0) _ x₀ x₁, ← sub_eq_zero, ← sliceValue_sub,
    e']
  exact map_zero (valueMap (slicePoint x₀ x₁ 1 1))

/-- A boundary in even parity has no component without forms on one chart. -/
theorem boundary_chart {x y : (lineBundle m).Cochain} {q t : ℤ} {ε : ZMod 2}
    (hy : y ∈ (lineBundle m).gradedCochains q t ε) (hxy : (lineBundle m).hyperDifferential y = x)
    (w : ChartIndex 2) : x {w} ∅ = 0 := by
  have hce : ceMap ((lineBundle m).isRationalRep_localRep {w}) (y {w}) ∅ = 0 :=
    ceMap_eq_zero_of_card _ fun U hU => by simp at hU
  rw [← hxy, hyperDifferential_apply, localMap_differential, hce, smul_zero, smul_zero, zero_add,
    add_zero, Finset.sum_singleton, Finset.erase_singleton, (hy ∅ ∅).1 rfl, map_zero, smul_zero]

/-! ### Classes of given components -/

/-- The cochain without forms of given components on the charts and on their intersection. -/
def components (z : ∀ a, (lineBundle m).Local {chart a}) (g : (lineBundle m).Local both) :
    (lineBundle m).Cochain := fun J =>
  Pi.single ∅ (Pi.single (M := (lineBundle m).Local) {chart 0} (z 0) J +
    Pi.single (M := (lineBundle m).Local) {chart 1} (z 1) J +
      Pi.single (M := (lineBundle m).Local) both g J)

theorem chart_singleton_ne_both (a : Fin 2) :
    ({chart a} : Finset (ChartIndex 2)) ≠ both := fun e => by
  simpa [card_both] using congrArg Finset.card e

theorem components_chart (z : ∀ a, (lineBundle m).Local {chart a})
    (g : (lineBundle m).Local both) (a : Fin 2) : components z g {chart a} ∅ = z a := by
  have h : ({chart 0} : Finset (ChartIndex 2)) ≠ {chart 1} := fun e =>
    chart_ne (Finset.singleton_injective e)
  rw [components, Pi.single_eq_same]
  fin_cases a
  · simp [h, chart_singleton_ne_both 0]
  · simp [h.symm, chart_singleton_ne_both 1]

theorem components_both (z : ∀ a, (lineBundle m).Local {chart a})
    (g : (lineBundle m).Local both) : components z g both ∅ = g := by
  rw [components, Pi.single_eq_same]
  simp [(chart_singleton_ne_both 0).symm, (chart_singleton_ne_both 1).symm]

theorem components_forms (z : ∀ a, (lineBundle m).Local {chart a})
    (g : (lineBundle m).Local both) (J : Finset (ChartIndex 2)) (T : Finset (Root 2 1))
    (hT : T ≠ ∅) : components z g J T = 0 :=
  Pi.single_eq_of_ne hT _

theorem components_empty (z : ∀ a, (lineBundle m).Local {chart a})
    (g : (lineBundle m).Local both) (T : Finset (Root 2 1)) : components z g ∅ T = 0 := by
  by_cases hT : T = ∅
  · rw [components, hT, Pi.single_eq_same]
    simp [(Finset.singleton_ne_empty _).symm, (Finset.insert_ne_empty _ _).symm]
  · exact components_forms z g _ T hT

theorem components_graded {q t : ℤ} {ε : ZMod 2} {z : ∀ a, (lineBundle m).Local {chart a}}
    {g : (lineBundle m).Local both} (hz : ∀ a, IsWeight q t (z a))
    (hg : IsWeight q (t - 1) g) (hzε : ∀ a, ε = 1 → z a = 0) (hgε : ε = 0 → g = 0) :
    components z g ∈ (lineBundle m).gradedCochains q t ε := fun J T => by
  by_cases hT : T = ∅
  swap
  · rw [components_forms z g J T hT]
    exact ⟨fun _ => rfl, by simp, fun s => by simp⟩
  subst hT
  have hε : ε = 0 ∨ ε = 1 := (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) ε
  rcases eq_empty_or_chart_or_both J with rfl | ⟨a, rfl⟩ | rfl
  · rw [components_empty]
    exact ⟨fun _ => rfl, by simp, fun s => by simp⟩
  · rw [components_chart]
    refine ⟨fun e => absurd e (Finset.singleton_ne_empty _), ?_, fun s => ?_⟩
    · rcases hε with rfl | rfl
      · rw [localMap_sign, Finset.card_singleton, Finset.card_empty]
        simp
      · simp [hzε a rfl]
    · rw [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul,
        (hz a).2 s, Finset.card_singleton]
      simp
  · rw [components_both]
    refine ⟨fun e => absurd e (Finset.insert_ne_empty _ _), ?_, fun s => ?_⟩
    · rcases hε with rfl | rfl
      · simp [hgε rfl]
      · rw [localMap_sign, card_both, Finset.card_empty, ZMod.val_one]
        norm_num
    · rw [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_smul,
        hg.2 s, card_both]
      congr 3
      push_cast
      ring

theorem ceMap_components {q t : ℤ} {z : ∀ a, (lineBundle m).Local {chart a}}
    {g : (lineBundle m).Local both} (hz : ∀ a, IsWeight q t (z a)) (hg : IsWeight q (t - 1) g)
    (J : Finset (ChartIndex 2)) :
    ceMap ((lineBundle m).isRationalRep_localRep J) (components z g J) = 0 := by
  have e : components z g J = Pi.single ∅ (components z g J ∅) := funext fun T => by
    by_cases hT : T = ∅
    · subst hT; rw [Pi.single_eq_same]
    · rw [components_forms z g J T hT, Pi.single_eq_of_ne hT]
  rw [e, ceMap_single_iff_fixed]
  intro a c
  rcases eq_empty_or_chart_or_both J with rfl | ⟨b, rfl⟩ | rfl
  · rw [components_empty, map_zero]
  · rw [components_chart]; exact isWeight_fixed (hz b) a c
  · rw [components_both]; exact isWeight_fixed hg a c

/-- The differential of such a cochain: only the difference of the two charts. -/
theorem differential_components {q t : ℤ} {z : ∀ a, (lineBundle m).Local {chart a}}
    {g : (lineBundle m).Local both} (hz : ∀ a, IsWeight q t (z a)) (hg : IsWeight q (t - 1) g)
    (J : Finset (ChartIndex 2)) (T : Finset (Root 2 1)) (h : J ≠ both ∨ T ≠ ∅) :
    (lineBundle m).hyperDifferential (components z g) J T = 0 := by
  rw [hyperDifferential_apply, localMap_differential, ceMap_components hz hg, Pi.zero_apply,
    smul_zero, smul_zero, zero_add, add_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  by_cases hT : T = ∅
  swap
  · rw [components_forms z g _ T hT, map_zero, smul_zero]
  rcases eq_empty_or_chart_or_both J with rfl | ⟨b, rfl⟩ | rfl
  · simp at hi
  · rw [Finset.mem_singleton.1 hi, Finset.erase_singleton, components_empty, map_zero, smul_zero]
  · exact absurd hT (h.resolve_left fun e => e rfl)

/-! ### The results -/

section Results

variable {q t : ℤ} {ε : ZMod 2}

/-- A class is zero if an invariant representative has no values at the normalised triples. -/
theorem class_eq_zero {c : (lineBundle m).hyperCycles q t ε}
    (hf : ∀ J T, T ≠ ∅ → (c : (lineBundle m).Cochain) J T = 0)
    (hfix : ∀ J a s, (lineBundle m).localRep J (rootSubgroup a s) ((c : (lineBundle m).Cochain) J ∅)
      = (c : (lineBundle m).Cochain) J ∅)
    (h1 : ∀ a x₀ x₁, sliceValue ((c : (lineBundle m).Cochain) {chart a} ∅) x₀ x₁ = 0)
    (h2 : ∀ x₀ x₁, sliceValue ((c : (lineBundle m).Cochain) both ∅) x₀ x₁ = 0) :
    (Submodule.Quotient.mk c : (lineBundle m).Hypercohomology q t ε) = 0 := by
  have e : (c : (lineBundle m).Cochain) = 0 := eq_zero_of_components (fun T => (c.2.1 ∅ T).1 rfl) hf
    (fun a => (isWeight_component c.2.1 _ (hfix _)).eq_zero (Finset.singleton_nonempty _) (h1 a))
    ((isWeight_component c.2.1 _ (hfix _)).eq_zero (Finset.insert_nonempty _ _) h2)
  rw [show c = 0 from Subtype.ext e, Submodule.Quotient.mk_zero]

theorem sliceValue_zero {J : Finset (ChartIndex 2)} (x₀ x₁ : ℂ) :
    sliceValue (0 : (lineBundle m).Local J) x₀ x₁ = 0 :=
  map_zero (valueMap (slicePoint x₀ x₁ 1 1))

theorem sliceValue_sum {J : Finset (ChartIndex 2)} {ι : Type} (s : Finset ι)
    (f : ι → (lineBundle m).Local J) (x₀ x₁ : ℂ) :
    sliceValue (∑ i ∈ s, f i) x₀ x₁ = ∑ i ∈ s, sliceValue (f i) x₀ x₁ :=
  map_sum (valueMap (slicePoint x₀ x₁ 1 1)) f s

theorem isWeight_sum {J : Finset (ChartIndex 2)} {ι : Type} (s : Finset ι)
    (f : ι → (lineBundle m).Local J) (h : ∀ i, IsWeight q t (f i)) :
    IsWeight q t (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact isWeight_zero q t
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

/-- A homogeneous value is that of a section where the exponent allows it. -/
theorem exists_section_of_monomials {J : Finset (ChartIndex 2)} {k : ℤ} (d : ℕ)
    (h₀ : chart 0 ∈ J ∨ k ≤ m) (h₁ : chart 1 ∈ J ∨ 0 ≤ k) (a : Fin (d + 1) → ℂ) :
    ∃ z : (lineBundle m).Local J, IsWeight (4 * k - 2 * m - 2 * (d : ℤ)) (2 * k) z ∧
      ∀ x₀ x₁, sliceValue z x₀ x₁ = ∑ i, a i * (x₀ ^ (i : ℕ) * x₁ ^ (d - i)) := by
  choose f hf hf' using fun i : Fin (d + 1) =>
    exists_section (m := m) (J := J) i (d - i) k h₀ h₁
  refine ⟨∑ i, a i • f i, isWeight_sum _ _ fun i => ?_, fun x₀ x₁ => ?_⟩
  · have h := (hf i).smul (a i)
    rwa [Nat.add_sub_cancel' (by omega)] at h
  · rw [sliceValue_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [sliceValue_smul, hf']

/-- There is nothing in the degrees other than those of the cohomology of `O(m)`. -/
theorem subsingleton_of_degree (h : ¬∃ (k : ℤ) (d : ℕ), q = 4 * k - 2 * m - 2 * d ∧
      (ε = 0 ∧ t = 2 * k ∧ 0 ≤ k ∧ k ≤ m ∨ ε = 1 ∧ t = 2 * k + 1 ∧ m < k ∧ k < 0)) :
    Subsingleton ((lineBundle m).Hypercohomology q t ε) := by
  refine subsingleton_of_forall_eq 0 fun u => ?_
  obtain ⟨c, rfl, hf, hfix⟩ := exists_invariant_representative _ u
  have hw := fun J => isWeight_component c.2.1 J (hfix J)
  rcases (by decide : ∀ e : ZMod 2, e = 0 ∨ e = 1) ε with rfl | rfl
  · have hpair : (c : (lineBundle m).Cochain) both ∅ = 0 :=
      eq_zero_of_parity c.2.1 _ _ (by rw [card_both, Finset.card_empty]; decide)
    refine class_eq_zero hf hfix ?_ fun x₀ x₁ => by rw [hpair, sliceValue_zero]
    suffices key : ∀ x₀ x₁, sliceValue ((c : (lineBundle m).Cochain) {chart 0} ∅) x₀ x₁ = 0 by
      intro a x₀ x₁
      fin_cases a
      · exact key x₀ x₁
      · exact (sliceValue_agree c hpair x₀ x₁).trans (key x₀ x₁)
    intro x₀ x₁
    have h0 : IsWeight q t ((c : (lineBundle m).Cochain) {chart 0} ∅) := by
      simpa using hw {chart 0}
    have h1 : IsWeight q t ((c : (lineBundle m).Cochain) {chart 1} ∅) := by
      simpa using hw {chart 1}
    rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
    swap
    · exact h0.sliceValue_eq_zero_of_odd (Or.inl (by simp)) x₀ x₁
    rcases Int.even_or_odd' q with ⟨r, rfl | rfl⟩
    swap
    · exact h0.sliceValue_eq_zero_of_odd (Or.inr (by simp)) x₀ x₁
    by_cases hk : 0 ≤ k
    swap
    · exact h0.bound (i := 0) (by simpa using hk) x₀ x₁
    by_cases hkm : k ≤ m
    swap
    · rw [← sliceValue_agree c hpair]
      exact h1.bound (i := 1) (by simpa using hkm) x₀ x₁
    have h0' : IsWeight (4 * k - 2 * m - 2 * (2 * k - m - r)) (2 * k)
        ((c : (lineBundle m).Cochain) {chart 0} ∅) := by
      convert h0 using 1
      ring
    refine h0'.exists_monomials.1 ?_ x₀ x₁
    by_contra hd
    exact h ⟨k, (2 * k - m - r).toNat, by omega, Or.inl ⟨rfl, rfl, hk, hkm⟩⟩
  · have hsingle : ∀ a, (c : (lineBundle m).Cochain) {chart a} ∅ = 0 := fun a =>
      eq_zero_of_parity c.2.1 _ _ (by
        rw [Finset.card_singleton, Finset.card_empty, ZMod.val_one]; decide)
    have hg : IsWeight q (t - 1) ((c : (lineBundle m).Cochain) both ∅) := by
      have e := hw both
      rwa [card_both, show t + 1 - ((2 : ℕ) : ℤ) = t - 1 by ring] at e
    by_cases hall : ∀ x₀ x₁, sliceValue ((c : (lineBundle m).Cochain) both ∅) x₀ x₁ = 0
    · exact class_eq_zero hf hfix (fun a x₀ x₁ => by rw [hsingle, sliceValue_zero]) hall
    push Not at hall
    obtain ⟨y₀, y₁, hne⟩ := hall
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (t - 1)
    swap
    · exact absurd (hg.sliceValue_eq_zero_of_odd (Or.inl ⟨k, hk⟩) y₀ y₁) hne
    obtain ⟨r, rfl | rfl⟩ := Int.even_or_odd' q
    swap
    · exact absurd (hg.sliceValue_eq_zero_of_odd (Or.inr ⟨r, rfl⟩) y₀ y₁) hne
    rw [hk] at hg
    replace hg : IsWeight (4 * k - 2 * m - 2 * (2 * k - m - r)) (2 * k)
        ((c : (lineBundle m).Cochain) both ∅) := by
      convert hg using 1
      ring
    have hd : 0 ≤ 2 * k - m - r := by
      by_contra hd
      exact hne (hg.exists_monomials.1 (by omega) y₀ y₁)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, 2 * k - m - r = d := ⟨_, (Int.toNat_of_nonneg hd).symm⟩
    obtain ⟨a, ha⟩ := hg.exists_monomials.2 d hd
    rw [hd] at hg
    have hbounds : 0 ≤ k ∨ k ≤ m := by
      by_contra hb
      exact h ⟨k, d, by omega, Or.inr ⟨rfl, by omega, by omega, by omega⟩⟩
    obtain ⟨σ, hσ, hD⟩ := exists_differential_both (m := m)
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, ![0 ≤ k, k ≤ m] b := by
      rcases hbounds with hb | hb
      exacts [⟨0, hb⟩, ⟨1, hb⟩]
    obtain ⟨z, hz, hz'⟩ := exists_section_of_monomials (m := m) (J := {chart b}) (k := k) d
      (by fin_cases b <;> simp_all) (by fin_cases b <;> simp_all)
      (fun i => ![-σ⁻¹, σ⁻¹] b * a i)
    let f : ∀ e, (lineBundle m).Local {chart e} :=
      Function.update (fun _ => 0) b z
    have hfw : ∀ e, IsWeight (2 * r) (t - 1) (f e) := fun e => by
      rcases eq_or_ne e b with rfl | he
      · rw [hk]; simp only [f, Function.update_self]
        convert hz using 1
        omega
      · simp only [f, Function.update_of_ne he]; exact isWeight_zero _ _
    have hgr := components_graded (ε := 0) hfw (isWeight_zero _ _)
      (fun _ he => absurd he (by decide)) fun _ => rfl
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨components f 0,
      by rwa [show (1 : ZMod 2) + 1 = 0 from rfl], ?_⟩
    show (lineBundle m).coverProjection ((lineBundle m).hyperDifferential (components f 0)) = _
    rw [coverProjection_hyperDifferential (components_empty f 0)]
    refine sub_eq_zero.1 (eq_zero_of_components (fun T => ?_) (fun J T hT => ?_) (fun e => ?_) ?_)
    · rw [Pi.sub_apply, Pi.sub_apply, (lineBundle m).hyperDifferential_empty (components_empty f 0)]
      exact sub_eq_zero.2 (((c.2.1 ∅ T).1 rfl).symm)
    · rw [Pi.sub_apply, Pi.sub_apply,
        differential_components hfw (isWeight_zero _ _) _ _ (Or.inr hT)]
      exact sub_eq_zero.2 (hf J T hT).symm
    · rw [Pi.sub_apply, Pi.sub_apply, differential_components hfw (isWeight_zero _ _) _ _
        (Or.inl fun e' => by simpa [card_both] using congrArg Finset.card e')]
      exact sub_eq_zero.2 (hsingle e).symm
    · have hwd : IsWeight (2 * r) (t - 1) (σ • ((lineBundle m).restriction {chart 1} both (f 1) -
          (lineBundle m).restriction {chart 0} both (f 0))) :=
        ((isWeight_restriction (singleton_subset_both 1) (hfw 1)).sub
          (isWeight_restriction (singleton_subset_both 0) (hfw 0))).smul σ
      rw [Pi.sub_apply, Pi.sub_apply, hD _ (components_both f 0), components_chart,
        components_chart]
      have hg' : IsWeight (2 * r) (t - 1) ((c : (lineBundle m).Cochain) both ∅) := by
        rw [hk]
        convert hg using 1
        omega
      refine (hwd.sub hg').eq_zero (Finset.insert_nonempty _ _) fun x₀ x₁ => ?_
      rw [sliceValue_sub, sliceValue_smul, sliceValue_sub, sliceValue_restriction
        (singleton_subset_both 1), sliceValue_restriction (singleton_subset_both 0), ha]
      fin_cases b <;> simp [f, hz', mul_assoc, ← Finset.mul_sum, sliceValue_zero] <;>
        field_simp <;> ring

/-- The sections of `O(m)` in each degree. -/
theorem finrank_sections {k : ℤ} (d : ℕ) (hk : 0 ≤ k) (hkm : k ≤ m) :
    Module.finrank ℂ ((lineBundle m).Hypercohomology (4 * k - 2 * m - 2 * (d : ℤ)) (2 * k) 0) =
      d + 1 := by
  set q₀ : ℤ := 4 * k - 2 * m - 2 * (d : ℤ)
  obtain ⟨σ, hσ, hD⟩ := exists_differential_both (m := m)
  choose f hf hf' using fun (i : Fin (d + 1)) (b : Fin 2) =>
    exists_section_of_monomials (m := m) (J := {chart b}) (k := k) d (Or.inr hkm) (Or.inr hk)
      (Pi.single i 1)
  have hcyc : ∀ i, components (f i) 0 ∈ (lineBundle m).hyperCycles q₀ (2 * k) 0 := fun i => by
    refine ⟨components_graded (hf i) (isWeight_zero _ _) (fun _ h => absurd h (by decide))
      fun _ => rfl, ?_⟩
    show (lineBundle m).coverProjection ((lineBundle m).hyperDifferential _) = 0
    rw [coverProjection_hyperDifferential (components_empty _ _)]
    funext J T
    by_cases h : J = both ∧ T = ∅
    · obtain ⟨rfl, rfl⟩ := h
      rw [hD _ (components_both _ _), components_chart, components_chart]
      refine ((((isWeight_restriction (singleton_subset_both 1) (hf i 1)).sub
        (isWeight_restriction (singleton_subset_both 0) (hf i 0))).smul σ)).eq_zero
          (Finset.insert_nonempty _ _) fun x₀ x₁ => ?_
      rw [sliceValue_smul, sliceValue_sub, sliceValue_restriction (singleton_subset_both 1),
        sliceValue_restriction (singleton_subset_both 0), hf', hf', sub_self, mul_zero]
    · exact differential_components (hf i) (isWeight_zero _ _) J T (not_and_or.1 h)
  let F : (Fin (d + 1) → ℂ) →ₗ[ℂ] (lineBundle m).hyperCycles q₀ (2 * k) 0 :=
    Fintype.linearCombination ℂ fun i => ⟨_, hcyc i⟩
  have hF : ∀ a (b : Fin 2) x₀ x₁, sliceValue ((F a : (lineBundle m).Cochain) {chart b} ∅) x₀ x₁ =
      ∑ i, a i * (x₀ ^ (i : ℕ) * x₁ ^ (d - i)) := fun a b x₀ x₁ => by
    simp only [F, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, components_chart, sliceValue_sum, sliceValue_smul, hf',
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hbij : Function.Bijective ((Submodule.mkQ
      (((lineBundle m).hyperBoundaries q₀ (2 * k) 0).submoduleOf
        ((lineBundle m).hyperCycles q₀ (2 * k) 0))).comp F) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun u => ?_⟩
    · obtain ⟨y, hy, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
      have e' : (lineBundle m).hyperDifferential y = F a :=
        (coverProjection_hyperDifferential fun T => (hy ∅ T).1 rfl).symm.trans e
      refine eq_zero_of_monomials fun x₀ x₁ => ?_
      rw [← hF a 0, boundary_chart hy e', sliceValue_zero]
    · obtain ⟨c, rfl, hcf, hfix⟩ := exists_invariant_representative _ u
      have h0 : IsWeight q₀ (2 * k) ((c : (lineBundle m).Cochain) {chart 0} ∅) := by
        simpa using isWeight_component c.2.1 _ (hfix {chart 0})
      obtain ⟨a, ha⟩ := h0.exists_monomials.2 d rfl
      refine ⟨a, (sub_eq_zero.1 ?_).symm⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_sub]
      have hforms : ∀ J T, T ≠ ∅ → (F a : (lineBundle m).Cochain) J T = 0 := fun J T hT => by
        simp only [F, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
          Finset.sum_apply, Pi.smul_apply, components_forms _ _ J T hT, smul_zero,
          Finset.sum_const_zero]
      have hFfix : ∀ J b s, (lineBundle m).localRep J (rootSubgroup b s)
          ((F a : (lineBundle m).Cochain) J ∅) = (F a : (lineBundle m).Cochain) J ∅ := by
        intro J b s
        simp only [F, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
          Finset.sum_apply, Pi.smul_apply, map_sum, map_smul]
        refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
        rcases eq_empty_or_chart_or_both J with rfl | ⟨w, rfl⟩ | rfl
        · rw [components_empty, map_zero]
        · rw [components_chart]; exact isWeight_fixed (hf i w) b s
        · rw [components_both, map_zero]
      have hpair : ∀ z : (lineBundle m).hyperCycles q₀ (2 * k) 0,
          (z : (lineBundle m).Cochain) both ∅ = 0 := fun z =>
        eq_zero_of_parity z.2.1 _ _ (by rw [card_both, Finset.card_empty]; decide)
      refine class_eq_zero (fun J T hT => ?_) (fun J b s => ?_) (fun w x₀ x₁ => ?_) fun x₀ x₁ => ?_
      · simp [hcf J T hT, hforms J T hT]
      · simp [hfix, hFfix]
      · rw [AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply, sliceValue_sub, hF]
        fin_cases w <;> simp only [Fin.zero_eta, Fin.mk_one]
        · rw [ha, sub_self]
        · rw [sliceValue_agree c (hpair c), ha, sub_self]
      · rw [hpair, sliceValue_zero]
  rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_fin_fun]

/-- The first cohomology of `O(m)` in each degree. -/
theorem finrank_first {k : ℤ} (d : ℕ) (hmk : m < k) (hk : k < 0) :
    Module.finrank ℂ ((lineBundle m).Hypercohomology (4 * k - 2 * m - 2 * (d : ℤ)) (2 * k + 1) 1) =
      d + 1 := by
  set q₀ : ℤ := 4 * k - 2 * m - 2 * (d : ℤ)
  have hpairSubset : chart 0 ∈ both ∧ chart 1 ∈ both := by simp
  choose g hg hg' using fun (i : Fin (d + 1)) =>
    exists_section_of_monomials (m := m) (J := both) (k := k) d (Or.inl hpairSubset.1)
      (Or.inl hpairSubset.2) (Pi.single i 1)
  have hgw : ∀ i, IsWeight q₀ (2 * k + 1 - 1) (g i) := fun i => by
    rw [add_sub_cancel_right]; exact hg i
  have hzero : ∀ b : Fin 2, IsWeight q₀ (2 * k + 1) (0 : (lineBundle m).Local {chart b}) :=
    fun _ => isWeight_zero _ _
  have hcyc : ∀ i, components (fun _ => 0) (g i) ∈
      (lineBundle m).hyperCycles q₀ (2 * k + 1) 1 := fun i => by
    refine ⟨components_graded hzero (hgw i) (fun _ _ => rfl) fun h => absurd h (by decide), ?_⟩
    show (lineBundle m).coverProjection ((lineBundle m).hyperDifferential _) = 0
    rw [coverProjection_hyperDifferential (components_empty _ _)]
    funext J T
    by_cases h : J = both ∧ T = ∅
    · obtain ⟨rfl, rfl⟩ := h
      rw [hyperDifferential_apply, localMap_differential, ceMap_components hzero (hgw i),
        Pi.zero_apply, smul_zero, smul_zero, zero_add, add_zero]
      refine Finset.sum_eq_zero fun w hw => ?_
      obtain ⟨b, hb⟩ : ∃ b, both.erase w = {chart b} := by
        rcases Finset.mem_insert.1 hw with rfl | hw
        · exact ⟨1, Finset.erase_insert (by simpa using chart_ne)⟩
        · rw [Finset.mem_singleton.1 hw]
          exact ⟨0, (congrArg (fun S : Finset (ChartIndex 2) => S.erase (chart 1))
            (Finset.pair_comm (chart 0) (chart 1))).trans
            (Finset.erase_insert (by simpa using chart_ne.symm))⟩
      rw [show components (fun _ => 0) (g i) (both.erase w) ∅ = 0 by
        rw [hb, components_chart], map_zero, smul_zero]
    · exact differential_components hzero (hgw i) J T (not_and_or.1 h)
  let F : (Fin (d + 1) → ℂ) →ₗ[ℂ] (lineBundle m).hyperCycles q₀ (2 * k + 1) 1 :=
    Fintype.linearCombination ℂ fun i => ⟨_, hcyc i⟩
  have hF : ∀ a x₀ x₁, sliceValue ((F a : (lineBundle m).Cochain) both ∅) x₀ x₁ =
      ∑ i, a i * (x₀ ^ (i : ℕ) * x₁ ^ (d - i)) := fun a x₀ x₁ => by
    simp only [F, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, components_both, sliceValue_sum, sliceValue_smul, hg',
      Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hforms : ∀ a J T, T ≠ ∅ → (F a : (lineBundle m).Cochain) J T = 0 := fun a J T hT => by
    simp only [F, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      Finset.sum_apply, Pi.smul_apply, components_forms _ _ J T hT, smul_zero,
      Finset.sum_const_zero]
  have hbij : Function.Bijective ((Submodule.mkQ
      (((lineBundle m).hyperBoundaries q₀ (2 * k + 1) 1).submoduleOf
        ((lineBundle m).hyperCycles q₀ (2 * k + 1) 1))).comp F) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun u => ?_⟩
    · obtain ⟨y₀, hy₀, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
      have e' : (lineBundle m).hyperDifferential y₀ = F a :=
        (coverProjection_hyperDifferential fun T => (hy₀ ∅ T).1 rfl).symm.trans e
      obtain ⟨y, hy, hy0, hyce, e''⟩ := exists_invariant_primitive (P := lineBundle m) hy₀ (by
        rw [e']
        funext J T
        rw [formsPart_apply]
        split_ifs with hT
        · rfl
        · exact (hforms a J T (fun hT' => hT (by rw [hT', Finset.card_empty]))).symm)
      rw [e'] at e''
      have hyf : ∀ J T, T ≠ ∅ → y J T = 0 := fun J T hT => by
        rw [← hy0, formsPart_apply,
          if_neg (Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hT))]
      have hfixy : ∀ J b s, (lineBundle m).localRep J (rootSubgroup b s) (y J ∅) = y J ∅ := by
        intro J b s
        refine (ceMap_single_iff_fixed _ J _).1 ?_ b s
        convert hyce J
        funext T
        by_cases hT : T = ∅
        · subst hT; rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hT, hyf J T hT]
      have hchart : ∀ b, y {chart b} ∅ = 0 := fun b => by
        have hw : IsWeight q₀ (2 * k) (y {chart b} ∅) := by
          simpa using isWeight_component hy _ (hfixy {chart b})
        exact hw.eq_zero (Finset.singleton_nonempty _)
          (hw.bound (by fin_cases b <;> simp <;> omega))
      have hboth : y both ∅ = 0 :=
        eq_zero_of_parity hy _ _ (by rw [card_both, Finset.card_empty]; decide)
      rw [show y = 0 from eq_zero_of_components (fun T => (hy ∅ T).1 rfl) hyf hchart hboth,
        map_zero] at e''
      refine eq_zero_of_monomials fun x₀ x₁ => ?_
      rw [← hF a, ← e'', Pi.zero_apply, Pi.zero_apply, sliceValue_zero]
    · obtain ⟨c, rfl, hcf, hfix⟩ := exists_invariant_representative _ u
      have hw : IsWeight q₀ (2 * k) ((c : (lineBundle m).Cochain) both ∅) := by
        have e := isWeight_component c.2.1 _ (hfix both)
        rwa [card_both, show 2 * k + 1 + 1 - ((2 : ℕ) : ℤ) = 2 * k by push_cast; ring] at e
      obtain ⟨a, ha⟩ := hw.exists_monomials.2 d rfl
      refine ⟨a, (sub_eq_zero.1 ?_).symm⟩
      rw [LinearMap.comp_apply, Submodule.mkQ_apply, ← Submodule.Quotient.mk_sub]
      have hsingle : ∀ (z : (lineBundle m).hyperCycles q₀ (2 * k + 1) 1) b,
          (z : (lineBundle m).Cochain) {chart b} ∅ = 0 := fun z b =>
        eq_zero_of_parity z.2.1 _ _ (by
          rw [Finset.card_singleton, Finset.card_empty, ZMod.val_one]; decide)
      refine class_eq_zero (fun J T hT => ?_) (fun J b s => ?_) (fun w x₀ x₁ => ?_) fun x₀ x₁ => ?_
      · simp [hcf J T hT, hforms a J T hT]
      · rcases eq_empty_or_chart_or_both J with rfl | ⟨w, rfl⟩ | rfl
        · simp [(c.2.1 ∅ ∅).1 rfl, ((F a).2.1 ∅ ∅).1 rfl]
        · simp [hsingle]
        · simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, map_sub, hfix, F,
            Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
            Finset.sum_apply, Pi.smul_apply, components_both, map_sum, map_smul,
            isWeight_fixed (hg _)]
      · rw [hsingle, sliceValue_zero]
      · rw [AddSubgroupClass.coe_sub, Pi.sub_apply, Pi.sub_apply, sliceValue_sub, hF, ha, sub_self]
  rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_fin_fun]

end Results

end StatementNotions.FreeHilbertTwo
