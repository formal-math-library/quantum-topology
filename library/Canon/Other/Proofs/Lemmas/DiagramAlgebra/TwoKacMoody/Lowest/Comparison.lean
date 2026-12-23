import Canon.Other.Proofs.Lemmas.Algebra.BalancedTensor.Comparison
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Commutation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Lowest.Relations

/-!
# Commutation of induction and restriction of cyclotomic quotients

On modules over the cyclotomic quotient of `n + 1` strands the comparison of `E i F j` and
`F j E i` is the comparison of bimodules of `Canon.InductionPart.ComparisonData` for the commutation
of strands in the quotient of `n + 2` strands. For different colours the chosen part is everything;
for one colour it is a weight, on which the series of the loop has a fixed degree.

## Main statements

* `Canon.KLR.Cyclotomic.bijective_sigma_succ`: two colours pass each other.
* `Canon.KLR.Cyclotomic.bijective_comparison_succ`: the comparison of one colour is bijective.
* `Canon.KLR.Cyclotomic.bijective_comparison_zero`: the same on the lowest level.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.KLR

universe u v

open SizeAlgebra InductionPart SignedIndex

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {a : I → Polynomial k}

namespace Cyclotomic

open scoped Classical

variable {n : ℕ}

/-- The idempotent of a weight. -/
abbrev weightQuot (μ : SizeWeight I n) : CyclotomicAlgebra P n a :=
  cyclotomicMk P n a (weightIdem P n μ)

lemma sum_weightQuot [Fintype (SizeWeight I n)] :
    ∑ μ, weightQuot (P := P) (a := a) (n := n) μ = 1 := by
  rw [← map_sum, sum_weightIdem, map_one]

/-- The part of the weights that a strand of colour `i` carries to `μ`. -/
def lowerIdem (i : I) (μ : SizeWeight I (n + 1)) : CyclotomicAlgebra P n a :=
  letI := Fintype.ofFinite (SizeWeight I n)
  ∑ ν : SizeWeight I n, if addWeight ν i = μ then weightQuot ν else 0

lemma addStrandQuot_lowerIdem_mul (i : I) (μ : SizeWeight I (n + 1)) :
    addStrandQuot P n a (lowerIdem i μ) * lastColour n i =
      weightQuot (P := P) (a := a) μ * lastColour n i := by
  let := Fintype.ofFinite (SizeWeight I n)
  have h (ν : SizeWeight I n) : addStrandQuot P n a (weightQuot ν) * lastColour n i =
      weightQuot (addWeight ν i) * lastColour n i := by
    rw [addStrandQuot_mk, lastColour, ← map_mul, ← weightIdem_addWeight_mul_colour, map_mul]
  conv_rhs => rw [← one_mul (lastColour n i), ← map_one (addStrandQuot P n a), ← sum_weightQuot,
    map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [lowerIdem, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [h, ← mul_assoc]
  split_ifs with hν
  · rw [h, hν, cyclotomicMk_weightIdem_mul_self]
  · rw [map_zero, zero_mul, ← map_mul]
    have : weightIdem P (n + 1) μ * weightIdem P (n + 1) (addWeight ν i) = 0 := by
      funext ρ
      rw [Pi.mul_apply, weightIdem_apply, weightIdem_apply]
      split_ifs with h1 h2 <;> simp
      exact absurd (h2.symm.trans h1) hν
    rw [this, map_zero, zero_mul]

/-- A part with colour `i` at both ends commutes with a weight below it. -/
lemma commute_weightQuot_part (i : I) (μ : SizeWeight I (n + 1))
    (Y : CyclotomicAlgebra P (n + 2) a) :
    Commute (addStrandQuot P (n + 1) a (weightQuot μ))
      (lastColour (n + 1) i * Y * lastColour (n + 1) i) := by
  have h : addStrandQuot P (n + 1) a (weightQuot μ) * lastColour (n + 1) i =
      weightQuot (addWeight μ i) * lastColour (P := P) (a := a) (n + 1) i := by
    rw [addStrandQuot_mk, lastColour, ← map_mul, ← weightIdem_addWeight_mul_colour, map_mul]
  show _ * _ = _ * _
  rw [mul_assoc _ (lastColour (n + 1) i) (addStrandQuot _ _ _ _),
    ← (commute_lastColour (n + 1) i _).eq, h, ← mul_assoc, ← mul_assoc, h,
    ← mul_assoc (lastColour (n + 1) i * Y),
    ← (commute_cyclotomicMk_weightIdem (addWeight μ i) (lastColour (n + 1) i * Y)).eq]
  simp only [mul_assoc]

/-! ### The data of the comparison -/

variable (P n a) in
/-- The comparison data of `E i F j`, on the part `e` with `d₂` outer elements, which have colour
`i`. -/
def commData (i j : I) (e : CyclotomicAlgebra P (n + 1) a) (b : CyclotomicAlgebra P n a)
    (he : ∀ r, Commute e r) (hee : e * e = e)
    (hp : addStrandQuot P n a b * lastColour n i = e * lastColour n i)
    (hq : addStrandQuot P n a b * lastColour n j = e * lastColour n j)
    (hpart : ∀ Y, Commute (addStrandQuot P (n + 1) a e)
      (lastColour (n + 1) j * Y * lastColour (n + 1) i))
    (d₁ d₂ : ℕ) (hd : d₂ = 0 ∨ j = i) :
    ComparisonData (addStrandQuot P n a) (addStrandQuot P (n + 1) a) d₁ d₂ where
  p := lastColour n i
  q := lastColour n j
  p' := lastColour (n + 1) i
  q' := lastColour (n + 1) j
  e := e
  b := b
  τ := crossSign (k := k) j i • cyclotomicMk P (n + 2) a (T P n)
  s := cyclotomicMk P (n + 2) a (crossScalar j i n)
  x l := cyclotomicMk P (n + 1) a (SizeAlgebra.X P n ^ (l : ℕ) * colour P n i)
  y l := cyclotomicMk P (n + 2) a (SizeAlgebra.X P (n + 1) ^ (l : ℕ) * colour P (n + 1) i)
  commute_p r := commute_lastColour n i r
  commute_q r := commute_lastColour n j r
  commute_p' r := commute_lastColour (n + 1) i r
  commute_q' r := commute_lastColour (n + 1) j r
  p_mul_p := lastColour_mul_self n i
  q_mul_q := lastColour_mul_self n j
  p'_mul_p' := lastColour_mul_self (n + 1) i
  q'_mul_q' := lastColour_mul_self (n + 1) j
  commute_e := he
  e_mul_e := hee
  b_mul_p := hp
  b_mul_q := hq
  commute_τ r := (commute_addStrandQuot_addStrandQuot_T r).smul_right _
  commute_s r := by
    obtain ⟨r, rfl⟩ := cyclotomicMk_surjective r
    rw [crossScalar, map_smul]
    refine Commute.smul_right ((Commute.mul_right ?_ (commute_addStrand_addStrand_T r)).map
      (cyclotomicMk P (n + 2) a)) _
    refine (commute_addStrand_colour _ j).mul_right ?_
    have h := (commute_addStrand_colour r i).map (addStrand P (n + 1))
    rwa [addStrand_colour (Nat.lt_succ_self n)] at h
  q'_mul_s := by
    rw [lastColour, ← map_mul, crossScalar, mul_smul_comm, pairColour, ← mul_assoc, ← mul_assoc,
      colour_mul_self]
  s_mul_p' := by
    rw [lastColour, ← map_mul, crossScalar, smul_mul_assoc, mul_assoc, T_mul_colour (by omega),
      Equiv.swap_apply_right, pairColour, ← mul_assoc, mul_assoc (colour P (n + 1) j),
      colour_mul_self]
  s_eq := by
    simp only [lastColour, addStrandQuot_mk, addStrand_colour (Nat.lt_succ_self n), mul_smul_comm,
      smul_mul_assoc, crossScalar, map_smul, ← map_mul]
    refine congrArg (crossSign (k := k) j i • ·) (congrArg (cyclotomicMk P (n + 2) a) ?_)
    rw [pairColour, ← mul_assoc, ← mul_assoc, (commute_colour n (n + 1) i j).eq,
      mul_assoc (colour P (n + 1) j), colour_mul_self, (commute_colour (n + 1) n j i).eq,
      mul_assoc (colour P n i), mul_assoc (colour P n i), mul_assoc (colour P n i),
      mul_assoc (colour P (n + 1) j), T_mul_colour (by omega), Equiv.swap_apply_left, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, mul_assoc (colour P n i) (colour P (n + 1) j), colour_mul_self]
  commute_x l r := commute_addStrandQuot_X_colour r l i
  commute_y l r := commute_addStrandQuot_X_colour r l i
  q'_mul_y l := by
    obtain rfl : j = i := hd.resolve_left fun h => by have := l.2; omega
    rw [lastColour, ← map_mul, ← mul_assoc,
      ← ((commute_X_colour (n + 1) (n + 1) j).pow_left l).eq, mul_assoc, colour_mul_self]
  y_mul_p' l := by rw [lastColour, ← map_mul, mul_assoc, colour_mul_self]
  commute_part := hpart
  part_mul_τ u v := by
    obtain ⟨u, rfl⟩ := cyclotomicMk_surjective u
    obtain ⟨v, rfl⟩ := cyclotomicMk_surjective v
    rw [map_mul (addStrandQuot P (n + 1) a) e]
    simp only [lastColour, addStrandQuot_mk, mul_smul_comm, smul_mul_assoc, ← map_mul,
      mul_assoc (addStrandQuot P (n + 1) a e)]
    rw [mul_assoc (colour P (n + 1) j), colour_mul_T_mul]

variable (P n a) in
/-- The data for two different colours: no part is chosen. -/
def crossData (i j : I) :
    ComparisonData (addStrandQuot P n a) (addStrandQuot P (n + 1) a) 0 0 :=
  commData P a n i j 1 1 (fun r => Commute.one_left r) (one_mul 1) (by rw [map_one])
    (by rw [map_one])
    (fun _ => by rw [map_one]; exact Commute.one_left _) 0 0 (.inl rfl)

variable (P n a) in
/-- The data for one colour on the part of the weight `μ`, with `d₁` contractions and `d₂` outer
elements. -/
def sameData (i : I) (μ : SizeWeight I (n + 1)) (d₁ d₂ : ℕ) :
    ComparisonData (addStrandQuot P n a) (addStrandQuot P (n + 1) a) d₁ d₂ :=
  commData P a n i i (weightQuot μ) (lowerIdem i μ) (commute_cyclotomicMk_weightIdem μ)
    (cyclotomicMk_weightIdem_mul_self μ) (addStrandQuot_lowerIdem_mul i μ)
    (addStrandQuot_lowerIdem_mul i μ) (commute_weightQuot_part i μ) d₁ d₂ (.inr rfl)

lemma part_eq_sandwichQuot (μ : SizeWeight I (n + 1)) (i j : I)
    (Y : CyclotomicAlgebra P (n + 2) a) :
    addStrandQuot P (n + 1) a (weightQuot μ) *
        (lastColour (n + 1) i * Y * lastColour (n + 1) j) = sandwichQuot P n a μ i j Y :=
  congrArg (addStrandQuot P (n + 1) a (weightQuot μ) * ·) (mul_assoc _ _ _)

lemma mixedMap_mixedMulLeft (r : CyclotomicAlgebra P (n + 1) a) (t : MixedTensor P n a) :
    mixedMap P n a (mixedMulLeft r t) = addStrandQuot P (n + 1) a r * mixedMap P n a t := by
  induction t using BalancedTensor.induction with
  | zero => simp
  | pure u v =>
    change mixedMap P n a (mixedTmul P n a (r * u) v) = _ * mixedMap P n a (mixedTmul P n a u v)
    rw [mixedMap_tmul, mixedMap_tmul, map_mul]
    simp only [mul_assoc]
  | add s t hs ht => simp only [map_add, mul_add, hs, ht]

lemma multiply_commData {i j : I} {e : CyclotomicAlgebra P (n + 1) a}
    {b : CyclotomicAlgebra P n a} {he hee hp hq hpart} {d₁ d₂ : ℕ} {hd}
    (t : MixedTensor P n a) :
    (commData P a n i j e b he hee hp hq hpart d₁ d₂ hd).multiply t =
      crossSign (k := k) j i • mixedMap P n a t := by
  suffices h : ((commData P a n i j e b he hee hp hq hpart d₁ d₂ hd).multiply :
      MixedTensor P n a →ₗ[k] _) = crossSign (k := k) j i • mixedMap P n a from
    LinearMap.congr_fun h t
  refine BalancedTensor.hom_ext fun u v => (ComparisonData.multiply_pure _ u v).trans ?_
  show _ * (crossSign (k := k) j i • _) * _ =
    crossSign (k := k) j i • mixedMap P n a (mixedTmul P n a u v)
  rw [mixedMap_tmul, mul_smul_comm, smul_mul_assoc]

lemma mixedProj_eq_mixedMulLeft_project (μ : SizeWeight I (n + 1)) (i j : I)
    (t : MixedTensor P n a) :
    mixedProj P n a μ j i t = mixedMulLeft (weightQuot μ) ((crossData P a n i j).project t) := by
  suffices h : mixedProj P n a μ j i = (mixedMulLeft (weightQuot μ)).comp
      ((crossData P a n i j).project : MixedTensor P n a →ₗ[k] MixedTensor P n a) from
    LinearMap.congr_fun h t
  refine BalancedTensor.hom_ext fun u v => ?_
  refine (mixedProj_tmul μ j i u v).trans (Eq.trans ?_
    (congrArg (mixedMulLeft (weightQuot μ)) (ComparisonData.project_pure _ u v)).symm)
  refine Eq.trans ?_ (mixedMulLeft_tmul _ _ _).symm
  exact congrArg (fun z => mixedTmul P n a (weightQuot μ * z) _) (one_mul _).symm

lemma project_mixedProj (μ : SizeWeight I (n + 1)) (i j : I) (t : MixedTensor P n a) :
    (crossData P a n i j).project (mixedProj P n a μ j i t) = mixedProj P n a μ j i t := by
  suffices h : ((crossData P a n i j).project : MixedTensor P n a →ₗ[k] MixedTensor P n a).comp
      (mixedProj P n a μ j i) = mixedProj P n a μ j i from LinearMap.congr_fun h t
  refine BalancedTensor.hom_ext fun u v => ?_
  refine ((congrArg (crossData P a n i j).project (mixedProj_tmul μ j i u v)).trans
    (ComparisonData.project_pure _ _ _)).trans (Eq.trans ?_ (mixedProj_tmul μ j i u v).symm)
  refine congrArg₂ (fun x y => mixedTmul P n a x y) ?_ ?_
  · refine (one_mul _).trans ?_
    show weightQuot μ * (u * lastColour n i) * lastColour n i = weightQuot μ * (u * lastColour n i)
    rw [mul_assoc, mul_assoc u, lastColour_mul_self]
  · show lastColour n j * (lastColour n j * v) = lastColour n j * v
    rw [← mul_assoc, lastColour_mul_self]

/-- Two different colours pass each other, as bimodules. -/
theorem isBijective_crossData {i j : I} (h : i ≠ j) : (crossData P a n i j).IsBijective := by
  intro Y hY v _
  let := Fintype.ofFinite (SizeWeight I (n + 1))
  set Yp := fun μ => addStrandQuot P (n + 1) a (weightQuot μ) * Y with hYp
  have hY' : lastColour (n + 1) j * Y * lastColour (n + 1) i = Y := by
    refine (one_mul _).symm.trans ((congrArg (· * _) (map_one _).symm).trans hY)
  have hfix (μ : SizeWeight I (n + 1)) : sandwichQuot P n a μ j i (Yp μ) = Yp μ := by
    rw [← part_eq_sandwichQuot, hYp]
    rw [← mul_assoc (lastColour (n + 1) j), ← (commute_lastColour (n + 1) j _).eq,
      mul_assoc (addStrandQuot P (n + 1) a _) (lastColour (n + 1) j),
      mul_assoc (addStrandQuot P (n + 1) a _) (_ * Y), hY', ← mul_assoc, ← map_mul,
      cyclotomicMk_weightIdem_mul_self]
  choose t ht htu using fun μ => existsUnique_mixedMap_eq μ h.symm (hfix μ)
  have hmul (s : MixedTensor P n a) : (crossData P a n i j).multiply s = mixedMap P n a s := by
    refine (multiply_commData s).trans ?_
    rw [crossSign, if_neg h.symm, one_smul]
  show ∃! tc : MixedTensor P n a × (Fin 0 → CyclotomicAlgebra P (n + 1) a),
    (crossData P a n i j).Corresponds Y v tc
  refine ⟨(∑ μ, t μ, fun l => l.elim0), ⟨?_, fun l => l.elim0, ?_, fun l => l.elim0⟩, ?_⟩
  · refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ => ?_)
    rw [← (ht μ).1, project_mixedProj]
  · refine (congrArg₂ (· + ·) (hmul _)
      (Finset.sum_of_isEmpty (Finset.univ : Finset (Fin 0)))).trans ?_
    show mixedMap P n a (∑ μ, t μ) + 0 = Y
    rw [add_zero, map_sum, Finset.sum_congr rfl fun μ _ => (ht μ).2, hYp, ← Finset.sum_mul,
      ← map_sum, sum_weightQuot, map_one, one_mul]
  · rintro ⟨(s : MixedTensor P n a), c⟩ ⟨hs, -, hsY, -⟩
    refine Prod.ext ?_ (funext fun l => l.elim0)
    replace hsY : mixedMap P n a s = Y := by
      refine Eq.trans ?_ hsY
      exact ((congrArg₂ (· + ·) (hmul s)
        (Finset.sum_of_isEmpty (Finset.univ : Finset (Fin 0)))).trans (add_zero _)).symm
    have hμ (μ : SizeWeight I (n + 1)) : mixedMulLeft (weightQuot μ) s = t μ := by
      refine htu μ _ ⟨?_, ?_⟩
      · rw [mixedProj_mixedMulLeft, mixedProj_eq_mixedMulLeft_project, hs, ← Module.End.mul_apply,
          ← map_mul, cyclotomicMk_weightIdem_mul_self]
      · rw [mixedMap_mixedMulLeft, hsY]
    have hone : mixedMulLeft (∑ μ, weightQuot μ) s = s := by
      rw [sum_weightQuot, map_one, Module.End.one_apply]
    show s = ∑ μ, t μ
    rw [← hone, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun μ _ => hμ μ

lemma project_sameData (i : I) (μ : SizeWeight I (n + 1)) (d₁ d₂ : ℕ) (t : MixedTensor P n a) :
    (sameData P a n i μ d₁ d₂).project t = mixedProj P n a μ i i t := by
  suffices h : ((sameData P a n i μ d₁ d₂).project : MixedTensor P n a →ₗ[k] MixedTensor P n a) =
      mixedProj P n a μ i i from LinearMap.congr_fun h t
  exact BalancedTensor.hom_ext fun u v =>
    (ComparisonData.project_pure _ u v).trans (mixedProj_tmul μ i i u v).symm

lemma contract_sameData (i : I) (μ : SizeWeight I (n + 1)) {d₁ d₂ : ℕ} (l : Fin d₁)
    (t : MixedTensor P n a) :
    (sameData P a n i μ d₁ d₂).contract l t = dottedCounit P n a i l t := by
  suffices h : ((sameData P a n i μ d₁ d₂).contract l : MixedTensor P n a →ₗ[k] _) =
      dottedCounit P n a i l from LinearMap.congr_fun h t
  exact BalancedTensor.hom_ext fun u v =>
    (ComparisonData.contract_pure _ l u v).trans (dottedCounit_tmul i l u v).symm

/-- The relation of one colour, as bimodules. -/
theorem isBijective_sameData {i : I} (hmonic : (a i).Monic) (μ : SizeWeight I (n + 1)) {d₁ d₂ : ℕ}
    (hd₁ : d₁ = (-loopDegree D a i μ.1).toNat) (hd₂ : d₂ = (loopDegree D a i μ.1).toNat) :
    (sameData P a n i μ d₁ d₂).IsBijective := by
  subst hd₁ hd₂
  intro Y hY v hv
  have hY' : sandwichQuot P n a μ i i Y = Y := (part_eq_sandwichQuot μ i i Y).symm.trans hY
  obtain ⟨⟨t, c⟩, ⟨h1, h2, h3, h4⟩, huniq⟩ := existsUnique_mixedMap_add_eq hmonic μ hY'
    (v := fun l => -v l) fun l => by
      show -v l * _ = -v l
      rw [neg_mul]
      exact congrArg Neg.neg (hv l)
  have hm (s : MixedTensor P n a) :
      (sameData P a n i μ (-loopDegree D a i μ.1).toNat (loopDegree D a i μ.1).toNat).multiply s =
        mixedMap P n a (-s) := by
    rw [sameData, multiply_commData, crossSign, if_pos rfl, neg_smul, one_smul, map_neg]
  show ∃! tc : MixedTensor P n a × (Fin _ → CyclotomicAlgebra P (n + 1) a),
    (sameData P a n i μ _ _).Corresponds Y v tc
  refine ⟨(-t, c), ⟨?_, h2, ?_, fun l => ?_⟩, ?_⟩
  · rw [project_sameData, map_neg, h1]
  · rw [hm, neg_neg]
    exact h3
  · rw [contract_sameData, map_neg, h4, neg_neg]
  · rintro ⟨(s : MixedTensor P n a), c'⟩ ⟨g1, g2, g3, g4⟩
    rw [project_sameData] at g1
    rw [hm] at g3
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (huniq (-s, c') ⟨by rw [map_neg, g1], g2, g3,
      fun l => by rw [map_neg, ← contract_sameData, g4]⟩)
    exact Prod.ext (by rw [← neg_neg s, show -s = t from e1]) e2

/-! ### The maps of the action -/

/-- The value of a dotted unit. -/
lemma dottedUnit_apply (i : I) (l : ℕ) (M : Modules P a) (m : M n) :
    (((lowestAction P a).dottedUnit i l M n).hom m).1.1 =
      tmul (addStrandQuot P n a) (M n)
        (cyclotomicMk P (n + 1) a (SizeAlgebra.X P n ^ l * colour P n i)) m := by
  refine (congrArg Subtype.val (dotPow_gen₁ i l M m)).trans ?_
  show lastDot (P := P) (a := a) n ^ l •
    tmul (addStrandQuot P n a) (M n) (lastColour n i) m = _
  refine (InductionPart.smul_tmul _ _ _).trans ?_
  rw [lastDot, lastColour, ← map_pow, ← map_mul]

variable {i j : I} (M : Modules P a)

/-- `σ` on a generator. -/
lemma sigma_gen₁ (m : ((restrict j).obj M) n) :
    (((lowestAction P a).sigma i j M (n + 1)).hom (gen₁ i ((restrict j).obj M) m)).1 =
      cyclotomicMk P (n + 2) a (crossScalar j i n) •
        gen₁ i M (show M (n + 1) from
          (show restrictedObj (commute_lastColour n j) (M (n + 1)) from m).1) := by
  show (((induce i).map ((counitNat j).app M)) (n + 2)).hom
    ((crossHom j i ((restrict j).obj M) (n + 2)).hom (gen₂ j i ((restrict j).obj M) m)) = _
  rw [crossApp_gen₂, LinearMap.map_smul]
  refine congrArg (cyclotomicMk P (n + 2) a (crossScalar j i n) • ·) ?_
  refine (induce_map_gen₁ (n := n + 1) i _ _).trans (congrArg (gen₁ i M) ?_)
  exact counitMap_unitElem _ (lastColour_mul_self n j) (M (n + 1)) m

/-- `σ` is the crossing part of the comparison. -/
lemma sigma_succ_apply (x : (induce i).obj ((restrict j).obj M) (n + 1)) :
    (((lowestAction P a).sigma i j M (n + 1)).hom x).1.1 =
      ((crossData P a n i j).cross (M (n + 1)) x.1).1 := by
  let φ : (induce i).obj ((restrict j).obj M) (n + 1) ⟶
      (restrict j).obj ((induce i).obj M) (n + 1) :=
    ModuleCat.ofHom (X := (crossData P a n i j).source (M (n + 1)))
      (Y := (crossData P a n i j).target (M (n + 1)))
      { toFun := fun z => ⟨(crossData P a n i j).cross (M (n + 1)) z.1,
          Subtype.ext ((crossData P a n i j).q'_smul_cross _ z.1)⟩
        map_add' := fun z w =>
          Subtype.ext (map_add ((crossData P a n i j).cross (M (n + 1))) z.1 w.1)
        map_smul' := fun r z =>
          Subtype.ext (map_smulₛₗ ((crossData P a n i j).cross (M (n + 1))) r z.1) }
  suffices h : (lowestAction P a).sigma i j M (n + 1) = φ by rw [h]; rfl
  refine inducedObj_hom_ext (commute_lastColour n i) (lastColour_mul_self n i) fun m => ?_
  refine Subtype.ext ((sigma_gen₁ M m).trans (Subtype.ext ?_))
  show _ = ((crossData P a n i j).cross (M (n + 1)) (tmul _ _ (lastColour n i) m)).1
  refine Eq.trans ?_
    ((crossData P a n i j).coe_cross_tmul (M (n + 1)) (lastColour n i) m).symm
  show cyclotomicMk P (n + 2) a (crossScalar j i n) •
    tmul (addStrandQuot P (n + 1) a) (M (n + 1)) (lastColour (n + 1) i) m.1 = _
  refine (InductionPart.smul_tmul _ _ _).trans ?_
  refine congrArg (fun z => tmul (addStrandQuot P (n + 1) a) (M (n + 1)) z m.1) ?_
  refine Eq.trans (b := cyclotomicMk P (n + 2) a (crossScalar j i n))
    (crossData P a n i j).s_mul_p' ?_
  show _ = addStrandQuot P (n + 1) a (lastColour n i) * cyclotomicMk P (n + 2) a (crossScalar j i n)
  rw [addStrandQuot_lastColour, ← map_mul]
  congr 1
  rw [crossScalar, mul_smul_comm, pairColour, ← mul_assoc, ← mul_assoc,
    (commute_colour n (n + 1) i j).eq, mul_assoc (colour P (n + 1) j) (colour P n i) (colour P n i),
    colour_mul_self]

/-- A dotted counit is a contraction. -/
lemma dottedCounit_succ_apply (i : I) (μ : SizeWeight I (n + 1)) {d₁ d₂ : ℕ} (l : Fin d₁)
    (x : (induce i).obj ((restrict i).obj M) (n + 1)) :
    ((lowestAction P a).dottedCounit i l M (n + 1)).hom x =
      (sameData P a n i μ d₁ d₂).contractSource (M (n + 1)) l x.1 := by
  let φ : (induce i).obj ((restrict i).obj M) (n + 1) ⟶ M (n + 1) :=
    ModuleCat.ofHom (X := (sameData P a n i μ d₁ d₂).source (M (n + 1)))
      (((sameData P a n i μ d₁ d₂).contractSource (M (n + 1)) l).comp
        (inducedPart _ (sameData P a n i μ d₁ d₂).commute_p).subtype)
  suffices h : (lowestAction P a).dottedCounit i l M (n + 1) = φ by rw [h]; rfl
  refine inducedObj_hom_ext (commute_lastColour n i) (lastColour_mul_self n i) fun m => ?_
  refine (congrArg ((counitNat i).app M (n + 1)).hom
    (dotPow_gen₁ i l ((restrict i).obj M) m)).trans ?_
  refine (LinearMap.map_smul _ _ _).trans ?_
  refine (congrArg (lastDot (P := P) (a := a) n ^ (l : ℕ) • ·)
    (counitMap_unitElem _ (lastColour_mul_self n i) (M (n + 1)) m)).trans ?_
  refine Eq.trans ?_
    ((sameData P a n i μ d₁ d₂).contractSource_tmul (M (n + 1)) l (lastColour n i) m).symm
  suffices key : ∀ y : M (n + 1), lastColour (P := P) (a := a) n i • y = y →
      lastDot (P := P) (a := a) n ^ (l : ℕ) • y = lastColour (P := P) (a := a) n i •
        cyclotomicMk P (n + 1) a (SizeAlgebra.X P n ^ (l : ℕ) * colour P n i) • y from key m.1 m.2
  intro y hy
  conv_lhs => rw [← hy]
  rw [smul_smul, smul_smul, lastDot, lastColour, ← map_pow, ← map_mul, ← map_mul]
  congr 2
  rw [← mul_assoc, ← ((commute_X_colour n n i).pow_left l).eq, mul_assoc, colour_mul_self]

/-- Two colours pass each other at the levels above the lowest. -/
theorem bijective_sigma_succ (h : i ≠ j) :
    Function.Bijective ((lowestAction P a).sigma i j M (n + 1)).hom := by
  let D := crossData P a n i j
  have hb := ComparisonData.bijective_comparison
    (isBijective_crossData (P := P) (a := a) (n := n) h)
    (M := M (n + 1)) fun m => one_smul _ m
  have heq (x : D.source (M (n + 1))) :
      (D.comparison (M (n + 1)) (x, fun l => l.elim0)).1 =
        ((lowestAction P a).sigma i j M (n + 1)).hom x := by
    have h1 : (((lowestAction P a).sigma i j M (n + 1)).hom x).1.1 =
        (D.cross (M (n + 1)) x.1).1 := sigma_succ_apply M x
    refine Subtype.ext (Subtype.ext (Eq.trans ?_ h1.symm))
    simp only [ComparisonData.comparison, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · exact congrArg Prod.fst (hb.1 (a₁ := (x, fun l => l.elim0)) (a₂ := (y, fun l => l.elim0))
      (Prod.ext ((heq x).trans (hxy.trans (heq y).symm)) (funext fun l => l.elim0)))
  · obtain ⟨⟨x, c⟩, hx⟩ := hb.2 (z, fun l => l.elim0)
    refine ⟨x, (heq x).symm.trans ?_⟩
    rw [show (fun l => l.elim0 : Fin 0 → M (n + 1)) = c from funext fun l => l.elim0]
    exact congrArg Prod.fst hx

/-- The comparison of one colour is bijective at the levels above the lowest. -/
theorem bijective_comparison_succ (hmonic : (a i).Monic) (μ : SizeWeight I (n + 1))
    (hM : ∀ m : M (n + 1), weightQuot (P := P) (a := a) μ • m = m) {N : ℤ}
    (hN : N = -loopDegree D a i μ.1) :
    Function.Bijective
      fun p : ((lowestAction P a).G (pos i)).obj (((lowestAction P a).G (neg i)).obj M) (n + 1) ×
          (Fin (-N).toNat → M (n + 1)) =>
        (((lowestAction P a).sigma i i M (n + 1)).hom p.1 +
          ∑ l : Fin (-N).toNat, ((lowestAction P a).dottedUnit i l M (n + 1)).hom (p.2 l),
        fun l : Fin N.toNat => ((lowestAction P a).dottedCounit i l M (n + 1)).hom p.1) := by
  subst hN
  have hb := ComparisonData.bijective_comparison (isBijective_sameData (P := P) (n := n) hmonic μ
    (d₁ := (-loopDegree D a i μ.1).toNat) (d₂ := (- -loopDegree D a i μ.1).toNat) rfl
    (by rw [neg_neg])) (M := M (n + 1)) hM
  refine (congrArg Function.Bijective (funext fun p => ?_)).mp hb
  refine Prod.ext (Subtype.ext (Subtype.ext ?_))
    (funext fun l => (dottedCounit_succ_apply M i μ l p.1).symm)
  simp only [ComparisonData.comparison, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum]
  let D' := sameData P a n i μ (-loopDegree D a i μ.1).toNat (- -loopDegree D a i μ.1).toNat
  show _ = D'.outVal (M (n + 1)) (_ + _)
  refine Eq.trans ?_ (((D'.outVal (M (n + 1))).map_add _ _).trans
    (congrArg₂ (· + ·) rfl (map_sum (D'.outVal (M (n + 1))) _ _))).symm
  exact (congrArg₂ (· + ·) (sigma_succ_apply (i := i) (j := i) M p.1)
    (Finset.sum_congr rfl fun (l : Fin (- -loopDegree D a i μ.1).toNat) _ =>
      dottedUnit_apply i l M (p.2 l))).symm

/-! ### The lowest level -/

/-- On one strand a colour commutes with every diagram. -/
lemma commute_lastColour_zero (i : I) (Y : CyclotomicAlgebra P 1 a) :
    Commute (lastColour (P := P) (a := a) 0 i) Y := by
  obtain ⟨y, rfl⟩ := cyclotomicMk_surjective Y
  refine Commute.map ?_ (cyclotomicMk P 1 a)
  rw [← topColour_topProj_zero y,
    show colour P 0 i = topColour P 0 (Pi.single i 1) by rw [topColour_single, map_one, one_mul]]
  refine Commute.map (funext fun l => ?_) _
  rw [Pi.mul_apply, Pi.mul_apply]
  rcases eq_or_ne l i with rfl | hl
  · rw [Pi.single_eq_same, one_mul, mul_one]
  · rw [Pi.single_eq_of_ne hl, zero_mul, mul_zero]

/-- Two colours pass each other at the lowest level. -/
theorem bijective_sigma_zero (h : i ≠ j) :
    Function.Bijective ((lowestAction P a).sigma i j M 0).hom := by
  have : Subsingleton
      (((lowestAction P a).G (neg j)).obj (((lowestAction P a).G (pos i)).obj M) 0) := by
    suffices h0 : ∀ z : (restrict j).obj ((induce i).obj M) 0, z.1.1 = 0 from
      ⟨fun z w => Subtype.ext (Subtype.ext ((h0 z).trans (h0 w).symm))⟩
    intro z
    have key : ∀ r : induced (addStrandQuot P 0 a) (M 0), lastColour (P := P) (a := a) 0 j •
        mulRight _ (lastColour 0 i) (commute_lastColour 0 i) r = 0 := by
      intro r
      induction r using induced_induction with
      | zero => simp
      | pure Y m =>
        rw [mulRight_tmul, smul_tmul, ← (commute_lastColour_zero i Y).eq, ← mul_assoc, lastColour,
          lastColour, ← map_mul, colour_mul_colour, if_neg h.symm, map_zero, zero_mul, map_zero,
          AddMonoidHom.zero_apply]
      | add s t hs ht => rw [map_add, smul_add, hs, ht, add_zero]
    have h1 := key z.1.1
    rw [(mem_inducedPart _).1 z.1.2] at h1
    exact (congrArg Subtype.val z.2).symm.trans h1
  have : Subsingleton
      (((lowestAction P a).G (pos i)).obj (((lowestAction P a).G (neg j)).obj M) 0) :=
    inferInstanceAs (Subsingleton (induceObj i ((restrict j).obj M) 0))
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨0, Subsingleton.elim _ z⟩⟩

lemma mul_lastColour_mul (Y : CyclotomicAlgebra P 1 a) :
    Y * lastColour 0 i * cyclotomicMk P 1 a (colour P 0 i) = Y * lastColour 0 i := by
  show Y * lastColour 0 i * lastColour 0 i = _
  rw [mul_assoc, lastColour_mul_self]

/-- The coefficients on the dots of a diagram of one strand, on the colour `i`. -/
def dotCoeff (hmonic : (a i).Monic) (Y : CyclotomicAlgebra P 1 a) :
    Fin (a i).natDegree → CyclotomicAlgebra P 0 a :=
  (existsUnique_sum_dots_eq (i := i) hmonic (Y := Y * lastColour 0 i)
    (mul_lastColour_mul Y)).choose

lemma dotCoeff_eq (hmonic : (a i).Monic) {Y : CyclotomicAlgebra P 1 a}
    {c : Fin (a i).natDegree → CyclotomicAlgebra P 0 a}
    (hc : ∑ l, addStrandQuot P 0 a (c l) *
      cyclotomicMk P 1 a (SizeAlgebra.X P 0 ^ (l : ℕ) * colour P 0 i) = Y * lastColour 0 i) :
    dotCoeff hmonic Y = c :=
  ((existsUnique_sum_dots_eq (i := i) hmonic (Y := Y * lastColour 0 i)
    (mul_lastColour_mul Y)).choose_spec.2 c hc).symm

lemma sum_dotCoeff (hmonic : (a i).Monic) (Y : CyclotomicAlgebra P 1 a) :
    ∑ l, addStrandQuot P 0 a (dotCoeff hmonic Y l) *
      cyclotomicMk P 1 a (SizeAlgebra.X P 0 ^ (l : ℕ) * colour P 0 i) = Y * lastColour 0 i :=
  (existsUnique_sum_dots_eq (i := i) hmonic (Y := Y * lastColour 0 i)
    (mul_lastColour_mul Y)).choose_spec.1

/-- The comparison of one colour is bijective at the lowest level. -/
theorem bijective_comparison_zero (hmonic : (a i).Monic) :
    Function.Bijective
      fun p : ((lowestAction P a).G (pos i)).obj (((lowestAction P a).G (neg i)).obj M) 0 ×
          (Fin (- -((a i).natDegree : ℤ)).toNat → M 0) =>
        (((lowestAction P a).sigma i i M 0).hom p.1 +
          ∑ l : Fin (- -((a i).natDegree : ℤ)).toNat,
            ((lowestAction P a).dottedUnit i l M 0).hom (p.2 l),
        fun l : Fin (-((a i).natDegree : ℤ)).toNat =>
          ((lowestAction P a).dottedCounit i l M 0).hom p.1) := by
  have hd : (- -((a i).natDegree : ℤ)).toNat = (a i).natDegree := by rw [neg_neg]; rfl
  have : Subsingleton
      (((lowestAction P a).G (pos i)).obj (((lowestAction P a).G (neg i)).obj M) 0) :=
    inferInstanceAs (Subsingleton (induceObj i ((restrict i).obj M) 0))
  have : IsEmpty (Fin (-((a i).natDegree : ℤ)).toNat) := ⟨fun l => by have := l.2; omega⟩
  let ψ : induced (addStrandQuot P 0 a) (M 0) →+ (Fin (a i).natDegree → M 0) :=
    BalancedTensor.Induced.liftAdd
      (AddMonoidHom.mk' (fun Y =>
        { toFun := fun m l => dotCoeff hmonic Y l • m
          map_zero' := funext fun l => smul_zero _
          map_add' := fun m m' => funext fun l => smul_add _ m m' }) fun Y Y' =>
        AddMonoidHom.ext fun m => funext fun l => by
          show dotCoeff hmonic (Y + Y') l • m = dotCoeff hmonic Y l • m + dotCoeff hmonic Y' l • m
          rw [dotCoeff_eq hmonic (c := dotCoeff hmonic Y + dotCoeff hmonic Y') (by
            simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, sum_dotCoeff]),
            Pi.add_apply, add_smul])
      fun Y r m => funext fun l => by
        show dotCoeff hmonic (Y * addStrandQuot P 0 a r) l • m = dotCoeff hmonic Y l • r • m
        rw [dotCoeff_eq hmonic (c := fun l => dotCoeff hmonic Y l * r) (by
          rw [mul_assoc Y, (commute_lastColour 0 i r).eq, ← mul_assoc, ← sum_dotCoeff hmonic Y,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, mul_assoc, mul_assoc, (commute_addStrandQuot_X_colour r l i).eq]), mul_smul]
  have hψ (l : Fin (a i).natDegree) (m : M 0) :
      ψ (tmul _ _ (cyclotomicMk P 1 a (SizeAlgebra.X P 0 ^ (l : ℕ) * colour P 0 i)) m) =
        Pi.single l m := by
    refine (BalancedTensor.Induced.liftAdd_tmul _ _ _ m).trans (funext fun l' => ?_)
    show dotCoeff hmonic
      (cyclotomicMk P 1 a (SizeAlgebra.X P 0 ^ (l : ℕ) * colour P 0 i)) l' • m = _
    rw [dotCoeff_eq hmonic (c := fun j => if j = l then (1 : CyclotomicAlgebra P 0 a) else 0) (by
      rw [Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp), if_pos rfl, map_one,
        one_mul, lastColour, ← map_mul, mul_assoc, colour_mul_self])]
    rcases eq_or_ne l' l with rfl | hl <;> simp [*]
  have hval : ∀ r : induced (addStrandQuot P 0 a) (M 0),
      ∑ l : Fin (a i).natDegree, tmul _ _
        (cyclotomicMk P 1 a (SizeAlgebra.X P 0 ^ (l : ℕ) * colour P 0 i)) (ψ r l) =
          mulRight _ (lastColour 0 i) (commute_lastColour 0 i) r := by
    intro r
    induction r using induced_induction with
    | zero => simp
    | pure Y m =>
      rw [show ψ (tmul _ _ Y m) = fun l => dotCoeff hmonic Y l • m from
        BalancedTensor.Induced.liftAdd_tmul _ _ Y m, mulRight_tmul, ← sum_dotCoeff hmonic Y,
        map_sum, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← tmul_mul, (commute_addStrandQuot_X_colour _ l i).eq]
    | add s t hs ht => simp only [map_add, Pi.add_apply, Finset.sum_add_distrib, hs, ht]
  let val : ((lowestAction P a).G (neg i)).obj (((lowestAction P a).G (pos i)).obj M) 0 →+
      induced (addStrandQuot P 0 a) (M 0) :=
    { toFun := fun z => z.1.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hmap (p : ((lowestAction P a).G (pos i)).obj (((lowestAction P a).G (neg i)).obj M) 0 ×
      (Fin (- -((a i).natDegree : ℤ)).toNat → M 0)) :
      val (((lowestAction P a).sigma i i M 0).hom p.1 +
        ∑ l : Fin (- -((a i).natDegree : ℤ)).toNat,
          ((lowestAction P a).dottedUnit i l M 0).hom (p.2 l)) =
      ∑ l : Fin (a i).natDegree, tmul _ _
        (cyclotomicMk P 1 a (SizeAlgebra.X P 0 ^ (l : ℕ) * colour P 0 i))
          (p.2 (Fin.cast hd.symm l)) := by
    rw [map_add, Subsingleton.elim p.1 0, map_zero, map_zero]
    refine (zero_add _).trans ((map_sum val _ _).trans ?_)
    exact Fintype.sum_equiv (finCongr hd) _ _ fun l => dottedUnit_apply i l M _
  refine ⟨fun p p' hpp => Prod.ext (Subsingleton.elim _ _) (funext fun l => ?_), fun zt => ?_⟩
  · have h1 := congrArg (fun q => ψ (val q.1)) hpp
    simp only [hmap, map_sum, hψ, Finset.univ_sum_single] at h1
    simpa using congrFun h1 (Fin.cast hd l)
  · obtain ⟨z, t⟩ := zt
    refine ⟨(0, fun l => ψ (val z) (Fin.cast hd l)), Prod.ext (Subtype.ext (Subtype.ext ?_))
      (Subsingleton.elim _ _)⟩
    refine (hmap _).trans ?_
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq]
    exact (hval (val z)).trans ((mem_inducedPart _).1 z.1.2)

end Cyclotomic

end Canon.KLR

end
