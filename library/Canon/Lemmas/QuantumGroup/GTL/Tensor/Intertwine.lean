/-
The twist against the currents of a tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Step

/-!
# The twist intertwines the currents

An element `J` that moves the coefficients of the currents of either slot by the regularised
products of their multipliers carries the loop currents of a tensor product to those of the
functor applied to the tensor product of the Yangian.

## Main results

* `QuantumGroup.GTL.RepPair.eventually_isSlotShift`
* `QuantumGroup.GTL.RepPair.intertwine_loopTensorX_true`
* `QuantumGroup.GTL.RepPair.intertwine_loopTensorX_false`
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {B : Type*} [NormedCommRing B]
  [NormedAlgebra ℂ B] [FiniteDimensional ℂ B] {ι : B →ₐ[ℂ] A}

/-- The coefficients of a function commute with what its values commute with. -/
theorem commute_jet {G : ℂ → B} {p : ℂ} (hG : AnalyticAt ℂ G p) {w : A}
    (hw : ∀ᶠ z in 𝓝 p, Commute (ι (G z)) w) (n : ℕ) : Commute (ι (jet G p n)) w := by
  set L : B →L[ℂ] A := LinearMap.toContinuousLinearMap
    ((LinearMap.mulRight ℂ w - LinearMap.mulLeft ℂ w).comp ι.toLinearMap)
  have h : jet (fun z => L (G z)) p n = L (jet G p n) := jet_clm L hG n
  rw [jet_congr (g := fun _ => (0 : A)) (hw.mono fun z hz => by
    simp [L, hz.eq]) n, jet_const, ite_self] at h
  exact sub_eq_zero.1 (by simpa [L] using h.symm)

omit [FiniteDimensional ℂ B] in
/-- **An element moving the coefficients moves their combinations by the multiplier.** -/
theorem Moves.mul_sum_jet {x : ℕ → A} {K : ℕ} {p : ℂ} {u : B} {G H : ℂ → B}
    (hu : Moves ι x K p u G) (hx : ∀ l, K ≤ l → x l = 0) (hH : AnalyticAt ℂ H p)
    (hG : AnalyticAt ℂ G p) (hc : ∀ n l, Commute (ι (jet G p n)) (x l)) :
    ι u * ∑ l ∈ range K, ι (jet H p l) * x l =
      (∑ l ∈ range K, ι (jet (fun z => H z * G z) p l) * x l) * ι u := by
  calc ι u * ∑ l ∈ range K, ι (jet H p l) * x l
      = ∑ l ∈ range K, ∑ n ∈ range K, ι (jet H p l * jet G p n) * x (l + n) * ι u := by
        rw [mul_sum]
        refine sum_congr rfl fun l _ => ?_
        rw [← mul_assoc, ← map_mul, mul_comm, map_mul, mul_assoc, hu l, mul_sum]
        exact sum_congr rfl fun n _ => by
          rw [map_mul, map_mul, ← mul_assoc (x (l + n)), ← (hc n (l + n)).eq]
          simp only [mul_assoc]
    _ = ∑ l ∈ range K, ∑ n ∈ range (K - l),
          ι (jet H p l * jet G p n) * x (l + n) * ι u :=
        sum_congr rfl fun l _ => (sum_subset (range_mono (Nat.sub_le K l)) fun n _ hn => by
          rw [hx _ (by simp only [mem_range, not_lt] at hn; omega), mul_zero, zero_mul]).symm
    _ = _ := by
        rw [← sum_range_diag_flip K fun l n => ι (jet H p l * jet G p n) * x (l + n) * ι u,
          sum_mul]
        refine sum_congr rfl fun N _ => ?_
        rw [jet_mul hH hG, map_sum, sum_mul, sum_mul]
        exact sum_congr rfl fun m hm => by
          rw [Nat.add_sub_cancel' (Nat.le_of_lt_succ (mem_range.1 hm))]

/-- A map of algebras carries regularised products to regularised products. -/
theorem IsRegular.regProd_map {B' : Type*} [NormedCommRing B'] [NormedAlgebra ℂ B']
    [CompleteSpace B] [CompleteSpace B'] {ξ : ℂ → B} {a : B} {P : Finset ℂ}
    (h : IsRegular ξ a P) (φ : B →ₐ[ℂ] B') {η u : ℂ} (hη : η = 1 ∨ η = -1)
    (hu : u ∈ regSet η P) : regProd η (fun z => φ (ξ z)) (φ a) u = φ (regProd η ξ a u) := by
  have hφ : Continuous φ := φ.toLinearMap.continuous_of_finiteDimensional
  refine Tendsto.limUnder_eq (((hφ.tendsto _).comp (h.tendsto_regProd hη hu)).congr fun N => ?_)
  let := NormedAlgebra.restrictScalars ℚ ℂ B
  let := NormedAlgebra.restrictScalars ℚ ℂ B'
  simp only [Function.comp_apply, regPartial, map_mul, map_prod, NormedSpace.map_exp φ hφ,
    map_smul]

end General

open Yangian

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  (π : RepPair C ħ R) (P : Bool → I → Finset ℂ) (K : ℕ)

/-- The shift `s` keeps the poles of either slot, modulo the integers, away from the poles and
the degenerate values of the other series `ξ_i`. -/
def RepPair.IsSlotShift (s : ℂ) : Prop :=
  ∀ b i, ∀ p ∈ P b i, ∀ n : ℤ, p + slotDir b * s + n ∉ P (!b) i ∧
    IsUnit (π.xiPair P K (!b) i (p + slotDir b * s + n))

variable [FiniteDimensional ℂ R] {π P K}

/-- The regular set of `ξ_i` of a slot and its units, containing the shifted poles of the other. -/
theorem RepPair.IsSlotShift.exists_perSet {s : ℂ} (hs : π.IsSlotShift P K s)
    (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (b : Bool) (i : I) {p : ℂ} (hp : p ∈ P b i) :
    ∃ Q : Finset ℂ, IsRegular (π.xiPair P K (!b) i) (π.log (!b) i 0) Q ∧ P (!b) i ⊆ Q ∧
      (∀ y ∉ Q, IsUnit (π.xiPair P K (!b) i y)) ∧ p + slotDir b * s ∈ perSet Q := by
  classical
  set Q : Finset ℂ := P (!b) i ∪ ((h (!b)).finite_not_isUnit i).toFinset.filter
    fun y => ¬IsUnit (π.xiPair P K (!b) i y)
  refine ⟨Q, ?_, subset_union_left, fun y hy => ?_, fun q hq n he => ?_⟩
  · rw [← π.incl_xiResidue]
    exact ((h (!b)).isRegular_xiCartan i).map (π.incl (!b)) subset_union_left
  · by_contra hn
    refine hy (mem_union_right _ (mem_filter.2 ⟨Set.Finite.mem_toFinset _ |>.2 ⟨?_, ?_⟩, hn⟩))
    · exact fun hP => hy (mem_union_left _ hP)
    · exact fun hu => hn (hu.map (π.incl (!b)))
  · have hq' := hs b i p hp (-n)
    rw [show p + slotDir b * s + ((-n : ℤ) : ℂ) = q by rw [he]; push_cast; ring] at hq'
    rcases mem_union.1 hq with hq | hq
    exacts [hq'.1 hq, (mem_filter.1 hq).2 hq'.2]

/-- Almost every shift is a slot shift. -/
theorem RepPair.eventually_isSlotShift [Fintype I] (h : ∀ b, IsPoleBound (π.rep b) (P b) K) :
    ∀ᶠ s in codiscrete ℂ, π.IsSlotShift P K s := by
  classical
  simp only [RepPair.IsSlotShift, eventually_all, eventually_all_finset]
  intro b i p _
  set Q : Finset ℂ := P (!b) i ∪ ((h (!b)).finite_not_isUnit i).toFinset
  have hper : perSet (Q.image fun q => slotDir b * (q - p)) ∈ codiscrete ℂ :=
    mem_codiscrete.2 fun x => disjoint_principal_right.2 (by
      simpa [compl_compl] using eventually_mem_perSet _ x)
  filter_upwards [hper] with s hs n
  have hn : p + slotDir b * s + n ∉ Q := fun hq => by
    have hd : slotDir b = 1 ∨ slotDir b = -1 := by cases b <;> simp [slotDir]
    rcases hd with hd | hd <;> rw [hd] at hq hs
    · exact hs _ (mem_image_of_mem _ hq) (-n) (by push_cast; ring)
    · exact hs _ (mem_image_of_mem _ hq) n (by ring)
  simp only [Q, mem_union, Set.Finite.mem_toFinset, not_or] at hn
  refine ⟨hn.1, IsUnit.map (π.incl (!b)) ?_⟩
  by_contra hu
  exact hn.2 ⟨hn.1, hu⟩

omit [FiniteDimensional ℂ R] in
/-- The inclusion of the Cartan subalgebra of a slot does not move its elements. -/
theorem RepPair.coe_incl (b : Bool) (a : GTL.cartan (π.rep b)) :
    ((π.incl b a : π.cartan) : R) = (a : R) := by
  rw [RepPair.incl]
  exact Subalgebra.coe_inclusion _ a

omit [FiniteDimensional ℂ R] in
/-- An element of the Cartan subalgebra of one slot commutes with the currents of the other. -/
theorem RepPair.commute_incl_xPart (b ε : Bool) (i : I) (p : ℂ) (l : ℕ)
    (a : GTL.cartan (π.rep (!b))) :
    Commute ((π.incl (!b) a : π.cartan) : R) (xPart (π.rep b) (P b) K ε i p l) := by
  have hy : ∀ r, Commute (a : R) (xSeq (π.rep b) ε i r) := fun r => by
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute a.2 ?_).symm
    rintro _ ⟨⟨j, n⟩, rfl⟩
    exact π.commute_not b _ _
  rw [RepPair.coe_incl, xPart, part, evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum]
  exact Commute.sum_right _ _ _ fun r _ => (hy r).smul_right _

/-- The value `g^±_i(u)` of a slot in the algebra of the pair, as a regularised product. -/
theorem RepPair.regProd_xiPair (h : ∀ b, IsPoleBound (π.rep b) (P b) K) (b : Bool) (i : I)
    {η u : ℂ} (hη : η = 1 ∨ η = -1) (hu : u ∈ regSet η (P b i)) :
    regProd η (π.xiPair P K b i) (π.log b i 0) u =
      π.incl b (gCartan (π.rep b) (P b) K η i u) := by
  rw [← π.incl_xiResidue]
  exact ((h b).isRegular_xiCartan i).regProd_map (π.incl b) hη hu

variable {J : π.cartan} {s : ℂ}

/-- The function by which a twist at `s` moves the currents of a slot. -/
private def slotFactor (π : RepPair C ħ R) (P : Bool → I → Finset ℂ) (K : ℕ) (s : ℂ) (b ε : Bool)
    (i : I) (z : ℂ) : π.cartan :=
  if b = ε then π.incl (!b) (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (z + slotDir b * s))
  else Ring.inverse
    (π.incl (!b) (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (z + slotDir b * s)))

omit [FiniteDimensional ℂ R] in
/-- The multiplier of the first slot. -/
private theorem slotFactor_first (ε : Bool) (i : I) (z : ℂ) :
    slotFactor π P K s true ε i z =
      if ε then π.incl false (gCartan (π.rep false) (P false) K 1 i (z + s))
      else Ring.inverse (π.incl false (gCartan (π.rep false) (P false) K 1 i (z + s))) := by
  cases ε <;> simp [slotFactor, slotDir] <;> rfl

omit [FiniteDimensional ℂ R] in
/-- The multiplier of the second slot. -/
private theorem slotFactor_second (ε : Bool) (i : I) (z : ℂ) :
    slotFactor π P K s false ε i z =
      if ε then Ring.inverse (π.incl true (gCartan (π.rep true) (P true) K (-1) i (z - s)))
      else π.incl true (gCartan (π.rep true) (P true) K (-1) i (z - s)) := by
  cases ε <;> simp [slotFactor, slotDir, sub_eq_add_neg] <;> rfl

/-- The regularised product of the multiplier near a pole of the slot. -/
private theorem eventually_regProd_slotMult (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
    (hs : π.IsSlotShift P K s) (b ε : Bool) (i : I) {p : ℂ} (hp : p ∈ P b i) :
    ∀ᶠ z in 𝓝 p, regProd 1 (π.slotMult P K b ε i) (sgn ε • π.log (!b) i 0) (slotDir b * z + s) =
        slotFactor π P K s b ε i z ∧
      AnalyticAt ℂ (slotFactor π P K s b ε i) z ∧
      IsUnit (π.incl (!b)
        (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (z + slotDir b * s))) := by
  obtain ⟨Q, hQ, hPQ, hu, hmem⟩ := hs.exists_perSet h b i hp
  have hη : slotDir b = 1 ∨ slotDir b = -1 := by cases b <;> simp [slotDir]
  have hev : ∀ᶠ z in 𝓝 p, z + slotDir b * s ∈ perSet Q :=
    ((continuous_id.add continuous_const).tendsto p).eventually ((isOpen_perSet Q).mem_nhds hmem)
  refine (eventually_eventually_nhds.2 hev).mono fun z hz => ?_
  have hzQ : z + slotDir b * s ∈ regSet (slotDir b) Q := perSet_subset_regSet hη Q hz.self_of_nhds
  have hval : ∀ y ∈ regSet (slotDir b) Q, regProd (slotDir b) (π.xiPair P K (!b) i)
      (π.log (!b) i 0) y = π.incl (!b) (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i y) :=
    fun y hy => RepPair.regProd_xiPair h (!b) i hη fun n hn => hy n (hPQ hn)
  have hunit : ∀ n : ℕ, IsUnit (π.xiPair P K (!b) i (z + slotDir b * s + slotDir b * (n + 1))) :=
    fun n => hu _ (hzQ n)
  have hg : IsUnit (π.incl (!b)
      (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (z + slotDir b * s))) := by
    rw [← hval _ hzQ]
    exact hQ.isUnit_regProd hη hzQ hunit
  refine ⟨?_, ?_, hg⟩
  · have hsgn : sgn ε • π.log (!b) i 0 =
        if b = ε then slotDir b • π.log (!b) i 0 else -(slotDir b • π.log (!b) i 0) := by
      cases b <;> cases ε <;> simp [sgn, slotDir]
    have hfun : ∀ f : ℂ → π.cartan, ∀ a, regProd 1 (fun y => f (slotDir b * y)) (slotDir b • a)
        (slotDir b * z + s) = regProd (slotDir b) f a (z + slotDir b * s) := by
      intro f a
      cases b
      · simp only [slotDir, Bool.false_eq_true, if_false, neg_one_mul, neg_one_smul]
        rw [regProd_comp_neg]
        congr 1
        ring
      · simp [slotDir]
    rw [hsgn, slotFactor]
    split_ifs with hbε
    · rw [show π.slotMult P K b ε i = fun y => π.xiPair P K (!b) i (slotDir b * y) from
        funext fun y => if_pos hbε, hfun, hval _ hzQ]
    · rw [show π.slotMult P K b ε i =
          fun y => (fun w => Ring.inverse (π.xiPair P K (!b) i w)) (slotDir b * y) from
        funext fun y => if_neg hbε, ← smul_neg,
        hfun (fun w => Ring.inverse (π.xiPair P K (!b) i w)), hQ.regProd_inverse hη hzQ hunit,
        hval _ hzQ]
  · have han : AnalyticAt ℂ (fun y => π.incl (!b)
        (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (y + slotDir b * s))) z := by
      refine ((hQ.analyticAt_regProd hη hzQ).comp_of_eq (f := fun y => y + slotDir b * s)
        (by fun_prop) rfl).congr ?_
      exact hz.mono fun y hy => hval _ (perSet_subset_regSet hη Q hy)
    unfold slotFactor
    split_ifs
    · exact han
    · obtain ⟨x, hx⟩ := hg
      exact (analyticAt_inverse (𝕜 := ℂ) x).comp_of_eq han hx.symm

omit [FiniteDimensional ℂ R] in
/-- The values of a multiplier commute with the currents of the slot. -/
private theorem commute_slotFactor (b ε : Bool) (i : I) (p : ℂ) (l : ℕ) (z : ℂ)
    (hu : IsUnit (π.incl (!b)
      (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (z + slotDir b * s)))) :
    Commute (slotFactor π P K s b ε i z : R) (xPart (π.rep b) (P b) K ε i p l) := by
  unfold slotFactor
  split_ifs
  · exact RepPair.commute_incl_xPart b ε i p l _
  · obtain ⟨w, hw⟩ := hu
    have hc : Commute ((Units.map π.cartan.val.toMonoidHom w : Rˣ) : R)
        (xPart (π.rep b) (P b) K ε i p l) := by
      simpa [hw] using RepPair.commute_incl_xPart b ε i p l
        (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (z + slotDir b * s))
    rw [← hw, Ring.inverse_unit]
    simpa using hc.units_inv_left

variable (h : ∀ b, IsPoleBound (π.rep b) (P b) K)
  (hP : ∀ b i, Complex.IsNonCongruent (P b i : Set ℂ)) (hs : π.IsSlotShift P K s)
  (hJ : ∀ b ε i, ∀ p ∈ P b i, Moves π.cartan.val (fun n => xPart (π.rep b) (P b) K ε i p n) K p J
    fun z => regProd 1 (π.slotMult P K b ε i) (sgn ε • π.log (!b) i 0) (slotDir b * z + s))

include h hs hJ

/-- **The twist carries a current of a slot to the current with the multiplier.** -/
private theorem intertwine_applyFun (b ε : Bool) (i : I) {F G : ℂ → π.cartan}
    (hF : ∀ p ∈ P b i, AnalyticAt ℂ F p)
    (hFG : ∀ p ∈ P b i, (fun z => F z * slotFactor π P K s b ε i z) =ᶠ[𝓝 p] G) :
    (J : R) * applyFun (π.rep b) (P b) K ε i (fun z => (F z : R)) =
      applyFun (π.rep b) (P b) K ε i (fun z => (G z : R)) * J := by
  rw [applyFun, applyFun, mul_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  have hev := eventually_regProd_slotMult h hs b ε i hp
  have hx : ∀ l, K ≤ l → xPart (π.rep b) (P b) K ε i p l = 0 := fun l hl =>
    part_eq_zero fun _ => hl
  have hG : AnalyticAt ℂ (slotFactor π P K s b ε i) p := hev.self_of_nhds.2.1
  have hcoe : ∀ {H : ℂ → π.cartan}, AnalyticAt ℂ H p → ∀ l,
      jet (fun z => (H z : R)) p l = ((jet H p l : π.cartan) : R) :=
    fun hH l => jet_clm (LinearMap.toContinuousLinearMap π.cartan.val.toLinearMap) hH l
  have := ((hJ b ε i p hp).congr (hev.mono fun z hz => hz.1)).mul_sum_jet hx (hF p hp) hG
    fun n l => commute_jet hG
      (hev.mono fun z hz => commute_slotFactor b ε i p l z hz.2.2) n
  simp only [hcoe (hF p hp), hcoe (((hF p hp).fun_mul hG).congr (hFG p hp))]
  refine this.trans ?_
  simp only [jet_congr (hFG p hp)]
  rfl

omit hJ in
/-- The monodromy of the other slot near a shifted pole is `g^+ ξ g^-`. -/
private theorem eventually_sCartan (b : Bool) (i : I) {p : ℂ} (hp : p ∈ P b i) :
    ∀ᶠ z in 𝓝 p,
      AnalyticAt ℂ (fun y => π.incl (!b)
        (sCartan (π.rep (!b)) (P (!b)) K i (y + slotDir b * s))) z ∧
      π.incl (!b) (sCartan (π.rep (!b)) (P (!b)) K i (z + slotDir b * s)) =
        π.incl (!b) (gCartan (π.rep (!b)) (P (!b)) K 1 i (z + slotDir b * s)) *
          π.xiPair P K (!b) i (z + slotDir b * s) *
          π.incl (!b) (gCartan (π.rep (!b)) (P (!b)) K (-1) i (z + slotDir b * s)) ∧
      IsUnit (π.incl (!b)
        (gCartan (π.rep (!b)) (P (!b)) K (slotDir b) i (z + slotDir b * s))) := by
  obtain ⟨Q, hQ, hPQ, hu, hmem⟩ := hs.exists_perSet h b i hp
  have hη : slotDir b = 1 ∨ slotDir b = -1 := by cases b <;> simp [slotDir]
  have hev : ∀ᶠ z in 𝓝 p, z + slotDir b * s ∈ perSet Q :=
    ((continuous_id.add continuous_const).tendsto p).eventually ((isOpen_perSet Q).mem_nhds hmem)
  have hval : ∀ {η : ℂ}, (η = 1 ∨ η = -1) → ∀ y ∈ perSet Q,
      regProd η (π.xiPair P K (!b) i) (π.log (!b) i 0) y =
        π.incl (!b) (gCartan (π.rep (!b)) (P (!b)) K η i y) :=
    fun hη y hy => RepPair.regProd_xiPair h (!b) i hη
      fun n hn => perSet_subset_regSet hη Q hy n (hPQ hn)
  have hmon : ∀ y ∈ perSet Q, π.incl (!b) (sCartan (π.rep (!b)) (P (!b)) K i y) =
      monodromy (π.xiPair P K (!b) i) y := fun y hy =>
    (((h (!b)).isRegular_xiCartan i).monodromy_map (π.incl (!b))
      fun q hq n => hy q (hPQ hq) n).symm
  refine (eventually_eventually_nhds.2 hev).mono fun z hz => ⟨?_, ?_, ?_⟩
  · exact ((hQ.analyticAt_monodromy hz.self_of_nhds).comp_of_eq
      (f := fun y => y + slotDir b * s) (by fun_prop) rfl).congr
        (hz.mono fun y hy => (hmon _ hy).symm)
  · rw [hmon _ hz.self_of_nhds,
      hQ.monodromy_eq (perSet_subset_regSet (.inl rfl) Q hz.self_of_nhds)
        (perSet_subset_regSet (.inr rfl) Q hz.self_of_nhds), hval (.inl rfl) _ hz.self_of_nhds,
      hval (.inr rfl) _ hz.self_of_nhds]
  · rw [← hval hη _ hz.self_of_nhds]
    exact hQ.isUnit_regProd hη (perSet_subset_regSet hη Q hz.self_of_nhds)
      fun n => hu _ (perSet_subset_regSet hη Q hz.self_of_nhds n)

include hP

omit hs hJ in
/-- A scaled value `g^±` of a slot at a pole of this slot. -/
private theorem analyticAt_cycExp_smul_gPair (b : Bool) {η : ℂ} (hη : η = 1 ∨ η = -1) (i : I)
    (k : ℂ) (t : ℂ) {p : ℂ} (hp : p ∈ P b i) :
    AnalyticAt ℂ (fun z => cycExp (k * (z + t)) •
      π.incl b (gCartan (π.rep b) (P b) K η i z)) p :=
  ((analyticAt_cycExp _).comp_of_eq (f := fun z => k * (z + t)) (by fun_prop) rfl).fun_smul
    (((LinearMap.toContinuousLinearMap (π.incl b).toLinearMap).analyticAt _).comp
      (((h b).isRegular_xiCartan i).analyticAt_regProd hη (mem_regSet_of_mem (hP b i) hη hp)))

/-- **The twist against the raising currents of a tensor product.** -/
theorem RepPair.intertwine_loopTensorX_true (c : Bool → I → ℂ) (i : I) (k : ℤ) :
    (J : R) * π.loopTensorX P K c s true i k =
      ((c true i * ħ) •
        (applyFun (π.rep true) (P true) K true i (fun u => ((cycExp (k * (u + s)) •
            (π.incl true (gCartan (π.rep true) (P true) K 1 i u) *
              π.incl false (gCartan (π.rep false) (P false) K 1 i (u + s))) : π.cartan) : R)) +
          applyFun (π.rep false) (P false) K true i (fun u => ((cycExp (k * u) •
            (π.incl true (gCartan (π.rep true) (P true) K 1 i (u - s)) *
              π.xiPair P K true i (u - s) *
              π.incl false (gCartan (π.rep false) (P false) K 1 i u)) : π.cartan) : R)))) * J := by
  have key₁ := intertwine_applyFun h hs hJ true true i
    (F := fun u => cycExp (k * (u + s)) • π.incl true (gCartan (π.rep true) (P true) K 1 i u))
    (G := fun u => cycExp (k * (u + s)) •
      (π.incl true (gCartan (π.rep true) (P true) K 1 i u) *
        π.incl false (gCartan (π.rep false) (P false) K 1 i (u + s))))
    (fun p hp => analyticAt_cycExp_smul_gPair h hP true (.inl rfl) i _ s hp)
    fun p _ => Eventually.of_forall fun z => by simp [slotFactor_first]
  have key₂ := intertwine_applyFun h hs hJ false true i
    (F := fun u => cycExp (k * u) • (π.incl false (gCartan (π.rep false) (P false) K 1 i u) *
      π.incl true (sCartan (π.rep true) (P true) K i (u - s))))
    (G := fun u => cycExp (k * u) • (π.incl true (gCartan (π.rep true) (P true) K 1 i (u - s)) *
      π.xiPair P K true i (u - s) * π.incl false (gCartan (π.rep false) (P false) K 1 i u)))
    (fun p hp => ?_) fun p hp => ?_
  · rw [RepPair.loopTensorX, loopX, smul_comm, ← applyFun_smul
      (fun p hp => analyticAt_incl ((h true).analyticAt_current (hP true i) true _ hp)), ← smul_add,
      mul_smul_comm, mul_add, smul_mul_assoc, add_mul, ← key₁, ← key₂]
    simp only [current, Subalgebra.coe_smul, RepPair.coe_incl, smul_smul, ← cycExp_add, sgn,
      if_true, show ∀ u : ℂ, (k : ℂ) * s + k * u = k * (u + s) from fun u => by ring]
  · have hm := (eventually_sCartan h hs false i hp).self_of_nhds.1
    simp only [slotDir, Bool.false_eq_true, if_false, Bool.not_false, neg_one_mul,
      ← sub_eq_add_neg] at hm
    simp only [← smul_mul_assoc]
    exact (by simpa using analyticAt_cycExp_smul_gPair h hP false (.inl rfl) i k 0 hp :
      AnalyticAt ℂ _ p).fun_mul hm
  · filter_upwards [eventually_sCartan h hs false i hp] with z hz
    obtain ⟨-, hmon, hu⟩ := hz
    simp only [slotDir, Bool.false_eq_true, if_false, neg_one_mul, ← sub_eq_add_neg] at hmon hu
    have hmon' : π.incl true (sCartan (π.rep true) (P true) K i (z - s)) =
        π.incl true (gCartan (π.rep true) (P true) K 1 i (z - s)) * π.xiPair P K true i (z - s) *
          π.incl true (gCartan (π.rep true) (P true) K (-1) i (z - s)) := hmon
    have hu' : IsUnit (π.incl true (gCartan (π.rep true) (P true) K (-1) i (z - s))) := hu
    rw [slotFactor_second, if_pos rfl, hmon', smul_mul_assoc]
    congr 1
    rw [← mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hu', mul_one]
    ring

/-- **The twist against the lowering currents of a tensor product.** -/
theorem RepPair.intertwine_loopTensorX_false (c : Bool → I → ℂ) (i : I) (k : ℤ) :
    (J : R) * π.loopTensorX P K c s false i k =
      ((c false i * ħ) •
        (applyFun (π.rep true) (P true) K false i (fun u => ((cycExp (k * (u + s)) •
            (π.xiPair P K false i (u + s) *
              π.incl false (gCartan (π.rep false) (P false) K (-1) i (u + s)) *
              π.incl true (gCartan (π.rep true) (P true) K (-1) i u)) : π.cartan) : R)) +
          applyFun (π.rep false) (P false) K false i (fun u => ((cycExp (k * u) •
            (π.incl true (gCartan (π.rep true) (P true) K (-1) i (u - s)) *
              π.incl false (gCartan (π.rep false) (P false) K (-1) i u)) :
                π.cartan) : R)))) * J := by
  have key₁ := intertwine_applyFun h hs hJ true false i
    (F := fun u => cycExp (k * (u + s)) • (π.incl true (gCartan (π.rep true) (P true) K (-1) i u) *
      π.incl false (sCartan (π.rep false) (P false) K i (u + s))))
    (G := fun u => cycExp (k * (u + s)) • (π.xiPair P K false i (u + s) *
      π.incl false (gCartan (π.rep false) (P false) K (-1) i (u + s)) *
      π.incl true (gCartan (π.rep true) (P true) K (-1) i u)))
    (fun p hp => ?_) fun p hp => ?_
  have key₂ := intertwine_applyFun h hs hJ false false i
    (F := fun u => cycExp (k * u) • π.incl false (gCartan (π.rep false) (P false) K (-1) i u))
    (G := fun u => cycExp (k * u) •
      (π.incl true (gCartan (π.rep true) (P true) K (-1) i (u - s)) *
        π.incl false (gCartan (π.rep false) (P false) K (-1) i u)))
    (fun p hp => by simpa using analyticAt_cycExp_smul_gPair h hP false (.inr rfl) i k 0 hp)
    fun p _ => Eventually.of_forall fun z => by simp [slotFactor_second, mul_comm]
  · rw [RepPair.loopTensorX, loopX, ← smul_add, mul_smul_comm, mul_add, smul_mul_assoc, add_mul,
      ← key₁, ← key₂, add_comm]
    simp only [current, Subalgebra.coe_smul, RepPair.coe_incl, sgn, Bool.false_eq_true, if_false]
  · have hm := (eventually_sCartan h hs true i hp).self_of_nhds.1
    simp only [slotDir, if_true, Bool.not_true, one_mul] at hm
    simp only [← smul_mul_assoc]
    exact (analyticAt_cycExp_smul_gPair h hP true (.inr rfl) i k s hp).fun_mul hm
  · filter_upwards [eventually_sCartan h hs true i hp] with z hz
    obtain ⟨-, hmon, hu⟩ := hz
    simp only [slotDir, if_true, one_mul] at hmon hu
    have hmon' : π.incl false (sCartan (π.rep false) (P false) K i (z + s)) =
        π.incl false (gCartan (π.rep false) (P false) K 1 i (z + s)) *
          π.xiPair P K false i (z + s) *
          π.incl false (gCartan (π.rep false) (P false) K (-1) i (z + s)) := hmon
    have hu' : IsUnit (π.incl false (gCartan (π.rep false) (P false) K 1 i (z + s))) := hu
    rw [slotFactor_first, if_neg Bool.false_ne_true, hmon', smul_mul_assoc]
    congr 1
    calc _ = π.incl false (gCartan (π.rep false) (P false) K 1 i (z + s)) *
          Ring.inverse (π.incl false (gCartan (π.rep false) (P false) K 1 i (z + s))) *
          (π.incl true (gCartan (π.rep true) (P true) K (-1) i z) *
            π.xiPair P K false i (z + s) *
            π.incl false (gCartan (π.rep false) (P false) K (-1) i (z + s))) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hu', one_mul]; ring

end QuantumGroup.GTL

end
