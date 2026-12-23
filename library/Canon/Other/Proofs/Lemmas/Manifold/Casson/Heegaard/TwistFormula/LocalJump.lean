import Canon.Other.Proofs.Lemmas.CharacterVariety.SUTwo.Slice
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TupleDegree.Composition
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.Centraliser
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.SignBridge
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.TwistFormula.SqueezeHomotopy

/-!
# The degree gained at a member where the squeeze turns once

Where the commutator of the first handle of the first map is such that a small squeeze of its
translate turns once round `SU(2)`, the rotations of the second map pass both rotations carrying
its pair into the gauge. So for small radii the gauge system gains there twice the local sign of
the handle map of the difference.

## Main results

* `Canon.CassonHeegaard.tupleDegree_update_squeeze`
* `Canon.CassonHeegaard.det_differentialMatrix_gauge_conjugate_pos`
* `Canon.CassonHeegaard.exists_tupleDegree_gaugeSystem_squeeze`
-/

noncomputable section

open Matrix Set Filter Topology Function
open scoped commutatorElement ContDiff

namespace Canon.CassonHeegaard

variable {g : ℕ} {i₀ : Fin g}

theorem eq_negOne_of_halfTrace_le {C : SUTwoGroup} (h : halfTrace C ≤ -1) : C = negOne := by
  have hn := normSq_firstRow C
  rw [halfTrace_eq] at h
  simp only [Complex.normSq_apply, firstRow] at hn h
  refine firstRow_injective (Prod.ext ?_ ?_) <;> apply Complex.ext <;>
    simp [firstRow, negOne, ofRow] <;> nlinarith

/-- A squeezed translate of one member, rotated, has degree one over every target. -/
theorem tupleDegree_update_squeeze {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℝ}
    {hd : 0 < d ∧ d ≤ 1} (a w : SUTwoGroup) (j : ι) (y : SUTwoTuple ι) :
    tupleDegree (fun x => update x j (a * squeeze d hd 1 (w * x j))) univ y = 1 := by
  have := CharacterVariety.compactSpace_suTwo
  set Φ : ℝ → SUTwoTuple ι → SUTwoTuple ι :=
    fun s x => update x j (a * squeeze d hd s (w * x j)) with hΦdef
  have hΦ : IsSmoothFamily Φ := fun i => by
    rcases eq_or_ne i j with rfl | hi
    · simpa [hΦdef] using (isSmoothValue_const a).mul
        (((isSmoothValue_const w).mul (isSmoothValue_apply (κ := ι) i)).squeeze contDiff_const
          contDiff_id fun _ => hd)
    · simpa [hΦdef, hi] using isSmoothValue_apply (κ := ι) i
  have h := tupleDegree_eq_of_homotopy (Φ := Φ) (γ := fun _ => y) (𝒲 := univ) hΦ contDiff_const
    isOpen_univ (by
      convert (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
        (isCompact_univ (X := SUTwoTuple ι)) |>.inter_right
        (isClosed_eq hΦ.continuous_uncurry (continuous_const (y := y))) using 1
      ext p
      simp [and_assoc])
  simp only [preimage_univ] at h
  rw [show (fun x => update x j (a * squeeze d hd 1 (w * x j))) = Φ 1 from rfl, ← h,
    show Φ 0 = fun x => update x j (a * w * x j) from
      funext fun x => by simp [hΦdef, squeeze_zero, mul_assoc]]
  exact tupleDegree_update_mul (a * w) j y

/-- Where a pair is carried into the gauge the gauge of its conjugates moves positively with the
rotation. -/
theorem det_differentialMatrix_gauge_conjugate_pos (q y : SUTwoTuple (Fin g × Fin 2))
    (h : InGauge (conjugate (y (i₀, 1)) q (i₀, 0)) (conjugate (y (i₀, 1)) q (i₀, 1))) :
    0 < (differentialMatrix (fun x => update x (i₀, 1)
      (gauge (conjugate (x (i₀, 1)) q (i₀, 0)) (conjugate (x (i₀, 1)) q (i₀, 1)))) y).det := by
  set G := fun x : SUTwoTuple (Fin g × Fin 2) => update x (i₀, 1)
    (gauge (conjugate (x (i₀, 1)) q (i₀, 0)) (conjugate (x (i₀, 1)) q (i₀, 1))) with hG
  set u := y (i₀, 1) with hu
  set x' := conjugate u q with hx'
  have hrow : ∀ i c, i.1 ≠ (i₀, 1) →
      differentialMatrix G y i c = (1 : Matrix _ _ ℝ) i c := fun i c hi => by
    rw [differentialMatrix, Matrix.of_apply,
      velocity_eq_of_forall_apply_eq (c := fun t => G (update y c.1 (y c.1 * oneParameter c.2 t)))
        (i := i.1) (d := fun t => update y c.1 (y c.1 * oneParameter c.2 t)) (j := i.1)
        (fun t => by simp [hG, hi]) i.2,
      velocity_update, Matrix.one_apply, Pi.single_apply]
  rw [Matrix.twoBlockTriangular_det _ fun i => i.1 = (i₀, 1)]
  · have e1 : (differentialMatrix G y).toSquareBlockProp (fun i => ¬ i.1 = (i₀, 1)) = 1 := by
      ext ⟨i, hi⟩ ⟨j, hj⟩
      simp [toSquareBlockProp_def, hrow i j hi, Matrix.one_apply]
    let φ : SUTwoTuple Unit → SUTwoTuple (Fin g × Fin 2) := fun v => conjugate (v ()) x'
    have hφ : IsSmoothFamily fun _ => φ := fun i =>
      ((isSmoothValue_apply ()).mul (isSmoothValue_const (x' i))).mul (isSmoothValue_apply ()).inv
    have e0 : (differentialMatrix G y).toSquareBlockProp (fun i => i.1 = (i₀, 1)) =
        (gaugeDifferential i₀ x' * orbitMatrix x' * adMatrix u).submatrix
          (fun i => i.1.2) fun i => i.1.2 := by
      ext ⟨⟨i, k⟩, hi⟩ ⟨⟨j, l⟩, hj⟩
      obtain rfl : i = (i₀, 1) := hi
      obtain rfl : j = (i₀, 1) := hj
      set e : ℝ → SUTwoTuple Unit := fun t _ => u * oneParameter l t * u⁻¹ with he
      have hv : ∀ _ : Unit, HasVelocity (fun t => u * oneParameter l t * u⁻¹)
          (adCoords u (Pi.single l 1) + 0) := fun _ => by
        simpa using (hasVelocity_mul_oneParameter u l).mul (hasVelocity_const u⁻¹)
      have he0 : e 0 = 1 := funext fun _ => by simp [he, oneParameter_zero]
      have het : HasTangents e := fun a => ⟨_, hv a⟩
      set c : ℝ → SUTwoTuple (Fin g × Fin 2) := fun t => φ (e t) with hc
      have hct : HasTangents c := hφ.hasTangents_comp 0 het
      have hc0 : c 0 = x' := by
        funext n
        simp [hc, φ, he0, conjugate]
      have hvel : velocity c = fun r => (orbitMatrix x' * adMatrix u) r l := by
        rw [show velocity c = differentialMatrix φ 1 *ᵥ velocity e from
          hφ.velocity_comp 0 he0 het]
        funext r
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type,
          Finset.univ_unique, Finset.sum_singleton]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [show velocity e ((default : Unit), n) = _ from HasVelocity.velocity_apply hv () n]
        simp [differentialMatrix, orbitMatrix, adMatrix, LinearMap.toMatrix'_apply, φ]
      have hg := gaugeDifferential_mulVec (i₀ := i₀) hct k
      rw [hc0, hvel] at hg
      simp only [toSquareBlockProp_def, submatrix_apply, differentialMatrix, Matrix.of_apply]
      rw [velocity_eq_of_forall_apply_eq
        (c := fun t => G (update y (i₀, 1) (y (i₀, 1) * oneParameter l t))) (i := (i₀, 1))
        (d := fun t (_ : Unit) => gauge (c t (i₀, 0)) (c t (i₀, 1))) (j := ()) (fun t => by
          have hcj : ∀ n, conjugate (y (i₀, 1) * oneParameter l t) q n = c t n := fun n => by
            simp [hc, φ, he, hx', conjugate, ← hu, mul_assoc]
          simp [hG, ← hcj]) k, ← hg, Matrix.mul_assoc]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    rw [e0, e1, det_one, mul_one]
    let e : {i : (Fin g × Fin 2) × Fin 3 // i.1 = (i₀, 1)} ≃ Fin 3 :=
      { toFun := fun i => i.1.2
        invFun := fun l => ⟨((i₀, 1), l), rfl⟩
        left_inv := fun i => Subtype.ext (Prod.ext i.2.symm rfl)
        right_inv := fun l => rfl }
    refine (det_submatrix_equiv_self e (gaugeDifferential i₀ x' * orbitMatrix x' * adMatrix u)).symm
      ▸ ?_
    rw [Matrix.det_mul]
    exact mul_pos (det_gauge_mul_orbitMatrix_pos h) (det_adMatrix_pos u)
  · intro i hi j hj
    rw [hrow i j hi, Matrix.one_apply_ne]
    exact fun e => hi (e ▸ hj)

/-- Near a target where a translate of one member is `-1` an open set holds all tuples in which
that translate has half trace near `-1`. -/
theorem exists_forall_update_mem {ι : Type*} [DecidableEq ι] {N : Set (SUTwoTuple ι)}
    (hN : IsOpen N) {x : SUTwoTuple ι} (hx : x ∈ N) {b : ι} {w : SUTwoGroup}
    (hw : w * x b = negOne) :
    ∃ ε > 0, ∀ X, halfTrace (w * X) < ε - 1 → update x b X ∈ N := by
  have := CharacterVariety.compactSpace_suTwo
  set S : Set SUTwoGroup := {X | update x b X ∉ N}
  have hS : IsCompact S :=
    (hN.isClosed_compl.preimage ((continuous_const (y := x)).update b continuous_id)).isCompact
  rcases S.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, fun X _ => not_not.1 fun hX => (h ▸ hX : X ∈ (∅ : Set SUTwoGroup))⟩
  obtain ⟨X₀, hX₀, hmin⟩ := hS.exists_isMinOn h (f := fun X => halfTrace (w * X))
    (continuous_halfTrace.comp (continuous_const.mul continuous_id)).continuousOn
  refine ⟨halfTrace (w * X₀) + 1, ?_, fun X hX => not_not.1 fun hXS => ?_⟩
  · by_contra hle
    refine hX₀ ?_
    rwa [mul_left_cancel ((eq_negOne_of_halfTrace_le (by linarith)).trans hw.symm : w * X₀ = _),
      update_eq_self]
  · linarith [isMinOn_iff.1 hmin X hXS]

/-- Near a point where a family of pairs is fixed, does not commute and `κ` does not carry it into
the closed gauge, neither does the family do so at any time. -/
theorem eventually_forall_not_gauge
    {Q : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hQ : Continuous (Function.uncurry Q)) {κ : SUTwoGroup} {p q : SUTwoTuple (Fin g × Fin 2)}
    (hp : ∀ t, Q t p = q) (hq : ¬ Commute (q (i₀, 0)) (q (i₀, 1)))
    (hκ : ¬ (gauge (conjugate κ q (i₀, 0)) (conjugate κ q (i₀, 1)) = 1 ∧
      0 ≤ (firstRow (conjugate κ q (i₀, 0))).1.im ∧
      0 ≤ (firstRow (conjugate κ q (i₀, 1))).2.re)) :
    ∀ᶠ z in 𝓝 p, ∀ t ∈ Icc (0 : ℝ) 1,
      ¬ (gauge (conjugate κ (Q t z) (i₀, 0)) (conjugate κ (Q t z) (i₀, 1)) = 1 ∧
        0 ≤ (firstRow (conjugate κ (Q t z) (i₀, 0))).1.im ∧
        0 ≤ (firstRow (conjugate κ (Q t z) (i₀, 1))).2.re) ∧
      ¬ Commute (Q t z (i₀, 0)) (Q t z (i₀, 1)) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
  have hQc : ∀ n, Continuous fun r : SUTwoTuple (Fin g × Fin 2) × ℝ => Q r.2 r.1 n := fun n =>
    (continuous_apply n).comp (hQ.comp (continuous_snd.prodMk continuous_fst))
  have hcj : ∀ n, Continuous fun r : SUTwoTuple (Fin g × Fin 2) × ℝ =>
      conjugate κ (Q r.2 r.1) n := fun n => (continuous_const.mul (hQc n)).mul continuous_const
  have hclosed : IsClosed ({r : SUTwoTuple (Fin g × Fin 2) × ℝ |
      gauge (conjugate κ (Q r.2 r.1) (i₀, 0)) (conjugate κ (Q r.2 r.1) (i₀, 1)) = 1 ∧
        0 ≤ (firstRow (conjugate κ (Q r.2 r.1) (i₀, 0))).1.im ∧
        0 ≤ (firstRow (conjugate κ (Q r.2 r.1) (i₀, 1))).2.re} ∪
      {r | Commute (Q r.2 r.1 (i₀, 0)) (Q r.2 r.1 (i₀, 1))}) :=
    ((isClosed_eq (continuous_gauge.comp ((hcj _).prodMk (hcj _))) continuous_const).inter
      ((isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_firstRow.comp (hcj _)).fst)).inter
      (isClosed_le continuous_const
        (Complex.continuous_re.comp (continuous_firstRow.comp (hcj _)).snd)))).union
      (isClosed_eq ((hQc _).mul (hQc _)) ((hQc _).mul (hQc _)))
  refine (hclosed.isOpen_compl.eventually_mem (x := (p, t)) ?_).mono fun r hr => ?_
  · simpa only [mem_compl_iff, mem_union, mem_ofPred_eq, hp, not_or] using And.intro hκ hq
  · simpa only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] using hr

/-- After a map of degree one the gauge of the conjugates of a pair which does not commute has
degree two on the sides. -/
theorem tupleDegree_gauge_conjugate_comp {q : SUTwoTuple (Fin g × Fin 2)}
    (hq : ¬ Commute (q (i₀, 0)) (q (i₀, 1)))
    {S : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hS : IsSmoothFamily fun _ => S)
    (hS1 : ∀ y, tupleDegree S univ y = 1) {η : SUTwoTuple (Fin g × Fin 2)} (hη : η (i₀, 1) = 1) :
    let Γ := fun x : SUTwoTuple (Fin g × Fin 2) => update x (i₀, 1)
      (gauge (conjugate (x (i₀, 1)) q (i₀, 0)) (conjugate (x (i₀, 1)) q (i₀, 1)))
    let U := {x : SUTwoTuple (Fin g × Fin 2) |
      0 < (firstRow (conjugate (x (i₀, 1)) q (i₀, 0))).1.im ∧
        0 < (firstRow (conjugate (x (i₀, 1)) q (i₀, 1))).2.re}
    IsSmoothFamily (fun _ => Γ) ∧ IsOpen U ∧ IsCompact (S ⁻¹' U ∩ (Γ ∘ S) ⁻¹' {η}) ∧
      tupleDegree (Γ ∘ S) (S ⁻¹' U) η = 2 := by
  have := CharacterVariety.compactSpace_suTwo
  intro Γ U
  have hcv : IsSmoothFamily fun _ (x : SUTwoTuple (Fin g × Fin 2)) => conjugate (x (i₀, 1)) q :=
    fun n => ((isSmoothValue_apply (i₀, 1)).mul (isSmoothValue_const (q n))).mul
      (isSmoothValue_apply (i₀, 1)).inv
  have hΓ : IsSmoothFamily fun _ => Γ := fun i => by
    rcases eq_or_ne i (i₀, 1) with rfl | hi
    · simpa [Γ] using (hcv (i₀, 0)).gauge (hcv (i₀, 1))
    · simpa [Γ, hi] using isSmoothValue_apply i
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_im.comp
      (continuous_firstRow.comp ((continuous_apply (i₀, 0)).comp hcv.continuous)).fst)).inter
    (isOpen_lt continuous_const (Complex.continuous_re.comp
      (continuous_firstRow.comp ((continuous_apply (i₀, 1)).comp hcv.continuous)).snd))
  let f : SUTwoGroup → SUTwoTuple (Fin g × Fin 2) := fun X => update η (i₀, 1) X
  obtain ⟨l, hl⟩ := exists_conj_inGauge hq
  have hconj : ∀ n, conjugate (negOne * l) q n = conjugate l q n := fun n => by
    simp only [conjugate]
    rw [show negOne * l * q n * (negOne * l)⁻¹ = negOne * (l * q n * l⁻¹) * negOne⁻¹ by group,
      (commute_negOne _).eq, mul_inv_cancel_right]
  have hl' : ∀ u ∈ ({l, negOne * l} : Set SUTwoGroup),
      InGauge (conjugate u q (i₀, 0)) (conjugate u q (i₀, 1)) := by
    rintro u (rfl | rfl)
    · exact hl
    · rw [hconj, hconj]; exact hl
  have hsolΓ : ∀ x ∈ U, Γ x = η → x = f l ∨ x = f (negOne * l) := fun x hx e => by
    have hg : gauge (conjugate (x (i₀, 1)) q (i₀, 0)) (conjugate (x (i₀, 1)) q (i₀, 1)) = 1 := by
      simpa [Γ, hη] using congrFun e (i₀, 1)
    have hx' : ∀ {u}, x (i₀, 1) = u → x = f u := fun {u} hu => funext fun j => by
      rcases eq_or_ne j (i₀, 1) with rfl | hj
      · simp [f, hu]
      · simpa [f, Γ, hη, hj] using congrFun e j
    exact (eq_or_eq_negOne_mul_of_inGauge hl ⟨hg, hx⟩).imp hx' hx'
  have hΓf : ∀ u ∈ ({l, negOne * l} : Set SUTwoGroup), f u ∈ U ∧ Γ (f u) = η ∧
      0 < (differentialMatrix Γ (f u)).det := fun u hu => by
    refine ⟨by simpa [U, f] using (hl' u hu).2, ?_, ?_⟩
    · simp [Γ, f, (hl' u hu).1, update_eq_self_iff, hη]
    · exact det_differentialMatrix_gauge_conjugate_pos q (f u) (by simpa [f] using hl' u hu)
  have hmne : f l ≠ f (negOne * l) := fun e => by
    have h := congrArg halfTrace (congrArg (fun x => (x (i₀, 1)) * l⁻¹) e)
    simp [f, halfTrace_one, halfTrace_neg_one coe_negOne] at h
    norm_num at h
  obtain ⟨A₁, A₂, hA₁, hA₂, hm₁, hm₂, hdis⟩ := t2_separation hmne
  obtain ⟨N₁, hN₁, hn₁, hi₁, hd₁⟩ := exists_injOn_nhds hΓ (hΓf l (by simp)).2.2.ne'
  obtain ⟨N₂, hN₂, hn₂, hi₂, hd₂⟩ := exists_injOn_nhds hΓ (hΓf (negOne * l) (by simp)).2.2.ne'
  set U₁ := U ∩ (A₁ ∩ N₁)
  set U₂ := U ∩ (A₂ ∩ N₂)
  have hU₁ : IsOpen U₁ := hU.inter (hA₁.inter hN₁)
  have hU₂ : IsOpen U₂ := hU.inter (hA₂.inter hN₂)
  have hm₁' : f l ∈ U₁ := ⟨(hΓf l (by simp)).1, hm₁, hn₁⟩
  have hm₂' : f (negOne * l) ∈ U₂ := ⟨(hΓf (negOne * l) (by simp)).1, hm₂, hn₂⟩
  have hSc : S ⁻¹' U ∩ (Γ ∘ S) ⁻¹' {η} = S ⁻¹' {f l, f (negOne * l)} := by
    ext x
    refine ⟨fun h => hsolΓ _ h.1 h.2, fun h => ?_⟩
    rcases h with h | h
    · exact ⟨(h ▸ hm₁'.1 : S x ∈ U), (congrArg Γ h).trans (hΓf l (by simp)).2.1⟩
    · exact ⟨((mem_singleton_iff.1 h) ▸ hm₂'.1 : S x ∈ U),
        (congrArg Γ (mem_singleton_iff.1 h)).trans (hΓf (negOne * l) (by simp)).2.1⟩
  have hcomp : IsCompact (S ⁻¹' U ∩ (Γ ∘ S) ⁻¹' {η}) :=
    hSc ▸ ((Set.toFinite {f l, f (negOne * l)}).isClosed.preimage hS.continuous).isCompact
  have hΓS : IsSmoothFamily fun _ => Γ ∘ S := hΓ.comp hS
  have hSU : IsOpen (S ⁻¹' U) := hU.preimage hS.continuous
  have hcover : S ⁻¹' U ∩ (Γ ∘ S) ⁻¹' {η} ⊆ S ⁻¹' U₁ ∪ S ⁻¹' U₂ := hSc ▸ fun x hx => by
    rcases hx with h | h
    · exact Or.inl (h ▸ hm₁' : S x ∈ U₁)
    · exact Or.inr ((mem_singleton_iff.1 h) ▸ hm₂' : S x ∈ U₂)
  have hsub : S ⁻¹' U₁ ∪ S ⁻¹' U₂ ⊆ S ⁻¹' U :=
    union_subset (fun _ h => h.1) fun _ h => h.1
  refine ⟨hΓ, hU, hcomp, ?_⟩
  rw [tupleDegree_mono hSU ((hU₁.preimage hS.continuous).union (hU₂.preimage hS.continuous)) hsub
      hΓS hcomp hcover,
    tupleDegree_union (hU₁.preimage hS.continuous) (hU₂.preimage hS.continuous)
      ((hdis.mono (fun _ h => h.2.1) fun _ h => h.2.1).preimage S) hΓS (by
        rwa [show (S ⁻¹' U₁ ∪ S ⁻¹' U₂) ∩ (Γ ∘ S) ⁻¹' {η} = S ⁻¹' U ∩ (Γ ∘ S) ⁻¹' {η} from
          Subset.antisymm (inter_subset_inter_left _ hsub) fun x hx => ⟨hcover hx, hx.2⟩])]
  have hone : ∀ {N : Set (SUTwoTuple (Fin g × Fin 2))} {u : SUTwoGroup}, IsOpen N → InjOn Γ N →
      (∀ x ∈ N, (differentialMatrix Γ x).det ≠ 0) → f u ∈ N →
      u ∈ ({l, negOne * l} : Set SUTwoGroup) → tupleDegree (Γ ∘ S) (S ⁻¹' N) η = 1 :=
    fun {N u} hN hiN hdN hu hu' => by
      have hSu : IsCompact (S ⁻¹' {f u}) :=
        (isClosed_singleton.preimage hS.continuous).isCompact
      have h := tupleDegree_comp_left hΓ hS hN hiN hdN hu (hΓf u hu').2.1 isOpen_univ
        (by simpa [inter_eq_self_of_subset_right (preimage_mono (singleton_subset_iff.2 hu))]
          using hSu)
      rw [univ_inter] at h
      rw [h, sign_pos (hΓf u hu').2.2, ← tupleDegree_mono isOpen_univ (hN.preimage hS.continuous)
        (subset_univ _) hS (by rwa [univ_inter]) fun x hx => show S x ∈ N from hx.2 ▸ hu,
        hS1]
      rfl
  rw [hone hU₁ (hi₁.mono fun _ h => h.2.2) (fun x h => hd₁ x h.2.2) hm₁' (by simp),
    hone hU₂ (hi₂.mono fun _ h => h.2.2) (fun x h => hd₂ x h.2.2) hm₂' (by simp)]
  norm_num

/-- After an injective regular map of sign `σ` and a squeezed translate, of a small enough radius,
the gauge of the conjugates of a pair gains `2 σ` on the sides. -/
theorem tupleDegree_gauge_conjugate_squeeze_comp
    {B : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)} (hB : IsSmoothFamily fun _ => B)
    {V : Set (SUTwoTuple (Fin g × Fin 2))} (hV : IsOpen V) (hinj : InjOn B V) {σ : SignType}
    (hσ : σ ≠ 0) (hdet : ∀ v ∈ V, SignType.sign (differentialMatrix B v).det = σ)
    {q : SUTwoTuple (Fin g × Fin 2)} (hq : ¬ Commute (q (i₀, 0)) (q (i₀, 1))) {κ w : SUTwoGroup}
    (hκ : ¬ (gauge (conjugate κ q (i₀, 0)) (conjugate κ q (i₀, 1)) = 1 ∧
      0 ≤ (firstRow (conjugate κ q (i₀, 0))).1.im ∧
      0 ≤ (firstRow (conjugate κ q (i₀, 1))).2.re))
    {d : ℝ} {hd : 0 < d ∧ d ≤ 1} {η : SUTwoTuple (Fin g × Fin 2)} (hη : η (i₀, 1) = 1)
    (hball : ∀ X, halfTrace (w * X) < d - 1 → update η (i₀, 1) X ∈ B '' V) :
    let Γ := fun x : SUTwoTuple (Fin g × Fin 2) => update x (i₀, 1)
      (gauge (conjugate (x (i₀, 1)) q (i₀, 0)) (conjugate (x (i₀, 1)) q (i₀, 1)))
    let U := {x : SUTwoTuple (Fin g × Fin 2) |
      0 < (firstRow (conjugate (x (i₀, 1)) q (i₀, 0))).1.im ∧
        0 < (firstRow (conjugate (x (i₀, 1)) q (i₀, 1))).2.re}
    let S := fun x : SUTwoTuple (Fin g × Fin 2) =>
      update x (i₀, 1) (κ * squeeze d hd 1 (w * x (i₀, 1)))
    IsCompact (V ∩ B ⁻¹' (S ⁻¹' U) ∩ (Γ ∘ S ∘ B) ⁻¹' {η}) →
      tupleDegree (Γ ∘ S ∘ B) (V ∩ B ⁻¹' (S ⁻¹' U)) η = 2 * (σ : ℤ) := by
  intro Γ U S hc
  have hS : IsSmoothFamily fun _ => S := fun i => by
    rcases eq_or_ne i (i₀, 1) with rfl | hi
    · simpa [S] using (isSmoothValue_const κ).mul
        (((isSmoothValue_const w).mul (isSmoothValue_apply (i₀, 1))).squeeze
          contDiff_const contDiff_const fun _ => hd)
    · simpa [S, hi] using isSmoothValue_apply i
  obtain ⟨hΓ, hU, hcomp, hdeg⟩ := tupleDegree_gauge_conjugate_comp (η := η) (q := q) hq hS
    (fun y => tupleDegree_update_squeeze κ w (i₀, 1) y) hη
  have hne : ∀ v ∈ V, (differentialMatrix B v).det ≠ 0 := fun v hv e => hσ (by
    rw [← hdet v hv, e, sign_zero])
  have hBV : IsOpen (B '' V) := isOpen_image_of_injOn hB hinj hne hV Subset.rfl
  have hSU : IsOpen (S ⁻¹' U) := hU.preimage hS.continuous
  have hin : S ⁻¹' U ∩ (Γ ∘ S) ⁻¹' {η} ⊆ B '' V ∩ S ⁻¹' U := fun x ⟨hx, e⟩ => by
    have hxf : update η (i₀, 1) (x (i₀, 1)) = x := funext fun j => by
      rcases eq_or_ne j (i₀, 1) with rfl | hj
      · simp
      · simpa [S, Γ, hj] using (congrFun e j).symm
    refine ⟨hxf ▸ hball _ ?_, hx⟩
    by_contra hle
    have hx' : S x (i₀, 1) = κ := by
      simp [S, squeeze_eq_one (hd := hd) (show d - 1 ≤ _ by linarith)]
    have hside : 0 < (firstRow (conjugate (S x (i₀, 1)) q (i₀, 0))).1.im ∧
        0 < (firstRow (conjugate (S x (i₀, 1)) q (i₀, 1))).2.re := hx
    rw [hx'] at hside
    refine hκ ⟨?_, hside.1.le, hside.2.le⟩
    simpa [Γ, hη, hx'] using congrFun e (i₀, 1)
  have hset : V ∩ B ⁻¹' (S ⁻¹' U) = V ∩ B ⁻¹' (B '' V ∩ S ⁻¹' U) := Set.ext fun v =>
    and_congr_right fun hv => ⟨fun h => ⟨mem_image_of_mem B hv, h⟩, fun h => h.2⟩
  rw [hset] at hc ⊢
  rw [show Γ ∘ S ∘ B = (Γ ∘ S) ∘ B from rfl,
    tupleDegree_comp_right (φ := Γ ∘ S) (hΓ.comp hS) hB hV hinj hσ hdet (hBV.inter hSU)
      inter_subset_left hc,
    ← tupleDegree_mono (φ := Γ ∘ S) hSU (hBV.inter hSU) inter_subset_right (hΓ.comp hS) hcomp hin,
    hdeg, mul_comm]

/-- In a gauge system whose second map is a conjugate of one agreeing with `R` off the first
handle only the gauge of that map differs from the handle map of the difference. -/
theorem gaugeSystem_conjHandle_eq_update (hi₀ : (i₀ : ℕ) = 0)
    (F : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2))
    {R R' : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (k : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup) {z : SUTwoTuple (Fin g × Fin 2)}
    (hR : ∀ j : Fin g × Fin 2, (j.1 : ℕ) ≠ 0 → R' z j = R z j) :
    gaugeSystem F (fun z => conjHandle (k z) (R' z)) z =
      update (handleMap (differenceMap F R z)) (i₀, 1)
        (gauge (conjugate (k z) (R' z) (i₀, 0)) (conjugate (k z) (R' z) (i₀, 1))) := by
  funext ⟨i, s⟩
  by_cases hi : (i : ℕ) = 0
  · obtain rfl : i = i₀ := Fin.ext (hi.trans hi₀.symm)
    fin_cases s <;> simp [gaugeSystem, handleMap, differenceMap, conjHandle, conjugate, hi]
  · have hne : i ≠ i₀ := fun e => hi (e ▸ hi₀)
    simp [gaugeSystem, handleMap, differenceMap, conjHandle, hi, hne, hR (i, s) hi]

/-- At a regular point of the handle map of the difference over which `κ` times the squeeze turns
once, the gauge system gains twice the local sign, for all small radii. -/
theorem exists_tupleDegree_gaugeSystem_squeeze (hi₀ : (i₀ : ℕ) = 0) {d : ℝ}
    {F R : SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2)}
    (hF : IsSmoothFamily fun _ => F) (hR : IsSmoothFamily fun _ => R) {w κ : SUTwoGroup}
    {p : SUTwoTuple (Fin g × Fin 2)}
    (hdet : (differentialMatrix (fun z => handleMap (differenceMap F R z)) p).det ≠ 0)
    (hw : w * ⁅F p (i₀, 0), F p (i₀, 1)⁆ = negOne)
    (hFp : halfTrace ⁅F p (i₀, 0), F p (i₀, 1)⁆ < d - 1 ∧
      0 < (firstRow (F p (i₀, 0))).1.im ∧ 0 < (firstRow (F p (i₀, 1))).2.re)
    (hRp : ¬ Commute (R p (i₀, 0)) (R p (i₀, 1)))
    (hκ : ¬ (gauge (conjHandle κ (R p) (i₀, 0)) (conjHandle κ (R p) (i₀, 1)) = 1 ∧
      0 ≤ (firstRow (conjHandle κ (R p) (i₀, 0))).1.im ∧
      0 ≤ (firstRow (conjHandle κ (R p) (i₀, 1))).2.re)) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ ∀ V', IsOpen V' → p ∈ V' → V' ⊆ V →
      ∃ ε > 0, ∀ d' (hd' : 0 < d' ∧ d' ≤ 1), d' < ε →
        let H := fun z =>
          conjHandle (κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)) (R z)
        let η := update (handleMap (differenceMap F R p)) (i₀, 1) 1
        IsCompact (V' ∩ gaugeRegion i₀ d F H ∩ gaugeSystem F H ⁻¹' {η}) ∧
          tupleDegree (gaugeSystem F H) (V' ∩ gaugeRegion i₀ d F H) η = 2 *
            (SignType.sign
              (differentialMatrix (fun z => handleMap (differenceMap F R z)) p).det : ℤ) := by
  have := CharacterVariety.compactSpace_suTwo
  let B := fun z => handleMap (differenceMap F R z)
  have hB : IsSmoothFamily fun _ => B := isSmoothFamily_handleMap.comp (hF.differenceMap hR)
  have hBb : ∀ z, B z (i₀, 1) = ⁅F z (i₀, 0), F z (i₀, 1)⁆ := fun z => by
    simp [B, handleMap, differenceMap, hi₀]
  have hcH : ∀ u x (s : Fin 2), conjHandle u x (i₀, s) = conjugate u x (i₀, s) := fun u x s => by
    simp [conjHandle, conjugate, hi₀]
  rw [hcH, hcH] at hκ
  -- the first handle of the second map, drawn to its value at `p`
  let K : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) :=
    fun t z j => p j * squeeze 1 one_mem_radius t ((p j)⁻¹ * z j)
  have hK : IsSmoothFamily K := fun j => (isSmoothValue_const (p j)).mul
    (((isSmoothValue_const (p j)⁻¹).mul (isSmoothValue_apply j)).squeeze contDiff_const
      contDiff_id fun _ => one_mem_radius)
  let Q : ℝ → SUTwoTuple (Fin g × Fin 2) → SUTwoTuple (Fin g × Fin 2) :=
    fun t z j => if (j.1 : ℕ) = 0 then R (K t z) j else R z j
  have hQ : IsSmoothFamily Q := fun j => by
    by_cases hj : (j.1 : ℕ) = 0
    · simpa [Q, hj] using (hR.comp hK) j
    · simpa [Q, hj] using hR j
  have hQp : ∀ t, Q t p = R p := fun t => by
    have e : K t p = p := funext fun j => by simp [K, squeeze_one]
    funext j
    simp [Q, e]
  have hQ0 : ∀ z, Q 0 z = R z := fun z => funext fun j => by simp [Q, K, squeeze_zero]
  -- the good neighbourhood
  obtain ⟨U₀, hU₀, hpU₀, hinj, hne⟩ := exists_injOn_nhds hB hdet
  have hFc : ∀ n, Continuous fun z => F z n := fun n => (continuous_apply n).comp hF.continuous
  have hgood : ∀ᶠ z in 𝓝 p, z ∈ U₀ ∧
      SignType.sign (differentialMatrix B z).det = SignType.sign (differentialMatrix B p).det ∧
      (halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆ < d - 1 ∧
        0 < (firstRow (F z (i₀, 0))).1.im ∧ 0 < (firstRow (F z (i₀, 1))).2.re) ∧
      (∀ j, 0 < halfTrace ((p j)⁻¹ * z j)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        ¬ (gauge (conjugate κ (Q t z) (i₀, 0)) (conjugate κ (Q t z) (i₀, 1)) = 1 ∧
          0 ≤ (firstRow (conjugate κ (Q t z) (i₀, 0))).1.im ∧
          0 ≤ (firstRow (conjugate κ (Q t z) (i₀, 1))).2.re) ∧
        ¬ Commute (Q t z (i₀, 0)) (Q t z (i₀, 1)) := by
    refine (hU₀.eventually_mem hpU₀).and ((eventually_sign_det_eq hB hdet).and (Eventually.and ?_
      (Eventually.and ?_ ?_)))
    · refine Eventually.and ?_ (Eventually.and ?_ ?_)
      · refine (isOpen_lt (f := fun z => halfTrace ⁅F z (i₀, 0), F z (i₀, 1)⁆)
          (g := fun _ => d - 1) ?_ continuous_const).eventually_mem hFp.1
        simp only [commutatorElement_def]
        exact continuous_halfTrace.comp ((((hFc _).mul (hFc _)).mul (hFc _).inv).mul (hFc _).inv)
      · exact (isOpen_lt continuous_const (Complex.continuous_im.comp
          (continuous_firstRow.comp (hFc _)).fst)).eventually_mem hFp.2.1
      · exact (isOpen_lt continuous_const (Complex.continuous_re.comp
          (continuous_firstRow.comp (hFc _)).snd)).eventually_mem hFp.2.2
    · exact eventually_all.2 fun j => (isOpen_lt continuous_const (continuous_halfTrace.comp
        (continuous_const.mul (continuous_apply j)))).eventually_mem
          (show 0 < halfTrace ((p j)⁻¹ * p j) by simp [halfTrace_one])
    · exact eventually_forall_not_gauge hQ.continuous_uncurry hQp hRp hκ
  obtain ⟨G, hGgood, hGo, hpG⟩ := eventually_nhds_iff.1 hgood
  obtain ⟨C, hC, hpC, hCG⟩ :=
    exists_compact_between isCompact_singleton hGo (singleton_subset_iff.2 hpG)
  refine ⟨interior C, isOpen_interior, hpC rfl, fun V' hV' hpV' hV'C => ?_⟩
  have hGV : ∀ z ∈ V', z ∈ G := fun z hz => hCG (interior_subset (hV'C hz))
  have hV'U₀ : V' ⊆ U₀ := fun z hz => (hGgood z (hGV z hz)).1
  obtain ⟨ε, hε, hball⟩ := exists_forall_update_mem (isOpen_image_of_injOn hB hinj hne hV' hV'U₀)
    (mem_image_of_mem B hpV') (b := (i₀, 1)) (by rwa [hBb])
  refine ⟨ε, hε, fun d' hd' hd'ε => ?_⟩
  intro H η
  let k : SUTwoTuple (Fin g × Fin 2) → SUTwoGroup :=
    fun z => κ * squeeze d' hd' 1 (w * ⁅F z (i₀, 0), F z (i₀, 1)⁆)
  have hk : IsSmoothValue fun _ => k := (isSmoothValue_const κ).mul
    (((isSmoothValue_const w).mul ((hF (i₀, 0)).commutator (hF (i₀, 1)))).squeeze contDiff_const
      contDiff_const fun _ => hd')
  let Ht := fun t z => conjHandle (k z) (Q t z)
  have hH0 : H = Ht 0 := funext fun z => by simp [H, Ht, k, hQ0]
  have hHt : IsSmoothFamily Ht := IsSmoothFamily.conjHandle (κ' := fun _ => k) hk hQ
  have hsys : ∀ t z, gaugeSystem F (Ht t) z = update (B z) (i₀, 1)
      (gauge (conjugate (k z) (Q t z) (i₀, 0)) (conjugate (k z) (Q t z) (i₀, 1))) := fun t z =>
    gaugeSystem_conjHandle_eq_update hi₀ F k fun j hj => by simp [Q, hj]
  have hreg : ∀ t, ∀ z ∈ G, (z ∈ gaugeRegion i₀ d F (Ht t) ↔
      0 < (firstRow (conjugate (k z) (Q t z) (i₀, 0))).1.im ∧
        0 < (firstRow (conjugate (k z) (Q t z) (i₀, 1))).2.re) :=
    fun t z hz => by
      have := (hGgood z hz).2.2.1
      simp [gaugeRegion, Ht, hcH, this]
  -- the solutions on the closed sides are in the open ones
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ C, gaugeSystem F (Ht t) z = η →
      0 ≤ (firstRow (conjugate (k z) (Q t z) (i₀, 0))).1.im →
      0 ≤ (firstRow (conjugate (k z) (Q t z) (i₀, 1))).2.re →
      z ∈ V' ∧ z ∈ gaugeRegion i₀ d F (Ht t) := fun t ht z hz e hn0 hn1 => by
    rw [hsys] at e
    have hg : gauge (conjugate (k z) (Q t z) (i₀, 0)) (conjugate (k z) (Q t z) (i₀, 1)) = 1 := by
      simpa [η] using congrFun e (i₀, 1)
    have hbase : update (B p) (i₀, 1) (B z (i₀, 1)) = B z := funext fun j => by
      rcases eq_or_ne j (i₀, 1) with rfl | hj
      · simp
      · simpa [η, hj] using (congrFun e j).symm
    have hz' := hGgood z (hCG hz)
    refine ⟨?_, (hreg t z (hCG hz)).2 (inGauge_of_nonneg hg hn0 hn1 fun h =>
      (hz'.2.2.2.2 t ht).2 ?_).2⟩
    · have hin : halfTrace (w * B z (i₀, 1)) < ε - 1 := by
        by_contra hle
        refine (hz'.2.2.2.2 t ht).1 ?_
        have hkz : k z = κ := by
          simp only [k]
          rw [← hBb, squeeze_eq_one (by linarith), mul_one]
        exact hkz ▸ ⟨hg, hn0, hn1⟩
      obtain ⟨v, hv, hvz⟩ := hball _ hin
      exact hinj (hV'U₀ hv) hz'.1 (hvz.trans hbase) ▸ hv
    · exact (Commute.conj_iff (k z)).1 (commutatorElement_eq_one_iff_commute.1 h)
  -- the homotopy
  let W : Set (ℝ × SUTwoTuple (Fin g × Fin 2)) :=
    {x | x.2 ∈ V' ∧ x.2 ∈ gaugeRegion i₀ d F (Ht x.1)}
  have hW : IsOpen W :=
    (hV'.preimage continuous_snd).inter (isOpen_gaugeRegion (F := fun _ => F) (H := Ht)
      (hF.continuous.comp continuous_snd) hHt.continuous_uncurry)
  have hKc : ∀ n, Continuous fun x : ℝ × SUTwoTuple (Fin g × Fin 2) =>
      conjugate (k x.2) (Q x.1 x.2) n := fun n =>
    have hkc : Continuous fun x : ℝ × SUTwoTuple (Fin g × Fin 2) => k x.2 :=
      (continuous_of_isSmoothValue hk).comp continuous_snd
    (hkc.mul ((continuous_apply n).comp hQ.continuous_uncurry)).mul hkc.inv
  have hsol : IsCompact {x : ℝ × SUTwoTuple (Fin g × Fin 2) |
      x.1 ∈ Icc (0 : ℝ) 1 ∧ x ∈ W ∧ gaugeSystem F (Ht x.1) x.2 = η} := by
    have hc : IsClosed {x : ℝ × SUTwoTuple (Fin g × Fin 2) |
        0 ≤ (firstRow (conjugate (k x.2) (Q x.1 x.2) (i₀, 0))).1.im ∧
        0 ≤ (firstRow (conjugate (k x.2) (Q x.1 x.2) (i₀, 1))).2.re ∧
        gaugeSystem F (Ht x.1) x.2 = η} :=
      (isClosed_le continuous_const
        (Complex.continuous_im.comp (continuous_firstRow.comp (hKc _)).fst)).inter
        ((isClosed_le continuous_const
          (Complex.continuous_re.comp (continuous_firstRow.comp (hKc _)).snd)).inter
        (isClosed_eq (hF.gaugeSystem hHt).continuous_uncurry continuous_const))
    convert ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hC).inter_right hc using 1
    ext ⟨t, z⟩
    constructor
    · rintro ⟨ht, ⟨hz, hr⟩, e⟩
      have hP := (hreg t z (hGV z hz)).1 hr
      exact ⟨⟨ht, interior_subset (hV'C hz)⟩, hP.1.le, hP.2.le, e⟩
    · rintro ⟨⟨ht, hz⟩, hn0, hn1, e⟩
      exact ⟨ht, hkey t ht z hz e hn0 hn1, e⟩
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1,
      IsCompact (V' ∩ gaugeRegion i₀ d F (Ht t) ∩ gaugeSystem F (Ht t) ⁻¹' {η}) := fun t ht => by
    convert (hsol.inter_right (isClosed_singleton.preimage continuous_fst : IsClosed
      (Prod.fst ⁻¹' {t} : Set (ℝ × SUTwoTuple (Fin g × Fin 2))))).image continuous_snd using 1
    ext z
    refine ⟨fun h => ⟨(t, z), ⟨⟨ht, h⟩, rfl⟩, rfl⟩,
      ?_⟩
    rintro ⟨⟨t', z'⟩, ⟨⟨-, h⟩, rfl : t' = t⟩, rfl⟩
    exact h
  refine ⟨hH0 ▸ hslice 0 (left_mem_Icc.2 zero_le_one), ?_⟩
  rw [hH0]
  refine (tupleDegree_eq_of_homotopy (Φ := fun t => gaugeSystem F (Ht t)) (γ := fun _ => η)
    (𝒲 := W) (hF.gaugeSystem hHt) contDiff_const hW hsol).trans ?_
  -- at time `1` the system is a composite
  have hQ1 : ∀ z ∈ G, ∀ u (s : Fin 2), conjugate u (Q 1 z) (i₀, s) = conjugate u (R p) (i₀, s) :=
    fun z hz u s => by
      have e : K 1 z = p := funext fun j => by
        simp [K, squeeze_eq_one (hd := one_mem_radius)
          (by simpa using ((hGgood z hz).2.2.2.1 j).le)]
      simp [conjugate, Q, hi₀, e]
  let Γ := fun x : SUTwoTuple (Fin g × Fin 2) => update x (i₀, 1)
    (gauge (conjugate (x (i₀, 1)) (R p) (i₀, 0)) (conjugate (x (i₀, 1)) (R p) (i₀, 1)))
  let S := fun x : SUTwoTuple (Fin g × Fin 2) =>
    update x (i₀, 1) (κ * squeeze d' hd' 1 (w * x (i₀, 1)))
  let U := {x : SUTwoTuple (Fin g × Fin 2) |
    0 < (firstRow (conjugate (x (i₀, 1)) (R p) (i₀, 0))).1.im ∧
      0 < (firstRow (conjugate (x (i₀, 1)) (R p) (i₀, 1))).2.re}
  have hSB : ∀ z, S (B z) (i₀, 1) = k z := fun z => by simp [S, k, hBb]
  have hW1 : V' ∩ gaugeRegion i₀ d F (Ht 1) = V' ∩ B ⁻¹' (S ⁻¹' U) :=
    Set.ext fun z => and_congr_right fun hz => by
      rw [hreg 1 z (hGV z hz), hQ1 z (hGV z hz), hQ1 z (hGV z hz), ← hSB]
      rfl
  have heq : EqOn (gaugeSystem F (Ht 1)) (Γ ∘ S ∘ B) (V' ∩ gaugeRegion i₀ d F (Ht 1)) :=
    fun z hz => by
      rw [hsys, hQ1 z (hGV z hz.1), hQ1 z (hGV z hz.1), ← hSB]
      funext j
      rcases eq_or_ne j (i₀, 1) with rfl | hj
      · simp [Γ]
      · simp [Γ, S, hj]
  have hc1 := hslice 1 (right_mem_Icc.2 zero_le_one)
  rw [heq.inter_preimage_eq, hW1] at hc1
  change tupleDegree _ (V' ∩ gaugeRegion i₀ d F (Ht 1)) η = _
  have hW1o : IsOpen (V' ∩ gaugeRegion i₀ d F (Ht 1)) :=
    hW.preimage (Continuous.prodMk_right (1 : ℝ))
  rw [tupleDegree_congr hW1o heq, hW1]
  exact tupleDegree_gauge_conjugate_squeeze_comp hB hV' (hinj.mono hV'U₀)
    (fun e => hdet (sign_eq_zero_iff.1 e)) (fun v hv => (hGgood v (hGV v hv)).2.1) hRp hκ
    (by simp [η]) (fun X hX => by
      rw [show η = update (B p) (i₀, 1) 1 from rfl, update_idem]
      exact hball X (by linarith)) hc1

end Canon.CassonHeegaard

end
