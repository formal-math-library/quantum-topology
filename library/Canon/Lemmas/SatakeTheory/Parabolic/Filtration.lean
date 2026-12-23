import Canon.Lemmas.Hopf.PointTranslation
import Canon.Lemmas.SatakeTheory.Parabolic.Unipotent

/-!
# The filtration of the attractor by the order of contact with the unit

For a one-parameter group `l` of automorphisms of an affine group the points `g` whose orbit
`t ↦ l(t) • g` agrees with the unit up to order `n` form a closed normal subgroup `U n` of the
attractor `P`.  So `U 0 = P` and `U 1` consists of the points with limit `1`.

## Main results

* `SatakeTheory.Parabolic.levelIdeal`: the ideal of `U n`.
* `SatakeTheory.Parabolic.conj_levelIdeal`: `U n` is normal in the attractor.
* `SatakeTheory.Parabolic.exists_levelIdeal_eq`: `U n` is trivial for large `n`.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv
open scoped TensorProduct

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  (T : CharacterAction k H X) (l : X →+ ℤ) {R : Type u} [CommRing R] [Algebra k R]

/-- The action commutes with inverses. -/
theorem act_inv (t : Multiplicative X →* R) (g : Points k H R) : T.act t g⁻¹ = (T.act t g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← T.act_mul, inv_mul_cancel, act_unit]

/-- The antipode keeps the degree. -/
theorem antipode_mem_grading {x : X} {a : H} (ha : a ∈ T.grading x) :
    antipode k a ∈ T.grading x := by
  rw [T.mem_grading]
  have h := T.pointHom_act_apply (AddMonoidAlgebra.of H X)
    (CharacterAction.genericPoint (k := k) (H := H))⁻¹ a
  rw [act_inv, pointHom_inv, T.mem_grading.1 ha, AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp), pointHom_inv] at h
  refine h.trans ?_
  change AddMonoidAlgebra.single (0 : X) (antipode k a) * AddMonoidAlgebra.single x (1 : H) = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- Conjugation keeps the degree. -/
theorem conjugationCoaction_mem {x : X} {a : H} (ha : a ∈ T.grading x) :
    conjugationCoaction k H a ∈ tensorSpan T.grading x := by
  classical
  let F : H →ₐ[k] H ⊗[k] H := (toConv (Algebra.TensorProduct.includeLeft (R := k) (S := k)
      (A := H) (B := H)) * toConv ((Algebra.TensorProduct.includeRight (R := k) (A := H)
        (B := H)).comp (antipodeAlgHom k H))).ofConv
  have hF : ∀ c, F c = _ := fun c => AlgHom.convMul_apply _ _ c
  have h2 : ∀ y, ∀ c ∈ T.grading y, F c ∈ tensorSpan T.grading y := by
    intro y c hc
    rw [hF]
    have hm := T.comul_mem y hc
    generalize Coalgebra.comul (R := k) c = z at hm
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, w, hvw, d, hd, e, he, rfl⟩ := hz
      rw [Algebra.TensorProduct.lift_tmul]
      change (d ⊗ₜ[k] (1 : H)) * ((1 : H) ⊗ₜ[k] antipode k e) ∈ _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact Submodule.subset_span ⟨v, w, hvw, d, hd, _, antipode_mem_grading T he, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
    | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz
  rw [conjugationCoaction, AlgHom.convMul_apply]
  have hm := T.comul_mem x ha
  generalize Coalgebra.comul (R := k) a = z at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, w, hvw, d, hd, e, he, rfl⟩ := hz
    rw [Algebra.TensorProduct.lift_tmul]
    have h := h2 w e he
    change ((1 : H) ⊗ₜ[k] d) * F e ∈ _
    generalize F e = z at h
    induction h using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v', w', hvw', d', hd', e', he', rfl⟩ := hz
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact Submodule.subset_span ⟨v', v + w', by rw [← hvw, ← hvw']; abel, d', hd', _,
        SetLike.GradedMul.mul_mem hd he', rfl⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add z z' _ _ hz hz' => rw [mul_add]; exact add_mem hz hz'
    | smul c z _ hz => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hz
  | zero => rw [map_zero]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [map_add]; exact add_mem hz hz'
  | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ _ hz

/-- Conjugation of points, through the conjugation coaction. -/
theorem pointHom_conj (p u : Points k H R) (a : H) :
    pointHom (p * u * p⁻¹) a = Algebra.TensorProduct.lift (pointHom u) (pointHom p)
      (fun _ _ => Commute.all _ _) (conjugationCoaction k H a) := by
  let E : H ⊗[k] H →ₐ[k] R :=
    Algebra.TensorProduct.lift (pointHom u) (pointHom p) fun _ _ => Commute.all _ _
  have hL : E.comp Algebra.TensorProduct.includeLeft = pointHom u :=
    AlgHom.ext fun b => by simp [E]
  have hR : E.comp Algebra.TensorProduct.includeRight = pointHom p :=
    AlgHom.ext fun b => by simp [E]
  have hinv : toConv ((pointHom p).comp (antipodeAlgHom k H)) = (p⁻¹).val :=
    WithConv.ext (AlgHom.ext fun b => (pointHom_inv p b).symm)
  have key : E.comp (conjugationCoaction k H) = pointHom (p * u * p⁻¹) := by
    rw [conjugationCoaction, AlgHom.comp_convMul_distrib, AlgHom.comp_convMul_distrib, hR, hL,
      ← AlgHom.comp_assoc, hR, hinv]
    simp [mul_assoc, pointHom]
  exact (DFunLike.congr_fun key a).symm

/-- The ideal of the points whose orbit under `l` agrees with the unit up to the order `n`: it is
spanned by the differences of the functions of degree less than `n` and their values at the
unit. -/
def levelIdeal (n : ℕ) : Ideal H :=
  Ideal.span {b | ∃ x, l x < n ∧ ∃ a ∈ T.grading x,
    b = a - algebraMap k H (Coalgebra.counit (R := k) a)}

/-- The points of level `n` take the same values as the unit on the functions of degree less than
`n`. -/
theorem forall_levelIdeal_iff (n : ℕ) (g : Points k H R) :
    (∀ a ∈ levelIdeal T l n, pointHom g a = 0) ↔
      ∀ x, l x < n → ∀ a ∈ T.grading x, pointHom g a = pointHom (1 : Points k H R) a := by
  refine ⟨fun h x hx a ha => ?_, fun h => ?_⟩
  · have h0 := h _ (Ideal.subset_span ⟨x, hx, a, ha, rfl⟩)
    rwa [map_sub, AlgHom.commutes, sub_eq_zero, ← pointHom_one] at h0
  · change levelIdeal T l n ≤ RingHom.ker (pointHom g)
    refine Ideal.span_le.2 ?_
    rintro _ ⟨x, hx, a, ha, rfl⟩
    change pointHom g _ = 0
    rw [map_sub, AlgHom.commutes, sub_eq_zero, ← pointHom_one]
    exact h x hx a ha

/-- The higher levels are smaller. -/
theorem levelIdeal_mono : Monotone (levelIdeal T l) := fun m n h =>
  Ideal.span_mono fun _ ⟨x, hx, hb⟩ => ⟨x, hx.trans_le (by exact_mod_cast h), hb⟩

/-- Level `0` is the attractor. -/
theorem levelIdeal_zero : levelIdeal T l 0 = attractorIdeal T l := by
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_mono ?_)
  · rintro _ ⟨x, hx, a, ha, rfl⟩
    have hx : l x < 0 := hx
    rw [counit_eq_zero_of_mem T ha (by rintro rfl; simp at hx), map_zero, sub_zero]
    exact Ideal.subset_span ⟨x, hx, ha⟩
  · rintro a ⟨x, hx, ha⟩
    exact ⟨x, hx, a, ha, by
      rw [counit_eq_zero_of_mem T ha (by rintro rfl; simp at hx), map_zero, sub_zero]⟩

/-- Level `1` consists of the points of the attractor with the limit `1`. -/
theorem levelIdeal_one : levelIdeal T l 1 = unipotentIdeal T l := by
  refine le_antisymm (Ideal.span_le.2 ?_) (sup_le ?_ (Ideal.span_mono ?_))
  · rintro _ ⟨x, hx, a, ha, rfl⟩
    have hx : l x < 0 + 1 := by simpa using hx
    rcases (Int.lt_add_one_iff.1 hx).lt_or_eq with hx | hx
    · rw [counit_eq_zero_of_mem T ha (by rintro rfl; simp at hx), map_zero, sub_zero]
      exact attractorIdeal_le_unipotentIdeal T l (Ideal.subset_span ⟨x, hx, ha⟩)
    · exact sub_algebraMap_counit_mem T l ha hx
  · rw [← levelIdeal_zero]
    exact levelIdeal_mono T l zero_le_one
  · rintro a ⟨x, hx, ha, h0⟩
    exact ⟨x, by rw [hx]; norm_num, a, ha, by rw [h0, map_zero, sub_zero]⟩

/-- The points of level `n` lie in the attractor. -/
theorem attractorIdeal_le_levelIdeal (n : ℕ) : attractorIdeal T l ≤ levelIdeal T l n :=
  levelIdeal_zero T l ▸ levelIdeal_mono T l n.zero_le

/-- A function of negative degree vanishes at the points of level `n`. -/
theorem pointHom_eq_zero_of_neg {g : Points k H R} (hg : ∀ a ∈ attractorIdeal T l, pointHom g a = 0)
    {x : X} (hx : l x < 0) {a : H} (ha : a ∈ T.grading x) : pointHom g a = 0 :=
  hg a (Ideal.subset_span ⟨x, hx, ha⟩)

/-- The points of level `n` form a closed subgroup. -/
instance isHopfIdeal_levelIdeal (n : ℕ) : (levelIdeal T l n).IsHopfIdeal k := by
  classical
  refine isHopfIdeal_of_points _ (fun a ha => ?_) (fun S _ _ g g' hg hg' => ?_)
    fun S _ _ g hg => ?_
  · have h : levelIdeal T l n ≤ RingHom.ker (Bialgebra.counitAlgHom k H) :=
      Ideal.span_le.2 (by
        rintro _ ⟨x, hx, b, hb, rfl⟩
        change Coalgebra.counit (R := k) _ = 0
        simp)
    exact h ha
  · have h0 := fun a ha => hg a (attractorIdeal_le_levelIdeal T l n ha)
    have h0' := fun a ha => hg' a (attractorIdeal_le_levelIdeal T l n ha)
    rw [forall_levelIdeal_iff] at hg hg' ⊢
    intro x hx a ha
    conv_rhs => rw [← mul_one (1 : Points k H S)]
    rw [pointHom_mul, pointHom_mul]
    have hm := T.comul_mem x ha
    generalize Coalgebra.comul (R := k) a = z at hm
    have h1 : ∀ b ∈ attractorIdeal T l, pointHom (1 : Points k H S) b = 0 := fun b hb => by
      rw [pointHom_one, (isHopfIdeal_attractorIdeal T l).counit_eq_zero hb, map_zero]
    induction hm using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, w, hyw, b, hb, c, hc, rfl⟩ := hz
      have hl : l y + l w < n := by rwa [← map_add, hyw]
      rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      rcases lt_or_ge (l y) 0 with hy | hy
      · rw [pointHom_eq_zero_of_neg T l h0 hy hb, pointHom_eq_zero_of_neg T l h1 hy hb]
        simp
      rcases lt_or_ge (l w) 0 with hw | hw
      · rw [pointHom_eq_zero_of_neg T l h0' hw hc, pointHom_eq_zero_of_neg T l h1 hw hc]
        simp
      rw [hg y (by omega) b hb, hg' w (by omega) c hc]
    | zero => simp
    | add z z' _ _ hz hz' => rw [map_add, map_add, hz, hz']
    | smul c z _ hz => rw [map_smul, map_smul, hz]
  · rw [forall_levelIdeal_iff] at hg ⊢
    intro x hx a ha
    rw [pointHom_inv, hg x hx _ (antipode_mem_grading T ha), pointHom_one, pointHom_one,
      HopfAlgebra.counit_antipode]

/-- Each level is normal in the attractor. -/
theorem conj_levelIdeal (n : ℕ) {p u : Points k H R}
    (hp : ∀ a ∈ attractorIdeal T l, pointHom p a = 0)
    (hu : ∀ a ∈ levelIdeal T l n, pointHom u a = 0) :
    ∀ a ∈ levelIdeal T l n, pointHom (p * u * p⁻¹) a = 0 := by
  classical
  rw [forall_levelIdeal_iff] at hu ⊢
  intro x hx a ha
  have h1 : (1 : Points k H R) = p * 1 * p⁻¹ := by rw [mul_one, mul_inv_cancel]
  rw [h1, pointHom_conj, pointHom_conj]
  have hm := conjugationCoaction_mem T ha
  generalize conjugationCoaction k H a = z at hm
  induction hm using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, hyw, b, hb, c, hc, rfl⟩ := hz
    have hl : l y + l w < n := by rwa [← map_add, hyw]
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
    rcases lt_or_ge (l w) 0 with hw | hw
    · rw [pointHom_eq_zero_of_neg T l hp hw hc, mul_zero, mul_zero]
    · rw [hu y (by omega) b hb]
  | zero => simp
  | add z z' _ _ hz hz' => rw [map_add, map_add, hz, hz']
  | smul c z _ hz => rw [map_smul, map_smul, hz]

/-- The subgroups of high level are trivial. -/
theorem exists_levelIdeal_eq [Algebra.FiniteType k H] :
    ∃ N, ∀ n ≥ N, levelIdeal T l n = RingHom.ker (Bialgebra.counitAlgHom k H) := by
  classical
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k H›.out
  refine ⟨(s.biUnion fun a => (T.coaction a).coeff.support).sup fun x => (l x).toNat + 1,
    fun n hn => le_antisymm (fun a ha => (isHopfIdeal_levelIdeal T l n).counit_eq_zero ha) ?_⟩
  have h : AlgHom.equalizer (Ideal.Quotient.mkₐ k (levelIdeal T l n))
      ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H)) = ⊤ := by
    refine top_le_iff.1 (hs ▸ Algebra.adjoin_le fun a ha => ?_)
    change Ideal.Quotient.mk (levelIdeal T l n) a =
      Ideal.Quotient.mk (levelIdeal T l n) (algebraMap k H (Coalgebra.counit (R := k) a))
    rw [← T.sum_coaction a]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun x hx => Ideal.Quotient.eq.2 (Ideal.subset_span
      ⟨x, ?_, _, T.coeff_coaction_mem a x, rfl⟩)
    have := (Finset.le_sup (f := fun x => (l x).toNat + 1)
      (Finset.mem_biUnion.2 ⟨a, ha, hx⟩)).trans hn
    omega
  intro a ha
  have h' : a ∈ AlgHom.equalizer (Ideal.Quotient.mkₐ k (levelIdeal T l n))
      ((Algebra.ofId k _).comp (Bialgebra.counitAlgHom k H)) := h ▸ Algebra.mem_top
  refine Ideal.Quotient.eq_zero_iff_mem.1 (h'.trans ?_)
  rw [AlgHom.comp_apply, show Bialgebra.counitAlgHom k H a = 0 from ha, map_zero]

end SatakeTheory.Parabolic
