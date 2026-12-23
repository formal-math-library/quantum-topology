/-
The first variation of Givental's action on the smooth curves.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.SmoothGraph
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Translation

/-!
# The first variation on the smooth curves

If `R⁻¹` and `R'⁻¹` agree below `z^k`, then on the smooth curves `R(Tω)` and `R'(T'ω)` agree in
the degrees below `2k`, and in degree `2k` they differ by
`∑_a ω(v₁, …, δv_a, …) ψ_a^k - ω(v, δ1) κ_k`, where `δ` is the difference at `z^k`.

## Main definitions

* `StableMappingClass.Recon.firstVariation f δ k κ`: that class.

## Main results

* `StableMappingClass.Recon.IntersectionFacts.pullback_degreePart_action_congr`: lower degrees.
* `StableMappingClass.Recon.IntersectionFacts.pullback_degreePart_action_sub`: degree `2k`.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- A list product with one factor different from one. -/
theorem prod_ofFn_eq_of_forall_ne {A : Type*} [Monoid A] {m : ℕ} (x : Fin m → A) (a : Fin m)
    (hx : ∀ b, b ≠ a → x b = 1) : (List.ofFn x).prod = x a := by
  classical
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single a _ fun b hb _ => hx b hb,
    List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange a), pow_one]

variable (f : Frame F)

/-- Two values at vectors which differ at one place. -/
theorem tqftValue_update_sub (g : ℕ) {m : ℕ} (v : Fin m → V) (a : Fin m) (x y : V) :
    f.tqftValue g (Function.update v a x) - f.tqftValue g (Function.update v a y) =
      f.tqftValue g (Function.update v a (x - y)) := by
  simp only [Frame.tqftValue, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ z, ∏ b, f.coord (Function.update v a z b) i =
      f.coord z i * ∏ b ∈ univ.erase a, f.coord (v b) i := fun z => by
    rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ a), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun b hb => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)])
  rw [h, h, h, map_sub, Pi.sub_apply]
  ring

/-- **The first variation**: the class `∑_a ω(…, δv_a, …) ψ_a^k - ω(v, δ1) κ`. -/
def firstVariation (δ : Module.End ℂ V) (k : ℕ) {g n : ℕ} (κ : ComplexCohomology (M.space g n))
    (v : Fin n → V) : ComplexCohomology (M.space g n) :=
  ∑ a, f.tqftValue g (Function.update v a (δ (v a))) • M.psiClass a ^ k -
    f.tqftValue g (Fin.snoc v (δ F.unit)) • κ

variable {R R' : RMatrix F.pairing} {Θ Θ' Ω Ω' : M.ClassFamily V} {g n : ℕ}

/-- The odd parts of a translate of the theory of degree zero vanish. -/
theorem IntersectionFacts.degreePart_translation_odd (H : IntersectionFacts M) {T : ℕ → V}
    (hΘ : M.IsTranslation T (fun g n => ⇑(F.degreeZero.omega g n)) Θ) (h : 2 < 2 * g + n)
    (v : Fin n → V) {q : ℕ} (hq : Odd q) : degreePart (M.space g n) q (Θ g n v) = 0 := by
  refine (FurtherNotions.GiventalAction.exists_map_eq_sum hΘ h v (degreePart (M.space g n) q) (N := 0)
    fun m β _ hβ => H.pushforward_unique (isPushforward_degreePart H hβ q) (β' := 0)
      fun y => ?_).elim fun _ hv => hv.2
  have hz : degreePart (M.space g (n + (m : ℕ))) (q + 2 * (m : ℕ))
      (M.translationTerm T (fun g n => ⇑(F.degreeZero.omega g n)) g n m v) = 0 := by
    rw [degreePart_translationTerm]
    refine Finset.sum_eq_zero fun k _ => if_neg fun hk => ?_
    rw [← Finset.sum_mul] at hk
    obtain ⟨r, rfl⟩ := hq
    omega
  rw [hz, zero_mul, zero_mul, map_zero, map_zero]

variable (hΘ : M.IsTranslation (R.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ)
  (hΩ : M.IsRMatrixAction F.pairing_nondegenerate R Θ Ω)
  (hΘ' : M.IsTranslation (R'.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Θ')
  (hΩ' : M.IsRMatrixAction F.pairing_nondegenerate R' Θ' Ω') {k : ℕ}
  (hR : ∀ j < k, R'.invCoeff j = R.invCoeff j)

include hΘ hΩ hΘ' hΩ' hR

/-- **On the smooth curves the parts below the first difference agree.** -/
theorem IntersectionFacts.pullback_degreePart_action_congr (H : IntersectionFacts M)
    (h : 2 < 2 * g + n) (v : Fin n → V) {q : ℕ} (hq : q < 2 * k) :
    ComplexCohomology.pullback (smoothInclusion M g n) (degreePart (M.space g n) q (Ω' g n v)) =
      ComplexCohomology.pullback (smoothInclusion M g n)
        (degreePart (M.space g n) q (Ω g n v)) := by
  rw [← degreePart_pullback, ← degreePart_pullback, H.pullback_action hΩ' h,
    H.pullback_action hΩ h, degreePart_pullback, degreePart_pullback,
    map_sum (degreePart (M.space g n) q), map_sum (degreePart (M.space g n) q)]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _),
    degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _), ← Finset.sum_mul]
  refine ite_congr rfl (fun hc => ?_) fun _ => rfl
  have hx : (fun a => R'.invCoeff (c a) (v a)) = fun a => R.invCoeff (c a) (v a) := by
    funext a
    have := Finset.single_le_sum (f := fun b => (c b : ℕ)) (fun b _ => Nat.zero_le _)
      (Finset.mem_univ a)
    rw [hR _ (by omega)]
  rw [hx]
  obtain ⟨d, hd⟩ | hodd := Nat.even_or_odd (q - (∑ a, (c a : ℕ)) * 2)
  · rw [hd, ← two_mul, degreePart_translation_congr H
      (fun j hj => translationCoeff_of_lt_two R' F.unit hj)
      (fun j hj => translationCoeff_of_lt_two R F.unit hj) hΘ' hΘ (show d < k by omega)
      (fun j hj => ?_) h]
    rcases j with _ | j
    · rfl
    · simp only [RMatrix.translationCoeff, hR j (by omega)]
  · rw [H.degreePart_translation_odd hΘ' h _ hodd, H.degreePart_translation_odd hΘ h _ hodd]

/-- **On the smooth curves the difference at the first degree is the first variation.** -/
theorem IntersectionFacts.pullback_degreePart_action_sub (H : IntersectionFacts M) (f : Frame F)
    (hk : 1 ≤ k) (hdim : k + 2 < 3 * g + n) (h : 2 < 2 * g + n) (v : Fin n → V)
    {κ : ComplexCohomology (M.space g n)}
    (hκ : IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) ^ (k + 1)) κ) :
    ComplexCohomology.pullback (smoothInclusion M g n)
        (degreePart (M.space g n) (2 * k) (Ω' g n v) -
          degreePart (M.space g n) (2 * k) (Ω g n v)) =
      ComplexCohomology.pullback (smoothInclusion M g n)
        (firstVariation f (R'.invCoeff k - R.invCoeff k) k κ v) := by
  classical
  set δ : Module.End ℂ V := R'.invCoeff k - R.invCoeff k with hδ
  let i₀ : Fin (3 * g + n - 2) := ⟨0, by omega⟩
  let iₖ : Fin (3 * g + n - 2) := ⟨k, by omega⟩
  let A : Fin n → Fin n → Fin (3 * g + n - 2) := fun a => Function.update (fun _ => i₀) a iₖ
  let O : Fin n → Fin (3 * g + n - 2) := fun _ => i₀
  let term : ∀ S : RMatrix F.pairing, M.ClassFamily V → (Fin n → Fin (3 * g + n - 2)) →
      ComplexCohomology (M.space g n) := fun S Ψ c =>
    degreePart (M.space g n) (2 * k)
      (Ψ g n (fun a => S.invCoeff (c a) (v a)) * psiProduct M fun a => (c a : ℕ))
  have hT : ∀ (S : RMatrix F.pairing) (j : ℕ), j < 2 → S.translationCoeff F.unit j = 0 :=
    fun S j hj => translationCoeff_of_lt_two S F.unit hj
  have hagree : ∀ j ≤ k, R'.translationCoeff F.unit j = R.translationCoeff F.unit j :=
      fun j hj => by
    rcases j with _ | j
    · rfl
    · simp only [RMatrix.translationCoeff, hR j (by omega)]
  have hterm : ∀ S Ψ c, term S Ψ c = if (∑ a, (c a : ℕ)) ≤ k then
      degreePart (M.space g n) (2 * (k - ∑ a, (c a : ℕ)))
        (Ψ g n (fun a => S.invCoeff (c a) (v a))) * psiProduct M fun a => (c a : ℕ) else 0 := by
    intro S Ψ c
    show degreePart _ _ _ = _
    rw [degreePart_mul_of_isPureDegree (isPureDegree_psiProduct M _), ← Finset.sum_mul]
    by_cases hle : (∑ a, (c a : ℕ)) ≤ k
    · rw [if_pos hle, if_pos (by omega),
        show 2 * k - (∑ a, (c a : ℕ)) * 2 = 2 * (k - ∑ a, (c a : ℕ)) by omega]
    · rw [if_neg hle, if_neg (by omega)]
  have hA : ∀ a, term R' Θ' (A a) - term R Θ (A a) =
      f.tqftValue g (Function.update v a (δ (v a))) • M.psiClass a ^ k := fun a => by
    have hsum : ∑ b, (A a b : ℕ) = k := by
      rw [Fintype.sum_eq_single a fun b hb => by simp [A, hb, i₀]]
      simp [A, iₖ]
    have hval : ∀ (S : RMatrix F.pairing) (Ψ : M.ClassFamily V),
        M.IsTranslation (S.translationCoeff F.unit) (fun g n => ⇑(F.degreeZero.omega g n)) Ψ →
        term S Ψ (A a) =
          f.tqftValue g (Function.update v a (S.invCoeff k (v a))) • M.psiClass a ^ k := by
      intro S Ψ hΨ
      rw [hterm, hsum, if_pos le_rfl, Nat.sub_self, Nat.mul_zero,
        degreePart_translation_zero H f (hT S) hΨ h, smul_mul_assoc, one_mul]
      congr 1
      · refine congrArg _ (funext fun b => ?_)
        rcases eq_or_ne b a with rfl | hb
        · simp [A, iₖ]
        · simp [A, hb, i₀, invCoeff_zero]
      · rw [psiProduct, prod_ofFn_eq_of_forall_ne _ a fun b hb => by simp [A, hb, i₀]]
        simp [A, iₖ]
    rw [hval R' Θ' hΘ', hval R Θ hΘ, ← sub_smul, tqftValue_update_sub]
    rfl
  have hO : term R' Θ' O - term R Θ O = -(f.tqftValue g (Fin.snoc v (δ F.unit)) • κ) := by
    have hu : ∀ S : RMatrix F.pairing, (fun a => S.invCoeff (O a) (v a)) = v := fun S =>
      funext fun a => by simp [O, i₀, invCoeff_zero]
    have hs : ∑ a, (O a : ℕ) = 0 := Finset.sum_eq_zero fun a _ => rfl
    have hp : (psiProduct M (g := g) fun a => (O a : ℕ)) = 1 := by
      rw [psiProduct]
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hy
      exact pow_zero _
    rw [hterm, hterm, hu, hu, hp, hs, if_pos (Nat.zero_le k), if_pos (Nat.zero_le k), mul_one,
      mul_one, Nat.sub_zero,
      degreePart_translation_sub H f (hT R') (hT R) hΘ' hΘ hk hagree h hdim v hκ, ← neg_smul]
    congr 1
    have e : R'.translationCoeff F.unit (k + 1) - R.translationCoeff F.unit (k + 1) =
        -δ F.unit := by
      simp [RMatrix.translationCoeff, δ, (show k ≠ 0 by omega)]
      abel
    rw [e]
    simp [Frame.tqftValue, Fin.prod_univ_castSucc]
  have hsame : ∀ c, c ≠ O → (∀ a, c ≠ A a) → term R' Θ' c = term R Θ c := fun c hcO hcA => by
    rw [hterm, hterm]
    refine ite_congr rfl (fun hle => ?_) fun _ => rfl
    have hpos : 0 < ∑ a, (c a : ℕ) := Nat.pos_of_ne_zero fun h0 => hcO (funext fun a =>
      Fin.ext (by simpa [O, i₀] using (Finset.sum_eq_zero_iff.1 h0) a (Finset.mem_univ a)))
    have hlt : ∀ a, (c a : ℕ) < k := fun a => by
      have h1 := Finset.add_sum_erase univ (fun b => (c b : ℕ)) (Finset.mem_univ a)
      refine lt_of_le_of_ne (by omega) fun he => hcA a (funext fun b => ?_)
      rcases eq_or_ne b a with rfl | hb
      · exact Fin.ext (by simp [A, iₖ, he])
      · have h2 : ∑ b ∈ univ.erase a, (c b : ℕ) = 0 := by omega
        exact Fin.ext (by simpa [A, hb, i₀] using
          (Finset.sum_eq_zero_iff.1 h2) b (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩))
    have hx : (fun a => R'.invCoeff (c a) (v a)) = fun a => R.invCoeff (c a) (v a) :=
      funext fun a => by rw [hR _ (hlt a)]
    rw [hx, degreePart_translation_congr H (hT R') (hT R) hΘ' hΘ
      (show k - (∑ a, (c a : ℕ)) < k by omega) hagree h _]
  have hAinj : Function.Injective A := fun a b hab => by
    by_contra hne
    simpa [A, iₖ, i₀, hne, (show k ≠ 0 by omega)] using congrArg Fin.val (congrFun hab a)
  have hAO : O ∉ univ.image A := fun hm => by
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hm
    simpa [A, O, iₖ, i₀, (show k ≠ 0 by omega)] using congrArg Fin.val (congrFun ha a)
  rw [map_sub, ← degreePart_pullback, ← degreePart_pullback, H.pullback_action hΩ' h,
    H.pullback_action hΩ h, degreePart_pullback, degreePart_pullback, ← map_sub, map_sum,
    map_sum, ← Finset.sum_sub_distrib]
  refine congrArg _ ?_
  show ∑ c, (term R' Θ' c - term R Θ c) = _
  rw [← Finset.sum_subset (Finset.subset_univ (insert O (univ.image A))) (fun c _ hc => ?_),
    Finset.sum_insert hAO, Finset.sum_image fun a _ b _ hab => hAinj hab, hO,
    Finset.sum_congr rfl fun a _ => hA a, firstVariation, neg_add_eq_sub]
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at hc
  exact sub_eq_zero.2 (hsame c hc.1 fun a ha => hc.2 a ha.symm)

end StableMappingClass.Recon
