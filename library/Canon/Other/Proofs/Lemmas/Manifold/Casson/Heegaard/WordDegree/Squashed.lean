import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Ambient
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Count
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Family

/-!
# The preimages of `-1` after squashing the letters

With the occurrences felt at separate places, a tuple sent to `(-1, …, -1)` singles out in each
list one occurrence, in different variables, and is determined by this choice; the differential
there is the signed matrix of the choice.

## Main results

* `Canon.CassonHeegaard.isNegOnePreimage_iff`
* `Canon.CassonHeegaard.sign_det_fderiv_choicePoint`
-/

noncomputable section

open Quaternion Filter Topology
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

variable {ι : Type*} {δ : ℝ} {L : ι → List (ι × Bool)} {θ : ∀ i, Fin (L i).length → ℝ}

/-- The variable of an occurrence. -/
def letterVar (L : ι → List (ι × Bool)) (i : ι) (k : Fin (L i).length) : ι := (L i)[k].1

/-- The exponent of an occurrence. -/
def letterSign (L : ι → List (ι × Bool)) (i : ι) (k : Fin (L i).length) : ℤ :=
  bif (L i)[k].2 then 1 else -1

theorem letterSign_mul_self (i : ι) (k : Fin (L i).length) :
    letterSign L i k * letterSign L i k = 1 := by
  rw [letterSign]; cases (L i)[k].2 <;> rfl

/-- No unit quaternion feels two occurrences. -/
def IsSeparated (δ : ℝ) (θ : ∀ i, Fin (L i).length → ℝ) : Prop :=
  ∀ (a b : Σ i, Fin (L i).length) (z : ℍ[ℝ]), ‖z‖ = 1 →
    IsFeltAt δ (θ a.1 a.2) z → IsFeltAt δ (θ b.1 b.2) z → a = b

/-- The point of a choice of one occurrence in each list. -/
def choicePoint (θ : ∀ i, Fin (L i).length → ℝ) (c : ∀ i, Fin (L i).length) : ι → ℍ[ℝ] :=
  Function.extend (fun i => letterVar L i (c i)) (fun i => -rotation (θ i (c i))) 1

theorem choicePoint_letterVar {c : ∀ i, Fin (L i).length}
    (hc : Function.Injective fun i => letterVar L i (c i)) (i : ι) :
    choicePoint θ c (letterVar L i (c i)) = -rotation (θ i (c i)) :=
  hc.extend_apply _ _ i

theorem norm_choicePoint {c : ∀ i, Fin (L i).length}
    (hc : Function.Injective fun i => letterVar L i (c i)) (j : ι) :
    ‖choicePoint θ c j‖ = 1 := by
  by_cases hj : ∃ i, letterVar L i (c i) = j
  · obtain ⟨i, rfl⟩ := hj
    rw [choicePoint_letterVar hc, norm_neg, norm_rotation]
  · rw [choicePoint, Function.extend_apply' _ _ _ hj, Pi.one_apply, norm_one]

theorem rotation_neg_mul_neg (θ : ℝ) : rotation (-θ) * -rotation θ = -1 := by
  rw [mul_neg]
  congr 1
  simpa using rotation_neg_mul_cancel (-θ)

theorem isFeltAt_neg_rotation (hδ : 0 < δ) (θ : ℝ) : IsFeltAt δ θ (-rotation θ) := by
  rw [IsFeltAt, rotation_neg_mul_neg, unitize_of_norm_eq_one (by simp)]
  simpa using hδ

variable [Fintype ι]

/-- If each chosen occurrence is felt, the others are not. -/
theorem letterFamily_one_of_felt (hδ : 0 < δ) (hsep : IsSeparated δ θ) {x : ι → ℍ[ℝ]}
    (hx : ∀ j, ‖x j‖ = 1) {c : ∀ i, Fin (L i).length}
    (hc : Function.Injective fun i => letterVar L i (c i))
    (hfelt : ∀ i, IsFeltAt δ (θ i (c i)) (x (letterVar L i (c i)))) (i : ι) :
    letterFamily δ L θ 1 x i =
      letterPow (L i)[c i].2 (squashedLetter δ (θ i (c i)) 1 (x (letterVar L i (c i)))) := by
  refine letterFamily_one_of_inactive hδ x i (c i) fun k hk hf => hk ?_
  obtain ⟨i', hi'⟩ := (Finite.injective_iff_bijective.1 hc).2 (letterVar L i k)
  have e := hsep ⟨i, k⟩ ⟨i', c i'⟩ _ (hx (letterVar L i k)) hf
    (by simpa only [hi'] using hfelt i')
  have e1 : i = i' := congrArg Sigma.fst e
  subst e1
  exact eq_of_heq (Sigma.mk.inj e).2

theorem squashedLetter_one_neg_rotation (hδ : 0 < δ) (θ : ℝ) :
    squashedLetter δ θ 1 (-rotation θ) = -1 := by
  rw [squashedLetter, one_mul, rotation_neg_mul_neg,
    squash_one_eq_self hδ (by simp) (by simp; linarith)]

theorem letterPow_neg_one (b : Bool) : letterPow b (-1) = -1 := by cases b <;> simp [letterPow]

theorem letterFamily_choicePoint (hδ : 0 < δ) (hsep : IsSeparated δ θ)
    {c : ∀ i, Fin (L i).length} (hc : Function.Injective fun i => letterVar L i (c i)) :
    letterFamily δ L θ 1 (choicePoint θ c) = -1 := funext fun i => by
  rw [letterFamily_one_of_felt hδ hsep (norm_choicePoint hc) hc
    (fun i => by rw [choicePoint_letterVar hc]; exact isFeltAt_neg_rotation hδ _),
    choicePoint_letterVar hc, squashedLetter_one_neg_rotation hδ, letterPow_neg_one]
  rfl

/-- The tuples of unit quaternions sent to `(-1, …, -1)` are the points of the choices. -/
theorem isNegOnePreimage_iff (hδ : 0 < δ) (hsep : IsSeparated δ θ) (x : ι → ℍ[ℝ]) :
    ((∀ j, ‖x j‖ = 1) ∧ letterFamily δ L θ 1 x = -1) ↔
      ∃ c, (Function.Injective fun i => letterVar L i (c i)) ∧ choicePoint θ c = x := by
  refine ⟨fun ⟨hx, h⟩ => ?_, ?_⟩
  · have hex : ∀ i, ∃ k, IsFeltAt δ (θ i k) (x (letterVar L i k)) := fun i => by
      by_contra! hno
      have h1 : letterFamily δ L θ 1 x i = 1 := List.prod_eq_one fun a ha => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
        rw [show (L i)[k].1 = letterVar L i k from rfl,
          squashedLetter_one_of_not_isFeltAt hδ (hno k), letterPow_one]
      have h2 := congrArg QuaternionAlgebra.re (h1.symm.trans (congrFun h i))
      norm_num at h2
    choose c hc using hex
    have hinj : Function.Injective fun i => letterVar L i (c i) := fun a b hab =>
      congrArg Sigma.fst
        (hsep ⟨a, c a⟩ ⟨b, c b⟩ _ (hx _) (hc a) (by simpa only [hab] using hc b))
    refine ⟨c, hinj, funext fun j => ?_⟩
    obtain ⟨i, rfl⟩ := (Finite.injective_iff_bijective.1 hinj).2 j
    have e := congrFun h i
    rw [letterFamily_one_of_felt hδ hsep hx hinj hc, Pi.neg_apply, Pi.one_apply] at e
    have e' : squashedLetter δ (θ i (c i)) 1 (x (letterVar L i (c i))) = -1 := by
      generalize (L i)[c i].2 = b at e
      cases b
      · simpa [letterPow] using congrArg star e
      · simpa [letterPow] using e
    rw [squashedLetter, one_mul] at e'
    have e'' := squash_one_eq_neg_one hδ (by rw [norm_mul, norm_rotation, hx, one_mul]) e'
    rw [choicePoint_letterVar hinj]
    calc -rotation (θ i (c i)) = rotation (θ i (c i)) * -1 := by rw [mul_neg, mul_one]
      _ = _ := by rw [← e'', ← mul_assoc, rotation_neg_mul_cancel, one_mul]
  · rintro ⟨c, hc, rfl⟩
    exact ⟨norm_choicePoint hc, letterFamily_choicePoint hδ hsep hc⟩

theorem choicePoint_injOn (hsep : IsSeparated δ θ) (hδ : 0 < δ) :
    Set.InjOn (choicePoint θ) {c | Function.Injective fun i => letterVar L i (c i)} := by
  intro c hc c' hc' h
  funext i
  obtain ⟨i', hi'⟩ := (Finite.injective_iff_bijective.1 hc').2 (letterVar L i (c i))
  have hf : ∀ (c : ∀ i, Fin (L i).length), (Function.Injective fun i => letterVar L i (c i)) →
      ∀ i, IsFeltAt δ (θ i (c i)) (choicePoint θ c (letterVar L i (c i))) := fun c hc i => by
    rw [choicePoint_letterVar hc]; exact isFeltAt_neg_rotation hδ _
  have e := hsep ⟨i, c i⟩ ⟨i', c' i'⟩ _ (norm_choicePoint hc _) (hf c hc i)
    (by simpa only [h, hi'] using hf c' hc' i')
  have e1 : i = i' := congrArg Sigma.fst e
  subst e1
  exact eq_of_heq (Sigma.mk.inj e).2

variable [DecidableEq ι]

/-- The curve of an occurrence through its point is `-(cos s + sin s e)` for small `s`. -/
theorem eventually_squashedLetter_unitCurve (hδ : 0 < δ) (θ : ℝ) (l : Fin 3) :
    ∀ᶠ s in 𝓝 0, IsFeltAt δ θ (unitCurve (-rotation θ) l s) ∧
      squashedLetter δ θ 1 (unitCurve (-rotation θ) l s) = unitCurve (-1) l s := by
  have hcos : ∀ᶠ s in 𝓝 (0 : ℝ), 1 - δ / 2 < Real.cos s :=
    Real.continuous_cos.continuousAt.eventually (lt_mem_nhds (by simp; linarith))
  refine hcos.mono fun s hs => ?_
  have e : rotation (-θ) * unitCurve (-rotation θ) l s = unitCurve (-1) l s := by
    rw [unitCurve, ← mul_assoc, rotation_neg_mul_neg]; rfl
  have hn : ‖unitCurve (-1 : ℍ[ℝ]) l s‖ = 1 := norm_unitCurve (by simp) l s
  have hre : (unitCurve (-1 : ℍ[ℝ]) l s).re = -Real.cos s := by simp [unitCurve]
  refine ⟨?_, ?_⟩
  · rw [IsFeltAt, e, unitize_of_norm_eq_one hn, hre]; linarith
  · rw [squashedLetter, one_mul, e, squash_one_eq_self hδ hn (by rw [hre]; linarith)]

theorem hasDerivAt_letterPow_unitCurve (b : Bool) (l : Fin 3) :
    HasDerivAt (fun s => letterPow b (unitCurve (-1) l s))
      (-1 * imQuaternion (Pi.single l (bif b then 1 else -1))) 0 := by
  cases b
  · have h := (hasDerivAt_unitCurve (-1) l).scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      (by simp)
    have e : (fun s => letterPow false (unitCurve (-1) l s)) =
        (unitCurve (-1 : ℍ[ℝ]) l) ∘ fun s : ℝ => -s := funext fun s => by
      ext <;> simp [letterPow, unitCurve]
    rw [e]
    simpa [← map_neg, ← Pi.single_neg] using h
  · simpa [letterPow] using hasDerivAt_unitCurve (-1) l

/-- The sign at the point of a choice is the signed determinant of the choice. -/
theorem sign_det_fderiv_choicePoint (hδ : 0 < δ) (hsep : IsSeparated δ θ)
    {c : ∀ i, Fin (L i).length} (hc : Function.Injective fun i => letterVar L i (c i))
    (b : ι → ℍ[ℝ]) :
    (SignType.sign (fderiv ℝ (coneMap (letterFamily δ L θ 1) b) (choicePoint θ c)).det : ℤ) =
      (choiceMatrix (letterVar L) (letterSign L) c).det := by
  set x := choicePoint θ c with hxdef
  set A := choiceMatrix (letterVar L) (letterSign L) c with hA
  have hx : ∀ j, ‖x j‖ = 1 := norm_choicePoint hc
  have hne : ∀ j, x j ≠ 0 := fun j e => by simpa [e] using hx j
  rw [sign_det_fderiv_coneMap hx (norm_letterFamily hδ 1 hne)
    (((contDiffAt_letterFamily hδ (p := ((1 : ℝ), x)) hne).comp x
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    (fun j r hr => letterFamily_update_smul 1 x j hr)
    (Matrix.of fun p q => if p.2 = q.2 then (A p.1 q.1 : ℝ) else 0) fun j l i => ?_]
  · have hsq : A.det * A.det = 1 := det_choiceMatrix_sq _ _ letterSign_mul_self hc
    rw [sign_det_kronecker_one]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with h | h <;> rw [h] <;> rfl
  rw [show letterFamily δ L θ 1 x i = -1 from congrFun (letterFamily_choicePoint hδ hsep hc) i]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i', IsFeltAt δ (θ i' (c i'))
      (Function.update x j (unitCurve (x j) l s) (letterVar L i' (c i'))) := by
    refine eventually_all.2 fun i' => ?_
    rcases eq_or_ne (letterVar L i' (c i')) j with rfl | h
    · rw [hxdef, choicePoint_letterVar hc]
      simp only [Function.update_self]
      exact (eventually_squashedLetter_unitCurve hδ _ l).mono fun s hs => hs.1
    · simp only [Function.update_of_ne h, hxdef, choicePoint_letterVar hc]
      exact Eventually.of_forall fun _ => isFeltAt_neg_rotation hδ _
  have hval : ∀ᶠ s in 𝓝 (0 : ℝ),
      letterFamily δ L θ 1 (Function.update x j (unitCurve (x j) l s)) i =
        letterPow (L i)[c i].2 (squashedLetter δ (θ i (c i)) 1
          (Function.update x j (unitCurve (x j) l s) (letterVar L i (c i)))) :=
    hev.mono fun s hs => letterFamily_one_of_felt hδ hsep (fun j' => by
      rcases eq_or_ne j' j with rfl | h
      · simpa using norm_unitCurve (hx j') l s
      · simpa [h] using hx j') hc hs i
  rcases eq_or_ne (letterVar L i (c i)) j with rfl | h
  · have e : (fun m => (Matrix.of fun p q : ι × Fin 3 => if p.2 = q.2 then (A p.1 q.1 : ℝ) else 0)
        (i, m) (letterVar L i (c i), l)) = Pi.single l (bif (L i)[c i].2 then 1 else -1) := by
      funext m
      rcases eq_or_ne m l with rfl | hm
      · simp only [Matrix.of_apply, if_true, Pi.single_eq_same, hA, choiceMatrix, Pi.smul_apply,
          smul_eq_mul, mul_one, letterSign]
        cases (L i)[c i].2 <;> simp
      · simp [hm]
    rw [e]
    refine (hasDerivAt_letterPow_unitCurve _ l).congr_of_eventuallyEq
      ((hval.and (eventually_squashedLetter_unitCurve hδ (θ i (c i)) l)).mono fun s hs => ?_)
    simp only [hs.1]
    rw [Function.update_self, hxdef, choicePoint_letterVar hc, hs.2.2]
  · have e : (fun m => (Matrix.of fun p q : ι × Fin 3 => if p.2 = q.2 then (A p.1 q.1 : ℝ) else 0)
        (i, m) (j, l)) = 0 := by
      funext m
      simp [hA, choiceMatrix, h.symm]
    rw [e, map_zero, mul_zero]
    refine (hasDerivAt_const (0 : ℝ) (-1 : ℍ[ℝ])).congr_of_eventuallyEq (hval.mono fun s hs => ?_)
    simp only [hs]
    rw [Function.update_of_ne h, hxdef, choicePoint_letterVar hc,
      squashedLetter_one_neg_rotation hδ, letterPow_neg_one]

end Canon.CassonHeegaard

end
