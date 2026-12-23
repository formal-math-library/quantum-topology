import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody.DividedPower
import Canon.Other.Proofs.Lemmas.Algebra.NilHeckeReverse
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.DividedPowerClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.MateRing
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ShiftBy
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.StrandPowers

/-!
# Powers of a generating 1-arrow of a 2-Kac–Moody algebra

A power of a generating 1-arrow of either sign is the sum of shifts of the divided power: upward
by the nilHecke relations of parallel strands, downward by their mates. In the graded algebra the
shifts add up to the symmetric quantum factorial. All of it holds over any commutative ring.

## Main statements

* `Canon.TwoKacMoody.ofPath_replicate_eq_sum_dividedSummand`: for any balanced degree function.
* `Canon.ofPath_replicate_gradedTwoKacMoody`: the quantum factorial in the graded algebra.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents LaurentPolynomial

namespace Canon

universe u w

/-- The symmetric quantum factorial as a sum of powers of `q` over the vectors `f` with
`f j ≤ j`. -/
lemma KLR.qFactorial_qUnit_eq_sum (d : ℤ) : ∀ m : ℕ,
    qFactorial (KLR.qUnit d) m = ∑ f : (∀ j : Fin m, Fin (j.1 + 1)),
      T (d * m.choose 2 - 2 * d * ((∑ j, (f j : ℕ) : ℕ) : ℤ))
  | 0 => by simp [qFactorial]
  | m + 1 => by
    rw [qFactorial, Finset.prod_range_succ, ← qFactorial, KLR.qFactorial_qUnit_eq_sum d m,
      KLR.qInt_qUnit,
      ← Equiv.sum_comp (Fin.snocEquiv fun j : Fin (m + 1) => Fin (j.1 + 1)),
      Fintype.sum_prod_type, Finset.sum_range, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← T_add]
    congr 1
    simp [Fin.snocEquiv, Fin.sum_univ_castSucc, Nat.choose_succ_succ']
    ring

namespace TwoPresentation

variable {k L X : Type*} [CommRing k] [AddCommGroup X] {S : TwoPresentation.{w} k L X ℤ}
  {lam mu : X}

/-- A shift does not change the combination of diagrams of a 2-arrow. -/
lemma shiftFunctor_map_homMk (n : ℤ) {M N : S.ShiftedPath lam mu}
    (a : S.quiver.DiagramAlgebra k)
    (ha : a ∈ S.quiver.homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (hb : a ∈ S.quiver.homogeneousDiagrams k lam (M.shiftBy n).path (N.shiftBy n).path
      ((M.shiftBy n).shift - (N.shiftBy n).shift)) :
    (ShiftedPath.shiftFunctor n).map (ShiftedPath.homMk (M := M) (N := N) a ha) =
      ShiftedPath.homMk (M := M.shiftBy n) (N := N.shiftBy n) a hb :=
  rfl

open scoped Classical in
/-- A power of the variable shifts the summand cut out by an idempotent combination of
diagrams. -/
lemma T_smul_of_pathSummand {x : List L} {hx : lam + S.quiver.pathWeight x = mu} {s t : ℤ}
    (n : ℤ) (hn : s + n = t) {P : S.quiver.DiagramAlgebra k}
    (hs : P ∈ S.quiver.homogeneousDiagrams k lam x x (s - s))
    (ht : P ∈ S.quiver.homogeneousDiagrams k lam x x (t - t))
    (hs' : pathHom hx s s P hs ≫ pathHom hx s s P hs = pathHom hx s s P hs)
    (ht' : pathHom hx t t P ht ≫ pathHom hx t t P ht = pathHom hx t t P ht) :
    (T n : LaurentPolynomial ℤ) • K0.of (pathSummand (pathHom hx s s P hs) hs') =
      K0.of (pathSummand (pathHom hx t t P ht) ht') := by
  subst hn
  have e := shiftFunctor_map_homMk n (M := (⟨x, hx, s⟩ : S.ShiftedPath lam mu))
    (N := ⟨x, hx, s⟩) P hs ht
  exact (K0.T_smul_of _ n).trans (SplitK0.of_eq_of_iso
    (Mat_.karoubiReindexEqIso (Equiv.refl _) (fun _ => rfl) fun _ _ => heq_of_eq e))

end TwoPresentation

namespace TwoKacMoody

open Generator SignedIndex TwoPresentation GradedTwoQuiver

variable {I : Type u} {X k Γ : Type*} [AddCommGroup X] [CommRing k] [AddCommGroup Γ]
  {C : GeneralizedCartanMatrix I} {R : GeneralizedRootDatum C X}
  {deg : X → TwoKacMoody.Generator I → Γ} {Q : I → I → MvPolynomial (Fin 2) k} {i : I} {δ : Γ}
  (hδ : ∀ μ, deg μ (dot i) = δ ∧ deg μ (cross i i) = -δ)
include hδ

/-- A crossing of upward strands of one colour has degree `-δ`. -/
lemma strandCrossing_mem_homogeneous (μ : X) (m a : ℕ) :
    strandCrossing k R deg i m a ∈ (quiver R deg).homogeneousDiagrams k μ
      (List.replicate m (pos i)) (List.replicate m (pos i)) (-δ) := by
  unfold strandCrossing
  split
  · refine slice_mem_homogeneous μ _ _ _ _ _ ?_ ?_ (hδ _).2 <;>
      exact List.eq_replicate_iff.2
        ⟨by simp [Generator.source, Generator.target]; omega,
          by simp [Generator.source, Generator.target, or_imp]⟩
  · exact zero_mem _

/-- A dot on upward strands of one colour has degree `δ`. -/
lemma strandDot_mem_homogeneous (μ : X) (m a : ℕ) :
    strandDot k R deg i m a ∈ (quiver R deg).homogeneousDiagrams k μ
      (List.replicate m (pos i)) (List.replicate m (pos i)) δ := by
  unfold strandDot
  split
  · refine slice_mem_homogeneous μ _ _ _ _ _ ?_ ?_ (hδ _).1 <;>
      exact List.eq_replicate_iff.2
        ⟨by simp [Generator.source, Generator.target]; omega,
          by simp [Generator.source, Generator.target, or_imp]⟩
  · exact zero_mem _

omit hδ in
/-- Taking the colour of a sign. -/
private lemma index_cases (s : SignedIndex I) : s = pos s.index ∨ s = neg s.index := by
  cases s <;> simp [SignedIndex.index]

/-- A power of a generating 1-arrow of either sign is the sum, over the vectors `f` with
`f j ≤ j`, of the divided power shifted by `(m choose 2) - ∑ f j` times `δ`. -/
theorem ofPath_replicate_eq_sum_dividedSummand (hdeg : IsBalanced R deg) (hQ : ∀ i, Q i i = 0)
    {s : SignedIndex I} (hs : s.index = i) (m : ℕ) {lam mu : X}
    (h : lam + (quiver R deg).pathWeight (List.replicate m s) = mu) :
    K0.ofPath (S := presentation (k := k) R deg Q) (List.replicate m s) h =
      ∑ f : (∀ j : Fin m, Fin (j.1 + 1)),
        K0.of (dividedSummand hdeg hQ s m (m.choose 2 • δ - (∑ j, (f j : ℕ)) • δ) h) := by
  have hm : ∀ t : Γ, dividedIdempotent k R deg Q s m ∈
      (presentation R deg Q).quiver.homogeneousDiagrams k lam (List.replicate m s)
        (List.replicate m s) (t - t) := fun t => by
    rw [sub_self]; exact dividedIdempotent_mem hdeg lam s m
  have hi := isIdempotent_dividedIdempotent (k := k) (Q := Q) hdeg lam s m hQ
  rcases index_cases s with hpos | hneg
  · rw [hs] at hpos
    subst hpos
    refine ofPath_eq_sum_swap (S := presentation R deg Q) h
      (τ := fun a => ⟨_, strandCrossing_mem (Q := Q) i m a⟩)
      (y := fun a => ⟨_, strandDot_mem (Q := Q) i m a⟩) (nilHeckeRelations lam i m (hQ i))
      (strandCrossing_mem_homogeneous hδ lam m) (strandDot_mem_homogeneous hδ lam m)
      (Congr.of_eq ?_) hm hi
    rw [map_mul, map_staircase, map_longestWord]
    rfl
  · rw [hs] at hneg
    subst hneg
    have hp := isDualPair_nested (k := k) (Q := Q) hdeg i m
    set μ := lam + (quiver R deg).pathWeight (List.replicate m (neg i))
    have hN := nilHeckeRelations (deg := deg) (k := k) (Q := Q) (R := R) μ i m (hQ i)
    let τ : ℕ → (presentation R deg Q).endDiagrams (List.replicate m (neg i)) := fun a =>
      ⟨_, hp.mate_mem (strandCrossing_mem (Q := Q) i m a)⟩
    let y : ℕ → (presentation R deg Q).endDiagrams (List.replicate m (neg i)) := fun a =>
      ⟨_, hp.mate_mem (strandDot_mem (Q := Q) i m a)⟩
    refine ofPath_eq_sum_swap (S := presentation R deg Q) h (τ := τ) (y := y)
      (hN.unop_map (hp.mateHom lam))
      (fun a => hp.mate_mem_homogeneous (strandCrossing_mem_homogeneous hδ μ m a))
      (fun a => hp.mate_mem_homogeneous (strandDot_mem_homogeneous hδ μ m a)) ?_ hm hi
    let t := fun a => (⟨_, strandCrossing_mem (Q := Q) i m a⟩ :
      (presentation R deg Q).endDiagrams (List.replicate m (pos i)))
    let x := fun a => (⟨_, strandDot_mem (Q := Q) i m a⟩ :
      (presentation R deg Q).endDiagrams (List.replicate m (pos i)))
    have e := hN.unop_map_longestWord_mul_staircase (hp.mateHom lam)
    rw [← map_longestWord ((presentation R deg Q).toEndRing μ _) t m,
      ← map_staircase ((presentation R deg Q).toEndRing μ _) x m, ← map_mul,
      hp.mateHom_toEndRing] at e
    have e' : (presentation R deg Q).toEndRing lam _ (staircase y m * longestWord τ m) =
        (presentation R deg Q).toEndRing lam _
          ⟨(presentation R deg Q).mate (List.replicate m (neg i)) (nestedUnit k R deg i m)
            (nestedCounit k R deg i m) (longestWord t m * staircase x m).1,
            hp.mate_mem (longestWord t m * staircase x m).2⟩ := by
      rw [map_mul, map_staircase, map_longestWord]
      exact e.symm
    refine ((toEndRing_eq_iff _).1 e').trans (Congr.of_eq ?_)
    show (presentation R deg Q).mate _ _ _ _ = dividedIdempotent k R deg Q (neg i) m
    rw [dividedIdempotent, MulMemClass.coe_mul, coe_longestWord, coe_staircase]

end TwoKacMoody

open TwoKacMoody TwoPresentation

/-- In Rouquier's graded 2-Kac–Moody algebra the `m`-th power of a generating 1-arrow is `[m]!`
copies of the divided power. -/
theorem ofPath_replicate_gradedTwoKacMoody {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] [CommRing k] {D : CartanDatum I} (R : RootDatum D X)
    (P : KLRParameters D k) (s : SignedIndex I) (m : ℕ) {lam mu : X}
    (h : lam + R.seqWeight (List.replicate m s) = mu) :
    K0.ofPath (S := gradedTwoKacMoody R P) (List.replicate m s)
        ((congrArg (lam + ·) (pathWeight_gradedTwoKacMoody R P _)).trans h) =
      qFactorial (KLR.qUnit (D.d s.index)) m •
        K0.of (gradedTwoKacMoodyDividedPower R P s m h) := by
  have hd : ∀ μ, TwoKacMoody.Generator.degree R μ (.dot s.index) = 2 * (D.d s.index : ℤ) ∧
      TwoKacMoody.Generator.degree R μ (.cross s.index s.index) = -(2 * (D.d s.index : ℤ)) :=
    fun μ => ⟨D.dot_self _, congrArg Neg.neg (D.dot_self _)⟩
  refine (ofPath_replicate_eq_sum_dividedSummand hd (isBalanced_degree R) P.Q_self rfl m
    ((congrArg (lam + ·) (pathWeight_gradedTwoKacMoody R P _)).trans h)).trans ?_
  rw [KLR.qFactorial_qUnit_eq_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hi := isIdempotent_dividedIdempotent (k := k) (Q := P.Q) (isBalanced_degree R) lam s m
    P.Q_self
  refine (T_smul_of_pathSummand _ ?_ _ _ ((pathHom_comp _ _ _ _ _).trans (pathHom_eq _ _ _ hi))
    ((pathHom_comp _ _ _ _ _).trans (pathHom_eq _ _ _ hi))).symm
  simp only [nsmul_eq_mul]
  ring

end Canon

end
