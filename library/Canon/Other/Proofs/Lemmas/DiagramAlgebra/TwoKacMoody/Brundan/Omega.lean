import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Brundan.Adjunction

/-!
# The anti-involution of a 2-Kac–Moody algebra

Reversing the direction of all strands and of the diagrams, with a sign at crossings of one colour,
exchanges units with counits and the entries `cupInv` with `capInv`. It carries the defining
relations in a region of weight `x` to relations in the region of weight `-x`, so every identity of
2-arrows has a mirror image.

## Main statements

* `Canon.TwoKacMoody.Brundan.omega_relations`: relations go to relations.
* `Canon.TwoKacMoody.Brundan.omega_congr`: congruent combinations go to congruent ones.
* `Canon.TwoKacMoody.Brundan.omega_cupLDiagram`, `Canon.TwoKacMoody.Brundan.omega_capLDiagram`:
  the second cups and caps are exchanged.
-/

noncomputable section

namespace Canon

namespace TwoKacMoody.Brundan

open SignedIndex TwoPresentation MulOpposite CategorifiedQuantumGroup
open GradedTwoQuiver hiding degree source target

variable {I X k : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [CommRing k]
  {D : CartanDatum I} {R : RootDatum D X} {P : KLRParameters D k} {lam : X}

/-- The path with the direction of every strand reversed. -/
abbrev flipPath (x : SignedSequence I) : SignedSequence I := x.map SignedIndex.swap

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Reversing the strands of a path negates its weight. -/
lemma seqWeight_flipPath (R : RootDatum D X) (x : SignedSequence I) :
    R.seqWeight (flipPath x) = -R.seqWeight x := by
  induction x with
  | nil => simp [flipPath]
  | cons s x ih =>
    rw [flipPath, List.map_cons, R.seqWeight_cons, R.seqWeight_cons, ih]
    cases s <;> simp [SignedIndex.swap, add_comm]

variable (k) in
open scoped Classical in
/-- The sign of a crossing under the anti-involution. -/
def omegaSign (i j : I) : k := if i = j then -1 else 1

lemma omegaSign_self (i : I) : omegaSign k i i = -1 := if_pos rfl

lemma omegaSign_of_ne {i j : I} (h : i ≠ j) : omegaSign k i j = 1 := if_neg h

lemma omegaSign_comm (i j : I) : omegaSign k i j = omegaSign k j i := by
  classical
  rw [omegaSign, omegaSign, if_congr eq_comm rfl rfl]

lemma omegaSign_mul_self (i j : I) : omegaSign k i j * omegaSign k i j = 1 := by
  rw [omegaSign]; split_ifs <;> simp

variable (R k) in
/-- The image of a generator under the anti-involution. -/
def omegaGen : Generator I → (qA R).DiagramAlgebra k
  | .dot i => dotDownDiagram k R i
  | .cross i j => omegaSign k i j • crossDownDiagram k R j i
  | .unit i => counitDiagram k R i
  | .counit i => unitDiagram k R i
  | .crossInv i j => omegaSign k i j • (qA R).slice k [] (.crossInv j i) []
  | .cupInv i m => (qA R).slice k [] (.capInv i m) []
  | .capInv i m => (qA R).slice k [] (.cupInv i m) []

lemma omegaGen_mem : ∀ g : Generator I,
    omegaGen k R g ∈ (qA R).diagrams k (flipPath g.target) (flipPath g.source)
  | .dot i => dotDownDiagram_mem i
  | .cross i j => Submodule.smul_mem _ _ (crossDownDiagram_mem j i)
  | .unit _ => slice_mem_diagrams_of_eq _ _ _ rfl rfl
  | .counit _ => slice_mem_diagrams_of_eq _ _ _ rfl rfl
  | .crossInv _ _ => Submodule.smul_mem _ _ (slice_mem_diagrams_of_eq _ _ _ rfl rfl)
  | .cupInv _ _ => slice_mem_diagrams_of_eq _ _ _ rfl rfl
  | .capInv _ _ => slice_mem_diagrams_of_eq _ _ _ rfl rfl

variable (R k) in
/-- The anti-involution as a homomorphism to the opposite algebra. -/
def omegaHom : (qA R).DiagramAlgebra k →ₐ[k] ((qA R).DiagramAlgebra k)ᵐᵒᵖ :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun s : (qA R).Slice =>
    op ((qA R).whisker k (flipPath s.left) (flipPath s.right) (omegaGen k R s.gen)))

variable (R k) in
/-- The anti-involution on combinations of diagrams. -/
def omega : (qA R).DiagramAlgebra k →ₗ[k] (qA R).DiagramAlgebra k :=
  (opLinearEquiv k).symm.toLinearMap ∘ₗ (omegaHom k R).toLinearMap

variable {u v x y : SignedSequence I} {a b : (qA R).DiagramAlgebra k}

lemma omega_apply (a : (qA R).DiagramAlgebra k) : omega k R a = unop (omegaHom k R a) := rfl

@[simp] lemma omega_one : omega k R (1 : (qA R).DiagramAlgebra k) = 1 := by
  simp [omega_apply]

@[simp] lemma omega_mul (a b : (qA R).DiagramAlgebra k) :
    omega k R (a * b) = omega k R b * omega k R a := by
  simp [omega_apply]

@[simp] lemma omega_pow (a : (qA R).DiagramAlgebra k) (m : ℕ) :
    omega k R (a ^ m) = omega k R a ^ m := by
  simp [omega_apply]

@[simp] lemma omega_slice (l : SignedSequence I) (g : Generator I) (r : SignedSequence I) :
    omega k R ((qA R).slice k l g r) =
      (qA R).whisker k (flipPath l) (flipPath r) (omegaGen k R g) := by
  simp [omega_apply, omegaHom, GradedTwoQuiver.slice, MonoidAlgebra.lift_single]

/-- Reversing commutes with adding strands. -/
lemma omega_whisker (u v : SignedSequence I) (a : (qA R).DiagramAlgebra k) :
    omega k R ((qA R).whisker k u v a) =
      (qA R).whisker k (flipPath u) (flipPath v) (omega k R a) := by
  induction a using MonoidAlgebra.induction_on with
  | of p =>
    rw [MonoidAlgebra.of_apply]
    suffices ∀ q : List (qA R).Slice,
        omega k R ((qA R).whisker k u v (MonoidAlgebra.single (FreeMonoid.ofList q) 1)) =
          (qA R).whisker k (flipPath u) (flipPath v)
            (omega k R (MonoidAlgebra.single (FreeMonoid.ofList q) 1)) by
      simpa using this (FreeMonoid.toList p)
    intro q
    induction q with
    | nil => rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def]; simp
    | cons s q ih =>
      rw [single_cons, map_mul, omega_mul, omega_mul, map_mul, ih, whisker_slice, omega_slice,
        omega_slice, whisker_whisker]
      simp
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

/-- Diagrams from `x` to `y` go to diagrams from the reverse of `y` to that of `x`. -/
lemma omega_mem (ha : a ∈ (qA R).diagrams k x y) :
    omega k R a ∈ (qA R).diagrams k (flipPath y) (flipPath x) := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    revert hp
    suffices ∀ (q : List (qA R).Slice) (x : SignedSequence I), IsDiagram x q y →
        omega k R (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          (qA R).diagrams k (flipPath y) (flipPath x) by
      intro hp
      simpa using this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      intro x hx
      cases hx
      rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, omega_one]
      exact one_mem_diagrams _
    | cons s q ih =>
      intro x hx
      obtain ⟨rfl, hq⟩ := hx
      rw [single_cons, omega_mul, omega_slice]
      refine mul_mem_diagrams (ih _ hq) ?_
      have h := whisker_mem_diagrams (flipPath s.left) (flipPath s.right)
        (omegaGen_mem (R := R) (k := k) s.gen)
      simpa [flipPath, Slice.source, Slice.target] using h
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-! ### Images of generators and comparisons as 2-arrows -/

lemma toA_omega_dot (l r : SignedSequence I) (i : I) :
    toA R P lam ((qA R).whisker k l r (omegaGen k R (.dot i))) =
      xD R P lam l i r := by
  simp [omegaGen, dotDownDiagram, xD, whisker_slice, mul_assoc]

lemma toA_omega_cross (l r : SignedSequence I) (i j : I) :
    toA R P lam ((qA R).whisker k l r (omegaGen k R (.cross i j))) =
      omegaSign k i j • tauD R P lam l j i r := by
  simp [omegaGen, crossDownDiagram, tauD, whisker_slice, mul_assoc]

lemma toA_omega_unit (l r : SignedSequence I) (i : I) :
    toA R P lam ((qA R).whisker k l r (omegaGen k R (.unit i))) =
      epsA R P lam l i r := by
  simp [omegaGen, whisker_slice]

lemma toA_omega_counit (l r : SignedSequence I) (i : I) :
    toA R P lam ((qA R).whisker k l r (omegaGen k R (.counit i))) =
      etaA R P lam l i r := by
  simp [omegaGen, whisker_slice]

lemma toA_omega_crossInv (l r : SignedSequence I) (i j : I) :
    toA R P lam ((qA R).whisker k l r (omegaGen k R (.crossInv i j))) =
      omegaSign k i j • sigmaInvA R P lam l j i r := by
  simp [omegaGen, whisker_slice]

lemma toA_omega_cupInv (l r : SignedSequence I) (i : I) (m : ℕ) :
    toA R P lam ((qA R).whisker k l r (omegaGen k R (.cupInv i m))) =
      capInvA R P lam l i m r := by
  simp [omegaGen, whisker_slice]

lemma toA_omega_capInv (l r : SignedSequence I) (i : I) (m : ℕ) :
    toA R P lam ((qA R).whisker k l r (omegaGen k R (.capInv i m))) =
      cupInvA R P lam l i m r := by
  simp [omegaGen, whisker_slice]

/-- The rotated downward crossing is the comparison. -/
lemma eta_mul_tauD_mul_eps (u : SignedSequence I) (i j : I) (v : SignedSequence I) :
    etaA R P lam (u ++ [pos j, neg i]) j v * tauD R P lam (u ++ [pos j]) i j (pos j :: v) *
        epsA R P lam u j (neg i :: pos j :: v) =
      sigmaA R P lam u j i v := by
  simp only [tauD, sigmaA, mul_assoc, List.append_assoc, List.cons_append, List.nil_append]
  rw [el_swap_symm' (g := .counit j) (h := .counit j) [neg i] ?_ ?_]
  · simp only [Generator.source, Generator.target, List.cons_append,
      List.nil_append, List.append_nil]
    rw [el_swap_symm (g := .counit j) (h := .counit i) [neg i, pos j] ?_ ?_]
    · simp only [Generator.source, Generator.target, List.cons_append,
        List.nil_append, List.append_nil]
      rw [el_swap_symm (g := .counit j) (h := .cross i j) [neg i] ?_ ?_]
      · simp only [Generator.source, Generator.target, List.cons_append,
          List.nil_append, List.append_nil]
        rw [el_swap_symm (g := .counit j) (h := .unit i) [] ?_ ?_]
        · simp only [Generator.source, Generator.target,
            List.nil_append, List.append_nil]
          rw [← mul_assoc (el R P lam (u ++ [pos j]) (.unit j) _),
            zigzag_pos u j (neg i :: neg j :: pos j :: v),
            e_mul_el_mul (by simp [Generator.source]),
            el_swap_symm (g := .unit i) (h := .unit j) [pos j, neg i] ?_ ?_]
          · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
              List.nil_append, List.append_nil]
            congr 1
            rw [el_swap_symm (g := .cross i j) (h := .unit j) [neg i] ?_ ?_]
            · simp only [Generator.source, Generator.target, List.append_assoc, List.cons_append,
                List.nil_append, List.append_nil]
              congr 1
              rw [el_swap_symm (g := .counit i) (h := .unit j) [] ?_ ?_]
              · simp only [Generator.source, Generator.target,
                  List.nil_append, List.append_nil]
                have h := zigzag_pos (R := R) (P := P) (lam := lam) (u ++ [neg i]) j v
                simp only [List.append_assoc, List.cons_append, List.nil_append] at h
                rw [h, el_mul_e (by simp [Generator.target])]
              all_goals simp [Generator.source, Generator.target]
            all_goals simp [Generator.source, Generator.target]
          all_goals simp [Generator.source, Generator.target]
        all_goals simp [Generator.source, Generator.target]
      all_goals simp [Generator.source, Generator.target]
    all_goals simp [Generator.source, Generator.target]
  all_goals simp [Generator.source, Generator.target]

lemma toA_omega_sigma (i j : I) :
    toA R P lam (omega k R (sigma k R.toGeneralized (Generator.degree R) i j)) =
      omegaSign k i j • sigmaA R P lam [] j i [] := by
  rw [← eta_mul_tauD_mul_eps]
  simp [sigma, -whisker_nil_nil, toA_omega_cross, toA_omega_unit, toA_omega_counit,
    omegaSign_comm i j, mul_assoc]

/-- Dots after a unit move from the downward to the upward strand. -/
lemma eta_mul_xD_pow (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    etaA R P lam u i v * xD R P lam u i (pos i :: v) ^ m =
      etaA R P lam u i v * xA R P lam (u ++ [neg i]) i v ^ m := by
  have hc : Commute (xD R P lam u i (pos i :: v)) (xA R P lam (u ++ [neg i]) i v) :=
    (el_mul_xD_left (R := R) (P := P) (lam := lam) (h := .dot i) (u := u) (v := v) []
      rfl rfl).symm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← (hc.pow_right m).eq, ← mul_assoc, eta_mul_xD,
      mul_assoc, ← pow_succ']

/-- Dots before a counit move from the downward to the upward strand. -/
lemma xD_pow_mul_eps (u : SignedSequence I) (i : I) (v : SignedSequence I) (m : ℕ) :
    xD R P lam (u ++ [pos i]) i v ^ m * epsA R P lam u i v =
      xA R P lam u i (neg i :: v) ^ m * epsA R P lam u i v := by
  have hc : Commute (xA R P lam u i (neg i :: v)) (xD R P lam (u ++ [pos i]) i v) :=
    el_mul_xD (R := R) (P := P) (lam := lam) (g := .dot i) (u := u) (v := v) (i := i)
      (l := u ++ [pos i]) (r := neg i :: v) [] rfl (by simp [Generator.target]) |>.trans
      (by simp [Generator.source])
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, ← (hc.pow_left m).eq, mul_assoc, xD_mul_eps,
      ← mul_assoc, ← pow_succ]

lemma toA_omega_dottedCounit (i : I) (m : ℕ) :
    toA R P lam (omega k R (dottedCounit k R.toGeneralized (Generator.degree R) i m)) =
      etaA R P lam [] i [] * xA R P lam [neg i] i [] ^ m := by
  rw [← List.nil_append [neg i], ← eta_mul_xD_pow]
  simp [dottedCounit, dotAt, -whisker_nil_nil, toA_omega_dot, toA_omega_counit, SignedIndex.swap]

lemma toA_omega_dottedUnit (i : I) (m : ℕ) :
    toA R P lam (omega k R (dottedUnit k R.toGeneralized (Generator.degree R) i m)) =
      xA R P lam [] i [neg i] ^ m * epsA R P lam [] i [] := by
  rw [← xD_pow_mul_eps]
  simp [dottedUnit, dotAt, -whisker_nil_nil, toA_omega_dot, toA_omega_unit, SignedIndex.swap]

/-! ### Relations -/

/-- A combination of diagrams which vanishes in the algebra of 2-arrows is a relation. -/
lemma mem_relations_of_toA (ha : a ∈ (qA R).diagrams k x y)
    (h : e R P lam x * toA R P lam a = 0) : a ∈ (A R P).relations lam x y := by
  rw [toA, e, idArrow_mul_toArrows (S := A R P) ha, arrow_eq_zero_iff] at h
  exact h

section Polynomials

variable {B : Type*} [Semiring B] [Algebra k B]

/-- The value of a polynomial with the factors of every monomial in the reverse order. -/
lemma sum_reverse_eq_evalPair (p : MvPolynomial (Fin 2) k) {s t : B} (h : Commute s t) :
    ∑ m ∈ p.support, MvPolynomial.coeff m p • (t ^ m 1 * s ^ m 0) = KLR.evalPair p s t :=
  Finset.sum_congr rfl fun m _ => by rw [(h.pow_pow (m 0) (m 1)).eq]

/-- The value of a divided difference with the factors of every monomial in the reverse order. -/
lemma sum_reverse_eq_dividedDiff (p : MvPolynomial (Fin 2) k) {s t w : B} (hst : Commute s t)
    (hsw : Commute s w) (htw : Commute t w) :
    ∑ m ∈ p.support, MvPolynomial.coeff m p •
        (t ^ m 1 * ∑ n ∈ Finset.range (m 0), w ^ (m 0 - 1 - n) * s ^ n) =
      KLR.dividedDiff p s t w := by
  refine Finset.sum_congr rfl fun m _ => congrArg _ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [(hsw.pow_pow n (m 0 - 1 - n)).eq]
  exact ((htw.pow_pow _ _).mul_right (hst.symm.pow_pow _ _)).eq

end Polynomials

/-- A defining relation goes to a relation. -/
lemma omega_relation {z : X} {s t : SignedSequence I} {r : (qA R).DiagramAlgebra k}
    (h : Relation R.toGeneralized (Generator.degree R) P.Q z s t r) :
    omega k R r ∈ (A R P).relations (-z) (flipPath t) (flipPath s) := by
  classical
  have hc : R.toGeneralized.coroot = R.coroot := rfl
  have hn : ∀ i, height R (-z) i [] = -R.coroot i z := by simp [-whisker_nil_nil, height]
  refine mem_relations_of_toA (omega_mem (h.mem_diagrams ..)) ?_
  cases h with
  | zigzagPos i =>
    have h := zigzag_neg (R := R) (P := P) (lam := -z) [] i []
    simp [-whisker_nil_nil, mul_sub, toA_omega_unit, toA_omega_counit, SignedIndex.swap] at h ⊢
    rw [h]
    simp [-whisker_nil_nil, e_mul_e]
  | zigzagNeg i =>
    have h := zigzag_pos (R := R) (P := P) (lam := -z) [] i []
    simp [-whisker_nil_nil, mul_sub, toA_omega_unit, toA_omega_counit, SignedIndex.swap] at h ⊢
    rw [h]
    simp [-whisker_nil_nil, e_mul_e]
  | nilHeckeLeft i =>
    have h := xD_mul_tauD_right (R := R) (P := P) (lam := -z) [] i i []
    simp [-whisker_nil_nil, dotAt, mul_sub, toA_omega_dot, toA_omega_cross, SignedIndex.swap,
      omegaSign_self,
      arrows_neg_smul, arrows_mul_neg, arrows_neg_mul] at h ⊢
    rw [h, show ∀ c d : (A R P).Arrows (-z), -c + (c + d) = d from
      fun c d => neg_add_cancel_left c d, e_mul_e, sub_self]
  | nilHeckeRight i =>
    have h := xD_mul_tauD_left (R := R) (P := P) (lam := -z) [] i i []
    simp [-whisker_nil_nil, dotAt, mul_sub, toA_omega_dot, toA_omega_cross, SignedIndex.swap,
      omegaSign_self,
      arrows_neg_smul, arrows_mul_neg, arrows_neg_mul] at h ⊢
    rw [h, show ∀ c d : (A R P).Arrows (-z), -(c - d) + c = d from
      fun c d => by abel, e_mul_e, sub_self]
  | @dotSlideLeft i j hij =>
    have h := xD_mul_tauD_right (R := R) (P := P) (lam := -z) [] j i []
    simp [-whisker_nil_nil, dotAt, mul_sub, toA_omega_dot, toA_omega_cross, SignedIndex.swap,
      omegaSign_of_ne hij, hij.symm] at h ⊢
    rw [h, sub_self]
  | @dotSlideRight i j hij =>
    have h := xD_mul_tauD_left (R := R) (P := P) (lam := -z) [] j i []
    simp [-whisker_nil_nil, dotAt, mul_sub, toA_omega_dot, toA_omega_cross, SignedIndex.swap,
      omegaSign_of_ne hij, hij.symm] at h ⊢
    rw [h, sub_self]
  | crossSquare i j =>
    have h := tauD_mul_tauD (R := R) (P := P) (lam := -z) [] i j []
    have hc := xD_commute (R := R) (P := P) (lam := -z) (u := []) (v := []) (a := i) (b := j)
      (r := [neg j]) (l := [neg i]) [] rfl rfl
    simp only [List.nil_append] at h
    rw [← sum_reverse_eq_evalPair _ hc] at h
    simp [-whisker_nil_nil, dotAt, KLR.evalPair, mul_sub, toA_omega_dot, toA_omega_cross,
      SignedIndex.swap,
      map_sum, smul_smul, omegaSign_comm j i, omegaSign_mul_self, Finset.mul_sum] at h ⊢
    rw [h]
    simp [-whisker_nil_nil, Finset.mul_sum, ← mul_assoc, e_mul_e]
  | braid i j l hil =>
    have h := tauD_braid (R := R) (P := P) (lam := -z) [] l j i (fun e => e.trans (hil e.symm)) []
    simp [-whisker_nil_nil, mul_sub, toA_omega_cross, SignedIndex.swap, smul_smul, mul_assoc] at h ⊢
    rw [h, sub_eq_zero]
    congr 1
    ring
  | @braidDifference i j hij =>
    have h := tauD_braidDifference (R := R) (P := P) (lam := -z) [] hij []
    have h12 := xD_commute (R := R) (P := P) (lam := -z) (u := []) (v := [neg i]) (a := i)
      (b := j) (r := [neg j, neg i]) (l := [neg i]) [] rfl rfl
    have h13 := xD_commute (R := R) (P := P) (lam := -z) (u := []) (v := []) (a := i) (b := i)
      (r := [neg j, neg i]) (l := [neg i, neg j]) [neg j] rfl rfl
    have h23 := xD_commute (R := R) (P := P) (lam := -z) (u := [neg i]) (v := []) (a := j)
      (b := i) (r := [neg i]) (l := [neg i, neg j]) [] rfl rfl
    simp only [List.nil_append] at h
    rw [← sum_reverse_eq_dividedDiff _ h12 h13 h23] at h
    simp [-whisker_nil_nil, dotAt, KLR.dividedDiff, mul_sub, toA_omega_dot, toA_omega_cross,
      SignedIndex.swap,
      omegaSign_of_ne hij, omegaSign_of_ne hij.symm, omegaSign_self, map_sum, mul_assoc,
      arrows_neg_one_smul, arrows_mul_neg, arrows_neg_mul,
      Finset.mul_sum] at h ⊢
    rw [← h]
    simp only [mul_add, arrows_mul_neg]
    rw [← mul_assoc (e R P (-z) _), ← mul_assoc (e R P (-z) _), e_mul_tauD (by simp),
      e_mul_tauD (by simp)]
    abel
  | @sigmaInv i j hij =>
    have h := inv_mul_sigma (R := R) (P := P) (lam := -z) [] hij.symm []
    simp [-whisker_nil_nil, mul_sub, toA_omega_crossInv, toA_omega_sigma, SignedIndex.swap,
      omegaSign_of_ne hij] at h ⊢
    rw [h]
    simp [-whisker_nil_nil, e_mul_e]
  | @invSigma i j hij =>
    have h := sigma_mul_inv (R := R) (P := P) (lam := -z) [] hij.symm []
    simp [-whisker_nil_nil, mul_sub, toA_omega_crossInv, toA_omega_sigma, SignedIndex.swap,
      omegaSign_of_ne hij] at h ⊢
    rw [h]
    simp [-whisker_nil_nil, e_mul_e]
  | rhoInv i =>
    have h := inv_mul_rho (R := R) (P := P) (lam := -z) [] i []
    simp [-whisker_nil_nil, mul_sub, mul_add, toA_omega_crossInv, toA_omega_sigma,
      toA_omega_dottedCounit,
      toA_omega_cupInv, SignedIndex.swap, omegaSign_self, map_sum, hn, hc,
      arrows_neg_one_smul, arrows_mul_neg, arrows_neg_mul] at h ⊢
    rw [← mul_add, h, e_mul_e, sub_self]
  | invRho i =>
    have h := rho_mul_inv (R := R) (P := P) (lam := -z) [] i []
    simp [-whisker_nil_nil, mul_sub, mul_add, toA_omega_crossInv, toA_omega_sigma,
      toA_omega_dottedUnit,
      toA_omega_capInv, SignedIndex.swap, omegaSign_self, map_sum, hn, hc,
      arrows_neg_one_smul, arrows_mul_neg, arrows_neg_mul,
      mul_assoc] at h ⊢
    rw [← mul_add, h, e_mul_e, sub_self]
  | crossInvDottedCounit i m hm =>
    have h := dottedUnit_mul_inv (R := R) (P := P) (lam := -z) [] i [] (m := m)
      (by rw [hn, neg_neg]; exact hm)
    simp [-whisker_nil_nil, toA_omega_crossInv, toA_omega_dottedCounit,
      omegaSign_self,
      arrows_neg_smul, arrows_mul_neg] at h ⊢
    rw [h, mul_zero]
  | cupInvSigma i m hm =>
    have h := sigma_mul_capInv (R := R) (P := P) (lam := -z) [] i [] (m := m)
      (by rw [hn, neg_neg]; exact hm)
    simp [-whisker_nil_nil, toA_omega_cupInv, toA_omega_sigma, SignedIndex.swap, omegaSign_self,
      arrows_neg_smul, arrows_mul_neg, arrows_neg_mul] at h ⊢
    rw [h, mul_zero]
  | cupInvDottedCounit i m l hm hl =>
    have h := dottedUnit_mul_capInv (R := R) (P := P) (lam := -z) [] i [] (m := l) (l := m)
      (by rw [hn, neg_neg]; exact hl) (by rw [hn, neg_neg]; exact hm)
    rcases eq_or_ne m l with rfl | hml
    · simp [-whisker_nil_nil, toA_omega_cupInv, toA_omega_dottedCounit,
        mul_sub] at h ⊢
      rw [h, e_mul_e, sub_self]
    · simp [-whisker_nil_nil, toA_omega_cupInv, toA_omega_dottedCounit, hml,
        hml.symm] at h ⊢
      rw [h, mul_zero]
  | dottedUnitCrossInv i m hm =>
    have h := inv_mul_dottedCounit (R := R) (P := P) (lam := -z) [] i [] (m := m)
      (by rw [hn]; exact hm)
    simp [-whisker_nil_nil, toA_omega_crossInv, toA_omega_dottedUnit, SignedIndex.swap,
      omegaSign_self,
      arrows_neg_smul, arrows_mul_neg, arrows_neg_mul] at h ⊢
    rw [h, mul_zero]
  | sigmaCapInv i m hm =>
    have h := cupInv_mul_sigma (R := R) (P := P) (lam := -z) [] i [] (m := m)
      (by rw [hn]; exact hm)
    simp [-whisker_nil_nil, toA_omega_capInv, toA_omega_sigma, omegaSign_self,
      arrows_neg_smul, arrows_mul_neg] at h ⊢
    rw [h, mul_zero]
  | dottedUnitCapInv i m l hm hl =>
    have h := cupInv_mul_dottedCounit (R := R) (P := P) (lam := -z) [] i [] (m := l) (l := m)
      (by rw [hn]; exact hl) (by rw [hn]; exact hm)
    rcases eq_or_ne m l with rfl | hml
    · simp [-whisker_nil_nil, toA_omega_capInv, toA_omega_dottedUnit,
        mul_sub] at h ⊢
      rw [h, e_mul_e, sub_self]
    · simp [-whisker_nil_nil, toA_omega_capInv, toA_omega_dottedUnit, hml,
        hml.symm] at h ⊢
      rw [h, mul_zero]
  | cupInvOutside i m hm =>
    have h := capInv_eq_zero (R := R) (P := P) (lam := -z) [] i [] (m := m)
      (by rw [hn, neg_neg]; exact hm)
    simp [-whisker_nil_nil, toA_omega_cupInv, SignedIndex.swap] at h ⊢
    rw [h, mul_zero]
  | capInvOutside i m hm =>
    have h := cupInv_eq_zero (R := R) (P := P) (lam := -z) [] i [] (m := m)
      (by rw [hn]; exact hm)
    simp [-whisker_nil_nil, toA_omega_capInv] at h ⊢
    rw [h, mul_zero]

/-- The rightmost object of the reverse. -/
lemma neg_add_pathWeight (x : X) (v : SignedSequence I) :
    -x + (A R P).quiver.pathWeight (flipPath v) = -(x + (A R P).quiver.pathWeight v) := by
  have h : ∀ w, (A R P).quiver.pathWeight w = R.seqWeight w := R.toGeneralized_seqWeight
  rw [h, h, seqWeight_flipPath, neg_add]

/-- A local relation goes to a relation. -/
lemma omega_localRelation {z : X} {s t : SignedSequence I}
    {r : (A R P).quiver.DiagramAlgebra k}
    (hr : (A R P).LocalRelation z s t r) :
    omega k R r ∈ (A R P).relations (-z) (flipPath t) (flipPath s) := by
  cases hr with
  | given h => exact omega_relation h
  | interchange g h m =>
    have hs := slide (S := A R P) (lam := -z) (u := []) (m := flipPath m) (v := [])
      (omegaGen_mem (R := R) (k := k) g) (omegaGen_mem (R := R) (k := k) h)
    simpa [Congr, flipPath] using hs.symm

/-- Relations go to relations. -/
theorem omega_relations (ha : a ∈ (A R P).relations lam x y) :
    omega k R a ∈ (A R P).relations (-lam) (flipPath y) (flipPath x) := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    rw [omega_mul, omega_mul, omega_whisker, ← mul_assoc]
    refine mul_mem_relations_right (y := flipPath (u ++ s ++ v))
      (mul_mem_relations_left (omega_mem hq) ?_) (omega_mem hp)
    simpa [flipPath] using whisker_mem_relations (S := A R P) (flipPath u) (flipPath v)
      (neg_add_pathWeight (P := P) lam v) (omega_localRelation hr)
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- Congruent combinations go to congruent ones. -/
theorem omega_congr (h : (A R P).Congr lam x y a b) :
    (A R P).Congr (-lam) (flipPath y) (flipPath x) (omega k R a) (omega k R b) := by
  simpa [Congr, map_sub] using omega_relations h

/-! ### Second cups and caps -/

/-- Combinations with equal images in the algebra of 2-arrows are congruent. -/
lemma congr_of_toA (ha : a ∈ (qA R).diagrams k x y) (hb : b ∈ (qA R).diagrams k x y)
    (h : e R P lam x * toA R P lam a = e R P lam x * toA R P lam b) :
    (A R P).Congr lam x y a b :=
  (congr_iff_toArrows (S := A R P) ha hb).2 h

/-- The dual bubble scalars, the inverses at the opposite weights. -/
def dualScalars (C : BubbleParameters R P) : BubbleParameters R P where
  c x i := (C.c (-x) i)⁻¹
  c_add_root x i j := by
    rw [neg_add, ← sub_eq_add_neg, C.c_sub_root, mul_inv_rev, inv_inv, mul_comm]

omit [Module.Free ℤ X] [Module.Finite ℤ X] in
/-- Dualising the bubble scalars twice gives them back. -/
lemma dualScalars_dualScalars (C : BubbleParameters R P) : dualScalars (dualScalars C) = C := by
  rcases C with ⟨c, h⟩
  simp [dualScalars]

/-- The anti-involution turns the second cup into the second cap of the dual scalars. -/
theorem omega_cupLDiagram (C : BubbleParameters R P) (i : I) (x : X) :
    (A R P).Congr (-x) [neg i, pos i] [] (omega k R (cupLDiagram C i x))
      (capLDiagram (dualScalars C) i (-x)) := by
  refine congr_of_toA ?_ (capLDiagram_mem _ _ _) (congrArg _ ?_)
  · simpa [flipPath, SignedIndex.swap] using omega_mem (cupLDiagram_mem C i x)
  rcases lt_or_ge 0 (R.coroot i x) with h | h
  · rw [cupLDiagram, if_pos h, capLDiagram, if_pos (by simpa using h)]
    simp [-whisker_nil_nil, toA_omega_cupInv, dualScalars]
  · rw [cupLDiagram, if_neg (not_lt.2 h), capLDiagram, if_neg (by simpa using h)]
    have h' := xD_pow_mul_eps (R := R) (P := P) (lam := -x) [] i [] (-R.coroot i x).toNat
    simp only [List.nil_append] at h'
    simp [-whisker_nil_nil, toA_omega_crossInv, toA_omega_dot, toA_omega_unit, SignedIndex.swap,
      omegaSign_self, dualScalars, arrows_neg_smul,
      arrows_neg_mul, mul_assoc, h']

/-- The anti-involution turns the second cap into the second cup of the dual scalars. -/
theorem omega_capLDiagram (C : BubbleParameters R P) (i : I) (x : X) :
    (A R P).Congr (-x) [] [pos i, neg i] (omega k R (capLDiagram C i x))
      (cupLDiagram (dualScalars C) i (-x)) := by
  refine congr_of_toA ?_ (cupLDiagram_mem _ _ _) (congrArg _ ?_)
  · simpa [flipPath, SignedIndex.swap] using omega_mem (capLDiagram_mem C i x)
  rcases lt_or_ge (R.coroot i x) 0 with h | h
  · rw [capLDiagram, if_pos h, cupLDiagram, if_pos (by simpa using h)]
    simp [-whisker_nil_nil, toA_omega_capInv, dualScalars]
  · rw [capLDiagram, if_neg (not_lt.2 h), cupLDiagram, if_neg (by simpa using h)]
    have h' := eta_mul_xD_pow (R := R) (P := P) (lam := -x) [] i [] (R.coroot i x).toNat
    simp only [List.nil_append] at h'
    simp [-whisker_nil_nil, toA_omega_crossInv, toA_omega_dot, toA_omega_counit, SignedIndex.swap,
      omegaSign_self, dualScalars, arrows_neg_smul, arrows_mul_neg,
      ← mul_assoc, h']

end TwoKacMoody.Brundan

end Canon

end
