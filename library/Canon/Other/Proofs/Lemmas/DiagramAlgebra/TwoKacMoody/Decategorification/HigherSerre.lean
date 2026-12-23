import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ArrowEnd
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.HigherSerreClasses
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Decategorification.ThickCrossing

/-!
# The higher Serre relations between classes of divided powers

In the ungraded category of quiver Hecke algebras the words `i ^ a j ^ n i ^ (m - a)` with the
moves of one strand across the bundle `j ^ n` form a `Canon.SerreChain` of degree `n * d`, where
`d = -a i j`: the double crossing is monic after division by the `n`th power of the top
coefficient of `Q i j`. Padded with dots to `m = n * d + e + 1` it gives a split complex of the
idempotents of the outer blocks, so the higher Serre elements of the classes vanish.

## Main definitions

* `Canon.QuiverHecke.thickSerreChain`: the chain.

## Main statements

* `Canon.higherSerre_quiverHeckeDividedClass_eq_zero`
-/

noncomputable section

open CategoryTheory Finset MulOpposite

namespace Canon

namespace QuiverHecke

open GradedTwoQuiver TwoPresentation Generator

universe u

variable {I : Type u} {k Γ : Type*} [CommRing k] [AddCommGroup Γ] [Subsingleton Γ]
  (deg : Generator I → Γ) (Q : I → I → MvPolynomial (Fin 2) k) (i j : I) (n m : ℕ)

/-- The word `i ^ a j ^ n i ^ (m - a)` as a path. -/
abbrev serreObj (a : ℕ) : (presentation deg Q).ShiftedPath PUnit.unit PUnit.unit :=
  ⟨serreWord i j n a (m - a), Subsingleton.elim _ _, 0⟩

/-- The combinations on `i ^ a j ^ n i ^ (m - a)` as endomorphisms of it. -/
def serreArrow (a : ℕ) :
    (presentation deg Q).endDiagrams (serreWord i j n a (m - a)) →+*
      (End (serreObj deg Q i j n m a))ᵐᵒᵖ :=
  arrowEnd _

/-- The combinations on the first block of `i ^ a j ^ n i ^ (m - a)`. -/
def firstBlock (a : ℕ) : (presentation deg Q).endDiagrams (List.replicate a i) →+*
    (presentation deg Q).endDiagrams (serreWord i j n a (m - a)) :=
  whiskerEnd [] (List.replicate n j ++ List.replicate (m - a) i) rfl

/-- The combinations on the bundle of `i ^ a j ^ n i ^ (m - a)`. -/
def middleBlock (a : ℕ) : (presentation deg Q).endDiagrams (List.replicate n j) →+*
    (presentation deg Q).endDiagrams (serreWord i j n a (m - a)) :=
  whiskerEnd (List.replicate a i) (List.replicate (m - a) i) (by simp [serreWord])

/-- The combinations on the last block of `i ^ a j ^ n i ^ (m - a)`. -/
def lastBlock (a : ℕ) : (presentation deg Q).endDiagrams (List.replicate (m - a) i) →+*
    (presentation deg Q).endDiagrams (serreWord i j n a (m - a)) :=
  whiskerEnd (List.replicate a i ++ List.replicate n j) [] (by simp [serreWord])

variable {deg Q i j n m}

/-- Congruent products give one composite. -/
lemma diagramArrow_square {S : TwoPresentation.{u} k I PUnit.{1} Γ} {x y y' z : List I}
    {hx : PUnit.unit + S.quiver.pathWeight x = PUnit.unit}
    {hy : PUnit.unit + S.quiver.pathWeight y = PUnit.unit}
    {hy' : PUnit.unit + S.quiver.pathWeight y' = PUnit.unit}
    {hz : PUnit.unit + S.quiver.pathWeight z = PUnit.unit}
    {p q p' q' : S.quiver.DiagramAlgebra k} {hp : p ∈ S.quiver.diagrams k x y}
    {hq : q ∈ S.quiver.diagrams k y z} {hp' : p' ∈ S.quiver.diagrams k x y'}
    {hq' : q' ∈ S.quiver.diagrams k y' z} (h : S.Congr PUnit.unit x z (p * q) (p' * q')) :
    diagramArrow hx hy p hp ≫ diagramArrow hy hz q hq =
      diagramArrow hx hy' p' hp' ≫ diagramArrow hy' hz q' hq' :=
  diagramArrow_comp.trans ((diagramArrow_congr h).trans diagramArrow_comp.symm)

/-- Congruent triple products give one composite. -/
lemma diagramArrow_triangle {S : TwoPresentation.{u} k I PUnit.{1} Γ} {x y y' z z' t : List I}
    {hx : PUnit.unit + S.quiver.pathWeight x = PUnit.unit}
    {hy : PUnit.unit + S.quiver.pathWeight y = PUnit.unit}
    {hy' : PUnit.unit + S.quiver.pathWeight y' = PUnit.unit}
    {hz : PUnit.unit + S.quiver.pathWeight z = PUnit.unit}
    {hz' : PUnit.unit + S.quiver.pathWeight z' = PUnit.unit}
    {ht : PUnit.unit + S.quiver.pathWeight t = PUnit.unit}
    {p q r p' q' r' : S.quiver.DiagramAlgebra k} {hp : p ∈ S.quiver.diagrams k x y}
    {hq : q ∈ S.quiver.diagrams k y z} {hr : r ∈ S.quiver.diagrams k z t}
    {hp' : p' ∈ S.quiver.diagrams k x y'} {hq' : q' ∈ S.quiver.diagrams k y' z'}
    {hr' : r' ∈ S.quiver.diagrams k z' t}
    (h : S.Congr PUnit.unit x t (p * (q * r)) (p' * (q' * r'))) :
    diagramArrow hx hy p hp ≫ diagramArrow hy hz q hq ≫ diagramArrow hz ht r hr =
      diagramArrow hx hy' p' hp' ≫ diagramArrow hy' hz' q' hq' ≫ diagramArrow hz' ht r' hr' := by
  simp only [diagramArrow_comp]
  exact diagramArrow_congr h

/-- A congruence of triple products up to a third combination gives a difference of composites. -/
lemma diagramArrow_triangle_sub {S : TwoPresentation.{u} k I PUnit.{1} Γ}
    {x y y' z z' t : List I}
    {hx : PUnit.unit + S.quiver.pathWeight x = PUnit.unit}
    {hy : PUnit.unit + S.quiver.pathWeight y = PUnit.unit}
    {hy' : PUnit.unit + S.quiver.pathWeight y' = PUnit.unit}
    {hz : PUnit.unit + S.quiver.pathWeight z = PUnit.unit}
    {hz' : PUnit.unit + S.quiver.pathWeight z' = PUnit.unit}
    {ht : PUnit.unit + S.quiver.pathWeight t = PUnit.unit}
    {p q r p' q' r' w : S.quiver.DiagramAlgebra k} {hp : p ∈ S.quiver.diagrams k x y}
    {hq : q ∈ S.quiver.diagrams k y z} {hr : r ∈ S.quiver.diagrams k z t}
    {hp' : p' ∈ S.quiver.diagrams k x y'} {hq' : q' ∈ S.quiver.diagrams k y' z'}
    {hr' : r' ∈ S.quiver.diagrams k z' t} {hw : w ∈ S.quiver.diagrams k x t}
    (h : S.Congr PUnit.unit x t (p * (q * r)) (p' * (q' * r') + w)) :
    diagramArrow hx hy p hp ≫ diagramArrow hy hz q hq ≫ diagramArrow hz ht r hr -
        diagramArrow hx hy' p' hp' ≫ diagramArrow hy' hz' q' hq' ≫ diagramArrow hz' ht r' hr' =
      diagramArrow hx ht w hw := by
  simp only [diagramArrow_comp]
  exact sub_eq_iff_eq_add'.2 ((diagramArrow_congr
    (hb := add_mem (mul_mem_diagrams hp' (mul_mem_diagrams hq' hr')) hw) h).trans rfl)

/-- A composite that is a given arrow gives a congruence. -/
lemma congr_of_comp_eq {S : TwoPresentation.{u} k I PUnit.{1} Γ} {x y z : List I}
    {p q r : S.quiver.DiagramAlgebra k} (hp : p ∈ S.quiver.diagrams k x y)
    (hq : q ∈ S.quiver.diagrams k y z) (hr : r ∈ S.quiver.diagrams k x z)
    (h : diagramArrow (S := S) (lam := PUnit.unit) (mu := PUnit.unit) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _) p hp ≫
        diagramArrow (Subsingleton.elim _ _) (Subsingleton.elim _ _) q hq =
      diagramArrow (Subsingleton.elim _ _) (Subsingleton.elim _ _) r hr) :
    S.Congr PUnit.unit x z (p * q) r :=
  congr_of_diagramArrow_eq (ha := mul_mem_diagrams hp hq) (hb := hr)
    (diagramArrow_comp.symm.trans h)

lemma commute_serreArrow {a : ℕ}
    {r s : (presentation deg Q).endDiagrams (serreWord i j n a (m - a))}
    (h : (presentation deg Q).Congr PUnit.unit (serreWord i j n a (m - a))
      (serreWord i j n a (m - a)) (r.1 * s.1) (s.1 * r.1)) :
    Commute (serreArrow deg Q i j n m a r).unop (serreArrow deg Q i j n m a s).unop :=
  (diagramArrow_square (hp := r.2) (hq := s.2) (hp' := s.2) (hq' := r.2) h).symm

omit [Subsingleton Γ] in
@[simp] lemma coe_firstBlock (a : ℕ)
    (r : (presentation deg Q).endDiagrams (List.replicate a i)) :
    (firstBlock deg Q i j n m a r).1 =
      (quiver deg).whisker k [] (List.replicate n j ++ List.replicate (m - a) i) r.1 :=
  rfl

omit [Subsingleton Γ] in
@[simp] lemma coe_middleBlock (a : ℕ)
    (r : (presentation deg Q).endDiagrams (List.replicate n j)) :
    (middleBlock deg Q i j n m a r).1 =
      (quiver deg).whisker k (List.replicate a i) (List.replicate (m - a) i) r.1 :=
  rfl

omit [Subsingleton Γ] in
@[simp] lemma coe_lastBlock (a : ℕ)
    (r : (presentation deg Q).endDiagrams (List.replicate (m - a) i)) :
    (lastBlock deg Q i j n m a r).1 =
      (quiver deg).whisker k (List.replicate a i ++ List.replicate n j) [] r.1 :=
  rfl

lemma commute_first_last {a : ℕ} (r : (presentation deg Q).endDiagrams (List.replicate a i))
    (s : (presentation deg Q).endDiagrams (List.replicate (m - a) i)) :
    Commute (serreArrow deg Q i j n m a (firstBlock deg Q i j n m a r)).unop
      (serreArrow deg Q i j n m a (lastBlock deg Q i j n m a s)).unop :=
  commute_serreArrow (by
    rw [coe_firstBlock, coe_lastBlock]
    simpa [serreWord] using congr_far (lam := PUnit.unit) (Q := Q)
      r.2 s.2 [] (List.replicate n j) [] (x := serreWord i j n a (m - a))
      (y := serreWord i j n a (m - a)) (by simp [serreWord]) (by simp [serreWord]))

lemma commute_first_middle {a : ℕ} (r : (presentation deg Q).endDiagrams (List.replicate a i))
    (s : (presentation deg Q).endDiagrams (List.replicate n j)) :
    Commute (serreArrow deg Q i j n m a (firstBlock deg Q i j n m a r)).unop
      (serreArrow deg Q i j n m a (middleBlock deg Q i j n m a s)).unop :=
  commute_serreArrow (by
    rw [coe_firstBlock, coe_middleBlock]
    simpa [serreWord] using congr_far (lam := PUnit.unit) (Q := Q)
      r.2 s.2 [] [] (List.replicate (m - a) i) (x := serreWord i j n a (m - a))
      (y := serreWord i j n a (m - a)) (by simp [serreWord]) (by simp [serreWord]))

lemma commute_middle_last {a : ℕ} (r : (presentation deg Q).endDiagrams (List.replicate n j))
    (s : (presentation deg Q).endDiagrams (List.replicate (m - a) i)) :
    Commute (serreArrow deg Q i j n m a (middleBlock deg Q i j n m a r)).unop
      (serreArrow deg Q i j n m a (lastBlock deg Q i j n m a s)).unop :=
  commute_serreArrow (by
    rw [coe_middleBlock, coe_lastBlock]
    simpa [serreWord] using congr_far (lam := PUnit.unit) (Q := Q)
      r.2 s.2 (List.replicate a i) [] [] (x := serreWord i j n a (m - a))
      (y := serreWord i j n a (m - a)) (by simp [serreWord]) (by simp [serreWord]))

section data

variable (hQ : ∀ l, Q l l = 0) (deg Q i j n m)

/-- The dot of the `p`th strand of colour `i` of `i ^ a j ^ n i ^ (m - a)`. -/
def serreDot (a p : ℕ) : (presentation deg Q).endDiagrams (serreWord i j n a (m - a)) :=
  if p < a then firstBlock deg Q i j n m a ⟨_, (isNilHeckeStrand hQ i).dot_mem a p⟩
  else lastBlock deg Q i j n m a ⟨_, (isNilHeckeStrand hQ i).dot_mem (m - a) (p - a)⟩

/-- The crossing of the strands `p`, `p + 1` of colour `i` of `i ^ a j ^ n i ^ (m - a)`. -/
def serreCross (a p : ℕ) : (presentation deg Q).endDiagrams (serreWord i j n a (m - a)) :=
  if p < a then firstBlock deg Q i j n m a ⟨_, (isNilHeckeStrand hQ i).cross_mem a p⟩
  else lastBlock deg Q i j n m a ⟨_, (isNilHeckeStrand hQ i).cross_mem (m - a) (p - a)⟩

/-- The coefficients of the double crossing, multiplied by `c ^ n`. -/
def serreCoeff (d : ℕ) (c : k) (a l : ℕ) :
    (presentation deg Q).endDiagrams (serreWord i j n a (m - a)) :=
  middleBlock deg Q i j n m a (c ^ n • ⟨thickCoeff deg Q i j d n l, thickCoeff_mem d n l⟩)

variable {deg Q i j n m}

omit [Subsingleton Γ] in
lemma upWord_mem {a : ℕ} (h : a < m) :
    (quiver deg).whisker k (List.replicate a i) (List.replicate (m - (a + 1)) i)
        (thickUp k deg i j n) ∈
      (quiver deg).diagrams k (serreWord i j n a (m - a))
        (serreWord i j n (a + 1) (m - (a + 1))) :=
  whisker_mem (thickUp_mem n)
    (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
    (by simp [serreWord, List.replicate_succ'])

omit [Subsingleton Γ] in
lemma downWord_mem {a : ℕ} (h : a < m) (c : k) :
    c • (quiver deg).whisker k (List.replicate a i) (List.replicate (m - (a + 1)) i)
        (thickDown k deg i j n) ∈
      (quiver deg).diagrams k (serreWord i j n (a + 1) (m - (a + 1)))
        (serreWord i j n a (m - a)) :=
  Submodule.smul_mem _ c (whisker_mem (thickDown_mem n)
    (by simp [serreWord, List.replicate_succ'])
    (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ]))

variable (deg Q i j n m)

/-- A strand moves to the left of the bundle. -/
def serreUp (a : ℕ) : serreObj deg Q i j n m a ⟶ serreObj deg Q i j n m (a + 1) :=
  if h : a < m then diagramArrow (S := presentation deg Q) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) _ (upWord_mem (deg := deg) (i := i) (j := j) (n := n) h) else 0

/-- A strand moves to the right of the bundle, multiplied by `c ^ n`. -/
def serreDown (c : k) (a : ℕ) : serreObj deg Q i j n m (a + 1) ⟶ serreObj deg Q i j n m a :=
  if h : a < m then diagramArrow (S := presentation deg Q) (Subsingleton.elim _ _)
    (Subsingleton.elim _ _) _ (downWord_mem (deg := deg) (i := i) (j := j) (n := n) h (c ^ n))
  else 0

end data

section moves

omit [Subsingleton Γ] in
/-- What lies left of the moving strand passes it. -/
lemma first_mul_move {a : ℕ} {x y x' y' : List I} {σ r : (quiver deg).DiagramAlgebra k}
    (hσ : σ ∈ (quiver deg).diagrams k x y)
    (hr : r ∈ (quiver deg).diagrams k (List.replicate a i) (List.replicate a i))
    (hx : List.replicate a i ++ x ++ List.replicate (m - (a + 1)) i = x')
    (hy : List.replicate a i ++ y ++ List.replicate (m - (a + 1)) i = y') :
    (presentation deg Q).Congr PUnit.unit x' y'
      ((quiver deg).whisker k [] (x ++ List.replicate (m - (a + 1)) i) r *
        (quiver deg).whisker k (List.replicate a i) (List.replicate (m - (a + 1)) i) σ)
      ((quiver deg).whisker k (List.replicate a i) (List.replicate (m - (a + 1)) i) σ *
        (quiver deg).whisker k [] (y ++ List.replicate (m - (a + 1)) i) r) := by
  simpa using congr_far (lam := PUnit.unit) (Q := Q) hr hσ [] []
    (List.replicate (m - (a + 1)) i) (x := x') (y := y') (by simpa using hx) (by simpa using hy)

omit [Subsingleton Γ] in
/-- What lies right of the moving strand passes it. -/
lemma last_mul_move {a : ℕ} {x y x' y' : List I} {σ r : (quiver deg).DiagramAlgebra k}
    (hσ : σ ∈ (quiver deg).diagrams k x y)
    (hr : r ∈ (quiver deg).diagrams k (List.replicate (m - (a + 1)) i)
      (List.replicate (m - (a + 1)) i))
    (hx : List.replicate a i ++ x ++ List.replicate (m - (a + 1)) i = x')
    (hy : List.replicate a i ++ y ++ List.replicate (m - (a + 1)) i = y') :
    (presentation deg Q).Congr PUnit.unit x' y'
      ((quiver deg).whisker k (List.replicate a i ++ x) [] r *
        (quiver deg).whisker k (List.replicate a i) (List.replicate (m - (a + 1)) i) σ)
      ((quiver deg).whisker k (List.replicate a i) (List.replicate (m - (a + 1)) i) σ *
        (quiver deg).whisker k (List.replicate a i ++ y) [] r) := by
  simpa using (congr_far (lam := PUnit.unit) (Q := Q) hσ hr (List.replicate a i) [] []
    (x := x') (y := y') (by simpa using hx) (by simpa using hy)).symm

variable (hQ : ∀ l, Q l l = 0) {a p : ℕ}

omit [Subsingleton Γ] in
lemma whisker_strands_succ_right (g : Generator I) {N : ℕ} (hp : p + N ≤ a) :
    (quiver deg).onStrands k i g N (a + 1) p =
      (quiver deg).whisker k [] [i] ((quiver deg).onStrands k i g N a p) :=
  (whisker_replicate_right (S := presentation deg (fun _ _ : I => (0 : MvPolynomial (Fin 2) k)))
    g (b := 1) hp).symm

omit [Subsingleton Γ] in
lemma whisker_strands_succ_left (g : Generator I) (N : ℕ) (ha : a < m) (hp : a < p) :
    (quiver deg).onStrands k i g N (m - a) (p - a) =
      (quiver deg).whisker k [i] []
        ((quiver deg).onStrands k i g N (m - (a + 1)) (p - (a + 1))) := by
  have h := whisker_replicate_left
    (S := presentation deg (fun _ _ : I => (0 : MvPolynomial (Fin 2) k))) (l := i) g N 1
    (m - (a + 1))
    (p - (a + 1))
  rw [show 1 + (m - (a + 1)) = m - a by omega, show 1 + (p - (a + 1)) = p - a by omega] at h
  exact h.symm

omit [Subsingleton Γ] in
lemma coe_serreDot_lt (h : p < a) : (serreDot deg Q i j n m hQ a p).1 =
    (quiver deg).whisker k [] (List.replicate n j ++ List.replicate (m - a) i)
      ((quiver deg).onStrands k i (dot i) 1 a p) := by
  rw [serreDot, if_pos h]
  rfl

omit [Subsingleton Γ] in
lemma coe_serreDot_le (h : a ≤ p) : (serreDot deg Q i j n m hQ a p).1 =
    (quiver deg).whisker k (List.replicate a i ++ List.replicate n j) []
      ((quiver deg).onStrands k i (dot i) 1 (m - a) (p - a)) := by
  rw [serreDot, if_neg (by omega)]
  rfl

omit [Subsingleton Γ] in
lemma coe_serreCross_lt (h : p < a) : (serreCross deg Q i j n m hQ a p).1 =
    (quiver deg).whisker k [] (List.replicate n j ++ List.replicate (m - a) i)
      ((quiver deg).onStrands k i (cross i i) 2 a p) := by
  rw [serreCross, if_pos h]
  rfl

omit [Subsingleton Γ] in
lemma coe_serreCross_le (h : a ≤ p) : (serreCross deg Q i j n m hQ a p).1 =
    (quiver deg).whisker k (List.replicate a i ++ List.replicate n j) []
      ((quiver deg).onStrands k i (cross i i) 2 (m - a) (p - a)) := by
  rw [serreCross, if_neg (by omega)]
  rfl

omit [Subsingleton Γ] in
lemma coe_serreCoeff (d : ℕ) (c : k) (a l : ℕ) : (serreCoeff deg Q i j n m d c a l).1 =
    c ^ n • (quiver deg).whisker k (List.replicate a i) (List.replicate (m - a) i)
      (thickCoeff deg Q i j d n l) := by
  rw [serreCoeff, coe_middleBlock]
  exact map_smul _ _ _

lemma nilHeckeRelations_first (a : ℕ) :
    NilHeckeRelations a
      (fun p => (serreArrow deg Q i j n m a (serreCross deg Q i j n m hQ a p)).unop)
      (fun p => (serreArrow deg Q i j n m a (serreDot deg Q i j n m hQ a p)).unop) :=
  ((isNilHeckeStrand hQ i).nilHeckeRelations_blockEnd (lam := PUnit.unit) (mu := PUnit.unit) a
    (z := serreWord i j n a (m - a)) (Subsingleton.elim _ _) rfl).unop.congr
    (fun p hp => by rw [serreCross, if_pos (by omega : p < a)]; rfl)
    fun p hp => by rw [serreDot, if_pos hp]; rfl

lemma nilHeckeRelations_last (a : ℕ) :
    NilHeckeRelations (m - a)
      (fun p => (serreArrow deg Q i j n m a (serreCross deg Q i j n m hQ a (a + p))).unop)
      (fun p => (serreArrow deg Q i j n m a (serreDot deg Q i j n m hQ a (a + p))).unop) :=
  ((isNilHeckeStrand hQ i).nilHeckeRelations_blockEnd (lam := PUnit.unit) (mu := PUnit.unit) (m - a)
    (z := serreWord i j n a (m - a)) (u := List.replicate a i ++ List.replicate n j) (v := [])
    (Subsingleton.elim _ _) (by simp [serreWord])).unop.congr
    (fun p hp => by simp only [serreCross, if_neg (show ¬a + p < a by omega),
      Nat.add_sub_cancel_left]; rfl)
    fun p hp => by simp only [serreDot, if_neg (show ¬a + p < a by omega),
      Nat.add_sub_cancel_left]; rfl

lemma serreArrow_mul (a : ℕ)
    (r s : (presentation deg Q).endDiagrams (serreWord i j n a (m - a))) :
    (serreArrow deg Q i j n m a r).unop * (serreArrow deg Q i j n m a s).unop =
      (serreArrow deg Q i j n m a (s * r)).unop := by
  rw [map_mul, unop_mul]

lemma serreArrow_sum {ι : Type*} (s : Finset ι) (a : ℕ)
    (f : ι → (presentation deg Q).endDiagrams (serreWord i j n a (m - a))) :
    (∑ l ∈ s, (serreArrow deg Q i j n m a (f l)).unop) =
      (serreArrow deg Q i j n m a (∑ l ∈ s, f l)).unop := by
  rw [map_sum, Finset.unop_sum]

lemma serreArrow_pow (a l : ℕ)
    (r : (presentation deg Q).endDiagrams (serreWord i j n a (m - a))) :
    (serreArrow deg Q i j n m a r).unop ^ l = (serreArrow deg Q i j n m a (r ^ l)).unop := by
  rw [map_pow, unop_pow]

/-- A polynomial in one endomorphism as the image of one combination. -/
lemma sum_serreArrow_mul_pow (s : Finset ℕ) (a : ℕ)
    (f : ℕ → (presentation deg Q).endDiagrams (serreWord i j n a (m - a)))
    (x : (presentation deg Q).endDiagrams (serreWord i j n a (m - a))) :
    (∑ l ∈ s, (serreArrow deg Q i j n m a (f l)).unop * (serreArrow deg Q i j n m a x).unop ^ l) =
      (serreArrow deg Q i j n m a (∑ l ∈ s, x ^ l * f l)).unop :=
  (Finset.sum_congr rfl fun l _ => (congrArg (_ * ·) (serreArrow_pow a l x)).trans
    (serreArrow_mul a _ _)).trans (serreArrow_sum s a _)

end moves

section chain

variable (hQ : ∀ l, Q l l = 0) {d : ℕ} (hd : ∀ e ∈ (Q i j).support, e 0 ≤ d)

lemma serre_dot_up (hij : i ≠ j) {a p : ℕ} (ha : a < m) (hp : p < m) :
    (serreArrow deg Q i j n m a (serreDot deg Q i j n m hQ a p)).unop ≫
        serreUp deg Q i j n m a =
      serreUp deg Q i j n m a ≫
        (serreArrow deg Q i j n m (a + 1) (serreDot deg Q i j n m hQ (a + 1) p)).unop := by
  rw [serreUp, dif_pos ha]
  refine diagramArrow_square (hp := (serreDot deg Q i j n m hQ a p).2)
    (hq' := (serreDot deg Q i j n m hQ (a + 1) p).2) ?_
  rcases lt_trichotomy p a with h | rfl | h
  · rw [coe_serreDot_lt hQ h, coe_serreDot_lt hQ (by omega : p < a + 1),
      whisker_strands_succ_right (dot i) (by omega : p + 1 ≤ a), whisker_whisker]
    simpa [show m - a = m - (a + 1) + 1 by omega, List.replicate_succ] using first_mul_move (Q := Q)
      (m := m) (a := a) (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).dot_mem a p)
      (x' := serreWord i j n a (m - a)) (y' := serreWord i j n (a + 1) (m - (a + 1)))
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
      (by simp [serreWord, List.replicate_succ'])
  · rw [coe_serreDot_le hQ le_rfl, coe_serreDot_lt hQ (Nat.lt_succ_self p)]
    simpa [serreWord, onStrands, dotAt, whisker_slice, map_mul,
      show p + 1 ≤ m by omega, show m - p - 1 = m - (p + 1) by omega, show 1 ≤ m - p by omega,
      show m - p = m - (p + 1) + 1 by omega, List.replicate_succ, List.replicate_succ']
      using congr_whisker (lam := PUnit.unit) (Q := Q)
        (dot_mul_thickUp (k := k) (deg := deg) (Q := Q) hij n)
        (List.replicate p i) (List.replicate (m - (p + 1)) i)
        (x' := serreWord i j n p (m - p)) (y' := serreWord i j n (p + 1) (m - (p + 1)))
        (by simp [serreWord, show m - p = m - (p + 1) + 1 by omega, List.replicate_succ])
        (by simp [serreWord, List.replicate_succ'])
  · rw [coe_serreDot_le hQ h.le, coe_serreDot_le hQ (by omega : a + 1 ≤ p),
      whisker_strands_succ_left (dot i) 1 ha h, whisker_whisker]
    simpa [List.replicate_succ'] using last_mul_move (Q := Q)
      (m := m) (a := a) (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).dot_mem (m - (a + 1)) (p - (a + 1)))
      (x' := serreWord i j n a (m - a)) (y' := serreWord i j n (a + 1) (m - (a + 1)))
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
      (by simp [serreWord, List.replicate_succ'])

lemma serre_dot_down (hij : i ≠ j) (c : k) {a p : ℕ} (ha : a < m) (hp : p < m) :
    (serreArrow deg Q i j n m (a + 1) (serreDot deg Q i j n m hQ (a + 1) p)).unop ≫
        serreDown deg Q i j n m c a =
      serreDown deg Q i j n m c a ≫
        (serreArrow deg Q i j n m a (serreDot deg Q i j n m hQ a p)).unop := by
  rw [serreDown, dif_pos ha]
  refine diagramArrow_square (hp := (serreDot deg Q i j n m hQ (a + 1) p).2)
    (hq' := (serreDot deg Q i j n m hQ a p).2) ?_
  rw [mul_smul_comm, smul_mul_assoc]
  refine Congr.smul _ ?_
  rcases lt_trichotomy p a with h | rfl | h
  · rw [coe_serreDot_lt hQ h, coe_serreDot_lt hQ (by omega : p < a + 1),
      whisker_strands_succ_right (dot i) (by omega : p + 1 ≤ a), whisker_whisker]
    simpa [show m - a = m - (a + 1) + 1 by omega, List.replicate_succ] using first_mul_move (Q := Q)
      (m := m) (a := a) (thickDown_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).dot_mem a p)
      (x' := serreWord i j n (a + 1) (m - (a + 1))) (y' := serreWord i j n a (m - a))
      (by simp [serreWord, List.replicate_succ'])
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
  · rw [coe_serreDot_le hQ le_rfl, coe_serreDot_lt hQ (Nat.lt_succ_self p)]
    simpa [serreWord, onStrands, dotAt, whisker_slice, map_mul,
      show p + 1 ≤ m by omega, show m - p - 1 = m - (p + 1) by omega, show 1 ≤ m - p by omega,
      show m - p = m - (p + 1) + 1 by omega, List.replicate_succ, List.replicate_succ']
      using congr_whisker (lam := PUnit.unit) (Q := Q)
        (dot_mul_thickDown (k := k) (deg := deg) (Q := Q) hij n)
        (List.replicate p i) (List.replicate (m - (p + 1)) i)
        (x' := serreWord i j n (p + 1) (m - (p + 1))) (y' := serreWord i j n p (m - p))
        (by simp [serreWord, List.replicate_succ'])
        (by simp [serreWord, show m - p = m - (p + 1) + 1 by omega, List.replicate_succ])
  · rw [coe_serreDot_le hQ h.le, coe_serreDot_le hQ (by omega : a + 1 ≤ p),
      whisker_strands_succ_left (dot i) 1 ha h, whisker_whisker]
    simpa [List.replicate_succ'] using last_mul_move (Q := Q)
      (m := m) (a := a) (thickDown_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).dot_mem (m - (a + 1)) (p - (a + 1)))
      (x' := serreWord i j n (a + 1) (m - (a + 1))) (y' := serreWord i j n a (m - a))
      (by simp [serreWord, List.replicate_succ'])
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])

lemma serre_cross_up {a p : ℕ} (ha : a < m) (_hp : p + 1 < m) (h : p + 1 < a ∨ a < p) :
    (serreArrow deg Q i j n m a (serreCross deg Q i j n m hQ a p)).unop ≫
        serreUp deg Q i j n m a =
      serreUp deg Q i j n m a ≫
        (serreArrow deg Q i j n m (a + 1) (serreCross deg Q i j n m hQ (a + 1) p)).unop := by
  rw [serreUp, dif_pos ha]
  refine diagramArrow_square (hp := (serreCross deg Q i j n m hQ a p).2)
    (hq' := (serreCross deg Q i j n m hQ (a + 1) p).2) ?_
  rcases h with h | h
  · rw [coe_serreCross_lt hQ (by omega : p < a), coe_serreCross_lt hQ (by omega : p < a + 1),
      whisker_strands_succ_right (cross i i) (by omega : p + 2 ≤ a), whisker_whisker]
    simpa [show m - a = m - (a + 1) + 1 by omega, List.replicate_succ] using first_mul_move (Q := Q)
      (m := m) (a := a) (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).cross_mem a p)
      (x' := serreWord i j n a (m - a)) (y' := serreWord i j n (a + 1) (m - (a + 1)))
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
      (by simp [serreWord, List.replicate_succ'])
  · rw [coe_serreCross_le hQ h.le, coe_serreCross_le hQ (by omega : a + 1 ≤ p),
      whisker_strands_succ_left (cross i i) 2 ha h, whisker_whisker]
    simpa [List.replicate_succ'] using last_mul_move (Q := Q)
      (m := m) (a := a) (thickUp_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).cross_mem (m - (a + 1)) (p - (a + 1)))
      (x' := serreWord i j n a (m - a)) (y' := serreWord i j n (a + 1) (m - (a + 1)))
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
      (by simp [serreWord, List.replicate_succ'])

lemma serre_cross_down (c : k) {a p : ℕ} (ha : a < m) (_hp : p + 1 < m)
    (h : p + 1 < a ∨ a < p) :
    (serreArrow deg Q i j n m (a + 1) (serreCross deg Q i j n m hQ (a + 1) p)).unop ≫
        serreDown deg Q i j n m c a =
      serreDown deg Q i j n m c a ≫
        (serreArrow deg Q i j n m a (serreCross deg Q i j n m hQ a p)).unop := by
  rw [serreDown, dif_pos ha]
  refine diagramArrow_square (hp := (serreCross deg Q i j n m hQ (a + 1) p).2)
    (hq' := (serreCross deg Q i j n m hQ a p).2) ?_
  rw [mul_smul_comm, smul_mul_assoc]
  refine Congr.smul _ ?_
  rcases h with h | h
  · rw [coe_serreCross_lt hQ (by omega : p < a), coe_serreCross_lt hQ (by omega : p < a + 1),
      whisker_strands_succ_right (cross i i) (by omega : p + 2 ≤ a), whisker_whisker]
    simpa [show m - a = m - (a + 1) + 1 by omega, List.replicate_succ] using first_mul_move (Q := Q)
      (m := m) (a := a) (thickDown_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).cross_mem a p)
      (x' := serreWord i j n (a + 1) (m - (a + 1))) (y' := serreWord i j n a (m - a))
      (by simp [serreWord, List.replicate_succ'])
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
  · rw [coe_serreCross_le hQ h.le, coe_serreCross_le hQ (by omega : a + 1 ≤ p),
      whisker_strands_succ_left (cross i i) 2 ha h, whisker_whisker]
    simpa [List.replicate_succ'] using last_mul_move (Q := Q)
      (m := m) (a := a) (thickDown_mem (k := k) (deg := deg) (i := i) (j := j) n)
      ((isNilHeckeStrand (deg := deg) hQ i).cross_mem (m - (a + 1)) (p - (a + 1)))
      (x' := serreWord i j n (a + 1) (m - (a + 1))) (y' := serreWord i j n a (m - a))
      (by simp [serreWord, List.replicate_succ'])
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])

lemma serre_up_up (hij : i ≠ j) {a : ℕ} (ha : a + 1 < m) :
    (serreArrow deg Q i j n m a (serreCross deg Q i j n m hQ a a)).unop ≫
        serreUp deg Q i j n m a ≫ serreUp deg Q i j n m (a + 1) =
      serreUp deg Q i j n m a ≫ serreUp deg Q i j n m (a + 1) ≫
        (serreArrow deg Q i j n m (a + 1 + 1)
          (serreCross deg Q i j n m hQ (a + 1 + 1) a)).unop := by
  rw [serreUp, serreUp, dif_pos (by omega : a < m), dif_pos ha]
  refine diagramArrow_triangle (hp := (serreCross deg Q i j n m hQ a a).2)
    (hr' := (serreCross deg Q i j n m hQ (a + 1 + 1) a).2) ?_
  rw [coe_serreCross_le hQ le_rfl, coe_serreCross_lt hQ (by omega : a < a + 1 + 1)]
  obtain ⟨b, h₂, h₁, h₀⟩ : ∃ b, m - (a + 1 + 1) = b ∧ m - (a + 1) = b + 1 ∧ m - a = b + 1 + 1 :=
    ⟨_, rfl, by omega, by omega⟩
  simp only [h₂, h₁, h₀]
  have eL : List.replicate (a + 1) i = List.replicate a i ++ [i] := List.replicate_succ'
  have eR : List.replicate (b + 1) i = i :: List.replicate b i := rfl
  have e₁ : (quiver deg).onStrands k i (cross i i) 2 (b + 1 + 1) (a - a) =
      crossAt k deg [] i i (List.replicate b i) := by
    rw [onStrands, if_pos (by omega), Nat.sub_self, show b + 1 + 1 - 2 - 0 = b by omega]
    rfl
  have e₂ : (quiver deg).onStrands k i (cross i i) 2 (a + 1 + 1) a =
      crossAt k deg (List.replicate a i) i i [] := by
    rw [onStrands, if_pos (by omega), show a + 1 + 1 - 2 - a = 0 by omega]
    rfl
  have eL₂ : List.replicate (a + 1 + 1) i = List.replicate a i ++ [i, i] := by
    rw [List.replicate_succ', eL]; simp
  have eR₂ : List.replicate (b + 1 + 1) i = i :: i :: List.replicate b i := rfl
  have h := congr_whisker (lam := PUnit.unit) (Q := Q)
    (thickUp_pair (k := k) (deg := deg) (Q := Q) hij n)
    (List.replicate a i) (List.replicate b i) rfl rfl
  simp only [serreWord, e₁, e₂, eL, eR, eL₂, eR₂, whisker_crossAt, map_mul, whisker_whisker,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc] at h ⊢
  exact h

include hd in
lemma serre_up_down (hij : i ≠ j)
    (hswap : MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) (c : k) {a : ℕ} (ha : a < m) :
    serreUp deg Q i j n m a ≫ serreDown deg Q i j n m c a =
      (∑ l ∈ range (n * d + 1),
        (serreArrow deg Q i j n m a (serreCoeff deg Q i j n m d c a l)).unop *
        (serreArrow deg Q i j n m a (serreDot deg Q i j n m hQ a a)).unop ^ l :
          End (serreObj deg Q i j n m a)) := by
  refine Eq.trans ?_ (sum_serreArrow_mul_pow _ _ _ _).symm
  rw [serreUp, serreDown, dif_pos ha, dif_pos ha]
  refine diagramArrow_comp.trans (diagramArrow_congr (hb := Subtype.coe_prop _) ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    coe_serreDot_le hQ le_rfl, coe_serreCoeff,
    mul_smul_comm, ← smul_sum]
  refine Congr.smul _ ?_
  simpa [serreWord, onStrands, dotAt, whisker_slice, map_mul, map_sum, map_pow, whisker_whisker,
    show a + 1 ≤ m by omega, show m - a - 1 = m - (a + 1) by omega, show 1 ≤ m - a by omega,
    show m - a = m - (a + 1) + 1 by omega, List.replicate_succ, List.replicate_succ']
    using congr_whisker (lam := PUnit.unit)
      (thickUp_mul_thickDown (k := k) (deg := deg) (Q := Q) hij hd hswap n)
      (List.replicate a i) (List.replicate (m - (a + 1)) i)
      (x' := serreWord i j n a (m - a)) (y' := serreWord i j n a (m - a))
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])
      (by simp [serreWord, show m - a = m - (a + 1) + 1 by omega, List.replicate_succ])

include hd in
lemma serre_down_up (hij : i ≠ j) (c : k) {a : ℕ} (ha : a < m) :
    serreDown deg Q i j n m c a ≫ serreUp deg Q i j n m a =
      (∑ l ∈ range (n * d + 1),
        (serreArrow deg Q i j n m (a + 1) (serreCoeff deg Q i j n m d c (a + 1) l)).unop *
        (serreArrow deg Q i j n m (a + 1) (serreDot deg Q i j n m hQ (a + 1) a)).unop ^ l :
          End (serreObj deg Q i j n m (a + 1))) := by
  refine Eq.trans ?_ (sum_serreArrow_mul_pow _ _ _ _).symm
  rw [serreUp, serreDown, dif_pos ha, dif_pos ha]
  refine diagramArrow_comp.trans (diagramArrow_congr (hb := Subtype.coe_prop _) ?_)
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    coe_serreDot_lt hQ (Nat.lt_succ_self a), coe_serreCoeff,
    mul_smul_comm, smul_mul_assoc, ← smul_sum]
  refine Congr.smul _ ?_
  simpa [serreWord, onStrands, dotAt, whisker_slice, map_mul, map_sum, map_pow, whisker_whisker,
    List.replicate_succ']
    using congr_whisker (lam := PUnit.unit)
      (thickDown_mul_thickUp (k := k) (deg := deg) (Q := Q) hij hd n)
      (List.replicate a i) (List.replicate (m - (a + 1)) i)
      (x' := serreWord i j n (a + 1) (m - (a + 1))) (y' := serreWord i j n (a + 1) (m - (a + 1)))
      (by simp [serreWord, List.replicate_succ'])
      (by simp [serreWord, List.replicate_succ'])

include hd in
lemma serre_braid (hij : i ≠ j)
    (hswap : MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) (c : k) {a : ℕ}
    (ha : a + 1 < m) :
    serreDown deg Q i j n m c a ≫
          (serreArrow deg Q i j n m a (serreCross deg Q i j n m hQ a a)).unop ≫
            serreUp deg Q i j n m a -
        serreUp deg Q i j n m (a + 1) ≫
          (serreArrow deg Q i j n m (a + 1 + 1) (serreCross deg Q i j n m hQ (a + 1 + 1) a)).unop ≫
            serreDown deg Q i j n m c (a + 1) =
      (∑ l ∈ range (n * d + 1),
        (serreArrow deg Q i j n m (a + 1) (serreCoeff deg Q i j n m d c (a + 1) l)).unop *
          ∑ r ∈ range l,
            (serreArrow deg Q i j n m (a + 1) (serreDot deg Q i j n m hQ (a + 1) a)).unop ^ r *
            (serreArrow deg Q i j n m (a + 1) (serreDot deg Q i j n m hQ (a + 1) (a + 1))).unop ^
              (l - 1 - r) :
          End (serreObj deg Q i j n m (a + 1))) := by
  have hc : Commute
      (serreArrow deg Q i j n m (a + 1) (serreDot deg Q i j n m hQ (a + 1) a)).unop
      (serreArrow deg Q i j n m (a + 1) (serreDot deg Q i j n m hQ (a + 1) (a + 1))).unop := by
    rw [serreDot, serreDot, if_pos (Nat.lt_succ_self a), if_neg (lt_irrefl _)]
    exact commute_first_last _ _
  refine Eq.trans ?_ (Finset.sum_congr rfl fun l _ => (congrArg (_ * ·)
    ((Finset.sum_congr rfl fun r _ => ((hc.pow_pow r (l - 1 - r)).eq.trans
      ((congrArg₂ (· * ·) (serreArrow_pow _ _ _) (serreArrow_pow _ _ _)).trans
        (serreArrow_mul _ _ _)))).trans (serreArrow_sum _ _ _))).trans
      (serreArrow_mul _ _ _)).symm
  refine Eq.trans ?_ (serreArrow_sum _ _ _).symm
  rw [serreUp, serreUp, serreDown, serreDown, dif_pos (by omega : a < m), dif_pos ha,
    dif_pos (by omega : a < m), dif_pos ha]
  refine diagramArrow_triangle_sub (hq := (serreCross deg Q i j n m hQ a a).2)
    (hq' := (serreCross deg Q i j n m hQ (a + 1 + 1) a).2) (hw := Subtype.coe_prop _) ?_
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow,
    coe_serreDot_lt hQ (Nat.lt_succ_self a), coe_serreDot_le hQ (le_refl (a + 1)),
    coe_serreCross_le hQ (le_refl a), coe_serreCross_lt hQ (show a < a + 1 + 1 by omega),
    coe_serreCoeff, mul_smul_comm, smul_mul_assoc,
    ← smul_sum, ← smul_add]
  refine Congr.smul _ ?_
  obtain ⟨b, h₂, h₁, h₀⟩ : ∃ b, m - (a + 1 + 1) = b ∧ m - (a + 1) = b + 1 ∧ m - a = b + 1 + 1 :=
    ⟨_, rfl, by omega, by omega⟩
  simp only [h₂, h₁, h₀]
  have eL : List.replicate (a + 1) i = List.replicate a i ++ [i] := List.replicate_succ'
  have eR : List.replicate (b + 1) i = i :: List.replicate b i := rfl
  have e₁ : (quiver deg).onStrands k i (cross i i) 2 (b + 1 + 1) (a - a) =
      crossAt k deg [] i i (List.replicate b i) := by
    rw [onStrands, if_pos (by omega), Nat.sub_self, show b + 1 + 1 - 2 - 0 = b by omega]
    rfl
  have e₂ : (quiver deg).onStrands k i (cross i i) 2 (a + 1 + 1) a =
      crossAt k deg (List.replicate a i) i i [] := by
    rw [onStrands, if_pos (by omega), show a + 1 + 1 - 2 - a = 0 by omega]
    rfl
  have e₃ : (quiver deg).onStrands k i (dot i) 1 a.succ a =
      dotAt k deg (List.replicate a i) i [] := by
    rw [onStrands, if_pos (by omega), show a.succ - 1 - a = 0 by omega]
    rfl
  have e₄ : (quiver deg).onStrands k i (dot i) 1 (b + 1) (a + 1 - (a + 1)) =
      dotAt k deg [] i (List.replicate b i) := by
    rw [onStrands, if_pos (by omega), Nat.sub_self, show b + 1 - 1 - 0 = b by omega]
    rfl
  have h := congr_whisker (lam := PUnit.unit)
    (thickBraid (k := k) (deg := deg) (Q := Q) hij hd hswap n)
    (List.replicate a i) (List.replicate b i) rfl rfl
  simp only [serreWord, dotDifference, e₁, e₂, e₃, e₄, eL, eR, whisker_crossAt, whisker_dotAt,
    map_mul, map_add, map_sum, map_pow, whisker_whisker, sum_mul,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil, mul_assoc] at h ⊢
  exact h

variable (deg Q i j n m)

/-- A strand of colour `i` crossing the bundle `j ^ n`, among `m` such strands, as a chain of
degree `n * d`. -/
def thickSerreChain (hij : i ≠ j) (hd : ∀ e ∈ (Q i j).support, e 0 ≤ d)
    (htop : ∀ e ∈ (Q i j).support, e 0 = d → e = Finsupp.single 0 d)
    (hswap : MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) (c : k)
    (hc : c * MvPolynomial.coeff (Finsupp.single 0 d) (Q i j) = 1) :
    SerreChain ((presentation deg Q).ShiftedPath PUnit.unit PUnit.unit) m (n * d) where
  obj := serreObj deg Q i j n m
  dot a p := (serreArrow deg Q i j n m a (serreDot deg Q i j n m hQ a p)).unop
  cross a p := (serreArrow deg Q i j n m a (serreCross deg Q i j n m hQ a p)).unop
  up := serreUp deg Q i j n m
  down := serreDown deg Q i j n m c
  coeff a l := (serreArrow deg Q i j n m a (serreCoeff deg Q i j n m d c a l)).unop
  left a _ := nilHeckeRelations_first hQ a
  right a b hab := (show m - a = b by omega) ▸ nilHeckeRelations_last hQ a
  cross_cross {a p q} _ hp hq hq' := by
    rw [serreCross, serreCross, if_pos (by omega : p < a), if_neg (by omega : ¬q < a)]
    exact commute_first_last _ _
  dot_dot {a p q} _ hp hq := by
    rcases Nat.lt_or_ge p a with hp' | hp' <;> rcases Nat.lt_or_ge q a with hq' | hq'
    · exact (nilHeckeRelations_first hQ a).dots p q hp' hq'
    · rw [serreDot, serreDot, if_pos hp', if_neg (by omega : ¬q < a)]
      exact commute_first_last _ _
    · rw [serreDot, serreDot, if_pos hq', if_neg (by omega : ¬p < a)]
      exact (commute_first_last _ _).symm
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp'
      obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hq'
      exact (nilHeckeRelations_last hQ a).dots p q (by omega) (by omega)
  cross_dot {a p q} _ h := by
    rcases h with ⟨hp, hq, _⟩ | ⟨hp, _, hq⟩
    · rw [serreCross, serreDot, if_pos (by omega : p < a), if_neg (by omega : ¬q < a)]
      exact commute_first_last _ _
    · rw [serreCross, serreDot, if_neg (by omega : ¬p < a), if_pos hq]
      exact (commute_first_last _ _).symm
  coeff_cross {a p l} _ _ h := by
    rw [serreCross, serreCoeff]
    split_ifs with hp
    · exact (commute_first_middle _ _).symm
    · exact commute_middle_last _ _
  coeff_dot {a p l} _ _ := by
    rw [serreDot, serreCoeff]
    split_ifs with hp
    · exact (commute_first_middle _ _).symm
    · exact commute_middle_last _ _
  coeff_top a _ := by
    have e : serreCoeff deg Q i j n m d c a (n * d) = 1 := Subtype.ext (by
      rw [coe_serreCoeff, thickCoeff_top hd htop rfl n, map_smul, map_one, smul_smul, ← mul_pow,
        hc, one_pow, one_smul]
      rfl)
    rw [e, map_one, unop_one]
  dot_up ha hp := serre_dot_up hQ hij ha hp
  dot_down ha hp := serre_dot_down hQ hij c ha hp
  cross_up ha hp h := serre_cross_up hQ ha hp h
  cross_down ha hp h := serre_cross_down hQ c ha hp h
  up_up ha := serre_up_up hQ hij ha
  up_down ha := serre_up_down hQ hd hij hswap c ha
  down_up ha := serre_down_up hQ hd hij c ha
  braid ha := serre_braid hQ hd hij hswap c ha

end chain

/-- The idempotent of a block, read among the endomorphisms of the path. -/
lemma nilHeckeIdempotent_blockEnd {l : I} {N : ℕ} (hQ : ∀ l, Q l l = 0) {x : List I}
    {hx : PUnit.unit + (quiver deg).pathWeight x = PUnit.unit} {u v : List I}
    (h : u ++ List.replicate N l ++ v = x) (t d : ℕ → End
      (⟨x, hx, 0⟩ : (presentation deg Q).ShiftedPath PUnit.unit PUnit.unit))
    (ht : ∀ p, p + 1 < N → t p =
      (blockEnd hx u v h ⟨_, (isNilHeckeStrand hQ l).cross_mem N p⟩).unop)
    (hd : ∀ p < N, d p = (blockEnd hx u v h ⟨_, (isNilHeckeStrand hQ l).dot_mem N p⟩).unop) :
    nilHeckeIdempotent t d N = (blockEnd hx u v h
      ⟨_, (isNilHeckeStrand hQ l).staircaseLongest_mem_diagrams N⟩).unop := by
  let hS := isNilHeckeStrand (deg := deg) hQ l
  let T : ℕ → (presentation deg Q).endDiagrams (List.replicate N l) :=
    fun p => ⟨_, hS.cross_mem N p⟩
  let X : ℕ → (presentation deg Q).endDiagrams (List.replicate N l) :=
    fun p => ⟨_, hS.dot_mem N p⟩
  have hb := hS.nilHeckeRelations_blockEnd (lam := PUnit.unit) (mu := PUnit.unit) N hx h
  have e : (⟨_, hS.staircaseLongest_mem_diagrams N⟩ :
      (presentation deg Q).endDiagrams (List.replicate N l)) =
      staircase X N * longestWord T N :=
    Subtype.ext (hS.endVal_staircaseLongest N).symm
  rw [e, map_mul, unop_mul, map_staircase, map_longestWord, hb.unop_longestWord le_rfl,
    hb.unop_staircase le_rfl, nilHeckeIdempotent, longestWord_congr ht,
    staircase_congr fun p hp => hd p (by omega)]

section cut

variable (hQ : ∀ l, Q l l = 0) (hij : i ≠ j) {d : ℕ} (hd : ∀ e ∈ (Q i j).support, e 0 ≤ d)
  (htop : ∀ e ∈ (Q i j).support, e 0 = d → e = Finsupp.single 0 d)
  (hswap : MvPolynomial.rename (Equiv.swap 0 1) (Q i j) = Q j i) {c : k}
  (hc : c * MvPolynomial.coeff (Finsupp.single 0 d) (Q i j) = 1) (e : ℕ) {a : ℕ}

/-- The side idempotent of the padded chain is that of the two outer blocks. -/
lemma sideIdempotent_thickSerreChain_pad :
    ((thickSerreChain deg Q i j n m hQ hij hd htop hswap c hc).pad e).sideIdempotent a (m - a) =
      (serreArrow deg Q i j n m a
        (firstBlock deg Q i j n m a ⟨_, (isNilHeckeStrand hQ i).staircaseLongest_mem_diagrams a⟩ *
          lastBlock deg Q i j n m a
            ⟨_, (isNilHeckeStrand hQ i).staircaseLongest_mem_diagrams (m - a)⟩)).unop := by
  have eL : ((thickSerreChain deg Q i j n m hQ hij hd htop hswap c hc).pad e).leftIdempotent a =
      (serreArrow deg Q i j n m a (firstBlock deg Q i j n m a
        ⟨_, (isNilHeckeStrand hQ i).staircaseLongest_mem_diagrams a⟩)).unop :=
    nilHeckeIdempotent_blockEnd hQ (x := serreWord i j n a (m - a)) (N := a) (l := i)
      (hx := Subsingleton.elim _ _) (u := []) (v := List.replicate n j ++ List.replicate (m - a) i)
      rfl _ _ (fun p hp => by
        simp only [SerreChain.pad_cross, thickSerreChain, serreCross, if_pos (by omega : p < a)]
        rfl) fun p hp => by
        simp only [SerreChain.pad_dot, thickSerreChain, serreDot, if_pos hp]
        rfl
  have eR : ((thickSerreChain deg Q i j n m hQ hij hd htop hswap c hc).pad e).rightIdempotent a
      (m - a) = (serreArrow deg Q i j n m a (lastBlock deg Q i j n m a
        ⟨_, (isNilHeckeStrand hQ i).staircaseLongest_mem_diagrams (m - a)⟩)).unop :=
    nilHeckeIdempotent_blockEnd hQ (x := serreWord i j n a (m - a)) (N := m - a) (l := i)
      (hx := Subsingleton.elim _ _) (u := List.replicate a i ++ List.replicate n j) (v := [])
      (by simp [serreWord]) _ _ (fun p hp => by
        simp only [SerreChain.pad_cross, thickSerreChain, serreCross,
          if_neg (by omega : ¬a + p < a), Nat.add_sub_cancel_left]
        rfl) fun p hp => by
        simp only [SerreChain.pad_dot, thickSerreChain, serreDot,
          if_neg (by omega : ¬a + p < a), Nat.add_sub_cancel_left]
        rfl
  exact (congrArg₂ (· * ·) eL eR).trans
    ((commute_first_last _ _).eq.trans (serreArrow_mul a _ _))

/-- The idempotent of the bundle passes the maps of the split complex. -/
lemma middle_comp_splitUp_thickSerreChain_pad (ha : a < m) :
    (serreArrow deg Q i j n m a (middleBlock deg Q i j n m a
        ⟨_, (isNilHeckeStrand hQ j).staircaseLongest_mem_diagrams n⟩)).unop ≫
        ((thickSerreChain deg Q i j n m hQ hij hd htop hswap c hc).pad e).splitUp a
          (m - (a + 1)) =
      ((thickSerreChain deg Q i j n m hQ hij hd htop hswap c hc).pad e).splitUp a (m - (a + 1)) ≫
        (serreArrow deg Q i j n m (a + 1) (middleBlock deg Q i j n m (a + 1)
          ⟨_, (isNilHeckeStrand hQ j).staircaseLongest_mem_diagrams n⟩)).unop := by
  refine ((thickSerreChain deg Q i j n m hQ hij hd htop hswap c hc).pad e).comp_splitUp
    (φ := fun b => (serreArrow deg Q i j n m b
      (middleBlock deg Q i j n m b
        ⟨_, (isNilHeckeStrand hQ j).staircaseLongest_mem_diagrams n⟩)).unop)
    (a := a) (b := m - (a + 1)) ?_ (fun b _ p _ => ?_) (fun b _ p _ _ => ?_) ?_
  · omega
  · simp only [SerreChain.pad_dot, thickSerreChain, serreDot]
    split_ifs
    · exact (commute_first_middle _ _).symm
    · exact commute_middle_last _ _
  · simp only [SerreChain.pad_cross, thickSerreChain, serreCross]
    split_ifs
    · exact (commute_first_middle _ _).symm
    · exact commute_middle_last _ _
  simp only [SerreChain.pad_up, thickSerreChain, serreUp, dif_pos ha]
  refine diagramArrow_square
    (hp := (middleBlock deg Q i j n m a ⟨_, _⟩).2)
    (hq' := (middleBlock deg Q i j n m (a + 1) ⟨_, _⟩).2) ?_
  have h := congr_whisker (lam := PUnit.unit) (Q := Q)
    ((staircaseLongest_mem_passingUp (deg := deg) (Q := Q) hij n).2) (List.replicate a i)
    (List.replicate (m - (a + 1)) i) rfl rfl
  have eR : List.replicate (m - a) i = i :: List.replicate (m - (a + 1)) i := by
    rw [show m - a = m - (a + 1) + 1 by omega]; rfl
  have eL : List.replicate (a + 1) i = List.replicate a i ++ [i] := List.replicate_succ'
  rw [coe_middleBlock, coe_middleBlock]
  simp only [serreWord, eL, eR, map_mul, whisker_whisker, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at h ⊢
  exact h

end cut

end QuiverHecke

open QuiverHecke TwoPresentation GradedTwoQuiver in
/-- The higher Serre relations hold for the classes of divided powers. -/
theorem higherSerre_quiverHeckeDividedClass_eq_zero {I : Type*} {k : Type*} [CommRing k]
    {C : GeneralizedCartanMatrix I} (P : TwoKacMoodyParameters C k) {i j : I} (hij : i ≠ j)
    {n m : ℕ} (hm : (n : ℤ) * -C.a i j < m) :
    GeneralizedCartanMatrix.higherSerre (quiverHeckeDividedClass P) i j n m = 0 := by
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, -C.a i j = d :=
    ⟨(-C.a i j).toNat, (Int.toNat_of_nonneg (by have := C.a_nonpos hij; omega)).symm⟩
  have hd₁ : (-C.a i j).toNat = d := by omega
  obtain ⟨e, rfl⟩ : ∃ e, m = n * d + e + 1 := by
    rw [hd'] at hm
    have : n * d < m := by exact_mod_cast hm
    exact ⟨m - (n * d + 1), (by omega)⟩
  have hd : ∀ x ∈ (P.Q i j).support, x 0 ≤ d := fun x hx => by
    rcases P.support_le hij x hx with h | h | h
    · simp [h, hd₁]
    · simp [h]
    · omega
  have htop : ∀ x ∈ (P.Q i j).support, x 0 = d → x = Finsupp.single 0 d := fun x hx h₀ => by
    rcases P.support_le hij x hx with h | h | h
    · rw [h, hd₁]
    · have hz : d = 0 := by simpa [h, eq_comm] using h₀
      have := (C.a_eq_zero_iff i j).1 (by omega)
      simp [h, hz, this]
    · omega
  have hu : IsUnit (MvPolynomial.coeff (Finsupp.single 0 d) (P.Q i j)) := by
    simpa [hd₁] using P.isUnit_coeff hij
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  set m := n * d + e + 1
  let S₀ := thickSerreChain (fun _ => (0 : PUnit.{1})) P.Q i j n m P.Q_self hij hd htop
    (P.Q_swap i j) c hc
  let S := S₀.pad e
  let side := fun a => diagramArrow (S := quiverHeckeCategory P) (lam := PUnit.unit)
    (mu := PUnit.unit) (Subsingleton.elim _ _) (Subsingleton.elim _ _) _
    (outerIdempotent_mem P i j n (a := a) (b := m - a))
  let mid : ∀ a, End (S.obj a) := fun a => diagramArrow (S := quiverHeckeCategory P)
    (lam := PUnit.unit) (mu := PUnit.unit) (Subsingleton.elim _ _) (Subsingleton.elim _ _) _
    (whisker_mem_serreWord P i j n (a := a) (b := m - a)).2.2
  have hside : ∀ a ≤ m, S.sideIdempotent a (m - a) = side a := fun a _ =>
    sideIdempotent_thickSerreChain_pad _ hij hd htop _ hc e
  have hmid : ∀ a < m, mid a ≫ S.splitUp a (m - (a + 1)) =
      S.splitUp a (m - (a + 1)) ≫ mid (a + 1) := fun a ha =>
    middle_comp_splitUp_thickSerreChain_pad _ hij hd htop _ hc e ha
  choose U hUmem hU using fun a => exists_diagramArrow_eq
    (S := quiverHeckeCategory P) (lam := PUnit.unit) (mu := PUnit.unit)
    (x := serreWord i j n a (m - a)) (y := serreWord i j n (a + 1) (m - (a + 1)))
    (hx := Subsingleton.elim _ _) (hy := Subsingleton.elim _ _)
    (S.splitUp a (m - (a + 1)))
  choose V hVmem hV using fun a =>
    exists_diagramArrow_eq
    (S := quiverHeckeCategory P) (lam := PUnit.unit) (mu := PUnit.unit)
    (x := serreWord i j n (a + 1) (m - (a + 1))) (y := serreWord i j n a (m - a))
    (hx := Subsingleton.elim _ _) (hy := Subsingleton.elim _ _)
    (((-1 : ℤ) ^ a) • S.splitDown a (m - (a + 1)))
  refine higherSerre_quiverHeckeDividedClass_eq_zero_of_complex P i j n (Nat.succ_pos _) U V
    (fun a _ => hUmem a) (fun a _ => hVmem a) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) ?_ (fun a ha => ?_) (fun a ha => ?_)
  · refine congr_of_comp_eq (outerIdempotent_mem P i j n) (hUmem a) (hUmem a) ?_
    rw [hU]
    refine (congrArg (· ≫ S.splitUp a (m - (a + 1))) (hside a ha.le).symm).trans ?_
    have h := S.sideIdempotent_comp_splitUp (a := a) (b := m - (a + 1)) (by omega)
    rw [show m - (a + 1) + 1 = m - a by omega] at h
    exact h
  · refine congr_of_comp_eq (hUmem a) (outerIdempotent_mem P i j n) (hUmem a) ?_
    rw [hU]
    exact (congrArg (S.splitUp a (m - (a + 1)) ≫ ·) (hside (a + 1) ha).symm).trans
      (S.splitUp_comp_sideIdempotent (by omega))
  · refine congr_of_comp_eq (outerIdempotent_mem P i j n) (hVmem a) (hVmem a) ?_
    rw [hV]
    exact ((congrArg (fun f : End (S.obj (a + 1)) =>
        (show S.obj (a + 1) ⟶ S.obj (a + 1) from f) ≫
          (((-1 : ℤ) ^ a) • S.splitDown a (m - (a + 1))))
      (hside (a + 1) ha).symm).trans (Preadditive.comp_zsmul _ _ _)).trans
      (congrArg (fun f : S.obj (a + 1) ⟶ S.obj a => ((-1 : ℤ) ^ a) • f)
        (S.sideIdempotent_comp_splitDown (a := a) (b := m - (a + 1)) (by omega)))
  · refine congr_of_comp_eq (hVmem a) (outerIdempotent_mem P i j n) (hVmem a) ?_
    rw [hV]
    have h := S.splitDown_comp_sideIdempotent (a := a) (b := m - (a + 1)) (by omega)
    rw [show m - (a + 1) + 1 = m - a by omega] at h
    exact ((congrArg ((((-1 : ℤ) ^ a) • S.splitDown a (m - (a + 1))) ≫ ·)
      (hside a ha.le).symm).trans (Preadditive.zsmul_comp _ _ _)).trans
        (congrArg (fun f : S.obj (a + 1) ⟶ S.obj a => ((-1 : ℤ) ^ a) • f) h)
  · refine congr_of_comp_eq (whisker_mem_serreWord P i j n).2.2 (hUmem a)
      (mul_mem_diagrams (hUmem a) (whisker_mem_serreWord P i j n).2.2)
      (Eq.trans ?_ (diagramArrow_comp (hy := Subsingleton.elim _ _) (ha := hUmem a)
        (hb := (whisker_mem_serreWord P i j n).2.2)))
    rw [hU]
    exact hmid a ha
  · refine congr_of_comp_eq (hUmem a) (hUmem (a + 1)) (zero_mem _) ?_
    rw [hU, hU]
    have h := S.splitUp_comp_splitUp (a := a) (b := m - (a + 1 + 1)) (by omega)
    rw [show m - (a + 1 + 1) + 1 = m - (a + 1) by omega] at h
    exact h.trans
      ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)).symm
  · refine congr_of_comp_eq (hUmem 0) (hVmem 0) (outerIdempotent_mem P i j n) ?_
    rw [hU, hV]
    refine (congrArg (S.splitUp 0 (m - (0 + 1)) ≫ ·) (one_zsmul _)).trans ?_
    exact S.splitUp_comp_splitDown_first.trans (hside 0 (Nat.zero_le _))
  · refine congr_of_diagramArrow_eq (mu := PUnit.unit) (hx := Subsingleton.elim _ _)
      (hy := Subsingleton.elim _ _)
      (ha := add_mem (mul_mem_diagrams (hVmem a) (hUmem a))
        (mul_mem_diagrams (hUmem (a + 1)) (hVmem (a + 1))))
      (hb := outerIdempotent_mem P i j n) ?_
    show diagramArrow _ (Subsingleton.elim _ _) (V a) (hVmem a) ≫
        diagramArrow (Subsingleton.elim _ _) _ (U a) (hUmem a) +
      diagramArrow _ (Subsingleton.elim _ _) (U (a + 1)) (hUmem (a + 1)) ≫
        diagramArrow (Subsingleton.elim _ _) _ (V (a + 1)) (hVmem (a + 1)) = _
    rw [hU, hV, hU, hV]
    refine ((congrArg₂ (· + ·) (Preadditive.zsmul_comp _ _ _)
      (Preadditive.comp_zsmul _ _ _)).trans ?_).trans (hside (a + 1) ha.le)
    have h := S.splitDown_comp_splitUp_add (a := a) (b := m - (a + 1 + 1)) (by omega)
    rw [show m - (a + 1 + 1) + 1 = m - (a + 1) by omega] at h
    exact h
  · refine congr_of_comp_eq (hVmem a) (hUmem a) (outerIdempotent_mem P i j n) ?_
    rw [hU, hV]
    obtain rfl : a = n * d + e := by omega
    refine ((Preadditive.zsmul_comp _ _ _).trans ?_).trans (hside _ le_rfl)
    have h : ∀ b, b = 0 → ((-1 : ℤ) ^ (n * d + e)) •
        (S.splitDown (n * d + e) b ≫ S.splitUp (n * d + e) b) =
          S.sideIdempotent (n * d + e + 1) b := by
      rintro b rfl
      exact S.splitDown_comp_splitUp_last
    exact h _ (by omega)

end Canon

end
