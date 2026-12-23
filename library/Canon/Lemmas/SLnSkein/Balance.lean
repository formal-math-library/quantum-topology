/-
The signed counts of letters of morphisms of coloured strands.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ValueGrading
import Canon.Lemmas.SLnSkein.RTensorSymmetry
import Canon.Lemmas.SLnSkein.VertexMorphism

/-!
# The signed counts of letters

A strand with the letter `a` counts `+1` for `a` in one direction and `-1` for the conjugate
letter in the other.  Crossings and turns keep the counts of all letters, and a vertex changes
all of them by `1` or all by `-1`; so the morphisms that change all counts by `k` at each nonzero
entry form a grading of the category of coloured strands by the integers.

## Main definitions

* `SLnSkein.signCount`: the signed counts of the letters at an index of a word.
* `SLnSkein.shiftClass k`: the morphisms that change all counts by `k`.

## Main results

* `SLnSkein.isRibbonGrading_shiftClass`: these classes form a grading.
* `SLnSkein.shiftClass_vertexInHom`: a vertex.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ}

namespace RMat

/-- At every nonzero entry the weights rise by `k` in all coordinates. -/
def Shifts {X Y : RMat R} (P : X.ι → Fin n → ℤ) (Q : Y.ι → Fin n → ℤ) (k : ℤ) (f : X ⟶ Y) :
    Prop :=
  ∀ i j, f i j ≠ 0 → ∀ l, Q j l = P i l + k

variable {X Y Z X' Y' : RMat R} {P : X.ι → Fin n → ℤ} {Q : Y.ι → Fin n → ℤ}
  {U : Z.ι → Fin n → ℤ} {P' : X'.ι → Fin n → ℤ} {Q' : Y'.ι → Fin n → ℤ}

/-- The matrix of a map that keeps the weights. -/
theorem Shifts.perm (e : X.ι → Y.ι) (h : ∀ i l, Q (e i) l = P i l) :
    Shifts P Q 0 (RMat.perm e) := fun i j hij l => by
  by_cases he : e i = j
  · rw [← he, h, add_zero]
  · exact absurd (if_neg he) hij

/-- An identity keeps the weights. -/
theorem Shifts.id (P : X.ι → Fin n → ℤ) : Shifts P P 0 (𝟙 X) := by
  rw [← perm_id]
  exact .perm _ fun _ _ => rfl

/-- Shifts add in composites. -/
theorem Shifts.comp {a b : ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Shifts P Q a f)
    (hg : Shifts Q U b g) : Shifts P U (a + b) (f ≫ g) := fun i k hik l => by
  rw [comp_apply] at hik
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hik
  rw [hg j k (right_ne_zero_of_mul hj) l, hf i j (left_ne_zero_of_mul hj) l, add_assoc]

/-- Shifts add in tensor products. -/
theorem Shifts.tensor {a b : ℤ} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : Shifts P Q a f)
    (hg : Shifts P' Q' b g) :
    Shifts (X := X ⊗ X') (Y := Y ⊗ Y') (fun p l => P p.1 l + P' p.2 l)
      (fun q l => Q q.1 l + Q' q.2 l) (a + b) (f ⊗ₘ g) := fun p q hpq l => by
  rw [tensorHom_def', kron_apply] at hpq
  show Q q.1 l + Q' q.2 l = P p.1 l + P' p.2 l + (a + b)
  rw [hf _ _ (left_ne_zero_of_mul hpq) l, hg _ _ (right_ne_zero_of_mul hpq) l]
  ring

/-- A left whiskering that keeps the weights. -/
theorem Shifts.whiskerLeft {W : RMat R} (T : W.ι → Fin n → ℤ) {f : X ⟶ Y}
    (hf : Shifts P Q 0 f) :
    Shifts (X := W ⊗ X) (Y := W ⊗ Y) (fun p l => T p.1 l + P p.2 l)
      (fun q l => T q.1 l + Q q.2 l) 0 (W ◁ f) :=
  (Shifts.id T).tensor hf

/-- A right whiskering that keeps the weights. -/
theorem Shifts.whiskerRight {f : X ⟶ Y} (hf : Shifts P Q 0 f) {W : RMat R}
    (T : W.ι → Fin n → ℤ) :
    Shifts (X := X ⊗ W) (Y := Y ⊗ W) (fun p l => P p.1 l + T p.2 l)
      (fun q l => Q q.1 l + T q.2 l) 0 (f ▷ W) :=
  hf.tensor (Shifts.id T)

/-- A multiple keeps the shift. -/
theorem Shifts.smul {a : ℤ} (c : R) {f : X ⟶ Y} (hf : Shifts P Q a f) :
    Shifts P Q a (c • f) := fun i j hij => by
  rw [smul_apply] at hij
  exact hf i j (right_ne_zero_of_mul hij)

/-- The inverse of an isomorphism that keeps the weights keeps them. -/
theorem Shifts.inv {e : X ≅ Y} (he : Shifts P Q 0 e.hom) : Shifts Q P 0 e.inv := by
  classical
  let g : Y ⟶ X := fun j i => if P i = Q j then e.inv j i else 0
  have h' : e.hom ≫ g = 𝟙 X := RMat.hom_ext fun i i' => by
    have hterm : ∀ j, e.hom i j * g j i' =
        if P i' = P i then e.hom i j * e.inv j i' else 0 := by
      intro j
      by_cases hz : e.hom i j = 0
      · simp [hz]
      · have hQ : Q j = P i := funext fun l => by rw [he i j hz l, add_zero]
        show e.hom i j * (if P i' = Q j then e.inv j i' else 0) = _
        rw [hQ, mul_ite, mul_zero]
    refine (comp_apply e.hom g i i').trans ?_
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    by_cases hP : P i' = P i
    · simp only [if_pos hP]
      exact (comp_apply e.hom e.inv i i').symm.trans (congrFun (congrFun e.hom_inv_id i) i')
    · simp only [if_neg hP, Finset.sum_const_zero]
      rw [id_apply, if_neg fun h : i = i' => hP (h ▸ rfl)]
  have h : g = e.inv := (cancel_epi e.hom).1 (h'.trans e.hom_inv_id.symm)
  intro j i hji l
  have hg : g j i ≠ 0 := fun h0 => hji ((congrFun (congrFun h j) i).symm.trans h0)
  by_cases hPQ : P i = Q j
  · rw [hPQ, add_zero]
  · exact absurd (if_neg hPQ) hg

end RMat

open RMat

/-- The signed counts of the letter of one strand. -/
def letterCount (x : Bool) (a l : Fin n) : ℤ :=
  if x then (if l = a then 1 else 0) else -(if l = a.rev then 1 else 0)

/-- **The signed counts of the letters** at an index of a word: a strand with the direction
`true` counts `+1` for its letter, one with the direction `false` `-1` for the conjugate. -/
def signCount (v : Rˣ) : ∀ w : Word Bool,
    ((vectorBraiding (R := R) n v).val w).ι → Fin n → ℤ
  | .unit, _ => 0
  | .gen x, a => letterCount x a
  | .tensor l r, p => fun i => signCount v l p.1 i + signCount v r p.2 i

/-- The number of strands of a word counted with their directions. -/
def signTotal : Word Bool → ℤ
  | .unit => 0
  | .gen x => if x then 1 else -1
  | .tensor l r => signTotal l + signTotal r

variable {v : Rˣ}

/-- The morphisms that change all signed counts by `k` at each nonzero entry. -/
def shiftClass (k : ℤ) : MorphismProperty (VectorCat R n v) :=
  fun X Y f => Shifts (signCount v X.word) (signCount v Y.word) k f.1.1

/-- A positive crossing permutes the letters. -/
theorem rPos_support {a b c d : Fin n} (h : rPos v a b c d ≠ 0) :
    (c = b ∧ d = a) ∨ (c = a ∧ d = b) := by
  by_contra h'
  obtain ⟨h1, h2⟩ := not_or.1 h'
  exact h (rPos_eq_zero v h1 h2)

/-- A negative crossing permutes the letters. -/
theorem rNeg_support {a b c d : Fin n} (h : rNeg v a b c d ≠ 0) :
    (c = b ∧ d = a) ∨ (c = a ∧ d = b) := by
  by_contra h'
  obtain ⟨h1, h2⟩ := not_or.1 h'
  exact h (by rw [rNeg, if_neg h1, if_neg h2, add_zero])

/-- A crossing keeps the counts. -/
theorem shifts_crossing (x y : Bool) :
    Shifts (n := n) (signCount v (.tensor (.gen x) (.gen y)))
      (signCount v (.tensor (.gen y) (.gen x))) 0 (crossing v x y).hom := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h l
  show letterCount y c l + letterCount x d l = letterCount x a l + letterCount y b l + 0
  rw [add_zero]
  change pairMat (crossWeight v x y) (a, b) (c, d) ≠ 0 at h
  by_cases hxy : x = y
  · subst hxy
    have h' : rPos v a b c d ≠ 0 := by simpa [pairMat, crossWeight] using h
    rcases rPos_support h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact add_comm _ _
    · rfl
  · have h' : mixNeg v a b c d ≠ 0 := by simpa [pairMat, crossWeight, hxy] using h
    rcases rNeg_support (right_ne_zero_of_mul h') with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain rfl : c = b := Fin.rev_injective h1
      subst h2
      exact add_comm _ _
    · obtain rfl : d = c.rev := h1.symm
      obtain rfl : a = b.rev := h2
      have hd : ∀ z : Bool, ∀ e : Fin n, letterCount z e l + letterCount (!z) e.rev l = 0 :=
        fun z e => by cases z <;> simp [letterCount]
      obtain rfl : y = !x := Bool.eq_not.2 (Ne.symm hxy)
      have e1 := hd (!x) c
      have e2 := hd x b.rev
      rw [Bool.not_not] at e1
      rw [Fin.rev_rev] at e2
      omega

/-- The associators keep the counts. -/
theorem shifts_associator (a b c : Word Bool) :
    Shifts (signCount v (.tensor (.tensor a b) c)) (signCount v (.tensor a (.tensor b c))) 0
        (α_ ((vectorBraiding (R := R) n v).val a) ((vectorBraiding n v).val b)
          ((vectorBraiding n v).val c)).hom ∧
      Shifts (signCount v (.tensor a (.tensor b c))) (signCount v (.tensor (.tensor a b) c)) 0
        (α_ ((vectorBraiding (R := R) n v).val a) ((vectorBraiding n v).val b)
          ((vectorBraiding n v).val c)).inv :=
  ⟨Shifts.perm _ fun _ _ => (add_assoc _ _ _).symm, Shifts.perm _ fun _ _ => add_assoc _ _ _⟩

/-- The left unitors keep the counts. -/
theorem shifts_leftUnitor (a : Word Bool) :
    Shifts (signCount v (.tensor .unit a)) (signCount v a) 0
        (λ_ ((vectorBraiding (R := R) n v).val a)).hom ∧
      Shifts (signCount v a) (signCount v (.tensor .unit a)) 0
        (λ_ ((vectorBraiding (R := R) n v).val a)).inv :=
  ⟨Shifts.perm _ fun _ _ => (zero_add _).symm, Shifts.perm _ fun _ _ => zero_add _⟩

/-- The right unitors keep the counts. -/
theorem shifts_rightUnitor (a : Word Bool) :
    Shifts (signCount v (.tensor a .unit)) (signCount v a) 0
        (ρ_ ((vectorBraiding (R := R) n v).val a)).hom ∧
      Shifts (signCount v a) (signCount v (.tensor a .unit)) 0
        (ρ_ ((vectorBraiding (R := R) n v).val a)).inv :=
  ⟨Shifts.perm _ fun _ _ => (add_zero _).symm, Shifts.perm _ fun _ _ => add_zero _⟩

/-- The exchanges of a word and a strand keep the counts. -/
theorem shifts_braidR : ∀ (u : Word Bool) (a : Bool),
    Shifts (signCount v (.tensor u (.gen a))) (signCount v (.tensor (.gen a) u)) 0
      ((vectorBraiding (R := R) n v).braidR u a).hom
  | .unit, a => (shifts_leftUnitor (.gen a)).1.comp (shifts_rightUnitor (.gen a)).2
  | .gen c, a => shifts_crossing c a
  | .tensor l r, a => (shifts_associator l r (.gen a)).1.comp
      (((shifts_braidR r a).whiskerLeft (signCount v l)).comp
        ((shifts_associator l (.gen a) r).2.comp
          (((shifts_braidR l a).whiskerRight (signCount v r)).comp
            (shifts_associator (.gen a) l r).1)))

/-- The braidings of words keep the counts. -/
theorem shifts_braid : ∀ u w : Word Bool,
    Shifts (signCount v (.tensor u w)) (signCount v (.tensor w u)) 0
      ((vectorBraiding (R := R) n v).braid u w).hom
  | u, .unit => (shifts_rightUnitor u).1.comp (shifts_leftUnitor u).2
  | u, .gen a => shifts_braidR u a
  | u, .tensor l r => (shifts_associator u l r).2.comp
      (((shifts_braid u l).whiskerRight (signCount v r)).comp
        ((shifts_associator l u r).1.comp
          (((shifts_braid u r).whiskerLeft (signCount v l)).comp (shifts_associator l r u).2)))

/-- The twists of words keep the counts. -/
theorem shifts_twist : ∀ u : Word Bool,
    Shifts (signCount v u) (signCount v u) 0 ((vectorBraiding (R := R) n v).twist u).hom
  | .unit => Shifts.id _
  | .gen x => (Shifts.id (signCount v (.gen x))).smul _
  | .tensor l r => (shifts_braid l r).comp ((shifts_braid r l).comp
      ((shifts_twist l).tensor (shifts_twist r)))

/-- The turn with its ends on the right keeps the counts. -/
theorem shifts_cupMat (x : Bool) :
    Shifts (n := n) (signCount v .unit) (signCount v (.tensor (.gen x) (.gen !x))) 0
      (cupMat v) := by
  rintro ⟨⟩ ⟨a, b⟩ h l
  obtain rfl : b = a.rev := by_contra fun hb => h (if_neg hb)
  show letterCount x a l + letterCount (!x) a.rev l = 0 + 0
  cases x <;> simp [letterCount]

/-- The turn with its ends on the left keeps the counts. -/
theorem shifts_capMat (x : Bool) :
    Shifts (n := n) (signCount v (.tensor (.gen !x) (.gen x))) (signCount v .unit) 0
      (capMat v) := by
  rintro ⟨a, b⟩ ⟨⟩ h l
  obtain rfl : a = b.rev := by_contra fun hb => h (if_neg hb)
  show (0 : ℤ) = letterCount (!x) b.rev l + letterCount x b l + 0
  cases x <;> simp [letterCount]

/-- The turns of a word keep the counts. -/
theorem shiftClass_pairing : ∀ w : Word Bool,
    shiftClass 0 (@ExactPairing.coevaluation (VectorCat R n v) _ _ ⟨w⟩ ⟨w.dual⟩
        (VectorCat.pairing v w)) ∧
      shiftClass 0 (@ExactPairing.evaluation (VectorCat R n v) _ _ ⟨w⟩ ⟨w.dual⟩
        (VectorCat.pairing v w))
  | .unit => ⟨(shifts_rightUnitor .unit).2, (shifts_rightUnitor .unit).1⟩
  | .gen x => ⟨shifts_cupMat x, shifts_capMat x⟩
  | .tensor l r => by
    obtain ⟨hl, hl'⟩ := shiftClass_pairing l
    obtain ⟨hr, hr'⟩ := shiftClass_pairing r
    refine ⟨?_, ?_⟩
    · change shiftClass 0 (@ExactPairing.coevaluation (VectorCat R n v) _ _ _ _
        (@ExactPairing.tensor (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
          (VectorCat.pairing v l) (VectorCat.pairing v r)))
      rw [@ExactPairing.tensor_coevaluation (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
        (VectorCat.pairing v l) (VectorCat.pairing v r)]
      simp [monoidalComp]
      exact hl.comp (((shifts_leftUnitor l.dual).2.whiskerLeft (signCount v l)).comp
        (((hr.whiskerRight (signCount v l.dual)).whiskerLeft (signCount v l)).comp
          (((shifts_associator r r.dual l.dual).1.whiskerLeft (signCount v l)).comp
            (shifts_associator l r (.tensor r.dual l.dual)).2)))
    · change shiftClass 0 (@ExactPairing.evaluation (VectorCat R n v) _ _ _ _
        (@ExactPairing.tensor (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
          (VectorCat.pairing v l) (VectorCat.pairing v r)))
      rw [@ExactPairing.tensor_evaluation (VectorCat R n v) _ _ ⟨l⟩ ⟨r⟩ ⟨l.dual⟩ ⟨r.dual⟩
        (VectorCat.pairing v l) (VectorCat.pairing v r)]
      simp [monoidalComp]
      exact (shifts_associator r.dual l.dual (.tensor l r)).1.comp
        (((shifts_associator l.dual l r).2.whiskerLeft (signCount v r.dual)).comp
          (((hl'.whiskerRight (signCount v r)).whiskerLeft (signCount v r.dual)).comp
            (((shifts_leftUnitor r).1.whiskerLeft (signCount v r.dual)).comp hr')))

/-- **The classes of shifts form a grading** of the category of coloured strands. -/
theorem isRibbonGrading_shiftClass :
    TangleB.RibbonCat.IsRibbonGrading (VectorCat.twist R n v) (shiftClass (n := n) (v := v)) where
  eqToHom_mem {X Y} e := by
    subst e
    exact Shifts.id _
  comp hf hg := hf.comp hg
  tensor {a b X Y X' Y' f g} hf hg := by
    change Shifts (signCount v (.tensor X.word X'.word)) (signCount v (.tensor Y.word Y'.word))
      (a + b) (f.1 ⊗ₘ g.1).1
    rw [GenBraiding.NatObj.tensorHom_val]
    exact hf.tensor hg
  zero _ _ _ := fun _ _ h => absurd rfl h
  add {a X Y f g} hf hg := fun i j h l => by
    change f.1.1 i j + g.1.1 i j ≠ 0 at h
    by_cases hz : f.1.1 i j = 0
    · exact hg i j (by simpa [hz] using h) l
    · exact hf i j hz l
  associator X Y Z := shifts_associator X.word Y.word Z.word
  leftUnitor X := shifts_leftUnitor X.word
  rightUnitor X := shifts_rightUnitor X.word
  braiding X Y := ⟨shifts_braid X.word Y.word, (shifts_braid X.word Y.word).inv⟩
  pairing X := shiftClass_pairing X.word
  twist X := ⟨shifts_twist X.word, (shifts_twist X.word).inv⟩

/-- The counts of `k` strands of one direction with the letters `f`. -/
theorem signCount_genPow (x : Bool) : ∀ (k : ℕ)
    (p : ((vectorBraiding (R := R) n v).val (genPow x k)).ι) (l : Fin n),
    signCount v (genPow x k) p l = ∑ i, letterCount x (powStates v x k p i) l
  | 0, _, _ => by simp [signCount]
  | k + 1, p, l => by
    rw [Fin.sum_univ_succ, powStates_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← signCount_genPow x k p.2 l]
    rfl

/-- A word with nonzero sign coefficient has each letter once. -/
theorem sum_letterCount (x : Bool) {w : Fin n → Fin n} (hw : Function.Injective w) (l : Fin n) :
    ∑ i, letterCount x (w i) l = if x then 1 else -1 := by
  rw [Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 hw)
    fun a => letterCount x a l]
  cases x
  · simp only [letterCount, Bool.false_eq_true, if_false, Finset.sum_neg_distrib]
    rw [Finset.sum_eq_single l.rev (fun a _ ha => if_neg fun h => ha (by rw [h, Fin.rev_rev]))
      (by simp), Fin.rev_rev, if_pos rfl]
  · simp [letterCount]

/-- A nonzero weight of a vertex has each letter once. -/
theorem injective_of_vertexOut_ne_zero {w : Fin n → Fin n} (h : vertexOut v w ≠ 0) :
    Function.Injective w := by
  by_contra hw
  exact h (by rw [vertexOut, QuantumGroup.FRT.signCoeff_of_not_injective _ hw, mul_zero])

/-- **A sink changes all counts by the opposite of its direction.** -/
theorem shiftClass_vertexInHom (x : Bool) :
    shiftClass (if x then -1 else 1) (VectorCat.vertexInHom (n := n) v x) := fun p q h l => by
  have h' : vertexIn v (powStates v x n p) ≠ 0 := h
  show (0 : ℤ) = signCount v (genPow x n) p l + _
  rw [signCount_genPow, sum_letterCount x
    (injective_of_vertexOut_ne_zero (right_ne_zero_of_mul h'))]
  cases x <;> simp

end SLnSkein
