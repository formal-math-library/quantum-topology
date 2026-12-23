import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Word
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The ring of a vertex

At a vertex of the cube of a braid word the relations of the letters define a graded quotient of the
polynomial ring in the variables of the levels. It is an algebra over the ring of the word without
its first letter. A triangular matrix at the first letter gives the same ring, and a full matrix
gives a free module of rank two.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.LetterRing`: the ring of a vertex.
* `StatementNotions.WebsterWilliamson.Edge.grade`: its parts.
* `StatementNotions.WebsterWilliamson.Edge.incl`: the map from the ring of the shorter word.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exists_incl_eq`,
  `StatementNotions.WebsterWilliamson.Edge.incl_injective`: the triangular matrices.
* `StatementNotions.WebsterWilliamson.Edge.exists_incl_add_eq`,
  `StatementNotions.WebsterWilliamson.Edge.eq_zero_of_incl_add`: the full matrices.
-/

open MvPolynomial Soergel

noncomputable section

namespace StatementNotions.WebsterWilliamson

/-- The value of a weighted homogeneous polynomial at homogeneous elements of a graded algebra. -/
theorem aeval_mem_of_isWeightedHomogeneous {σ K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    {w : σ → ℤ} (G : ℤ → Submodule K B) [SetLike.GradedMonoid G] {g : σ → B}
    (hg : ∀ i, g i ∈ G (w i)) {p : MvPolynomial σ K} {s : ℤ} (hp : IsWeightedHomogeneous w p s) :
    aeval g p ∈ G s := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact (G s).add_mem hp hq
  | monomial d r hr =>
    rw [aeval_monomial, ← Algebra.smul_def]
    refine (G s).smul_mem r ?_
    rw [← hr, Finsupp.weight_apply]
    exact SetLike.prod_pow_mem_graded G (fun i => w i) g (fun i => d i) fun i _ => hg i

namespace Edge

variable (K : Type) [CommRing K] {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The ideal of the relations of the letters at a vertex. -/
def letterIdeal (T : Finset (Fin w.length)) : Ideal (Poly K w) :=
  Ideal.span (relation K w T '' letterIndices w)

/-- The polynomials modulo the relations of the letters at a vertex. -/
abbrev LetterRing (T : Finset (Fin w.length)) : Type := Poly K w ⧸ letterIdeal K T

variable {K} {T : Finset (Fin w.length)}

theorem relation_mem_letterIdeal (a : Fin w.length) (q : Fin n) :
    relation K w T (finProdFinEquiv (a.succ, q)) ∈ letterIdeal K T :=
  Ideal.subset_span ⟨_, mem_letterIndices.2 (Fin.succ_ne_zero a), rfl⟩

theorem letterIdeal_le {J : Ideal (Poly K w)}
    (h : ∀ (a : Fin w.length) q, relation K w T (finProdFinEquiv (a.succ, q)) ∈ J) :
    letterIdeal K T ≤ J := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨⟨a, q⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (mem_letterIndices.1 hb)
  exact h a q

variable (K T) in
/-- The part of degree `s` of the ring of a vertex. -/
def grade (s : ℤ) : Submodule K (LetterRing K T) :=
  (weightedHomogeneousSubmodule K (fun _ => (2 : ℤ)) s).map
    (Ideal.Quotient.mkₐ K (letterIdeal K T)).toLinearMap

instance : SetLike.GradedMonoid (grade K T) where
  one_mem := ⟨1, isWeightedHomogeneous_one K _, rfl⟩
  mul_mem := by
    rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p * q, IsWeightedHomogeneous.mul hp hq, rfl⟩

/-- The variable of a strand at a level. -/
abbrev var (T : Finset (Fin w.length)) (x : Fin (w.length + 1) × Fin n) : LetterRing K T :=
  Ideal.Quotient.mk _ (X x)

theorem var_mem_grade (x : Fin (w.length + 1) × Fin n) : var T x ∈ grade K T 2 :=
  ⟨X x, isWeightedHomogeneous_X K _ x, rfl⟩

theorem algHom_ext {B : Type*} [CommRing B] [Algebra K B] {F F' : LetterRing K T →ₐ[K] B}
    (h : ∀ a q, F (var T (a, q)) = F' (var T (a, q))) : F = F' := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_)
  exact h x.1 x.2

theorem map_mem_of_mem_grade {B : Type*} [CommRing B] [Algebra K B] (G : ℤ → Submodule K B)
    [SetLike.GradedMonoid G] (F : LetterRing K T →ₐ[K] B) (hF : ∀ a q, F (var T (a, q)) ∈ G 2)
    {s : ℤ} {x : LetterRing K T} (hx : x ∈ grade K T s) : F x ∈ G s := by
  obtain ⟨p, hp, rfl⟩ := hx
  have h : F.comp (Ideal.Quotient.mkₐ K (letterIdeal K T)) = aeval fun x => F (var T x) :=
    MvPolynomial.algHom_ext fun x => by simp
  have h' : F (Ideal.Quotient.mkₐ K (letterIdeal K T) p) = aeval (fun x => F (var T x)) p :=
    DFunLike.congr_fun h p
  rw [AlgHom.toLinearMap_apply, h']
  have h₂ : IsWeightedHomogeneous (fun _ => (2 : ℤ)) p s := hp
  exact aeval_mem_of_isWeightedHomogeneous G (g := fun x => F (var T x)) (fun x => hF x.1 x.2) h₂

/-- Relations in the ring of a vertex. -/
theorem var_fst_eq (a : Fin w.length) (h : IsTriangular T a) :
    var (K := K) T (a.castSucc, fst a) = var T (a.succ, fst a) := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 ?_
  simpa [relation_succ, h] using relation_mem_letterIdeal (K := K) (T := T) a (fst a)

theorem var_eq (a : Fin w.length) {q : Fin n} (hq : q ≠ fst a) (hq' : q ≠ snd a) :
    var (K := K) T (a.castSucc, q) = var T (a.succ, q) := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 ?_
  simpa [relation_succ, hq, hq'] using relation_mem_letterIdeal (K := K) (T := T) a q

theorem fst_ne_snd (a : Fin w.length) : fst a ≠ snd a := lo_ne_hi _

theorem var_add_var (a : Fin w.length) :
    var (K := K) T (a.castSucc, fst a) + var T (a.castSucc, snd a) =
      var T (a.succ, fst a) + var T (a.succ, snd a) := by
  refine (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 ?_
  have h := relation_mem_letterIdeal (K := K) (T := T) a (snd a)
  rw [relation_succ, if_neg (fst_ne_snd a).symm, if_pos rfl] at h
  convert h using 1
  ring

theorem var_eq_of_isTriangular (a : Fin w.length) (h : IsTriangular T a) (q : Fin n) :
    var (K := K) T (a.castSucc, q) = var T (a.succ, q) := by
  by_cases hq : q = fst a
  · exact hq ▸ var_fst_eq a h
  by_cases hq' : q = snd a
  · have h₁ := var_add_var (K := K) (T := T) a
    rw [var_fst_eq a h] at h₁
    exact hq' ▸ add_left_cancel h₁
  · exact var_eq a hq hq'

theorem var_fst_mul (a : Fin w.length) :
    (var (K := K) T (a.castSucc, fst a) - var T (a.succ, fst a)) *
      (var T (a.castSucc, snd a) - var T (a.succ, fst a)) = 0 := by
  by_cases h : IsTriangular T a
  · rw [var_fst_eq a h, sub_self, zero_mul]
  refine (Ideal.Quotient.eq_zero_iff_mem).2 ?_
  simpa [relation_succ, h, character] using relation_mem_letterIdeal (K := K) (T := T) a (fst a)

section Cons

variable (l : Fin (n - 1) × Bool) (T : Finset (Fin (l :: w).length))

variable (K w) in
/-- The polynomials in the variables of the later levels. -/
def lift : Poly K w →ₐ[K] Poly K (l :: w) := rename (Prod.map Fin.succ id)

theorem lift_relation (a : Fin w.length) (q : Fin n) :
    lift K w l (relation K w (tail T) (finProdFinEquiv (a.succ, q))) =
      relation K (l :: w) T (finProdFinEquiv (a.succ.succ, q)) := by
  refine (levelEquiv K (w.length + 1) n).injective ?_
  refine Eq.trans ?_ (levelEquiv_relation_succ K l T a q).symm
  have h : ((levelEquiv K (w.length + 1) n).toAlgHom.comp (lift K w l)) =
      (IsScalarTower.toAlgHom K _ (MvPolynomial (Fin n) (Poly K w))) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, lift, rename_X]
    exact levelEquiv_X_succ x.1 x.2
  exact DFunLike.congr_fun h _

variable (K) in
/-- The ring of the later letters in the ring of all letters. -/
def incl : LetterRing K (tail T) →ₐ[K] LetterRing K T :=
  Ideal.quotientMapₐ _ (lift K w l) (letterIdeal_le fun a q => by
    rw [Ideal.mem_comap, lift_relation]
    exact relation_mem_letterIdeal (w := l :: w) _ _)

theorem incl_var (a : Fin (w.length + 1)) (q : Fin n) :
    incl K l T (var (tail T) (a, q)) = var T (a.succ, q) := by
  rw [incl, Ideal.quotient_map_mkₐ, lift, rename_X]
  rfl

theorem incl_mem_grade {s : ℤ} {x : LetterRing K (tail T)} (hx : x ∈ grade K (tail T) s) :
    incl K l T x ∈ grade K T s := by
  refine map_mem_of_mem_grade _ _ (fun a q => ?_) hx
  rw [incl_var]
  exact var_mem_grade _

theorem exists_algHom {B : Type*} [CommRing B] [Algebra K B] (φ : LetterRing K (tail T) →ₐ[K] B)
    (g : Fin n → B) (h₁ : ∀ q, q ≠ lo n l.1 → q ≠ hi n l.1 → g q = φ (var _ (0, q)))
    (h₂ : g (lo n l.1) + g (hi n l.1) = φ (var _ (0, lo n l.1)) + φ (var _ (0, hi n l.1)))
    (h₃ : (g (lo n l.1) - φ (var _ (0, lo n l.1))) * (if IsTriangular (w := l :: w) T 0 then 1 else
      g (hi n l.1) - φ (var _ (0, lo n l.1))) = 0) :
    ∃ F : LetterRing K T →ₐ[K] B, (∀ q, F (var T (0, q)) = g q) ∧ ∀ x, F (incl K l T x) = φ x := by
  let F : Poly K (l :: w) →ₐ[K] B :=
    aeval fun x => Fin.cases (g x.2) (fun a => φ (var (tail T) (a, x.2))) x.1
  have hF : F.comp (lift K w l) = φ.comp (Ideal.Quotient.mkₐ K (letterIdeal K (tail T))) := by
    refine MvPolynomial.algHom_ext fun x => ?_
    rw [AlgHom.comp_apply, lift, rename_X, aeval_X]
    rfl
  refine ⟨Ideal.Quotient.liftₐ _ F fun p hp => ?_, fun q => ?_, fun x => ?_⟩
  · refine letterIdeal_le (J := RingHom.ker F) (fun a q => ?_) hp
    rw [RingHom.mem_ker]
    cases a using Fin.cases with
    | zero =>
      have h4 (q : Fin n) : F (X ((0 : Fin (l :: w).length).castSucc, q)) = g q := aeval_X _ _
      have h5 (q : Fin n) : F (X ((0 : Fin (l :: w).length).succ, q)) = φ (var _ (0, q)) :=
        aeval_X _ _
      have h6 : fst (w := l :: w) 0 = lo n l.1 := rfl
      have h7 : snd (w := l :: w) 0 = hi n l.1 := rfl
      rw [relation_succ, h6, h7]
      split_ifs with hq hT hq'
      · rw [mul_one, map_sub, h4, h5, hq]
        simpa [hT] using h₃
      · rw [character, map_mul, map_sub, map_sub, h4, h5, h4, h5, h6, h7, hq]
        simpa [hT] using h₃
      · rw [map_sub, map_sub, map_add, h4, h4, h5, h5, h₂]
        ring
      · rw [map_sub, h4, h5, h₁ q hq hq', sub_self]
    | succ a =>
      rw [← lift_relation]
      exact (DFunLike.congr_fun hF _).trans ((congrArg φ (Ideal.Quotient.eq_zero_iff_mem.2
        (relation_mem_letterIdeal a q))).trans (map_zero φ))
  · exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (aeval_X _ _)
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hF p

theorem incl_injective : Function.Injective (incl K l T) := by
  obtain ⟨F, -, hF⟩ := exists_algHom l T (AlgHom.id K (LetterRing K (tail T)))
    (fun q => var _ (0, q)) (fun _ _ _ => rfl) rfl (by simp)
  exact Function.LeftInverse.injective hF

variable {l T}

/-- The graded subalgebras with the variables of the later levels and one more variable. -/
theorem mem_of_mem_grade (G : ℤ → Submodule K (LetterRing K T)) [SetLike.GradedMonoid G]
    (h : ∀ (a : Fin (w.length + 1)) (q : Fin n), var T (a.succ, q) ∈ G 2)
    (h' : var T (0, lo n l.1) ∈ G 2) {s : ℤ} {x : LetterRing K T} (hx : x ∈ grade K T s) :
    x ∈ G s := by
  refine map_mem_of_mem_grade G (AlgHom.id K _) (fun a q => ?_) hx
  cases a using Fin.cases with
  | succ a => exact h a q
  | zero =>
    by_cases hq : q = lo n l.1
    · exact hq ▸ h'
    by_cases hq' : q = hi n l.1
    · subst hq'
      have h₁ := var_add_var (K := K) (w := l :: w) (T := T) 0
      rw [← eq_sub_iff_add_eq'] at h₁
      exact h₁ ▸ (G 2).sub_mem ((G 2).add_mem (h 0 _) (h 0 _)) h'
    · exact (var_eq (K := K) (w := l :: w) (T := T) 0 hq hq') ▸ h 0 q

theorem exists_incl_eq (hT : IsTriangular (w := l :: w) T 0) {s : ℤ} {x : LetterRing K T}
    (hx : x ∈ grade K T s) : ∃ y ∈ grade K (tail T) s, incl K l T y = x := by
  let G (s : ℤ) : Submodule K (LetterRing K T) :=
    (grade K (tail T) s).map (incl K l T).toLinearMap
  have : SetLike.GradedMonoid G := {
    one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (incl K l T)⟩
    mul_mem := by
      rintro i j _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
      exact ⟨p * q, SetLike.GradedMul.mul_mem hp hq, map_mul (incl K l T) _ _⟩ }
  have h (a : Fin (w.length + 1)) (q : Fin n) : var T (a.succ, q) ∈ G 2 :=
    ⟨_, var_mem_grade _, incl_var l T a q⟩
  exact mem_of_mem_grade G h ((var_fst_eq (K := K) (w := l :: w) 0 hT).symm ▸ h 0 _) hx

theorem exists_incl_add_eq {s : ℤ} {x : LetterRing K T} (hx : x ∈ grade K T s) :
    ∃ y ∈ grade K (tail T) s, ∃ z ∈ grade K (tail T) (s - 2),
      incl K l T y + var T (0, lo n l.1) * incl K l T z = x := by
  let v : LetterRing K T := var T (0, lo n l.1)
  let G (s : ℤ) : Submodule K (LetterRing K T) :=
    ((grade K (tail T) s).prod (grade K (tail T) (s - 2))).map
      (LinearMap.coprod (incl K l T).toLinearMap
        (LinearMap.mulLeft K v ∘ₗ (incl K l T).toLinearMap))
  have hG {s : ℤ} {x : LetterRing K T} : x ∈ G s ↔ ∃ y ∈ grade K (tail T) s,
      ∃ z ∈ grade K (tail T) (s - 2), incl K l T y + v * incl K l T z = x :=
    ⟨fun ⟨a, ha, h⟩ => ⟨a.1, ha.1, a.2, ha.2, h⟩, fun ⟨y, hy, z, hz, h⟩ => ⟨(y, z), ⟨hy, hz⟩, h⟩⟩
  have hv : v * v = v * incl K l T (var _ (0, lo n l.1) + var _ (0, hi n l.1)) -
      incl K l T (var _ (0, lo n l.1) * var _ (0, hi n l.1)) := by
    have h₁ : (v - var T (1, lo n l.1)) * (var T (0, hi n l.1) - var T (1, lo n l.1)) = 0 :=
      var_fst_mul (w := l :: w) 0
    have h₂ : v + var T (0, hi n l.1) = var T (1, lo n l.1) + var T (1, hi n l.1) :=
      var_add_var (w := l :: w) 0
    have h₃ (q : Fin n) : incl K l T (var _ (0, q)) = var T (1, q) := incl_var l T 0 q
    rw [map_add, map_mul, h₃, h₃]
    linear_combination (v - var T (1, lo n l.1)) * h₂ - h₁
  have : SetLike.GradedMonoid G := {
    one_mem := hG.2 ⟨1, SetLike.GradedOne.one_mem, 0, zero_mem _, by simp⟩
    mul_mem := by
      intro i j a b ha hb
      obtain ⟨y, hy, z, hz, rfl⟩ := hG.1 ha
      obtain ⟨y', hy', z', hz', rfl⟩ := hG.1 hb
      refine hG.2 ⟨y * y' - var _ (0, lo n l.1) * var _ (0, hi n l.1) * (z * z'), ?_,
        y * z' + z * y' + (var _ (0, lo n l.1) + var _ (0, hi n l.1)) * (z * z'), ?_, ?_⟩
      · refine Submodule.sub_mem _ (SetLike.GradedMul.mul_mem hy hy') ?_
        have h := SetLike.GradedMul.mul_mem (SetLike.GradedMul.mul_mem
          (var_mem_grade (T := tail T) (0, lo n l.1)) (var_mem_grade (0, hi n l.1)))
            (SetLike.GradedMul.mul_mem hz hz')
        convert h using 2
        ring
      · rw [show i + j - 2 = 2 + (i - 2 + (j - 2)) by ring]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (SetLike.GradedMul.mul_mem
          (Submodule.add_mem _ (var_mem_grade _) (var_mem_grade _))
            (SetLike.GradedMul.mul_mem hz hz'))
        · convert SetLike.GradedMul.mul_mem hy hz' using 2
          ring
        · convert SetLike.GradedMul.mul_mem hz hy' using 2
          ring
      · simp only [map_add, map_sub, map_mul] at hv ⊢
        linear_combination (-incl K l T z * incl K l T z') * hv }
  refine hG.1 (mem_of_mem_grade G (fun a q => ?_) ?_ hx)
  · exact hG.2 ⟨_, var_mem_grade _, 0, zero_mem _, by rw [map_zero, mul_zero, add_zero, incl_var]⟩
  · exact hG.2 ⟨0, zero_mem _, 1, sub_self (2 : ℤ) ▸ SetLike.GradedOne.one_mem, by simp [v]⟩

theorem eq_zero_of_incl_add (hT : ¬ IsTriangular (w := l :: w) T 0) {y z : LetterRing K (tail T)}
    (h : incl K l T y + var T (0, lo n l.1) * incl K l T z = 0) : y = 0 ∧ z = 0 := by
  let a : LetterRing K (tail T) := var _ (0, lo n l.1)
  let b : LetterRing K (tail T) := var _ (0, hi n l.1)
  let φ : LetterRing K (tail T) →ₐ[K] QuadraticAlgebra (LetterRing K (tail T)) (-(a * b)) (a + b) :=
    IsScalarTower.toAlgHom K _ _
  have hφ (x) : φ x = ⟨x, 0⟩ := rfl
  obtain ⟨F, hF, hF'⟩ := exists_algHom l T φ (fun q => if q = lo n l.1 then ⟨0, 1⟩ else
    if q = hi n l.1 then ⟨a + b, -1⟩ else ⟨var _ (0, q), 0⟩)
      (fun q hq hq' => by simp [hq, hq', hφ]) (by
        ext <;> simp [(lo_ne_hi l.1).symm, hφ, a, b]) (by
        rw [if_neg hT]
        ext <;> simp [(lo_ne_hi l.1).symm, hφ, a, b] <;> ring)
  have h₁ := congrArg F h
  rw [map_add, map_mul, hF, hF', hF', if_pos rfl, map_zero, hφ, hφ] at h₁
  exact ⟨by simpa using congrArg QuadraticAlgebra.re h₁,
    by simpa using congrArg QuadraticAlgebra.im h₁⟩

end Cons

end Edge

end StatementNotions.WebsterWilliamson
