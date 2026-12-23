import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanExtension
import Canon.Lemmas.StatementNotions.QuantumTorus.Logarithms

/-!
# Logarithms of the images of the `K i` in two punctured discs

Every path of the `D_n`-quiver meets the central column in one vertex of its own, so the exponents
of the images of the `K i` and `K' i` in the two factors of `D_n ⊗ D_n` are part of a basis of the
lattice, and their monomials commute.  Hence the functions of their logarithms can be adjoined to
`D_n ⊗ D_n`: it acts faithfully on a space on which they act too.  The values of the logarithms are
taken in the root lattice, where those of all monomials lie.

## Main results

* `StatementNotions.ClusterRealisation.pathExponent_centralVertex`: the coordinates of the whole
  paths at the central vertices.
* `StatementNotions.ClusterRealisation.exists_logarithm_module_doubleTorus`: the module.
-/

namespace StatementNotions.ClusterRealisation

open QuantumGroup QuantumGroup.ClusterRealisation Cluster Skein

variable {n : ℕ}

/-- The vertex of a path on the central column. -/
def centralVertex (s : Bool) (i : Fin n) : DiscVertex n :=
  pathVertex s i ⟨i + 1, by omega⟩

/-- A whole path meets the central column in its own central vertex alone. -/
theorem pathExponent_centralVertex (s t : Bool) (i j : Fin n) :
    pathExponent s i (2 * (i : ℕ) + 3) (centralVertex t j) = if s = t ∧ i = j then 1 else 0 := by
  have h : ∀ l : Fin (2 * (i : ℕ) + 3), centralVertex t j = pathVertex s i l ↔
      (s = t ∧ i = j) ∧ (l : ℕ) = i + 1 := fun l => by
    have := i.isLt
    have := j.isLt
    have := l.isLt
    rw [centralVertex, pathVertex, pathVertex, dif_pos le_rfl]
    split_ifs with hl
    · simp only [DiscVertex.mk.injEq, TriangleVertex.of.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨rfl, h1, h2, h3⟩
        exact ⟨⟨rfl, by omega⟩, by omega⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩
        exact ⟨rfl, by omega, by omega, by omega⟩
    · simp only [DiscVertex.mk.injEq, TriangleVertex.of.injEq, Fin.ext_iff]
      constructor
      · rintro ⟨-, h1, h2, h3⟩
        omega
      · rintro ⟨⟨rfl, h1⟩, h2⟩
        omega
  rw [pathExponent, Finset.sum_apply, Finset.filter_true_of_mem fun l _ => l.isLt]
  simp only [Pi.single_apply, h]
  split_ifs with c
  · simp only [c, and_self, true_and]
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩] <;> simp +contextual [Fin.ext_iff, c]
  · simp [c]

/-- The whole path of the image of `K i` (`false`) or `K' i` (`true`). -/
def wholePath : Bool → Fin n → DiscVertex n → ℤ
  | false => exponentK
  | true => exponentK'

/-- The central vertex on the path of the image of `K i` or `K' i`. -/
def wholePathCentre (p : Bool) (i : Fin n) : DiscVertex n :=
  centralVertex p (if p then i.rev else i)

/-- The coordinates of the whole paths at the central vertices. -/
theorem wholePath_centre (p p' : Bool) (i i' : Fin n) :
    wholePath p i (wholePathCentre p' i') = if p = p' ∧ i = i' then 1 else 0 := by
  have h : wholePath p i (wholePathCentre p' i') =
      if p = p' ∧ (if p then i.rev else i) = (if p' then i'.rev else i') then 1 else 0 := by
    cases p <;> exact pathExponent_centralVertex _ _ _ _
  rw [h]
  cases p <;> cases p' <;> simp

/-- The whole paths pair with an exponent through the Cartan matrix at its weight, up to sign. -/
theorem form_wholePath (p : Bool) (i : Fin n) (x : DiscVertex n → ℤ) :
    quiverForm (discMatrix n) (wholePath p i) x =
      ∑ l, CartanMatrix.A n i l * (if p then -pathWeight n x l else pathWeight n x l) := by
  cases p
  · exact form_exponentK_eq x i
  · simp only [if_true, mul_neg, Finset.sum_neg_distrib]
    exact form_exponentK'_eq x i

/-- The whole paths have no weight. -/
theorem pathWeight_wholePath (p : Bool) (i : Fin n) : pathWeight n (wholePath p i) = 0 := by
  cases p
  · exact pathWeight_exponentK i
  · exact pathWeight_exponentK' i

/-- The whole path of the image of `K i` or `K' i` in the first (`false`) or in the second (`true`)
factor of `D_n ⊗ D_n`. -/
def cartanPath (x : Bool × Bool × Fin n) : DiscVertex n ⊕ DiscVertex n → ℤ :=
  if x.1 then Sum.elim 0 (wholePath x.2.1 x.2.2) else Sum.elim (wholePath x.2.1 x.2.2) 0

/-- The shift of the logarithms by an exponent, in coordinates of the root lattice. -/
noncomputable def logarithmShift (n : ℕ) :
    (DiscVertex n ⊕ DiscVertex n → ℤ) →+ (Bool × Bool × Fin n → ℤ) where
  toFun a x := (if x.2.1 then -1 else 1) *
    pathWeight n (if x.1 then a ∘ Sum.inr else a ∘ Sum.inl) x.2.2
  map_zero' := by
    ext ⟨f, p, i⟩
    cases f <;> simp [show (0 : DiscVertex n ⊕ DiscVertex n → ℤ) ∘ Sum.inl = 0 from rfl,
      show (0 : DiscVertex n ⊕ DiscVertex n → ℤ) ∘ Sum.inr = 0 from rfl]
  map_add' a b := by
    ext ⟨f, p, i⟩
    cases f <;> simp [Pi.add_comp, mul_add]

/-- The value of a logarithm at a point of the root lattice. -/
def logarithmValue (x : Bool × Bool × Fin n) : (Bool × Bool × Fin n → ℤ) →+ ℤ where
  toFun w := ∑ l, CartanMatrix.A n x.2.2 l * w (x.1, x.2.1, l)
  map_zero' := by simp
  map_add' w w' := by simp [mul_add, Finset.sum_add_distrib]

/-- The shift of a logarithm by an exponent is the exponent of commutation. -/
theorem logarithmValue_logarithmShift (x : Bool × Bool × Fin n)
    (a : DiscVertex n ⊕ DiscVertex n → ℤ) :
    logarithmValue x (logarithmShift n a) = quiverForm (doubleMatrix n) (cartanPath x) a := by
  obtain ⟨f, p, i⟩ := x
  have h : quiverForm (doubleMatrix n) (cartanPath (f, p, i)) a =
      quiverForm (discMatrix n) (wholePath p i) (if f then a ∘ Sum.inr else a ∘ Sum.inl) := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr a]
    cases f
    · exact (form_doubleMatrix _ _ _ _).trans (by simp)
    · exact (form_doubleMatrix _ _ _ _).trans (by simp)
  rw [h, form_wholePath]
  show ∑ l, CartanMatrix.A n i l * ((if p then -1 else 1) *
    pathWeight n (if f then a ∘ Sum.inr else a ∘ Sum.inl) l) = _
  exact Finset.sum_congr rfl fun l _ => by cases p <;> simp

/-- The whole paths do not shift the logarithms. -/
theorem logarithmShift_cartanPath (x : Bool × Bool × Fin n) :
    logarithmShift n (cartanPath x) = 0 := by
  obtain ⟨f, p, i⟩ := x
  ext ⟨f', p', i'⟩
  cases f <;> cases f' <;> simp [logarithmShift, cartanPath, pathWeight_wholePath]

/-- The coordinates of an exponent of `D_n ⊗ D_n` at the central vertices of the whole paths. -/
def centralCoordinates (n : ℕ) :
    (DiscVertex n ⊕ DiscVertex n → ℤ) →+ (Bool × Bool × Fin n → ℤ) where
  toFun a x := a (if x.1 then Sum.inr (wholePathCentre x.2.1 x.2.2)
    else Sum.inl (wholePathCentre x.2.1 x.2.2))
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The whole paths are part of a basis. -/
theorem centralCoordinates_cartanPath (x : Bool × Bool × Fin n) :
    centralCoordinates n (cartanPath x) = Pi.single x 1 := by
  obtain ⟨f, p, i⟩ := x
  ext ⟨f', p', i'⟩
  have h : (if p = p' ∧ i = i' then (1 : ℤ) else 0) =
      (Pi.single (f, p, i) 1 : Bool × Bool × Fin n → ℤ) (f, p', i') := by
    simp [Pi.single_apply, eq_comm]
  cases f <;> cases f'
  · exact (wholePath_centre p p' i i').trans h
  · rw [Pi.single_eq_of_ne (by simp)]
    rfl
  · rw [Pi.single_eq_of_ne (by simp)]
    rfl
  · exact (wholePath_centre p p' i i').trans h

/-- Points of the root lattice separate the combinations of logarithms. -/
theorem eq_zero_of_sum_mul_logarithmValue {c : Bool × Bool × Fin n → ℤ}
    (h : ∀ w, ∑ x, c x * logarithmValue x w = 0) : c = 0 := by
  ext ⟨f, p, i⟩
  refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero (det_cartanA_ne_zero n)
    (v := fun i => c (f, p, i)) (funext fun l => ?_)) i
  refine Eq.trans ?_ (h (Pi.single (f, p, l) 1))
  rw [Fintype.sum_prod_type, Finset.sum_eq_single f, Fintype.sum_prod_type, Finset.sum_eq_single p]
  · show ∑ j, c (f, p, j) * CartanMatrix.A n j l = _
    simp [logarithmValue, Pi.single_apply]
  · intro p' _ hp
    simp [logarithmValue, hp]
  · simp
  · intro f' _ hf
    simp [logarithmValue, hf]
  · simp

/-- **The logarithms of the images of the `K i` and `K' i` in `D_n ⊗ D_n`.** -/
theorem exists_logarithm_module_doubleTorus {k : Type*} [Field k] {v : kˣ}
    (hv : ∀ j : ℕ, 0 < j → (v : k) ^ j ≠ 1) :
    ∃ (T : DoubleTorus k v n →ₐ[k] Module.End k
        ((DiscVertex n ⊕ DiscVertex n → ℤ) × (Bool × Bool × Fin n → ℤ) → k))
      (F : ((Bool × Bool × Fin n → ℤ) → k) →ₐ[k] Module.End k
        ((DiscVertex n ⊕ DiscVertex n → ℤ) × (Bool × Bool × Fin n → ℤ) → k)),
      Function.Injective T ∧ Function.Injective F ∧
      (∀ g a, F g * T (QuantumTorus.e v _ a) =
        T (QuantumTorus.e v _ a) * F fun w => g (w + logarithmShift n a)) ∧
      ∀ x, T (QuantumTorus.e v _ (cartanPath x)) =
        F fun w => (((v ^ 2) ^ logarithmValue x w : kˣ) : k) :=
  exists_logarithm_module (m := centralCoordinates n) hv form_doubleMatrix_swap
    (fun x y => by rw [← logarithmValue_logarithmShift, logarithmShift_cartanPath, map_zero])
    centralCoordinates_cartanPath logarithmShift_cartanPath logarithmValue_logarithmShift
    fun _ => eq_zero_of_sum_mul_logarithmValue

end StatementNotions.ClusterRealisation
