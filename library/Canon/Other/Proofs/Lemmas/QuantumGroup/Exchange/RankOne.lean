import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Moves

/-!
# Rank one maps between sectors

Between two rows of tokens, both along a word `η`, put factors from given summands in given
weights. If the highest weights of the factors at the start and at the end agree up to order and
`η` counts the roots by which both lie below their highest weights, then the algebra in path
coordinates contains, on these vectors, every map of rank one made of a product of coefficients of
monomials in the `E i` and a product of monomials in the `F i` at the highest vectors.

## Main results

* `Canon.WeightRepresentation.Summands.exists_rankOne`
-/

noncomputable section

open Finsupp CategoryTheory
open scoped TensorProduct

namespace Canon

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] {q : kˣ}

namespace WeightRepresentation

open QuantumGroup

variable {Z : WeightRepresentation D.weightLattice q}

/-- Scalars of the vectors of a list multiply. -/
theorem powerVec_smul_list : ∀ (x : List (k × Z.space)) (B A : List Z.space) {n : ℕ},
    n = B.length + (x.length + A.length) →
      powerVec Z n (B ++ (x.map (fun p => p.1 • p.2) ++ A)) =
        (x.map (·.1)).prod • powerVec Z n (B ++ (x.map (·.2) ++ A))
  | [], B, A, n, _ => by simp
  | p :: x, B, A, n, hn => by
    simp only [List.length_cons] at hn
    have h1 := powerVec_smul_list x (B ++ [p.1 • p.2]) A (n := n) (by simp; omega)
    have h2 := powerVec_smul Z B (x.map (·.2) ++ A) p.1 p.2
    rw [show B.length + ((x.map (·.2) ++ A).length + 1) = n by simp; omega] at h2
    simp only [List.append_assoc, List.singleton_append] at h1
    simp only [List.map_cons, List.cons_append, List.prod_cons]
    rw [h1, h2, smul_smul, mul_comm]

/-- Two words with the same sum of roots agree up to order. -/
theorem perm_of_sum_root_eq (hD : D.IsFiniteType) {s t : List I}
    (e : (s.map D.weightLattice.root).sum = (t.map D.weightLattice.root).sum) : s.Perm t := by
  classical
  have key : ∀ (s : List I),
      D.weightLattice.rootHom (s.map fun i => single i (1 : ℤ)).sum =
        (s.map D.weightLattice.root).sum := fun s => by
    induction s with
    | nil => simp
    | cons i s ih => simp [ih, RootDatum.rootHom_single]
  have count : ∀ (s : List I) (i : I),
      ((s.map fun i => single i (1 : ℤ)).sum : I →₀ ℤ) i = s.count i := fun s i => by
    induction s with
    | nil => simp
    | cons j s ih =>
      rcases eq_or_ne j i with rfl | hne
      · simp [ih, add_comm]
      · simp [ih, hne]
  have e' := hD.rootHom_injective ((key s).trans (e.trans (key t).symm))
  refine List.perm_iff_count.2 fun i => ?_
  have := congrArg (fun f : I →₀ ℤ => f i) e'
  simp only [count] at this
  exact_mod_cast this

namespace Summands

variable {R : Type} (S : Summands Z R) (tok : I → R) {P : Type*}

/-- Highest vectors of given summands. -/
def highest (rs : List R) : List (P → Z.space) := rs.map fun r _ => S.topVec r

/-- The highest vectors of a list of summands are marked vectors. -/
theorem highest_eq (rs : List R) :
    (S.highest rs : List (P → Z.space)) = (rs.map Sum.inl).map (S.markVec tok) := by
  simp [highest, markVec, List.map_map, Function.comp_def]

/-- The upper vectors of tokens are marked vectors. -/
theorem tops_eq (s : List I) :
    (S.tops tok s : List (P → Z.space)) = ((s.map tok).map Sum.inl).map (S.markVec tok) := by
  simp [tops, markVec, List.map_map, Function.comp_def]

/-- The lower vectors of tokens are marked vectors. -/
theorem lows_eq (s : List I) :
    (S.lows tok s : List (P → Z.space)) = (s.map Sum.inr).map (S.markVec tok) := by
  simp [lows, markVec, List.map_map, Function.comp_def]

/-- Highest vectors are homogeneous. -/
theorem homog_highest {rs : List R} {x : P → Z.space} (hx : x ∈ S.highest rs) : S.Homog x := by
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
  exact S.homog_topVec r

/-- Highest vectors of isomorphic summands can be exchanged. -/
theorem moves_highest {J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)}
    {c : Z.tensor Z ⟶ Z.tensor Z} {n : ℕ} : ∀ {rs rs' : List R},
      List.Forall₂ (fun r r' => S.wt r = S.wt r') rs rs' → ∀ (B A : List (P → Z.space)),
        n = B.length + (rs.length + A.length) →
          Moves J c n (B ++ (S.highest rs ++ A)) (B ++ (S.highest rs' ++ A))
  | _, _, .nil, B, A, _ => Moves.refl _
  | r :: rs, r' :: rs', .cons e h, B, A, hn => by
    simp only [List.length_cons] at hn
    obtain ⟨f, hf⟩ := (S.isHighest r).desc (S.rep r') (S.top r')
      (e ▸ (S.isHighest r').mem) (S.isHighest r').E_eq_zero
    let g : Z ⟶ Z := S.proj r ≫ f ≫ S.incl r'
    have hg : g.toLinearMap (S.topVec r) = S.topVec r' := by
      simp [g, topVec, S.proj_incl, hf]
    have h1 : Moves J c n (B ++ (S.highest (r :: rs) ++ A))
        (B ++ (fun _ => S.topVec r') :: (S.highest rs ++ A)) := by
      refine ⟨_, Algebra.subset_adjoin (Or.inr (Or.inl ⟨g, (S.highest rs ++ A).length,
        by simp [highest]; omega, rfl⟩)), fun p => ?_⟩
      have := powerSingle_powerVec g ((S.highest rs ++ A).map fun x : P → Z.space => x p)
        (S.topVec r) (B.map fun x : P → Z.space => x p) (n := n) (by simp [highest]; omega)
        (by simp [highest]; omega)
      simp only [List.length_map, hg] at this
      simpa [highest] using this
    refine h1.trans ?_
    have h2 : Moves J c n _ _ := moves_highest h (B ++ [fun _ => S.topVec r']) A (by simp; omega)
    simpa [highest] using h2

variable (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
  {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k}
  (h : IsHighest L l v φ) {n : ℕ} (hd : Z.IsDeep n l)
  {κ : (I → ℤ) → (I → ℤ) → kˣ} {c : Z.tensor Z ⟶ Z.tensor Z} (hc : IsRMatrixBraiding κ c)
  {J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)}
  (hJ : ∀ m < n, IsFusion L (Z.tensorPower m) Z l φ (J m))
  (htok : ∀ i, S.wt (tok i) i = 1)

/-- Tokens along `η` on both sides of a list of vectors, the last factor first. -/
def between (η : List I) (xs : List Z.space) : List Z.space :=
  η.map (fun i => S.topVec (tok i)) ++ (xs ++ η.map fun i => S.topVec (tok i))

include hD hq h hd hc hJ htok

/-- Every product of coefficients times every product of monomials at the highest vectors is, on
the vectors between two rows of tokens, an element of the algebra. -/
theorem exists_rankOne {m m' : ℕ} (r : Fin m → R) (ν : Fin m → I → ℤ) (s : Fin m → List I)
    (hs : ∀ j, ν j + ((s j).map D.weightLattice.root).sum = S.wt (r j))
    (r' : Fin m' → R) (t : Fin m' → List I)
    (hwt : ((List.ofFn r).map S.wt).Perm ((List.ofFn r').map S.wt))
    {η : List I} (hsη : ((List.ofFn s).flatten).Perm η) (htη : ((List.ofFn t).flatten).Perm η)
    (hn : n = η.length + (m + η.length)) :
    ∃ a ∈ pathAlgebra J c n, ∀ u : ∀ j, (S.rep (r j)).weightSpace (ν j),
      a (powerVec Z n (S.between tok η (List.ofFn fun j => (S.incl (r j)).toLinearMap (u j)))) =
        (∏ j, S.coeff (r j) ((S.rep (r j)).monomialE (s j) (u j))) •
          powerVec Z n (S.between tok η
            (List.ofFn fun j => Z.monomialF (t j) (S.topVec (r' j)))) := by
  classical
  obtain ⟨rs, hrs, hperm⟩ : ∃ rs, List.Forall₂ (fun a b => S.wt a = S.wt b) (List.ofFn r) rs ∧
      rs.Perm (List.ofFn r') := by
    obtain ⟨l', h₁, h₂⟩ : ∃ l', List.Forall₂ (fun w a => w = S.wt a) ((List.ofFn r).map S.wt) l' ∧
        l'.Perm (List.ofFn r') := List.perm_comp_forall₂ hwt
          (List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun a _ => rfl))
    exact ⟨l', List.forall₂_map_left_iff.1 h₁, h₂⟩
  set sf := (List.ofFn s).flatten
  set tf := (List.ofFn t).flatten
  have hm : m = m' := by simpa using hwt.length_eq
  let Q := ∀ j, (S.rep (r j)).weightSpace (ν j)
  let x : Fin m → (Q → Z.space) := fun j u => (S.incl (r j)).toLinearMap (u j)
  have hx : ∀ y ∈ List.ofFn x, S.Homog y := fun y hy => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    exact ⟨r j, ν j, fun u => ⟨_, (u j).2, rfl⟩⟩
  have hraised : ∀ j (u : Q), Z.monomialE (s j) (x j u) =
      S.coeff (r j) ((S.rep (r j)).monomialE (s j) (u j)) • S.topVec (r j) := fun j u => by
    rw [← (map_monomial (S.incl (r j)) (s j) _).1, topVec, ← map_smul]
    congr 1
    exact (S.isHighest (r j)).eq_smul_top hD (hs j ▸ (S.rep (r j)).monomialE_mem (s j) (u j).2)
  let X : List ((Q → Z.space) × List I) := List.ofFn fun j => (x j, s j)
  have hXflat : X.flatMap (·.2) = sf := by
    simp [X, sf, List.flatMap_def, List.map_ofFn, Function.comp_def]
  have hX1 : X.map (·.1) = List.ofFn x := by simp [X, List.map_ofFn, Function.comp_def]
  -- reorder the tokens on the right along the words of the coefficients, and raise
  have hlen : sf.length = η.length := hsη.length_eq
  have hlen' : tf.length = η.length := htη.length_eq
  have m1 : Moves J c n (S.tops tok η ++ (List.ofFn x ++ S.tops tok η))
      (S.tops tok sf ++ (List.ofFn x ++ S.tops tok η)) := by
    have := S.moves_perm tok hD hq h hd hc hJ htok
      ((hsη.symm.map tok).map (Sum.inl : R → R ⊕ I)) []
      (List.ofFn x ++ S.tops tok η : List (Q → Z.space))
      (by simp [tops]; omega) (fun y hy => by
        rcases List.mem_append.1 hy with hy | hy
        · exact hx y hy
        · exact S.homog_tops tok hy)
    simpa [tops_eq] using this
  have m2 : Moves J c n (S.tops tok sf ++ (List.ofFn x ++ S.tops tok η))
      (List.ofFn (fun j p => Z.monomialE (s j) (x j p)) ++ (S.lows tok sf ++ S.tops tok η)) := by
    have := S.moves_raise tok hD hq h hd hc hJ htok X [] [] (S.tops tok η)
      (by rw [hXflat]; simp [X, tops]; omega)
      (fun y hy => by
        rw [hX1, List.nil_append, List.mem_append] at hy
        rcases hy with hy | hy
        · exact hx y hy
        · exact S.homog_tops tok hy)
      (fun y hy p j => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
        rw [hraised, map_smul, E_topVec, smul_zero])
    rw [hXflat, hX1] at this
    simpa [X, List.map_ofFn, Function.comp_def] using this
  obtain ⟨a, ha, h12⟩ := m1.trans m2
  -- permute the highest vectors, lower, and reorder
  let Y : List ((Unit → Z.space) × List I) := List.ofFn fun j => ((fun _ => S.topVec (r' j)), t j)
  have hYflat : Y.flatMap (·.2) = tf := by
    simp [Y, tf, List.flatMap_def, List.map_ofFn, Function.comp_def]
  have hY1 : Y.map (·.1) = S.highest (List.ofFn r') := by
    simp [Y, highest, List.map_ofFn, Function.comp_def]
  have m3 : Moves J c n
      (S.highest (List.ofFn r) ++ (S.lows tok sf ++ S.tops tok η) : List (Unit → Z.space))
      (S.highest rs ++ (S.lows tok sf ++ S.tops tok η)) := by
    simpa using S.moves_highest hrs [] (S.lows tok sf ++ S.tops tok η : List (Unit → Z.space))
      (J := J) (c := c) (by simp [lows, tops]; omega)
  have m4 : Moves J c n
      (S.highest rs ++ (S.lows tok sf ++ S.tops tok η) : List (Unit → Z.space))
      (S.tops tok η ++ (S.lows tok tf ++ S.highest (List.ofFn r'))) := by
    have hp : ((rs.map Sum.inl ++ (sf.map Sum.inr ++ (η.map tok).map Sum.inl)) : List (R ⊕ I)).Perm
        ((η.map tok).map Sum.inl ++ (tf.map Sum.inr ++ (List.ofFn r').map Sum.inl)) := by
      refine ((hperm.map _).append ((hsη.trans htη.symm).map _ |>.append
        (List.Perm.refl _))).trans ?_
      exact (List.perm_append_comm.trans (by simpa using (List.perm_append_comm (l₁ := tf.map _)
        (l₂ := (η.map tok).map _)).append_right ((List.ofFn r').map Sum.inl)))
    have := S.moves_perm tok hD hq h hd hc hJ htok hp [] ([] : List (Unit → Z.space))
      (by simp [hrs.length_eq.symm]; omega) (by simp)
    simpa [highest_eq S tok, tops_eq, lows_eq] using this
  have m5 : Moves J c n
      (S.tops tok η ++ (S.lows tok tf ++ S.highest (List.ofFn r')) : List (Unit → Z.space))
      (S.tops tok η ++ (List.ofFn (fun j _ => Z.monomialF (t j) (S.topVec (r' j))) ++
        S.tops tok tf)) := by
    have := S.moves_lower tok hD hq h hd hc hJ htok Y (S.tops tok η) [] []
      (by rw [hYflat]; simp [Y, tops]; omega)
      (fun y hy => by rw [hY1] at hy; simp at hy; exact S.homog_highest hy)
      (fun y hy p j => by
        rw [hY1, List.nil_append] at hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact S.E_topVec i j)
    rw [hYflat, hY1] at this
    simpa [Y, List.map_ofFn, Function.comp_def] using this
  have m6 : Moves J c n
      (S.tops tok η ++ (List.ofFn (fun j _ => Z.monomialF (t j) (S.topVec (r' j))) ++
        S.tops tok tf) : List (Unit → Z.space))
      (S.tops tok η ++ (List.ofFn (fun j _ => Z.monomialF (t j) (S.topVec (r' j))) ++
        S.tops tok η)) := by
    have := S.moves_perm tok hD hq h hd hc hJ htok ((htη.map tok).map (Sum.inl : R → R ⊕ I))
      (S.tops tok η ++ List.ofFn (fun j _ => Z.monomialF (t j) (S.topVec (r' j))))
      ([] : List (Unit → Z.space)) (by simp [tops]; omega) (by simp)
    simpa [tops_eq] using this
  obtain ⟨b, hb, h36⟩ := ((m3.trans m4).trans m5).trans m6
  refine ⟨b * a, mul_mem hb ha, fun u => ?_⟩
  have e1 := h12 u
  have e2 := h36 ()
  simp only [tops, lows, highest, List.map_append, List.map_map, List.map_ofFn,
    Function.comp_def, x] at e1 e2
  simp only [between, Module.End.mul_apply]
  rw [e1]
  have hscal := powerVec_smul_list
    (List.ofFn fun j => (S.coeff (r j) ((S.rep (r j)).monomialE (s j) (u j)), S.topVec (r j))) []
    (sf.map (fun i => S.lowVec (tok i) i) ++ η.map fun i => S.topVec (tok i)) (n := n)
    (by simp; omega)
  simp only [List.map_ofFn, Function.comp_def, List.nil_append, List.prod_ofFn] at hscal
  simp only [← hraised, x] at hscal
  rw [hscal, map_smul, e2]

end Summands

end WeightRepresentation

end Canon
