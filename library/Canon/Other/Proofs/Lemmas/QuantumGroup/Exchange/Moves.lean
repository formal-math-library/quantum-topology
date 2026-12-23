import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Path
import Canon.Other.Proofs.Lemmas.QuantumGroup.Exchange.Summands

/-!
# Moving tokens through a tensor power

In path coordinates the operators at single factors, the exchanges at neighbouring factors and the
projections on weights of the first factors generate an algebra. Lines of summands in their two
top weights, called tokens, can be moved in it from right to left through the other factors,
raising or lowering one of them, and tokens and highest vectors can be permuted freely. A family
of lists of vectors is moved to another when one element of the algebra does it for every
parameter.

## Main definitions

* `Canon.WeightRepresentation.pathAlgebra`: the algebra.
* `Canon.WeightRepresentation.Moves`: one element of the algebra sends one family to the other.

## Main results

* `Canon.WeightRepresentation.Summands.moves_raise`, `moves_lower`, `moves_perm`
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

/-- The algebra generated in path coordinates by the exchanges, the endomorphisms of single
factors and the projections on weights of the first factors. -/
def pathAlgebra (J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space))
    (c : Z.tensor Z ⟶ Z.tensor Z) (n : ℕ) :
    Subalgebra k (Module.End k (Z.tensorPower n).space) :=
  Algebra.adjoin k {a | (∃ i, ∃ h : i + 1 < n,
      pathMap J n ∘ₗ a = (powerPair c n i h).toLinearMap ∘ₗ pathMap J n) ∨
    (∃ (g : Z ⟶ Z) (i : ℕ), ∃ h : i < n, a = (powerSingle g n i h).toLinearMap) ∨
    ∃ (m : ℕ) (ν : I → ℤ), m ≤ n ∧ a = prefixProj Z m ν n}

/-- One element of the algebra sends the products of the first family to those of the second. -/
def Moves (J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space))
    (c : Z.tensor Z ⟶ Z.tensor Z) (n : ℕ) {P : Type*} (X Y : List (P → Z.space)) : Prop :=
  ∃ a ∈ pathAlgebra J c n,
    ∀ p, a (powerVec Z n (X.map (· p))) = powerVec Z n (Y.map (· p))

namespace Moves

variable {J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)}
  {c : Z.tensor Z ⟶ Z.tensor Z} {n : ℕ} {P : Type*} {X Y W : List (P → Z.space)}

/-- Every family moves to itself. -/
theorem refl (X : List (P → Z.space)) : Moves J c n X X := ⟨1, one_mem _, fun _ => rfl⟩

/-- Moves can be composed. -/
theorem trans (h : Moves J c n X Y) (h' : Moves J c n Y W) : Moves J c n X W := by
  obtain ⟨a, ha, hX⟩ := h
  obtain ⟨b, hb, hY⟩ := h'
  exact ⟨b * a, mul_mem hb ha, fun p => by rw [Module.End.mul_apply, hX, hY]⟩

end Moves

namespace Summands

variable {R : Type} (S : Summands Z R) {P : Type*}

/-- The family lies in one weight space of one summand. -/
def Homog (x : P → Z.space) : Prop :=
  ∃ r μ, ∀ p, ∃ u ∈ (S.rep r).weightSpace μ, (S.incl r).toLinearMap u = x p

/-- A highest vector of a summand is homogeneous. -/
theorem homog_topVec (r : R) : S.Homog fun _ : P => S.topVec r :=
  ⟨r, S.wt r, fun _ => ⟨_, (S.isHighest r).mem, rfl⟩⟩

/-- A vector below a highest one by a simple root is homogeneous. -/
theorem homog_lowVec (r : R) (i : I) : S.Homog fun _ : P => S.lowVec r i :=
  ⟨r, _, fun _ => ⟨_, (S.rep r).F_mem i _ _ (S.isHighest r).mem, (S.incl r).comm_F i _⟩⟩

/-- The operators `E i` keep vectors homogeneous. -/
theorem Homog.map_E {x : P → Z.space} (h : S.Homog x) (i : I) : S.Homog fun p => Z.E i (x p) := by
  obtain ⟨r, μ, h⟩ := h
  refine ⟨r, μ + D.weightLattice.root i, fun p => ?_⟩
  obtain ⟨u, hu, e⟩ := h p
  exact ⟨_, (S.rep r).E_mem i μ u hu, by rw [(S.incl r).comm_E, e]⟩

/-- The operators `F i` keep vectors homogeneous. -/
theorem Homog.map_F {x : P → Z.space} (h : S.Homog x) (i : I) : S.Homog fun p => Z.F i (x p) := by
  obtain ⟨r, μ, h⟩ := h
  refine ⟨r, μ - D.weightLattice.root i, fun p => ?_⟩
  obtain ⟨u, hu, e⟩ := h p
  exact ⟨_, (S.rep r).F_mem i μ u hu, by rw [(S.incl r).comm_F, e]⟩

/-- Monomials in the `E i` keep vectors homogeneous. -/
theorem Homog.map_monomialE {x : P → Z.space} (h : S.Homog x) :
    ∀ s : List I, S.Homog fun p => Z.monomialE s (x p)
  | [] => by simpa [monomialE] using h
  | i :: s => by simpa [monomialE] using (Homog.map_monomialE h s).map_E S i

/-- Monomials in the `F i` keep vectors homogeneous. -/
theorem Homog.map_monomialF {x : P → Z.space} (h : S.Homog x) :
    ∀ s : List I, S.Homog fun p => Z.monomialF s (x p)
  | [] => by simpa [monomialF] using h
  | i :: s => by simpa [monomialF] using (Homog.map_monomialF h s).map_F S i

/-- The highest weight vectors are killed by every `E j`. -/
theorem E_topVec (r : R) (j : I) : Z.E j (S.topVec r) = 0 := by
  rw [topVec, ← (S.incl r).comm_E, (S.isHighest r).E_eq_zero, map_zero]

/-- The other `E j` kill the vector below a highest weight vector. -/
theorem E_lowVec (r : R) {i j : I} (hji : j ≠ i) : Z.E j (S.lowVec r i) = 0 := by
  have := LinearMap.congr_fun (Z.E_F_ne j i hji) (S.topVec r)
  simp [E_topVec] at this
  exact this

/-- A product of homogeneous families has one weight. -/
theorem exists_weight : ∀ {A : List (P → Z.space)}, (∀ x ∈ A, S.Homog x) →
    ∃ μ, ∀ p, powerVec Z A.length (A.map (· p)) ∈ (Z.tensorPower A.length).weightSpace μ
  | [], _ => ⟨0, fun p => powerVec_mem (μs := []) List.Forall₂.nil⟩
  | x :: A, h => by
    obtain ⟨r, ν, hx⟩ := h x List.mem_cons_self
    obtain ⟨μ, hA⟩ := exists_weight (A := A) fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨μ + ν, fun p => ?_⟩
    obtain ⟨u, hu, e⟩ := hx p
    exact (Z.tensorPower A.length).tmul_mem_tensorWeightSpace Z (hA p)
      (by change x p ∈ _; rw [← e]; exact (S.incl r).map_mem ν u hu)

variable (tok : I → R)

/-- The token `i` in its highest weight, repeated along a word. -/
def tops (s : List I) : List (P → Z.space) := s.map fun i _ => S.topVec (tok i)

/-- The token `i` one root below, repeated along a word. -/
def lows (s : List I) : List (P → Z.space) := s.map fun i _ => S.lowVec (tok i) i

/-- A highest weight vector or a token one root below. -/
def markVec : R ⊕ I → P → Z.space
  | .inl r => fun _ => S.topVec r
  | .inr i => fun _ => S.lowVec (tok i) i

/-- Marked vectors are homogeneous. -/
theorem homog_markVec : ∀ m : R ⊕ I, S.Homog (S.markVec tok m : P → Z.space)
  | .inl r => S.homog_topVec r
  | .inr i => S.homog_lowVec (tok i) i

/-- The upper vectors of tokens are homogeneous. -/
theorem homog_tops {s : List I} {x : P → Z.space} (hx : x ∈ S.tops tok s) : S.Homog x := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact S.homog_topVec _

/-- The lower vectors of tokens are homogeneous. -/
theorem homog_lows {s : List I} {x : P → Z.space} (hx : x ∈ S.lows tok s) : S.Homog x := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact S.homog_lowVec _ _

variable (hD : D.IsFiniteType) (hq : ∀ j : ℕ, 0 < j → q ^ j ≠ 1)
  {L : WeightRepresentation D.weightLattice q} {l : I → ℤ} {v : L.space} {φ : L.space →ₗ[k] k}
  (h : IsHighest L l v φ) {n : ℕ} (hd : Z.IsDeep n l)
  {κ : (I → ℤ) → (I → ℤ) → kˣ} {c : Z.tensor Z ⟶ Z.tensor Z} (hc : IsRMatrixBraiding κ c)
  {J : ∀ m, Module.End k ((Z.tensorPower m).space ⊗[k] Z.space)}
  (hJ : ∀ m < n, IsFusion L (Z.tensorPower m) Z l φ (J m))

include hD hq h hd hJ

/-- A block of the exchange, projected on a summand and a weight, is a move. -/
theorem moves_of_block {B A : List (P → Z.space)} {y z y' z' : P → Z.space}
    (hn : n = B.length + (A.length + 2)) (hA : ∀ x ∈ A, S.Homog x) (s : R) (ρ : I → ℤ)
    (hblock : ∀ μ, (Z.tensorPower A.length).weightSpace μ ≠ ⊥ →
      ∀ (L' : WeightRepresentation D.weightLattice q) (v' : L'.space) (φ' : L'.space →ₗ[k] k),
        IsHighest L' (l + μ) v' φ' → ∀ J' : Module.End k (Z.space ⊗[k] Z.space),
          IsFusion L' Z Z (l + μ) φ' J' → ∃ e : k, e ≠ 0 ∧ ∀ p,
            ∃ w, J' w = c.toLinearMap (J' (y p ⊗ₜ z p)) ∧
              (S.line s ρ).rTensor Z.space w = e • (z' p ⊗ₜ[k] y' p)) :
    Moves J c n (B ++ z :: y :: A) (B ++ y' :: z' :: A) := by
  obtain ⟨μ, hAμ⟩ := S.exists_weight hA
  have hins : ∀ (p : P) (z₀ y₀ : P → Z.space),
      powerVec Z n ((B ++ z₀ :: y₀ :: A).map (· p)) =
        pairInsert Z n (B.map (· p)) (A.map (· p)) (y₀ p ⊗ₜ z₀ p) := fun p z₀ y₀ => by
    simpa using (pairInsert_tmul Z (B.map (· p)) (A.map (· p)) (y₀ p) (z₀ p) (n := n)
      (by simpa using hn)).symm
  by_cases hμ : (Z.tensorPower A.length).weightSpace μ = ⊥
  · refine ⟨0, zero_mem _, fun p => ?_⟩
    have hA0 : powerVec Z A.length (A.map (· p)) = 0 := (Submodule.mem_bot k).1 (hμ ▸ hAμ p)
    have hzero : ∀ (B' : List Z.space) {m}, m = B'.length + (A.length + 2) → ∀ t,
        pairInsert Z m B' (A.map (· p)) t = 0 := by
      intro B'
      induction B' with
      | nil =>
        intro m hm t
        obtain rfl : m = A.length + 2 := by simpa using hm
        rw [pairInsert_nil, hA0, TensorProduct.zero_tmul, map_zero]
        rfl
      | cons b B' ih =>
        intro m hm t
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
        simp only [List.length_cons] at hm
        rw [pairInsert_cons, ih (by omega)]
        exact TensorProduct.zero_tmul _ _
    rw [LinearMap.zero_apply, hins, hzero _ (by simpa using hn)]
  have hi : A.length + 1 < n := by omega
  obtain ⟨L', v', φ', h'⟩ :=
    exists_isHighest (q := q) hD hq ((hd.step A.length (by omega)).isDominant μ hμ)
  obtain ⟨J', hJ'⟩ := h'.exists_isFusion hD hq (hd.inner A.length hi μ hμ)
  obtain ⟨e, he, hw⟩ := hblock μ hμ L' v' φ' h' J' hJ'
  let Φ := LinearEquiv.ofBijective (pathMap J n) (IsDeep.pathMap_bijective J hD hq h hd hJ le_rfl)
  let T := Φ.symm.toLinearMap ∘ₗ (powerPair c n A.length hi).toLinearMap ∘ₗ pathMap J n
  let g := S.proj s ≫ S.incl s
  let G := (powerSingle g n A.length (by omega)).toLinearMap
  let Q := prefixProj Z (A.length + 1) (μ + ρ) n
  have hT : T ∈ pathAlgebra J c n := Algebra.subset_adjoin (Or.inl ⟨A.length, hi,
    LinearMap.ext fun x => Φ.apply_symm_apply _⟩)
  have hG : G ∈ pathAlgebra J c n :=
    Algebra.subset_adjoin (Or.inr (Or.inl ⟨g, A.length, by omega, rfl⟩))
  have hQ : Q ∈ pathAlgebra J c n :=
    Algebra.subset_adjoin (Or.inr (Or.inr ⟨A.length + 1, μ + ρ, by omega, rfl⟩))
  refine ⟨e⁻¹ • (Q * G * T), Subalgebra.smul_mem _ (mul_mem (mul_mem hQ hG) hT) _, fun p => ?_⟩
  obtain ⟨w, hw, hline⟩ := hw p
  have hn' : n = (B.map (· p)).length + ((A.map (· p)).length + 2) := by simpa using hn
  have hTw : T (powerVec Z n ((B ++ z :: y :: A).map (· p))) =
      pairInsert Z n (B.map (· p)) (A.map (· p)) w := by
    refine Φ.injective ((Φ.apply_symm_apply _).trans ?_)
    have hAp : powerVec Z (A.map fun x : P → Z.space => x p).length (A.map (· p)) ∈
        (Z.tensorPower (A.map fun x : P → Z.space => x p).length).weightSpace μ := by
      rw [List.length_map]; exact hAμ p
    have := IsDeep.pathMap_powerPair J hD hq h hd hJ c hAp (by rwa [List.length_map]) h' hJ' hw
      (B.map (· p)) hn' le_rfl (by rw [List.length_map]; exact hi)
    simp only [List.map_append, List.map_cons]
    simp only [List.length_map] at this
    exact this
  have hQG : ∀ t, Q (G (pairInsert Z n (B.map (· p)) (A.map (· p)) t)) =
      pairInsert Z n (B.map (· p)) (A.map (· p)) ((S.line s ρ).rTensor Z.space t) := by
    refine fun t => LinearMap.congr_fun (f := Q ∘ₗ G ∘ₗ pairInsert Z n _ _)
      (g := pairInsert Z n _ _ ∘ₗ (S.line s ρ).rTensor Z.space)
      (TensorProduct.ext' fun a b => ?_) t
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul]
    have key : ∀ x, pairInsert Z n (B.map (· p)) (A.map (· p)) (x ⊗ₜ b) =
        powerVec Z n ((B.map (· p) ++ [b]) ++ x :: A.map (· p)) := fun x => by
      simpa using pairInsert_tmul Z (B.map (· p)) (A.map (· p)) x b (n := n) hn'
    rw [key, key]
    have hlen : (A.map (· p)).length = A.length := List.length_map _
    have e1 := powerSingle_powerVec g (A.map (· p)) a (B.map (· p) ++ [b])
      (n := n) (by simp; omega) (by rw [hlen]; omega)
    simp only [hlen] at e1
    rw [show G _ = _ from e1]
    have e2 := prefixProj_powerVec (A := A.map (· p)) (μ := μ) (by rw [hlen]; exact hAμ p)
      (g.toLinearMap a) ρ (B.map (· p) ++ [b]) (n := n) (by simp; omega)
    simp only [hlen] at e2
    exact e2
  rw [LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply, hTw, hQG, hline, map_smul,
    smul_smul, inv_mul_cancel₀ he, one_smul, hins]

include hc

variable (htok : ∀ i, S.wt (tok i) i = 1) {B A : List (P → Z.space)} {y : P → Z.space}

omit htok in
/-- A highest line moves left past a homogeneous family. -/
theorem moves_pass (s : R) (hn : n = B.length + (A.length + 2)) (hA : ∀ x ∈ A, S.Homog x)
    (hy : S.Homog y) :
    Moves J c n (B ++ (fun _ => S.topVec s) :: y :: A) (B ++ y :: (fun _ => S.topVec s) :: A) := by
  refine S.moves_of_block hD hq h hd hJ hn hA s (S.wt s) fun μ hμ L' v' φ' h' J' hJ' => ?_
  obtain ⟨r, ν, hy⟩ := hy
  obtain ⟨e, he, hw⟩ := S.exists_pass hD (r := r) (s := s) hq h'
    (hd.inner A.length (by omega) μ hμ) hc hJ' (μ := ν)
  refine ⟨e, he, fun p => ?_⟩
  obtain ⟨u, hu, e'⟩ := hy p
  rw [← e']
  exact hw u hu

include htok

/-- A token moving left becomes the line below and raises. -/
theorem moves_step_raise (i : I) (hn : n = B.length + (A.length + 2))
    (hA : ∀ x ∈ A, S.Homog x) (hy : S.Homog y) :
    Moves J c n (B ++ (fun _ => S.topVec (tok i)) :: y :: A)
      (B ++ (fun p => Z.E i (y p)) :: (fun _ => S.lowVec (tok i) i) :: A) := by
  refine S.moves_of_block hD hq h hd hJ hn hA (tok i) (S.wt (tok i) - D.weightLattice.root i)
    fun μ hμ L' v' φ' h' J' hJ' => ?_
  obtain ⟨r, ν, hy⟩ := hy
  obtain ⟨e, he, hw⟩ := S.exists_raise hD (r := r) (s := tok i) hq h'
    (hd.inner A.length (by omega) μ hμ) hc hJ' (μ := ν) (htok i) (hd.pos A.length (by omega) μ hμ i)
  refine ⟨e, he, fun p => ?_⟩
  obtain ⟨u, hu, e'⟩ := hy p
  rw [← e', ← (S.incl r).comm_E]
  exact hw u hu

/-- A token below moving left becomes highest and lowers. -/
theorem moves_step_lower (i : I) (hn : n = B.length + (A.length + 2))
    (hA : ∀ x ∈ A, S.Homog x) (hy : S.Homog y) :
    Moves J c n (B ++ (fun _ => S.lowVec (tok i) i) :: y :: A)
      (B ++ (fun p => Z.F i (y p)) :: (fun _ => S.topVec (tok i)) :: A) := by
  refine S.moves_of_block hD hq h hd hJ hn hA (tok i) (S.wt (tok i))
    fun μ hμ L' v' φ' h' J' hJ' => ?_
  obtain ⟨r, ν, hy⟩ := hy
  by_cases hν : (S.rep r).weightSpace ν = ⊥
  · refine ⟨1, one_ne_zero, fun p => ⟨0, ?_⟩⟩
    obtain ⟨u, hu, e'⟩ := hy p
    rw [hν, Submodule.mem_bot] at hu
    simp [← e', hu]
  have hν' : Z.weightSpace ν ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hν
    exact (Submodule.ne_bot_iff _).2 ⟨_, (S.incl r).map_mem ν u hu,
      fun e => hu0 (S.incl_injective r (e.trans (map_zero _).symm))⟩
  have hpos := hd.pos (A.length + 1) (by omega) (μ + ν) (tensor_weightSpace_ne_bot hμ hν') i
  simp only [Pi.add_apply] at hpos
  obtain ⟨e, he, hw⟩ := S.exists_lower hD (r := r) (s := tok i) hq h'
    (hd.inner A.length (by omega) μ hμ) hc hJ' (μ := ν) (htok i)
    (by simp only [Pi.add_apply]; omega)
  refine ⟨e, he, fun p => ?_⟩
  obtain ⟨u, hu, e'⟩ := hy p
  rw [← e', ← (S.incl r).comm_F]
  exact hw u hu

/-- A token below moves left past a family killed by its `E i`. -/
theorem moves_step_swap (i : I) (hn : n = B.length + (A.length + 2))
    (hA : ∀ x ∈ A, S.Homog x) (hy : S.Homog y) (hE : ∀ p, Z.E i (y p) = 0) :
    Moves J c n (B ++ (fun _ => S.lowVec (tok i) i) :: y :: A)
      (B ++ y :: (fun _ => S.lowVec (tok i) i) :: A) := by
  refine S.moves_of_block hD hq h hd hJ hn hA (tok i) (S.wt (tok i) - D.weightLattice.root i)
    fun μ hμ L' v' φ' h' J' hJ' => ?_
  obtain ⟨r, ν, hy⟩ := hy
  by_cases hν : (S.rep r).weightSpace ν = ⊥
  · refine ⟨1, one_ne_zero, fun p => ⟨0, ?_⟩⟩
    obtain ⟨u, hu, e'⟩ := hy p
    rw [hν, Submodule.mem_bot] at hu
    simp [← e', hu]
  have hν' : Z.weightSpace ν ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hν
    exact (Submodule.ne_bot_iff _).2 ⟨_, (S.incl r).map_mem ν u hu,
      fun e => hu0 (S.incl_injective r (e.trans (map_zero _).symm))⟩
  have hpos := hd.pos (A.length + 1) (by omega) (μ + ν) (tensor_weightSpace_ne_bot hμ hν') i
  simp only [Pi.add_apply] at hpos
  obtain ⟨e, he, hw⟩ := S.exists_swap hD (r := r) (s := tok i) hq h'
    (hd.inner A.length (by omega) μ hμ) hc hJ' (μ := ν) (htok i) (hd.pos A.length (by omega) μ hμ i)
    (by simp only [Pi.add_apply]; omega)
  refine ⟨e, he, fun p => ?_⟩
  obtain ⟨u, hu, e'⟩ := hy p
  have hEu : (S.rep r).E i u = 0 := S.incl_injective r (by
    rw [(S.incl r).comm_E, e', hE p, map_zero])
  rw [← e']
  exact hw u hu hEu

omit htok in
/-- A highest line moves left through a row. -/
theorem moves_row_pass (s : R) : ∀ (Q : List (P → Z.space)) (B A : List (P → Z.space)),
    n = B.length + (Q.length + (A.length + 1)) → (∀ x ∈ Q ++ A, S.Homog x) →
      Moves J c n (B ++ (fun _ => S.topVec s) :: (Q ++ A))
        (B ++ (Q ++ (fun _ => S.topVec s) :: A))
  | [], B, A, _, _ => Moves.refl _
  | x :: Q, B, A, hn, hA => by
    simp only [List.length_cons] at hn
    refine (S.moves_pass hD hq h hd hc hJ (B := B) (A := Q ++ A) s (y := x) (by simp; omega)
      (fun y hy => hA y (List.mem_cons_of_mem _ hy)) (hA x List.mem_cons_self)).trans ?_
    have := moves_row_pass s Q (B ++ [x]) A (by simp; omega)
      (fun y hy => hA y (List.mem_cons_of_mem _ hy))
    simpa using this

/-- A token below moves left through a row killed by its `E i`. -/
theorem moves_row_swap (i : I) : ∀ (Q : List (P → Z.space)) (B A : List (P → Z.space)),
    n = B.length + (Q.length + (A.length + 1)) → (∀ x ∈ Q ++ A, S.Homog x) →
      (∀ x ∈ Q, ∀ p, Z.E i (x p) = 0) →
      Moves J c n (B ++ (fun _ => S.lowVec (tok i) i) :: (Q ++ A))
        (B ++ (Q ++ (fun _ => S.lowVec (tok i) i) :: A))
  | [], B, A, _, _, _ => Moves.refl _
  | x :: Q, B, A, hn, hA, hQ => by
    simp only [List.length_cons] at hn
    refine (S.moves_step_swap tok hD hq h hd hc hJ htok (B := B) (A := Q ++ A) i (y := x)
      (by simp; omega) (fun y hy => hA y (List.mem_cons_of_mem _ hy)) (hA x List.mem_cons_self)
      (hQ x List.mem_cons_self)).trans ?_
    have := moves_row_swap i Q (B ++ [x]) A (by simp; omega)
      (fun y hy => hA y (List.mem_cons_of_mem _ hy))
      (fun y hy => hQ y (List.mem_cons_of_mem _ hy))
    simpa using this

/-- Tokens along a word pass a row, raise one family and pass highest vectors. -/
theorem moves_raise_word : ∀ (s : List I) (C Q : List (P → Z.space)) (x : P → Z.space)
    (X σ : List (P → Z.space)),
    n = C.length + (s.length + (Q.length + (X.length + (σ.length + 1)))) →
      (∀ y ∈ Q ++ x :: (X ++ σ), S.Homog y) → (∀ y ∈ X, ∀ p j, Z.E j (y p) = 0) →
      Moves J c n (C ++ (S.tops tok s ++ (Q ++ x :: (X ++ σ))))
        (C ++ (Q ++ (fun p => Z.monomialE s (x p)) :: (X ++ (S.lows tok s ++ σ))))
  | [], C, Q, x, X, σ, _, _, _ => by simpa [tops, lows, monomialE] using Moves.refl _
  | i :: s, C, Q, x, X, σ, hn, hH, hX => by
    simp only [List.length_cons] at hn
    have h1 := moves_raise_word s (C ++ [fun _ => S.topVec (tok i)]) Q x X σ (by simp; omega) hH hX
    refine (show Moves J c n _ _ by simpa [tops] using h1).trans ?_
    set x' : P → Z.space := fun p => Z.monomialE s (x p)
    have hx : S.Homog x := hH x (by simp)
    have hH' : ∀ y ∈ Q ++ x' :: (X ++ (S.lows tok s ++ σ)), S.Homog y := by
      intro y hy
      simp only [List.mem_append, List.mem_cons] at hy hH
      rcases hy with hy | rfl | hy | hy | hy
      · exact hH y (Or.inl hy)
      · exact hx.map_monomialE S s
      · exact hH y (Or.inr (Or.inr (Or.inl hy)))
      · exact S.homog_lows tok hy
      · exact hH y (Or.inr (Or.inr (Or.inr hy)))
    refine (S.moves_row_pass hD hq h hd hc hJ (tok i) Q C (x' :: (X ++ (S.lows tok s ++ σ)))
      (by simp [lows]; omega) hH').trans ?_
    have h3 := S.moves_step_raise tok hD hq h hd hc hJ htok
      (B := C ++ Q) (A := X ++ (S.lows tok s ++ σ)) i (y := x') (by simp [lows]; omega)
      (fun y hy => hH' y (by simp at hy ⊢; tauto)) (hx.map_monomialE S s)
    refine (show Moves J c n _ _ by simpa using h3).trans ?_
    have h4 := S.moves_row_swap tok hD hq h hd hc hJ htok i X
      (C ++ Q ++ [fun p => Z.E i (x' p)]) (S.lows tok s ++ σ) (by simp [lows]; omega)
      (fun y hy => hH' y (by simp at hy ⊢; tauto)) (fun y hy p => hX y hy p i)
    simpa [lows, monomialE, x'] using h4

/-- Tokens below along a word pass highest vectors, lower one family and pass a row. -/
theorem moves_lower_word : ∀ (s : List I) (C Q : List (P → Z.space)) (x : P → Z.space)
    (X σ : List (P → Z.space)),
    n = C.length + (s.length + (Q.length + (X.length + (σ.length + 1)))) →
      (∀ y ∈ Q ++ x :: (X ++ σ), S.Homog y) → (∀ y ∈ Q, ∀ p j, Z.E j (y p) = 0) →
      Moves J c n (C ++ (S.lows tok s ++ (Q ++ x :: (X ++ σ))))
        (C ++ (Q ++ (fun p => Z.monomialF s (x p)) :: (X ++ (S.tops tok s ++ σ))))
  | [], C, Q, x, X, σ, _, _, _ => by simpa [tops, lows, monomialF] using Moves.refl _
  | i :: s, C, Q, x, X, σ, hn, hH, hQ => by
    simp only [List.length_cons] at hn
    have h1 := moves_lower_word s (C ++ [fun _ => S.lowVec (tok i) i]) Q x X σ (by simp; omega)
      hH hQ
    refine (show Moves J c n _ _ by simpa [lows] using h1).trans ?_
    set x' : P → Z.space := fun p => Z.monomialF s (x p)
    have hx : S.Homog x := hH x (by simp)
    have hH' : ∀ y ∈ Q ++ x' :: (X ++ (S.tops tok s ++ σ)), S.Homog y := by
      intro y hy
      simp only [List.mem_append, List.mem_cons] at hy hH
      rcases hy with hy | rfl | hy | hy | hy
      · exact hH y (Or.inl hy)
      · exact hx.map_monomialF S s
      · exact hH y (Or.inr (Or.inr (Or.inl hy)))
      · exact S.homog_tops tok hy
      · exact hH y (Or.inr (Or.inr (Or.inr hy)))
    refine (S.moves_row_swap tok hD hq h hd hc hJ htok i Q C (x' :: (X ++ (S.tops tok s ++ σ)))
      (by simp [tops]; omega) hH' (fun y hy p => hQ y hy p i)).trans ?_
    have h3 := S.moves_step_lower tok hD hq h hd hc hJ htok
      (B := C ++ Q) (A := X ++ (S.tops tok s ++ σ)) i (y := x') (by simp [tops]; omega)
      (fun y hy => hH' y (by simp at hy ⊢; tauto)) (hx.map_monomialF S s)
    refine (show Moves J c n _ _ by simpa using h3).trans ?_
    have h4 := S.moves_row_pass hD hq h hd hc hJ (tok i) X
      (C ++ Q ++ [fun p => Z.F i (x' p)]) (S.tops tok s ++ σ) (by simp [tops]; omega)
      (fun y hy => hH' y (by simp at hy ⊢; tauto))
    simpa [tops, monomialF, x'] using h4

/-- Tokens raise a list of families, each along its word, up to vectors killed by every `E j`. -/
theorem moves_raise : ∀ (xs : List ((P → Z.space) × List I)) (C Q σ : List (P → Z.space)),
    n = C.length + ((xs.flatMap (·.2)).length + (Q.length + (xs.length + σ.length))) →
      (∀ y ∈ Q ++ (xs.map (·.1) ++ σ), S.Homog y) →
      (∀ x ∈ xs, ∀ p j, Z.E j (Z.monomialE x.2 (x.1 p)) = 0) →
      Moves J c n (C ++ (S.tops tok (xs.flatMap (·.2)) ++ (Q ++ (xs.map (·.1) ++ σ))))
        (C ++ (Q ++ (xs.map (fun x p => Z.monomialE x.2 (x.1 p)) ++
          (S.lows tok (xs.flatMap (·.2)) ++ σ))))
  | [], C, Q, σ, _, _, _ => by simpa [tops, lows] using Moves.refl _
  | x :: xs, C, Q, σ, hn, hH, hX => by
    simp only [List.length_cons, List.flatMap_cons, List.length_append] at hn
    have h1 := moves_raise xs (C ++ S.tops tok x.2) (Q ++ [x.1]) σ
      (by simp [tops, List.length_flatMap] at hn ⊢; omega)
      (fun y hy => hH y (by simp at hy ⊢; tauto)) (fun y hy => hX y (List.mem_cons_of_mem _ hy))
    refine (show Moves J c n _ _ by simpa [tops] using h1).trans ?_
    have h2 := S.moves_raise_word tok hD hq h hd hc hJ htok x.2 C Q x.1
      (xs.map fun x p => Z.monomialE x.2 (x.1 p)) (S.lows tok (xs.flatMap (·.2)) ++ σ)
      (by simp [lows, List.length_flatMap] at hn ⊢; omega) ?_ ?_
    · simpa [tops, lows] using h2
    · intro y hy
      simp only [List.mem_append, List.mem_cons, List.mem_map] at hy hH
      rcases hy with hy | rfl | ⟨x', hx', rfl⟩ | hy | hy
      · exact hH y (Or.inl hy)
      · exact hH _ (Or.inr (Or.inl ⟨x, Or.inl rfl, rfl⟩))
      · exact (hH _ (Or.inr (Or.inl ⟨x', Or.inr hx', rfl⟩))).map_monomialE S _
      · exact S.homog_lows tok hy
      · exact hH y (Or.inr (Or.inr hy))
    · intro y hy p j
      obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hy
      exact hX x' (List.mem_cons_of_mem _ hx') p j

/-- Tokens below lower a list of families killed by every `E j`, each along its word. -/
theorem moves_lower : ∀ (xs : List ((P → Z.space) × List I)) (C Q σ : List (P → Z.space)),
    n = C.length + ((xs.flatMap (·.2)).length + (Q.length + (xs.length + σ.length))) →
      (∀ y ∈ Q ++ (xs.map (·.1) ++ σ), S.Homog y) →
      (∀ y ∈ Q ++ xs.map (·.1), ∀ p j, Z.E j (y p) = 0) →
      Moves J c n (C ++ (S.lows tok (xs.flatMap (·.2)) ++ (Q ++ (xs.map (·.1) ++ σ))))
        (C ++ (Q ++ (xs.map (fun x p => Z.monomialF x.2 (x.1 p)) ++
          (S.tops tok (xs.flatMap (·.2)) ++ σ))))
  | [], C, Q, σ, _, _, _ => by simpa [tops, lows] using Moves.refl _
  | x :: xs, C, Q, σ, hn, hH, hX => by
    simp only [List.length_cons, List.flatMap_cons, List.length_append] at hn
    have h1 := moves_lower xs (C ++ S.lows tok x.2) (Q ++ [x.1]) σ
      (by simp [lows, List.length_flatMap] at hn ⊢; omega)
      (fun y hy => hH y (by simp at hy ⊢; tauto)) (fun y hy => hX y (by simp at hy ⊢; tauto))
    refine (show Moves J c n _ _ by simpa [lows] using h1).trans ?_
    have h2 := S.moves_lower_word tok hD hq h hd hc hJ htok x.2 C Q x.1
      (xs.map fun x p => Z.monomialF x.2 (x.1 p)) (S.tops tok (xs.flatMap (·.2)) ++ σ)
      (by simp [tops, List.length_flatMap] at hn ⊢; omega) ?_
      (fun y hy => hX y (List.mem_append_left _ hy))
    · simpa [tops, lows] using h2
    · intro y hy
      simp only [List.mem_append, List.mem_cons, List.mem_map] at hy hH
      rcases hy with hy | rfl | ⟨x', hx', rfl⟩ | hy | hy
      · exact hH y (Or.inl hy)
      · exact hH _ (Or.inr (Or.inl ⟨x, Or.inl rfl, rfl⟩))
      · exact (hH _ (Or.inr (Or.inl ⟨x', Or.inr hx', rfl⟩))).map_monomialF S _
      · exact S.homog_tops tok hy
      · exact hH y (Or.inr (Or.inr hy))

/-- Highest vectors and tokens below can be permuted. -/
theorem moves_perm {l₁ l₂ : List (R ⊕ I)} (hp : l₁.Perm l₂) :
    ∀ (B A : List (P → Z.space)), n = B.length + (l₁.length + A.length) →
      (∀ x ∈ A, S.Homog x) →
      Moves J c n (B ++ (l₁.map (S.markVec tok) ++ A)) (B ++ (l₂.map (S.markVec tok) ++ A)) := by
  induction hp with
  | nil => exact fun B A _ _ => Moves.refl _
  | cons m _ ih =>
    intro B A hn hA
    simp only [List.length_cons] at hn
    have := ih (B ++ [S.markVec tok m]) A (by simp; omega) hA
    simpa using this
  | swap m m' l =>
    intro B A hn hA
    simp only [List.length_cons] at hn
    have hA' : ∀ x ∈ l.map (S.markVec tok) ++ A, S.Homog x := fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx; exact S.homog_markVec tok m
      · exact hA x hx
    have hlen : n = B.length + ((l.map (S.markVec tok) ++ A).length + 2) := by simp; omega
    simp only [List.map_cons, List.cons_append]
    rcases m' with r | i
    · exact S.moves_pass hD hq h hd hc hJ r hlen hA' (S.homog_markVec tok m)
    · by_cases hm : m = Sum.inr i
      · subst hm; exact Moves.refl _
      · refine S.moves_step_swap tok hD hq h hd hc hJ htok i hlen hA' (S.homog_markVec tok m)
          fun p => ?_
        rcases m with r | j
        · exact S.E_topVec r i
        · exact S.E_lowVec (tok j) fun e => hm (by rw [e])
  | trans h₁ _ ih₁ ih₂ =>
    intro B A hn hA
    exact (ih₁ B A hn hA).trans (ih₂ B A (by rw [← h₁.length_eq]; exact hn) hA)

end Summands

end WeightRepresentation

end Canon
