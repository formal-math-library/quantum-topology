import Canon.Lemmas.Soergel.MatRepBlocks
import Canon.Lemmas.Soergel.TowerRelations
import Canon.Lemmas.MatrixFactorization.MatrixRepComp
import Canon.Lemmas.MatrixFactorization.FamilyHomotopy

/-!
# The blocks of a tower of models of crossings

The tower of the models `Fm`, `Fp` of the crossings of a word over the bimodule
`R = ℚ[x_1, …, x_n]` has twisted coordinates over `R`.  Its coordinates are cut into blocks, one
for every vertex of the cube of the word, that is, for every choice of one of the two terms of
the model of each crossing; on the block of a vertex the left multiplications act by the
composite of the matrix representations of the chosen terms: the representation of the wide
edge for the Bott–Samelson bimodule, the identity representation for the copy of the bimodule.
The blocks of the differential are given by the Leibniz rule from the two homomorphisms
`1 ↦ t - x_j` and `t ↦ x_i` between the identity representation and the wide edge.

Consequently a homotopy equivalence between the towers of two words becomes a homotopy
equivalence between the two cubes of matrix representations, in the form of matrices of
homomorphisms between the representations at the vertices.  With the relations between the
models of crossings this gives the braid relation and the cancellation of two opposite
crossings for the cubes of matrix representations.

## Main definitions

* `Soergel.Blocks.ofX`, `Soergel.Blocks.unit`, `Soergel.Blocks.comp`: blocks from the matrices of
  the variables, the block of `R`, the blocks of a composite.
* `Soergel.Letter`: a crossing of two strands in the presence of a potential; `Letter.rep`,
  `Letter.D`, `Letter.blocks`: the representations of its two blocks, the blocks of its
  differential, and the decomposition of its model into blocks.
* `Soergel.towerVtx`, `Soergel.towerRep`, `Soergel.towerD`, `Soergel.Blocks.tower`: the vertices of
  the cube of a word, the representations at the vertices, the blocks of the differential and
  the decomposition of the tower into blocks.
* `Soergel.cubeDeg`, `Soergel.cubeD`: the degrees of the vertices and the differential of the
  cube, with the signs of the degrees of the complexes of the crossings.

## Main results

* `Soergel.towerD_val`, `Soergel.blockHom_d_tower`: the blocks of the differential of the tower.
* `Soergel.Blocks.nonempty_familyHtpy`: a homotopy equivalence of complexes of bimodules, block
  by block.
* `Soergel.nonempty_familyHtpy_tower`, `Soergel.nonempty_familyHtpy_cube`: the transfer of a
  homotopy equivalence of towers to the cubes.
* `Soergel.nonempty_familyHtpy_braid`, `Soergel.nonempty_familyHtpy_cancel`: the braid relation
  and the cancellation of two opposite crossings for the cubes.
-/

noncomputable section

open MvPolynomial CategoryTheory MatrixFactorization

namespace Soergel

open BimoduleComplex

variable {n : ℕ} {W : MvPolynomial (Fin n) ℚ}

namespace Blocks

variable {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  {D : DRep ℚ n C} {D' : DRep ℚ n C'} {B B' : Type}
  {A : B → MatRep (Fin n) (Fin n) W W} {A' : B' → MatRep (Fin n) (Fin n) W W}
  {h : B → ℤ} {h' : B' → ℤ} {z z' : ℤ}

omit [DecidableEq C] in
/-- A sum over a set cut into blocks is the sum over the blocks of the sums over each block. -/
theorem sum_eq_of_bijective [Fintype B] {F : B → Type} [∀ β, Fintype (F β)]
    (incl : ∀ β, F β → C) (hbij : Function.Bijective fun x : Σ β, F β => incl x.1 x.2)
    {M : Type*} [AddCommMonoid M] (g : C → M) : ∑ c, g c = ∑ β, ∑ a, g (incl β a) :=
  (Fintype.sum_bijective _ hbij (fun x : Σ β, F β => g (incl x.1 x.2)) g
    (fun _ => rfl)).symm.trans (Fintype.sum_sigma _)

/-- A decomposition into blocks from the matrices of the variables: it suffices that the
matrices of the variables preserve the blocks and restrict to the matrices of the variables in
the representations of the blocks. -/
def ofX [Fintype B] (incl : ∀ β, (A β).C → C)
    (bij : Function.Bijective fun x : Σ β, (A β).C => incl x.1 x.2)
    (rep : ∀ β (p : Fin n) a' a, D.rep (X p) (incl β a') (incl β a) = (A β).toAlgHom (X p) a' a)
    (off : ∀ β β' (p : Fin n) a' a, β ≠ β' → D.rep (X p) (incl β' a') (incl β a) = 0)
    (ideg : ∀ β a, D.ideg (incl β a) + z = (A β).deg a)
    (hdeg : ∀ β a, D.hdeg (incl β a) = h β) : Blocks D A h z := by
  have key : ∀ f : MvPolynomial (Fin n) ℚ,
      (∀ β a' a, D.rep f (incl β a') (incl β a) = (A β).toAlgHom f a' a) ∧
        ∀ β β' a' a, β ≠ β' → D.rep f (incl β' a') (incl β a) = 0 := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      refine ⟨fun β a' a => ?_, fun β β' a' a hne => ?_⟩
      · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
          Matrix.algebraMap_matrix_apply, Matrix.algebraMap_matrix_apply]
        refine if_congr ⟨fun haa => ?_, fun haa => haa ▸ rfl⟩ rfl rfl
        have := bij.injective (a₁ := ⟨β, a'⟩) (a₂ := ⟨β, a⟩) haa
        exact eq_of_heq (Sigma.mk.inj this).2
      · rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Matrix.algebraMap_matrix_apply,
          if_neg]
        intro haa
        have := bij.injective (a₁ := ⟨β', a'⟩) (a₂ := ⟨β, a⟩) haa
        exact hne (Sigma.mk.inj this).1.symm
    | add p q hp hq =>
      refine ⟨fun β a' a => ?_, fun β β' a' a hne => ?_⟩
      · rw [map_add, map_add, Matrix.add_apply, Matrix.add_apply, hp.1, hq.1]
      · rw [map_add, Matrix.add_apply, hp.2 β β' a' a hne, hq.2 β β' a' a hne, add_zero]
    | mul_X p i hp =>
      refine ⟨fun β a' a => ?_, fun β β' a' a hne => ?_⟩
      · rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply,
          sum_eq_of_bijective incl bij, Finset.sum_eq_single β]
        · exact Finset.sum_congr rfl fun a₂ _ => by rw [hp.1, rep]
        · intro β₂ _ hne
          exact Finset.sum_eq_zero fun a₂ _ => by rw [off β β₂ i a₂ a hne.symm, mul_zero]
        · intro hβ
          exact absurd (Finset.mem_univ β) hβ
      · rw [map_mul, Matrix.mul_apply, sum_eq_of_bijective incl bij]
        refine Finset.sum_eq_zero fun β₂ _ => Finset.sum_eq_zero fun a₂ _ => ?_
        by_cases hβ : β₂ = β'
        · subst hβ
          rw [off β β₂ i a₂ a hne, mul_zero]
        · rw [hp.2 β₂ β' a' a₂ hβ, zero_mul]
  exact ⟨incl, bij, fun β f => (key f).1 β, fun β β' f => (key f).2 β β', ideg, hdeg⟩

variable (n W) in
/-- The bimodule `R` itself is one block, the identity representation. -/
def unit : Blocks (DRep.unit ℚ n) (fun _ : Unit => MatRep.one W 0) (fun _ => 0) 0 where
  incl _ := id
  bij := by
    constructor
    · rintro ⟨β, a⟩ ⟨β', a'⟩ _
      have key : ∀ x x' : Unit, (⟨β, x⟩ : Σ _ : Unit, Unit) = ⟨β', x'⟩ := fun _ _ => rfl
      exact key a a'
    · exact fun c => ⟨⟨(), ()⟩, rfl⟩
  rep β f a' a := by
    have key : ∀ x' x : Unit, (DRep.unit ℚ n).rep f x' x
        = (f • (1 : Matrix Unit Unit (MvPolynomial (Fin n) ℚ))) x' x := by
      intro x' x
      show Matrix.scalar Unit f x' x = _
      rw [Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [MatRep.one_toAlgHom]
    exact key a' a
  off β β' f a' a hne := absurd rfl hne
  ideg _ _ := add_zero _
  hdeg _ _ := rfl

/-- The blocks of a composite are the composites of the blocks. -/
def comp (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z') :
    Blocks (D.comp D') (fun β : B × B' => (A β.1).comp (A' β.2)) (fun β => h β.1 + h' β.2)
      (z + z') where
  incl β := fun a : (A β.1).C × (A' β.2).C => (𝔅.incl β.1 a.1, 𝔅'.incl β.2 a.2)
  bij := by
    constructor
    · rintro ⟨⟨β, β'⟩, a⟩ ⟨⟨β₂, β₂'⟩, a₂⟩ heq
      have key : ∀ x : (A β).C × (A' β').C, ∀ x₂ : (A β₂).C × (A' β₂').C,
          (𝔅.incl β x.1, 𝔅'.incl β' x.2) = (𝔅.incl β₂ x₂.1, 𝔅'.incl β₂' x₂.2) →
          (⟨(β, β'), x⟩ : Σ β : B × B', (A β.1).C × (A' β.2).C) = ⟨(β₂, β₂'), x₂⟩ := by
        rintro ⟨a, a'⟩ ⟨a₂, a₂'⟩ heq
        have h1 := 𝔅.bij.injective (a₁ := ⟨β, a⟩) (a₂ := ⟨β₂, a₂⟩) (congrArg Prod.fst heq)
        have h2 := 𝔅'.bij.injective (a₁ := ⟨β', a'⟩) (a₂ := ⟨β₂', a₂'⟩) (congrArg Prod.snd heq)
        obtain ⟨rfl, h1'⟩ := Sigma.mk.inj h1
        obtain ⟨rfl, h2'⟩ := Sigma.mk.inj h2
        rw [eq_of_heq h1', eq_of_heq h2']
      exact key a a₂ heq
    · rintro ⟨c, c'⟩
      obtain ⟨⟨β, a⟩, rfl⟩ := 𝔅.bij.surjective c
      obtain ⟨⟨β', a'⟩, rfl⟩ := 𝔅'.bij.surjective c'
      exact ⟨⟨(β, β'), ((a, a') : (A β).C × (A' β').C)⟩, rfl⟩
  rep β f a' a := by
    have key : ∀ x' x : (A β.1).C × (A' β.2).C,
        (D.comp D').rep f (𝔅.incl β.1 x'.1, 𝔅'.incl β.2 x'.2) (𝔅.incl β.1 x.1, 𝔅'.incl β.2 x.2)
          = (A' β.2).toAlgHom ((A β.1).toAlgHom f x'.1 x.1) x'.2 x.2 := by
      intro x' x
      rw [DRep.comp_rep_apply, 𝔅.rep, 𝔅'.rep]
    exact key a' a
  off β β' f a' a hne := by
    have key : ∀ (x' : (A β'.1).C × (A' β'.2).C) (x : (A β.1).C × (A' β.2).C),
        (D.comp D').rep f (𝔅.incl β'.1 x'.1, 𝔅'.incl β'.2 x'.2)
          (𝔅.incl β.1 x.1, 𝔅'.incl β.2 x.2) = 0 := by
      intro x' x
      rw [DRep.comp_rep_apply]
      by_cases h1 : β.1 = β'.1
      · exact 𝔅'.off _ _ _ _ _ fun h2 => hne (Prod.ext h1 h2)
      · rw [𝔅.off _ _ _ _ _ h1, map_zero]
        rfl
    exact key a' a
  ideg β a := by
    have key : ∀ x : (A β.1).C × (A' β.2).C,
        D.ideg (𝔅.incl β.1 x.1) + D'.ideg (𝔅'.incl β.2 x.2) + (z + z')
          = (A β.1).deg x.1 + (A' β.2).deg x.2 := fun x => by
      rw [← 𝔅.ideg, ← 𝔅'.ideg]
      ring
    exact key a
  hdeg β a := by
    have key : ∀ x : (A β.1).C × (A' β.2).C,
        D.hdeg (𝔅.incl β.1 x.1) + D'.hdeg (𝔅'.incl β.2 x.2) = h β.1 + h' β.2 :=
      fun x => by rw [𝔅.hdeg, 𝔅'.hdeg]
    exact key a

end Blocks

/-! ### The blocks of a crossing -/

/-- A crossing of two strands in the presence of the potential `W`: two different variables, in
which the potential is symmetric, a sign, and the degree of the first generator of its wide
edge, which fixes the internal grading. -/
structure Letter (W : MvPolynomial (Fin n) ℚ) where
  /-- the first variable -/
  i : Fin n
  /-- the second variable -/
  j : Fin n
  /-- the sign: `true` for the model `Fm`, `false` for the model `Fp` -/
  sign : Bool
  /-- the degree of the first generator of the wide edge -/
  shift : ℤ
  ne : i ≠ j
  symm : MvPolynomial.rename (Equiv.swap i j) W = W

namespace Letter

/-- The two strands and the sign of a crossing. -/
def toProd (ℓ : Letter W) : Fin n × Fin n × Bool := (ℓ.i, ℓ.j, ℓ.sign)

/-- The representations of the two blocks of the model of a crossing, the source of the
differential at `false` and its target at `true`: for the model `Fm` the identity representation
and then the wide edge, for the model `Fp` the wide edge and then the identity
representation. -/
def rep : Letter W → Bool → MatRep (Fin n) (Fin n) W W
  | ⟨_, _, true, k, _, _⟩, false => MatRep.one W (k + 2)
  | ⟨i, j, true, k, hij, hs⟩, true => wideRep i j hij W hs k
  | ⟨i, j, false, k, hij, hs⟩, false => wideRep i j hij W hs k
  | ⟨_, _, false, k, _, _⟩, true => MatRep.one W k

/-- The homological degrees of the two blocks of the model of a crossing: `-1` and `0` in `Fm`,
`0` and `1` in `Fp`. -/
def hdeg (ℓ : Letter W) (b : Bool) : ℤ :=
  (if b then 1 else 0) - (if ℓ.sign then 1 else 0)

/-- The indices of the two blocks of the model of a crossing. -/
def incl : ∀ (ℓ : Letter W) (b : Bool), (ℓ.rep b).C → Fin 3
  | ⟨_, _, true, _, _, _⟩, false => fun _ => 0
  | ⟨_, _, true, _, _, _⟩, true => fun e : Fin 2 => e.succ
  | ⟨_, _, false, _, _, _⟩, false => fun e : Fin 2 => e.castSucc
  | ⟨_, _, false, _, _, _⟩, true => fun _ => 2

theorem incl_bijective (ℓ : Letter W) :
    Function.Bijective fun x : Σ b, (ℓ.rep b).C => ℓ.incl x.1 x.2 := by
  obtain ⟨i, j, s, k, hij, hs⟩ := ℓ
  cases s
  · constructor
    · rintro ⟨b, e⟩ ⟨b', e'⟩ h
      cases b <;> cases b'
      · have key : ∀ x x' : Fin 2, x.castSucc = x'.castSucc → x = x' :=
          fun x x' hx => Fin.castSucc_injective 2 hx
        exact congrArg _ (key e e' h)
      · exfalso
        have key : ∀ x : Fin 2, x.castSucc ≠ (2 : Fin 3) := by
          intro x
          fin_cases x <;> simp
        exact key e h
      · exfalso
        have key : ∀ x : Fin 2, (2 : Fin 3) ≠ x.castSucc := by
          intro x
          fin_cases x <;> simp
        exact key e' h
      · exact congrArg _ (Subsingleton.elim (α := Unit) e e')
    · intro c
      fin_cases c
      · exact ⟨⟨false, (0 : Fin 2)⟩, rfl⟩
      · exact ⟨⟨false, (1 : Fin 2)⟩, rfl⟩
      · exact ⟨⟨true, ()⟩, rfl⟩
  · constructor
    · rintro ⟨b, e⟩ ⟨b', e'⟩ h
      cases b <;> cases b'
      · exact congrArg _ (Subsingleton.elim (α := Unit) e e')
      · exfalso
        have key : ∀ x : Fin 2, (0 : Fin 3) ≠ x.succ := fun x => (Fin.succ_ne_zero x).symm
        exact key e' h
      · exfalso
        have key : ∀ x : Fin 2, x.succ ≠ (0 : Fin 3) := fun x => Fin.succ_ne_zero x
        exact key e h
      · have key : ∀ x x' : Fin 2, x.succ = x'.succ → x = x' :=
          fun x x' hx => Fin.succ_injective 2 hx
        exact congrArg _ (key e e' h)
    · intro c
      fin_cases c
      · exact ⟨⟨false, ()⟩, rfl⟩
      · exact ⟨⟨true, (0 : Fin 2)⟩, rfl⟩
      · exact ⟨⟨true, (1 : Fin 2)⟩, rfl⟩

/-- In the model `Fm` the variables act on the copies of the bimodule in the Bott–Samelson
bimodule by the matrices of the wide edge. -/
theorem fm_rep_succ (i j : Fin n) (hij : i ≠ j) (p : Fin n) (a' a : Fin 2) :
    (DRep.fm ℚ i j).rep (X p) a'.succ a.succ = wideGen i j p a' a := by
  show crossRep _ i j (X p) a'.succ a.succ = _
  rw [crossRep_X]
  unfold wideGen
  by_cases h1 : p = i
  · subst h1
    rw [if_pos rfl, eps_left hij]
    fin_cases a' <;> fin_cases a <;> simp [wideMatrix]
  · by_cases h2 : p = j
    · subst h2
      rw [if_neg h1, if_pos rfl, eps_right hij]
      fin_cases a' <;> fin_cases a <;> simp [wideMatrix, add_comm]
    · rw [if_neg h1, if_neg h2, eps_of_ne h1 h2]
      fin_cases a' <;> fin_cases a <;> simp

/-- In the model `Fp` the variables act on the copies of the bimodule in the Bott–Samelson
bimodule by the matrices of the wide edge. -/
theorem fp_rep_castSucc (i j : Fin n) (hij : i ≠ j) (p : Fin n) (a' a : Fin 2) :
    (DRep.fp ℚ i j).rep (X p) a'.castSucc a.castSucc = wideGen i j p a' a := by
  show crossRep _ i j (X p) a'.castSucc a.castSucc = _
  rw [crossRep_X]
  unfold wideGen
  by_cases h1 : p = i
  · subst h1
    rw [if_pos rfl, eps_left hij]
    fin_cases a' <;> fin_cases a <;> simp [wideMatrix]
  · by_cases h2 : p = j
    · subst h2
      rw [if_neg h1, if_pos rfl, eps_right hij]
      fin_cases a' <;> fin_cases a <;> simp [wideMatrix, add_comm]
    · rw [if_neg h1, if_neg h2, eps_of_ne h1 h2]
      fin_cases a' <;> fin_cases a <;> simp

/-- In the model `Fm` the variables act on the copy of the bimodule by themselves, and they
preserve the two blocks. -/
theorem fm_rep_zero (i j p : Fin n) :
    (DRep.fm ℚ i j).rep (X p) 0 0 = X p ∧
      (∀ a : Fin 2, (DRep.fm ℚ i j).rep (X p) 0 a.succ = 0) ∧
        ∀ a : Fin 2, (DRep.fm ℚ i j).rep (X p) a.succ 0 = 0 := by
  refine ⟨?_, fun a => ?_, fun a => ?_⟩
  · show crossRep _ i j (X p) 0 0 = _
    rw [crossRep_X]
    simp
  · show crossRep _ i j (X p) 0 a.succ = _
    rw [crossRep_X]
    fin_cases a <;> simp
  · show crossRep _ i j (X p) a.succ 0 = _
    rw [crossRep_X]
    fin_cases a <;> simp

/-- In the model `Fp` the variables act on the copy of the bimodule by themselves, and they
preserve the two blocks. -/
theorem fp_rep_two (i j p : Fin n) :
    (DRep.fp ℚ i j).rep (X p) 2 2 = X p ∧
      (∀ a : Fin 2, (DRep.fp ℚ i j).rep (X p) 2 a.castSucc = 0) ∧
        ∀ a : Fin 2, (DRep.fp ℚ i j).rep (X p) a.castSucc 2 = 0 := by
  refine ⟨?_, fun a => ?_, fun a => ?_⟩
  · show crossRep _ i j (X p) 2 2 = _
    rw [crossRep_X]
    simp
  · show crossRep _ i j (X p) 2 a.castSucc = _
    rw [crossRep_X]
    fin_cases a <;> simp
  · show crossRep _ i j (X p) a.castSucc 2 = _
    rw [crossRep_X]
    fin_cases a <;> simp

/-- The two blocks of the model of a crossing: the Bott–Samelson bimodule, on which the
variables act by the representation of the wide edge, and the copy of the bimodule. -/
def blocks (ℓ : Letter W) : Blocks (DRep.cross ℚ ℓ.toProd) ℓ.rep ℓ.hdeg (ℓ.shift + 1) :=
  Blocks.ofX ℓ.incl ℓ.incl_bijective
    (by
      obtain ⟨i, j, s, k, hij, hs⟩ := ℓ
      intro b p a' a
      cases s <;> cases b
      · have key : ∀ x' x : Fin 2, (DRep.fp ℚ i j).rep (X p) x'.castSucc x.castSucc
            = (wideRep i j hij W hs k).toAlgHom (X p) x' x := fun x' x => by
          rw [wideRep_toAlgHom_X, fp_rep_castSucc i j hij]
        exact key a' a
      · have key : ∀ x' x : Unit, (DRep.fp ℚ i j).rep (X p) 2 2
            = (MatRep.one W k).toAlgHom (X p) x' x := fun x' x => by
          rw [MatRep.one_toAlgHom, (fp_rep_two i j p).1]
          simp
        exact key a' a
      · have key : ∀ x' x : Unit, (DRep.fm ℚ i j).rep (X p) 0 0
            = (MatRep.one W (k + 2)).toAlgHom (X p) x' x := fun x' x => by
          rw [MatRep.one_toAlgHom, (fm_rep_zero i j p).1]
          simp
        exact key a' a
      · have key : ∀ x' x : Fin 2, (DRep.fm ℚ i j).rep (X p) x'.succ x.succ
            = (wideRep i j hij W hs k).toAlgHom (X p) x' x := fun x' x => by
          rw [wideRep_toAlgHom_X, fm_rep_succ i j hij]
        exact key a' a)
    (by
      obtain ⟨i, j, s, k, hij, hs⟩ := ℓ
      intro b b' p a' a hne
      cases s <;> cases b <;> cases b'
      · exact absurd rfl hne
      · exact (fp_rep_two i j p).2.1 a
      · exact (fp_rep_two i j p).2.2 a'
      · exact absurd rfl hne
      · exact absurd rfl hne
      · exact (fm_rep_zero i j p).2.2 a'
      · exact (fm_rep_zero i j p).2.1 a
      · exact absurd rfl hne)
    (by
      obtain ⟨i, j, s, k, hij, hs⟩ := ℓ
      intro b a
      cases s <;> cases b
      · have key : ∀ x : Fin 2, (DRep.fp ℚ i j).ideg x.castSucc + (k + 1) = wideDeg k x := by
          intro x
          fin_cases x <;> simp [DRep.fp, wideDeg]
          ring
        exact key a
      · show (-1 : ℤ) + (k + 1) = k
        ring
      · show (1 : ℤ) + (k + 1) = k + 2
        ring
      · have key : ∀ x : Fin 2, (DRep.fm ℚ i j).ideg x.succ + (k + 1) = wideDeg k x := by
          intro x
          fin_cases x <;> simp [DRep.fm, wideDeg]
          ring
        exact key a)
    (by
      obtain ⟨i, j, s, k, hij, hs⟩ := ℓ
      intro b a
      cases s <;> cases b
      · have key : ∀ x : Fin 2, (DRep.fp ℚ i j).hdeg x.castSucc = 0 := by
          intro x
          fin_cases x <;> simp [DRep.fp]
        exact key a
      · rfl
      · rfl
      · have key : ∀ x : Fin 2, (DRep.fm ℚ i j).hdeg x.succ = 0 := by
          intro x
          fin_cases x <;> simp [DRep.fm]
        exact key a)

/-- The blocks of the differential of the model of a crossing: from the block `false` to the
block `true`, in `Fm` the homomorphism `1 ↦ t - x_j` from the identity representation to the
wide edge, in `Fp` the homomorphism `t ↦ x_i` from the wide edge to the identity
representation; the other blocks are zero. -/
def D : ∀ (ℓ : Letter W) (b b' : Bool), ℓ.rep b ⟶ ℓ.rep b'
  | ⟨i, j, true, k, hij, hs⟩, false, true => wideUnit i j hij W hs k
  | ⟨i, j, false, k, hij, hs⟩, false, true => wideCounit i j hij W hs k
  | _, false, false => 0
  | _, true, _ => 0

/-- The only nonzero block of the differential of the model of a crossing goes from the block
`false` to the block `true`. -/
theorem D_eq_zero (ℓ : Letter W) {b b' : Bool} (h : ¬(b = false ∧ b' = true)) :
    ℓ.D b b' = 0 := by
  obtain ⟨i, j, s, k, hij, hs⟩ := ℓ
  cases s <;> cases b <;> cases b' <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h

/-- The blocks of the matrix of the differential of the model of a crossing. -/
theorem blockMat_diff (ℓ : Letter W) (b b' : Bool) :
    Blocks.blockMat ℓ.blocks ℓ.blocks (DRep.cross ℚ ℓ.toProd).diff b b' = (ℓ.D b b').1 := by
  obtain ⟨i, j, s, k, hij, hs⟩ := ℓ
  refine Matrix.ext fun a' a => ?_
  cases s <;> cases b <;> cases b'
  · have key : ∀ x' x : Fin 2, (DRep.fp ℚ i j).diff x'.castSucc x.castSucc = 0 := by
      intro x' x
      fin_cases x' <;> fin_cases x <;> simp [DRep.fp]
    exact key a' a
  · have key : ∀ (x' : Unit) (x : Fin 2), (DRep.fp ℚ i j).diff 2 x.castSucc = wideRow i x' x := by
      intro x' x
      fin_cases x <;> simp [DRep.fp, wideRow]
    exact key a' a
  · have key : ∀ x' : Fin 2, (DRep.fp ℚ i j).diff x'.castSucc 2 = 0 := by
      intro x'
      fin_cases x' <;> simp [DRep.fp]
    exact key a'
  · rfl
  · rfl
  · have key : ∀ (x' : Fin 2) (x : Unit), (DRep.fm ℚ i j).diff x'.succ 0 = wideCol j x' x := by
      intro x' x
      fin_cases x' <;> simp [DRep.fm, wideCol]
    exact key a' a
  · have key : ∀ x : Fin 2, (DRep.fm ℚ i j).diff 0 x.succ = 0 := by
      intro x
      fin_cases x <;> simp [DRep.fm]
    exact key a
  · have key : ∀ x' x : Fin 2, (DRep.fm ℚ i j).diff x'.succ x.succ = 0 := by
      intro x' x
      fin_cases x' <;> fin_cases x <;> simp [DRep.fm]
    exact key a' a

end Letter

/-! ### The blocks of a tower -/

/-- The crossings of a word of letters, as triples. -/
def word (w : List (Letter W)) : List (Fin n × Fin n × Bool) :=
  w.map Letter.toProd

/-- The vertices of the cube of a word: a choice of one of the two blocks for every crossing. -/
def towerVtx : List (Letter W) → Type
  | [] => Unit
  | _ :: w => towerVtx w × Bool

instance towerVtx.fintype : ∀ w : List (Letter W), Fintype (towerVtx w)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: w => letI := towerVtx.fintype w; inferInstanceAs (Fintype (towerVtx w × Bool))

instance towerVtx.decidableEq : ∀ w : List (Letter W), DecidableEq (towerVtx w)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: w => letI := towerVtx.decidableEq w; inferInstanceAs (DecidableEq (towerVtx w × Bool))

/-- The representation at a vertex of the cube of a word: the composite of the representations
of the chosen blocks of the crossings, the last crossing of the word first. -/
def towerRep : (w : List (Letter W)) → towerVtx w → MatRep (Fin n) (Fin n) W W
  | [], _ => MatRep.one W 0
  | ℓ :: w, t => (towerRep w (t : towerVtx w × Bool).1).comp (ℓ.rep (t : towerVtx w × Bool).2)

/-- The homological degree of a vertex of the cube of a word: the sum of the homological
degrees of the chosen blocks of the crossings. -/
def towerHDeg : (w : List (Letter W)) → towerVtx w → ℤ
  | [], _ => 0
  | ℓ :: w, t => towerHDeg w (t : towerVtx w × Bool).1 + ℓ.hdeg (t : towerVtx w × Bool).2

/-- The shift of the internal degrees of the representations at the vertices of the cube of a
word against the internal degrees of the tower of the models. -/
def towerShift : List (Letter W) → ℤ
  | [] => 0
  | ℓ :: w => towerShift w + (ℓ.shift + 1)

/-- The blocks of the tower of the models of the crossings of a word: one for every vertex of
the cube of the word. -/
def Blocks.tower : (w : List (Letter W)) →
    Blocks (DRep.tower ℚ (word w)) (towerRep w) (towerHDeg w) (towerShift w)
  | [] => Blocks.unit n W
  | ℓ :: w => (Blocks.tower w).comp ℓ.blocks

/-- The blocks of the differential of the tower of the models of the crossings of a word, by
recursion on the word: the block of a differential of the shorter tower, composed with the
representation of a block of the last crossing, plus the block of the differential of the last
crossing, composed with the representation at a vertex of the shorter tower, with the sign of
the homological degree of this vertex. -/
def towerD : (w : List (Letter W)) → (t t' : towerVtx w) → (towerRep w t ⟶ towerRep w t')
  | [], _, _ => 0
  | ℓ :: w, t, t' =>
    MatRep.whiskerRight (towerD w (t : towerVtx w × Bool).1 (t' : towerVtx w × Bool).1)
          (ℓ.rep (t : towerVtx w × Bool).2) ≫
        familyDelta (fun s => (towerRep w (t' : towerVtx w × Bool).1).comp (ℓ.rep s))
          (t : towerVtx w × Bool).2 (t' : towerVtx w × Bool).2 +
      ((towerHDeg w (t : towerVtx w × Bool).1).negOnePow : ℤ) •
        (familyDelta (fun r => (towerRep w r).comp (ℓ.rep (t : towerVtx w × Bool).2))
            (t : towerVtx w × Bool).1 (t' : towerVtx w × Bool).1 ≫
          MatRep.whiskerLeft (towerRep w (t' : towerVtx w × Bool).1)
            (ℓ.D (t : towerVtx w × Bool).2 (t' : towerVtx w × Bool).2))

/-- The matrix of the block `towerD w t t'` is the block of the matrix of the differential of
the tower. -/
theorem towerD_val : ∀ (w : List (Letter W)) (t t' : towerVtx w),
    (towerD w t t').1 =
      Blocks.blockMat (Blocks.tower w) (Blocks.tower w) (DRep.tower ℚ (word w)).diff t t'
  | [], _, _ => rfl
  | ℓ :: w, t, t' => by
    have key : ∀ (t₁ t₁' : towerVtx w) (b b' : Bool)
        (x' : (towerRep w t₁').C × (ℓ.rep b').C) (x : (towerRep w t₁).C × (ℓ.rep b).C),
        (towerD (ℓ :: w) (t₁, b) (t₁', b')).1 x' x =
          ((DRep.tower ℚ (word w)).comp (DRep.cross ℚ ℓ.toProd)).diff
            ((Blocks.tower w).incl t₁' x'.1, ℓ.blocks.incl b' x'.2)
            ((Blocks.tower w).incl t₁ x.1, ℓ.blocks.incl b x.2) := by
      intro t₁ t₁' b b' x' x
      have ih : (towerD w t₁ t₁').1 x'.1 x.1 = (DRep.tower ℚ (word w)).diff
          ((Blocks.tower w).incl t₁' x'.1) ((Blocks.tower w).incl t₁ x.1) :=
        congrFun (congrFun (towerD_val w t₁ t₁') x'.1) x.1
      have hℓ : (ℓ.D b b').1 x'.2 x.2 = (DRep.cross ℚ ℓ.toProd).diff (ℓ.blocks.incl b' x'.2)
          (ℓ.blocks.incl b x.2) :=
        (congrFun (congrFun (ℓ.blockMat_diff b b') x'.2) x.2).symm
      rw [DRep.comp_diff_apply]
      show (MatRep.whiskerRight (towerD w t₁ t₁') (ℓ.rep b) ≫
            familyDelta (fun s => (towerRep w t₁').comp (ℓ.rep s)) b b').1 x' x +
          (((towerHDeg w t₁).negOnePow : ℤ) •
            (familyDelta (fun r => (towerRep w r).comp (ℓ.rep b)) t₁ t₁' ≫
              MatRep.whiskerLeft (towerRep w t₁') (ℓ.D b b'))).1 x' x = _
      congr 1
      · by_cases hb : b = b'
        · subst hb
          rw [familyDelta_self, Category.comp_id, MatRep.whiskerRight_val, ih, ← ℓ.blocks.rep]
        · rw [familyDelta_of_ne _ hb, Limits.comp_zero, ℓ.blocks.off b b' _ _ _ hb]
          rfl
      · by_cases ht : t₁ = t₁'
        · subst ht
          rw [familyDelta_self, Category.id_comp]
          show ((towerHDeg w t₁).negOnePow : ℤ) •
            (MatRep.whiskerLeft (towerRep w t₁) (ℓ.D b b')).1 x' x = _
          rw [MatRep.whiskerLeft_val, (Blocks.tower w).hdeg, Int.cast_smul_eq_zsmul, ← hℓ]
          by_cases hx : x'.1 = x.1
          · rw [if_pos hx, if_pos (congrArg _ hx)]
          · rw [if_neg hx, if_neg fun h => hx ((Blocks.tower w).incl_injective t₁ h), smul_zero]
        · rw [familyDelta_of_ne _ ht, Limits.zero_comp, smul_zero,
            if_neg ((Blocks.tower w).incl_ne (Ne.symm ht) x'.1 x.1)]
          rfl
    exact Matrix.ext fun x' x => key _ _ _ _ x' x

/-! ### Homotopy equivalences of complexes of bimodules, block by block -/

namespace Blocks

variable {C C' : Type} [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C']
  {D : DRep ℚ n C} {D' : DRep ℚ n C'} {B B' : Type} [Fintype B] [Fintype B']
  {A : B → MatRep (Fin n) (Fin n) W W} {A' : B' → MatRep (Fin n) (Fin n) W W}
  {h : B → ℤ} {h' : B' → ℤ} {z z' : ℤ} {T T' : BimoduleComplex ℚ n}

/-- The blocks of the identity are the identities of the blocks, and zero between two different
blocks. -/
theorem blockHom_id (𝔅 : Blocks D A h z) (κ : TCoords T (regular ℚ n) D) (β β' : B) :
    blockHom 𝔅 𝔅 κ κ (IsBimodHom.id T) β β' = familyDelta A β β' := by
  by_cases hβ : β = β'
  · subst hβ
    rw [blockHom_id_self, familyDelta_self]
  · rw [blockHom_id_of_ne 𝔅 κ hβ, familyDelta_of_ne _ hβ]

/-- **A homotopy equivalence of complexes of bimodules, block by block.**  Let two complexes of
graded bimodules have twisted coordinates over `R`, cut into blocks with the same shift of the
internal degrees.  The blocks of the maps of a homotopy equivalence between them are the
matrices of a homotopy equivalence between the families of the representations of the blocks,
with the blocks of the two differentials. -/
theorem nonempty_familyHtpy (𝔅 : Blocks D A h z) (𝔅' : Blocks D' A' h' z') (hz : z = z')
    (κ : TCoords T (regular ℚ n) D) (κ' : TCoords T' (regular ℚ n) D') (e : HtpyEquiv T T') :
    Nonempty (FamilyHtpy A h (fun β β₂ => blockHom 𝔅 𝔅 κ κ (IsBimodHom.d T) β β₂) A' h'
      (fun β' β₂' => blockHom 𝔅' 𝔅' κ' κ' (IsBimodHom.d T') β' β₂')) := by
  subst hz
  obtain ⟨e⟩ := e
  exact ⟨{
    F := fun β β' => blockHom 𝔅 𝔅' κ κ' e.hf β β'
    G := fun β' β => blockHom 𝔅' 𝔅 κ' κ e.hg β' β
    H := fun β β₂ => blockHom 𝔅 𝔅 κ κ e.hh β β₂
    H' := fun β' β₂' => blockHom 𝔅' 𝔅' κ' κ' e.hh' β' β₂'
    hF := fun β β' hne => blockHom_eq_zero 𝔅 𝔅' κ κ' e.hf hne
    hG := fun β' β hne => blockHom_eq_zero 𝔅' 𝔅 κ' κ e.hg hne
    hH := fun β β₂ hne => blockHom_eq_zero 𝔅 𝔅 κ κ e.hh hne
    hH' := fun β' β₂' hne => blockHom_eq_zero 𝔅' 𝔅' κ' κ' e.hh' hne
    hFd := fun β β' => sum_blockHom_comp_eq 𝔅 𝔅 𝔅' 𝔅' κ κ κ' κ' (IsBimodHom.d T) e.hf e.hf
      (IsBimodHom.d T') (LinearMap.ext fun m => e.f_d m) β β'
    hGd := fun β' β => sum_blockHom_comp_eq 𝔅' 𝔅' 𝔅 𝔅 κ' κ' κ κ (IsBimodHom.d T') e.hg e.hg
      (IsBimodHom.d T) (LinearMap.ext fun m => e.g_d m) β' β
    hFG := fun β β₂ => by
      rw [sum_blockHom_comp_eq_id_add 𝔅 𝔅' κ κ' e.hf e.hg e.hh e.gf β β₂, blockHom_id]
      abel
    hGF := fun β' β₂' => by
      rw [sum_blockHom_comp_eq_id_add 𝔅' 𝔅 κ' κ e.hg e.hf e.hh' e.fg β' β₂', blockHom_id]
      abel }⟩

end Blocks

/-- The blocks of the differential of the tower of the models of the crossings of a word over
the bimodule `R` are the homomorphisms `towerD`. -/
theorem blockHom_d_tower (w : List (Letter W)) (t t' : towerVtx w) :
    Blocks.blockHom (Blocks.tower w) (Blocks.tower w) (TCoords.tower (word w) (regular ℚ n))
      (TCoords.tower (word w) (regular ℚ n)) (IsBimodHom.d _) t t' = towerD w t t' := by
  refine MatRep.hom_ext ?_
  rw [Blocks.blockHom_val, towerD_val]
  exact congrArg (fun M => Blocks.blockMat (Blocks.tower w) (Blocks.tower w) M t t')
    (TCoords.toRCoords_diffMat _)

/-- **Transfer of a homotopy equivalence of towers to the cubes of matrix representations.**
If the towers of the models of the crossings of two words over the bimodule `R` are homotopy
equivalent, and the shifts of the internal degrees of the two words agree, there are matrices of
a homotopy equivalence between the families of the matrix representations at the vertices of
the two cubes, with the differentials `towerD`. -/
theorem nonempty_familyHtpy_tower (w w' : List (Letter W))
    (hz : towerShift w = towerShift w')
    (e : HtpyEquiv (tower (word w) (regular ℚ n)) (tower (word w') (regular ℚ n))) :
    Nonempty (FamilyHtpy (towerRep w) (towerHDeg w) (towerD w) (towerRep w') (towerHDeg w')
      (towerD w')) := by
  obtain ⟨X⟩ := (Blocks.tower w).nonempty_familyHtpy (Blocks.tower w') hz
    (TCoords.tower (word w) (regular ℚ n)) (TCoords.tower (word w') (regular ℚ n)) e
  exact ⟨X.congr 0 (fun _ => (add_zero _).symm) (fun _ => (add_zero _).symm)
    (fun t t' => (blockHom_d_tower w t t').symm) (fun k k' => (blockHom_d_tower w' k k').symm)⟩

/-! ### The cube with the degrees of the complexes of the crossings -/

/-- The degree of a block of a crossing in the complex of the crossing, in which the copy of the
bimodule is in degree `0`: the degrees `0` and `1` for the model `Fm`, and `-1` and `0` for the
model `Fp`. -/
def Letter.deg (ℓ : Letter W) (b : Bool) : ℤ :=
  (if b then 1 else 0) - (if ℓ.sign then 0 else 1)

/-- The number of the crossings of a word with the sign `true` minus the number of its
crossings with the sign `false`. -/
def writhe : List (Letter W) → ℤ
  | [] => 0
  | ℓ :: w => writhe w + if ℓ.sign then 1 else -1

theorem Letter.deg_eq (ℓ : Letter W) (b : Bool) :
    ℓ.deg b = ℓ.hdeg b + if ℓ.sign then 1 else -1 := by
  unfold Letter.deg Letter.hdeg
  cases ℓ.sign <;> cases b <;> norm_num

/-- The degree of a vertex of the cube of a word: the sum of the degrees of the chosen blocks
in the complexes of the crossings. -/
def cubeDeg : (w : List (Letter W)) → towerVtx w → ℤ
  | [], _ => 0
  | ℓ :: w, t => cubeDeg w (t : towerVtx w × Bool).1 + ℓ.deg (t : towerVtx w × Bool).2

/-- The degree of a vertex of the cube of a word is its homological degree in the tower of the
models, shifted by the writhe of the word. -/
theorem cubeDeg_eq : ∀ (w : List (Letter W)) (t : towerVtx w),
    cubeDeg w t = towerHDeg w t + writhe w
  | [], _ => (add_zero _).symm
  | ℓ :: w, t => by
    show cubeDeg w (t : towerVtx w × Bool).1 + ℓ.deg (t : towerVtx w × Bool).2 =
      towerHDeg w (t : towerVtx w × Bool).1 + ℓ.hdeg (t : towerVtx w × Bool).2 +
        (writhe w + if ℓ.sign then 1 else -1)
    rw [cubeDeg_eq w, Letter.deg_eq]
    ring

/-- The differential of the cube of a word, by recursion on the word: the Leibniz rule for the
differential of the cube of the shorter word and the differential of the last crossing, with
the sign of the degree of the vertex of the shorter cube. -/
def cubeD : (w : List (Letter W)) → (t t' : towerVtx w) → (towerRep w t ⟶ towerRep w t')
  | [], _, _ => 0
  | ℓ :: w, t, t' =>
    MatRep.whiskerRight (cubeD w (t : towerVtx w × Bool).1 (t' : towerVtx w × Bool).1)
          (ℓ.rep (t : towerVtx w × Bool).2) ≫
        familyDelta (fun s => (towerRep w (t' : towerVtx w × Bool).1).comp (ℓ.rep s))
          (t : towerVtx w × Bool).2 (t' : towerVtx w × Bool).2 +
      ((cubeDeg w (t : towerVtx w × Bool).1).negOnePow : ℤ) •
        (familyDelta (fun r => (towerRep w r).comp (ℓ.rep (t : towerVtx w × Bool).2))
            (t : towerVtx w × Bool).1 (t' : towerVtx w × Bool).1 ≫
          MatRep.whiskerLeft (towerRep w (t' : towerVtx w × Bool).1)
            (ℓ.D (t : towerVtx w × Bool).2 (t' : towerVtx w × Bool).2))

/-- The signs at the vertices of the cube of a word that relate the differential of the cube to
the blocks of the differential of the tower of the models. -/
def towerSign : (w : List (Letter W)) → towerVtx w → ℤˣ
  | [], _ => 1
  | _ :: w, t => towerSign w (t : towerVtx w × Bool).1 *
      if (t : towerVtx w × Bool).2 then (writhe w).negOnePow else 1

/-- The differential of the cube of a word is the matrix of the blocks of the differential of
the tower of the models, up to the signs at the vertices. -/
theorem cubeD_eq : ∀ (w : List (Letter W)) (t t' : towerVtx w),
    cubeD w t t' = (towerSign w t * towerSign w t') • towerD w t t'
  | [], _, _ => (smul_zero _).symm
  | ℓ :: w, t, t' => by
    have key : ∀ (t₁ t₁' : towerVtx w) (b b' : Bool),
        MatRep.whiskerRight (cubeD w t₁ t₁') (ℓ.rep b) ≫
            familyDelta (fun s => (towerRep w t₁').comp (ℓ.rep s)) b b' +
          ((cubeDeg w t₁).negOnePow : ℤ) •
            (familyDelta (fun r => (towerRep w r).comp (ℓ.rep b)) t₁ t₁' ≫
              MatRep.whiskerLeft (towerRep w t₁') (ℓ.D b b')) =
        ((towerSign w t₁ * if b then (writhe w).negOnePow else 1) *
            (towerSign w t₁' * if b' then (writhe w).negOnePow else 1)) •
          (MatRep.whiskerRight (towerD w t₁ t₁') (ℓ.rep b) ≫
              familyDelta (fun s => (towerRep w t₁').comp (ℓ.rep s)) b b' +
            ((towerHDeg w t₁).negOnePow : ℤ) •
              (familyDelta (fun r => (towerRep w r).comp (ℓ.rep b)) t₁ t₁' ≫
                MatRep.whiskerLeft (towerRep w t₁') (ℓ.D b b'))) := by
      intro t₁ t₁' b b'
      rw [smul_add]
      congr 1
      · by_cases hb : b = b'
        · subst hb
          rw [familyDelta_self, Category.comp_id, Category.comp_id, cubeD_eq w t₁ t₁',
            mul_mul_mul_comm, Int.units_mul_self, mul_one, Units.smul_def, Units.smul_def]
          exact (MatRep.compRight W (ℓ.rep b)).map_zsmul
        · rw [familyDelta_of_ne _ hb, Limits.comp_zero, Limits.comp_zero, smul_zero]
      · by_cases ht : t₁ = t₁'
        · subst ht
          rw [familyDelta_self, Category.id_comp]
          by_cases hbb : b = false ∧ b' = true
          · obtain ⟨rfl, rfl⟩ := hbb
            rw [if_neg Bool.false_ne_true, if_pos rfl, mul_one, ← mul_assoc,
              Int.units_mul_self, one_mul, ← Units.smul_def, ← Units.smul_def, smul_smul,
              cubeDeg_eq, Int.negOnePow_add, mul_comm]
          · have h0 : MatRep.whiskerLeft (towerRep w t₁) (ℓ.D b b') = 0 := by
              rw [ℓ.D_eq_zero hbb]
              exact (MatRep.compLeft (towerRep w t₁) W).map_zero _ _
            rw [h0, smul_zero, smul_zero, smul_zero]
        · rw [familyDelta_of_ne _ ht, Limits.zero_comp, smul_zero, smul_zero, smul_zero]
    exact key (t : towerVtx w × Bool).1 (t' : towerVtx w × Bool).1 (t : towerVtx w × Bool).2
      (t' : towerVtx w × Bool).2

/-- **Transfer of a homotopy equivalence of towers to the cubes of the words.**  If two words
have the same writhe and the same shift of the internal degrees, and the towers of the models of
their crossings over the bimodule `R` are homotopy equivalent, there are matrices of a homotopy
equivalence between the families of the matrix representations at the vertices of the two
cubes, with the differentials of the cubes. -/
theorem nonempty_familyHtpy_cube (w w' : List (Letter W)) (hw : writhe w = writhe w')
    (hz : towerShift w = towerShift w')
    (e : HtpyEquiv (tower (word w) (regular ℚ n)) (tower (word w') (regular ℚ n))) :
    Nonempty (FamilyHtpy (towerRep w) (cubeDeg w) (cubeD w) (towerRep w') (cubeDeg w')
      (cubeD w')) := by
  obtain ⟨X⟩ := nonempty_familyHtpy_tower w w' hz e
  exact ⟨(X.gauge (towerSign w) (towerSign w')).congr (writhe w) (cubeDeg_eq w)
    (fun k => by rw [cubeDeg_eq, hw]) (cubeD_eq w) (cubeD_eq w')⟩

/-- **The braid relation for the cubes.**  For two crossings `a`, `b` of one sign and with the
same internal grading, of the neighbouring strands `i`, `i + 1` and `i + 1`, `i + 2`, the cubes
of the words `a b a` and `b a b` are related by the matrices of a homotopy equivalence. -/
theorem nonempty_familyHtpy_braid (a b : Letter W) (hs : a.sign = b.sign)
    (hk : a.shift = b.shift) (hab : a.j = b.i) (ha : a.i.val + 1 = a.j.val)
    (hb : b.i.val + 1 = b.j.val) :
    Nonempty (FamilyHtpy (towerRep [a, b, a]) (cubeDeg [a, b, a]) (cubeD [a, b, a])
      (towerRep [b, a, b]) (cubeDeg [b, a, b]) (cubeD [b, a, b])) := by
  refine nonempty_familyHtpy_cube _ _ ?_ ?_ ?_
  · simp only [writhe, hs]
  · simp only [towerShift, hk]
  · obtain ⟨i, j, s, k, hij, hsym⟩ := a
    obtain ⟨j', l, s', k', hjl, hsym'⟩ := b
    simp only at hs hab ha hb
    subst hs hab
    exact htpyEquiv_tower_braid s i j l ha hb

/-- **The cancellation of two crossings for the cubes.**  For two crossings `a`, `b` of the
same two strands and of opposite signs, whose internal gradings add up to that of the bimodule
`R`, the cube of the word `a b` and the cube of the empty word are related by the matrices of a
homotopy equivalence. -/
theorem nonempty_familyHtpy_cancel (a b : Letter W) (hi : a.i = b.i) (hj : a.j = b.j)
    (hs : a.sign ≠ b.sign) (hk : a.shift + b.shift = -2) :
    Nonempty (FamilyHtpy (towerRep [a, b]) (cubeDeg [a, b]) (cubeD [a, b])
      (towerRep ([] : List (Letter W))) (cubeDeg []) (cubeD [])) := by
  refine nonempty_familyHtpy_cube _ _ ?_ ?_ ?_
  · obtain ⟨i, j, s, k, hij, hsym⟩ := a
    obtain ⟨i', j', s', k', hij', hsym'⟩ := b
    simp only at hs
    cases s <;> cases s' <;> simp [writhe] at hs ⊢
  · simp only [towerShift]
    omega
  · obtain ⟨i, j, s, k, hij, hsym⟩ := a
    obtain ⟨i', j', s', k', hij', hsym'⟩ := b
    simp only at hi hj hs
    subst hi hj
    exact htpyEquiv_tower_cancel s s' hs i j hij

end Soergel
