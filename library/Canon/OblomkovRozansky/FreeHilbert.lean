import Canon.Lemmas.OblomkovRozansky.FreeHilbertCover
import Canon.MatrixFactorization.Equivariant.Cochain
import Canon.OblomkovRozansky.Space
import Mathlib.Data.List.Lex
import Mathlib.Order.PiLex

/-!
# The stable locus of the free flag Hilbert scheme

The free flag Hilbert scheme of Oblomkov and Rozansky is the quotient by the Borel subgroup `B` of
the open set of the triples `(X, Y, v)`, `X` upper and `Y` strictly upper triangular, in which the
vector `v` generates `ℂⁿ` under the two matrices.  The quotient is not formed here: the objects on
it are `B`-equivariant objects on the affine space of all triples, looked at on this open set.

## Main definitions

* `OblomkovRozansky.freeTripleSpace n`: the space of the triples with its action of `B × T_sc`.
* `OblomkovRozansky.stableLocus n`: the open set of the stable triples.
* `OblomkovRozansky.chartMinor w`: the semi-invariant function of a tuple of words; those of the
  finitely many `ChartIndex n` cut out the cover of the stable locus by affine charts.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

variable {n : ℕ}

/-- A triple of an upper triangular matrix, a strictly upper triangular matrix and a vector: a
point of the whole product `𝔟 × 𝔫 × ℂⁿ`.  It need not be stable: the open subset `ℂ⟨X, Y⟩ v = ℂⁿ`
is `OblomkovRozansky.stableLocus`.  The free flag Hilbert scheme is the quotient of the stable
triples by `B`: `OblomkovRozansky.FreeHilbertQuotient.exists_quotient`.

See more: oblomkov-rozansky-knot-homology-sheaves p.6
Convention: the whole product `𝔟 × 𝔫 × V`, whose points need not be stable; the open subset `ℂ⟨X, Y⟩ v = V` that p.6 takes is `OblomkovRozansky.stableLocus`. -/
@[ext]
structure FreeTriple (n : ℕ) where
  /-- The upper triangular matrix. -/
  X : Matrix (Fin n) (Fin n) ℂ
  /-- The strictly upper triangular matrix. -/
  Y : Matrix (Fin n) (Fin n) ℂ
  /-- The vector. -/
  v : Fin n → ℂ
  upper : X.BlockTriangular id
  strictlyUpper : ∀ ⦃i j : Fin n⦄, j ≤ i → Y i j = 0

namespace FreeTriple

/-- The two matrices of a triple, as a family. -/
def pair (p : FreeTriple n) : Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
  ![p.X, p.Y]

theorem blockTriangular_pair (p : FreeTriple n) (a : Fin 2) : (p.pair a).BlockTriangular id := by
  fin_cases a
  · exact p.upper
  · exact fun _ _ h => p.strictlyUpper h.le

/-- The matrix in `GL n` of the element of the Borel subgroup in a group element. -/
abbrev matrixPart (h : EquivGroup Unit n 1) : GL (Fin n) ℂ :=
  (h.2.1 0 : GL (Fin n) ℂ)

theorem blockTriangular_matrixPart (h : EquivGroup Unit n 1) :
    (matrixPart h : Matrix (Fin n) (Fin n) ℂ).BlockTriangular id :=
  (h.2.1 0).2

/-- The factors by which `(λ, μ)` scales `X` and `Y`. -/
def pairFactor (h : EquivGroup Unit n 1) : Fin 2 → ℂ :=
  ![((h.2.2.1 : ℂ) ^ 2)⁻¹, (h.2.2.1 : ℂ) ^ 2 * (h.2.2.2 : ℂ) ^ 2]

/-- The action `(b, λ, μ) • (X, Y, v) = (λ⁻² b X b⁻¹, λ² μ² b Y b⁻¹, λ b v)`. -/
instance : MulAction (EquivGroup Unit n 1) (FreeTriple n) where
  smul h p :=
    { X := pairFactor h 0 • conj (matrixPart h) p.pair 0
      Y := pairFactor h 1 • conj (matrixPart h) p.pair 1
      v := (h.2.2.1 : ℂ) • (matrixPart h : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.v
      upper := fun i j hij => by
        simp [blockTriangular_conj (blockTriangular_matrixPart h) p.blockTriangular_pair 0 hij]
      strictlyUpper := fun i j hij => by
        rcases hij.lt_or_eq with hij | rfl
        · simp [blockTriangular_conj (blockTriangular_matrixPart h) p.blockTriangular_pair 1 hij]
        · rw [Matrix.smul_apply, conj_apply_self (blockTriangular_matrixPart h)
            p.blockTriangular_pair]
          simp [pair, p.strictlyUpper le_rfl] }
  one_smul p := by
    refine FreeTriple.ext ?_ ?_ ?_
    · show pairFactor (1 : EquivGroup Unit n 1) 0 • conj (matrixPart 1) p.pair 0 = p.X
      simp [pairFactor, conj, pair, matrixPart]
    · show pairFactor (1 : EquivGroup Unit n 1) 1 • conj (matrixPart 1) p.pair 1 = p.Y
      simp [pairFactor, conj, pair, matrixPart]
    · show ((1 : ℂˣ) : ℂ) • (matrixPart (1 : EquivGroup Unit n 1) : Matrix (Fin n) (Fin n) ℂ)
        *ᵥ p.v = p.v
      simp [matrixPart]
  mul_smul g h p := by
    refine FreeTriple.ext ?_ ?_ ?_
    · show pairFactor (g * h) 0 • conj (matrixPart (g * h)) p.pair 0 =
        pairFactor g 0 • conj (matrixPart g)
          ![pairFactor h 0 • conj (matrixPart h) p.pair 0,
            pairFactor h 1 • conj (matrixPart h) p.pair 1] 0
      simp [pairFactor, conj, matrixPart, mul_pow, smul_smul, mul_assoc, mul_comm]
    · show pairFactor (g * h) 1 • conj (matrixPart (g * h)) p.pair 1 =
        pairFactor g 1 • conj (matrixPart g)
          ![pairFactor h 0 • conj (matrixPart h) p.pair 0,
            pairFactor h 1 • conj (matrixPart h) p.pair 1] 1
      simp [pairFactor, conj, matrixPart, mul_pow, smul_smul, mul_assoc]
      congr 1
      ring
    · show (((g * h).2.2.1 : ℂˣ) : ℂ) • (matrixPart (g * h) : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.v =
        (g.2.2.1 : ℂ) • (matrixPart g : Matrix (Fin n) (Fin n) ℂ) *ᵥ
          ((h.2.2.1 : ℂ) • (matrixPart h : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.v)
      simp [matrixPart, mulVec_smul, smul_smul, mulVec_mulVec]

/-- The matrices of a moved triple. -/
theorem pair_smul (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    (h • p).pair = fun a => pairFactor h a • conj (matrixPart h) p.pair a := by
  funext a
  fin_cases a <;> rfl

/-- The vector of a moved triple. -/
theorem v_smul (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    (h • p).v = (h.2.2.1 : ℂ) • (matrixPart h : Matrix (Fin n) (Fin n) ℂ) *ᵥ p.v :=
  rfl

/-- The regular functions: the polynomials in the entries of `X`, `Y` and `v`. -/
def functions (n : ℕ) : Subalgebra ℂ (FreeTriple n → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun (q : Fin 2 × Fin n × Fin n) p => p.pair q.1 q.2.1 q.2.2) ∪
    Set.range fun (i : Fin n) p => p.v i)

/-- An entry of one of the two matrices, as a regular function. -/
def entry (a : Fin 2) (i j : Fin n) : functions n :=
  ⟨fun p => p.pair a i j, Algebra.subset_adjoin (Or.inl ⟨(a, i, j), rfl⟩)⟩

/-- An entry of the vector, as a regular function. -/
def vecEntry (i : Fin n) : functions n :=
  ⟨fun p => p.v i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩

/-- The triples are an affine variety. -/
theorem isCoordinateRing_functions : IsCoordinateRing (functions n) := by
  refine isCoordinateRing_adjoin (Subalgebra.fg_def.2 ⟨_, (Set.finite_range _).union
    (Set.finite_range _), rfl⟩) (fun p q h => FreeTriple.ext
      (Matrix.ext fun i j => h _ (Or.inl ⟨(0, i, j), rfl⟩))
      (Matrix.ext fun i j => h _ (Or.inl ⟨(1, i, j), rfl⟩))
      (funext fun i => h _ (Or.inr ⟨i, rfl⟩))) fun χ => ?_
  have h0 (a : Fin 2) (i j : Fin n) (h : ∀ p : FreeTriple n, p.pair a i j = 0) :
      χ (entry a i j) = 0 :=
    (congrArg χ (Subtype.ext (funext h))).trans (map_zero χ)
  refine ⟨{
    X := Matrix.of fun i j => χ (entry 0 i j)
    Y := Matrix.of fun i j => χ (entry 1 i j)
    v := fun i => χ (vecEntry i)
    upper := fun i j h => h0 0 i j fun p => p.upper h
    strictlyUpper := fun i j h => h0 1 i j fun p => p.strictlyUpper h }, ?_⟩
  rintro _ (⟨⟨a, i, j⟩, rfl⟩ | ⟨i, rfl⟩)
  · fin_cases a <;> rfl
  · rfl

/-- The value at a point, as a homomorphism on regular functions. -/
def evalAt (p : FreeTriple n) : functions n →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (functions n).val

end FreeTriple

open FreeTriple

/-- The regular functions of the group `B`, the trivial group standing for `G`. -/
abbrev unitFunctions : Subalgebra ℂ (Unit → ℂ) :=
  ⊤

theorem inv_matrixPart_mem (i j : Fin n) :
    (fun h : EquivGroup Unit n 1 =>
      ((matrixPart h)⁻¹ : GL (Fin n) ℂ).1 i j) ∈ equivGroupRing unitFunctions n 1 := by
  let E := equivGroupRing unitFunctions n 1
  let M : Matrix (Fin n) (Fin n) E := Matrix.of fun i j =>
    ⟨fun h => ((h.2.1 0 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j,
      Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))⟩
  let D : E := ∏ k : Fin n, ⟨fun h => (((h.2.1 0 : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) k k)⁻¹,
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, k), rfl⟩))⟩
  convert (D * M.adjugate i j).2 using 1
  funext h
  let ev : E →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) h).comp E.val
  show ((matrixPart h)⁻¹ : GL (Fin n) ℂ).1 i j = ev (D * M.adjugate i j)
  have hM : M.map ev = (matrixPart h : Matrix (Fin n) (Fin n) ℂ) := rfl
  have hA : ev (M.adjugate i j) = (matrixPart h : Matrix (Fin n) (Fin n) ℂ).adjugate i j := by
    rw [← hM, ← AlgHom.mapMatrix_apply, ← AlgHom.map_adjugate]
    rfl
  rw [map_mul, hA, Matrix.coe_units_inv, inv_def, Matrix.smul_apply,
    det_of_isUpperTriangular (blockTriangular_matrixPart h), map_prod, Ring.inverse_eq_inv',
    ← Finset.prod_inv_distrib]
  rfl

theorem regular_smul_freeTriple {a : FreeTriple n → ℂ} (ha : a ∈ functions n) :
    (fun q : EquivGroup Unit n 1 × FreeTriple n => a (q.1 • q.2)) ∈
      prodRing (equivGroupRing unitFunctions n 1) (functions n) := by
  let E := equivGroupRing unitFunctions n 1
  let P := prodRing E (functions n)
  have hl : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
  have hl' : (fun h : EquivGroup Unit n 1 => (h.2.2.1 : ℂ)⁻¹) ∈ E :=
    Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hm : (fun h : EquivGroup Unit n 1 => (h.2.2.2 : ℂ)) ∈ E :=
    Algebra.subset_adjoin (Or.inr
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))
  have hg : ∀ i j : Fin n,
      (fun h : EquivGroup Unit n 1 => (matrixPart h : Matrix (Fin n) (Fin n) ℂ) i j) ∈ E :=
    fun i j => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, j), rfl⟩)))
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨b, i, j⟩, rfl⟩ | ⟨i, rfl⟩
    · have hs : (fun h : EquivGroup Unit n 1 => pairFactor h b) ∈ E := by
        fin_cases b
        · convert E.mul_mem hl' hl' using 1
          funext h
          simp [pairFactor, sq]
        · convert E.mul_mem (E.mul_mem hl hl) (E.mul_mem hm hm) using 1
          funext h
          simp [pairFactor, sq]
      convert Subalgebra.sum_mem P fun k (_ : k ∈ Finset.univ) =>
        Subalgebra.sum_mem P fun l (_ : l ∈ Finset.univ) =>
          P.mul_mem (fst_mem_prodRing (R' := functions n)
              (E.mul_mem hs (E.mul_mem (hg i k) (inv_matrixPart_mem l j))))
            (snd_mem_prodRing (R := E) (entry b k l).2) using 1
      funext q
      show (q.1 • q.2).pair b i j = _
      rw [pair_smul]
      simp only [Matrix.smul_apply, conj, Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply,
        smul_eq_mul, Finset.mul_sum, Finset.sum_mul, entry]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    · convert Subalgebra.sum_mem P fun k (_ : k ∈ Finset.univ) =>
        P.mul_mem (fst_mem_prodRing (R' := functions n) (E.mul_mem hl (hg i k)))
          (snd_mem_prodRing (R := E) (vecEntry k).2) using 1
      funext q
      show (q.1 • q.2).v i = _
      simp [v_smul, mulVec, dotProduct, Finset.mul_sum, vecEntry, mul_assoc]
  | algebraMap c => exact P.algebraMap_mem c
  | add x y _ _ hx hy => exact P.add_mem hx hy
  | mul x y _ _ hx hy => exact P.mul_mem hx hy

/-- An action, its multiplication replaced by an equal one. -/
protected abbrev _root_.MulAction.copy {M Z : Type*} [Monoid M] (A : MulAction M Z)
    (f : M → Z → Z) (hf : ∀ m z, A.smul m z = f m z) : MulAction M Z where
  smul := f
  one_smul z := (hf 1 z).symm.trans (A.one_smul z)
  mul_smul m k z := by
    show f (m * k) z = f m (f k z)
    rw [← hf, ← hf, ← hf]
    exact A.mul_smul m k z

/-- `T_sc` acts on the two matrices of a triple by `torusScaling`. -/
theorem torusScaling_conj (h : EquivGroup Unit n 1) (p : FreeTriple n) :
    torusScaling h.2.2 ((matrixPart h).1 * p.X * (matrixPart h)⁻¹.1,
      (matrixPart h).1 * p.Y * (matrixPart h)⁻¹.1) = ((h • p).X, (h • p).Y) := by
  show _ = (pairFactor h 0 • conj (matrixPart h) p.pair 0,
    pairFactor h 1 • conj (matrixPart h) p.pair 1)
  simp [torusScaling, pairFactor, conj, pair]

/-- The triple `(λ⁻² b X b⁻¹, λ² μ² b Y b⁻¹, λ b v)`. -/
def moveTriple (h : EquivGroup Unit n 1) (p : FreeTriple n) : FreeTriple n :=
  let b := matrixPart h
  let q := torusScaling h.2.2 (b.1 * p.X * b⁻¹.1, b.1 * p.Y * b⁻¹.1)
  have e : q = ((h • p).X, (h • p).Y) := torusScaling_conj h p
  { X := q.1
    Y := q.2
    v := (h.2.2.1 : ℂ) • b.1 *ᵥ p.v
    upper := e ▸ (h • p).upper
    strictlyUpper := e ▸ (h • p).strictlyUpper }

theorem moveTriple_eq_smul (h : EquivGroup Unit n 1) (p : FreeTriple n) : moveTriple h p = h • p :=
  FreeTriple.ext (congrArg Prod.fst (torusScaling_conj h p))
    (congrArg Prod.snd (torusScaling_conj h p)) rfl

/-- The affine space `𝔟 × 𝔫 × ℂⁿ` of the triples `(X, Y, v)` with its action of `B × T_sc`:
`B` by conjugation on the matrices and naturally on the vector, and `(λ, μ)` by
`(λ⁻² X, λ² μ² Y, λ v)`, so that the entries of `X` are functions of weight `q²`.  In the entries of
`X` on and above the diagonal, of `Y` above it and of `v` it is an affine space whose functions are
the polynomials, and `(b, λ, μ)` moves `(X, Y, v)` to `(λ⁻² b X b⁻¹, λ² μ² b Y b⁻¹, λ b v)`:
`OblomkovRozansky.exists_coordinates_freeTripleSpace`.  The triples whose vector generates `ℂⁿ` are
an open subset of this space, `stableLocus n`, and only the latter has the free flag Hilbert scheme
as its quotient by `B`.

See more: oblomkov-rozansky-knot-homology-sheaves p.6
See more: oblomkov-rozansky-knot-homology-sheaves p.6, the weights of `T_sc`
Convention: all triples of the product `𝔟 × 𝔫 × V` of p.6 are points; its open subset `ℂ⟨X, Y⟩ v = V` is `stableLocus`. `T_sc` acts on the points by the weights of p.6. The space is given by its points and its algebra of polynomial functions, and the group `G` of the general setting is trivial. In full: `T_sc` acts by the weights of p.6, `(λ, μ) (X, Y, v) = (λ⁻² X, λ² μ² Y, λ v)`; as functions the entries of `X` then have weight `q²`. All triples of `𝔟 × 𝔫 × V` are points, also those outside of the open subset `ℂ⟨X, Y⟩ v = V`. The space is given by its points and its algebra of polynomial functions, and the group `G` of the general setting is the trivial one. -/
def freeTripleSpace (n : ℕ) : BorelSpace Unit unitFunctions n 1 where
  Point := FreeTriple n
  action := MulAction.copy
    { smul := moveTriple
      one_smul := fun p => (moveTriple_eq_smul 1 p).trans (one_smul _ p)
      mul_smul := fun g h p => by
        show moveTriple (g * h) p = moveTriple g (moveTriple h p)
        simp only [moveTriple_eq_smul, mul_smul] }
    (· • ·) moveTriple_eq_smul
  ring := functions n
  variety := isCoordinateRing_functions
  regular_inv := fun _ _ => Algebra.mem_top
  regular_smul := fun _ ha => regular_smul_freeTriple ha

/-- The stable locus, whose quotient by `B` is the free flag Hilbert scheme: the triples in which
`v` lies in no proper subspace preserved by `X` and `Y`, that is `ℂ⟨X, Y⟩ v = ℂⁿ`. They are the
triples for which the algebra generated by `X` and `Y` carries `v` to every vector
(`OblomkovRozansky.mem_stableLocus_iff_adjoin`), and their quotient by `B` is the scheme
`freeHilbertScheme n` (`OblomkovRozansky.FreeHilbertQuotient.exists_quotient`).

See more: oblomkov-rozansky-knot-homology-sheaves p.15; p.6 -/
def stableLocus (n : ℕ) : Set (FreeTriple n) :=
  {p | IsCyclic p.pair p.v}

/-- A triple is stable exactly if the algebra generated by `X` and `Y` carries `v` to every
vector. -/
theorem mem_stableLocus_iff_adjoin (p : FreeTriple n) :
    p ∈ stableLocus n ↔ ∀ w, ∃ f ∈ Algebra.adjoin ℂ {p.X, p.Y}, f *ᵥ p.v = w := by
  rw [stableLocus, Set.mem_ofPred_eq, isCyclic_iff_adjoin]
  simp [pair, Matrix.range_cons, Set.pair_comm]

/-- The generic pair of matrices. -/
def genericPair (n : ℕ) : Fin 2 → Matrix (Fin n) (Fin n) (functions n) :=
  fun a => Matrix.of (entry a)

theorem map_genericPair (p : FreeTriple n) :
    (fun a => (genericPair n a).map (evalAt p)) = p.pair :=
  rfl

/-- The product of the corner minors of the matrix of the vectors that a tuple of words in `X`
and `Y` makes from `v`, as a regular function of the triple.  The loci where these functions are
nonzero serve as the affine charts of a Čech cover of the stable locus.  As on the page's charts `B`
acts freely on each of them, with a slice (`OblomkovRozansky.evalAt_chartMinor_ne_zero_iff`), and
their union is the stable locus (`OblomkovRozansky.mem_stableLocus_iff_exists_chartMinor`).  From
`n = 3` on the page's own charts need not be these, but the cohomology does not depend on the cover:
it is a right derived functor (`OblomkovRozansky.PeriodicComplex.bijective_toRightDerived`).  Over
one chart of size `n` those of size `n + 1` are the loci of the homogeneous coordinates of the fibre
(`OblomkovRozansky.cornerMinors_extend`), the projective space of p. 15
(`OblomkovRozansky.isCyclic_extend_iff`).

See more: oblomkov-rozansky-knot-homology-sheaves p.15; p.20
Convention: the affine charts of the cover are taken as the loci where such a function is nonzero, one for each tuple built from the combinatorial data of the page; these are open sets stable under `B`, whose union is the stable locus. -/
def chartMinor (w : Fin n → List (Fin 2)) : functions n :=
  cornerMinors (wordMatrix (genericPair n) vecEntry w)

/-- The value of a chart minor. -/
theorem evalAt_chartMinor (p : FreeTriple n) (w : Fin n → List (Fin 2)) :
    evalAt p (chartMinor w) = cornerMinors (wordMatrix p.pair p.v w) := by
  exact (cornerMinors_wordMatrix_map (evalAt p : functions n →+* ℂ) (Z := genericPair n)
    (v := vecEntry) w).symm

/-- The character by which a chart minor changes. -/
def chartWeight (w : Fin n → List (Fin 2)) (h : EquivGroup Unit n 1) : ℂ :=
  (∏ i, ∏ r ∈ Finset.Ici i, (h.2.2.1 : ℂ) * ((w r).map (pairFactor h)).prod) *
    ∏ i, ∏ r ∈ Finset.Ici i, (matrixPart h : Matrix (Fin n) (Fin n) ℂ) r r

/-- The chart minors are semi-invariant. -/
theorem evalAt_smul_chartMinor (h : EquivGroup Unit n 1) (p : FreeTriple n)
    (w : Fin n → List (Fin 2)) :
    evalAt (h • p) (chartMinor w) = chartWeight w h * evalAt p (chartMinor w) := by
  rw [evalAt_chartMinor, evalAt_chartMinor, pair_smul, v_smul,
    cornerMinors_wordMatrix_smul, cornerMinors_wordMatrix_conj (blockTriangular_matrixPart h),
    chartWeight, mul_assoc]

/-- The chart tuples of words of length `n`. -/
def chartTuples : ∀ n, Set (Fin n → List (Fin 2))
  | 0 => Set.univ
  | n + 1 => chartWords (Fin 2) n

/-- The index set of the affine cover, ordered lexicographically. -/
abbrev ChartIndex (n : ℕ) : Type :=
  {w : Lex (Fin n → List (Fin 2)) // ofLex w ∈ chartTuples n}

instance (n : ℕ) : Finite (ChartIndex n) := by
  have h : (chartTuples n).Finite := by
    cases n with
    | zero => exact Set.toFinite _
    | succ n => exact finite_chartWords (Fin 2) n
  have := h.to_subtype
  exact Finite.of_injective (fun w : ChartIndex n => (⟨ofLex w.1, w.2⟩ : chartTuples n))
    fun a b e => Subtype.ext (congrArg Subtype.val e)

noncomputable instance (n : ℕ) : Fintype (ChartIndex n) :=
  Fintype.ofFinite _

/-- The function of a chart. -/
abbrev chartFunction (w : ChartIndex n) : functions n :=
  chartMinor (ofLex w.1)

/-- The charts cover exactly the stable locus. -/
theorem mem_stableLocus_iff_exists_chart (p : FreeTriple n) :
    p ∈ stableLocus n ↔ ∃ w : ChartIndex n, evalAt p (chartFunction w) ≠ 0 := by
  cases n with
  | zero =>
    refine iff_of_true (fun W _ _ => Subsingleton.elim _ _)
      ⟨⟨toLex Fin.elim0, Set.mem_univ _⟩, ?_⟩
    simp [evalAt_chartMinor, cornerMinors]
  | succ n =>
    rw [stableLocus, Set.mem_ofPred_eq,
      isCyclic_iff_span_cornerMinors_eq_top p.blockTriangular_pair]
    constructor
    · intro h
      by_contra hcon
      push Not at hcon
      refine (bot_ne_top : (⊥ : Ideal ℂ) ≠ ⊤) (h ▸ (le_antisymm (Ideal.span_le.2 ?_) bot_le).symm)
      rintro _ ⟨w, hw, rfl⟩
      exact (evalAt_chartMinor p w).symm.trans (hcon ⟨toLex w, hw⟩)
    · rintro ⟨w, hw⟩
      refine Ideal.eq_top_of_isUnit_mem _
        (Ideal.subset_span ⟨ofLex w.1, w.2, rfl⟩) (isUnit_iff_ne_zero.2 ?_)
      show cornerMinors (wordMatrix p.pair p.v (ofLex w.1)) ≠ 0
      rwa [← evalAt_chartMinor]

/-- The stable locus is stable under the group. -/
theorem smul_mem_stableLocus (h : EquivGroup Unit n 1) {p : FreeTriple n}
    (hp : p ∈ stableLocus n) : h • p ∈ stableLocus n := by
  obtain ⟨w, hw⟩ := (mem_stableLocus_iff_exists_chart p).1 hp
  refine (mem_stableLocus_iff_exists_chart _).2 ⟨w, ?_⟩
  rw [evalAt_smul_chartMinor]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) hw <;>
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun r _ => ?_
  · refine mul_ne_zero h.2.2.1.ne_zero (List.prod_ne_zero ?_)
    simp only [List.mem_map, not_exists, not_and]
    intro a _
    fin_cases a <;> simp [pairFactor]
  · have := Matrix.det_of_isUpperTriangular (blockTriangular_matrixPart h)
    exact fun h0 => ((Matrix.isUnit_iff_isUnit_det _).1 (matrixPart h).isUnit).ne_zero
      (this.trans (Finset.prod_eq_zero (Finset.mem_univ r) h0))

/-- The translate of a regular function by a group element: `(h f) p = f (h⁻¹ p)`. -/
def functionRep (n : ℕ) : Representation ℂ (EquivGroup Unit n 1) (functions n) where
  toFun h :=
    { toFun := fun f => ⟨fun p => (f : FreeTriple n → ℂ) (h⁻¹ • p),
        section_mem_of_mem_prodRing (regular_smul_freeTriple f.2) h⁻¹⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun p => by simp)
  map_mul' g h := LinearMap.ext fun f => Subtype.ext (funext fun p => by
    simp [SemigroupAction.mul_smul])

/-- The value of a translate. -/
theorem evalAt_functionRep (h : EquivGroup Unit n 1) (f : functions n) (p : FreeTriple n) :
    evalAt p (functionRep n h f) = evalAt (h⁻¹ • p) f :=
  rfl

/-- The translates of a product. -/
theorem functionRep_mul (h : EquivGroup Unit n 1) (f g : functions n) :
    functionRep n h (f * g) = functionRep n h f * functionRep n h g :=
  rfl

/-- A chart minor is multiplied by a character under translation. -/
theorem functionRep_chartMinor (h : EquivGroup Unit n 1) (w : Fin n → List (Fin 2)) :
    functionRep n h (chartMinor w) = chartWeight w h⁻¹ • chartMinor w :=
  Subtype.ext (funext fun p => evalAt_smul_chartMinor h⁻¹ p w)

/-- Inversion of the group preserves its regular functions. -/
theorem inv_mem_equivGroupRing {f : EquivGroup Unit n 1 → ℂ}
    (hf : f ∈ equivGroupRing unitFunctions n 1) :
    (fun h => f h⁻¹) ∈ equivGroupRing unitFunctions n 1 := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨b, hb, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨⟨k, i⟩, rfl⟩) | hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨fun g => b g⁻¹, Algebra.mem_top, rfl⟩)))
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      exact inv_matrixPart_mem i j
    · obtain rfl : k = 0 := Subsingleton.elim _ _
      have hmem : (fun h : EquivGroup Unit n 1 =>
          (matrixPart h : Matrix (Fin n) (Fin n) ℂ) i i) ∈ equivGroupRing unitFunctions n 1 :=
        Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, i, i), rfl⟩)))
      convert hmem using 1
      funext h
      show (((matrixPart h)⁻¹ : GL (Fin n) ℂ).1 i i)⁻¹ = _
      refine (eq_inv_of_mul_eq_one_left ?_).symm
      exact (mul_apply_self_of_blockTriangular (blockTriangular_matrixPart h)
        (blockTriangular_matrixPart h⁻¹) i).symm.trans
          ((congrFun₂ (Units.mul_inv (matrixPart h)) i i).trans (one_apply_eq i))
    · rcases hx with rfl | rfl | rfl | rfl
      · exact Algebra.subset_adjoin (Or.inr (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))
      · exact Algebra.subset_adjoin (Or.inr (by simp))
  | algebraMap c => exact (equivGroupRing unitFunctions n 1).algebraMap_mem c
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

/-- The regular functions form a rational representation. -/
theorem isRationalRep_functionRep : IsRationalRep unitFunctions (functionRep n) := fun f => by
  have h := comp_mem_regularMaps (fun h : EquivGroup Unit n 1 => h⁻¹)
    (fun a ha => inv_mem_equivGroupRing ha)
    (curry_mem_regularMaps (regular_smul_freeTriple f.2))
  exact codRestrict_mem_regularMaps (U := (functions n).toSubmodule) h
    fun h => section_mem_of_mem_prodRing (regular_smul_freeTriple f.2) h⁻¹

end OblomkovRozansky
