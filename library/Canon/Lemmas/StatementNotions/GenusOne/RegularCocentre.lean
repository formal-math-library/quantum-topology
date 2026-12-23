/-
The twisted cocentre of the specialised De Concini-Kac form at a regular point of the torus.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentral
import Canon.Lemmas.QuantumGroup.DCK.RegularPoint
import Canon.Lemmas.StatementNotions.GenusOne.SmallBlocks

/-!
# The twisted cocentre at a regular point of the torus

Let `F` be a quotient of the specialised form with the torus of a lattice on which the `l`-th powers
of the root vectors vanish and those of the torus elements are the values of a regular point.  Its
modules have dimension at least `l ^ N`, and its own dimension is at most `l ^ (2 N + r)`.  So if
`F` has `l ^ r` blocks, they are matrix algebras, and the cocentre twisted by an automorphism has no
more dimensions than there are blocks that the automorphism fixes.

## Main results

* `StatementNotions.GenusOne.finrank_le_of_monomial`: the dimension.
* `StatementNotions.GenusOne.finrank_twistedCocentre_le_of_regular`: the twisted cocentre.
-/

open Module QuantumGroup QuantumGroup.Uq

universe u

namespace StatementNotions.GenusOne

variable {I Λ : Type*} [AddCommGroup Λ] [Fintype I] [DecidableEq I] {k : Type u} [Field k]
  {C : CartanDatum I} {R : LatticeDatum C Λ} {ζ : kˣ} {l : ℕ} {w : List I} {F : Type u} [Ring F]
  [Algebra k F]

section

variable (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hg : IsGoodValue C ζ) (hw : C.IsLongestWord w)
  (j : latticeSpecialization k R ζ →ₐ[k] F)

include hl hodd hd hζ in
/-- A quotient of the specialised form on which the central monomials are scalars has dimension at
most `l ^ (2 N + r)`. -/
theorem finrank_le_of_monomial [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (hR : Function.Injective (rootSum R)) (hj : Function.Surjective j)
    (h : ∀ p, ∃ c : k, j (latticeSpecialization.monomial R hC hg hw (l • p)) = algebraMap k F c) :
    Module.Finite k F ∧ finrank k F ≤ (l ^ w.length) ^ 2 * l ^ finrank ℤ Λ := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨b, hb⟩ := latticeSpecialization.exists_basis_monomial (R := R) hC hg hw hR
  let β := Module.finBasis ℤ Λ
  have H := latticeSpecialization.isCentralLattice_monomial hC hl hodd hd hζ hg hw β hR b hb
  let f (g : (Fin w.length → ZMod l) × (Fin (finrank ℤ Λ) → ZMod l) × (Fin w.length → ZMod l)) :=
    j (b (latticeRep β l w g))
  have hf : Submodule.span k (Set.range f) = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := hj x
    have hy : y ∈ Submodule.span k (Set.range b) := b.span_eq ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      obtain ⟨c, hc⟩ := h (latticeDiv β l w p)
      rw [← H.nsmul_div_add p, ← H.nsmul_mul, map_mul, hb, hc, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨latticeClass β l w p, congrArg j (congrFun hb _)⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul c y _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h
  refine ⟨⟨Submodule.fg_def.2 ⟨_, Set.finite_range f, hf⟩⟩, ?_⟩
  have h1 := finrank_range_le_card (R := k) f
  rw [Set.finrank, hf, finrank_top] at h1
  refine h1.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  ring

end

/-- **The twisted cocentre at a regular point of the torus**: its dimension is at most the number of
the blocks that the automorphism fixes. -/
theorem finrank_twistedCocentre_le_of_regular [IsAlgClosed k] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)
    {j : latticeSpecialization k R ζ →ₐ[k] F} [Module.Finite k F]
    (hF : finrank k F ≤ (l ^ w.length) ^ 2 * l ^ finrank ℤ Λ)
    (hpos : ∀ r, j (latticeSpecialization.ofRootLattice R
      (deConciniKacSpecialization.posRootVector k C ζ w r) ^ l) = 0)
    (hneg : ∀ r, j (latticeSpecialization.ofRootLattice R
      (deConciniKacSpecialization.negRootVector k C ζ w r) ^ l) = 0)
    {t : Multiplicative Λ →* kˣ}
    (ht : ∀ x, j (latticeSpecialization.K k R ζ (l • x)) = algebraMap k F (t (.ofAdd x)))
    (hreg : ∀ r, t (.ofAdd (rootSum R (C.wordRoot w r))) ^ 2 ≠ 1) {β : Type*} [Fintype β]
    (hβ : Fintype.card β = l ^ finrank ℤ Λ) {e : β → F} (he : ∀ b a, e b * a = a * e b)
    (he₀ : ∀ b, e b ≠ 0) (he₁ : ∑ b, e b = 1) (he₂ : ∀ b b', b ≠ b' → e b * e b' = 0)
    (θ : F →ₐ[k] F) {v : β → β} (hθ : ∀ b, θ (e b) = e (v b)) :
    finrank k (F ⧸ twistedCommutators k (θ : F →+* F)) ≤ Nat.card {b // v b = b} := by
  refine finrank_twistedCocentre_le he he₀ he₁ he₂ (d := l ^ w.length) (fun V _ _ _ _ ρ => ?_)
    (hβ ▸ hF) θ hθ
  let σ := ρ.comp (j.comp (latticeSpecialization.ofRootLattice R))
  have h1 {x : deConciniKacSpecialization k C ζ}
      (hx : j (latticeSpecialization.ofRootLattice R x ^ l) = 0) : σ (x ^ l) = 0 := by
    change ρ (j (latticeSpecialization.ofRootLattice R (x ^ l))) = 0
    rw [map_pow, hx, map_zero]
  refine pow_length_le_finrank hC hl hodd hd hζ hw σ (fun r => h1 (hpos r)) (fun r => h1 (hneg r))
    (fun μ => (t (.ofAdd (rootSum R μ)) : k)) (fun μ => ?_) fun r h => hreg r (Units.ext h)
  have h2 (n : ℕ) (x : Λ) :
      latticeSpecialization.K k R ζ x ^ n = latticeSpecialization.K k R ζ (n • x) := by
    induction n with
    | zero => rw [pow_zero, zero_smul, latticeSpecialization.K_zero]
    | succ n h => rw [pow_succ, h, latticeSpecialization.K_mul_K, succ_nsmul]
  change ρ (j (latticeSpecialization.ofRootLattice R (_ ^ l))) = _
  rw [map_pow, latticeSpecialization.ofRootLattice_K, h2, ht, AlgHom.commutes]

end StatementNotions.GenusOne
