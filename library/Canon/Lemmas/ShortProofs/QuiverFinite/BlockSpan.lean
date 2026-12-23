/-
Spanning families of blocks of generators and of lists of blocks.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.ArrowExchange
import Canon.Lemmas.ShortProofs.QuiverFinite.BlockCrossing
import Canon.Lemmas.ShortProofs.QuiverFinite.ReflectionPowerEntry
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi

/-!
# Spanning families of blocks

The algebra of the entries of one matrix is spanned by a family indexed by the exponents below `ℓ`
of the entries; the products of such families span the algebra of several blocks.

* `ShortProofs.QuiverFinite.exists_span_exch`, `exists_span_reflection`: one matrix.
* `ShortProofs.QuiverFinite.exists_span_list`: a list of blocks.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

namespace ShortProofs.QuiverFinite

variable {k : Type*} [Field k] {q : kˣ} {C : Type*} [CommRing C] {B : Type*} [Ring B]
  [Algebra k B] [Algebra C B] [Algebra k C] [IsScalarTower k C B] {N M ℓ : ℕ}

variable (C) in
/-- The algebra of the entries of a matrix of an edge with scalar `ℓ`-th powers. -/
theorem exists_span_exch (hℓ : ℓ ≠ 0) {X : Matrix (Fin N) (Fin M) B}
    (h : rMat q N * legTwo N X * legOne X M = legOne X N * legTwo M X * rMat21 q M)
    (hpow : ∀ i a, ∃ c : C, X i a ^ ℓ = algebraMap C B c) :
    ∃ s : (Fin N × Fin M → Fin ℓ) → B,
      Subalgebra.toSubmodule (Algebra.adjoin C (Set.range fun u : Fin N × Fin M => X u.1 u.2)) ≤
        Submodule.span C (Set.range s) :=
  ⟨_, adjoin_le_sortedSpan (exists_exchange_exch C h) fun u => by
    obtain ⟨c, hc⟩ := hpow u.1 u.2
    rw [hc]
    exact algebraMap_mem_higher (Nat.pos_of_ne_zero hℓ) c⟩

variable (C) in
/-- The algebra of the entries of a reflection matrix with scalar `C`, up to a cast of sizes. -/
theorem exists_span_reflection (hq : IsPrimitiveRoot (q : k) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {a b : ℕ} (ha : N = a) (hb : N = b) (P : Matrix (Fin a) (Fin b) B)
    (f : ReflectionAlgebra q N →ₐ[k] B)
    (hf : (reflGen q N).map f = P.submatrix (Fin.cast ha) (Fin.cast hb))
    (hpow : ∀ i j, ∃ c : C, f (reflectionCoeff q N ℓ i j) = algebraMap C B c) :
    ∃ s : (Fin a × Fin b → Fin ℓ) → B,
      Subalgebra.toSubmodule (Algebra.adjoin C (Set.range fun u : Fin a × Fin b => P u.1 u.2)) ≤
        Submodule.span C (Set.range s) := by
  subst ha hb
  have hA : IsReflection q P := by
    have h := (isReflection_reflGen q).1.map q f
    rwa [hf] at h
  refine ⟨_, adjoin_le_sortedSpan (exists_exchange_reflection C hA) fun u => ?_⟩
  obtain ⟨c, hc⟩ := hpow u.1 u.2
  exact pow_mem_higher_reflection P hq hℓ hℓ1 f hf u.1 u.2 hc

omit [Algebra k B] [Algebra k C] [IsScalarTower k C B] in
variable (C) in
/-- **A list of blocks**, each later one moving linearly past each earlier one, is spanned by the
products of their spanning families. -/
theorem exists_span_list {β : Type*} [DecidableEq β] {ι : β → Type*} (S : β → Set B)
    (s : ∀ x, ι x → B) [∀ x, Nonempty (ι x)]
    (hs : ∀ x, Subalgebra.toSubmodule (Algebra.adjoin C (S x)) ≤ Submodule.span C (Set.range (s x)))
    (l : List β) (hl : l.Nodup)
    (hcross : l.Pairwise fun x y => ∀ b ∈ S y, ∀ a ∈ S x,
      b * a ∈ Submodule.span C (insert 1 (S x)) * Submodule.span C (insert 1 (S y))) :
    Subalgebra.toSubmodule (Algebra.adjoin C (⋃ x ∈ l, S x)) ≤
      Submodule.span C (Set.range fun m : ∀ x, ι x => (l.map fun x => s x (m x)).prod) := by
  induction l with
  | nil =>
    simp only [List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Algebra.adjoin_empty,
      List.map_nil, List.prod_nil, Set.range_const]
    intro b hb
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hb
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨hxl, hcross⟩ := List.pairwise_cons.1 hcross
    have hunion : (⋃ y ∈ x :: l, S y) = S x ∪ ⋃ y ∈ l, S y := by
      ext b
      simp
    rw [hunion]
    refine (adjoin_union_le_mul ?_).trans ((mul_le_mul' (hs x) (ih hl hcross)).trans ?_)
    · intro b hb a ha
      obtain ⟨y, hy, hby⟩ := Set.mem_iUnion₂.1 hb
      exact mul_le_mul' le_rfl (Submodule.span_mono
        (Set.insert_subset_insert (Set.subset_biUnion_of_mem (u := S) hy))) (hxl y hy b hby a ha)
    · rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨e, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
      refine Submodule.subset_span ⟨Function.update m x e, ?_⟩
      simp only [List.map_cons, List.prod_cons, Function.update_self]
      refine congrArg _ (congrArg List.prod (List.map_congr_left fun y hy => ?_))
      rw [Function.update_of_ne (fun h : y = x => hx (h ▸ hy))]

end ShortProofs.QuiverFinite

end
