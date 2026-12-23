import Canon.Other.Proofs.HigherCategory.SegalSpace.Delooping
import Mathlib.Algebra.BigOperators.Fin

/-!
# Iterated delooping of a symmetric monoidal multi-simplicial space

The functor `(Δ^op)^m → Γ` sending `([a₁], …, [aₘ])` to the smash product `⟨a₁⟩ ∧ ⋯ ∧ ⟨aₘ⟩`, whose
points besides the base point are the `m`-tuples of edges, turns a diagram over finite pointed sets
into an `(m + n)`-uple simplicial space: the underlying `E_m`-monoidal object.
-/

open CategoryTheory Opposite Simplicial

namespace Canon

namespace SegalGamma

variable {m : ℕ}

open Classical in
/-- The pointed map induced by a map of multi-simplices: a tuple of edges goes to the tuple of
the edges covering its entries, and to the base point when an entry has none. -/
noncomputable def ofSimplicesHom {a b : MultiSimplex m} (θ : a ⟶ b) :
    mk (∏ i, (b i).len) ⟶ mk (∏ i, (a i).len) :=
  ⟨fun β ↦ if h : ∀ i, ∃ j, Covers (θ i) j (finPiFinEquiv.symm β i) then
      some (finPiFinEquiv fun i ↦ (h i).choose) else none⟩

/-- A tuple of edges goes to `γ` exactly when each entry of `γ` covers that entry of the tuple. -/
lemma ofSimplicesHom_eq_some_iff {a b : MultiSimplex m} (θ : a ⟶ b)
    (β : Fin (∏ i, (b i).len)) (γ : Fin (∏ i, (a i).len)) :
    (ofSimplicesHom θ).toFun β = some γ ↔
      ∀ i, Covers (θ i) (finPiFinEquiv.symm γ i) (finPiFinEquiv.symm β i) := by
  simp only [ofSimplicesHom]
  split_ifs with h
  · constructor
    · intro e i
      obtain rfl := Option.some.inj e
      rw [Equiv.symm_apply_apply]
      exact (h i).choose_spec
    · intro e
      refine congrArg some (finPiFinEquiv.symm.injective ?_)
      rw [Equiv.symm_apply_apply]
      exact funext fun i ↦ (h i).choose_spec.unique (e i)
  · simp only [false_iff]
    exact fun e ↦ h fun i ↦ ⟨_, e i⟩

/-- The functor `(Δ^op)^m ⥤ Γ` sending `([a₁], …, [aₘ])` to `⟨a₁⟩ ∧ ⋯ ∧ ⟨aₘ⟩`, the tuples of
edges being numbered by `finPiFinEquiv`. -/
noncomputable def ofSimplices (m : ℕ) : (MultiSimplex m)ᵒᵖ ⥤ SegalGamma where
  obj a := mk (∏ i, (a.unop i).len)
  map θ := ofSimplicesHom θ.unop
  map_id a := by
    refine Hom.ext (funext fun β ↦ ?_)
    exact (ofSimplicesHom_eq_some_iff _ β β).2 fun i ↦ by simp [Covers]
  map_comp {a b c} θ φ := by
    refine Hom.ext (funext fun β ↦ Option.ext fun γ ↦ ?_)
    show _ ↔ ((ofSimplicesHom θ.unop).toFun β).bind (ofSimplicesHom φ.unop).toFun = some γ
    rw [Option.bind_eq_some_iff, ofSimplicesHom_eq_some_iff]
    have key : ∀ i (j : Fin (a.unop i).len) (l : Fin (c.unop i).len),
        Covers (φ.unop i ≫ θ.unop i) l j ↔
          ∃ p, Covers (θ.unop i) p j ∧ Covers (φ.unop i) l p := by
      intro i j l
      rw [← ofSimplexHom_eq_some_iff,
        show ofSimplexHom (φ.unop i ≫ θ.unop i) =
            ofSimplexHom (θ.unop i) ≫ ofSimplexHom (φ.unop i) from
          ofSimplex.map_comp (θ.unop i).op (φ.unop i).op]
      show ((ofSimplexHom (θ.unop i)).toFun j).bind (ofSimplexHom (φ.unop i)).toFun = some l ↔ _
      exact Option.bind_eq_some_iff.trans (exists_congr fun p ↦
        and_congr (ofSimplexHom_eq_some_iff _ _ _) (ofSimplexHom_eq_some_iff _ _ _))
    constructor
    · intro h
      choose p hp hp' using fun i ↦ (key i _ _).1 (h i)
      exact ⟨finPiFinEquiv p,
        (ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ by rw [Equiv.symm_apply_apply]; exact hp i,
        (ofSimplicesHom_eq_some_iff _ _ _).2 fun i ↦ by rw [Equiv.symm_apply_apply]; exact hp' i⟩
    · rintro ⟨p, hp, hp'⟩ i
      rw [ofSimplicesHom_eq_some_iff] at hp hp'
      exact (key i _ _).2 ⟨_, hp i, hp' i⟩

end SegalGamma

namespace MultiSimplex

/-- The first `m` indices of an `(m + n)`-fold multi-simplex. -/
def outerProj (m n : ℕ) : MultiSimplex (m + n) ⥤ MultiSimplex m :=
  Functor.pi' fun i ↦ Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (Fin.castAdd n i)

/-- The last `n` indices of an `(m + n)`-fold multi-simplex. -/
def innerProj (m n : ℕ) : MultiSimplex (m + n) ⥤ MultiSimplex n :=
  Functor.pi' fun i ↦ Pi.eval (fun _ : Fin (m + n) ↦ SimplexCategory) (Fin.natAdd m i)

end MultiSimplex

namespace GammaSpace

/-- The index of `m`-fold delooping: `([a₁], …, [aₘ], k)` goes to `(⟨a₁⟩ ∧ ⋯ ∧ ⟨aₘ⟩, k)`. -/
noncomputable def deloopIndex (m n : ℕ) :
    (MultiSimplex (m + n))ᵒᵖ ⥤ SegalGamma × (MultiSimplex n)ᵒᵖ :=
  Functor.prod' ((MultiSimplex.outerProj m n).op ⋙ SegalGamma.ofSimplices m)
    (MultiSimplex.innerProj m n).op

/-- The `m`-fold delooping of a diagram of `n`-uple simplicial spaces over finite pointed sets:
the underlying `E_m`-monoidal object of a symmetric monoidal one, as an `(m + n)`-uple simplicial
space whose value at `([a₁], …, [aₘ])` in the first indices is the diagram at
`⟨a₁⟩ ∧ ⋯ ∧ ⟨aₘ⟩`.


-/
noncomputable def iteratedDeloop {n : ℕ} (m : ℕ) (A : GammaSpace n) :
    MultiSimplicialSpace (m + n) :=
  deloopIndex m n ⋙ A

end GammaSpace

end Canon
