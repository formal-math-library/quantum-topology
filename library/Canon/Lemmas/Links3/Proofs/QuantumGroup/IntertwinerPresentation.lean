import Canon.Lemmas.Hopf.FRT.Antipode
import Canon.Published3.QuantumGroup.IntertwinerPresentation

/-!
# Algebras presented by intertwiners

An algebra with a matrix that generates it, and that maps to every matrix with given intertwiners,
is presented by these intertwiners.

## Main results

* `Published3.Links.IntertwinerPresentation.isPresented_iff`: the two notions are the same.
-/

universe u

namespace Published3.Links.IntertwinerPresentation

open Bialgebra.FRT

variable {k : Type u} [CommRing k] {ι : Type} [Fintype ι]
  {G : ∀ a b : ℕ, Set (Matrix (Fin b → ι) (Fin a → ι) k)} {H : Type u} [Ring H] [Algebra k H]
  {T : Matrix ι ι H}

/-- A matrix over a subalgebra has the intertwiners that it has over the algebra. -/
theorem intertwines_of_subalgebra {S : Subalgebra k H} {X : Matrix ι ι S} {a b : ℕ}
    {g : Matrix (Fin b → ι) (Fin a → ι) k} (h : Intertwines (X.map S.val) g) : Intertwines X g := by
  have hw : ∀ c, wordMatrix (X.map S.val) c = (wordMatrix X c).map S.val := fun c =>
    wordMatrix_map S.val.toRingHom X c
  have hg : g.map (algebraMap k H) = (g.map (algebraMap k S)).map S.val := rfl
  unfold Intertwines at h ⊢
  rw [hw, hw, hg, ← Matrix.map_mul, ← Matrix.map_mul] at h
  exact Matrix.map_injective Subtype.val_injective h

/-- **The two notions of a presentation by intertwiners are the same.**  That the entries of the
matrix generate the algebra means that the homomorphisms to other such algebras are unique. -/
theorem isPresented_iff : IsPresented G T ↔ IsIntertwinerPresentation G T := by
  constructor
  · intro h
    refine ⟨h.rel, fun X hX => ?_⟩
    obtain ⟨f, hf⟩ := h.exists_hom X hX
    exact ⟨f, hf, fun g hg => h.hom_ext fun i j => (hg i j).trans (hf i j).symm⟩
  · intro h
    refine ⟨h.intertwines, fun X hX => (h.existsUnique_hom X hX).exists, ?_⟩
    set S := Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2)
    obtain ⟨f, hf, -⟩ := h.existsUnique_hom
      (Matrix.of fun i j => (⟨T i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩ : S))
      fun a b g hg => intertwines_of_subalgebra (h.intertwines a b g hg)
    have e : S.val.comp f = AlgHom.id k H := (h.existsUnique_hom T h.intertwines).unique
      (fun i j => congrArg S.val (hf i j)) fun i j => rfl
    refine eq_top_iff.2 fun x _ => ?_
    have hx : (f x : H) = x := DFunLike.congr_fun e x
    rw [← hx]
    exact (f x).2

end Published3.Links.IntertwinerPresentation
