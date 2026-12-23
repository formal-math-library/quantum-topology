import Canon.Lemmas.NormalSurfaces.Haken.Klein.Cochain
import Canon.Published3.SimplicialComplex.LocalCoefficients

/-!
# Cochains on sheets as cochains with local coefficients

The proofs use cochains modulo two on the cells of a complex of tetrahedra whose values depend on a
sheet, and labels of the edges that permute the sheets. They are cochains with local coefficients:
the coefficients at a vertex are the functions on the sheets, and the coboundary is the official
one.

## Main results

* `Published3.Links.LocalCochain.labelSystem`: the system of local coefficients.
* `Published3.Links.LocalCochain.coboundary_eq`: the coboundaries agree.
-/

open NormalSurfaces.Haken

namespace Published3.Links.LocalCochain

variable {ι : Type*} [LinearOrder ι] {P : Type*} [Group P] {S : Type*} [MulAction P S]

/-- The complex of the nonempty sets of vertices of given tetrahedra. -/
def complex (tets : Finset (Finset ι)) : PreAbstractSimplicialComplex ι where
  faces := {s | s.Nonempty ∧ ∃ t ∈ tets, s ⊆ t}
  isRelLowerSet_faces _ hs :=
    ⟨hs.1, fun _ hr hne => ⟨hne, hs.2.imp fun _ ht => ⟨ht.1, hr.trans ht.2⟩⟩⟩

/-- The labels of the edges give a system of local coefficients: a function on the sheets at one
vertex is read at another one through the label of the edge. -/
def labelSystem {tets : Finset (Finset ι)} {ℓ : ι → ι → P} (hℓ : Klein.IsLabel tets ℓ) :
    LocalCoefficients (complex tets) fun _ => S → ZMod 2 where
  carry {v w} _ :=
    { toFun f s := f (ℓ w v • s)
      map_zero' := rfl
      map_add' _ _ := rfl }
  carry_self := fun {v} ⟨_, t, ht, h⟩ f => funext fun s =>
    congrArg f ((congrArg (· • s) (hℓ.self ht (h (by simp)))).trans (one_smul P s))
  carry_carry := fun {v w x} _ _ _ ⟨_, t, ht, h⟩ f => funext fun s => congrArg f
    ((mul_smul _ _ s).symm.trans (congrArg (· • s)
      (hℓ t ht x (h (by simp)) w (h (by simp)) v (h (by simp)))))

/-- A cell of a complex of tetrahedra is a simplex. -/
theorem mem_faces {tets : Finset (Finset ι)} {k : ℕ} {σ : Finset ι} (hσ : σ ∈ Klein.cells tets k) :
    σ ∈ (complex tets).faces := by
  obtain ⟨t, ht, hσt, hc⟩ := Klein.mem_cells.1 hσ
  exact ⟨Finset.card_pos.1 (by omega), t, ht, hσt⟩

/-- **The coboundary of a cochain on sheets** is the official coboundary with local coefficients.
The cochain `d` of degree `k` is read as zero on the simplices of the other dimensions. -/
theorem coboundary_eq {tets : Finset (Finset ι)} {ℓ : ι → ι → P} (hℓ : Klein.IsLabel tets ℓ) (k : ℕ)
    (d : Klein.Cochain tets k S) (σ : {σ // σ ∈ Klein.cells tets (k + 1)}) (s : S) :
    Klein.coboundary tets ℓ k d (σ, s) =
      localCoboundary (labelSystem hℓ) (fun τ => d.read τ.1) ⟨σ.1, mem_faces σ.2⟩ s := by
  rw [Klein.coboundary_apply, localCoboundary, Finset.sum_apply]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h := (mem_faces (Klein.erase_mem_cells σ.2 hv)).1
  rw [dif_pos h, Klein.sheetShift, dif_pos ⟨h, (mem_faces σ.2).1⟩]
  rcases neg_one_pow_eq_or ℤ (σ.1.filter (· < v)).card with e | e
  · rw [e, one_smul]
    rfl
  · rw [e, neg_one_smul, Pi.neg_apply, ZMod.neg_eq_self_mod_two]
    rfl

end Published3.Links.LocalCochain
