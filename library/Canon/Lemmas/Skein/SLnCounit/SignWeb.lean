/-
The value of a presented web under the change of the sign of the parameter.
-/
import Canon.Lemmas.Skein.SLnCounit.SignSymmetry
import Canon.Lemmas.Skein.SLnCounit.WebReading

/-!
# The value of a presented web under the change of the sign of the parameter

A reading that presents a web has a net with as many vertices as the web.  So for three colours
the entry of the value of a resolved drawing of such a net changes by the sign of the number of
vertices of the web when the parameter changes sign.

## Main results

* `Skein.SLnCounit.Reading.Presents.ncard_vertices`: the number of vertices.
* `Skein.SLnCounit.Reading.Presents.map_entry_resolved`: the change of the entry.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe u

namespace Skein.SLnCounit

variable {n : ℕ} {N : Net n}

/-- **The vertices of the net of a presenting reading are those of the web.** -/
theorem Reading.Presents.ncard_vertices (hn : n ≠ 0) {γ : Reading N} {τ : Fin N.ends → Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (h : γ.Presents τ W) :
    W.vertices.ncard = N.vertices := by
  obtain ⟨c, e, s, -, -, hv, -, hN, -, -⟩ := h
  have hleg : ∀ x : Fin N.vertices, ∃ y, N.attach y = .inr x := fun x =>
    Set.nonempty_of_ncard_ne_zero ((N.card_legs x).symm ▸ hn : {y | N.attach y = .inr x}.ncard ≠ 0)
  choose y hy using hleg
  have hinj : Function.Injective fun x => (endFrame e (y x)).proj := fun x x' hxx => by
    have := (hN.vertex_iff (y x) (y x') x (hy x)).2 hxx.symm
    rw [hy x'] at this
    exact (Sum.inr.inj this).symm
  have hset : W.vertices = range fun x => (endFrame e (y x)).proj := by
    rw [hv]
    refine Set.ext fun p => ⟨?_, ?_⟩
    · rintro ⟨hp, z, rfl⟩
      rcases hz : N.attach z with i | x
      · exact absurd (hN.mem_boundary z i hz)
          ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hp)
      · exact ⟨x, (hN.vertex_iff z (y x) x hz).1 (hy x)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨hN.mem_interior _ _ (hy x), y x, rfl⟩
  rw [hset, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The entry of a resolved drawing of a presented web changes by the sign of its vertices.** -/
theorem Reading.Presents.map_entry_resolved {R : Type u} [CommRing R] {v : Rˣ} {σ : R →+* R}
    (hσ : σ v = -v) {N : Net 3} {γ : Reading N} {τ : Fin N.ends → Fin 3}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 3} (h : γ.Presents τ W) {D : Drawing N}
    {C : Choice N} {η : ℝ} {A B : Boundary (SLnSkein.VectorCat R 3 v)} (T : Diagram A B)
    (hT : T.shape = resolvedShape v D C η) (hA : A.IsCentred) (hB : B.IsCentred)
    (a b : List (Fin 3)) :
    σ (entry (T.presentedVal (SLnSkein.VectorCat.isRibbon_twist v) hA hB) a b) =
      (-1) ^ W.vertices.ncard *
        entry (T.presentedVal (SLnSkein.VectorCat.isRibbon_twist v) hA hB) a b := by
  rw [h.ncard_vertices three_ne_zero]
  exact map_entry_presentedVal_resolved hσ T hT hA hB a b

end Skein.SLnCounit

end
