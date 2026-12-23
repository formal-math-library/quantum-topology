import Canon.Other.Proofs.Lemmas.Manifold.OrderedComplex
import Canon.Other.Proofs.Lemmas.Manifold.RidgeCofaces
import Canon.Other.Proofs.Manifold.Triangulation.CombinatorialManifold

/-!
# The tetrahedra of a combinatorial 4-manifold

The link of a vertex is a 3-sphere, so a tetrahedron at that vertex lies in two 4-simplices.
Hence a tetrahedron of an oriented combinatorial 4-manifold lies in exactly one 4-simplex with
each induced sign.
-/

noncomputable section

namespace Canon

universe u

/-- A triangle of a face is the triangle on the positions that the face keeps. -/
theorem OrderedSimplicialComplex.Simplex.triangle_face {V : Type*} [DecidableEq V]
    {K : OrderedSimplicialComplex V} {n : ℕ} (s : K.Simplex (n + 1))
    (i : Fin (n + 2)) (a b c : Fin (n + 1)) (h : a < b ∧ b < c) :
    (s.face i).triangle a b c h =
      s.triangle (i.succAbove a) (i.succAbove b) (i.succAbove c)
        ⟨Fin.strictMono_succAbove i h.1, Fin.strictMono_succAbove i h.2⟩ :=
  rfl

namespace OrientedCombinatorialFourManifold

variable {V : Type u} [DecidableEq V] [Fintype V] (M : OrientedCombinatorialFourManifold V)

/-- A tetrahedron lies in two 4-simplices. -/
theorem exists_two_cofaces (τ : M.Simplex 3) :
    ∃ a b, a ≠ b ∧ a ∉ τ.vertices ∧ b ∉ τ.vertices ∧ insert a τ.vertices ∈ M.faces ∧
      insert b τ.vertices ∈ M.faces := by
  classical
  have hv : τ.1 0 ∈ τ.vertices := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨a, b, hab, ha, hb, haf, hbf, -⟩ :=
    SimplicialComplex.exists_pair_cofaces_of_vertexLink (by norm_num)
      (M.isCombinatorialFourManifold (τ.1 0)) τ.2.2 hv τ.card_vertices
  exact ⟨a, b, hab, ha, hb, haf, hbf⟩

/-- A tetrahedron lies in exactly one 4-simplex inducing each sign on it. -/
theorem existsUnique_coface (τ : M.Simplex 3) (ε : ℤˣ) :
    ∃! p : M.Simplex 4 × Fin 5,
      p.1.face p.2 = τ ∧ M.sign p.1 * (-1) ^ (p.2 : ℕ) = ε := by
  obtain ⟨a, b, hab, ha, hb, haf, hbf⟩ := M.exists_two_cofaces τ
  have build : ∀ c, c ∉ τ.vertices → insert c τ.vertices ∈ M.faces →
      ∃ p : M.Simplex 4 × Fin 5, p.1.face p.2 = τ ∧ p.1.vertices = insert c τ.vertices := by
    intro c hc hcf
    obtain ⟨t, ht⟩ := OrderedSimplicialComplex.exists_simplex
      (K := M.toOrderedSimplicialComplex) (n := 4) hcf
      (by rw [Finset.card_insert_of_notMem hc, τ.card_vertices])
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1
      (show c ∈ t.vertices from ht ▸ Finset.mem_insert_self c _)
    exact ⟨(t, i), OrderedSimplicialComplex.Simplex.eq_of_vertices_eq
      (by rw [OrderedSimplicialComplex.Simplex.vertices_face, hi, ht, Finset.erase_insert hc]), ht⟩
  obtain ⟨⟨t, i⟩, hti, htv⟩ := build a ha haf
  obtain ⟨⟨u, j⟩, huj, huv⟩ := build b hb hbf
  have htu : t ≠ u := fun e => by
    subst e
    have : a ∈ insert b τ.vertices := huv ▸ htv.symm ▸ Finset.mem_insert_self a _
    exact (Finset.mem_insert.1 this).elim hab ha
  -- two cofaces inducing the same sign are equal
  have uniq : ∀ p q : M.Simplex 4 × Fin 5, p.1.face p.2 = τ → q.1.face q.2 = τ →
      M.sign p.1 * (-1) ^ (p.2 : ℕ) = M.sign q.1 * (-1) ^ (q.2 : ℕ) → p = q := by
    rintro ⟨p, k⟩ ⟨q, l⟩ hp hq he
    by_cases hpq : p = q
    · subst hpq
      refine Prod.ext rfl (p.injective ?_)
      have := congrArg OrderedSimplicialComplex.Simplex.vertices (hp.trans hq.symm)
      simp only [OrderedSimplicialComplex.Simplex.vertices_face] at this
      exact (Finset.erase_inj _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))).1 this
    · exact absurd ((M.sign_coherent p q k l hpq (hp.trans hq.symm)).symm.trans he.symm)
        ((by decide : ∀ x : ℤˣ, -x ≠ x) _)
  have hs := M.sign_coherent t u i j htu (hti.trans huj.symm)
  by_cases hε : M.sign t * (-1) ^ (i : ℕ) = ε
  · exact ⟨(t, i), ⟨hti, hε⟩, fun p hp => uniq p (t, i) hp.1 hti (hp.2.trans hε.symm)⟩
  · have hε' : M.sign u * (-1) ^ (j : ℕ) = ε :=
      hs.trans (Int.units_ne_iff_eq_neg.1 (Ne.symm hε)).symm
    exact ⟨(u, j), ⟨huj, hε'⟩, fun p hp => uniq p (u, j) hp.1 huj (hp.2.trans hε'.symm)⟩

end OrientedCombinatorialFourManifold

end Canon
