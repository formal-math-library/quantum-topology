/-
Edges of singular manifolds: members of edges of families, and embeddings with inverses.
-/
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.Topology.Conical.FamilyMarks

/-!
# Edges of singular manifolds

The member of the edge of a morphism of families with one member is the edge of the embedding of
the member, and an embedding with an inverse up to isotopy gives an invertible edge.

## Main results

* `Topology.SnglrFam.member_markAt_ofNerve`
* `Topology.exists_isInvertibleEdge_of_isotopies`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat

noncomputable section

namespace Topology

/-- A morphism of singular manifolds is the point of the space of embeddings. -/
theorem homEquiv'_snglrInfty_eq {X Y : SnglrInfty} (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv _).apply_symm_apply f

namespace SnglrFam

/-- A morphism of families is the point of the space of morphisms. -/
theorem homEquiv'_eq {X Y : SnglrFam} (f : X ⟶ Y) : homEquiv' X Y f = f :=
  (SSet.unitHomEquiv _).apply_symm_apply f

/-- The member of the edge of a morphism between families with one member is the edge of its
embedding. -/
theorem member_markAt_ofNerve {X Y : SnglrFam} (g : X ⟶ Y)
    (hσ : IsOverPt 1 ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)))
    {i : Fin X.card} {j : Fin Y.card} (hi : ∀ l, l = i) (hj : ∀ l, l = j)
    (hg : HomSimplex.index g i = some j) :
    snglrMarkedNerve.member.app (op ⦋1⦌) (markAt hσ 0) =
      (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (HomSimplex.map g i j hg : X.mem i ⟶ Y.mem j)) := by
  obtain rfl := hi (Fin.cast (hσ.card ⟨0⟩).symm (0 : Fin 1))
  obtain rfl := hj (Fin.cast (hσ.card ⟨1⟩).symm (0 : Fin 1))
  refine (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans ?_
  refine congrArg (fun t => (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌)
    (ComposableArrows.mk₁ t)) ?_
  let p := CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _)
  let σ := (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
  let v := (σ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).app (op ⦋0⦌) (homEquiv' _ _ p)
  have hv : v = (g : HomSimplex X Y (op ⦋0⦌)) := by
    have h := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
      (CoherentNerve.down 1 ⋙ ComposableArrows.mk₁ g) (ULift.up (0 : Fin 2)) (ULift.up 1)
      (Fin.zero_le _)
    exact ((homEquiv' _ _).symm_apply_eq.1
      ((CoherentNerve.underlying_map _ _).symm.trans h)).trans (homEquiv'_eq g)
  refine (CoherentNerve.underlying_map _ _).trans ((homEquiv' _ _).symm_apply_eq.2 ?_)
  refine Eq.trans ?_ (homEquiv'_snglrInfty_eq _).symm
  exact map_congr hv _ _

end SnglrFam

/-- An embedding with an inverse up to isotopy gives an invertible edge of singular manifolds. -/
theorem exists_isInvertibleEdge_of_isotopies {X Y : SnglrInfty} (g : X ⟶ Y) (k : Y ⟶ X)
    {H : (Fin 1 → ℝ) × X.space.carrier → X.space.carrier}
    {H' : (Fin 1 → ℝ) × Y.space.carrier → Y.space.carrier}
    (hH : IsOpenEmbeddingFamily (Fin 1 → ℝ) H) (hH' : IsOpenEmbeddingFamily (Fin 1 → ℝ) H')
    (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) = k.1 (0, g.1 (0, x)))
    (h₀' : ∀ y, H' (0, y) = y) (h₁' : ∀ y, H' (1, y) = g.1 (0, k.1 (0, y))) :
    ∃ e : SSet.Edge (X := snglrNerve)
        ((CoherentNerve.ofNerve SnglrInfty).app _ (nerveEquiv.symm X))
        ((CoherentNerve.ofNerve SnglrInfty).app _ (nerveEquiv.symm Y)),
      e.edge = (CoherentNerve.ofNerve SnglrInfty).app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∧
        IsInvertibleEdge e := by
  have hv : ∀ t : Fin 0 → ℝ, simplexMap (⇑(SimplexCategory.δ (1 : Fin 2)).toOrderHom) t = 0 :=
    fun t => by
      funext l
      fin_cases l
      simp [simplexMap, SimplexCategory.δ, Fin.succAbove]
  have hv' : ∀ t : Fin 0 → ℝ, simplexMap (⇑(SimplexCategory.δ (0 : Fin 2)).toOrderHom) t = 1 :=
    fun t => by
      funext l
      fin_cases l
      simp [simplexMap, barycentric, SimplexCategory.δ, Fin.succAbove]
  have face : ∀ {Z W : SnglrInfty} (s : (sHom Z W) _⦋1⦌) (v : Fin 2) (a : Fin 1 → ℝ)
      (f : Z ⟶ W), (∀ t : Fin 0 → ℝ, simplexMap (⇑(SimplexCategory.δ v).toOrderHom) t = a) →
      (∀ x, s.1 (a, x) = f.1 (0, x)) → (sHom Z W).δ v s = homEquiv' Z W f := by
    intro Z W s v a f ha h
    rw [homEquiv'_snglrInfty_eq]
    refine Subtype.ext (funext fun z => ?_)
    obtain ⟨t, x⟩ := z
    obtain rfl : t = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
    change s.1 (simplexMap (⇑(SimplexCategory.δ v).toOrderHom) 0, x) = _
    rw [ha]
    exact h x
  obtain ⟨e, he, ⟨I⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies g k
    (⟨H, hH⟩ : (sHom X X) _⦋1⦌) (face _ 1 0 _ hv h₀) (face _ 0 1 _ hv' h₁)
    (⟨H', hH'⟩ : (sHom Y Y) _⦋1⦌) (face _ 1 0 _ hv h₀') (face _ 0 1 _ hv' h₁')
  exact ⟨e, he, I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end Topology

end
