import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.SumFamilies

/-!
# Naturally equivalent maps to families

Two finite families of elements of an ordered set, or of an ordered monoid, that are isomorphic over
the pointed finite sets are equal.  So maps to such families that are naturally equivalent over the
pointed finite sets are equal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ChainFactorization

variable {C : SSet.{u}}

/-- If morphisms in both directions that go to identities of pointed finite sets join equal objects,
then maps to the nerve that are naturally equivalent over the pointed finite sets are equal. -/
theorem eq_of_areNaturallyEquivalentOver {D : Type u} [Category.{0} D] {ι : D ⥤ FinPtd.{u}}
    [ι.Faithful] (hι : ∀ {P Q : D} (f : P ⟶ Q) (g : Q ⟶ P) (h : ι.obj P = ι.obj Q),
      ι.map f = eqToHom h → ι.map g = eqToHom h.symm → P = Q)
    {F G : C ⟶ nerve D} (h : AreNaturallyEquivalentOver (nerveMap ι) F G) : F = G := by
  refine NerveOver.hom_ext ι (CatTransfer.comp_eq_of_areNaturallyEquivalentOver h).symm fun k => ?_
  obtain ⟨h', h₀, h₁, hq, hh⟩ := h.exists_invertibleTransformation
  obtain ⟨P, Q, f, hf⟩ := ComposableArrows.mk₁_surjective
    (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h') : ComposableArrows D 1)
  have hP : F.app _ k = ComposableArrows.mk₀ P := by
    rw [← h₀, ← δ_one_component, hf]
    exact ComposableArrows.ext₀ rfl
  have hQ : G.app _ k = ComposableArrows.mk₀ Q := by
    rw [← h₁, ← δ_zero_component, hf]
    exact ComposableArrows.ext₀ rfl
  have : IsIso f := isIso_of_isInvertibleEdge_edgeMk f
    (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) (f' := nerve.edgeMk f) hf (hh k))
  have h3 : (F ≫ nerveMap ι).app _ k = ComposableArrows.mk₀ (ι.obj P) := by
    change (nerveMap ι).app _ (F.app _ k) = _
    rw [hP]
    exact ComposableArrows.ext₀ rfl
  have hi := app_component_eq hq k
  rw [hf, h3] at hi
  obtain ⟨_, h₂, hm⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ (F := ι) f).symm.trans
    (hi.trans (nerve.σ₀_mk₀_eq _)))
  have hf' : ι.map f = eqToHom h₂.symm := by simpa using hm
  rw [hP, hQ, hι f (inv f) h₂.symm hf' (by simp [hf'])]

/-- Maps to families in an ordered set that are naturally equivalent over the pointed finite sets
are equal. -/
theorem JoinFam.eq_of_areNaturallyEquivalentOver {L : Type u} [PartialOrder L]
    {F G : C ⟶ nerve (JoinFam L)} (h : AreNaturallyEquivalentOver (JoinFam.proj L) F G) :
    F = G := by
  refine ChainFactorization.eq_of_areNaturallyEquivalentOver (ι := JoinFam.index L)
    (fun {P Q} f g h hf hg => ?_) h
  obtain ⟨n, x⟩ := P
  obtain ⟨n', y⟩ := Q
  obtain rfl : n = n' := congrArg FinPtd.card h
  exact congrArg (JoinFam.mk n) (funext fun a =>
    le_antisymm (f.2 a a (congrFun hf a)) (g.2 a a (congrFun hg a)))

/-- Maps to families in an ordered commutative monoid that are naturally equivalent over the
pointed finite sets are equal. -/
theorem SumFam.eq_of_areNaturallyEquivalentOver {L : Type u} [AddCommMonoid L] [PartialOrder L]
    [IsOrderedAddMonoid L] {F G : C ⟶ nerve (SumFam L)}
    (h : AreNaturallyEquivalentOver (SumFam.proj L) F G) : F = G := by
  refine ChainFactorization.eq_of_areNaturallyEquivalentOver (ι := SumFam.index L)
    (fun {P Q} f g h hf hg => ?_) h
  obtain ⟨n, x⟩ := P
  obtain ⟨n', y⟩ := Q
  obtain rfl : n = n' := congrArg FinPtd.card h
  have hf' : f.1 = some := hf
  have hg' : g.1 = some := hg
  refine congrArg (SumFam.mk n) (funext fun a => le_antisymm ?_ ?_)
  · simpa [hf', SumFam.push_some] using f.2 a
  · simpa [hg', SumFam.push_some] using g.2 a

end ChainFactorization
