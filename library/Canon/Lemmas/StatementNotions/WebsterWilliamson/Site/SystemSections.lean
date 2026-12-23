import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeMaps

/-!
# Sections of the presheaf of a projective system

On the chart of a scheme, the presheaf of a projective system has the same sections as the system,
with the same restrictions, transition maps and Frobenius map.
-/

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

open QuotientStack

namespace WeilSystem

open QuotientStack.Chart QuotientStack.LisseEtale

variable {R : Type} [CommRing R] (V : Endofunctor.Algebra (frobeniusPullback S F R))

/-- The member of a family on the chart itself. -/
def families.eval (p : LisseEtale S F) (i : ℕ) :
    families V (p.toChart i) →ₗ[R] (V.a.obj (op i)).obj.obj (op p) :=
  ((V.a.obj (op i)).obj.map (p.toScheme i).op).hom ∘ₗ LinearMap.proj 0 ∘ₗ
    (families V (p.toChart i)).subtype

theorem bijective_shift [IsIso V.str] (p : Chart S F) (i : ℕ) {m n : ℤ} (h : m + 1 = n) :
    Function.Bijective (shift V p i h) := by
  have := isIso_succ p h
  have : IsIso (V.str.app (op i)).hom := inferInstanceAs
    (IsIso ((sheafToPresheaf _ _).map (V.str.app (op i))))
  have h₂ : Function.Bijective ((V.str.app (op i)).hom.app (op (p.scheme m))) :=
    ConcreteCategory.bijective_of_isIso _
  exact h₂.comp (ConcreteCategory.bijective_of_isIso ((V.a.obj (op i)).obj.map (succ p h).op))

theorem families.bijective_eval [IsIso V.str] (p : LisseEtale S F) (i : ℕ) :
    Function.Bijective (eval V p i) := by
  refine Function.Bijective.comp (g := (V.a.obj (op i)).obj.map (p.toScheme i).op)
    (f := fun s : families V (p.toChart i) ↦ s.1 0) (ConcreteCategory.bijective_of_isIso _) ?_
  have h := existsUnique_family
    (M := fun n ↦ (V.a.obj (op i)).obj.obj (op ((p.toChart i).scheme n)))
    (fun h ↦ shift V (p.toChart i) i h) fun h ↦ bijective_shift V (p.toChart i) i h
  refine ⟨fun s t hst ↦ Subtype.ext ((h (t.1 0)).unique ⟨hst, s.2⟩ ⟨rfl, t.2⟩), fun x ↦ ?_⟩
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := h x
  exact ⟨⟨s, hs'⟩, hs⟩

theorem families.eval_chartMap {p q : LisseEtale S F} {i j : ℕ} (f : p ⟶ q) (h : i ≤ j)
    (s : families V (q.toChart j)) : eval V p i (map (chartMap f h) s) =
      (V.a.obj (op i)).obj.map f.op ((V.a.map (homOfLE h).op).hom.app (op q) (eval V q j s)) := by
  have h₀ : (chartMap f h).power + 0 = 0 := add_zero 0
  have e₁ := (V.a.obj (op j)).obj.map_comp (schemeMap (chartMap f h) h₀).op (p.toScheme i).op
  have e₂ := (V.a.obj (op j)).obj.map_comp (q.toScheme j).op f.op
  have e₃ := congrArg (fun g ↦ (V.a.obj (op j)).obj.map g.op) (toScheme_comp f h h₀)
  have e₄ := (V.a.map (homOfLE h).op).hom.naturality (p.toScheme i).op
  have e₅ := (V.a.map (homOfLE h).op).hom.naturality f.op
  refine (congrArg ((V.a.obj (op i)).obj.map (p.toScheme i).op)
    (map_apply V (chartMap f h) h₀ s)).trans ?_
  refine (congr($e₄ ((V.a.obj (op j)).obj.map
    (schemeMap (chartMap f h) h₀).op (s.1 0)))).symm.trans ?_
  refine (congrArg ((V.a.map (homOfLE h).op).hom.app (op p))
    congr($(e₁.symm.trans (e₃.trans e₂)) (s.1 0))).trans ?_
  exact congr($e₅ ((V.a.obj (op j)).obj.map (q.toScheme j).op (s.1 0)))

theorem families.eval_chartConj (p : LisseEtale S F) (i : ℕ)
    (s : families V (((conj (Chart.frobenius k F).symm).obj p).toChart i)) :
    eval V p i (map (p.chartConj i) s) = (V.str.app (op i)).hom.app (op p)
      (eval V ((conj (Chart.frobenius k F).symm).obj p) i s) := by
  have h : (p.chartConj i).power + 0 = 1 := add_zero 1
  have h' : (p.chartConj i).power + (-1) = 0 := add_neg_cancel 1
  have e₁ := congr($(shift_pull V (p.chartConj i) (neg_add_cancel 1) (zero_add 1) h' h) (s.1 0))
  have e₂ := (V.str.app (op i)).hom.naturality (p.toScheme i).op
  have e₃ := congr(($(V.a.map_id (op i))).hom.app (op ((p.toChart i).scheme 1)))
  have e₄ := congrArg (fun g ↦ (V.a.obj (op i)).obj.map g.op) (conj_map_toScheme_comp p i h)
  have e₅ := (V.a.obj (op i)).obj.map_comp
    (succ (p.toChart i) (zero_add 1) ≫ schemeMap (p.chartConj i) h).op
    ((conj (Chart.frobenius k F).symm).map (p.toScheme i)).op
  have e₆ := (V.a.obj (op i)).obj.map_comp (schemeMap (p.chartConj i) h).op
    (succ (p.toChart i) (zero_add 1)).op
  refine (congrArg ((V.a.obj (op i)).obj.map (p.toScheme i).op)
    ((map_apply V (p.chartConj i) h' s).trans
      ((congrArg (pull V (p.chartConj i) h') (s.2 (neg_add_cancel 1)).symm).trans e₁))).trans ?_
  let x := pull V (p.chartConj i) h (s.1 0)
  refine (congr($e₂ ((V.a.obj (op i)).obj.map
    (succ (p.toChart i) (zero_add 1)).op x))).symm.trans ?_
  refine congrArg ((V.str.app (op i)).hom.app (op p)) ?_
  have hx : x = (V.a.obj (op i)).obj.map (schemeMap (p.chartConj i) h).op (s.1 0) :=
    congr($e₃ ((V.a.obj (op i)).obj.map (schemeMap (p.chartConj i) h).op (s.1 0)))
  refine (congrArg (fun y ↦ (V.a.obj (op i)).obj.map ((conj (Chart.frobenius k F).symm).map
    (p.toScheme i)).op ((V.a.obj (op i)).obj.map
      (succ (p.toChart i) (zero_add 1)).op y)) hx).trans ?_
  exact (congrArg ((V.a.obj (op i)).obj.map
    ((conj (Chart.frobenius k F).symm).map (p.toScheme i)).op) congr($(e₆.symm) (s.1 0))).trans
      congr($(e₅.symm.trans e₄) (s.1 0))

end WeilSystem

end WebsterWilliamson
