import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeNaturality

/-!
# Linear and étale maps of charts

The linear maps between the charts of schemes over a quotient stack are the maps of schemes, and
every étale map to the chart of a scheme comes from an étale map of schemes.
-/

open CategoryTheory

namespace WebsterWilliamson.QuotientStack.LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

variable {p q : LisseEtale S F} {i j : ℕ}

theorem chartMap_injective {f g : p ⟶ q} {h : i ≤ j} (e : chartMap f h = chartMap g h) : f = g :=
  Hom.ext (congrArg Chart.Hom.algHom e) (congrArg Chart.Hom.translation e)

/-- A map of charts that is linear over `F` is a map of schemes. -/
theorem exists_chartMap_eq (g : p.toChart i ⟶ q.toChart j) (h : g.power = 0) :
    ∃ g' : p ⟶ q, chartMap g' g.level_le = g := by
  refine ⟨p.toScheme i ≫ Chart.ofScheme g h, ?_⟩
  have e := Chart.toScheme_comp g h
  have e' := (p.toChart i).toScheme_level 0 le_rfl g.level_le
  rw [← e', Category.assoc, chartMap_comp, Category.id_comp] at e
  exact (chartMap_comp (p.toScheme i) (Chart.ofScheme g h) le_rfl g.level_le).symm.trans e

/-- An étale map to the chart of a scheme comes from an étale map of schemes. -/
theorem exists_scheme {q : Chart S F} {f : q ⟶ p.toChart i} (hf : Chart.IsEtale f) :
    ∃ (q' : LisseEtale S F) (f' : q' ⟶ p) (e : q'.toChart i ≅ q), IsEtale f' ∧
      Chart.IsEtale e.hom ∧ e.hom ≫ f = chartMap f' le_rfl ∧
        Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ⊆
          Set.range (PrimeSpectrum.comap f'.algHom.toRingHom) := by
  have h : q.level = i := hf.level_eq
  subst h
  let e := asIso (q.toScheme 0 le_rfl)
  have h₀ : e.hom.power + e.inv.power = 0 := congrArg Chart.Hom.power e.hom_inv_id
  have h₁ : e.inv.power = 0 := (zero_add _).symm.trans h₀
  have h₂ : e.symm.hom ≫ f = chartMap (Chart.ofScheme f hf.power_eq) le_rfl :=
    (Iso.inv_comp_eq e).2 (Chart.toScheme_comp f hf.power_eq).symm
  have h₃ : (AlgHom.id k q.ring).comp e.inv.algHom = AlgHom.id k q.ring :=
    congrArg Chart.Hom.algHom e.hom_inv_id
  have h₄ : e.inv.algHom = AlgHom.id k q.ring := h₃
  exact ⟨q.scheme 0, Chart.ofScheme f hf.power_eq, e.symm, hf.etale,
    ⟨h₁, rfl, h₄ ▸ .of_bijective Function.bijective_id⟩, h₂, subset_rfl⟩

theorem isEtale_chartMap {f : p ⟶ q} (hf : IsEtale f) : Chart.IsEtale (chartMap f (le_refl i)) :=
  ⟨rfl, rfl, hf⟩

end WebsterWilliamson.QuotientStack.LisseEtale
