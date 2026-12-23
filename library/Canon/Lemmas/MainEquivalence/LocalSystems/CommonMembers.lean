import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCoproducts.Descended
import Canon.Lemmas.MainEquivalence.LocalSystems.SpreadingOut
import Canon.Lemmas.MainEquivalence.Separated.Coproduct
import Canon.Lemmas.MainEquivalence.Separated.FamilyExtension

/-!
# Common members of two families of local systems

Let a local system be a member of two families over algebras of finite type.  Then it is a member of
a family over a subalgebra of finite type that comes from both of them.

## Main results

* `ClassicalLanglands.LocalSystemPoint.nonempty_hom_of_comp_eq`: maps of bundles that commute with
  connections after an injective map of algebras.
* `ClassicalLanglands.LocalSystemPoint.exists_descended_pair`: the family.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace ClassicalLanglands.LocalSystemPoint

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]
  {σ τ ρ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}

/-- A map of bundles that commutes with the connections after an injective map of algebras is one of
local systems. -/
theorem nonempty_hom_of_comp_eq {m : τ ⟶ ρ} (hm : Function.Injective m.toBunHom.map.hom) {n : σ ⟶ ρ}
    {f : σ.toBunPoint ⟶ τ.toBunPoint} (h : f ≫ m.toBunHom = n.toBunHom) : Nonempty (σ ⟶ τ) := by
  obtain ⟨C, E, hE⟩ := exists_cover_isDual X
  let W (b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))) := restriction C b
  choose K hK using fun c : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))) ↦
    MainEquivalence.exists_isConnectionOf E (W c.toBunPoint) c.connection
  have key {g : σ.toBunPoint ⟶ ρ.toBunPoint} (hg : f ≫ m.toBunHom = g) :
      (∀ b, ((W _).hom (W _) m.toBunHom).map₀ (((W _).hom (W _) f).map₀ b) =
        ((W _).hom (W _) g).map₀ b) ∧
      ∀ b, ((W _).hom (W _) m.toBunHom).map₁ (((W _).hom (W _) f).map₁ b) =
        ((W _).hom (W _) g).map₁ b := by
    subst hg
    rw [(W _).hom_comp (W τ.toBunPoint)]
    exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨l, -⟩ := MainEquivalence.exists_hom_of_isHorizontal (hK σ) (hK τ) hE
    (MainEquivalence.isHorizontal_of_comp_eq hm (MainEquivalence.isHorizontal_hom (hK τ) (hK ρ) m)
      (MainEquivalence.isHorizontal_hom (hK σ) (hK ρ) n) (key h).1 (key h).2)
  exact ⟨l⟩

/-- **Common members**: a local system that comes from two families comes from one over a subalgebra
of finite type that comes from both. -/
theorem exists_descended_pair [Algebra.FiniteType k σ.toBunPoint.algebra]
    [Algebra.FiniteType k τ.toBunPoint.algebra] (m : σ ⟶ ρ) (n : τ ⟶ ρ) :
    ∃ (υ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))) (l : υ ⟶ ρ),
      Algebra.FiniteType k υ.toBunPoint.algebra ∧ Function.Injective l.toBunHom.map.hom ∧
        Nonempty (σ ⟶ υ) ∧ Nonempty (τ ⟶ υ) := by
  let B := bunStack X ((Spec (.of H)).asOver (Spec (.of k)))
  obtain ⟨d, χ, g, h, _, hχ, hg, hh⟩ : ∃ (d : BunPoint X _) (χ : d ⟶ ρ.toBunPoint)
      (g : σ.toBunPoint ⟶ d) (h : τ.toBunPoint ⟶ d), Algebra.FiniteType k d.algebra ∧
        Function.Injective χ.map.hom ∧ g ≫ χ = m.toBunHom ∧ h ≫ χ = n.toBunHom :=
    BunPoint.exists_descended_pair m.toBunHom n.toBunHom ‹_› ‹_›
  obtain ⟨υ, e, α, hα⟩ := σ.exists_lift_equiv g.map.hom
  obtain ⟨i, hi, hgi⟩ : ∃ i : d ⟶ υ.toBunPoint, i.map.hom = e.symm.toAlgHom ∧ g ≫ i = α.toBunHom :=
    (B.exists_factor g α.toBunHom (CommAlgCat.ofHom e.symm.toAlgHom) (CommAlgCat.hom_ext
      (AlgHom.ext fun a ↦ e.eq_symm_apply.mpr (hα a)))).imp fun _ h ↦ ⟨congrArg (·.hom) h.1, h.2⟩
  obtain ⟨l, ⟨hl, hαl⟩, -⟩ := existsUnique_factor α m
    (CommAlgCat.ofHom (χ.map.hom.comp e.toAlgHom)) <| CommAlgCat.hom_ext <| AlgHom.ext
      fun a ↦ (congrArg χ.map.hom (hα a)).trans (congrArg (fun f ↦ f.map.hom a) hg)
  replace hl : l.toBunHom.map.hom = χ.map.hom.comp e.toAlgHom := congrArg (·.hom) hl
  have hil : i ≫ l.toBunHom = χ := by
    refine B.hom_ext_of_factor g (CommAlgCat.hom_ext (AlgHom.ext fun a ↦ ?_)) ?_
    · refine (DFunLike.congr_fun hl (i.map.hom a)).trans (congrArg χ.map.hom ?_)
      rw [hi]
      exact e.apply_symm_apply a
    · change g ≫ i ≫ l.toBunHom = g ≫ χ
      rw [hg, ← Category.assoc, hgi]
      exact congrArg (·.toBunHom) hαl
  have hinj : Function.Injective l.toBunHom.map.hom := by
    rw [hl]
    exact hχ.comp e.injective
  refine ⟨υ, l, .of_surjective e.symm.toAlgHom e.symm.surjective, hinj, ⟨α⟩,
    nonempty_hom_of_comp_eq hinj (n := n) (f := h ≫ i) ?_⟩
  rw [Category.assoc, hil, hh]

end ClassicalLanglands.LocalSystemPoint

end
