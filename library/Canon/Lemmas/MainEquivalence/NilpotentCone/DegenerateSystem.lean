import Canon.Lemmas.MainEquivalence.NilpotentCone.AttractorReduction
import Canon.Lemmas.MainEquivalence.NilpotentCone.BaseChange
import Canon.Lemmas.MainEquivalence.NilpotentCone.DegenerateValues
import Canon.Lemmas.MainEquivalence.NilpotentCone.Degeneration
import Canon.Lemmas.MainEquivalence.NilpotentCone.SectionVanishing

/-!
# A nilpotent horizontal section degenerates to zero

A local system over an algebraically closed field with a nilpotent horizontal coadjoint section is
the generic member of a family in which the section tends to zero: the multiples of the section
that extend to the family vanish on its special member.

## Main results

* `LanglandsSpectral.exists_degenerateSystem`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra ClassicalLanglands SatakeTheory.Parabolic AlgebraicGeometry.SchemeTorsor

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {hX : IsSeparated X.hom}
  {hX' : SmoothOfRelativeDimension 1 X.hom}
  (A₀ : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (hA : IsField A₀.toBunPoint.algebra)
  (hcl : ∀ p : Polynomial A₀.toBunPoint.algebra, p.Monic → Irreducible p → ∃ x, p.eval x = 0)
  (s₀ : A₀.horizontalSections (coadjointComodule k H)) (hs₀ : A₀.IsNilpotentSection s₀)

include hA hcl hs₀ in
/-- **A local system with a nilpotent horizontal section degenerates over each algebra `D`**, for an
element `t` of `D` invertible in `K`: there is a local system over `D`, constant over `K`, such that
a section of it that is over `K` a multiple of the given one vanishes where `t = 0`. -/
theorem exists_degenerateSystem [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {D K : CommAlgCat.{u} k} (c₀ : A₀.toBunPoint.algebra ⟶ D) (i : D ⟶ K)
    (hi : Function.Injective i.hom) (t : D) (v : Kˣ) (hv : i.hom t = v) :
    ∃ (T : SchemeTorsor _ (X ⊗ (algSpec (.of k)).obj (op D))) (C : T.ConnectionAlongFst)
      (T' : SchemeTorsor _ (X ⊗ (algSpec (.of k)).obj (op K))) (C' : T'.ConnectionAlongFst)
      (m : (⟨⟨D, T⟩, C⟩ : LocalSystemPoint X _) ⟶ ⟨⟨K, T'⟩, C'⟩) (m₀ : A₀ ⟶ ⟨⟨K, T'⟩, C'⟩),
      m.toBunHom.map = i ∧ m₀.toBunHom.map = c₀ ≫ i ∧
      ∀ (s : LocalSystemPoint.horizontalSections ⟨⟨D, T⟩, C⟩ (coadjointComodule k H)) (d : D),
        (⟨_, pullbackSection_mem_horizontalSections m _ s⟩ :
          LocalSystemPoint.horizontalSections ⟨⟨K, T'⟩, C'⟩ (coadjointComodule k H)) =
            m.toBunHom.map.hom d • ⟨_, pullbackSection_mem_horizontalSections m₀ _ s₀⟩ →
        ∀ {A' : LocalSystemPoint X _} (m' : (⟨⟨D, T⟩, C⟩ : LocalSystemPoint X _) ⟶ A'),
          m'.toBunHom.map.hom t = 0 →
            (⟨_, pullbackSection_mem_horizontalSections m' _ s⟩ :
              A'.horizontalSections (coadjointComodule k H)) = 0 := by
  obtain rfl : hX = IsProper.toIsSeparated := rfl
  obtain rfl : hX' = IsSmoothProjectiveCurve.toSmoothOfRelativeDimension := rfl
  obtain ⟨X₀, _, hfree, φ, l, -, Q, C, j, hj, hact, hpt, hkill⟩ :=
    exists_attractor_reduction A₀ hA hcl s₀ hs₀ hH
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have : Flat ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr
        (Algebra.FinitePresentation.of_finiteType.mp inferInstance))
  obtain ⟨T, CT, u, hu, hdeg⟩ := exists_degeneration (S := (algSpec (.of k)).obj (op D))
    (isHomFamily_contractionFamily (innerAction φ) l t) ((algSpec (.of k)).map c₀.op) C
      A₀.connection j hj hact hpt
  obtain ⟨T', C', m, rfl⟩ :=
    LocalSystemPoint.exists_baseChange (⟨⟨D, T⟩, CT⟩ : LocalSystemPoint X _) i
  have hmap : (algSpec (.of k)).map (c₀ ≫ m.toBunHom.map).op =
      (algSpec (.of k)).map m.toBunHom.map.op ≫ (algSpec (.of k)).map c₀.op := by
    rw [← Functor.map_comp, op_comp]
  have hdeg' := hdeg ((algSpec (.of k)).map m.toBunHom.map.op) (cocharacterValue φ l K v)
    (contractionFamily_eq_conj φ l hv) m.toBunHom.torsor m.comm
  rw [← hmap] at hdeg'
  obtain ⟨m₀, hm₀, h⟩ := hdeg'
  refine ⟨T, CT, T', C', m, ⟨⟨c₀ ≫ m.toBunHom.map, m₀⟩, hm₀⟩, rfl, rfl, fun s d hs A' m' hm' => ?_⟩
  refine pullbackSection_eq_zero m' s (Q.pullback (X ◁ (algSpec (.of k)).map c₀.op)) u hu
    fun {R} _ _ ε w hw ξ => ?_
  exact pointValue_degeneration (A := ⟨⟨D, T⟩, CT⟩) (B := ⟨⟨K, T'⟩, C'⟩) (m := m)
    (m₀ := ⟨⟨c₀ ≫ m.toBunHom.map, m₀⟩, hm₀⟩) hA hkill c₀ hu hi hv (fun z w hzw => h z w hzw) s d hs
      _ ((congrArg ε hm').trans (map_zero ε)) w hw ξ

end LanglandsSpectral

end
