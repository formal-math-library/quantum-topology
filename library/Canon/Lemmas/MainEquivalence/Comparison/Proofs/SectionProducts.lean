import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ExteriorPoints
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorCentre
import Canon.Lemmas.MainEquivalence.Kunneth.InjectiveSections

/-!
# Products of values with a section

Let a group be a product.  A value of the first factor times a section of a summand of the vacuum
object of the second factor is a value of the product, if this summand has scalar maps only.

## Main result

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.exists_value_of_section`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement
  HopfAlgebra SatakeTheory.CoarseFunctor
open _root_.MainEquivalence (exteriorFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂} (E : FactorFunctors π₁ π₂ D D₁ D₂)
  (E' : FactorFunctors π₂ π₁ D D₂ D₁) [E.κ₁.Linear k] (hE : E'.κ₁ = E.κ₂)
  [ConnectedSpace (PrimeSpectrum Hd₁)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  (hGd₁ : IsReductive k Hd₁) (hGd₂ : IsReductive k Hd₂)
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

include E' hE hGd₁ hGd₂

/-- **Products of values with a section.**  Let `Y₂` be a summand of the vacuum object of the second
factor, with scalar maps only, and `s` a section that does not kill it.  Then a value `x ≠ 0` of the
first factor gives a value `z ≠ 0` at the exterior product, in the part of the vacuum object that
belongs to `Y₂`, on which endomorphisms of the identity act as on `x`. -/
theorem exists_value_of_section {Y : D.Crystals} {Y₂ : D₂.Crystals}
    (V : _root_.MainEquivalence.ValueProducts k Y₂ D₁.vacuum Y D₂.e D₁.e D.e
      (exteriorFunctor hm (hoPull (localSystemsMap X E.q₂)) (hoPull (localSystemsMap X E.q₁))))
    (o : Y ≅ E'.l.obj Y₂) {j : Y₂ ⟶ D₂.vacuum} {p : D₂.vacuum ⟶ Y₂}
    (hj : j ≫ p = 𝟙 _) {τ : CatCenter D.Crystals} {τ₂ : CatCenter D₂.Crystals}
    (hτ : ∀ M, E.κ₂.map (τ.app M) = τ₂.app (E.κ₂.obj M)) (hτ₂ : p ≫ j = τ₂.app D₂.vacuum)
    (h₀ : ∀ a : Y₂ ⟶ D₂.vacuum, ∃ c : k, a = c • j)
    (h : ∀ i : ℤ, i ≠ 0 → ∀ a : Y₂ ⟶ D₂.vacuum⟦i⟧, a = 0)
    {N₂ : D₂.Sheaves} {s : D₂.unit ⟶ N₂} (hs : j ≫ D₂.e.map s ≠ 0) {N₁ : D₁.Sheaves} {m : ℤ}
    {x : D₁.Value N₁ m} (hx : x ≠ 0) {N : D.Sheaves}
    (u : ((exteriorFunctor hm (hoPull (localSystemsMap X E.q₂))
      (hoPull (localSystemsMap X E.q₁))).obj N₂).obj N₁ ≅ N) :
    ∃ z : D.Value N m, z ≠ 0 ∧ τ.app D.vacuum ≫ z = z ∧
      ∀ (t : CatCenter D.Crystals) (t₁ : CatCenter D₁.Crystals),
        (∀ M, E.κ₁.map (t.app M) = t₁.app (E.κ₁.obj M)) → ∀ c : k, t₁.app D₁.vacuum ≫ x = c • x →
          t.app D.vacuum ≫ z = c • z := by
  obtain ⟨w, hw₁, hw₂⟩ := E.exists_value hGd₁ hGd₂ hx
  obtain ⟨f⟩ := E'.nonempty_comp_iso
  obtain ⟨e⟩ := _root_.MainEquivalence.nonempty_exteriorFunctor_unit_iso hm
    (localSystemsMap X E.q₂) (localSystemsMap X E.q₁) N₁
  let a : E'.l.obj D₂.vacuum ≅ D.vacuum :=
    f.app D₂.unit ≪≫ D.e.mapIso (eqToIso (hoPull_obj_unitObject _))
  let j' : Y ⟶ D.vacuum := o.hom ≫ E'.l.map j ≫ a.hom
  let p' : D.vacuum ⟶ Y := a.inv ≫ E'.l.map p ≫ o.inv
  have hj' : j' ≫ p' = 𝟙 _ := by
    simp [j', p', ← Functor.map_comp_assoc, hj]
  have hp' : p' ≫ j' = τ.app D.vacuum := by
    have h₁ : E'.l.map (τ₂.app D₂.vacuum) = τ.app (E'.l.obj D₂.vacuum) :=
      E'.map_app (fun M => by rw [hE]; exact hτ M) _
    have h₂ := τ.naturality a.hom
    have h₃ : p' ≫ j' = a.inv ≫ E'.l.map (p ≫ j) ≫ a.hom := by
      simp [j', p']
    rw [h₃, hτ₂, h₁, ← h₂]
    simp
  clear_value j' p'
  have hτ₀ : τ₂.app D₂.vacuum ≠ 0 := fun h₁ => hs (by
    have h₂ : j = 0 := by
      rw [← Category.id_comp j, ← hj, Category.assoc, hτ₂, h₁, Limits.comp_zero]
    rw [h₂, Limits.zero_comp])
  have hw := hw₂ τ τ₂ hτ hτ₀
  rw [← hp', Category.assoc] at hw
  let r : (hoPull (localSystemsMap X E.q₁)).obj N₁ ⟶ N := e.inv ≫ ((exteriorFunctor hm
    (hoPull (localSystemsMap X E.q₂)) (hoPull (localSystemsMap X E.q₁))).map s).app N₁ ≫ u.hom
  have hr : j' ≫ w ≫ (D.e.map r)⟦m⟧' ≠ 0 := by
    let ζ := shiftFunctorZero D₂.Crystals ℤ
    have h₁ := V.comp_ne_zero (O := D₂.unit) (s := s) (j := j ≫ ζ.inv.app _) (fun b => ?_) h ?_
      (M := N₁) (m := m) (x := j' ≫ w ≫ (D.e.map e.inv)⟦m⟧' ) ?_
    · refine fun h₂ => h₁ ?_
      have h₃ := congrArg (· ≫ (D.e.map u.inv)⟦m⟧' ) h₂
      simpa [r, ← Functor.map_comp] using h₃
    · obtain ⟨c, hc⟩ := h₀ (b ≫ ζ.hom.app _)
      exact ⟨c, by rw [← Linear.smul_comp, ← hc]; simp⟩
    · refine fun h₂ => hs ?_
      rw [← cancel_mono (ζ.inv.app _), Limits.zero_comp, Category.assoc]
      exact (congrArg (j ≫ ·) (ζ.inv.naturality (D₂.e.map s))).trans
        ((Category.assoc _ _ _).symm.trans h₂)
    · refine fun h₂ => hw ?_
      have h₃ := congrArg (fun b => p' ≫ b ≫ (D.e.map e.hom)⟦m⟧' ) h₂
      simpa [← Functor.map_comp] using h₃
  refine ⟨p' ≫ j' ≫ w ≫ (D.e.map r)⟦m⟧' , fun h₁ => hr ?_, ?_, fun t t₁ ht c hc => ?_⟩
  · rw [← Category.id_comp j', ← hj']
    simp [h₁]
  · rw [← hp']
    simp [reassoc_of% hj']
  · have h₁ : t.app D.vacuum ≫ p' ≫ j' = (p' ≫ j') ≫ t.app D.vacuum :=
      (t.naturality (p' ≫ j')).symm
    rw [← Category.assoc p', ← Category.assoc, h₁, Category.assoc, reassoc_of% hw₁ t t₁ ht c hc]
    simp

end SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

end
