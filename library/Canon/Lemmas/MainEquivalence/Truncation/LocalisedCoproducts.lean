import Canon.Lemmas.MainEquivalence.Contraction.CommonPoints

/-!
# Coproducts of localisations

Let two points of a prestack have a coproduct. Then so do their restrictions to principal open sets,
over a localisation of its algebra.

## Main result

* `DerivedGeometry.ClassicalPrestack.exists_coproduct_away`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {a b a' b' y : X.obj} {p : a ⟶ a'}
  {q : b ⟶ b'} [Epi p] [Epi q] {s : X.p.obj a} {t : X.p.obj b}

/-- **Coproducts of localisations** are localisations of the coproduct. -/
theorem exists_coproduct_away
    (hp : ∀ {x : X.obj} (f : a ⟶ x), (∃ f', p ≫ f' = f) ↔ IsUnit ((X.p.map f).hom s))
    (hq : ∀ {x : X.obj} (f : b ⟶ x), (∃ f', q ≫ f' = f) ↔ IsUnit ((X.p.map f).hom t))
    (u : a ⟶ y) (v : b ⟶ y)
    (hy : ∀ {z : X.obj} (f : a ⟶ z) (g : b ⟶ z), ∃! r, u ≫ r = f ∧ v ≫ r = g) :
    ∃ (y' : X.obj) (u' : a' ⟶ y') (v' : b' ⟶ y'),
      (Algebra.FiniteType k (X.p.obj y) → Algebra.FiniteType k (X.p.obj y')) ∧
      ringKrullDim (X.p.obj y') ≤ ringKrullDim (X.p.obj y) ∧
      ∀ {z : X.obj} (f : a' ⟶ z) (g : b' ⟶ z), ∃! r, u' ≫ r = f ∧ v' ≫ r = g := by
  let g := (X.p.map u).hom s * (X.p.map v).hom t
  let B := Localization.Away g
  obtain ⟨y', l, e, hl⟩ := X.exists_lift_iso y
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj y) B))
  have key {x : X.obj} (f : y ⟶ x) : (∃ f', l ≫ f' = f) ↔
      IsUnit ((X.p.map (u ≫ f)).hom s) ∧ IsUnit ((X.p.map (v ≫ f)).hom t) := by
    rw [exists_comp_eq_iff g e hl f, map_mul, IsUnit.mul_iff, X.p.map_comp, X.p.map_comp]
    rfl
  have hepi : Epi l := ⟨fun χ χ' h ↦ X.hom_ext_of_factor l (by
    rw [← cancel_epi e.hom]
    refine CommAlgCat.hom_ext (IsLocalization.algHom_ext (Submonoid.powers g) ?_)
    have h' := congrArg (fun f ↦ (X.p.map f).hom) h
    simp only [X.p.map_comp, hl] at h'
    exact h') h⟩
  obtain ⟨h₁, h₂⟩ := (key l).1 ⟨𝟙 _, Category.comp_id _⟩
  obtain ⟨u', hu'⟩ := (hp _).2 h₁
  obtain ⟨v', hv'⟩ := (hq _).2 h₂
  refine ⟨y', u', v', fun h ↦ ?_, ?_, fun {z} f f' ↦ ?_⟩
  · have : Algebra.FiniteType (X.p.obj y) B := IsLocalization.finiteType_of_monoid_fg (.powers g) B
    have : Algebra.FiniteType k B := .trans (S := X.p.obj y) h this
    exact this.equiv (CommAlgCat.algEquivOfIso e)
  · exact (ringKrullDim_eq_of_ringEquiv (CommAlgCat.algEquivOfIso e).toRingEquiv).ge.trans
      (IsLocalization.ringKrullDim_le (.powers g))
  · obtain ⟨r, ⟨hr, hr'⟩, hu⟩ := hy (p ≫ f) (q ≫ f')
    obtain ⟨r', rfl⟩ := (key r).2 ⟨hr ▸ (hp _).1 ⟨f, rfl⟩, hr' ▸ (hq _).1 ⟨f', rfl⟩⟩
    refine ⟨r', ⟨?_, ?_⟩, fun r'' ⟨h, h'⟩ ↦ ?_⟩
    · rw [← cancel_epi p, reassoc_of% hu', hr]
    · rw [← cancel_epi q, reassoc_of% hv', hr']
    · rw [← cancel_epi l]
      refine hu _ ⟨?_, ?_⟩
      · rw [← reassoc_of% hu', h]
      · rw [← reassoc_of% hv', h']

end DerivedGeometry.ClassicalPrestack

end
