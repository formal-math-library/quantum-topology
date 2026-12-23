import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.ReachedPoints

/-!
# Cones under the slices of a morphism

Let `G : Y ⟶ V` and `R : Y ⟶ W` be morphisms of prestacks in groupoids.  A point `v` of `V` has the
slice of the points of `Y` whose image receives a morphism from `v`.  A point of `W` with compatible
morphisms to the points that `R` gives on the slice takes the place of a value of `R` at `v`.

## Main definitions

* `SatakeTheory.MainEquivalence.IsSliceCone`

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_dmodPullback_sliceMap`: crystals on the slice.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral DerivedGeometry

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Y V W : ClassicalPrestack k}
  (G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory) (R : Y.toBasedCategory ⥤ᵇ W.toBasedCategory)

/-- A point `c` under the points that `R` gives on the slice of `G` at `v`. -/
structure IsSliceCone (v : V.obj) (c : W.obj) (e : V.p.obj v ⟶ W.p.obj c)
    (m : ∀ a : (sliceTotal G v).obj, c ⟶ R.obj a.1) : Prop where
  map_eq (a : (sliceTotal G v).obj) :
    e ≫ W.p.map (m a) = V.p.map a.2 ≫ eqToHom ((G.w_obj a.1).trans (R.w_obj a.1).symm)
  naturality {a b : (sliceTotal G v).obj} (f : a ⟶ b) : m a ≫ R.map f.1 = m b

variable [CharZero k] {G}
  (hff : ∀ z z' : Y.obj, Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hG : ∀ x : V.obj, IsReduced (V.p.obj x) → ∀ p : PrimeSpectrum (V.p.obj x),
    ∃ (y : V.obj) (m : x ⟶ y), (∃ z, Nonempty (G.obj z ⟶ y)) ∧
      (V.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (V.p.map m).hom.toRingHom))

include hff hG

/-- **Crystals on the slice** at a point are those on the points under it. -/
theorem isEquivalence_dmodPullback_sliceMap (v : V.obj) :
    InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback (sliceMap G v)) := by
  refine isEquivalence_dmodPullback_of_reached _ (fun a b _ _ => ⟨fun f g h => ?_, fun g => ?_⟩)
    fun x hx p => ?_
  · exact CategoryOfElements.ext _ _ _ ((hff _ _).1 (congrArg Subtype.val h))
  · obtain ⟨f, hf⟩ := (hff a.1 b.1).2 g.1
    exact ⟨⟨f, (congrArg (a.2 ≫ ·) hf).trans g.2⟩, CategoryOfElements.ext _ _ _ hf⟩
  · obtain ⟨y, m, ⟨z, ⟨g⟩⟩, hm, hp⟩ := hG x.1 hx p
    obtain ⟨z', φ, ε, hφ⟩ := Y.exists_lift_iso z (eqToHom (G.w_obj z).symm ≫ V.p.map g)
    have hφ' : V.p.map (G.map φ) = V.p.map g ≫ ε.hom ≫ eqToHom (G.w_obj z').symm := by
      have h := Functor.congr_hom G.w φ
      simp only [Functor.comp_map] at h
      rw [h, hφ]
      simp
    obtain ⟨θ, hθ, hθ'⟩ := V.exists_factor g (G.map φ) _ hφ'
    obtain ⟨θ₁, h₁, h₁'⟩ := V.exists_factor (G.map φ) g (eqToHom (G.w_obj z') ≫ ε.inv)
      (by rw [hφ']; simp)
    have h₂ : θ ≫ θ₁ = 𝟙 y := V.hom_ext_of_factor g
      ((V.p.map_comp _ _).trans (by rw [hθ, h₁, V.p.map_id]; simp))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ₁) hθ').trans
        (h₁'.trans (Category.comp_id g).symm)))
    exact ⟨⟨y, x.2 ≫ m⟩, ⟨m, rfl⟩, ⟨⟨z', (x.2 ≫ m) ≫ θ⟩, ⟨⟨θ₁, (Category.assoc _ _ _).trans
      ((congrArg ((x.2 ≫ m) ≫ ·) h₂).trans (Category.comp_id _))⟩⟩⟩, hm, hp⟩

end SatakeTheory.MainEquivalence

end
