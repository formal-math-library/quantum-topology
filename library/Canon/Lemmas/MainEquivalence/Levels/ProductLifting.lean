import Canon.Lemmas.MainEquivalence.Covectors.ProductPoints
import Canon.Lemmas.MainEquivalence.Levels.RelativeLifting

/-!
# Charts of products over a chart of one factor

Let a point of a product of two prestacks lie over a chart of the second factor.  It is a chart of
the product if its first component lifts along square-zero thickenings relative to this chart.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasRelativeLifting.hasInfinitesimalLifting_prod`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W T : ClassicalPrestack k} {u : T.obj} {P : (W.prod T).obj}

/-- **Points over a chart** of the second factor that lift relative to it are charts of the
product. -/
theorem HasRelativeLifting.hasInfinitesimalLifting_prod {n : u ⟶ P.snd}
    (h : HasRelativeLifting (T.p.map n ≫ eqToHom P.base_eq)) (hu : T.HasInfinitesimalLifting u) :
    (W.prod T).HasInfinitesimalLifting P := by
  intro t t₀ p hs hz f
  have hp (r : T.p.obj t.snd) : (eqToHom t₀.base_eq).hom ((T.p.map p.snd).hom r) =
      (W.p.map p.fst).hom ((eqToHom t.base_eq).hom r) :=
    AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (map_snd_eqToHom p)) r
  have he {A B : CommAlgCat.{u} k} (e : A = B) : Function.Bijective (eqToHom e).hom :=
    (CommAlgCat.algEquivOfIso (eqToIso e)).bijective
  obtain ⟨b, hb⟩ := hu p.snd (fun r => by
      obtain ⟨s, hs'⟩ := hs ((eqToHom t₀.base_eq).hom r)
      obtain ⟨s, rfl⟩ := (he t.base_eq).2 s
      exact ⟨s, (he t₀.base_eq).1 ((hp s).trans hs')⟩) (fun x y hx hy => by
      have h₀ {r : T.p.obj t.snd} (hr : (T.p.map p.snd).hom r = 0) :
          (W.p.map p.fst).hom ((eqToHom t.base_eq).hom r) = 0 := by rw [← hp, hr, map_zero]
      exact (he t.base_eq).1 (((map_mul _ x y).trans (hz _ _ (h₀ hx) (h₀ hy))).trans
        (map_zero _).symm)) (n ≫ f.snd)
  obtain ⟨a, ha, ha'⟩ := h p.fst hs hz f.fst (T.p.map b ≫ eqToHom t.base_eq) (by
    rw [Category.assoc, ← map_snd_eqToHom p, ← T.p.map_comp_assoc, hb, T.p.map_comp, Category.assoc,
      map_snd_eqToHom, Category.assoc])
  obtain ⟨q, hq, hq', hq''⟩ := exists_factor_pair (𝟙 P.fst) n a b (W.p.map a)
    (by rw [W.p.map_id, Category.id_comp]) ha'.symm
  rw [Category.id_comp] at hq'
  refine ⟨q, hom_ext_pair (𝟙 P.fst) n ?_ ?_ ?_⟩
  · exact congrArg W.p.map ((congrArg (· ≫ p.fst) hq').trans ha)
  · exact congrArg (𝟙 P.fst ≫ ·) ((congrArg (· ≫ p.fst) hq').trans ha)
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ p.snd) hq'').trans hb)

end DerivedGeometry.ClassicalPrestack

end
