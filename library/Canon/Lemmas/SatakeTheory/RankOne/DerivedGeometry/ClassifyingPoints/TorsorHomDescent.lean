import Canon.Lemmas.AffineGroup.Torsor.Pushout
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Torsors

/-!
# Morphisms of torsors descend

A morphism of torsors into the base change of a torsor along a faithfully flat map, whose two
images over the double base agree, comes from a unique morphism into the torsor itself.

## Main results

* `DerivedGeometry.LocallyTrivialTorsor.existsUnique_descendHom`.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra TensorProduct

namespace SatakeTheory.RankOne.DerivedGeometry.LocallyTrivialTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- The two cofaces of the functions of a torsor have the universal property of the cofaces of
its base, relative to the functions downstairs. -/
theorem exists_algHom_of_cofaces {b c d : LocallyTrivialTorsor k H} (j : b ⟶ c) (q₀ q₁ : c ⟶ d)
    (hw : j ≫ q₀ = j ≫ q₁)
    (hd : ∀ (T : CommAlgCat.{u} k) (g₀ g₁ : c.base ⟶ T), j.base ≫ g₀ = j.base ≫ g₁ →
      ∃ h : d.base ⟶ T, q₀.base ≫ h = g₀ ∧ q₁.base ≫ h = g₁)
    (T : Type u) [CommRing T] [Algebra k T] (g₀ g₁ : c.torsor.A →ₐ[k] T)
    (hg : g₀.comp j.map.toAlgHom = g₁.comp j.map.toAlgHom) :
    ∃ h : d.torsor.A →ₐ[k] T, h.comp q₀.map.toAlgHom = g₀ ∧ h.comp q₁.map.toAlgHom = g₁ := by
  let ι := IsScalarTower.toAlgHom k c.base c.torsor.A
  have hb : ∀ x, g₀ (ι (j.base.hom x)) = g₁ (ι (j.base.hom x)) := fun x ↦ by
    show g₀ (algebraMap c.base c.torsor.A (j.base.hom x)) =
      g₁ (algebraMap c.base c.torsor.A (j.base.hom x))
    rw [← j.map.map_algebraMap]
    exact DFunLike.congr_fun hg _
  obtain ⟨v, hv₀, hv₁⟩ := hd (CommAlgCat.of k T) (CommAlgCat.ofHom (g₀.comp ι))
    (CommAlgCat.ofHom (g₁.comp ι)) (CommAlgCat.hom_ext (AlgHom.ext hb))
  have hv₀' : ∀ x, v.hom (q₀.base.hom x) = g₀ (algebraMap c.base c.torsor.A x) := fun x ↦
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hv₀) x
  have hv₁' : ∀ x, v.hom (q₁.base.hom x) = g₁ (algebraMap c.base c.torsor.A x) := fun x ↦
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hv₁) x
  obtain ⟨h, ⟨hu, hh⟩, -⟩ := q₀.map.existsUnique_algHom g₀ v.hom fun x ↦ (hv₀' x).symm
  refine ⟨h, hu, j.map.algHom_ext (fun a ↦ ?_) fun x ↦ ?_⟩
  · show h (q₁.map.toAlgHom (j.map.toAlgHom a)) = g₁ (j.map.toAlgHom a)
    have he : q₁.map.toAlgHom (j.map.toAlgHom a) = q₀.map.toAlgHom (j.map.toAlgHom a) :=
      (DFunLike.congr_fun
        (congrArg (fun m : Hom b d => m.map.toAlgHom) hw) a).symm
    rw [he]
    exact (DFunLike.congr_fun hu _).trans (DFunLike.congr_fun hg a)
  · show h (q₁.map.toAlgHom (algebraMap c.base c.torsor.A x)) = _
    rw [q₁.map.map_algebraMap, ← hv₁' x]
    exact DFunLike.congr_fun hh _

/-- **Morphisms of torsors descend along faithfully flat maps.** -/
theorem existsUnique_descendHom {a b c d : LocallyTrivialTorsor k H} (j : b ⟶ c) (q₀ q₁ : c ⟶ d)
    (hj : j.base.hom.toRingHom.FaithfullyFlat) (hw : j ≫ q₀ = j ≫ q₁)
    (hd : ∀ (T : CommAlgCat.{u} k) (g₀ g₁ : c.base ⟶ T), j.base ≫ g₀ = j.base ≫ g₁ →
      ∃ h : d.base ⟶ T, q₀.base ≫ h = g₀ ∧ q₁.base ≫ h = g₁)
    (g : a ⟶ c) (hg : g ≫ q₀ = g ≫ q₁) (w : a.base ⟶ b.base) (hgw : g.base = w ≫ j.base) :
    ∃! m : a ⟶ b, m.base = w ∧ m ≫ j = g := by
  have hff := j.map.faithfullyFlat_toAlgHom hj
  have hinj : Function.Injective j.map.toAlgHom := hff.injective
  have himg : ∀ x, ∃ y, j.map.toAlgHom y = g.map.toAlgHom x := fun x ↦
    AlgHom.exists_apply_eq_of_eq j.map.toAlgHom hff q₀.map.toAlgHom q₁.map.toAlgHom
      (exists_algHom_of_cofaces j q₀ q₁ hw hd)
      (DFunLike.congr_fun (congrArg (fun m : Hom a d => m.map.toAlgHom) hg) x)
  let e := AlgEquiv.ofInjective j.map.toAlgHom hinj
  let l : a.torsor.A →ₐ[k] b.torsor.A :=
    e.symm.toAlgHom.comp (g.map.toAlgHom.codRestrict j.map.toAlgHom.range himg)
  have hl : ∀ x, j.map.toAlgHom (l x) = g.map.toAlgHom x := fun x ↦
    congrArg Subtype.val
      (e.apply_symm_apply (g.map.toAlgHom.codRestrict j.map.toAlgHom.range himg x))
  have hlc : j.map.toAlgHom.comp l = g.map.toAlgHom := AlgHom.ext hl
  have hle : a.torsor.coaction.IsEquivariant b.torsor.coaction l.toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) j.map.toAlgHom.toLinearMap
      hinj ?_
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.rTensor_comp_apply, ← AlgHom.comp_toLinearMap, hlc, g.map.isEquivariant.apply,
      j.map.isEquivariant.apply]
    exact congrArg c.torsor.coaction.coact (hl x).symm
  have hlb : ∀ x, l (algebraMap a.base a.torsor.A x) = algebraMap b.base b.torsor.A (w.hom x) :=
    fun x ↦ hinj (by
      rw [hl, g.map.map_algebraMap, j.map.map_algebraMap, hgw]
      rfl)
  refine ⟨⟨w, ⟨l, hle, hlb⟩⟩, ⟨rfl, Hom.ext hgw.symm hlc⟩, ?_⟩
  rintro m ⟨hm₁, hm₂⟩
  refine Hom.ext hm₁ (AlgHom.ext fun x ↦ hinj ((hl x).symm ▸ ?_))
  exact DFunLike.congr_fun (congrArg (fun m : Hom a c => m.map.toAlgHom) hm₂) x

end SatakeTheory.RankOne.DerivedGeometry.LocallyTrivialTorsor
