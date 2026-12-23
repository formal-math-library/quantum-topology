import Canon.Lemmas.Supplements.WebsterWilliamson.DivisibleSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LevelSystem
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenClasses

/-!
# Torsion elements on the open parts of the charts

Let `c` be a semi-invariant. The torsion elements on the open parts of the charts where `c` does not
vanish form an adic system of flat modules.

## Main result

* `Supplements.WebsterWilliamson.isAdicFlat_levelSystem`
-/

open CategoryTheory Opposite WebsterWilliamson Charts QuotientStack LisseEtale
open StatementNotions.EtaleCohomology

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] (c : SemiInvariant S) (Z : Set (SemiInvariant S))

/-- A map of charts with the same functions is one of closed subschemes with the same functions. -/
theorem bijective_locusAlgHom {p q : Chart S F} {f : p ⟶ q} (h : Function.Bijective f.algHom) :
    Function.Bijective (Chart.locusAlgHom Z f) := by
  refine ⟨Ideal.quotientMap_injective' (H := fun _ ↦ Chart.algHom_mem_locusIdeal Z f)
    fun a ha ↦ ?_, fun b ↦ ?_⟩
  · rw [← Ideal.comap_map_of_bijective f.algHom h (I := q.locusIdeal Z)]
    refine Ideal.comap_mono (Ideal.span_le.2 ?_) ha
    rintro _ ⟨d, hd, rfl⟩
    exact (Ideal.mem_iff_of_associated (Chart.associated_value d f)).1
      (Ideal.mem_map_of_mem _ (Chart.value_mem_locusIdeal q hd))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, rfl⟩ := h.2 b
    exact ⟨Ideal.Quotient.mk _ a, rfl⟩

/-- The charts of a point in different levels have the same open part. -/
theorem bijective_mapAway_chartMap (p : LisseEtale S F) {m m' : ℕ} (h : m ≤ m') :
    Function.Bijective (Chart.mapAway c (chartMap (𝟙 p) h)).algHom := by
  let L := Localization.Away (c.value p.point)
  let φ : L →+* L := (Chart.mapAway c (chartMap (𝟙 p) h)).algHom.toRingHom
  have h' : φ = .id L := IsLocalization.ringHom_ext (.powers (c.value p.point))
    (RingHom.ext fun a ↦ congr(($(awayFunctor_map_comp c (chartMap (𝟙 p) h))).algHom a))
  have : Function.Bijective φ := h' ▸ Function.bijective_id
  exact this

variable (J : UnitsResolution.{0, 0} k) (n : ℕ) (u : ℤ_[ℓ]ˣ)

omit [Fintype k] in
/-- Isomorphic algebras have isomorphic groups in a resolution. -/
theorem bijective_map {R T : Type} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
    {φ : R →ₐ[k] T} (h : Function.Bijective φ) : Function.Bijective (J.map n φ) := by
  let e := AlgEquiv.ofBijective φ h
  have h₁ : e.symm.toAlgHom.comp φ = .id k R := AlgHom.ext e.symm_apply_apply
  have h₂ : φ.comp e.symm.toAlgHom = .id k T := AlgHom.ext e.apply_symm_apply
  refine Function.bijective_iff_has_inverse.2 ⟨J.map n e.symm.toAlgHom, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← J.map_comp, h₁, J.map_id]
  · rw [← J.map_comp, h₂, J.map_id]

/-- The elements that `ℓ ^ m` kills in isomorphic groups. -/
def powerTorsionEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (m : ℕ) :
    PowerTorsion ℓ m A ≃+ PowerTorsion ℓ m B where
  toFun := PowerTorsion.map le_rfl e.toAddMonoidHom
  invFun := PowerTorsion.map le_rfl e.symm.toAddMonoidHom
  left_inv x := PowerTorsion.ext (by
    rw [PowerTorsion.val_map_rfl, PowerTorsion.val_map_rfl]
    exact e.symm_apply_apply _)
  right_inv x := PowerTorsion.ext (by
    rw [PowerTorsion.val_map_rfl, PowerTorsion.val_map_rfl]
    exact e.apply_symm_apply _)
  map_add' := map_add _

/-- The sections of the torsion elements on an open part. -/
def openSectionsEquiv (p : LisseEtale S F) (m : ℕ) :
    ((levelSystem ((openSections S F c).obj (torsionSheaf S F Z J.toFlasqueComplex n u))).obj
      (op m)).obj.obj (op p) ≃+ PowerTorsion ℓ m (J.obj n (((p.toChart m).away c).locusRing Z)) :=
  AddEquiv.refl (PowerTorsion ℓ m (J.obj n (((p.toChart m).away c).locusRing Z)))

/-- The restriction of a torsion element on an open part. -/
theorem map_torsionSheaf {p q : Chart S F} (f : p ⟶ q)
    (x : PowerTorsion ℓ (q.away c).level (J.obj n ((q.away c).locusRing Z))) :
    ((openSections S F c).obj (torsionSheaf S F Z J.toFlasqueComplex n u)).obj.map f.op x =
      torsionRestriction Z J.toFlasqueComplex n u (Chart.mapAway c f) x := rfl

/-- The transition maps multiply the torsion elements by `ℓ`. -/
theorem val_openSectionsEquiv_map (p : LisseEtale S F) (m : ℕ) (x) :
    (openSectionsEquiv c Z J n u p m
      (((levelSystem ((openSections S F c).obj (torsionSheaf S F Z J.toFlasqueComplex n u))).map
        (homOfLE m.le_succ).op).hom.app (op p) x)).val =
      ℓ • J.map n (Chart.locusAlgHom Z (Chart.mapAway c (chartMap (n := m + 1) (𝟙 p) m.le_succ)))
        (openSectionsEquiv c Z J n u p (m + 1) x).val := by
  let f := Chart.mapAway c (chartMap (n := m + 1) (𝟙 p) m.le_succ)
  have hf : f.power = 0 := Chart.power_mapAway c _
  let y : PowerTorsion ℓ (m + 1) (J.obj n (((p.toChart (m + 1)).away c).locusRing Z)) :=
    openSectionsEquiv c Z J n u p (m + 1) x
  have h₀ : torsionRestriction Z J.toFlasqueComplex n u f y =
      PowerTorsion.map (ℓ := ℓ) m.le_succ (J.map n (Chart.locusAlgHom Z f)) y := by
    rw [torsionRestriction, hf, zpow_zero, Units.val_one, one_smul]
    rfl
  have h₁ : (PowerTorsion.map (ℓ := ℓ) m.le_succ (J.map n (Chart.locusAlgHom Z f)) y).val =
      ℓ • J.map n (Chart.locusAlgHom Z f) y.val :=
    (PowerTorsion.val_map _ _ _).trans (congrArg (· • J.map n (Chart.locusAlgHom Z f) y.val)
      (by simp))
  exact (congrArg PowerTorsion.val ((map_torsionSheaf c Z J n u
    (chartMap (n := m + 1) (𝟙 p) m.le_succ) y).trans h₀)).trans h₁

/-- The torsion elements on the open parts form adic systems of flat modules. -/
theorem isAdicFlat_levelSystem : IsAdicFlat ℓ
    (levelSystem ((openSections S F c).obj (torsionSheaf S F Z J.toFlasqueComplex n u))) := by
  let f (p : LisseEtale S F) (m : ℕ) := Chart.mapAway c (chartMap (𝟙 p) m.zero_le)
  let e (p : LisseEtale S F) (m : ℕ) := (openSectionsEquiv c Z J n u p m).trans (powerTorsionEquiv
    (.ofBijective (J.map n (Chart.locusAlgHom Z (f p m))) (bijective_map J n
      (bijective_locusAlgHom Z (bijective_mapAway_chartMap c p m.zero_le)))) m)
  refine isAdicFlat_of_powerTorsion (Fact.out : ℓ.Prime).ne_zero
    (A := fun p ↦ J.obj n (((p.toChart 0).away c).locusRing Z))
    (fun p N hN a ↦ J.exists_nsmul_eq hN a) e fun p m x ↦ ?_
  have he (m : ℕ) (x) : (e p m x).val =
      J.map n (Chart.locusAlgHom Z (f p m)) (openSectionsEquiv c Z J n u p m x).val :=
    PowerTorsion.val_map_rfl _ _
  have hf : Chart.mapAway c (chartMap (n := m) (𝟙 p) m.zero_le) ≫
      Chart.mapAway c (chartMap (n := m + 1) (𝟙 p) m.le_succ) =
        Chart.mapAway c (chartMap (n := m + 1) (𝟙 p) (m + 1).zero_le) := by
    refine congr(($((awayFunctor S F c).map_comp _ _)).hom).symm.trans ?_
    rw [chartMap_comp, Category.comp_id]
  rw [he, he, val_openSectionsEquiv_map, map_nsmul, ← J.map_comp, ← Chart.locusAlgHom_comp, hf]

end Supplements.WebsterWilliamson
