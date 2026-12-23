import Canon.Lemmas.MainEquivalence.UniversalPoints.CoveredStratum
import Canon.Lemmas.MainEquivalence.UniversalPoints.SlicePoints

/-!
# Zero sections of slices

Let `p : P → B` and `q : P → M` be morphisms of prestacks in groupoids such that slices reach all
points of `M`, and let `z` be a section of `q` that meets the open part of `B` only over the zero
algebra. Then `z` is the zero section of the slices: it is fully faithful and covers the complement
of the open part.

## Main results

* `SatakeTheory.MainEquivalence.bijective_map_of_sliceChart`
* `SatakeTheory.MainEquivalence.coversLocus_of_sliceChart`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory.Kashiwara (avoiding)

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

variable {k : Type u} [CommRing k] {B P M : ClassicalPrestack k}
  {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}
  {U : ObjectProperty B.obj}

namespace DerivedGeometry.ClassicalPrestack.SliceChart

variable (S : SliceChart p q U)

/-- The universal point of a slice maps to each point over a point under its chart. -/
theorem exists_comp_map_eq {a : P.obj} (v : S.base ⟶ q.obj a) :
    ∃ f : S.chart.point ⟶ a, S.hom ≫ q.map f = v :=
  ⟨(S.isInitial.to (StructuredArrow.mk v)).right, StructuredArrow.w (S.isInitial.to _)⟩

/-- On a reduced point that avoids the open part, the coordinates of a slice are zero. -/
theorem map_zeroIdeal_eq_bot {a : P.obj} [IsReduced (P.p.obj a)]
    (ha : p.obj a ∈ avoiding B {a | U a}) (f : S.chart.point ⟶ a) :
    S.chart.zeroIdeal.map (P.p.map f).hom = ⊥ := by
  refine eq_bot_iff.2 fun g hg => ?_
  let l : P.p.obj a ⟶ CommAlgCat.of k (Localization.Away g) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k (P.p.obj a) (Localization.Away g))
  obtain ⟨y, t, e, ht⟩ := P.exists_lift_iso a l
  have hu : IsUnit ((P.p.map t).hom g) := ht ▸
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away g) g).map e.hom.hom
  have hU : U (p.obj y) := (S.iff_map_eq_top (f ≫ t)).2 (Ideal.eq_top_of_isUnit_mem _ (by
    have h := Ideal.mem_map_of_mem (P.p.map t).hom hg
    rwa [Ideal.map_mapₐ, ← CommAlgCat.hom_comp, ← P.p.map_comp] at h) hu)
  by_contra hg0
  refine ha (p.obj y) (p.map t) (not_subsingleton_iff_nontrivial.1 fun h => hg0 ?_) hU
  have : Subsingleton (P.p.obj y) := p.w_obj y ▸ h
  obtain ⟨n, hn⟩ := (IsLocalization.subsingleton_iff (S := Localization.Away g)
    (M := Submonoid.powers g)).1 (CommAlgCat.algEquivOfIso e).toEquiv.subsingleton
  exact IsReduced.eq_zero g ⟨n, hn⟩

/-- Maps that take the coordinates of a slice to zero are determined by the functions on its
chart. -/
theorem eq_of_map_zeroIdeal_eq_bot {R : CommAlgCat.{u} k} {φ φ' : P.p.obj S.chart.point ⟶ R}
    (h₀ : S.chart.zeroIdeal.map φ.hom = ⊥) (h₀' : S.chart.zeroIdeal.map φ'.hom = ⊥)
    (h : algebraMapOver (StructuredArrow.mk S.hom) ≫ φ =
      algebraMapOver (StructuredArrow.mk S.hom) ≫ φ') : φ = φ' := by
  have h0 {ψ : P.p.obj S.chart.point ⟶ R} (h : S.chart.zeroIdeal.map ψ.hom = ⊥)
      (i : Fin S.chart.n) : ψ.hom (S.chart.coordinates.symm (MvPolynomial.X i)) = 0 :=
    h.le (Ideal.mem_map_of_mem ψ.hom (Ideal.subset_span ⟨i, rfl⟩))
  have key : φ.hom.toRingHom.comp S.chart.coordinates.symm.toRingEquiv.toRingHom =
      φ'.hom.toRingHom.comp S.chart.coordinates.symm.toRingEquiv.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => (h0 h₀ i).trans (h0 h₀' i).symm
    obtain ⟨s, rfl⟩ := S.equiv.surjective r
    rw [← S.coordinates_hom]
    simpa using congrArg (fun m => m.hom s) h
  ext x
  simpa using congrArg (fun m => m (S.chart.coordinates x)) key

end DerivedGeometry.ClassicalPrestack.SliceChart

namespace SatakeTheory.MainEquivalence

variable {z : M.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- **The zero sections of slices are fully faithful.** -/
theorem bijective_map_of_sliceChart
    (hM : ∀ x : M.obj, ∃ S : SliceChart p q U, Nonempty (S.base ⟶ x))
    (β : z.comp q ≅ BasedFunctor.id M.toBasedCategory) (a b : M.obj) :
    Function.Bijective (z.map : (a ⟶ b) → _) := by
  let e := (BasedNatTrans.forgetful _ _).mapIso β
  refine ⟨fun f f' h => (cancel_epi (e.hom.app a)).1 ((e.hom.naturality f).symm.trans
    ((congrArg (fun m => q.map m ≫ e.hom.app b) h).trans (e.hom.naturality f'))), fun φ => ?_⟩
  let f : a ⟶ b := e.inv.app a ≫ q.map φ ≫ e.hom.app b
  have hf : q.map (z.map f) = q.map φ := by
    refine (cancel_mono (e.hom.app b)).1 ((e.hom.naturality f).trans ?_)
    exact Iso.hom_inv_id_assoc (e.app a) _
  obtain ⟨S, ⟨v⟩⟩ := hM a
  obtain ⟨g, -⟩ := S.exists_comp_map_eq (v ≫ e.inv.app a)
  refine ⟨f, (existsUnique_lift_map q g (g ≫ φ) (q.map φ) (q.map_comp _ _).symm).unique
    ⟨?_, hf⟩ ⟨rfl, rfl⟩⟩
  have h : S.hom ≫ q.map (g ≫ z.map f) = S.hom ≫ q.map (g ≫ φ) := by
    rw [q.map_comp, q.map_comp, hf]
  exact congrArg CommaMorphism.right (S.isInitial.hom_ext
    (StructuredArrow.homMk (g ≫ z.map f) h :
      StructuredArrow.mk S.hom ⟶ StructuredArrow.mk (S.hom ≫ q.map (g ≫ φ)))
    (StructuredArrow.homMk (g ≫ φ) rfl))

/-- **The zero sections of slices cover the complement of the open part.** -/
theorem coversLocus_of_sliceChart (hU : ∀ {x y : B.obj} (_ : x ⟶ y), U x → U y)
    (hM : ∀ x : M.obj, ∃ S : SliceChart p q U, Nonempty (S.base ⟶ x))
    (β : z.comp q ≅ BasedFunctor.id M.toBasedCategory)
    (hz : ∀ x : M.obj, U (p.obj (z.obj x)) → Subsingleton (M.p.obj x)) :
    CoversLocus z (p.obj ⁻¹' avoiding B {a | U a}) := by
  have mem (b : M.obj) : p.obj (z.obj b) ∈ avoiding B {a | U a} := fun c m hc hc' => by
    obtain ⟨b', ⟨e⟩⟩ := mem_essImage_of_hom (z.comp p) m ⟨b, ⟨Iso.refl _⟩⟩
    have := hz b' (hU e.inv hc')
    have : Subsingleton (B.p.obj ((z.comp p).obj b')) := (z.comp p).w_obj b' ▸ this
    exact not_subsingleton _ (CommAlgCat.algEquivOfIso (B.p.mapIso e)).symm.toEquiv.subsingleton
  refine ⟨fun b _ => mem b, fun a ha hred x => ?_⟩
  obtain ⟨S, ⟨v⟩⟩ := hM (q.obj a)
  obtain ⟨f, hf⟩ := S.exists_comp_map_eq v
  obtain ⟨f', hf'⟩ := S.exists_comp_map_eq (a := z.obj (q.obj a)) (v ≫ β.inv.app (q.obj a))
  have e : P.p.obj a = P.p.obj (z.obj (q.obj a)) :=
    (q.w_obj a).symm.trans (z.w_obj (q.obj a)).symm
  have : IsReduced (P.p.obj (z.obj (q.obj a))) := e ▸ hred
  have key : P.p.map f ≫ eqToHom e = P.p.map f' := by
    refine S.eq_of_map_zeroIdeal_eq_bot ?_ (S.map_zeroIdeal_eq_bot (mem (q.obj a)) f') ?_
    · rw [CommAlgCat.hom_comp, ← Ideal.map_mapₐ, S.map_zeroIdeal_eq_bot ha f, Ideal.map_bot]
    · have h := IsHomLift.fac' M.p (𝟙 (M.p.obj (q.obj a))) (β.inv.app (q.obj a))
      have h₁ := algebraMapOver_comp_map (b := StructuredArrow.mk S.hom)
        (a := StructuredArrow.mk v) f hf
      have h₂ := algebraMapOver_comp_map (b := StructuredArrow.mk S.hom)
        (a := StructuredArrow.mk (v ≫ β.inv.app (q.obj a))) f' hf'
      have h₃ := (M.p.map_comp v (β.inv.app (q.obj a))).trans (congrArg (M.p.map v ≫ ·) (h.trans
        ((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))))
      rw [← Category.assoc, h₁, h₂, algebraMapOver, algebraMapOver]
      refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) h₃.symm)
      rw [Category.assoc, eqToHom_trans]
      exact ((Category.assoc _ _ _).trans (congrArg (M.p.map v ≫ ·) (eqToHom_trans _ _))).symm
  obtain ⟨m, ⟨hm, -⟩, -⟩ := existsUnique_factor P f f' (eqToHom e) key
  obtain ⟨h, hs⟩ := smooth_and_surjective_of_isIso (eqToHom e)
  exact ⟨q.obj a, m, hm ▸ ⟨h, hs x⟩⟩

end SatakeTheory.MainEquivalence
