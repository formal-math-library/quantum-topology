import Canon.Lemmas.MainEquivalence.UniversalPoints.Elements
import Canon.MainEquivalence.SliceChart

/-!
# Universal points of slices

Let `q` be a morphism of prestacks in groupoids that has a universal point over the point `y` of the
target. Then it has universal points over all points under `y`, with the algebras that are obtained
by a change of the coefficients. So the universal points over points under the chart of a slice are
affine spaces.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_isInitial_of_isPushout`: change of coefficients.
* `DerivedGeometry.ClassicalPrestack.SliceChart.exists_isInitial`: slices.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.commRing ContractingChart.algebra

variable {k : Type u} [CommRing k] {B P M : ClassicalPrestack k}
  {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}
  {U : ObjectProperty B.obj}

/-- Maps of points over a point are maps over its algebra. -/
theorem algebraMapOver_comp_map {y : M.obj} {b a : StructuredArrow y q.toFunctor}
    (t : b.right ⟶ a.right) (h : b.hom ≫ q.map t = a.hom) :
    algebraMapOver b ≫ P.p.map t = algebraMapOver a := by
  rw [algebraMapOver, algebraMapOver, ← h]
  erw [M.p.map_comp]
  rw [p_map_map]
  simp

/-- **Universal points under a given one** are obtained by a change of the coefficients. -/
theorem exists_isInitial_of_isPushout {y x : M.obj} (v : y ⟶ x)
    {b : StructuredArrow y q.toFunctor} (hb : IsInitial b) {T : CommAlgCat.{u} k}
    {s : P.p.obj b.right ⟶ T} {c : M.p.obj x ⟶ T}
    (h : IsPushout (algebraMapOver b) (M.p.map v) s c) :
    ∃ (b' : StructuredArrow x q.toFunctor) (_ : IsInitial b') (e : T ≅ P.p.obj b'.right)
      (f : b.right ⟶ b'.right), b.hom ≫ q.map f = v ≫ b'.hom ∧
        c ≫ e.hom = algebraMapOver b' ∧ P.p.map f = s ≫ e.hom := by
  obtain ⟨b', f, e, hf⟩ := P.exists_lift_iso b.right s
  obtain ⟨u, ⟨hu, hvu⟩, -⟩ := M.existsUnique_factor v (b.hom ≫ q.map f)
    (c ≫ e.hom ≫ eqToHom (q.w_obj b').symm) (by
      erw [M.p.map_comp]
      rw [p_map_map, hf, ← reassoc_of% h.w, algebraMapOver]
      simp)
  let a : StructuredArrow x q.toFunctor := StructuredArrow.mk u
  have ha : c ≫ e.hom = algebraMapOver a := by simp [algebraMapOver, a, hu]
  have key (g : StructuredArrow x q.toFunctor) : ∃! t : b' ⟶ g.right, u ≫ q.map t = g.hom := by
    have hv (t : b' ⟶ g.right) : v ≫ u ≫ q.map t = b.hom ≫ q.map (f ≫ t) := by
      rw [← Category.assoc, hvu, Category.assoc, q.map_comp]
    let t₀ := hb.to (StructuredArrow.mk (v ≫ g.hom))
    have ht₀ : b.hom ≫ q.map t₀.right = v ≫ g.hom := StructuredArrow.w t₀
    have h₁ : algebraMapOver b ≫ P.p.map t₀.right = M.p.map v ≫ algebraMapOver g :=
      (algebraMapOver_comp_map _ ht₀).trans (by simp [algebraMapOver])
    obtain ⟨t, ht, hft⟩ := P.exists_factor f t₀.right (e.inv ≫ h.desc _ _ h₁) (by simp [hf])
    refine ⟨t, M.hom_ext_of_factor v ?_ ?_, fun t' ht' => ?_⟩
    · erw [M.p.map_comp]
      rw [hu, p_map_map, ht, ← cancel_mono (eqToHom (q.w_obj g.right))]
      simp [algebraMapOver]
    · exact (hv t).trans ((congrArg (b.hom ≫ q.map ·) hft).trans ht₀)
    · have h₂ : f ≫ t' = t₀.right := congrArg (fun m => m.right)
        (hb.hom_ext (StructuredArrow.homMk (f ≫ t') ((hv t').symm.trans (congrArg (v ≫ ·) ht')) :
          b ⟶ StructuredArrow.mk (v ≫ g.hom)) t₀)
      refine P.hom_ext_of_factor f ?_ (h₂.trans hft.symm)
      rw [ht, Iso.eq_inv_comp]
      refine h.hom_ext ?_ ?_
      · rw [← Category.assoc, ← hf, ← P.p.map_comp, h₂, h.inl_desc]
      · rw [← Category.assoc, ha, h.inr_desc]
        exact algebraMapOver_comp_map _ ht'
  choose t ht hu using key
  exact ⟨a, .ofUniqueHom (fun g => StructuredArrow.homMk (t g) (ht g)) fun g m =>
    StructuredArrow.hom_ext _ _ (hu g m.right (StructuredArrow.w m)), e, f, hvu.symm, ha, hf⟩

/-- The functions on a slice after a change of the coefficients. -/
theorem SliceChart.isPushout (S : SliceChart p q U) {A : CommAlgCat.{u} k}
    (φ : M.p.obj S.base ⟶ A) : IsPushout (algebraMapOver (StructuredArrow.mk S.hom)) φ
      (CommAlgCat.ofHom ((MvPolynomial.mapAlgHom (φ.hom.comp S.equiv.symm)).comp
        S.chart.coordinates.toAlgHom))
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (MvPolynomial (Fin S.chart.n) A))) := by
  refine .of_isColimit' ⟨?_⟩ (PushoutCocone.IsColimit.mk _ (fun t => CommAlgCat.ofHom
    (MvPolynomial.aevalTower t.inr.hom fun i => t.inl.hom
      (S.chart.coordinates.symm (MvPolynomial.X i))))
    (fun t => ?_) (fun t => ?_) fun t m h₁ h₂ => ?_)
  · ext r
    simp [S.coordinates_hom]
  · have h : (MvPolynomial.aevalTower t.inr.hom fun i => t.inl.hom
        (S.chart.coordinates.symm (MvPolynomial.X i))).comp
          (MvPolynomial.mapAlgHom (φ.hom.comp S.equiv.symm.toAlgHom)) =
        t.inl.hom.comp S.chart.coordinates.symm.toAlgHom := by
      refine MvPolynomial.algHom_ext' (AlgHom.ext fun b => ?_) fun i => by simp
      obtain ⟨r, rfl⟩ := S.equiv.surjective b
      have h₁ := ConcreteCategory.congr_hom t.condition r
      have h₂ : S.chart.coordinates.symm (MvPolynomial.C (S.equiv r)) =
          (algebraMapOver (StructuredArrow.mk S.hom)).hom r := by
        rw [← S.coordinates_hom, AlgEquiv.symm_apply_apply]
      refine Eq.trans ?_ (h₁.symm.trans (congrArg t.inl.hom h₂.symm))
      simp
    exact CommAlgCat.hom_ext (AlgHom.ext fun z => (DFunLike.congr_fun h _).trans
      (congrArg t.inl.hom (S.chart.coordinates.symm_apply_apply z)))
  · exact CommAlgCat.hom_ext (MvPolynomial.aevalTower_comp_toAlgHom _ _)
  · refine CommAlgCat.hom_ext (MvPolynomial.algHom_ext' ((congrArg CommAlgCat.Hom.hom h₂).trans
      (MvPolynomial.aevalTower_comp_toAlgHom _ _).symm) fun i => ?_)
    refine Eq.trans (congrArg m.hom (Eq.symm ?_)) ((ConcreteCategory.congr_hom h₁
      (S.chart.coordinates.symm (MvPolynomial.X i))).trans (by simp))
    refine (congrArg (MvPolynomial.map _) (S.chart.coordinates.apply_symm_apply _)).trans ?_
    exact MvPolynomial.map_X _ i

/-- **The universal points of a slice** over the points under its chart are affine spaces. -/
theorem SliceChart.exists_isInitial (S : SliceChart p q U) {x : M.obj} (v : S.base ⟶ x) :
    ∃ (b : StructuredArrow x q.toFunctor) (_ : IsInitial b)
      (e : P.p.obj b.right ≃ₐ[k] MvPolynomial (Fin S.chart.n) (M.p.obj x))
      (f : S.chart.point ⟶ b.right), S.hom ≫ q.map f = v ≫ b.hom ∧
      (∀ a, e ((algebraMapOver b).hom a) = MvPolynomial.C a) ∧
      ∀ i, e ((P.p.map f).hom (S.chart.coordinates.symm (MvPolynomial.X i))) =
        MvPolynomial.X i := by
  obtain ⟨b, hb, e, f, h, h₁, h₂⟩ :=
    exists_isInitial_of_isPushout v S.isInitial (S.isPushout (M.p.map v))
  refine ⟨b, hb, CommAlgCat.algEquivOfIso e.symm, f, h, fun a => ?_, fun i => ?_⟩
  · rw [← h₁]
    exact (CommAlgCat.inv_hom_apply e _)
  · rw [h₂]
    refine (CommAlgCat.inv_hom_apply e _).trans ?_
    refine (congrArg (MvPolynomial.map _) (S.chart.coordinates.apply_symm_apply _)).trans ?_
    exact MvPolynomial.map_X _ i

end DerivedGeometry.ClassicalPrestack

end
