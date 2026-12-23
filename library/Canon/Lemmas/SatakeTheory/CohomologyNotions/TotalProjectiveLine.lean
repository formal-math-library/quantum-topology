import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.ProjectiveLinePoints
import Canon.Lemmas.SatakeTheory.CohomologyNotions.CoverClasses
import Canon.Lemmas.SatakeTheory.CohomologyNotions.OpenClasses
import Canon.Lemmas.SatakeTheory.CohomologyNotions.PuncturedLine

/-!
# The total pushforward to the point of the projective line

The cohomology of the functions of the projective line is a line in the degrees `-1` and `1` and
zero in the others. The two charts are affine lines and meet in the line without the origin, so this
is the Mayer–Vietoris sequence of the charts.

## Main results

* `SatakeTheory.finrank_pointPushforward_projectiveLine`: the single degrees.
* `SatakeTheory.finrank_totalPointPushforward_projectiveLine`: the total has dimension two.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement MvPolynomial TopologicalSpace

namespace SatakeTheory

attribute [local instance] MvPolynomial.gradedAlgebra SheafOfModules.hasExt

variable (k : Type u) [Field k]

/-- The affine line as a chart of the projective line. -/
def lineChartHom (i : Fin 2) : affineLineOver k ⟶ projectiveLine k :=
  Over.homMk (projectiveLine.chart k i) (projectiveLine.chart_hom k i)

instance isOpenImmersion_lineChartHom (i : Fin 2) : IsOpenImmersion (lineChartHom k i).left :=
  inferInstanceAs (IsOpenImmersion (projectiveLine.chart k i))

/-- The line without the origin in the affine line. -/
def puncturedLineHom : puncturedSpace k 0 ⟶ affineLineOver k :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 1) k)
    (Localization.Away (X (Fin.last 0) : MvPolynomial (Fin 1) k))))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp]
      rfl)

instance isOpenImmersion_puncturedLineHom : IsOpenImmersion (puncturedLineHom k).left :=
  inferInstanceAs (IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap _
    (Localization.Away (X (Fin.last 0) : MvPolynomial (Fin 1) k))))))

instance isOpenImmersion_puncturedLineHom_comp :
    IsOpenImmersion (puncturedLineHom k ≫ lineChartHom k 1).left :=
  inferInstanceAs (IsOpenImmersion ((puncturedLineHom k).left ≫ (lineChartHom k 1).left))

/-- The charts cover the projective line. -/
theorem sup_opensRange_lineChartHom :
    (lineChartHom k 0).left.opensRange ⊔ (lineChartHom k 1).left.opensRange = ⊤ :=
  top_le_iff.1 ((projectiveLine.iSup_opensRange_chart k).ge.trans
    (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩)))

/-- The second chart meets the first one where the coordinate is not zero. -/
theorem preimage_opensRange_lineChartHom :
    (lineChartHom k 1).left ⁻¹ᵁ (lineChartHom k 0).left.opensRange =
      PrimeSpectrum.basicOpen (X 0) := by
  have h := Proj.awayι_preimage_basicOpen (grading 1 k) (coordinate_mem 1 k 1) one_pos
    (coordinate_mem 1 k 0) one_pos
  have h0 : (projectiveLine.chartEquiv k 1).symm (coordinateFraction 1 k 1 0) = X 0 := by
    rw [RingEquiv.symm_apply_eq]
    refine Eq.trans ?_ (eval₂Hom_X' _ _ _).symm
    rw [show (1 + 1 : Fin 2) = 0 from rfl]
  change projectiveLine.chart k 1 ⁻¹ᵁ (projectiveLine.chart k 0).opensRange = _
  rw [projectiveLine.opensRange_chart, ← h0]
  exact congrArg ((Spec.map (projectiveLine.chartEquiv k 1).symm.toCommRingCatIso.hom) ⁻¹ᵁ ·) h

/-- The charts meet in the line without the origin. -/
theorem opensRange_puncturedLineHom_comp :
    (puncturedLineHom k ≫ lineChartHom k 1).left.opensRange =
      (lineChartHom k 0).left.opensRange ⊓ (lineChartHom k 1).left.opensRange := by
  have h : (puncturedLineHom k).left.opensRange = PrimeSpectrum.basicOpen (X 0) :=
    Opens.ext (PrimeSpectrum.localization_away_comap_range
      (Localization.Away (X (Fin.last 0) : MvPolynomial (Fin 1) k)) (X (Fin.last 0)))
  refine ((puncturedLineHom k).left.opensRange_comp (lineChartHom k 1).left).trans ?_
  rw [h, inf_comm, ← preimage_opensRange_lineChartHom]
  exact Scheme.Hom.image_preimage_eq_opensRange_inf _ _

/-- The classes on the overlap of the charts are those of the line without the origin. -/
theorem nonempty_ext_overlap (n : ℕ) :
    Nonempty (Ext (sectionsSupportedIn (structureModule (projectiveLine k))
      ((lineChartHom k 0).left.opensRange ⊓ (lineChartHom k 1).left.opensRange))
      (structureModule (projectiveLine k)) n ≃ₗ[k]
      Ext (structureModule (puncturedSpace k 0)) (structureModule (puncturedSpace k 0)) n) := by
  have h := OpenClasses.nonempty_ext_linearEquiv (puncturedLineHom k ≫ lineChartHom k 1) n
  rwa [opensRange_puncturedLineHom_comp] at h

variable [CharZero k]

/-- The endomorphisms of the functions on a chart are a line. -/
theorem finrank_ext_zero_chart (i : Fin 2) :
    Module.finrank k (Ext (sectionsSupportedIn (structureModule (projectiveLine k))
      (lineChartHom k i).left.opensRange) (structureModule (projectiveLine k)) 0) = 1 :=
  (OpenClasses.nonempty_ext_linearEquiv (lineChartHom k i) 0).some.finrank_eq.trans
    ((pointPushforwardEquiv (affineLineOver k) 1 _ (e := -1) (by norm_num)).finrank_eq.symm.trans
      (finrank_pointPushforward_affineLine k))

/-- A chart has no classes in positive degrees. -/
theorem subsingleton_ext_chart (i : Fin 2) (n : ℕ) :
    Subsingleton (Ext (sectionsSupportedIn (structureModule (projectiveLine k))
      (lineChartHom k i).left.opensRange) (structureModule (projectiveLine k)) (n + 1)) :=
  have := SixOperations.AffineLineExt.subsingleton_ext k n
  (OpenClasses.nonempty_ext_linearEquiv (lineChartHom k i) (n + 1)).some.toEquiv.subsingleton

/-- The classes of the projective line are a line in the degrees zero and two and zero in the
others. -/
theorem finrank_ext_projectiveLine_eq_ite (m : ℕ) :
    FiniteDimensional k
      (Ext (structureModule (projectiveLine k)) (structureModule (projectiveLine k)) m) ∧
    Module.finrank k
      (Ext (structureModule (projectiveLine k)) (structureModule (projectiveLine k)) m) =
        if m = 0 ∨ m = 2 then 1 else 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := finrank_ext_of_cover k (structureModule (projectiveLine k))
    (sup_opensRange_lineChartHom k) (finrank_ext_zero_chart k 0) (subsingleton_ext_chart k 0)
    (finrank_ext_zero_chart k 1) (subsingleton_ext_chart k 1)
    ((nonempty_ext_overlap k 0).some.finrank_eq.trans (finrank_ext_zero_puncturedLine k))
  match m with
  | 0 => exact ⟨Module.finite_of_finrank_pos (h₀ ▸ one_pos), h₀⟩
  | 1 => exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | 2 =>
    have h := ((h₂ 0).some.trans (nonempty_ext_overlap k 1).some).finrank_eq.trans
      (finrank_ext_one_puncturedLine k)
    exact ⟨Module.finite_of_finrank_pos (h ▸ one_pos), h⟩
  | n + 3 =>
    have : IsAffine (puncturedSpace k 0).left := inferInstanceAs (IsAffine (Spec _))
    have : Subsingleton (Ext (structureModule (puncturedSpace k 0))
        (structureModule (puncturedSpace k 0)) (n + 1 + 1)) :=
      subsingleton_ext_of_isAffine 1 (DModule.structureSheaf (puncturedSpace k 0)).property
        (by omega)
    have := ((h₂ (n + 1)).some.trans (nonempty_ext_overlap k (n + 1 + 1)).some).toEquiv.subsingleton
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩

/-- The cohomology of the functions of the projective line is a line in the degrees one and minus
one and zero in the others. -/
theorem finrank_pointPushforward_projectiveLine (e : ℤ) :
    FiniteDimensional k ((pointPushforward (projectiveLine k) e).obj
      (structureModule (projectiveLine k))) ∧
    Module.finrank k ((pointPushforward (projectiveLine k) e).obj
      (structureModule (projectiveLine k))) = if e = 1 ∨ e = -1 then 1 else 0 := by
  rcases lt_or_ge e (-1) with he | he
  · have := subsingleton_pointPushforward_of_lt_neg (projectiveLine k) 1
      (structureModule (projectiveLine k)) he
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton.trans (if_neg (by omega)).symm⟩
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = m - 1 := ⟨(1 + e).toNat, by omega⟩
    let f := pointPushforwardEquiv (projectiveLine k) 1 (structureModule (projectiveLine k))
      (e := m - 1) (m := m) (by push_cast; ring)
    obtain ⟨h₁, h₂⟩ := finrank_ext_projectiveLine_eq_ite k m
    exact ⟨.of_injective f.toLinearMap f.injective,
      f.finrank_eq.trans (h₂.trans (if_congr (by omega) rfl rfl))⟩

/-- **The total cohomology of the functions of the projective line has dimension two.** -/
theorem finrank_totalPointPushforward_projectiveLine :
    Module.finrank k ((totalPointPushforward (projectiveLine k)).obj
      (structureModule (projectiveLine k))) = 2 := by
  have h (e : ℤ) := finrank_pointPushforward_projectiveLine k e
  rw [finrank_totalPointPushforward _ _ {1, -1} (fun e he => ?_) fun e _ => (h e).1,
    Finset.sum_pair (by norm_num), (h 1).2, (h (-1)).2, if_pos (.inl rfl), if_pos (.inr rfl)]
  have := (h e).1
  exact Module.finrank_zero_iff.1 ((h e).2.trans (if_neg (by simpa using he)))

end SatakeTheory

end
