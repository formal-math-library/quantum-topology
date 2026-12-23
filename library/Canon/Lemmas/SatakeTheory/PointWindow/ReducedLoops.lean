import Canon.Lemmas.LanglandsTheory.ChartDetect.PointEqualizer
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.SatakeTheory.PointWindow.LoopWindows
import Canon.Lemmas.Unicity.Density

/-!
# Loops over reduced algebras from their values

Over a reduced algebra of finite type Laurent series are determined by their values at the rational
points, and loops at these points whose matrices are the values of invertible matrices of Laurent
series are the values of one loop.  Its level and its window are seen at the rational points.

## Main results

* `SatakeTheory.OneLabel.exists_loop_of_values`
* `SatakeTheory.OneLabel.eq_windowPoint_of_forall`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement HopfAlgebra
open LaurentSeries (mapCoeffAlgHom coeff_mapCoeffAlgHom)
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {k : Type u} [Field k] [IsAlgClosed k] {R : Type u} [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R]

theorem isUnit_of_forall_algHom_ne_zero {r : R} (h : ∀ ψ : R →ₐ[k] k, ψ r ≠ 0) : IsUnit r := by
  by_contra hr
  obtain ⟨m, _, hm⟩ := exists_max_ideal_of_mem_nonunits hr
  obtain ⟨ψ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := k) m
  exact h ψ hm

variable [IsReduced R]

theorem eq_of_forall_algHom {r s : R} (h : ∀ ψ : R →ₐ[k] k, ψ r = ψ s) : r = s := by
  by_contra hne
  obtain ⟨ψ, hψ⟩ := Unicity.exists_algHom_apply_ne_zero (k := k) (sub_ne_zero.2 hne)
  exact hψ ((map_sub ψ r s).trans (sub_eq_zero.2 (h ψ)))

/-- **Laurent series with the same values are equal.** -/
theorem laurentSeries_ext {x y : R⸨X⸩}
    (h : ∀ ψ : R →ₐ[k] k, mapCoeffAlgHom ψ x = mapCoeffAlgHom ψ y) : x = y :=
  HahnSeries.ext (funext fun n => eq_of_forall_algHom fun ψ =>
    congrArg (fun z => HahnSeries.coeff z n) (h ψ))

/-- A Laurent series whose values are constant multiples of one series is invertible. -/
theorem isUnit_of_forall_eq_C_mul {x : R⸨X⸩} {d : k⸨X⸩} (hd : d ≠ 0)
    (h : ∀ ψ : R →ₐ[k] k, ∃ c : k, c ≠ 0 ∧ mapCoeffAlgHom ψ x = HahnSeries.C c * d) :
    IsUnit x := by
  let z := x * mapCoeffAlgHom (Algebra.ofId k R) d⁻¹
  have hz (ψ : R →ₐ[k] k) : ∃ c : k, c ≠ 0 ∧ mapCoeffAlgHom ψ z = HahnSeries.C c := by
    obtain ⟨c, hc, e⟩ := h ψ
    refine ⟨c, hc, ?_⟩
    have e' : mapCoeffAlgHom ψ (mapCoeffAlgHom (Algebra.ofId k R) d⁻¹) = d⁻¹ :=
      HahnSeries.ext (funext fun n => ψ.commutes _)
    rw [map_mul, e, e', mul_assoc, mul_inv_cancel₀ hd, mul_one]
  have hzC : z = HahnSeries.C (z.coeff 0) := laurentSeries_ext fun ψ => by
    obtain ⟨c, -, e⟩ := hz ψ
    have hc : ψ (z.coeff 0) = c := by
      rw [← coeff_mapCoeffAlgHom, e, HahnSeries.C_apply, HahnSeries.coeff_single_same]
    rw [e, ← hc]
    refine HahnSeries.ext (funext fun n => ?_)
    simp only [coeff_mapCoeffAlgHom, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hu : IsUnit z := hzC ▸ (isUnit_of_forall_algHom_ne_zero fun ψ => by
    obtain ⟨c, hc, e⟩ := hz ψ
    rwa [← coeff_mapCoeffAlgHom, e, HahnSeries.C_apply, HahnSeries.coeff_single_same]).map
      (HahnSeries.C : R →+* R⸨X⸩)
  exact isUnit_of_mul_isUnit_left hu

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

/-- **Loops from their values.** -/
theorem exists_loop_of_values {y : (R →ₐ[k] k) → LoopGroup k H k}
    {M : ∀ j, Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) R⸨X⸩}
    (hM : ∀ ψ j, (M j).map (mapCoeffAlgHom ψ) = ρ.matrix (y ψ) j) (hu : ∀ j, IsUnit (M j).det) :
    ∃ g : LoopGroup k H R, ∀ ψ, pointsMap k H (mapCoeffAlgHom ψ) g = y ψ := by
  have hM' (ψ j) : (M j)⁻¹.map (mapCoeffAlgHom ψ) = ρ.matrix (y ψ)⁻¹ j := by
    have h : (M j)⁻¹.map (mapCoeffAlgHom ψ) * ρ.matrix (y ψ) j = 1 := by
      rw [← hM, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (hu j),
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← mul_one ((M j)⁻¹.map _), ← matrix_mul_inv ρ (y ψ) j, ← mul_assoc, h, one_mul]
  let Φ : R⸨X⸩ →ₐ[k] ((R →ₐ[k] k) → k⸨X⸩) := AlgHom.pi fun ψ => mapCoeffAlgHom ψ
  have hΦ : Function.Injective Φ := fun _ _ h => laurentSeries_ext fun ψ => congrFun h ψ
  let y' : H →ₐ[k] ((R →ₐ[k] k) → k⸨X⸩) := AlgHom.pi fun ψ => (y ψ).val.ofConv
  have hle : ∀ x : H, y' x ∈ Φ.range := by
    suffices (⊤ : Subalgebra k H) ≤ Φ.range.comap y' from fun x => this Algebra.mem_top
    rw [← ρ.generates, Algebra.adjoin_le_iff]
    simp only [Set.iUnion_subset_iff]
    rintro j a b x (rfl | rfl)
    · exact ⟨M j a b, funext fun ψ => congrFun (congrFun (hM ψ j) a) b⟩
    · refine ⟨(M j)⁻¹ a b, funext fun ψ => (congrFun (congrFun (hM' ψ j) a) b).trans ?_⟩
      have e : y ψ = pointsMap k H (y ψ).val.ofConv (universalPoint k H) :=
        Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))
      have h : (y ψ)⁻¹ = pointsMap k H (y ψ).val.ofConv (universalPoint k H)⁻¹ := by
        rw [map_inv, ← e]
      rw [h]
      rfl
  let e := AlgEquiv.ofInjective Φ hΦ
  refine ⟨Points.ofAlgHom k H (e.symm.toAlgHom.comp (y'.codRestrict _ hle)), fun ψ =>
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))⟩
  exact congrFun (congrArg Subtype.val (e.apply_symm_apply (y'.codRestrict _ hle x))) ψ

variable {g : LoopGroup k H R}

/-- The level is seen at the rational points. -/
theorem hasLevel_of_forall
    (h : ∀ ψ : R →ₐ[k] k, HasLevel ρ N (pointsMap k H (mapCoeffAlgHom ψ) g)) : HasLevel ρ N g := by
  refine ⟨fun j a b i hi => eq_of_forall_algHom (k := k) fun ψ => ?_,
    fun j a b i hi => eq_of_forall_algHom (k := k) fun ψ => ?_⟩
  · rw [map_zero]
    exact (h ψ).1 j a b i hi
  · rw [map_zero]
    have := (h ψ).2 j a b i hi
    rwa [← map_inv] at this

attribute [local instance] MatrixRealisation.isProper_latticeAmbient

/-- **The window is seen at the rational points.** -/
theorem eq_windowPoint_of_forall (hg : HasLevel ρ N g)
    {x : (Spec (.of R)) ⟶ (ρ.latticeAmbient N k).left}
    (hx : x ≫ (ρ.latticeAmbient N k).hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (h : ∀ ψ : R →ₐ[k] k, Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ x = windowPoint (hg.map ψ)) :
    x = windowPoint hg := by
  let p : testScheme (CommAlgCat.of k R) ⟶ ρ.latticeAmbient N k := Over.homMk x hx
  let q : testScheme (CommAlgCat.of k R) ⟶ ρ.latticeAmbient N k :=
    Over.homMk (windowPoint hg) (windowPoint_hom hg)
  obtain ⟨J, hJ⟩ := LanglandsTheory.exists_ideal_testHom_comp_eq_iff p q
  have hJ0 : J ≤ RingHom.ker (𝟙 (CommAlgCat.of k R) : _ ⟶ _).hom := fun r hr =>
    eq_of_forall_algHom (k := k) (R := R) fun ψ => by
      rw [map_zero]
      refine (hJ (.of k k) (CommAlgCat.ofHom ψ)).1 (Over.OverMorphism.ext ?_) hr
      exact (h ψ).trans (map_windowPoint hg ψ).symm
  have := (hJ _ _).2 hJ0
  rw [PuncturedDiscData.testHom_id, Category.id_comp, Category.id_comp] at this
  exact congrArg Over.Hom.left this

end SatakeTheory.OneLabel

end
