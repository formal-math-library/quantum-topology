import Canon.LanglandsStatement.CompactSupportDeRham
import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineExtension
import Canon.Lemmas.ClassicalLanglands.SixOperations.AffineLineExt
import Canon.Lemmas.LanglandsStatement.DimensionPart

/-!
# Cohomology of the pushforward to the point in pure dimension

For `X` smooth of pure dimension `d` the cohomology `H^e(X, M)` of the pushforward to the point is
`Ext^{d+e}(O_X, M)`, so it vanishes for `e < -d`. For the functions of the affine line it is the
ground field in degree `-1` and zero in all other degrees.

## Main results

* `SatakeTheory.pointPushforwardEquiv`: the comparison.
* `SatakeTheory.subsingleton_pointPushforward_of_lt_neg`: nothing lies below minus the dimension.
* `SatakeTheory.finrank_pointPushforward_affineLine`: the affine line.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

section General

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] [Smooth X.hom] in
/-- The parts of another dimension have no extensions. -/
theorem subsingleton_intExt_of_ne {n : ℕ} (h : n ≠ d) (i : ℤ) :
    Subsingleton (IntExt (structureModuleOfDim X n) M i) :=
  subsingleton_of_forall_eq 0 fun φ => funext fun m =>
    (Ext.mk₀_id_comp (φ m)).symm.trans (by
      rw [(Limits.IsZero.iff_id_eq_zero _).1
        (isZero_sectionsSupportedIn (structureModule X) (dimensionLocus_eq_bot X d h)),
        Ext.mk₀_zero, Ext.zero_comp]
      rfl)

/-- In pure dimension `d` the cohomology of the pushforward to the point in degree `e` is
`Ext^{d+e}(O_X, M)`. -/
def pointPushforwardEquiv {e : ℤ} {m : ℕ} (hm : (m : ℤ) = d + e) :
    (pointPushforward X e).obj M ≃ₗ[k] Ext (structureModule X) M m :=
  have := isIso_sectionsSupportedInι (structureModule X) (dimensionLocus_eq_top X d)
  let ι := sectionsSupportedInι (structureModule X) (dimensionLocus X d)
  let f : (∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) →ₗ[k]
      Ext (structureModule X) M m :=
    (Ext.mk₀ (inv ι)).precompOfLinear k M (zero_add m) ∘ₗ
      LinearMap.proj (⟨m, hm⟩ : { l : ℕ // (l : ℤ) = (d : ℤ) + e }) ∘ₗ LinearMap.proj d
  LinearEquiv.ofBijective f (by
    have hf : ∀ a, f a = (Ext.mk₀ (inv ι)).comp (a d ⟨m, hm⟩) (zero_add m) := fun _ => rfl
    refine ⟨fun a b h => funext fun n => ?_, fun x => ?_⟩
    · by_cases hn : n = d
      · subst hn
        refine funext fun ⟨m', hm'⟩ => ?_
        obtain rfl : m' = m := by omega
        have h2 := congrArg (fun y => (Ext.mk₀ ι).comp y (zero_add m')) h
        simpa [hf, ← Ext.comp_assoc_of_second_deg_zero] using h2
      · exact (subsingleton_intExt_of_ne X d M hn _).elim _ _
    · refine ⟨Pi.single d fun m' => cast (congrArg (Ext _ M) (show m = m'.1 by have := m'.2; omega))
        ((Ext.mk₀ ι).comp x (zero_add m)), ?_⟩
      simp [hf])

/-- Nothing lies below minus the dimension. -/
theorem subsingleton_pointPushforward_of_lt_neg {e : ℤ} (he : e < -d) :
    Subsingleton ((pointPushforward X e).obj M) := by
  refine ⟨fun a b => funext fun n => ?_⟩
  by_cases hn : n = d
  · exact funext fun m => absurd m.2 (by omega)
  · exact (subsingleton_intExt_of_ne X d M hn _).elim _ _

end General

section AffineLine

variable (k : Type u) [Field k]

/-- The affine line is smooth of relative dimension one. -/
instance smoothOfRelativeDimension_affineLineOver :
    SmoothOfRelativeDimension 1 (affineLineOver k).hom := by
  change SmoothOfRelativeDimension 1 (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
  simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin 1)

instance smooth_affineLine : Smooth (affineLineOver k).hom :=
  smooth_affineLineOver k

variable [CharZero k]

/-- The functions of the affine line have the ground field as cohomology in degree `-1`. -/
theorem finrank_pointPushforward_affineLine :
    Module.finrank k ((pointPushforward (affineLineOver k) (-1)).obj
      (structureModule (affineLineOver k))) = 1 := by
  let e : k ≃ₗ[k] (structureModule (affineLineOver k) ⟶ structureModule (affineLineOver k)) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 _))
      (SixOperations.AffineLineExt.bijective_smul_id k)
  have h := (pointPushforwardEquiv (affineLineOver k) 1 (structureModule (affineLineOver k))
    (e := -1) (m := 0) (by norm_num)).trans ((Ext.linearEquiv₀ (R := k)).trans e.symm)
  exact h.finrank_eq.trans (Module.finrank_self k)

/-- They have none in other degrees. -/
theorem subsingleton_pointPushforward_affineLine {e : ℤ} (he : e ≠ -1) :
    Subsingleton ((pointPushforward (affineLineOver k) e).obj
      (structureModule (affineLineOver k))) := by
  rcases lt_or_gt_of_ne he with h | h
  · exact subsingleton_pointPushforward_of_lt_neg _ 1 _ (by simpa using h)
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, e = m := ⟨e.toNat, by omega⟩
    have := SixOperations.AffineLineExt.subsingleton_ext k m
    exact (pointPushforwardEquiv (affineLineOver k) 1 (structureModule (affineLineOver k))
      (e := m) (m := m + 1) (by push_cast; ring)).toEquiv.subsingleton

end AffineLine

end SatakeTheory

end
