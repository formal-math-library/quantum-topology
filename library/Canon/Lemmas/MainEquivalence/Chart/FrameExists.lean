import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Coordinates
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.CurveCharts
import Canon.Lemmas.MainEquivalence.Chart.TorusFrame

/-!
# Torus bundles on a curve have frames

A torus bundle on a curve has sections over two affine open subsets that cover the curve.  These
contain the charts given by a rational function with poles off the first one and zeros off the
second one.

## Main results

* `ClassicalLanglands.Picard.exists_twoChartCover_le`: two charts inside a given cover.
* `LanglandsStatement.nonempty_torusFrame`: every torus bundle has a frame.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.SplitTorus AlgebraicSet CurveField HopfAlgebra
open ClassicalLanglands ClassicalLanglands.CurveBridge

namespace ClassicalLanglands.Picard

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [IsSmoothProjectiveCurve f]

/-- **Two charts inside a given cover** of a curve by two open subsets. -/
theorem exists_twoChartCover_le {U V : X.Opens} [Nonempty U] [Nonempty V] (h : U ⊔ V = ⊤) :
    ∃ C : TwoChartCover f, C.U₀ ≤ U ∧ C.U₁ ≤ V := by
  classical
  have := CurveBridge.isIntegral f
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨a₀, ha₀⟩ := exists_isClosed_singleton f
  let a : closedPoints X := ⟨a₀, ha₀⟩
  have hfin (W : X.Opens) [Nonempty W] : {x : closedPoints X | x.1 ∉ W}.Finite := by
    refine Set.Finite.subset ((finite_compl_of_nonempty f W ?_).preimage
      Subtype.val_injective.injOn) fun x hx => ⟨trivial, hx⟩
    exact ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩
  obtain ⟨t, ht0, ht⟩ := CurveBridge.exists_ord_eq f
    (insert a ((hfin U).toFinset ∪ (hfin V).toFinset)) fun x => if x.1 ∈ U then 1 else -1
  have htU {x : closedPoints X} (hx : x.1 ∉ U) : ord (toPlace f x) t = -1 :=
    (ht x (Finset.mem_insert_of_mem (Finset.mem_union_left _ ((hfin U).mem_toFinset.2 hx)))).trans
      (if_neg hx)
  have htV {x : closedPoints X} (hx : x.1 ∉ V) : ord (toPlace f x) t = 1 :=
    (ht x (Finset.mem_insert_of_mem (Finset.mem_union_right _ ((hfin V).mem_toFinset.2 hx)))).trans
      (if_pos ((h.ge (Opens.mem_top x.1) : x.1 ∈ U ⊔ V).resolve_right hx))
  have htr : Transcendental k t := fun h => by
    obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible k
      (minpoly.irreducible h.isIntegral))
    have := ht a (Finset.mem_insert_self a _)
    rw [← hc, CurveField.ord_algebraMap] at this
    split_ifs at this
    all_goals omega
  obtain ⟨C, hC₀, hC₁⟩ := exists_twoChartCover_regular_iff f htr
  have hle {C' W : X.Opens} [Nonempty W] (h : ∀ x : closedPoints X, x.1 ∈ C' → x.1 ∈ W) :
      C' ≤ W := fun x hx => by
    rcases eq_genericPoint_or_isClosed f x with rfl | hcl
    · exact ((genericPoint_spec X).mem_open_set_iff W.2).2
        (by simpa using ‹Nonempty W›.elim fun w => ⟨w.1, w.2⟩)
    · exact h ⟨x, hcl⟩ hx
  refine ⟨C, hle fun x hx => by_contra fun hxU => ?_, hle fun x hx => by_contra fun hxV => ?_⟩
  · have := (mem_ring_iff _ ht0).1 ((hC₀ x).1 hx)
    rw [htU hxU] at this
    omega
  · have := (mem_ring_iff _ (inv_ne_zero ht0)).1 ((hC₁ x).1 hx)
    rw [ord_inv, htV hxV] at this
    omega

end ClassicalLanglands.Picard

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Every torus bundle has a frame.** -/
theorem nonempty_torusFrame (F : SchemeTorsor P.torusGroup X) : Nonempty (TorusFrame F) := by
  have := CurveBridge.isIntegral X.hom
  let _ : RightActObj (scheme k Λ) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨V₀, V₁, h₀, h₁, s₀, s₁, hs₀, hs₁, hcov, -, hne⟩ :=
    exists_twoCharts (C := X) (M := Λ) (π := F.proj) F.isPullback
  have : Nonempty V₀ := hne.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty V₁ := hne.map fun x => ⟨x.1, x.2.2⟩
  obtain ⟨C, hC₀, hC₁⟩ := Picard.exists_twoChartCover_le X.hom hcov
  have e₀ : (chartRes hC₀ ≫ s₀) ≫ F.proj = C.ι₀ := by
    rw [Category.assoc, hs₀]
    exact chartRes_chartι h₀ C.isAffineOpen₀ hC₀
  have e₁ : (chartRes hC₁ ≫ s₁) ≫ F.proj = C.ι₁ := by
    rw [Category.assoc, hs₁]
    exact chartRes_chartι h₁ C.isAffineOpen₁ hC₁
  obtain ⟨τ, hτ, -⟩ := F.existsUnique_translation
    (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ chartRes hC₀ ≫ s₀)
    (algHomEquivSpec C.toTwoChartCurve.i₁ ≫ chartRes hC₁ ≫ s₁)
    ((Category.assoc _ _ _).trans ((congrArg (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ ·) e₀).trans
      (C.isPullback_ι.w.trans ((congrArg (algHomEquivSpec C.toTwoChartCurve.i₁ ≫ ·) e₁).symm.trans
        (Category.assoc _ _ _).symm))))
  exact ⟨{
    cover := C
    sect₀ := chartRes hC₀ ≫ s₀
    sect₁ := chartRes hC₁ ≫ s₁
    point := (AddMonoidAlgebra.lift k C.toTwoChartCurve.A Λ).symm (algHomEquivSpec.symm τ)
    sect₀_proj := e₀
    sect₁_proj := e₁
    transition := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hτ.symm }⟩

end LanglandsStatement

end
