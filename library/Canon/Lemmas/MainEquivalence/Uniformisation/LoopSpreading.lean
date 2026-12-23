import Canon.Lemmas.InvariantTheory.Restriction.Image
import Canon.Lemmas.LanglandsTheory.LoopPosition.Spreading
import Canon.Lemmas.LanglandsSatake.Graph.JetFibre
import Canon.Lemmas.MainEquivalence.Slice.LoopTranslations
import Canon.Lemmas.SatakeTheory.Unique.Values.JetArcs

/-!
# Loops over algebras of finite type

Up to arcs, a loop `a t^l` over a field, with an arc `a`, is defined over an algebra of finite type;
and a loop over such an algebra is an arc if its values at the closed points are.

## Main results

* `SatakeTheory.MainEquivalence.exists_arc_of_fg`: loops in the orbit of a translation.
* `SatakeTheory.MainEquivalence.mem_range_toLoopGroup_of_forall`: arcs at closed points.
-/

noncomputable section

universe u

open AlgebraicGeometry HopfAlgebra LanglandsTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **Arcs at closed points**: a loop over a reduced algebra of finite type is an arc if its values
at the points over the ground field are. -/
theorem mem_range_toLoopGroup_of_forall {R : Type u} [CommRing R] [IsReduced R] [Algebra k R]
    [Algebra.FiniteType k R] {g : LoopGroup k H R}
    (h : ∀ v : R →ₐ[k] k, LoopGroup.map k H v g ∈ (ArcGroup.toLoopGroup k H k).range) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  refine exists_toLoopGroup_eq fun f => ?_
  refine ⟨PowerSeries.mk fun n => (g.toAlgHom f).coeff (n : ℤ), HahnSeries.ext (funext fun n =>
    (PowerSeries.coeff_coe _ _).trans ?_)⟩
  split_ifs with hn
  · refine (MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun v => ?_).symm
    obtain ⟨c, hc⟩ := h v
    have h₁ := congrArg (fun x => (x.toAlgHom f).coeff n) hc
    exact h₁.symm.trans ((PowerSeries.coeff_coe _ _).trans (if_pos hn))
  · lift n to ℕ using not_lt.1 hn
    simp

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **Loops in the orbit of a translation** are defined over algebras of finite type, up to arcs. -/
theorem exists_arc_of_fg [Algebra.FiniteType k H] [Algebra.Smooth k H] (P : BorelTorus k H Λ)
    (l : Λ →+ ℤ) {K : Type u} [Field K] [Algebra k K] (a : ArcGroup k H K) :
    ∃ (R : Subalgebra k K) (a' : ArcGroup k H R), R.FG ∧
      (ArcGroup.toLoopGroup k H K a * loopTranslation P l K)⁻¹ *
        LoopGroup.map k H R.val (ArcGroup.toLoopGroup k H R a' * loopTranslation P l R) ∈
          (ArcGroup.toLoopGroup k H K).range := by
  obtain ⟨N, -, h⟩ := exists_conj_bound P l
  let φ := ArcGroup.jetPoint a N
  have hφ : ArcGroup.jetPoint a N = ArcGroup.jetPoint (OneLabel.jetArc φ) N :=
    (LanglandsSatake.jetPoint_eq_iff _ _ N).2 fun f n hn => by
      rw [OneLabel.coeff_jetArc φ f hn, ArcGroup.jetPoint_coordinate a hn]
  obtain ⟨d, hd⟩ := h K (a⁻¹ * OneLabel.jetArc φ) fun f => by
    refine PowerSeries.X_pow_dvd_iff.2 fun n hn => ?_
    have h₁ := (LanglandsSatake.jetPoint_eq_iff_congr _ _ N).1 hφ f n (by exact_mod_cast hn)
    refine (HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) _ n).symm.trans (Eq.trans ?_ h₁)
    rw [map_sub]
    rfl
  refine ⟨φ.range, OneLabel.jetArc φ.rangeRestrict, ?_, d, hd.trans ?_⟩
  · have := JetAlgebra.finiteType (k := k) (H := H) (m := N)
    rw [← Algebra.map_top]
    exact (Algebra.FiniteType.out (R := k)).map φ
  · have h₁ : ArcGroup.map k H φ.range.val (OneLabel.jetArc φ.rangeRestrict) = OneLabel.jetArc φ :=
      OneLabel.map_jetArc φ.rangeRestrict φ.range.val
    rw [map_mul (LoopGroup.map k H _), ← MainEquivalence.toLoopGroup_arcMap,
      MainEquivalence.map_loopTranslation, h₁, map_mul, map_inv, mul_inv_rev]
    simp only [mul_assoc]

end SatakeTheory.MainEquivalence

end
