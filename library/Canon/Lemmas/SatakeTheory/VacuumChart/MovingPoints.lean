import Canon.Lemmas.ClassicalLanglands.Picard.Functor.MovingPoints
import Canon.Lemmas.SatakeTheory.VacuumChart.PicardChart

/-!
# Families of torsors of a split torus given by moving points

Every torsor of a split torus on a curve lies in a family over a smooth domain, with coordinates and
onto Kodaira–Spencer map, whose line bundles are fixed ones with sums of different moving points.

## Main result

* `SatakeTheory.CoarseFunctor.exists_isSubmersive_points`: the family.
-/

noncomputable section

open ClassicalLanglands.BunG DerivedGeometry
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.Picard.TwoChartCurve

universe u

namespace SatakeTheory.CoarseFunctor

variable {k Λ : Type u} [Field k] [IsAlgClosed k] [AddCommGroup Λ] [Module.Finite ℤ Λ]

/-- **Every torsor of a split torus lies in a family with onto Kodaira–Spencer map that is given by
moving points.** -/
theorem exists_isSubmersive_points (C : TwoChartCurve k) {r : ℕ} (b : Module.Basis (Fin r) ℤ Λ)
    (U₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (m : ℕ)
      (c : CoordinateSystem k B (Fin m)) (z : B →ₐ[k] k)
      (U : TwoChartTorsor (AddMonoidAlgebra k Λ) C B)
      (U₁ : TwoChartTorsor (AddMonoidAlgebra k Λ) C k)
      (x : Fin r × Fin (Bundle.trivial C k).h1 → C.A →ₐ[k] B),
      Algebra.Smooth k B ∧ RingHom.ker z = Ideal.span (Set.range c.coord) ∧
      Nonempty (TwoChartTorsor.Hom z U U₀) ∧ IsSubmersive U ∧
      (∀ p q, p ≠ q → Ideal.span (Set.range fun a ↦ x p a - x q a) = ⊤) ∧
      ∀ i, BundleClass.mk (characterBundle U (b i)) =
        .baseChange B (.mk (characterBundle U₁ (b i))) *
          ∏ j, .ofPoint C (.inl ((x (i, j)).comp C.i₁)) := by
  obtain ⟨x₀, hx₀, hinj⟩ := exists_isGeneral_injective C r
  obtain ⟨A, _, _, z₀, a, hA, ha, hz₀⟩ :=
    exists_isClassifying fun i ↦ BundleClass.mk (characterBundle U₀ (b i))
  obtain ⟨T, _, _, f, z₁, ξ, x, hf, rfl, hx, hfa⟩ :=
    exists_etale_forall_eq_prod_ofPoint hx₀ z₀ a
  have hd (p : (Fin r × ULift.{u} (Fin (Bundle.trivial C k).h1)) × _) :
      ∃ d, p.1 ≠ p.2 → z₁ (x p.1.1 p.1.2 d - x p.2.1 p.2.2 d) ≠ 0 := by
    by_contra! h
    exact (h 0).1 (hinj (AlgHom.ext fun d ↦ by
      simpa only [map_sub, sub_eq_zero, ← hx, AlgHom.comp_apply] using (h d).2))
  choose d hd using hd
  have ht : z₁ (∏ p with p.1 ≠ p.2, (x p.1.1 p.1.2 (d p) - x p.2.1 p.2.2 (d p))) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun p hp ↦ hd p (Finset.mem_filter.1 hp).2
  have hf := ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hf).2
  have : Algebra.Smooth k A := ⟨ha.formallySmooth, Algebra.FinitePresentation.of_finiteType.1 hA⟩
  have : Algebra.Smooth k T := RingHom.smooth_algebraMap.1
    (f.comp_algebraMap ▸ (RingHom.smooth_algebraMap.2 this).comp hf)
  obtain ⟨B, _, _, _, m, c, g, z, hB, hg, hgt, rfl, hc⟩ := exists_coordinateSystem_near z₁ ht
  have hg : g.toRingHom.Smooth := by
    let := g.toRingHom.toAlgebra
    obtain ⟨r, _⟩ := hg
    exact (.of_isLocalization_Away r : Algebra.Smooth T B)
  have := LanglandsSatake.isDomain_tensorProduct (k := k) B C.A₀
  have := LanglandsSatake.isDomain_tensorProduct (k := k) B C.A₁
  have := LanglandsSatake.isDomain_tensorProduct (k := k) B C.A
  have := LanglandsSatake.isDomain_tensorProduct (k := k) k C.A₀
  have := LanglandsSatake.isDomain_tensorProduct (k := k) k C.A₁
  have := LanglandsSatake.isDomain_tensorProduct (k := k) k C.A
  choose L hL using fun i ↦ BundleClass.mk_surjective (BundleClass.pullback (g.comp f) (a i))
  choose L₁ hL₁ using fun i ↦ BundleClass.mk_surjective (ξ i)
  obtain ⟨U, hU⟩ := exists_characterBundle_iso b L
  obtain ⟨U₁, hU₁⟩ := exists_characterBundle_iso b L₁
  replace hU i := (BundleClass.mk_eq_mk_iff.2 (hU i)).trans (hL i)
  replace hU₁ i := (BundleClass.mk_eq_mk_iff.2 (hU₁ i)).trans (hL₁ i)
  refine ⟨B, inferInstance, inferInstance, inferInstance, m, c, z, U, U₁,
    fun p ↦ g.comp (x p.1 ⟨p.2⟩), hB, hc, (nonempty_hom_iff b).2 fun i ↦ ?_, ?_, fun p q hpq ↦ ?_,
    fun i ↦ ?_⟩
  · rw [hU, BundleClass.pullback_pullback, ← hz₀]
    rfl
  · exact isSubmersive_of_isClassifying b ha (f := g.comp f) (hf.comp hg).formallySmooth
      fun i ↦ (hU i).symm
  · let q := ((p.1, ULift.up p.2), (q.1, ULift.up q.2))
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨d q, (map_sub g _ _).symm⟩) ?_
    rw [map_prod, IsUnit.prod_iff] at hgt
    exact hgt q (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h ↦
      hpq (Prod.ext (congrArg (·.1) h) (congrArg (·.2.down) h))⟩)
  · rw [hU, hU₁, ← BundleClass.pullback_pullback, hfa, map_mul, map_prod,
      BundleClass.pullback_constant]
    simp_rw [BundleClass.pullback_ofPoint]
    exact congrArg _ (Fintype.prod_equiv Equiv.ulift _ _ fun _ ↦ rfl)

end SatakeTheory.CoarseFunctor
