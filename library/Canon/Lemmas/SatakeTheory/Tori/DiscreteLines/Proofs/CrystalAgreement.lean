import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalConnection
import Canon.Lemmas.LanglandsTheory.CurveLine.PointArrows
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ValueEdges

/-!
# Agreement of morphisms of crystals at points in reductions

Two morphisms of crystals agree at an algebra with a point in its reduction if they have the same
value there.  Agreement passes along arrows of such points.  For morphisms from a connective crystal
to the structure crystal it is seen at the ends of arrows which are jointly injective on algebras.
So it is local, and at a Noetherian domain it is seen at one rational point: the infinitesimal
neighbourhoods of that point receive arrows from it.

## Main definitions and results

* `SatakeTheory.Tori.AgreeAt`: agreement at a point, with `SatakeTheory.Tori.AgreeAt.of_hom`;
* `SatakeTheory.Tori.agreeAt_of_injective`: agreement is seen at the ends of injective arrows;
* `SatakeTheory.Tori.agreeAt_of_localisations`: agreement is local;
* `SatakeTheory.Tori.agreeAt_of_rational`: agreement is seen at a rational point.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open CommDGAlgCat LanglandsSpectral LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {z w : CrystalPoint X}

/-- Two morphisms of crystals have the same value at a point. -/
def AgreeAt (z : CrystalPoint X) {M N : qcohHo.obj (op X.deRham)} (f g : M ⟶ N) : Prop :=
  (valueFunctor (algebra_dgPoint z)).map f = (valueFunctor (algebra_dgPoint z)).map g

/-- Agreement passes along arrows. -/
theorem AgreeAt.of_hom {M N : qcohHo.obj (op X.deRham)} {f g : M ⟶ N} (h : AgreeAt z f g)
    (φ : z ⟶ w) : AgreeAt w f g :=
  valueFunctor_map_eq_of_edge (algebra_dgPoint z) (algebra_dgPoint w)
    ((nerve.edgeMk φ).map (toDgPoints X)) (algebra_edgeMk φ) h

/-- **Agreement is seen at the ends of arrows** which are jointly injective on algebras. -/
theorem agreeAt_of_injective {I : Type*} {w : I → CrystalPoint X} (φ : ∀ i, z ⟶ w i)
    (hφ : ∀ a b : z.alg, (∀ i, (φ i).alg.hom a = (φ i).alg.hom b) → a = b)
    {N : qcohHo.obj (op X.deRham)} (hN : connectiveHo X.deRham N) {f g : N ⟶ unitSheaf X.deRham}
    (h : ∀ i, AgreeAt (w i) f g) : AgreeAt z f g := by
  refine valueFunctor_map_eq_of_edges (algebra_dgPoint z) (fun i => algebra_dgPoint (w i))
    (fun i => resolutionMap ((degreeZeroAlgebras k).map (φ i).alg))
    (fun i => (nerve.edgeMk (φ i)).map (toDgPoints X)) (fun i => algebra_edgeMk (φ i))
    (fun c d hcd => ?_) (fun n hn => homologyVanishes_unit_resolvedObj z.alg hn) hN h
  refine (resolvedZeroHomologyEquiv z.alg).injective (hφ _ _ fun i => ?_)
  rw [← resolvedZeroHomologyEquiv_natural, ← resolvedZeroHomologyEquiv_natural, hcd]

variable {N : qcohHo.obj (op X.deRham)} (hN : connectiveHo X.deRham N)
  {f g : N ⟶ unitSheaf X.deRham}

include hN

/-- **Agreement is local.** -/
theorem agreeAt_of_localisations
    (h : ∀ p : PrimeSpectrum z.alg, ∃ (r : z.alg) (w : CrystalPoint X) (φ : z ⟶ w),
      r ∉ p.asIdeal ∧ (letI := φ.alg.hom.toRingHom.toAlgebra; IsLocalization.Away r w.alg) ∧
        AgreeAt w f g) : AgreeAt z f g := by
  choose r w φ hr hloc hw using h
  refine agreeAt_of_injective φ (fun a b hab => ?_) hN hw
  by_contra hne
  have hJ : LinearMap.ker (LinearMap.toSpanSingleton z.alg z.alg (a - b)) ≠ ⊤ := fun h =>
    hne (sub_eq_zero.1 (by simpa using h.ge (Submodule.mem_top (x := (1 : z.alg)))))
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hJ
  let q : PrimeSpectrum z.alg := ⟨p, hp.isPrime⟩
  let := (φ q).alg.hom.toRingHom.toAlgebra
  have := hloc q
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (r q)) (w q).alg).1
    (hab q)
  refine hr q (hp.isPrime.mem_of_pow_mem n (hle ?_))
  rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_sub]
  exact sub_eq_zero.2 hn

/-- **Agreement at a Noetherian domain is seen at a rational point.** -/
theorem agreeAt_of_rational (φ : z ⟶ w) [IsNoetherianRing z.alg] [IsDomain z.alg]
    (hw : Function.Bijective (algebraMap k w.alg)) (h : AgreeAt w f g) : AgreeAt z f g := by
  let m : Ideal z.alg := RingHom.ker φ.alg.hom
  have : Nontrivial w.alg := hw.1.nontrivial
  let π : ∀ n : ℕ, z.alg ⟶ CommAlgCat.of k (z.alg ⧸ m ^ n) := fun n =>
    CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (m ^ n))
  let ι : ∀ n : ℕ, w.alg ⟶ CommAlgCat.of k (z.alg ⧸ m ^ n) := fun n => CommAlgCat.ofHom
    ((Algebra.ofId k (z.alg ⧸ m ^ n)).comp (AlgEquiv.ofBijective (Algebra.ofId k w.alg) hw).symm)
  have hπ : ∀ n a, IsNilpotent ((φ.alg ≫ ι n).hom a - (π n).hom a) := fun n a => by
    obtain ⟨c, hc⟩ := hw.2 (φ.alg.hom a)
    have hm : algebraMap k z.alg c - a ∈ m := by
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, hc, sub_self]
    have hι : (φ.alg ≫ ι n).hom a = (π n).hom (algebraMap k z.alg c) :=
      (congrArg (ι n).hom hc.symm).trans
        (((ι n).hom.commutes c).trans ((π n).hom.commutes c).symm)
    exact ⟨n, by
      rw [hι, ← map_sub, ← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow hm n)⟩
  choose j hj _ using fun n => exists_parallel (z := z) (π n) (φ.alg ≫ ι n) (hπ n)
  choose χ _ _ using fun n => exists_factor φ (j n) (ι n) (hj n).symm
  refine agreeAt_of_injective (fun n : ℕ => z.toPushforward (π n)) (fun a b hab => ?_) hN
    fun n => h.of_hom (χ n)
  have hm : a - b ∈ ⨅ n, m ^ n := Ideal.mem_iInf.2 fun n =>
    Ideal.Quotient.eq.1 (hab n)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain m (RingHom.ker_ne_top _)] at hm
  exact sub_eq_zero.1 hm

end SatakeTheory.Tori

end
