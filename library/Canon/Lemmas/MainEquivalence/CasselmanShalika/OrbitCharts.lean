import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.MainEquivalence.CasselmanShalika.CellLoops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ChartedLoops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitCoordinates
import Canon.Lemmas.MainEquivalence.CasselmanShalika.TriangularMaps
import Canon.Lemmas.SatakeTheory.PointWindow.LandedWindows
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-!
# Orbits of root points are immersed affine spaces

Let `A` be a set of affine roots `(i, n)` with `n < ⟨i, l⟩`, closed under addition and bounded below
after a translation.  The classes modulo arcs of `u t^l`, `u` a product of monomial root points of
`A`, form an affine space: in a suitable order each of them is the class of exactly one product with
one factor for each affine root of `A`.  In the lattice model this affine space is immersed, and a
family of loops over a reduced algebra whose values lie in the orbit is one of these products, up to
arcs.

## Main results

* `SatakeTheory.MainEquivalence.exists_orbit`: these statements.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra MvPolynomial SatakeTheory.OneLabel
open Multiplicative (ofAdd)
open LaurentSeries (mapCoeffAlgHom)

namespace SatakeTheory.MainEquivalence

open LanglandsStatement LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.Smooth k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  {ι : Type*} (D : CellDatum k H ι X (X →+ ℤ))

section Chart

variable (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (l : X →+ ℤ) (N : ℕ)
  (F : RootDecomposition P.torus D.P) (hroot : D.root = F.rootCurve) {d p : ℕ} {r : Fin d → ι × ℕ}
  {φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k}
  (hr : ∀ a, ((r a).2 : ℤ) < l (D.P.root (r a).1))
  (h0 : ∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0)
  (hσ : ∀ a i, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inr i))) = 0)
  (hz : ∀ a a', a < a' → GrassmannianChart.blockField
    (cellBlock Fw l N (F.rootVec (r a).1) (r a).2) (φ (MvPolynomial.X (Sum.inl a'))) = 0)
  (h1 : ∀ a, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
        (φ (MvPolynomial.X (Sum.inl a))) = 1)

omit [Algebra.Smooth k H] [CharZero k] in
private theorem cellChartPoint_injective :
    Function.Injective (cellChartPoint N Fw l) := fun y y' h => by
  rw [← cellChart_pointToPoint, ← cellChart_pointToPoint] at h
  exact MvPolynomial.pointToPoint_injective (k := k)
    ((cellChart Fw l N).isOpenEmbedding.injective h)

include hroot hr hσ hz h1 in
/-- A monomial root point keeps the slice and the later coordinates and translates its own. -/
theorem exists_orbitMove (a : Fin d) (c : k) {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    {y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k}
    (hy : ρ.loopClosedPoint N g = cellChartPoint N Fw l y) :
    ρ.IsBounded N (D.x (r a).1 (HahnSeries.single ((r a).2 : ℤ) c) * g) ∧
    ∃ y', ρ.loopClosedPoint N (D.x (r a).1 (HahnSeries.single ((r a).2 : ℤ) c) * g) =
        cellChartPoint N Fw l y' ∧
      (∀ i, eval y' (φ (MvPolynomial.X (Sum.inr i))) =
        eval y (φ (MvPolynomial.X (Sum.inr i)))) ∧
      (∀ a', a < a' → eval y' (φ (MvPolynomial.X (Sum.inl a'))) =
        eval y (φ (MvPolynomial.X (Sum.inl a')))) ∧
      eval y' (φ (MvPolynomial.X (Sum.inl a))) =
        eval y (φ (MvPolynomial.X (Sum.inl a))) + c := by
  obtain ⟨y', hy', h, h'⟩ := exists_rootMove Fw l N D F hroot (hr a).le c hg hy
  refine ⟨?_, y', hy', fun i => h _ (hσ a i), fun a' ha => h _ (hz a a' ha), h' _ (h1 a)⟩
  obtain ⟨q, hq⟩ := D.loopRoot_le_range (Int.natCast_nonneg _)
    (D.x_mem_loopRoot (i := (r a).1) (LaurentSeries.single_mem_degreeGE ((r a).2 : ℤ) c))
  rw [← hq]
  exact ρ.isBounded_toLoopGroup_mul hg q

/-- The product over a list of indices. -/
private def partialLoop (r : Fin d → ι × ℕ) (c : Fin d → k) (L : List (Fin d)) : LoopGroup k H k :=
  (L.map fun a => D.x (r a).1 (HahnSeries.single ((r a).2 : ℤ) (c a))).prod

omit [IsAlgClosed k] [CharZero k] [Algebra.Smooth k H] [Module.Free ℤ X] [Module.Finite ℤ X] in
private theorem partialLoop_cons (r : Fin d → ι × ℕ) (c : Fin d → k) (a : Fin d) (L : List (Fin d))
    (g : LoopGroup k H k) : partialLoop D r c (a :: L) * g =
      D.x (r a).1 (HahnSeries.single ((r a).2 : ℤ) (c a)) * (partialLoop D r c L * g) := by
  simp [partialLoop, mul_assoc]

include hroot hr hσ hz h1 h0 in
private theorem exists_partial (hb : ρ.IsBounded N (P.loopPoint l)) (c : Fin d → k)
    (L : List (Fin d)) : ρ.IsBounded N (partialLoop D r c L * P.loopPoint l) ∧
      ∃ y, ρ.loopClosedPoint N (partialLoop D r c L * P.loopPoint l) = cellChartPoint N Fw l y ∧
        ∀ i, eval y (φ (MvPolynomial.X (Sum.inr i))) = 0 := by
  induction L with
  | nil =>
    refine ⟨by simpa [partialLoop] using hb, fun _ => 0, ?_, fun i => ?_⟩
    · simpa [partialLoop] using loopClosedPoint_eq_cellChartPoint_zero Fw l N hb
    · exact (congrFun (congrArg DFunLike.coe eval_zero') _).trans (h0 _)
  | cons a L ih =>
    obtain ⟨hb', y, hy, h⟩ := ih
    obtain ⟨hb'', y', hy', h', -⟩ := exists_orbitMove D Fw l N F hroot hr hσ hz h1 a (c a) hb' hy
    rw [partialLoop_cons]
    exact ⟨hb'', y', hy', fun i => (h' i).trans (h i)⟩

include hroot hr hσ hz h1 h0 in
private theorem sub_eq_of_partial (hb : ρ.IsBounded N (P.loopPoint l)) (c c' : Fin d → k)
    {L : List (Fin d)} (hL : L.Pairwise (· < ·)) :
    ∀ {y y'}, ρ.loopClosedPoint N (partialLoop D r c L * P.loopPoint l) = cellChartPoint N Fw l y →
      ρ.loopClosedPoint N (partialLoop D r c' L * P.loopPoint l) = cellChartPoint N Fw l y' →
      ∀ a ∈ L, (∀ b ∈ L, a < b → c b = c' b) → eval y (φ (MvPolynomial.X (Sum.inl a))) - c a =
        eval y' (φ (MvPolynomial.X (Sum.inl a))) - c' a := by
  induction L with
  | nil => exact fun _ _ a ha => absurd ha List.not_mem_nil
  | cons a₀ L ih =>
    intro y y' hy hy' a ha hc
    rw [List.pairwise_cons] at hL
    obtain ⟨hb₁, y₁, hy₁, -⟩ := exists_partial D Fw l N F hroot hr h0 hσ hz h1 hb c L
    obtain ⟨hb₂, y₂, hy₂, -⟩ := exists_partial D Fw l N F hroot hr h0 hσ hz h1 hb c' L
    obtain ⟨-, y₃, hy₃, -, h₃, h₃'⟩ :=
      exists_orbitMove D Fw l N F hroot hr hσ hz h1 a₀ (c a₀) hb₁ hy₁
    obtain ⟨-, y₄, hy₄, -, h₄, h₄'⟩ :=
      exists_orbitMove D Fw l N F hroot hr hσ hz h1 a₀ (c' a₀) hb₂ hy₂
    rw [partialLoop_cons, hy₃] at hy
    rw [partialLoop_cons, hy₄] at hy'
    obtain rfl := cellChartPoint_injective Fw l N hy
    obtain rfl := cellChartPoint_injective Fw l N hy'
    rcases List.mem_cons.1 ha with rfl | ha
    · have hcL : partialLoop D r c L = partialLoop D r c' L := by
        unfold partialLoop
        congr 1
        exact List.map_congr_left fun b hb => by
          rw [hc b (List.mem_cons_of_mem _ hb) (hL.1 b hb)]
      rw [hcL, hy₂] at hy₁
      obtain rfl := cellChartPoint_injective Fw l N hy₁
      rw [h₃', h₄']
      ring
    · rw [h₃ a (hL.1 a ha), h₄ a (hL.1 a ha)]
      exact ih hL.2 hy₁ hy₂ a ha fun b hb => hc b (List.mem_cons_of_mem _ hb)

variable (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)

include hroot hr hσ hz h1 h0 hev htor in
/-- **The universal product in the chart**: its slice coordinates vanish and the others are those of
an automorphism of affine space. -/
theorem exists_orbitChart (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ (hU : HasLevel ρ N (D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ))) l
        (MvPolynomial.X (R := k))))
      (Θ : MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k →ₐ[k]
        MvPolynomial (Fin d) k),
      Spec.map (CommRingCat.ofHom Θ.toRingHom) ≫ cellChart Fw l N = windowPoint hU ∧
      (∀ i, Θ (φ (MvPolynomial.X (Sum.inr i))) = 0) ∧
      Function.Bijective ((Θ.comp φ.toAlgHom).comp (rename Sum.inl)) := by
  have hval (ψ : MvPolynomial (Fin d) k →ₐ[k] k) : pointsMap k H (mapCoeffAlgHom ψ)
      (D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ))) l (MvPolynomial.X (R := k))) =
      partialLoop D r (ψ ∘ MvPolynomial.X) (List.finRange d) * P.loopPoint l := by
    rw [CellDatum.map_cellLoop, CellDatum.cellLoop, CellDatum.monomialLoop, List.ofFn_eq_map,
      P.loopPoint_eq_tpow hev htor]
    exact congrArg _ (constantLoop_self k H _)
  have hp (c : Fin d → k) := exists_partial D Fw l N F hroot hr h0 hσ hz h1 hb c (List.finRange d)
  have hU : HasLevel ρ N (D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ))) l
      (MvPolynomial.X (R := k))) := hasLevel_of_forall fun ψ => by
    rw [hval, hasLevel_iff_isBounded]
    exact (hp _).1
  obtain ⟨Θ, hΘ, hΘ'⟩ := exists_chartHom Fw l N hU fun ψ => by
    rw [hval]
    exact (hp _).2.imp fun _ h => h.1
  have hev (c : Fin d → k) {y} (hy : ρ.loopClosedPoint N (partialLoop D r c (List.finRange d) *
      P.loopPoint l) = cellChartPoint N Fw l y) (f) : eval c (Θ f) = eval y f := by
    have h := hΘ' (MvPolynomial.aeval c) y (by
      rw [hval, ← hy]
      congr 3
      funext a
      simp)
    simpa [coe_aeval_eq_eval] using DFunLike.congr_fun h f
  refine ⟨hU, Θ, hΘ, fun i => MvPolynomial.funext fun c => ?_, ?_⟩
  · obtain ⟨-, y, hy, h⟩ := hp c
    rw [hev c hy, h, map_zero]
  · refine MvPolynomial.bijective_of_forall_sub_eq _ fun a c c' hc => ?_
    obtain ⟨-, y, hy, -⟩ := hp c
    obtain ⟨-, y', hy', -⟩ := hp c'
    have h := sub_eq_of_partial D Fw l N F hroot hr h0 hσ hz h1 hb c c'
      (List.pairwise_lt_finRange d) hy hy' a (List.mem_finRange a) fun b _ => hc b
    simpa [hev c hy, hev c' hy'] using h

include hroot hr hσ hz h1 h0 hev htor in
/-- **The universal product is an immersion.** -/
theorem exists_isImmersion_windowPoint (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ hU : HasLevel ρ N (D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ))) l
        (MvPolynomial.X (R := k))), IsImmersion (windowPoint hU) := by
  obtain ⟨hU, Θ, hΘ, -, hbij⟩ := exists_orbitChart D Fw l N F hroot hr h0 hσ hz h1 hev htor hb
  have hs : Function.Surjective Θ := Function.Surjective.of_comp
    (g := φ.toAlgHom.comp (rename Sum.inl)) hbij.2
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom Θ.toRingHom) hs
  exact ⟨hU, hΘ ▸ inferInstance⟩

include hroot hr hσ hz h1 in
/-- Products of the root points keep the slice coordinates. -/
theorem exists_of_mem_monomials {u : LoopGroup k H k}
    (hu : u ∈ D.monomials (Set.range fun a => ((r a).1, ((r a).2 : ℤ)))) :
    ∀ {g : LoopGroup k H k}, ρ.IsBounded N g →
      ∀ {y}, ρ.loopClosedPoint N g = cellChartPoint N Fw l y → ρ.IsBounded N (u * g) ∧
        ∃ y', ρ.loopClosedPoint N (u * g) = cellChartPoint N Fw l y' ∧
          ∀ i, eval y' (φ (MvPolynomial.X (Sum.inr i))) =
            eval y (φ (MvPolynomial.X (Sum.inr i))) := by
  refine CellDatum.monomials_induction (C := fun u => ∀ {g : LoopGroup k H k}, ρ.IsBounded N g →
      ∀ {y}, ρ.loopClosedPoint N g = cellChartPoint N Fw l y → ρ.IsBounded N (u * g) ∧
        ∃ y', ρ.loopClosedPoint N (u * g) = cellChartPoint N Fw l y' ∧
          ∀ i, eval y' (φ (MvPolynomial.X (Sum.inr i))) =
            eval y (φ (MvPolynomial.X (Sum.inr i)))) hu ?_
    (fun hg y hy => ⟨by simpa using hg, y, by simpa using hy, fun _ => rfl⟩) ?_
  · rintro _ ⟨a, rfl⟩ c g hg y hy
    obtain ⟨hb, y', hy', h, -⟩ := exists_orbitMove D Fw l N F hroot hr hσ hz h1 a c hg hy
    exact ⟨hb, y', hy', h⟩
  · intro u v hu hv g hg y hy
    obtain ⟨hb, y', hy', h⟩ := hv hg hy
    obtain ⟨hb', y'', hy'', h'⟩ := hu hb hy'
    exact ⟨by rwa [mul_assoc], y'', by rwa [mul_assoc], fun i => (h' i).trans (h i)⟩

include hroot hr hσ hz h1 h0 hev htor in
/-- **Families of loops with values in the orbit** are values of the universal product. -/
theorem exists_cellLoop_inv_mul (hb : ρ.IsBounded N (P.loopPoint l)) {S : Type u} [CommRing S]
    [Algebra k S] [Algebra.FiniteType k S] [IsReduced S] {g : LoopGroup k H S}
    (hg : ∀ ψ : S →ₐ[k] k, ∃ u ∈ D.monomials (Set.range fun a => ((r a).1, ((r a).2 : ℤ))),
      (D.tpow (ofAdd l))⁻¹ * u⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) g ∈
        (ArcGroup.toLoopGroup k H k).range) :
    ∃ c : Fin d → S, (D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ))) l c)⁻¹ * g ∈
      (ArcGroup.toLoopGroup k H S).range := by
  obtain ⟨hU, Θ, hΘ, hσU, hbij⟩ := exists_orbitChart D Fw l N F hroot hr h0 hσ hz h1 hev htor hb
  have hval (ψ : S →ₐ[k] k) : ∃ hψ : HasLevel ρ N (pointsMap k H (mapCoeffAlgHom ψ) g),
      ∃ y, ρ.loopClosedPoint N (pointsMap k H (mapCoeffAlgHom ψ) g) = cellChartPoint N Fw l y ∧
        ∀ i, eval y (φ (MvPolynomial.X (Sum.inr i))) = 0 := by
    obtain ⟨u, hu, c, hc⟩ := hg ψ
    obtain ⟨hu', y, hy, h⟩ := exists_of_mem_monomials D Fw l N F hroot hr hσ hz h1 hu hb
      (loopClosedPoint_eq_cellChartPoint_zero Fw l N hb)
    have e : u * P.loopPoint l * ArcGroup.toLoopGroup k H k c =
        pointsMap k H (mapCoeffAlgHom ψ) g := by
      rw [hc, P.loopPoint_eq_tpow hev htor]
      group
    have hu'' := hasLevel_iff_isBounded.2 hu'
    have hψ : HasLevel ρ N (pointsMap k H (mapCoeffAlgHom ψ) g) :=
      e ▸ hu''.mul_toLoopGroup (R := .of k k) c
    refine ⟨hψ, y, hy ▸ ?_, fun i => (h i).trans ?_⟩
    · have := (windowPoint_eq_iff hu'' hψ).2 ⟨c, e⟩
      rw [windowPoint_eq_loopPoint, windowPoint_eq_loopPoint] at this
      rw [loopClosedPoint, loopClosedPoint, this]
    · exact (congrFun (congrArg DFunLike.coe eval_zero') _).trans (h0 _)
  have hgl : HasLevel ρ N g := hasLevel_of_forall fun ψ => (hval ψ).1
  obtain ⟨Θ', hΘ', hΘ''⟩ := exists_chartHom Fw l N hgl fun ψ => (hval ψ).2.imp fun _ h => h.1
  have hσ' (i : Fin p) : Θ' (φ (MvPolynomial.X (Sum.inr i))) = 0 :=
    eq_of_forall_algHom fun ψ => by
      obtain ⟨-, y, hy, h⟩ := hval ψ
      rw [map_zero, ← AlgHom.comp_apply, hΘ'' ψ y hy, aeval_eq_eval]
      exact h i
  let e := AlgEquiv.ofBijective _ hbij
  let f : MvPolynomial (Fin d) k →ₐ[k] S :=
    ((Θ'.comp φ.toAlgHom).comp (rename Sum.inl)).comp e.symm.toAlgHom
  have hf : f.comp Θ = Θ' := by
    have h : (f.comp Θ).comp φ.toAlgHom = Θ'.comp φ.toAlgHom := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rcases i with a | i
      · have h2 : e (MvPolynomial.X a) = Θ (φ (MvPolynomial.X (Sum.inl a))) := by
          simp [e]
        change f (Θ (φ (MvPolynomial.X (Sum.inl a)))) = Θ' (φ (MvPolynomial.X (Sum.inl a)))
        rw [← h2]
        change Θ' (φ (rename Sum.inl (e.symm (e (MvPolynomial.X a))))) = _
        rw [e.symm_apply_apply, rename_X]
      · change f (Θ (φ (MvPolynomial.X (Sum.inr i)))) = Θ' (φ (MvPolynomial.X (Sum.inr i)))
        rw [hσU, hσ', map_zero]
    exact AlgHom.ext fun x => by simpa using DFunLike.congr_fun h (φ.symm x)
  refine ⟨f ∘ MvPolynomial.X, ?_⟩
  have hw : windowPoint (hU.map f) = windowPoint hgl := by
    rw [← map_windowPoint hU f, ← hΘ, ← hΘ', ← hf, ← Category.assoc, ← Spec.map_comp]
    rfl
  obtain ⟨c, hc⟩ := (windowPoint_eq_iff _ _).1 hw
  refine ⟨c, ?_⟩
  rw [← hc, CellDatum.map_cellLoop, inv_mul_cancel_left]

end Chart

variable (F : RootDecomposition P.torus D.P) (hroot : D.root = F.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) [Finite ι]

include hroot hev htor in
/-- **Orbits of root points are immersed affine spaces.** -/
theorem exists_orbit (ρ : MatrixRealisation k H) {A : Set (ι × ℤ)} (l y : X →+ ℤ)
    (hA : ∀ p ∈ A, 0 ≤ p.2 + D.P.root' p.1 y ∧ p.2 < D.P.root' p.1 l)
    (hadd : ∀ p ∈ A, ∀ q ∈ A, ∀ i, D.P.root i = D.P.root p.1 + D.P.root q.1 →
      (i, p.2 + q.2) ∈ A) :
    ∃ (d : ℕ) (r : Fin d → ι × ℤ), Function.Injective r ∧ Set.range r = A ∧
      (∀ N, ρ.IsBounded N (P.loopPoint (l + y)) → ∃ h : HasLevel ρ N
        (constantLoop k H (.of k (MvPolynomial (Fin d) k)) (D.tpow (ofAdd y)) *
          D.cellLoop r l MvPolynomial.X), IsImmersion (windowPoint h)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra k S] [Algebra.FiniteType k S] [IsReduced S]
        (g : LoopGroup k H S), (∀ ψ : S →ₐ[k] k, ∃ u ∈ D.monomials A,
          (D.tpow (ofAdd l))⁻¹ * u⁻¹ * pointsMap k H (mapCoeffAlgHom ψ) g ∈
            (ArcGroup.toLoopGroup k H k).range) →
        ∃ c : Fin d → S, (D.cellLoop r l c)⁻¹ * g ∈ (ArcGroup.toLoopGroup k H S).range := by
  have hroot' (i : ι) (v : X →+ ℤ) : D.P.root' i v = v (D.P.root i) := hev _ _
  simp only [hroot'] at hA
  obtain ⟨d, r, hinj, hrange, hbr⟩ := exists_orbitOrder (l + y) F
    (Q := {q | (q.1, (q.2 : ℤ) - y (D.P.root q.1)) ∈ A}) (fun q hq => by
      have : (q.2 : ℤ) - y (D.P.root q.1) < l (D.P.root q.1) := (hA _ hq).2
      simp only [AddMonoidHom.add_apply]
      omega) fun p hp q hq i hi => by
      have := hadd _ hp _ hq i hi
      simp only [Set.mem_ofPred_eq, hi, map_add]
      convert this using 2
      push_cast
      ring
  have hr (a : Fin d) : ((r a).1, ((r a).2 : ℤ) - y (D.P.root (r a).1)) ∈ A :=
    (hrange ▸ ⟨a, rfl⟩ : r a ∈ {q : ι × ℕ | (q.1, (q.2 : ℤ) - y (D.P.root q.1)) ∈ A})
  have hr' (a : Fin d) : ((r a).2 : ℤ) < (l + y) (D.P.root (r a).1) := by
    have : ((r a).2 : ℤ) - y (D.P.root (r a).1) < l (D.P.root (r a).1) := (hA _ (hr a)).2
    simp only [AddMonoidHom.add_apply]
    omega
  let Fw (j : Fin ρ.count) : FDComod.WeightFrame P.torus (ρ.coeff j) :=
    (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  have hmove {S : Type u} [CommRing S] [Algebra k S] (c : Fin d → S) :
      constantLoop k H (.of k S) (D.tpow (ofAdd y)) *
        D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ) - y (D.P.root (r a).1))) l c =
      D.cellLoop (fun a => ((r a).1, ((r a).2 : ℤ))) (l + y) c := by
    rw [D.tpow_mul_cellLoop]
    simp only [hroot', sub_add_cancel]
  refine ⟨d, fun a => ((r a).1, (r a).2 - y (D.P.root (r a).1)), fun a a' h => ?_, ?_,
    fun N hb => ?_, fun S _ _ _ _ g hg => ?_⟩
  · simp only [Prod.mk.injEq] at h
    refine hinj (Prod.ext h.1 ?_)
    have := h.2
    rw [h.1] at this
    omega
  · refine Set.Subset.antisymm (by rintro _ ⟨a, rfl⟩; exact hr a) fun q hq => ?_
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (hA q hq).1
    have h : (q.1, s) ∈ Set.range r := by
      rw [hrange]
      change (q.1, (s : ℤ) - y (D.P.root q.1)) ∈ A
      rwa [← hs, add_sub_cancel_right]
    obtain ⟨a, ha⟩ := h
    refine ⟨a, ?_⟩
    simp only [ha, ← hs, add_sub_cancel_right]
  · obtain ⟨p, φ, h0, hσ, hz, h1⟩ := exists_orbitSlice (l + y) F Fw hb hinj hr' hbr
    rw [hmove]
    exact exists_isImmersion_windowPoint D Fw (l + y) N F hroot hr' h0 hσ hz h1 hev htor hb
  · obtain ⟨N, hb⟩ : ∃ N, ρ.IsBounded N (P.loopPoint (l + y)) :=
      (exists_hasLevel ρ (P.loopPoint (l + y))).imp fun N h => hasLevel_iff_isBounded.1 (h N le_rfl)
    obtain ⟨p, φ, h0, hσ, hz, h1⟩ := exists_orbitSlice (l + y) F Fw hb hinj hr' hbr
    obtain ⟨c, hc⟩ := exists_cellLoop_inv_mul D Fw (l + y) N F hroot hr' h0 hσ hz h1 hev htor hb
      (g := constantLoop k H (.of k S) (D.tpow (ofAdd y)) * g) fun ψ => by
        obtain ⟨u, hu, h⟩ := hg ψ
        refine ⟨_, CellDatum.tpow_monomials (y := y) (fun q hq => ?_) hu, ?_⟩
        · obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (hA q hq).1
          have h : (q.1, s) ∈ Set.range r := by
            rw [hrange]
            change (q.1, (s : ℤ) - y (D.P.root q.1)) ∈ A
            rwa [← hs, add_sub_cancel_right]
          obtain ⟨a, ha⟩ := h
          exact ⟨a, by simp only [ha, hroot', hs]⟩
        · rw [map_mul, show pointsMap k H (mapCoeffAlgHom ψ) (constantLoop k H (.of k S)
            (D.tpow (ofAdd y))) = D.tpow (ofAdd y) from (map_constantLoop k H
              (CommAlgCat.ofHom ψ) _).trans (constantLoop_self k H _)]
          convert h using 1
          rw [add_comm, ofAdd_add, map_mul]
          group
    refine ⟨c, ?_⟩
    rw [← hmove] at hc
    convert hc using 1
    group

end SatakeTheory.MainEquivalence
