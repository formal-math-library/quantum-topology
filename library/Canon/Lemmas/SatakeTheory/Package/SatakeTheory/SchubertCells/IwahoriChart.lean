import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Satake.CellStrata
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriSlice
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.PavedUnion
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.RootFlow
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriOrbit

/-!
# Iwahori orbits are coordinate subspaces

In slice coordinates with the negative affine roots first the monomial points of the moving roots
translate their own coordinate and fix the slice and the coordinates before it.  So the closed
points of the subspace on which the slice and the coordinates of the negative affine roots vanish
are exactly the classes of the Iwahori orbit of `t^l`.

## Main definitions

* `LanglandsStatement.MatrixRealisation.coordinateLocus`: a coordinate subspace of the chart.

## Main results

* `LanglandsStatement.MatrixRealisation.isCellChart_coordinateLocus`: it is a cell.
* `LanglandsStatement.MatrixRealisation.coordinateLocus_inter_closedPoints_eq`: its closed points.
* `LanglandsStatement.MatrixRealisation.exists_iwahoriCellChart`: the cells.
-/

universe u

noncomputable section

open Multiplicative (ofAdd)

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry MvPolynomial

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (l : X →+ ℤ) (N : ℕ)

section Points

/-- The points of the chart are in it. -/
theorem cellChartPoint_mem_cellOpen [CharZero k]
    (y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k) :
    cellChartPoint N Fw l y ∈ cellOpen Fw l N :=
  ⟨_, rfl⟩

/-- A function of the chart does not vanish at a point exactly when its value is non-zero. -/
theorem cellChartPoint_mem_basicOpen_iff [CharZero k]
    (y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k)
    (f : MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k) :
    cellChartPoint N Fw l y ∈ (ρ.latticeAmbient N k).left.basicOpen (cellEquiv Fw l N f) ↔
      eval y f ≠ 0 := by
  obtain ⟨f, rfl⟩ := (renameEquiv k (cellVariables Fw l N)).surjective f
  rw [show cellEquiv Fw l N (renameEquiv k (cellVariables Fw l N) f) =
      ρ.frameChartEquiv N k (cellColumns_injective Fw l N) (cellFrame Fw N) f from
    congrArg (ρ.frameChartEquiv N k (cellColumns_injective Fw l N) (cellFrame Fw N))
      ((renameEquiv k (cellVariables Fw l N)).symm_apply_apply f)]
  refine (mem_basicOpen_chartSections_iff (ρ.frameChart N k (cellColumns_injective Fw l N)
    (cellFrame Fw N)) f (pointToPoint (y ∘ cellVariables Fw l N))).trans ?_
  change ¬f ∈ vanishingIdeal k {y ∘ cellVariables Fw l N} ↔ eval y (rename _ f) ≠ 0
  simp [mem_vanishingIdeal_iff, eval_rename, aeval_eq_eval]

/-- A closed point of the chart has coordinates. -/
theorem exists_eq_cellChartPoint [CharZero k] {z : (ρ.latticeAmbient N k).left}
    (hz : IsClosed ({z} : Set (ρ.latticeAmbient N k).left)) (hmem : z ∈ cellOpen Fw l N) :
    ∃ y, z = cellChartPoint N Fw l y := by
  obtain ⟨y, rfl⟩ := ρ.exists_eq_frameChart_pointToPoint (cellColumns_injective Fw l N)
    (cellFrame Fw N) hz hmem
  exact ⟨y ∘ (cellVariables Fw l N).symm, by simp [cellChartPoint, Function.comp_assoc]⟩

/-- The translation is the origin of its chart. -/
theorem loopClosedPoint_eq_cellChartPoint_zero [CharZero k]
    (hb : ρ.IsBounded N (P.loopPoint l)) :
    ρ.loopClosedPoint N (P.loopPoint l) = cellChartPoint N Fw l fun _ => 0 :=
  loopClosedPoint_eq_centre Fw l hb

variable {σ : Type*}
  (φ : MvPolynomial σ k ≃ₐ[k] MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k)

/-- The part of the chart on which some of its coordinates vanish. -/
def coordinateLocus (T : Set σ) : Set (ρ.latticeAmbient N k).left :=
  (cellOpen Fw l N : Set (ρ.latticeAmbient N k).left) \
    ⋃ i ∈ T, ↑((ρ.latticeAmbient N k).left.basicOpen (cellEquiv Fw l N (φ (MvPolynomial.X i))))

/-- A coordinate subspace is locally closed. -/
theorem isLocallyClosed_coordinateLocus (T : Set σ) :
    IsLocallyClosed (coordinateLocus Fw l N φ T) :=
  (cellOpen Fw l N).2.isLocallyClosed.inter
    (isOpen_biUnion fun _ _ => TopologicalSpace.Opens.isOpen _).isClosed_compl.isLocallyClosed

/-- A point of the chart lies in a coordinate subspace exactly when those coordinates vanish. -/
theorem cellChartPoint_mem_coordinateLocus_iff [CharZero k] (T : Set σ)
    (y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k) :
    cellChartPoint N Fw l y ∈ coordinateLocus Fw l N φ T ↔
      ∀ i ∈ T, eval y (φ (MvPolynomial.X i)) = 0 := by
  simp [coordinateLocus, cellChartPoint_mem_cellOpen Fw l N, cellChartPoint_mem_basicOpen_iff]

/-- A coordinate subspace is a cell of the codimension of its number of equations. -/
theorem isCellChart_coordinateLocus [Fintype σ] (T : Set σ) :
    SatakeTheory.IsCellChart (ρ.latticeAmbient N k) (coordinateLocus Fw l N φ T) (Nat.card T) := by
  classical
  let q := Fintype.equivFin σ
  let e := ((renameEquiv k q.symm).trans φ).trans (cellEquiv Fw l N)
  let m := (Finite.equivFin T).symm
  refine ⟨cellOpen Fw l N, isAffineOpen_cellOpen Fw l N, _, CoordinateSystem.ofMvPolynomial e,
    CoordinateSystem.bijective_aeval_ofMvPolynomial e,
    m.toEmbedding.trans ((Function.Embedding.subtype _).trans q.toEmbedding), ?_⟩
  rw [coordinateLocus, Set.biUnion_eq_iUnion, ← m.surjective.iUnion_comp]
  refine congrArg _ (Set.iUnion_congr fun j => ?_)
  rw [show (m.toEmbedding.trans ((Function.Embedding.subtype _).trans q.toEmbedding)) j =
    q (m j).1 from rfl]
  simp [CoordinateSystem.ofMvPolynomial_coord, e]

end Points

section Moves

variable [CharZero k] [Algebra.Smooth k H] {ι : Type*} [Finite ι]
  (D : CellDatum k H ι X (X →+ ℤ)) (F : RootDecomposition P.torus D.P)

omit [Finite ι] in
/-- A monomial root point moves a point of the chart along the field of its root vector. -/
theorem exists_rootMove (hroot : D.root = F.rootCurve) {i : ι} {s : ℕ}
    (hs : (s : ℤ) ≤ l (D.P.root i)) (c : k) {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    {y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k}
    (hy : ρ.loopClosedPoint N g = cellChartPoint N Fw l y) :
    ∃ y', ρ.loopClosedPoint N (D.x i (HahnSeries.single (s : ℤ) c) * g) =
        cellChartPoint N Fw l y' ∧
      (∀ f, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec i) s) f = 0 →
        eval y' f = eval y f) ∧
      ∀ f, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec i) s) f = 1 →
        eval y' f = eval y f + c := by
  have hξ : ∀ f, ∃ n, (invariantDerivation k H (F.rootVec i))^[n] f = 0 :=
    fun f => exists_iterate_invariantDerivation_eq_zero two_ne_zero (F.lie_corootMap_self i) f
  obtain ⟨Φ, h0, hd, hc⟩ := exists_rootFlow hξ Fw l
    (P.mem_weightSpace_iff_forall_lie.2 fun t => F.lie_torus t i) hs
    (fun j => ((isBounded_iff ρ N).1 hg j).1) hy
  have hev : ∀ f, eval (fun v => (Φ (MvPolynomial.X v)).eval c) f = (Φ f).eval c := fun f => by
    have h : (Polynomial.aeval c).comp Φ =
        MvPolynomial.aeval fun v => (Φ (MvPolynomial.X v)).eval c :=
      algHom_ext fun v => by simp [Polynomial.coe_aeval_eq_eval]
    simpa [Polynomial.coe_aeval_eq_eval, aeval_eq_eval] using (DFunLike.congr_fun h f).symm
  refine ⟨fun v => (Φ (MvPolynomial.X v)).eval c, ?_, fun f hf => ?_, fun f hf => ?_⟩
  · have hx : D.x i (HahnSeries.single (s : ℤ) c) = ArcGroup.toLoopGroup k H k
        (rootPoint (expCurve (F.rootVec i) hξ) (PowerSeries.C c * PowerSeries.X ^ s)) := by
      have hmap := D.map_x (LaurentSeries.ofPowerSeriesAlgHom k k) i
        (PowerSeries.C c * PowerSeries.X ^ s)
      rw [show LaurentSeries.ofPowerSeriesAlgHom k k (PowerSeries.C c * PowerSeries.X ^ s) =
          HahnSeries.single (s : ℤ) c by
        change HahnSeries.ofPowerSeries ℤ k _ = _
        simp] at hmap
      rw [← hmap, CellDatum.x, hroot]
      rfl
    rw [hx]
    exact hc c
  · have h := Polynomial.eq_C_of_derivative_eq_zero ((hd f).trans (by rw [hf, map_zero]))
    rw [hev, h, ← h0 f, h]
    simp
  · have h := Polynomial.eq_C_of_derivative_eq_zero (p := Φ f - Polynomial.X) (by
      rw [Polynomial.derivative_sub, hd, hf, map_one, Polynomial.derivative_X, sub_self])
    rw [hev, ← h0 f, sub_eq_iff_eq_add.1 h]
    simp

variable (b : D.P.Base) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  {d p : ℕ} (r : Fin d → ι × ℕ)
  (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
    MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k)

/-- The equations of the Iwahori orbit: the slice and the negative affine roots. -/
def cellEquations : Set (Fin d ⊕ Fin p) :=
  Sum.inl '' {a | ¬D.IsPosAffine b (r a).1 (r a).2} ∪ Set.range Sum.inr

variable (hroot : D.root = F.rootCurve)
  (hrange : ∀ q : ι × ℕ, q ∈ Set.range r ↔ (q.2 : ℤ) < l (D.P.root q.1))
  (hsep : ∀ a a', D.IsPosAffine b (r a).1 (r a).2 →
    ¬D.IsPosAffine b (r a').1 (r a').2 → a' < a)
  (hφ0 : ∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0)
  (hφσ : ∀ a i, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
    (φ (MvPolynomial.X (Sum.inr i))) = 0)
  (hφz : ∀ a a', a' < a → GrassmannianChart.blockField
    (cellBlock Fw l N (F.rootVec (r a).1) (r a).2) (φ (MvPolynomial.X (Sum.inl a'))) = 0)
  (hφ1 : ∀ a, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
    (φ (MvPolynomial.X (Sum.inl a))) = 1)

omit [Finite ι] in
include hroot hrange hsep hφσ hφz hφ1 in
/-- The monomial point of a moving root of the family keeps the equations, keeps the coordinates
before its own and translates its own. -/
theorem exists_cellMove {a : Fin d} (ha : D.IsPosAffine b (r a).1 (r a).2) (c : k)
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    {y : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) → k}
    (hy : ρ.loopClosedPoint N g = cellChartPoint N Fw l y) :
    ∃ y', ρ.loopClosedPoint N (D.x (r a).1 (HahnSeries.single ((r a).2 : ℤ) c) * g) =
        cellChartPoint N Fw l y' ∧
      (∀ i ∈ cellEquations D b r (p := p),
        eval y' (φ (MvPolynomial.X i)) = eval y (φ (MvPolynomial.X i))) ∧
      (∀ a', a' < a → eval y' (φ (MvPolynomial.X (Sum.inl a'))) =
        eval y (φ (MvPolynomial.X (Sum.inl a')))) ∧
      eval y' (φ (MvPolynomial.X (Sum.inl a))) =
        eval y (φ (MvPolynomial.X (Sum.inl a))) + c := by
  obtain ⟨y', hy', h0, h1⟩ :=
    exists_rootMove Fw l N D F hroot ((hrange _).1 ⟨a, rfl⟩).le c hg hy
  refine ⟨y', hy', ?_, fun a' h => h0 _ (hφz a a' h), h1 _ (hφ1 a)⟩
  rintro _ (⟨a', ha', rfl⟩ | ⟨i, rfl⟩)
  · exact h0 _ (hφz a a' (hsep a a' ha ha'))
  · exact h0 _ (hφσ a i)

omit [Finite ι] in
include hroot hev hrange hsep hφσ hφz hφ1 in
/-- The moving subgroup keeps the points of the subspace. -/
theorem exists_movingMove {u : LoopGroup k H k} (hu : u ∈ D.movingSubgroup b l) :
    ∀ {g : LoopGroup k H k}, ρ.IsBounded N g →
      ∀ {y}, ρ.loopClosedPoint N g = cellChartPoint N Fw l y →
        (∀ i ∈ cellEquations D b r (p := p), eval y (φ (MvPolynomial.X i)) = 0) →
        ρ.IsBounded N (u * g) ∧ ∃ y', ρ.loopClosedPoint N (u * g) = cellChartPoint N Fw l y' ∧
          ∀ i ∈ cellEquations D b r (p := p), eval y' (φ (MvPolynomial.X i)) = 0 := by
  refine Subgroup.iSup_induction _ (C := fun u => ∀ {g : LoopGroup k H k}, ρ.IsBounded N g →
      ∀ {y}, ρ.loopClosedPoint N g = cellChartPoint N Fw l y →
        (∀ i ∈ cellEquations D b r (p := p), eval y (φ (MvPolynomial.X i)) = 0) →
        ρ.IsBounded N (u * g) ∧ ∃ y', ρ.loopClosedPoint N (u * g) = cellChartPoint N Fw l y' ∧
          ∀ i ∈ cellEquations D b r (p := p), eval y' (φ (MvPolynomial.X i)) = 0)
    hu ?_ (fun hg y hy h => ⟨by simpa using hg, y, by simpa using hy, h⟩) ?_
  · rintro ⟨⟨i, n⟩, hpos, hlt⟩ _ ⟨c, rfl⟩ g hg y hy h
    obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le (hpos.nonneg D)
    obtain ⟨a, ha⟩ := (hrange (i, s)).2 (by simpa [RootPairing.root', hev] using hlt)
    refine ⟨?_, ?_⟩
    · obtain ⟨q, hq⟩ := D.iwahori_le_range b (D.loopRoot_le_iwahori b hpos
        (D.x_mem_loopRoot (LaurentSeries.single_mem_degreeGE (s : ℤ) c)))
      rw [← hq]
      exact ρ.isBounded_toLoopGroup_mul hg q
    obtain ⟨y', hy', he, -⟩ := exists_cellMove Fw l N D F b r φ hroot hrange hsep hφσ hφz hφ1
      (a := a) (by simpa [ha] using hpos) c hg hy
    exact ⟨y', by simpa [ha] using hy', fun i hi => (he i hi).trans (h i hi)⟩
  · intro u v hu hv g hg y hy h
    obtain ⟨hb', y', hy', h'⟩ := hv hg hy h
    rw [mul_assoc]
    exact hu hb' hy' h'

variable (hG : IsReductive k H) [ConnectedSpace (PrimeSpectrum H)] [D.P.IsReduced]
  (htor : D.torus = P.torus)

include hroot hev hrange hsep hφ0 hφσ hφz hφ1 hG htor in
/-- **The closed points of the subspace are the Iwahori orbit of the translation.** -/
theorem coordinateLocus_inter_closedPoints_eq (hb : ρ.IsBounded N (P.loopPoint l)) :
    coordinateLocus Fw l N φ (cellEquations D b r) ∩ closedPoints (ρ.latticeAmbient N k).left =
      ρ.levelPoints N ((fun g => loopQuotientPoint k H (CommAlgCat.of k k) (g * P.loopPoint l)) ''
        (D.iwahori b : Set (LoopGroup k H k))) := by
  have h00 : ∀ i ∈ cellEquations D b r (p := p),
      eval (fun _ => (0 : k)) (φ (MvPolynomial.X i)) = 0 := fun i _ => by
    rw [show (fun _ : (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) => (0 : k)) = 0 from rfl,
      eval_zero, hφ0]
  have hmove := fun {u : LoopGroup k H k} (hu : u ∈ D.movingSubgroup b l) =>
    exists_movingMove Fw l N D F b hev r φ hroot hrange hsep hφσ hφz hφ1 hu hb
      (loopClosedPoint_eq_cellChartPoint_zero Fw l N hb) h00
  refine subset_antisymm ?_ ?_
  · rintro x ⟨hx, hxc⟩
    obtain ⟨y, rfl⟩ := exists_eq_cellChartPoint Fw l N hxc hx.1
    rw [cellChartPoint_mem_coordinateLocus_iff] at hx
    have key : ∀ t ≤ d, ∃ u ∈ D.movingSubgroup b l, ∃ y',
        ρ.loopClosedPoint N (u * P.loopPoint l) = cellChartPoint N Fw l y' ∧
        (∀ i ∈ cellEquations D b r (p := p), eval y' (φ (MvPolynomial.X i)) = 0) ∧
        ∀ a : Fin d, (a : ℕ) < t → eval y' (φ (MvPolynomial.X (Sum.inl a))) =
          eval y (φ (MvPolynomial.X (Sum.inl a))) := by
      intro t
      induction t with
      | zero => exact fun _ => ⟨1, one_mem _, _,
          by rw [one_mul]; exact loopClosedPoint_eq_cellChartPoint_zero Fw l N hb, h00,
          fun _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ t ih =>
        intro ht
        obtain ⟨u, hu, y', hy', hT, hz⟩ := ih (Nat.le_of_succ_le ht)
        let a : Fin d := ⟨t, ht⟩
        by_cases ha : D.IsPosAffine b (r a).1 (r a).2
        · set c :=
            eval y (φ (MvPolynomial.X (Sum.inl a))) - eval y' (φ (MvPolynomial.X (Sum.inl a)))
          obtain ⟨y'', hy'', hT', hz', hza⟩ := exists_cellMove Fw l N D F b r φ hroot hrange hsep
            hφσ hφz hφ1 ha c (hmove hu).1 hy'
          refine ⟨D.x (r a).1 (HahnSeries.single ((r a).2 : ℤ) c) * u, mul_mem
              (D.monomialRoot_le_movingSubgroup ⟨ha, by
                simpa [RootPairing.root', hev] using (hrange _).1 ⟨a, rfl⟩⟩ ⟨c, rfl⟩) hu,
            y'', by rw [mul_assoc]; exact hy'', fun i hi => (hT' i hi).trans (hT i hi),
            fun a' ha' => ?_⟩
          rcases (Nat.lt_succ_iff.1 ha').lt_or_eq with h | h
          · exact (hz' a' h).trans (hz a' h)
          · obtain rfl : a' = a := Fin.ext h
            rw [hza]
            ring
        · refine ⟨u, hu, y', hy', hT, fun a' ha' => ?_⟩
          rcases (Nat.lt_succ_iff.1 ha').lt_or_eq with h | h
          · exact hz a' h
          · obtain rfl : a' = a := Fin.ext h
            rw [hT _ (Or.inl ⟨_, ha, rfl⟩), hx _ (Or.inl ⟨_, ha, rfl⟩)]
    obtain ⟨u, hu, y', hy', hT, hz⟩ := key d le_rfl
    have heq : (MvPolynomial.aeval y').comp φ.toAlgHom = (MvPolynomial.aeval y).comp φ.toAlgHom :=
      algHom_ext fun i => by
        rcases i with a | i
        · simpa [aeval_eq_eval] using hz a a.2
        · simpa [aeval_eq_eval] using
            (hT _ (Or.inr ⟨i, rfl⟩)).trans (hx _ (Or.inr ⟨i, rfl⟩)).symm
    have hyy : y' = y := funext fun v => by
      simpa using DFunLike.congr_fun heq (φ.symm (MvPolynomial.X v))
    exact ⟨u * P.loopPoint l, ⟨(hmove hu).1, u, D.movingSubgroup_le_iwahori hu, rfl⟩, hyy ▸ hy'⟩
  · rintro _ ⟨g, ⟨hg, q, hq, hgq⟩, rfl⟩
    refine ⟨?_, ρ.isClosed_loopClosedPoint g⟩
    obtain ⟨u, hu, hrest⟩ := D.exists_movingSubgroup_mul (l := l) hq
    obtain ⟨hbu, y', hy', hT⟩ := hmove hu
    have hclass : loopQuotientPoint k H (CommAlgCat.of k k) (u * P.loopPoint l) =
        loopQuotientPoint k H (CommAlgCat.of k k) g := by
      refine Eq.trans ?_ hgq
      rw [loopQuotientPoint_ground_eq_iff]
      simpa [mul_assoc, P.loopPoint_eq_tpow hev htor] using hrest
    rw [← (ρ.loopClosedPoint_eq_iff_class hG P hbu hg).2 hclass, hy',
      cellChartPoint_mem_coordinateLocus_iff]
    exact hT

include hG htor hroot hev in
/-- **Iwahori orbits are cells.** -/
theorem exists_iwahoriCellChart (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ (C : Set (ρ.latticeAmbient N k).left) (m : ℕ), IsLocallyClosed C ∧
      C ⊆ cellOpen Fw l N ∧ SatakeTheory.IsCellChart (ρ.latticeAmbient N k) C m ∧
      m + {q : ι × ℕ | (q.2 : ℤ) < l (D.P.root q.1) ∧ D.IsPosAffine b q.1 q.2}.ncard =
        Fintype.card (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) ∧
      C ∩ closedPoints (ρ.latticeAmbient N k).left = ρ.levelPoints N
        ((fun g => loopQuotientPoint k H (CommAlgCat.of k k) (g * P.loopPoint l)) ''
          (D.iwahori b : Set (LoopGroup k H k))) := by
  obtain ⟨d, p, r, φ, hinj, hrange, hsep, hcard, h0, hσ, hz, h1⟩ :=
    exists_rootSlice Fw l N D b F hb
  refine ⟨_, _, isLocallyClosed_coordinateLocus Fw l N φ (cellEquations D b r),
    Set.sdiff_subset, isCellChart_coordinateLocus Fw l N φ _, ?_,
    coordinateLocus_inter_closedPoints_eq Fw l N D F b hev r φ hroot hrange hsep h0 hσ hz h1
      hG htor hb⟩
  have hS : {q : ι × ℕ | (q.2 : ℤ) < l (D.P.root q.1) ∧ D.IsPosAffine b q.1 q.2} =
      r '' {a | D.IsPosAffine b (r a).1 (r a).2} := by
    ext q
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := (hrange q).2 h.1
      exact ⟨a, h.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hrange _).1 ⟨a, rfl⟩, ha⟩
  have hcompl : {a | D.IsPosAffine b (r a).1 (r a).2}ᶜ =
      {a | ¬D.IsPosAffine b (r a).1 (r a).2} := rfl
  rw [hS, Set.ncard_image_of_injective _ hinj, Nat.card_coe_set_eq, cellEquations,
    Set.ncard_union_eq (by
      rw [Set.disjoint_left]
      rintro _ ⟨a, -, rfl⟩ ⟨i, hi⟩
      exact Sum.inr_ne_inl hi),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_fin, ← hcard, ← hcompl,
    add_right_comm, add_comm _ (Set.ncard {a | _}), Set.ncard_add_ncard_compl, Nat.card_fin]

end Moves

end SatakePackage.LanglandsStatement.MatrixRealisation
