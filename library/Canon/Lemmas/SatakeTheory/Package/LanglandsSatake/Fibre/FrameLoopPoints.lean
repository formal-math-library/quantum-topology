import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameChartImmersion
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TranslationLocal
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TwistedChange

/-!
# Rational points of the charts over points of loops

A rational point of jets times chart times line is a pair of algebra maps `φ`, `ψ`.  If the point
of the chart is that of a loop, the graph at `(φ, ψ)` is the twisted graph at `ψ X` of a polynomial
loop and an arc with jet `φ`; conversely every twisted graph of a polynomial loop with point in
the chart is such a graph.

## Main definitions

* `LanglandsSatake.chartJetPoint`: the point of `φ`, `ψ`.

## Main results

* `LanglandsSatake.isTwistedLoopGraph_chartJetPoint`: its graph.
* `LanglandsSatake.exists_chartJetPoint_eq`: the twisted graphs with lattice in the chart.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement HopfAlgebra

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellFrame cellOpen cellColumns_injective)

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

/-- The first part of a composite through inverse coordinates. -/
theorem inv_comp_graph_fst {C : Type*} [Category C] [HasBinaryProducts C] {W J J' Z A P R T : C}
    (hJ : J = J') {e : Z ≅ J} {z : W ⟶ Z} {w : W ⟶ J} (hz : z = w ≫ e.inv) {c : Z ⟶ A ⨯ P}
    {g : J ⟶ A ⨯ P} (hc : c = e.hom ≫ g) {g' : J' ⟶ A ⨯ P} (hg : HEq g g') {j' : J' ⟶ A ⨯ R}
    (h : g' ≫ prod.fst = j' ≫ prod.fst) {j : J ⟶ A ⨯ R} (hj : HEq j j') (q : A ⟶ T) :
    z ≫ c ≫ prod.fst ≫ q = w ≫ j ≫ prod.fst ≫ q := by
  subst hJ hz hc
  cases hg
  cases hj
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j))
  {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) (a : ℕ)
  (φ : JetAlgebra k H (2 * a) →ₐ[k] k) (ψ : (ChartRing ρ (cellColumns F l N))[X] →ₐ[k] k)

/-- The coordinates of a point of the chart over the line. -/
abbrev chartCoordinates : Grassmannian.ProductVariables (cellColumns F l N) → k :=
  fun v => ψ (Polynomial.C (MvPolynomial.X v))

theorem apply_C_eq_eval (r : ChartRing ρ (cellColumns F l N)) :
    ψ (Polynomial.C r) = MvPolynomial.eval (chartCoordinates ρ F ψ) r :=
  congr($(MvPolynomial.aeval_unique (ψ.comp Polynomial.CAlgHom)) r)

/-- A rational jet as a point of the scheme of jets. -/
def jetBasePoint : baseOver k k ⟶ affineJetScheme k H (2 * a) :=
  baseMap k φ

/-- The point of a jet and a point of the chart over the line. -/
def chartJetPoint : baseOver k k ⟶
    (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k
        k[X] :=
  compThen (prod.lift (Y := baseOver k (ChartRing ρ (cellColumns F l N))[X]) (jetBasePoint a φ)
    (baseMap k ψ)) (chartProduct (N := N) ρ F (l := l) a).inv

/-- The point as a composite. -/
theorem chartJetPoint_eq_comp : chartJetPoint ρ F a φ ψ =
    prod.lift (Y := baseOver k (ChartRing ρ (cellColumns F l N))[X]) (jetBasePoint a φ)
      (baseMap k ψ) ≫ (chartProduct (N := N) ρ F (l := l) a).inv := by
  have h := compThen_eq (prod.lift (Y := baseOver k (ChartRing ρ (cellColumns F l N))[X])
    (jetBasePoint a φ) (baseMap k ψ)) (chartProduct (N := N) ρ F (l := l) a).inv
  exact h

/-- Every rational point is that of such maps. -/
theorem exists_chartJetPoint (z : baseOver k k ⟶
    (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k
        k[X]) :
    ∃ φ ψ, z = chartJetPoint ρ F a φ ψ := by
  set w := z ≫ (chartProduct (N := N) ρ F (l := l) a).hom
  obtain ⟨φ, hφ⟩ := exists_algHom_of_point (Z := baseOver k k) (x := 𝟙 _)
    (Category.id_comp _) (w ≫ prod.fst)
  obtain ⟨ψ, hψ⟩ := exists_algHom_of_point (Z := baseOver k k) (x := 𝟙 _)
    (Category.id_comp _) (w ≫ prod.snd)
  rw [Category.id_comp] at hφ hψ
  refine ⟨φ, ψ, ?_⟩
  rw [chartJetPoint_eq_comp, Iso.eq_comp_inv]
  refine Limits.prod.hom_ext ?_ ?_
  · rw [prod.lift_fst]
    exact Over.OverMorphism.ext hφ
  · rw [prod.lift_snd]
    exact Over.OverMorphism.ext hψ

include hl in
theorem chartJetPoint_comp_chartPoint' :
    chartJetPoint ρ F a φ ψ ≫ chartPoint' ρ F a =
      baseMap k ψ ≫ (chartRows ρ F hl a).baseLattice := by
  rw [← chartProduct_baseLattice ρ F hl a, chartJetPoint_eq_comp, Category.assoc,
      Iso.inv_hom_id_assoc,
    prod.lift_snd_assoc]

include hl in
/-- The root of the point. -/
theorem chartJetPoint_snd :
    chartJetPoint ρ F a φ ψ ≫ prod.snd = baseMap k (ψ.comp (Polynomial.aeval (R := k) X)) := by
  have h := congrArg (· ≫ prod.snd) (chartJetPoint_comp_chartPoint' ρ F hl a φ ψ)
  simp only [Category.assoc, chartPoint', prod.map_snd, Category.comp_id,
    FrameRows.baseLattice, prod.lift_snd, baseMap_comp_baseMap] at h
  exact h

/-- The point of the chart under it. -/
theorem chartJetPoint_chartPoint :
    chartJetPoint ρ F a φ ψ ≫ prod.fst ≫ prod.snd =
      baseMap k (MvPolynomial.aeval (R := k) (chartCoordinates ρ F ψ)) := by
  have := isIso_lineProduct k (ChartRing ρ (cellColumns F l N))
  have h : (chartProduct (N := N) ρ F (l := l) a).hom ≫ prod.snd ≫
      lineProduct k (ChartRing ρ (cellColumns F l N)) ≫ prod.fst = prod.fst ≫ prod.snd :=
    productChart_snd_fst
  rw [chartJetPoint_eq_comp, Category.assoc, ← h, Iso.inv_hom_id_assoc, prod.lift_snd_assoc,
      lineProduct,
    prod.lift_fst, baseMap_comp_baseMap]
  exact congrArg (baseMap k) (MvPolynomial.algHom_ext fun v => by
    simp [chartCoordinates])

/-- The closed point under it is the point of its coordinates. -/
theorem chartJetPoint_chartHom :
    (chartJetPoint ρ F a φ ψ ≫ prod.fst ≫ prod.snd ≫
        chartHom ρ (cellColumns_injective F l N) (cellFrame F N)).left (IsLocalRing.closedPoint k) =
      ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)
        (MvPolynomial.pointToPoint (chartCoordinates ρ F ψ)) := by
  rw [reassoc_of% (chartJetPoint_chartPoint ρ F a φ ψ)]
  change ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)
    ((Spec.map (CommRingCat.ofHom _)) (IsLocalRing.closedPoint k)) = _
  exact congrArg _ (MatrixRealisation.aeval_closedPoint ρ _)

include hl in
/-- The first part of the graph at a point. -/
theorem chartJetPoint_chartGraph_fst {T : Over (Spec (CommRingCat.of k))}
    (q : graphAmbient ρ a (N + a) ⟶ T) :
    chartJetPoint ρ F a φ ψ ≫ chartGraph ρ F hl a ≫ prod.fst ≫ q =
      prod.lift (Y := baseOver k (ChartRing ρ (cellColumns F l N))[X]) (jetBasePoint a φ)
        (baseMap k ψ) ≫ (chartRows ρ F hl a).jetFamily ≫ prod.fst ≫ q := by
  exact inv_comp_graph_fst rfl (chartJetPoint_eq_comp ρ F a φ ψ) (chartGraph_eq_comp ρ F hl a)
    HEq.rfl (chartRows ρ F hl a).graphMap_fst HEq.rfl q

include hl in
/-- **The graph at a point whose frame is that of a loop is twisted.** -/
theorem isPointOf_chartJetPoint {η : ArcGroup k H k} (hη : ArcGroup.jetPoint η (2 * a) = φ)
    (j : Fin ρ.count)
    (hM : frameWindow (((X : k[X]) ^ N) ^ 2) (2 * N)
        ((weightPolynomial ρ F hl j).map (Polynomial.map (MvPolynomial.eval
          (chartCoordinates ρ F ψ)))) =
      Submodule.span k (Set.range ((ρ.pointMatrix (cellColumns F l N) (chartCoordinates ρ F ψ) j *
        (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).submatrix id ULift.up).row)) :
    IsPointOf (chartJetPoint ρ F a φ ψ ≫ chartGraph ρ F hl a ≫ prod.fst ≫
        graphProj ρ a (N + a) j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))).left
      (Grassmannian.orth (twistedGraph ρ a (N + a) N j (ψ X)
        ((weightPolynomial ρ F hl j).map (Polynomial.map (MvPolynomial.eval
          (chartCoordinates ρ F ψ)))) η)) := by
  classical
  have e := chartJetPoint_chartGraph_fst ρ F hl a φ ψ
    (graphProj ρ a (N + a) j ≫ graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a)))
  rw [e]
  set u := chartCoordinates ρ F ψ
  set G := chartRows ρ F hl a
  let M : Matrix (Fin (G.rank j)) (Fin (ρ.size j) × Fin (2 * N)) k := (G.lattice j).map ψ
  let D : Matrix (Fin (ρ.size j) × Fin (2 * N)) (Fin (G.rank j)) k := (G.coords j).map ψ
  have hD : M * D = 1 := by
    rw [← Matrix.map_mul, G.lattice_mul_coords, Matrix.map_one _ (map_zero _) (map_one _)]
  have hψC : ⇑ψ ∘ ⇑(Polynomial.C : ChartRing ρ (cellColumns F l N) →+* _) = MvPolynomial.eval u :=
    funext (apply_C_eq_eval ρ F ψ)
  have hMe : M = (ρ.pointMatrix (cellColumns F l N) u j *
      (cellFrame F N j : Matrix (ρ.Slots j N) (ρ.Slots j N) k)).submatrix id ULift.up := by
    simp only [M, G, chartRows, Matrix.map_map, hψC]
    rw [← map_chartFrame]
    rfl
  have hB : (G.frame j).map (Polynomial.map ψ.toRingHom) =
      (weightPolynomial ρ F hl j).map (Polynomial.map (MvPolynomial.eval u)) := by
    refine Matrix.ext fun b c => ?_
    simp only [G, chartRows, Matrix.map_apply, Polynomial.map_map]
    exact congrArg (fun f => Polynomial.map f _) (RingHom.ext (apply_C_eq_eval ρ F ψ))
  have hrange : LinearMap.range M.vecMulLinear = frameWindow (((X : k[X]) ^ N) ^ 2) (2 * N)
      ((weightPolynomial ρ F hl j).map (Polynomial.map (MvPolynomial.eval u))) := by
    rw [range_vecMulLinear, hM, hMe]
    rfl
  have h := G.isPointOf_jetFamily (A := k) (φ := φ) (ψ := ψ)
    (x := (prod.lift (Y := baseOver k (ChartRing ρ (cellColumns F l N))[X]) (jetBasePoint a φ)
      (baseMap k ψ)).left)
    (congrArg Over.Hom.left (prod.lift_fst (Y := baseOver k (ChartRing ρ (cellColumns F l N))[X])
      (baseMap k φ) (baseMap k ψ)))
    (congrArg Over.Hom.left (prod.lift_snd (Y := baseOver k (ChartRing ρ (cellColumns F l N))[X])
      (baseMap k φ) (baseMap k ψ))) j
  rw [← Over.comp_left] at h
  rw [orth_twistedGraph ρ hD hrange η, hη]
  have hroot : ψ G.root = ψ X := rfl
  have himage : (G.image j).map ψ = (sliceRows (Polynomial.monic_X_pow N)
      (monic_rootPolynomial (ψ X) a) N a
      ((weightPolynomial ρ F hl j).map (Polynomial.map (MvPolynomial.eval u))) M D).submatrix
        Equiv.ulift Equiv.ulift := by
    rw [FrameRows.image, ← Matrix.submatrix_map]
    refine congrArg (fun A : Matrix _ _ k => A.submatrix _ _) ?_
    refine (map_sliceRows ψ.toRingHom (Polynomial.monic_X_pow N) (monic_rootPolynomial G.root a)
      (G.frame j) (G.lattice j) (G.coords j)).trans ?_
    simp only [hB]
    congr 1 <;> simp [rootPolynomial, G, chartRows, Polynomial.map_pow]
  have hupper : (G.upper j).map ψ = (sliceUpper (Polynomial.monic_X_pow N)
      (rootPolynomial (ψ X) a) N a M D).submatrix id Equiv.ulift := by
    rw [FrameRows.upper, ← Matrix.submatrix_map]
    refine congrArg (fun A : Matrix _ _ k => A.submatrix _ _) ?_
    refine (map_sliceUpper ψ.toRingHom (Polynomial.monic_X_pow N) (monic_rootPolynomial G.root a)
      (G.lattice j) (G.coords j)).trans ?_
    congr 1 <;> simp [rootPolynomial, G, chartRows, Polynomial.map_pow]
  rw [hroot, himage, hupper] at h
  exact h

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hl hG in
/-- **Over the point of a loop the graphs are twisted graphs of loops.** -/
theorem isTwistedLoopGraph_chartJetPoint {γ : LoopGroup k H k} (hγ : ρ.IsBounded N γ)
    (hu : ρ.loopClosedPoint N γ = ρ.frameChart N k (cellColumns_injective F l N) (cellFrame F N)
      (MvPolynomial.pointToPoint (chartCoordinates ρ F ψ))) :
    IsTwistedLoopGraph ρ a (N + a) N (ψ X)
      (chartJetPoint ρ F a φ ψ ≫ chartGraph ρ F hl a ≫ prod.fst) := by
  have := hG.1
  obtain ⟨η, hη⟩ := ArcGroup.exists_jetPoint_eq φ
  obtain ⟨y, hy, hyN, -, hB⟩ := exists_loop_weightPolynomial ρ F hG hl _ hγ hu
  refine ⟨y, hy, hyN, η, fun j => ⟨_, (hB j).1, ?_⟩⟩
  simpa only [Category.assoc] using isPointOf_chartJetPoint ρ F hl a φ ψ hη j (hB j).2

include hl hG in
/-- **A twisted graph of a loop with point in the chart is a graph of the chart.** -/
theorem exists_chartJetPoint_eq {y : LoopGroup k H k} (hy : y ∈ polynomialLoops k H)
    (hyN : ρ.IsBounded N y) (hmem : ρ.loopClosedPoint N y ∈ cellOpen F l N) (s : k)
    (η : ArcGroup k H k) (x : baseOver k k ⟶ graphAmbient ρ a (N + a))
    (hx : ∀ j, ∃ B, scaledFrame N B = ρ.matrix y j ∧
      IsPointOf (x ≫ graphProj ρ a (N + a) j ≫
          graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))).left
        (Grassmannian.orth (twistedGraph ρ a (N + a) N j s B η))) :
    ∃ φ ψ, chartJetPoint ρ F a φ ψ ≫ chartGraph ρ F hl a ≫ prod.fst = x ∧ ψ X = s ∧
      (chartJetPoint ρ F a φ ψ ≫ prod.fst ≫ prod.snd ≫
          chartHom ρ (cellColumns_injective F l N) (cellFrame F N)).left
        (IsLocalRing.closedPoint k) = ρ.loopClosedPoint N y := by
  obtain ⟨u, hu⟩ := ρ.exists_eq_frameChart_pointToPoint (cellColumns_injective F l N)
    (cellFrame F N) (ρ.isClosed_loopClosedPoint y) hmem
  obtain ⟨y', hy', -, ⟨η₀, he⟩, hB⟩ := exists_loop_weightPolynomial ρ F hG hl u hyN hu
  obtain ⟨η₁, hη₁⟩ := exists_twistedGraph_eq ρ hy hy' he a N s η
  let ψ : (ChartRing ρ (cellColumns F l N))[X] →ₐ[k] k :=
    ((Polynomial.aeval s).restrictScalars k).comp
      (Polynomial.mapAlgHom (MvPolynomial.aeval (R := k) u))
  have hψu : chartCoordinates ρ F ψ = u := funext fun v => by
    simp [ψ, chartCoordinates]
  refine ⟨ArcGroup.jetPoint η₁ (2 * a), ψ, graphAmbient_hom_ext ρ fun j => ?_, by simp [ψ], ?_⟩
  · have := isOpenImmersion_graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))
    have : Mono (graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))) := Over.mono_of_mono_left _
    rw [← cancel_mono (graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a)))]
    obtain ⟨B, hBy, hp⟩ := hx j
    refine Over.OverMorphism.ext (IsPointOf.unique ?_ (by simpa only [Category.assoc] using hp))
    have h := isPointOf_chartJetPoint ρ F hl a _ ψ (η := η₁) rfl j (by rw [hψu]; exact (hB j).2)
    rw [show ψ X = s by simp [ψ]] at h
    rw [hη₁ j B _ hBy ((hψu.symm ▸ (hB j).1) :)]
    simpa only [Category.assoc] using h
  · rw [chartJetPoint_chartHom, hψu, hu]

end SatakePackage.LanglandsSatake

end
