import Canon.Lemmas.LanglandsTheory.LoopPosition.Cartan
import Canon.Lemmas.LanglandsSatake.Graph.RightAction
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphPoint
import Canon.Lemmas.SatakeTheory.PointWindow.LandedWindows

/-!
# The graphs of loops lie in the locus of loop graphs

The graph of a loop over an algebra is a family of points of the closure of the graphs of the loops
over the ground field.  At a point of the algebra the loop is by the Cartan decomposition a product
of two arcs and of the value of a cocharacter, which comes from the ground field.

## Main results

* `SatakeTheory.OneLabel.graphPointOver_pointsMap`: graphs over another algebra.
* `SatakeTheory.OneLabel.graphPointOver_toLoopGroup`: the graph of an arc is that of its jet.
* `SatakeTheory.OneLabel.range_graphPointOver_subset`: graphs lie in the locus.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake Grassmannian
  HopfAlgebra Opposite
open LaurentSeries (mapCoeffAlgHom coeff_mapCoeffAlgHom)
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

section Series

variable {R S : Type u} [CommRing R] [CommRing S] {n L L' a b : ℕ}

/-- The coefficients of the images of the vectors `tⁱ e_c`. -/
theorem band_mulVec_bandVec (G : Matrix (Fin n) (Fin n) R⸨X⸩) (m m' : ℤ)
    (p : ULift.{u} (Fin n × Fin L)) (q : ULift.{u} (Fin n × Fin L')) :
    band L' m' (G *ᵥ bandVec R m p) q =
      (G q.down.1 p.down.1).coeff (q.down.2 + m' - (p.down.2 + m)) := by
  rw [band_apply, bandVec, Matrix.mulVec_single]
  change (G q.down.1 p.down.1 * HahnSeries.single _ 1).coeff _ = _
  rw [← sub_add_cancel ((q.down.2 : ℤ) + m') (p.down.2 + m), HahnSeries.coeff_mul_single_add,
    mul_one, sub_add_cancel]

/-- The rows of a graph over another ring. -/
theorem graphRows_map {G : Matrix (Fin n) (Fin n) R⸨X⸩} {E : Matrix (Fin n) (Fin n) S⸨X⸩}
    {f : R →+* S} (h : ∀ c d i, (E c d).coeff i = f ((G c d).coeff i)) :
    (graphRows a b G).map f = graphRows a b E := by
  rw [graphRows, graphRows, Matrix.fromBlocks_map, Matrix.map_one _ (map_zero f) (map_one f),
    Matrix.map_zero _ (map_zero f)]
  congr 1
  · ext p q
    rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, band_mulVec_bandVec,
      band_mulVec_bandVec, h]
  · ext p q
    rw [Matrix.map_apply, bandMatrix, bandMatrix, Matrix.of_apply, Matrix.of_apply,
      band_mulVec_bandVec, band_mulVec_bandVec, h]

/-- The equations of the graph of a matrix without poles. -/
theorem graphKernel_of_hasPoles_zero {G : Matrix (Fin n) (Fin n) R⸨X⸩} (hG : HasPoles 0 G)
    {C : Matrix (ULift.{u} (Fin n × Fin (2 * a))) (ULift.{u} (Fin n × Fin (2 * a))) R}
    (hC : ∀ p q, C p q = (G q.down.1 p.down.1).coeff ((q.down.2 : ℤ) - p.down.2)) :
    graphKernel a a G = LinearMap.ker (Matrix.fromCols 1 C).mulVecLin := by
  have e : graphRows a a G = Matrix.fromBlocks 1 C 0 0 := by
    rw [graphRows]
    congr 1
    · ext p q
      rw [Matrix.of_apply, band_mulVec_bandVec, hC]
      congr 1
      ring
    · ext p q
      rw [bandMatrix, Matrix.of_apply, band_mulVec_bandVec]
      exact hG _ _ _ (by have := q.down.2.2; omega)
  ext v
  rw [graphKernel, e, LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply,
    Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Matrix.fromCols_mulVec, Matrix.zero_mulVec,
    Matrix.zero_mulVec, add_zero, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  exact and_iff_left rfl

end Series

section Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b N : ℕ}

/-- The equations of the graph of a loop over the ground field. -/
theorem graphKernel_eq_orth {g : LoopGroup k H k} (hg : HasLevel ρ N g) (hab : a + N ≤ b)
    (j : Fin ρ.count) : graphKernel a b (ρ.matrix g j) = orth (graphWindow ρ a b g j) := by
  ext v
  have e (P) : v ⬝ᵥ graphMap ρ a b g j P =
      graphForm a b (RingHom.id k) (ρ.matrix g j) v P := by
    conv_lhs => rw [← Sum.elim_comp_inl_inr v]
    refine (sumElim_dotProduct_sumElim _ _ _ _).trans ?_
    rw [dotProduct_comm, dotProduct_comm (v ∘ Sum.inr)]
    rfl
  rw [mem_graphKernel_iff (hg.1 j) hab, mem_orth]
  constructor
  · rintro h _ ⟨P, hP, rfl⟩
    exact (e P).trans (h P hP)
  · exact fun h P hP => (e P).symm.trans (h _ ⟨P, hP, rfl⟩)

/-- **The graph of a loop over the ground field** is its point of the graph ambient. -/
theorem graphPointOver_eq_graphPoint {M : ℕ} {g : LoopGroup k H k} (hg : HasLevel ρ N g)
    (hg' : ρ.IsBounded M g) (h : a + N ≤ a + M) :
    graphPointOver (R := CommAlgCat.of k k) hg h = graphPoint ρ a M g hg' :=
  graphAmbient_hom_ext_of_isLocalPoint (isLocalPoint_graphPointOver (R := CommAlgCat.of k k) hg h)
    fun j => by
      rw [graphKernel_eq_orth hg h j]
      have e : (graphPoint ρ a M g hg' ≫ graphProj ρ a (a + M) j) ≫ graphFactorι k _ _ = _ :=
        (Category.assoc _ _ _).trans (graphPoint_factor ρ g hg' j)
      exact isLocalPoint_of_isPointOf ((congrArg (fun z => IsPointOf z.left _) e).mpr
        (isPointOf_subspacePoint _ _))

end Field

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {a b N : ℕ} {R S : CommAlgCat.{u} k} {g : LoopGroup k H R}

/-- **The graph of a loop is natural in the algebra.** -/
theorem graphPointOver_pointsMap (hg : HasLevel ρ N g) (hab : a + N ≤ b) (f : R ⟶ S) :
    (algSpec (.of k)).map f.op ≫ graphPointOver hg hab = graphPointOver (hg.map f.hom) hab := by
  refine graphAmbient_hom_ext_of_isLocalPoint (fun j => ?_) (isLocalPoint_graphPointOver _ hab)
  let _ : Algebra R S := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have h := (isLocalPoint_graphPointOver hg hab j).map S
  have e : (graphRows a b (ρ.matrix g j)).map (algebraMap R S) =
      graphRows a b (ρ.matrix (pointsMap k H (mapCoeffAlgHom f.hom) g) j) :=
    graphRows_map fun c d i => coeff_mapCoeffAlgHom _ _ _
  rw [extendSubmodule_graphKernel (hg.1 j) (hg.2 j) (matrix_mul_inv ρ g j) (matrix_inv_mul ρ g j)
    hab, e] at h
  exact h

/-- **The graph of an arc is that of its jet.** -/
theorem graphPointOver_toLoopGroup (u : ArcGroup k H R)
    (h : HasLevel ρ 0 (ArcGroup.toLoopGroup k H R u)) :
    (graphPointOver h (le_refl a)).left = Spec.map (CommRingCat.ofHom
      (ArcGroup.jetPoint u (2 * a)).toRingHom) ≫ (jetGraph ρ a).left := by
  let x : (algSpec (.of k)).obj (op R) ⟶ affineJetScheme k H (2 * a) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (ArcGroup.jetPoint u (2 * a)).toRingHom)) (by
      refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
      ext c
      exact (ArcGroup.jetPoint u (2 * a)).commutes c)
  refine congrArg Over.Hom.left (graphAmbient_hom_ext_of_isLocalPoint (y := x ≫ jetGraph ρ a)
    (isLocalPoint_graphPointOver h _) fun j => ?_)
  rw [graphKernel_of_hasPoles_zero (h.1 j)
    (C := (ρ.jetMatrix j a).map (ArcGroup.jetPoint u (2 * a))) fun p q => ?_]
  · have := isPointOf_jetGraph (ρ := ρ) (ArcGroup.jetPoint u (2 * a)) j
    refine isLocalPoint_of_isPointOf ?_
    exact this
  · rw [Matrix.map_apply, MatrixRealisation.jetMatrix, Matrix.of_apply]
    split
    · rename_i hpq
      have hpq : p.down.2.1 ≤ q.down.2.1 := hpq
      rw [ArcGroup.jetPoint_coordinate u (by omega),
        ← LaurentSeries.coeff_coe_powerSeries, Nat.cast_sub hpq]
      rfl
    · rename_i hpq
      have hpq : ¬p.down.2.1 ≤ q.down.2.1 := hpq
      rw [map_zero, h.1 j _ _ _ (by omega)]

/-- Graphs of products of loops lie in the locus. -/
theorem graphPointOver_mul_mem [IsAlgClosed k] {N' M c : ℕ} {h : LoopGroup k H R}
    (hg : HasLevel ρ N g) (hh : HasLevel ρ N' h) (hgh : HasLevel ρ M (g * h)) (hbc : b + N ≤ c)
    (hab : a + N' ≤ b) (hac : a + M ≤ c) {x : ((algSpec (.of k)).obj (op R)).left}
    (h1 : (graphPointOver hg hbc).left x ∈ graphLocus ρ b c)
    (h2 : (graphPointOver hh hab).left x ∈ graphLocus ρ a b) :
    (graphPointOver hgh hac).left x ∈ graphLocus ρ a c := by
  rw [← graphPointOver_graphComp hg hh hgh hbc hab hac, Over.comp_left, Scheme.Hom.comp_apply]
  refine graphComp_mem_graphLocus ρ (by omega) (by omega) ?_ ?_
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_fst]
    exact h1
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, prod.lift_snd]
    exact h2

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H)
  (P : BorelTorus k H X)

include hH P

/-- Graphs of loops over a field extension lie in the locus. -/
theorem graphPointOver_mem_of_field {L : Type u} [Field L] [Algebra k L] {g : LoopGroup k H L}
    (hg : HasLevel ρ N g) (hab : a + N ≤ b)
    (q : ((algSpec (.of k)).obj (op (CommAlgCat.of k L))).left) :
    (graphPointOver (R := CommAlgCat.of k L) hg hab).left q ∈ graphLocus ρ a b := by
  have := hH.1
  obtain ⟨l, -, u, v, rfl⟩ := LanglandsTheory.exists_cartan_extension P L hH g
  have hlev (w : ArcGroup k H (CommAlgCat.of k L)) :
      HasLevel ρ 0 (ArcGroup.toLoopGroup k H (CommAlgCat.of k L) w) := by
    have := (hasLevel_one (ρ := ρ) 0).mul_toLoopGroup w
    rwa [one_mul] at this
  have harc (c) (w : ArcGroup k H (CommAlgCat.of k L)) :
      (graphPointOver (a := c) (hlev w) (le_refl c)).left q ∈ graphLocus ρ c c := by
    rw [graphPointOver_toLoopGroup]
    exact jetGraph_mem_graphLocus _
  let F : CommAlgCat.of k k ⟶ CommAlgCat.of k L := CommAlgCat.ofHom (Algebra.ofId k L)
  have et : pointsMap k H (mapCoeffAlgHom F.hom) (LanglandsTheory.loopTranslation P l k) =
      LanglandsTheory.loopTranslation P l L := by
    rw [LanglandsTheory.pointsMap_cocharacterUnitPoint]
    refine congrArg _ (Units.ext (HahnSeries.ext (funext fun i => ?_)))
    change algebraMap k L ((HahnSeries.single (1 : ℤ) (1 : k)).coeff i) =
      (HahnSeries.single (1 : ℤ) (1 : L)).coeff i
    by_cases hi : i = 1
    · rw [hi, HahnSeries.coeff_single_same, HahnSeries.coeff_single_same, map_one]
    · rw [HahnSeries.coeff_single_of_ne hi, HahnSeries.coeff_single_of_ne hi, map_zero]
  have htL : HasLevel ρ N (LanglandsTheory.loopTranslation P l L) := by
    have h := hg.mul_loops_mul (DiscChange.id (CommAlgCat.of k L)) u⁻¹ v⁻¹
    rw [DiscChange.loops_id, map_inv, map_inv] at h
    exact (congrArg (HasLevel ρ N) (by group)).mp h
  have ht : HasLevel ρ N (LanglandsTheory.loopTranslation P l k) :=
    HasLevel.of_injective (f := F.hom) (algebraMap k L).injective (by rw [et]; exact htL)
  have hmid : (graphPointOver (R := CommAlgCat.of k L) htL hab).left q ∈ graphLocus ρ a b := by
    have e (w : LoopGroup k H L) (hw : HasLevel ρ N w)
        (h : pointsMap k H (mapCoeffAlgHom F.hom) (LanglandsTheory.loopTranslation P l k) = w) :
        (algSpec (.of k)).map F.op ≫ graphPointOver (R := CommAlgCat.of k k) ht hab =
          graphPointOver (R := CommAlgCat.of k L) hw hab := by
      subst h
      exact graphPointOver_pointsMap ht hab F
    rw [← e _ htL et]
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
    have hM := isBounded_mono ρ (show N ≤ M by omega) (hasLevel_iff_isBounded.1 ht)
    rw [graphPointOver_eq_graphPoint ht hM hab]
    refine (coe_graphLocus ρ a M).ge (subset_closure ⟨⟨_, hM⟩, ?_⟩)
    exact congrArg (graphPoint ρ a M _ hM).left (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  have hut : HasLevel ρ N (ArcGroup.toLoopGroup k H (CommAlgCat.of k L) u *
      LanglandsTheory.loopTranslation P l L) := by
    have h := htL.mul_loops_mul (DiscChange.id (CommAlgCat.of k L)) u 1
    rwa [DiscChange.loops_id, map_one, mul_one] at h
  exact graphPointOver_mul_mem (R := CommAlgCat.of k L) hut (hlev v) hg hab le_rfl hab
    (graphPointOver_mul_mem (R := CommAlgCat.of k L) (hlev u) htL hut le_rfl hab hab (harc b u)
      hmid) (harc a v)

/-- **The graphs of loops lie in the locus of loop graphs.** -/
theorem range_graphPointOver_subset (hg : HasLevel ρ N g) (hab : a + N ≤ b) :
    Set.range (graphPointOver hg hab).left ⊆ graphLocus ρ a b := by
  rintro _ ⟨p, rfl⟩
  let L := (show PrimeSpectrum R from p).asIdeal.ResidueField
  let f : R ⟶ CommAlgCat.of k L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R L)
  let q : PrimeSpectrum L := IsLocalRing.closedPoint L
  have hq : ((algSpec (.of k)).map f.op).left q = p := PrimeSpectrum.ext ((congrArg
    (Ideal.comap (algebraMap R L)) (Ideal.eq_bot_of_prime (K := L) q.asIdeal)).trans
      (Ideal.ker_algebraMap_residueField _))
  have h := graphPointOver_mem_of_field hH P (hg.map f.hom) hab q
  rw [← graphPointOver_pointsMap] at h
  rw [← hq]
  exact h

end SatakeTheory.OneLabel

end
