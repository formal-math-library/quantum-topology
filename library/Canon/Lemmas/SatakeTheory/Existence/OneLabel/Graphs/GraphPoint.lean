import Canon.Lemmas.LanglandsSatake.Graph.LoopValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphKernel
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.LocalPoint
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelPoints

/-!
# Graphs of loops over algebras

A loop of level `N` over an algebra has a graph between the windows of levels `a` and `b ≥ a + N`,
a point of the graph ambient.  The lattice of this point is that of the loop, graphs compose as
loops multiply, and the graph of `g` carries the lattice of `h` to that of `g h`.

## Main definitions and results

* `SatakeTheory.OneLabel.graphPointOver`: the graph of a loop.
* `SatakeTheory.OneLabel.graphPointOver_graphComp`, `SatakeTheory.OneLabel.graphPointOver_graphAct`,
  `SatakeTheory.OneLabel.graphPointOver_graphLattice`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake Grassmannian
  Opposite
open scoped LaurentSeries Matrix

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {N N' M a b c : ℕ} {R : CommAlgCat.{u} k} {g h : LoopGroup k H R}

theorem HasLevel.exists_graphFactor (hg : HasLevel ρ N g) (hab : a + N ≤ b) (j : Fin ρ.count) :
    ∃ z : (algSpec (.of k)).obj (op R) ⟶ graphFactor k (ρ.Slots j a) (ρ.Slots j b),
      IsLocalPoint (graphKernel a b (ρ.matrix g j)) (z ≫ graphFactorι k _ _).left := by
  have hloc (p : PrimeSpectrum R) : ∃ f ∉ p.asIdeal,
      ∃ z : Spec (.of (Localization.Away f)) ⟶ (latticeFactor k (ρ.Slots j a ⊕ ρ.Slots j b)).left,
        IsPointOf z (extendSubmodule (Localization.Away f) (graphKernel a b (ρ.matrix g j))) ∧
          ∀ q, z q ∈ graphOpens k (ρ.Slots j a) (ρ.Slots j b) := by
    obtain ⟨f, hf, d, X, D, hD, e⟩ := exists_graphMatrix (hg.1 j) (hg.2 j) (matrix_mul_inv ρ g j)
      (matrix_inv_mul ρ g j) hab p
    obtain ⟨z, hz⟩ := exists_isPointOf_ker (k := k) (matrixGraph X D hD).matrix_mul_eq_one
    exact ⟨f, hf, z, e ▸ hz, hz.mem_graphOpens _⟩
  obtain ⟨z, hz⟩ := exists_isLocalPoint fun p => by
    obtain ⟨f, hf, z, hz, -⟩ := hloc p
    exact ⟨f, hf, z, hz⟩
  refine ⟨liftGraphFactor (Over.homMk z hz.comp_hom) fun p => ?_, ?_⟩
  · obtain ⟨f, hf, w, hw, hopen⟩ := hloc p
    obtain ⟨q, rfl⟩ := exists_comap_eq p hf
    have := hopen q
    rwa [← hz.comp_eq hw] at this
  · rw [liftGraphFactor_comp]
    exact hz

/-- The graph of a loop, a point of the graph ambient. -/
def graphPointOver (hg : HasLevel ρ N g) (hab : a + N ≤ b) :
    (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b :=
  Pi.lift fun j => (hg.exists_graphFactor hab j).choose

theorem isLocalPoint_graphPointOver (hg : HasLevel ρ N g) (hab : a + N ≤ b) (j : Fin ρ.count) :
    IsLocalPoint (graphKernel a b (ρ.matrix g j))
      ((graphPointOver hg hab ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left := by
  rw [show graphPointOver hg hab ≫ graphProj ρ a b j = _ from Pi.lift_π _ _]
  exact (hg.exists_graphFactor hab j).choose_spec

/-- Points of the graph ambient with the same equations agree. -/
theorem graphAmbient_hom_ext_of_isLocalPoint
    {x y : (algSpec (.of k)).obj (op R) ⟶ graphAmbient ρ a b}
    {W : ∀ j, Submodule R (ρ.Slots j a ⊕ ρ.Slots j b → R)}
    (hx : ∀ j, IsLocalPoint (W j) ((x ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left)
    (hy : ∀ j, IsLocalPoint (W j) ((y ≫ graphProj ρ a b j) ≫ graphFactorι k _ _).left) : x = y := by
  refine graphAmbient_hom_ext ρ fun j => Over.OverMorphism.ext ?_
  have := isOpenImmersion_graphFactorι k (ρ.Slots j a) (ρ.Slots j b)
  exact (cancel_mono (graphFactorι k (ρ.Slots j a) (ρ.Slots j b)).left).1 ((hx j).unique (hy j))

theorem HasLevel.mul (hg : HasLevel ρ N g) (hh : HasLevel ρ N' h) : HasLevel ρ (N' + N) (g * h) :=
  ⟨fun j => matrix_mul ρ g h j ▸ HasPoles.mul (hg.1 j) (hh.1 j), fun j => by
    rw [mul_inv_rev, matrix_mul, add_comm]
    exact HasPoles.mul (hh.2 j) (hg.2 j)⟩

/-- **Graphs compose as loops multiply.** -/
theorem graphPointOver_graphComp (hg : HasLevel ρ N g) (hh : HasLevel ρ N' h)
    (hgh : HasLevel ρ M (g * h)) (hbc : b + N ≤ c) (hab : a + N' ≤ b) (hac : a + M ≤ c) :
    prod.lift (graphPointOver hg hbc) (graphPointOver hh hab) ≫ graphComp ρ a b c =
      graphPointOver hgh hac := by
  refine graphAmbient_hom_ext_of_isLocalPoint (fun j => ?_) (isLocalPoint_graphPointOver hgh hac)
  have e : (prod.lift (graphPointOver hg hbc) (graphPointOver hh hab) ≫ graphComp ρ a b c) ≫
      graphProj ρ a c j = prod.lift (graphPointOver hg hbc ≫ graphProj ρ b c j)
        (graphPointOver hh hab ≫ graphProj ρ a b j) ≫ compHom k _ _ _ := by
    rw [Category.assoc, graphComp_proj, prod.lift_map_assoc]
  rw [e, matrix_mul,
    ← relationComp_graphKernel (hh.1 j) (hh.2 j) (matrix_mul_inv ρ h j) (hg.1 j) hab hbc]
  exact IsLocalPoint.compHom (isLocalPoint_graphPointOver hg hbc j)
    (isLocalPoint_graphPointOver hh hab j)

/-- **The graph of a loop carries the lattice of another to that of the product.** -/
theorem graphPointOver_graphAct (hg : HasLevel ρ N g) (hh : HasLevel ρ a h)
    (hgh : HasLevel ρ b (g * h)) (hab : a + N ≤ b) :
    prod.lift (graphPointOver hg hab) (loopPointOver hh) ≫ graphAct ρ a b = loopPointOver hgh := by
  refine latticeAmbient_hom_ext ρ fun j => Over.OverMorphism.ext ?_
  have e : (prod.lift (graphPointOver hg hab) (loopPointOver hh) ≫ graphAct ρ a b) ≫
      latticeProj ρ b j = prod.lift (graphPointOver hg hab ≫ graphProj ρ a b j)
        (loopPointOver hh ≫ latticeProj ρ a j) ≫ imageHom k _ _ := by
    rw [Category.assoc, graphAct_proj, prod.lift_map_assoc]
  have hW : relationImage (graphKernel a b (ρ.matrix g j)) (windowKernel ρ a h j) =
      windowKernel ρ b (g * h) j := Submodule.ext fun η => by
    rw [mem_relationImage_graphKernel (hg.1 j) (hh.1 j) (hh.2 j) (matrix_mul_inv ρ h j) hab
      (fun ζ => hh.1.mem_windowKernel_iff), hgh.1.mem_windowKernel_iff, matrix_mul]
  rw [e]
  have key := IsLocalPoint.imageHom (isLocalPoint_graphPointOver hg hab j)
    (h := loopPointOver hh ≫ latticeProj ρ a j)
    ((isLatticePoint_windowPoint hh).isLocalPoint hh.projective j)
  rw [hW] at key
  exact key.unique ((isLatticePoint_windowPoint hgh).isLocalPoint hgh.projective j)

section Origin

variable {j : Fin ρ.count}

theorem hasLevel_one (N : ℕ) : HasLevel ρ N (1 : LoopGroup k H R) := by
  have h : HasPoleOrder ρ N (1 : LoopGroup k H R) := fun j c d i hi => by
    rw [matrix_one, Matrix.one_apply]
    split
    · exact HahnSeries.coeff_single_of_ne (by omega)
    · rfl
  exact ⟨h, inv_one (G := LoopGroup k H R) ▸ h⟩

variable (ρ j a) in
/-- The equations of the trivial lattice in a window: the coefficients in degrees at least zero. -/
def originKernel (R : Type u) [CommRing R] : Submodule R (ρ.Slots j a → R) where
  carrier := {v | ∀ p, a ≤ p.down.2.1 → v p = 0}
  add_mem' hv hw p hp := by rw [Pi.add_apply, hv p hp, hw p hp, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r v hv p hp := by rw [Pi.smul_apply, hv p hp, smul_zero]

theorem windowKernel_one : windowKernel ρ a (1 : LoopGroup k H R) j = originKernel ρ a j R := by
  ext v
  rw [(hasLevel_one a).1.mem_windowKernel_iff]
  simp only [matrix_one, Matrix.one_mulVec]
  refine ⟨fun h p hp => ?_, fun h f hf => Finset.sum_eq_zero fun p _ => ?_⟩
  · have hf : bandVec R (-a) p ∈ orderGE R (ρ.size j) 0 := fun c i hi => by
      rw [bandVec, Pi.single_apply]
      split
      · exact HahnSeries.coeff_single_of_ne (by omega)
      · rfl
    simpa [band_bandVec] using h _ hf
  · by_cases hp : a ≤ p.down.2.1
    · rw [h p hp, mul_zero]
    · exact mul_eq_zero_of_left (hf _ _ (by omega)) _

theorem orth_window_one : orth (ρ.window a (1 : LoopGroup k H k) j) = originKernel ρ a j k := by
  have hone : ρ.matrix (1 : LoopGroup k H k) j = 1 := matrix_one ρ j
  ext v
  rw [mem_orth]
  have hgen (bi : Fin (ρ.size j) × ℕ) (p : ρ.Slots j a) :
      (ρ.matrix (1 : LoopGroup k H k) j p.down.1 bi.1).coeff ((p.down.2.1 : ℤ) - a - bi.2) =
        if p.down.1 = bi.1 ∧ p.down.2.1 = a + bi.2 then 1 else 0 := by
    rw [hone, Matrix.one_apply]
    by_cases h : p.down.1 = bi.1
    · rw [if_pos h, HahnSeries.coeff_one]
      simp only [h, true_and]
      split_ifs <;> first | rfl | omega
    · rw [if_neg h, if_neg fun h' => h h'.1, HahnSeries.coeff_zero]
  refine ⟨fun h p hp => ?_, fun h w hw => ?_⟩
  · refine Eq.trans ?_ (h _ (Submodule.subset_span ⟨(p.down.1, p.down.2.1 - a), rfl⟩))
    rw [dotProduct, Finset.sum_eq_single p (fun q _ hq => ?_) fun h => (h (Finset.mem_univ p)).elim]
    · refine Eq.trans ?_ (congrArg (v p * ·) (hgen _ p)).symm
      simp only
      rw [if_pos ⟨trivial, by omega⟩, mul_one]
    · refine (congrArg (v q * ·) (hgen _ q)).trans ?_
      simp only
      rw [if_neg fun h' => hq (ULift.ext _ _ (Prod.ext h'.1 (Fin.ext (by omega)))), mul_zero]
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨bi, rfl⟩ := hw
      refine Finset.sum_eq_zero fun p _ => (congrArg (v p * ·) (hgen _ p)).trans ?_
      split
      · rw [h p (by omega), zero_mul]
      · rw [mul_zero]
    | zero => exact dotProduct_zero v
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul r x _ hx => rw [dotProduct_smul, hx, smul_zero]

theorem extendSubmodule_originKernel (R : Type u) [CommRing R] [Algebra k R] :
    extendSubmodule R (originKernel ρ a j k) = originKernel ρ a j R := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv => ?_
  · rintro _ ⟨v, hv, rfl⟩ p hp
    rw [vectorMap_apply, hv p hp, map_zero]
  · rw [pi_eq_sum_univ' v]
    refine sum_mem fun p _ => ?_
    by_cases hp : a ≤ p.down.2.1
    · rw [hv p hp, zero_smul]
      exact zero_mem _
    · have e : (Pi.single p 1 : ρ.Slots j a → R) = vectorMap R (Pi.single p (1 : k)) :=
        funext fun i => by simp [Pi.single_apply, apply_ite (algebraMap k R)]
      refine Submodule.smul_mem _ _ (e ▸ vectorMap_mem_extendSubmodule fun q hq => ?_)
      exact Pi.single_eq_of_ne (by rintro rfl; exact hp hq) 1

/-- The constant map to the trivial lattice is the point of the trivial loop. -/
theorem originMap_eq_loopPointOver : originMap ρ ((algSpec (.of k)).obj (op R)) a =
    loopPointOver (hasLevel_one (R := R) a) := by
  refine latticeAmbient_hom_ext ρ fun j => Over.OverMorphism.ext ?_
  have h := (isPointOf_subspacePoint (k := k) (ρ.window a (1 : LoopGroup k H k) j)
    (ρ.finrank_window_lt a 1 j)).map R
  rw [orth_window_one, extendSubmodule_originKernel, ← windowKernel_one] at h
  refine Eq.trans (congrArg Over.Hom.left ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (loopPoint_factor ρ a 1 j)))) ((isLocalPoint_of_isPointOf h).unique
      ((isLatticePoint_windowPoint (hasLevel_one a)).isLocalPoint (hasLevel_one a).projective j))

end Origin

/-- **The lattice of the graph of a loop is that of the loop.** -/
theorem graphPointOver_graphLattice (hg : HasLevel ρ N g) (hg' : HasLevel ρ b g) (hab : a + N ≤ b) :
    graphPointOver hg hab ≫ graphLattice ρ a b = loopPointOver hg' := by
  have h := graphPointOver_graphAct hg (hasLevel_one a) ((mul_one g).symm ▸ hg') hab
  rw [graphLattice, ← Category.assoc, prod.comp_lift, Category.comp_id, comp_originMap,
    originMap_eq_loopPointOver, h]
  congr 1
  exact mul_one g

end SatakeTheory.OneLabel

end
