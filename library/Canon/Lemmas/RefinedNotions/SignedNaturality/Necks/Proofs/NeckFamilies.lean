/-
The families of circles of a long neck.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.MultiDiagrams
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.JoinedFamilies
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.PairChart
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Tori
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelGenerators
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TorusLimit
import Canon.Lemmas.FurtherProofs.NeckTriangles.TorusDiagram

/-!
# The circles of a long neck

The families of circles of a long neck are the images of those of the surface and of the circles of
the torus.  The map of the neck on pairs carries the tori to the tori.  At the tuples with no point
near the centre it glues, so its derivative is complex linear.

## Main results

* `RefinedNotions.SignedNecks.isComplexAt_outer`: the derivative at the outer tuples.
* `RefinedNotions.SignedNecks.areJoined_neck`, `RefinedNotions.SignedNecks.areJoined_neck_comp`: the
  families of a long neck, also in other orders.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerTheory.TorusTwist (pointDiffeo pointDiffeo_mk dPoint mfderiv_pointDiffeo_smul)
open scoped Manifold ContDiff NNReal

noncomputable section

namespace RefinedNotions.SignedNecks

/-- A glued tuple with the new point last. -/
theorem gluePoint_mk_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {d : ℕ}
    {e : OpenPartialHomeomorph X Y} {q : Fin d → X} {p : Y} {y : Fin (d + 1) → Y}
    (h : ∀ k, y (Fin.castSucc k) = e (q k)) (hp : y (Fin.last d) = p) :
    gluePoint e (SymmetricProductSpace.mk q, p) = SymmetricProductSpace.mk y := by
  refine (gluePoint_mk _ _).trans ((SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨finRotate (d + 1), funext fun k => ?_⟩)
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp [hp]
  · simp [Fin.coeSucc_eq_succ, h]

/-- The circles of the torus, as families of one circle, cross. -/
theorem areCrossing_torus {n : ℕ} (hn : 2 ≤ n) {δ : Fin n → Circle → AngleTorus}
    (hδ : IsTorusSystem δ) : AreCrossing fun i (_ : Fin 1) => δ i :=
  areCrossing_curve (torusMultiDiagram hn hδ)

/-- **The families of a stabilised multi-diagram** are the images of the old ones and the circles of
the torus. -/
theorem isJoinedFamily_model {n : ℕ} {D : MultiDiagram n} {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ) (i : Fin n) :
    IsJoinedFamily (oldMap c) (newMap c) (D.curve i) (fun _ : Fin 1 => δ i)
      ((modelMultiDiagram D c hc hdis hδ).curve i) := by
  have hl : (modelMultiDiagram D c hc hdis hδ).curve i (Fin.last D.d) = newMap c ∘ δ i :=
    Fin.snoc_last (α := fun _ => Circle → ModelSurface c) (newMap c ∘ δ i)
      fun m => oldMap c ∘ D.curve i m
  have hs : ∀ m : Fin D.d, (modelMultiDiagram D c hc hdis hδ).curve i m.castSucc =
      oldMap c ∘ D.curve i m := fun m =>
    Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) (newMap c ∘ δ i)
      (fun m => oldMap c ∘ D.curve i m) m
  refine ⟨fun k s => congrFun (hs k) s, fun s => congrFun hl s, fun k s => ?_, fun s => ?_⟩
  · refine ((contMDiffOn_oldMap c).1.contMDiffAt ((oldMap c).open_source.mem_nhds ?_)
      ).mdifferentiableAt (by simp)
    rw [oldMap_source]
    exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 i k s)
  · refine ((contMDiffOn_newMap c).1.contMDiffAt ((newMap c).open_source.mem_nhds ?_)
      ).mdifferentiableAt (by simp)
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates (hδ.notMem i s)

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {F : SymmetricProductSpace D.Surface D.d × SymmetricProductSpace AngleTorus 1 →
    SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  (hF : ∀ q, F q = Θ (sumTuple q.1 (pointDiffeo q.2)))

include h hF

/-- **The derivative at an outer tuple** of the map of a neck on pairs is complex linear. -/
theorem isComplexAt_outer {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ outerTuples S.coord (t ^ 5)) {p : SymmetricProductSpace AngleTorus 1}
    (hp : pointDiffeo p ∈ crossNbhd 1) :
    MDifferentiableAt ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F (x, p) ∧
      IsComplexAt D.d (D.d + 1) F (x, p) := by
  have hev : F =ᶠ[𝓝 (x, p)] fun q => gluePoint (oldMap c) (q.1, newMap c (pointDiffeo q.2)) := by
    filter_upwards [((isOpen_outerTuples S.target h.two_mul_lt).prod
      ((isOpen_crossNbhd 1).preimage pointDiffeo.continuous)).mem_nhds ⟨hx, hp⟩] with q hq
    exact (hF q).trans (h.apply_outer q.1 hq.1 _ hq.2)
  have hes := (mem_newMap_source_crossNbhd hc hp).1
  have hmem : (x, newMap c (pointDiffeo p)) ∈ piece D.d (oldMap c) univ :=
    ⟨fun a ha => h.shrunk.mem_oldMap_source fun h' => by
      have := (notMem_disc_iff S.target h.two_mul_lt).1 (hx a ha) h'.1
      linarith [h'.2, h.four_mul_le, pow_pos h.pos 5, h.shrunk.pos], mem_univ _⟩
  have hn : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) (fun p => newMap c (pointDiffeo p)) p
      ((planeDeriv (newMap c) (pointDiffeo p)).comp (dPoint p)) :=
    HasMFDerivAt.comp p (((contMDiffOn_real (contMDiffOn_newMap c).1).mdifferentiableOn
      (by simp)).mdifferentiableAt ((newMap c).open_source.mem_nhds hes)).hasMFDerivAt
        (pointDiffeo.mdifferentiable (by simp) p).hasMFDerivAt
  have hP : HasMFDerivAt ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, Fin 1 → ℂ))
      ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ))
      (fun q : SymmetricProductSpace D.Surface D.d × SymmetricProductSpace AngleTorus 1 =>
        (q.1, newMap c (pointDiffeo q.2))) (x, p)
      ((ContinuousLinearMap.fst ℝ (Fin D.d → ℂ) (Fin 1 → ℂ)).prod
        (((planeDeriv (newMap c) (pointDiffeo p)).comp (dPoint p)).comp
          (ContinuousLinearMap.snd ℝ (Fin D.d → ℂ) (Fin 1 → ℂ)))) :=
    (hasMFDerivAt_fst (x, p)).prodMk
      (HasMFDerivAt.comp (f := Prod.snd) (x, p) hn (hasMFDerivAt_snd (x, p)))
  have hG := ((contMDiffAt_gluePoint (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2
    hmem).mdifferentiableAt (by simp)).hasMFDerivAt
  have hGP := HasMFDerivAt.comp (x, p) hG hP
  refine ⟨(hGP.congr_of_eventuallyEq hev).mdifferentiableAt, fun v w => ?_⟩
  have hd := ContinuousLinearMap.ext_iff.1 (hev.mfderiv_eq.trans hGP.mfderiv)
  have e : planeDeriv (newMap c) (pointDiffeo p) (dPoint p (Complex.I • w)) =
      Complex.I * planeDeriv (newMap c) (pointDiffeo p) (dPoint p w) :=
    (congrArg _ (mfderiv_pointDiffeo_smul p w)).trans
      (mfderiv_mul_I (newMap c) (contMDiffOn_newMap c).1 hes _)
  refine (hd (Complex.I • v, Complex.I • w)).trans
    (Eq.trans ?_ (congrArg (Complex.I • ·) (hd (v, w)).symm))
  refine Eq.trans ?_ (mfderiv_gluePoint_smul_I (contMDiffOn_oldMap c).1 (contMDiffOn_oldMap c).2
    hmem v (planeDeriv (newMap c) (pointDiffeo p) (dPoint p w)))
  rw [← e]
  rfl

/-- **The families of a long neck** are the images of those of the surface and the circles of the
torus. -/
theorem areJoined_neck (hT : ∀ i, range (T.circle i) ⊆ crossNbhd 1) :
    AreJoined (oldMap c) (newMap c) F D.curve (fun i (_ : Fin 1) => T.circle i)
      (modelMultiDiagram D c hc hdis T.isTorusSystem).curve where
  old := areCrossing_curve D
  new := areCrossing_torus (by norm_num) T.isTorusSystem
  joined := areCrossing_curve (modelMultiDiagram D c hc hdis T.isTorusSystem)
  isJoinedFamily := isJoinedFamily_model hc hdis T.isTorusSystem
  apply_mk i σ τ := by
    have hx : SymmetricProductSpace.mk (fun k => D.curve i k (σ k)) ∈ torus (range ∘ D.curve i) :=
      ⟨_, fun k => mem_range_self _, rfl⟩
    rw [hF, pointDiffeo_mk, (h.apply_of_mem_torus hx (hT i (mem_range_self _))).2]
    have hJ := isJoinedFamily_model hc hdis T.isTorusSystem i
    exact gluePoint_mk_eq (fun k => (congrArg _ (Fin.snoc_castSucc _ _ _)).trans (hJ.castSucc k _))
      ((congrArg _ (Fin.snoc_last _ _)).trans (hJ.last _))
  mdifferentiableAt i x hx p hp :=
    (isComplexAt_outer h hF (S.mem_outerTuples_of_mem_torus h.two_mul_lt hx)
      (hT i (mem_torus_iff_pointDiffeo.1 hp))).1
  isComplexAt i x hx p hp :=
    (isComplexAt_outer h hF (S.mem_outerTuples_of_mem_torus h.two_mul_lt hx)
      (hT i (mem_torus_iff_pointDiffeo.1 hp))).2
  inter_subset i j _ := by
    refine (torus_inter_modelMultiDiagram hc hdis T.isTorusSystem i j).subset.trans ?_
    rintro _ ⟨⟨x, _⟩, ⟨hx, p, hp, rfl⟩, rfl⟩
    have hs : pointDiffeo (pointDiffeo.symm p) = p := pointDiffeo.apply_symm_apply p
    refine ⟨(x, pointDiffeo.symm p), ⟨hx, mem_torus_iff_pointDiffeo.2 (hs.symm ▸ hp.1),
      mem_torus_iff_pointDiffeo.2 (hs.symm ▸ hp.2)⟩, ?_⟩
    rw [hF, pointDiffeo.apply_symm_apply, (h.apply_of_mem_torus hx.1 (hT i hp.1)).2]

/-- Some of the families of a long neck, in any order. -/
theorem areJoined_neck_comp (hT : ∀ i, range (T.circle i) ⊆ crossNbhd 1) {m : ℕ} {σ : Fin m → Fin 3}
    (hσ : Function.Injective σ) :
    AreJoined (oldMap c) (newMap c) F (fun k => D.curve (σ k)) (fun k (_ : Fin 1) => T.circle (σ k))
      fun k => (modelMultiDiagram D c hc hdis T.isTorusSystem).curve (σ k) := by
  have hA := areJoined_neck h hF hT
  refine ⟨areCrossing_comp_curve hσ, areCrossing_comp_curve
    (D := torusMultiDiagram (by norm_num) T.isTorusSystem) hσ, areCrossing_comp_curve hσ,
    fun k => hA.isJoinedFamily _, fun k => hA.apply_mk _, fun k => hA.mdifferentiableAt _,
    fun k => hA.isComplexAt _, fun k l hkl => ?_⟩
  rcases lt_or_gt_of_ne (hσ.ne hkl.ne) with hl | hl
  · exact hA.inter_subset _ _ hl
  · exact (inter_comm _ _).subset.trans ((hA.inter_subset _ _ hl).trans
      (image_mono (prod_mono (inter_comm _ _).subset (inter_comm _ _).subset)))

end RefinedNotions.SignedNecks

end
