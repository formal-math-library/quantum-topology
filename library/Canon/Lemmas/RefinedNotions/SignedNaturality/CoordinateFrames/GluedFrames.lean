/-
Product frames of a glued torus that are coordinate frames.
-/
import Canon.Lemmas.FloerApplications.Signs.CoordinateFrames
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.CrossingFields
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitFrame
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CarriedValue
import Canon.Lemmas.FloerAnalysis.Stab.ModelDiagram
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.TurnPaths

/-!
# Glued coordinate frames

A family of circles, carried by a biholomorphism, and one more circle are a family whose torus is
glued from that of the first family and the circle.  Coordinate frames of the first torus, completed
by a real multiple of the velocity of the circle and carried by the derivative of gluing, are
coordinate frames.

## Main definitions

* `RefinedNotions.SignedNaturality.gluedFamily`: the family.

## Main results

* `RefinedNotions.SignedNaturality.isCoordinateFrame_glued`: the frames.
-/

open Set Filter SymmetricProductSpace HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge FloerAnalysis.Stab FarFloer.Signs
open FloerTheory.AbsoluteGrading (velocity_map)
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

section Family

variable {S S' : Type*} {d : ℕ}

/-- The images of the circles `c k`, and last the circle `δ`. -/
def gluedFamily (e : S → S') (c : Fin d → Circle → S) (δ : Circle → S') :
    Fin (d + 1) → Circle → S' :=
  Fin.snoc (α := fun _ => Circle → S') (fun k => e ∘ c k) δ

variable (e : S → S') {c : Fin d → Circle → S} {δ : Circle → S'}

@[simp]
theorem gluedFamily_castSucc (k : Fin d) : gluedFamily e c δ k.castSucc = e ∘ c k := by
  simp [gluedFamily]

@[simp]
theorem gluedFamily_last : gluedFamily e c δ (Fin.last d) = δ := by
  simp [gluedFamily]

variable [TopologicalSpace S] [TopologicalSpace S'] {e : OpenPartialHomeomorph S S'}

/-- The points of the torus of the family are the glued tuples. -/
theorem mk_gluedFamily (σ : Fin d → Circle) (s : Circle) :
    mk (fun k => gluedFamily e c δ k ((Fin.snoc σ s : Fin (d + 1) → Circle) k)) =
      gluePoint e (mk fun k => c k (σ k), δ s) := by
  rw [gluePoint_mk]
  refine ((mk_eq_mk_iff _ _).2 ⟨finRotate (d + 1), Eq.trans (funext fun k => ?_)
    (Fin.snoc_eq_cons_rotate (e ∘ fun k => c k (σ k)) (δ s))⟩).symm
  refine Fin.lastCases ?_ (fun k => ?_) k <;> simp

/-- The torus of the family. -/
theorem torus_gluedFamily : torus (range ∘ gluedFamily e c δ) =
    torus (Fin.cons (range δ) fun k => e '' range (c k)) := by
  rw [← torus_snoc]
  refine congrArg _ (funext fun k => ?_)
  refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [range_comp]

end Family

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W : Set S'} {c : Fin d → Circle → S} {δ : Circle → S'}
  (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
  (hd : Disjoint e.target W) (hc : IsCurveFamily c)
  (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
  (hce : ∀ k s, c k s ∈ e.source)
  (hδ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => δ (Circle.exp θ))
  (hδi : Function.Injective δ) (hδv : ∀ s, velocity δ s ≠ 0) (hδW : range δ ⊆ W)

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
include he hcs hce hδ in
/-- The circles of the family are smooth. -/
theorem contMDiff_gluedFamily (k : Fin (d + 1)) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => gluedFamily e c δ k (Circle.exp θ) := by
  refine Fin.lastCases (by simpa using hδ) (fun k => ?_) k
  simp only [gluedFamily_castSucc]
  exact (Stab.contMDiffOn_real he).comp_contMDiff (hcs k) fun θ => hce k _

omit [Nonempty S] [Nonempty S'] in
include he hes hd hc hcs hce hδ hδi hδv hδW in
/-- The circles of the family are a family. -/
theorem isCurveFamily_gluedFamily : IsCurveFamily (gluedFamily e c δ) where
  injective k := by
    refine Fin.lastCases (by simpa using hδi) (fun k => ?_) k
    rw [gluedFamily_castSucc]
    exact fun s t h => hc.injective k (e.injOn (hce k s) (hce k t) h)
  disjoint := by
    have hlast (k : Fin d) : Disjoint (range (e ∘ c k)) (range δ) :=
      hd.mono (range_subset_iff.2 fun s => e.map_source (hce k s)) hδW
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · exact fun h => absurd rfl h
    · exact fun _ => by simpa [Function.onFun] using (hlast j).symm
    · exact fun _ => by simpa [Function.onFun] using hlast i
    · intro h
      simp only [Function.onFun, Function.comp_apply, gluedFamily_castSucc]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact disjoint_left.1 (hc.disjoint fun h' => h (congrArg _ h')) ⟨s, rfl⟩
        ⟨t, e.injOn (hce j t) (hce i s) ht⟩
  contMDiff k := (contMDiff_gluedFamily he hcs hce hδ k).of_le (by exact_mod_cast le_top)
  velocity_ne_zero k s := by
    refine Fin.lastCases (by simpa using hδv s) (fun k => ?_) k
    have hdC : e.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
      ⟨he.mdifferentiableOn (by simp), hes.mdifferentiableOn (by simp)⟩
    obtain ⟨a, ha0, ha⟩ := exists_mfderiv_eq_mul hdC (hce k s)
    rw [gluedFamily_castSucc, velocity_map (hc.contMDiff k)
      (((Stab.contMDiffOn_real he).contMDiffAt (e.open_source.mem_nhds (hce k s))).mdifferentiableAt
        (by simp))]
    exact (ha _).symm ▸ mul_ne_zero ha0 (hc.velocity_ne_zero k s)

include he hes hd hc hcs hce hδ hδi hδv hδW

/-- The derivative of gluing carries real combinations of the velocities to the same ones. -/
theorem torusVector_gluedFamily_real (σ : Fin d → Circle) (s : Circle) (r : Fin d → ℝ) (t : ℝ) :
    torusVector mk (gluedFamily e c δ) (Fin.snoc σ s)
        (fun k => (((Fin.snoc r t : Fin (d + 1) → ℝ) k : ℝ) : ℂ)) =
      (show Fin (d + 1) → ℂ from
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
          (mk fun k => c k (σ k), δ s)
          ((torusVector mk c σ fun k => (r k : ℂ), t * velocity δ s) : (Fin d → ℂ) × ℂ)) := by
  have hc' := isCurveFamily_gluedFamily he hes hd hc hcs hce hδ hδi hδv hδW
  have hq : (mk fun k => c k (σ k), δ s) ∈ piece d e W :=
    mem_piece_of_mem_torus (fun k => range_subset_iff.2 (hce k))
      ⟨_, fun k => mem_range_self (σ k), rfl⟩ (hδW (mem_range_self s))
  choose φ hφ using fun j => Circle.exp_surjective (σ j)
  obtain ⟨ψ, rfl⟩ := Circle.exp_surjective s
  obtain rfl : (fun j => Circle.exp (φ j)) = σ := funext hφ
  obtain ⟨A, hA, hAr⟩ := exists_hasFDerivAt_torusPoint hc φ
  obtain ⟨C, hC, hCr⟩ := exists_hasFDerivAt_torusPoint hc' (Fin.snoc φ ψ)
  have hB := hasDerivAt_velocity (hδ.of_le (by exact_mod_cast le_top)) ψ
  set x := torusPoint c φ
  set p := δ (Circle.exp ψ)
  have hexp : ∀ (φ : Fin d → ℝ) (ψ : ℝ), (fun k => Circle.exp
      ((Fin.snoc φ ψ : Fin (d + 1) → ℝ) k)) =
        Fin.snoc (fun j => Circle.exp (φ j)) (Circle.exp ψ) := fun φ ψ => funext fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
  have hP : ∀ φ ψ, torusPoint (gluedFamily e c δ) (Fin.snoc φ ψ) =
      gluePoint e (torusPoint c φ, δ (Circle.exp ψ)) := fun φ ψ =>
    Eq.trans (congrArg mk (funext fun k => congrArg (gluedFamily e c δ k)
      (congrFun (hexp φ ψ) k))) (mk_gluedFamily _ _)
  have hD : HasFDerivAt (fun z : (Fin d → ℂ) × ℂ =>
      chartAt (Fin (d + 1) → ℂ) (gluePoint e (x, p))
        (gluePoint e ((chartAt (Fin d → ℂ) x).symm z.1, (chartAt ℂ p).symm z.2)))
      (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
        (x, p) : ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ))
      (chartAt (Fin d → ℂ) x x, chartAt ℂ p p) := by
    have h := ((contMDiffAt_gluePoint he hes hq).mdifferentiableAt
      (by simp)).hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h
    exact hasFDerivWithinAt_univ.1 h
  have hr : HasDerivAt (fun u : ℝ => φ + u • r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const r).const_add φ
  have hs : HasDerivAt (fun u : ℝ => ψ + u * t) t 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const t).const_add ψ
  have hrs : HasDerivAt (fun u : ℝ => (Fin.snoc (φ + u • r) (ψ + u * t) : Fin (d + 1) → ℝ))
      (Fin.snoc r t) 0 := by
    refine hasDerivAt_pi.2 fun k => ?_
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simpa using hs
    · simpa using hasDerivAt_pi.1 hr k
  have h1 := hC.comp_hasDerivAt_of_eq (0 : ℝ) hrs (by simp)
  have h2 := hD.comp_hasDerivAt_of_eq (0 : ℝ) ((hA.comp_hasDerivAt_of_eq (0 : ℝ) hr
    (by simp)).prodMk (hB.scomp_of_eq (0 : ℝ) hs (by simp))) (by simp [x, p])
  have hx : ∀ᶠ u : ℝ in 𝓝 0, torusPoint c (φ + u • r) ∈ (chartAt (Fin d → ℂ) x).source :=
    ((continuous_torusPoint hc).continuousAt.comp hr.continuousAt).preimage_mem_nhds (by
      simpa using (chartAt (Fin d → ℂ) x).open_source.mem_nhds (mem_chart_source _ x))
  have hp : ∀ᶠ u : ℝ in 𝓝 0, δ (Circle.exp (ψ + u * t)) ∈ (chartAt ℂ p).source :=
    (hδ.continuous.continuousAt.comp hs.continuousAt).preimage_mem_nhds (by
      simpa using (chartAt ℂ p).open_source.mem_nhds (mem_chart_source _ p))
  have key := (h2.congr_of_eventuallyEq (f₁ := (fun ψ' => chartAt (Fin (d + 1) → ℂ)
    (torusPoint (gluedFamily e c δ) (Fin.snoc φ ψ)) (torusPoint (gluedFamily e c δ) ψ')) ∘
      fun u : ℝ => (Fin.snoc (φ + u • r) (ψ + u * t) : Fin (d + 1) → ℝ)) ?_).unique h1
  · rw [hCr, hAr, hexp] at key
    exact key.symm
  · filter_upwards [hx, hp] with u hx hp
    simp only [Function.comp_apply, hP, (chartAt (Fin d → ℂ) x).left_inv hx,
      (chartAt ℂ p).left_inv hp]
    rfl

/-- **The derivative of gluing carries the velocities to the velocities.** -/
theorem torusVector_gluedFamily (σ : Fin d → Circle) (s : Circle) (v : Fin (d + 1) → ℂ) :
    torusVector mk (gluedFamily e c δ) (Fin.snoc σ s) v =
      (show Fin (d + 1) → ℂ from
        mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e)
          (mk fun k => c k (σ k), δ s)
          ((torusVector mk c σ fun k => v k.castSucc, v (Fin.last d) * velocity δ s) :
            (Fin d → ℂ) × ℂ)) := by
  have hq : (mk fun k => c k (σ k), δ s) ∈ piece d e W :=
    mem_piece_of_mem_torus (fun k => range_subset_iff.2 (hce k))
      ⟨_, fun k => mem_range_self (σ k), rfl⟩ (hδW (mem_range_self s))
  have key := fun u : ℂ → ℝ => torusVector_gluedFamily_real he hes hd hc hcs hce hδ hδi hδv hδW σ s
    (fun k => u (v k.castSucc)) (u (v (Fin.last d)))
  have e1 (u : ℂ → ℝ) : (fun k => (((Fin.snoc (fun k => u (v k.castSucc)) (u (v (Fin.last d))) :
      Fin (d + 1) → ℝ) k : ℝ) : ℂ)) = fun k => (u (v k) : ℂ) := funext fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp
  have h {m : ℕ} (w : Fin m → ℂ) : w =
      Complex.I • (fun k => ((w k).im : ℂ)) + fun k => ((w k).re : ℂ) := funext fun k => by
    simp [mul_comm Complex.I, add_comm _ ((w k).re : ℂ)]
  simp only [e1] at key
  have hI := mfderiv_gluePoint_smul_I he hes hq
  have hsum := h v
  set L : ((Fin d → ℂ) × ℂ) →L[ℝ] (Fin (d + 1) → ℂ) := mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
    𝓘(ℝ, Fin (d + 1) → ℂ) (gluePoint (d := d) e) (mk fun k => c k (σ k), δ s)
  show _ = L _
  rw [hsum, torusVector_add_smul, key, key, ← hsum]
  refine (congrArg (· + _) (hI _ _).symm).trans ((map_add L _ _).symm.trans (congrArg L
    (Prod.ext ?_ ?_)))
  · rw [Prod.mk_add_mk]
    refine (torusVector_add_smul σ Complex.I _ _).symm.trans ?_
    exact congrArg (torusVector mk c σ) (h fun k => v k.castSucc).symm
  · show Complex.I * (_ * _) + _ * _ = _ * _
    rw [← mul_assoc, ← add_mul, mul_comm Complex.I, add_comm, Complex.re_add_im]

/-- **The derivative of gluing carries the frames to the frames.** -/
theorem torusFrame_gluedFamily (σ : Fin d → Circle) (s : Circle) (A : Matrix (Fin d) (Fin d) ℝ)
    (r : ℝ) (v : Fin (d + 1) → ℂ) :
    torusFrame (gluedFamily e c δ) (Fin.snoc σ s) (joinMatrix A (Matrix.of fun _ _ : Fin 1 => r))
        v =
      glueDeriv e (mk fun k => c k (σ k), δ s) (blockMap (lastSplitting d)
        ((torusFrame c σ A).restrictScalars ℝ) (scalarBlock (r * velocity δ s)) v) := by
  rw [torusFrame_apply, torusVector_gluedFamily he hes hd hc hcs hce hδ hδi hδv hδW,
    glueDeriv_apply]
  refine congrArg (mfderiv ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (d + 1) → ℂ)
    (gluePoint (d := d) e) (mk fun k => c k (σ k), δ s)) (Prod.ext (α := Fin d → ℂ) (β := ℂ) ?_ ?_)
  · rw [fst_blockMap]
    show _ = torusFrame c σ A _
    rw [torusFrame_apply]
    refine congrArg (torusVector mk c σ) (funext fun i => ?_)
    have h1 (j : Fin d) : joinMatrix A (Matrix.of fun _ _ : Fin 1 => r) i.castSucc j.castSucc =
      A i j := joinMatrix_castAdd A _ i j
    have h2 : joinMatrix A (Matrix.of fun _ _ : Fin 1 => r) i.castSucc (Fin.last d) = 0 :=
      joinMatrix_castAdd_natAdd A _ i 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, h1, h2]
    simp [lastSplitting, FibreSplitting.fst, Fin.init]
  · rw [snd_blockMap]
    have h1 (j : Fin d) : joinMatrix A (Matrix.of fun _ _ : Fin 1 => r) (Fin.last d) j.castSucc =
      0 := joinMatrix_natAdd_castAdd A _ 0 j
    have h2 : joinMatrix A (Matrix.of fun _ _ : Fin 1 => r) (Fin.last d) (Fin.last d) = r :=
      joinMatrix_natAdd A _ 0 0
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_castSucc, h1, h2]
    simp [lastSplitting, FibreSplitting.snd]
    ring

omit hc hcs hce in
/-- **Glued coordinate frames**: coordinate frames of a torus, completed by a real multiple of the
velocity of a new circle and carried by the derivative of gluing, are coordinate frames. -/
theorem isCoordinateFrame_glued {a : Fin d → Set S} (ha : ∀ k, a k ⊆ e.source)
    {f : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hf : IsCoordinateFrame (torus a) f) {ξ : S' → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hξ : ∀ s, ξ (δ s) = r * velocity δ s)
    {f' : SymmetricProductSpace S' (d + 1) → (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ)}
    (hf' : ∀ x ∈ torus a, ∀ p ∈ range δ, ∀ v, f' (gluePoint e (x, p)) v = glueDeriv e (x, p)
      (blockMap (lastSplitting d) ((f x).restrictScalars ℝ) (scalarBlock (ξ p)) v)) :
    IsCoordinateFrame (torus (Fin.cons (range δ) fun k => e '' a k)) f' := by
  obtain ⟨c, hc, hcs, hca, M, hM, hMd, hM0, hfM⟩ := hf
  have hce : ∀ k s, c k s ∈ e.source := fun k s => by
    obtain ⟨p, hp, hps⟩ : mk (fun j => c j ((Function.update 1 k s : Fin d → Circle) j)) ∈
      torus a := hca ▸ ⟨_, fun j => mem_range_self _, rfl⟩
    obtain ⟨π, hπ⟩ := (mk_eq_mk_iff _ _).1 hps
    have h := congrFun hπ k
    simp only [Function.comp_apply, Function.update_self] at h
    exact h ▸ ha _ (hp _)
  have hT : torus (range ∘ gluedFamily e c δ) = torus (Fin.cons (range δ) fun k => e '' a k) := by
    rw [torus_gluedFamily, torus_cons, torus_cons]
    exact congrArg (fun T => gluePoint e '' (T ×ˢ range δ)) hca
  refine ⟨gluedFamily e c δ, isCurveFamily_gluedFamily he hes hd hc hcs hce hδ hδi hδv hδW,
    contMDiff_gluedFamily he hcs hce hδ, hT,
    fun t σ => joinMatrix (M t (Fin.init σ)) (Matrix.of fun _ _ : Fin 1 => r), fun i j => ?_,
    fun t σ => ?_,
    fun σ σ' => congrArg (joinMatrix · _) (hM0 (Fin.init σ) (Fin.init σ')), fun σ => ?_⟩
  · have hproj : ContDiff ℝ ∞ fun p : ℝ × (Fin (d + 1) → ℝ) => (p.1, fun k : Fin d =>
        p.2 k.castSucc) :=
      contDiff_fst.prodMk (contDiff_pi.2 fun k => (contDiff_apply ℝ ℝ k.castSucc).comp contDiff_snd)
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [joinMatrix_castAdd]
      exact (hM i j).comp hproj
    · simp only [joinMatrix_castAdd_natAdd]
      exact contDiff_const
    · simp only [joinMatrix_natAdd_castAdd]
      exact contDiff_const
    · simp only [joinMatrix_natAdd]
      exact contDiff_const
  · rw [det_joinMatrix]
    exact mul_ne_zero (hMd _ _) (by simpa using hr)
  · ext1 v
    obtain ⟨τ, s, rfl⟩ : ∃ τ s, σ = Fin.snoc τ s := ⟨Fin.init σ, σ (Fin.last d), by simp⟩
    rw [mk_gluedFamily, hf' _ (hca ▸ ⟨_, fun j => mem_range_self _, rfl⟩) _ (mem_range_self s),
      hfM, hξ, ← torusFrame_gluedFamily he hes hd hc hcs hce hδ hδi hδv hδW]
    simp only [Fin.init_snoc]

end RefinedNotions.SignedNaturality

end
