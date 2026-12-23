/-
The discs of a long neck over a generator, for the scalings of its path.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.FixedDisc
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckFamilies
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.PathDiscs

/-!
# Scaling the path of a long neck

At the tuples with no point near the centre of a long neck scaling its path towards the complex
structure scales the path of the surface.  So the pair of a generator of the surface and an
injective holomorphic disc of the torus stays a regular disc, and has the sign that it has for the
complex structure.

## Main results

* `RefinedNotions.SignedNecks.exists_scaledChart`: the scaled structures.
* `RefinedNotions.SignedNecks.isRegularDisc_scaledPath`: the regular discs.
* `RefinedNotions.SignedNecks.diskSign_eq_complexPath`: the signs.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerTheory.TorusTwist (pointDiffeo)
open FloerAnalysis.Orientation (IsTamedPath complexPath scaledPath_zero)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace RefinedNotions.SignedNecks

/-- Scaling a structure on pairs that is complex on the first part scales the second part. -/
theorem scaleToI_swap {d m : ℕ} {L : (Fin 1 → ℂ) × (Fin d → ℂ) →L[ℝ] (Fin m → ℂ)}
    {B : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)} {K : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {t : ℝ}
    (hL : Function.Bijective L)
    (hI : ∀ b a, L (Complex.I • b, Complex.I • a) = Complex.I • L (b, a))
    (hB : ∀ b a, B (L (b, a)) = L (Complex.I • b, K a)) (hu : IsUnit (K + Scaling.mulI (Fin d → ℂ)))
    (hu' : IsUnit (1 + t • Scaling.deviation K)) (b : Fin 1 → ℂ) (a : Fin d → ℂ) :
    Scaling.scaleToI t B (L (b, a)) = L (Complex.I • b, Scaling.scaleToI t K a) := by
  set P : (Fin d → ℂ) × ℂ →L[ℝ] (Fin m → ℂ) := L.comp
    ((ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.snd ℝ (Fin d → ℂ) ℂ).prod
      (ContinuousLinearMap.fst ℝ (Fin d → ℂ) ℂ))
  have key := FarFloer.Signs.scaleToI_pair (T := P) (B := B) (K := K) (t := t) (hL.comp
    ⟨fun a b hab => Prod.ext (congrArg Prod.snd hab) (congrFun (congrArg Prod.fst hab) 0),
      fun a => ⟨(a.2, a.1 0), Prod.ext (funext fun k => congrArg a.1 (Subsingleton.elim _ _)) rfl⟩⟩)
    (fun a b => hI (fun _ => b) a) (fun a b => hB (fun _ => b) a) hu hu' a (b 0)
  have hb : (fun _ : Fin 1 => b 0) = b := funext fun k => congrArg b (Subsingleton.elim _ _)
  refine (congrArg (fun b' : Fin 1 → ℂ => Scaling.scaleToI t B (L (b', a))) hb.symm).trans
    (key.trans (congrArg (fun b' : Fin 1 → ℂ => L (b', _)) (funext fun k => ?_)))
  rw [Subsingleton.elim k 0]
  rfl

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
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) {i j : Fin 3} (hij : i < j)

/-- The path of the triple is one of the data. -/
theorem isPath_pairData (S : TripleSetup Δ J K V T) : (Δ.pairData i j hij.ne).IsPath (J i j) :=
  haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  (S.regular_path i j hij).path

include h hij

/-- **Scaling the path of a long neck** towards the complex structure scales the structures of the
surface at the tuples with no point near the centre and the points near the cross of the torus. -/
theorem exists_scaledChart :
    ∃ (F : OpenPartialHomeomorph (SymmetricProductSpace AngleTorus 1 ×
        SymmetricProductSpace D.Surface D.d) (SymmetricProductSpace (ModelSurface c) (D.d + 1)))
      (U : Set (SymmetricProductSpace AngleTorus 1 × SymmetricProductSpace D.Surface D.d)),
      IsOpen U ∧ U ⊆ F.source ∧
      (∀ q, q.2 ∈ outerTuples S.coord (t ^ 5) → pointDiffeo q.1 ∈ crossNbhd 1 → q ∈ U) ∧
      (∀ q ∈ U, sumTuple q.2 (pointDiffeo q.1) ∈ Θ.source) ∧
      (∀ q, F q = Θ (sumTuple q.2 (pointDiffeo q.1))) ∧
      ContMDiffOn ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ F F.source ∧
      ContMDiffOn 𝓘(ℝ, Fin (D.d + 1) → ℂ) ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) ∞ F.symm
        F.target ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, ∀ (τ : Fin 1 → ℂ) (v : Fin D.d → ℂ),
        Scaling.scaledPath (fun _ _ => r) (J' i j) s (F q)
            (mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
              ((τ, v) : (Fin 1 → ℂ) × (Fin D.d → ℂ))) =
          mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
            ((Complex.I • τ, Scaling.scaleToI r (Scaling.scaleToI (χ (pointDiffeo q.1))
              (Scaling.modelMap (J i j s q.2))) v) : (Fin 1 → ℂ) × (Fin D.d → ℂ)) := by
  obtain ⟨F, hsrc, hval, hF, hF', hJF⟩ := exists_pairChart_swap h.contMDiffOn h.contMDiffOn_symm
  have hmem : ∀ q : SymmetricProductSpace AngleTorus 1 × SymmetricProductSpace D.Surface D.d,
      q.2 ∈ outerTuples S.coord (t ^ 5) → pointDiffeo q.1 ∈ crossNbhd 1 →
        sumTuple q.2 (pointDiffeo q.1) ∈ Θ.source := fun q hx he => h.mem_source q.2 hx _ he
  refine ⟨F, {q | q.2 ∈ outerTuples S.coord (t ^ 5)} ∩ {q | pointDiffeo q.1 ∈ crossNbhd 1},
    ((isOpen_outerTuples S.target h.two_mul_lt).preimage continuous_snd).inter
      ((isOpen_crossNbhd 1).preimage (pointDiffeo.continuous.comp continuous_fst)),
    fun q hq => (hsrc q).2 (hmem q hq.1 hq.2), fun q hx he => ⟨hx, he⟩,
    fun q hq => hmem q hq.1 hq.2, hval, hF, hF', fun r hr s hs q hq τ v => ?_⟩
  have hqF : q ∈ F.source := (hsrc q).2 (hmem q hq.1 hq.2)
  obtain ⟨hd, hI⟩ := isComplexAt_outer h (F := fun q => F (q.2, q.1)) (fun q => hval _) hq.1 hq.2
  have hL : ∀ (b : Fin 1 → ℂ) (a : Fin D.d → ℂ),
      mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F q
        ((b, a) : (Fin 1 → ℂ) × (Fin D.d → ℂ)) =
      pairDeriv (m := D.d + 1) (fun q : SymmetricProductSpace D.Surface D.d ×
        SymmetricProductSpace AngleTorus 1 => F (q.2, q.1)) (q.2, q.1) (a, b) := fun b a =>
    ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp q hd.hasMFDerivAt
      ((hasMFDerivAt_snd q).prodMk (hasMFDerivAt_fst q))).mfderiv (b, a)
  have hu := (Δ.pairData i j hij.ne).toNearlySymmetricData.isUnit_scaling
    ((Δ.pairData i j hij.ne).toNearlySymmetricData.isPath_scaledPath (isPath_pairData hij S)
      (h.cutoff_mem_Icc (pointDiffeo q.1))) hs q.2 hr
  exact scaleToI_swap (OpenPartialHomeomorph.MDifferentiable.mfderiv_bijective
      ⟨hF.mdifferentiableOn (by simp), hF'.mdifferentiableOn (by simp)⟩ hqF)
    (fun b a => (hL _ _).trans ((hI a b).trans (congrArg (Complex.I • ·) (hL b a).symm)))
    (hJF χ _ _ (h.structure_path i j hij s hs).intertwines q hqF) hu.1 hu.2 τ v

variable {x : D.Generator i j} {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ (.const _ x.1) e u') {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
include hu hr

/-- **The equation** of the pair of a generator and a holomorphic disc of the torus. -/
theorem isHolomorphicDisk_scaledPath
    (hol : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (diskExtension e) z) :
    IsHolomorphicDisk 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
      (Scaling.scaledPath (fun _ _ => r) (J' i j)) u' := by
  obtain ⟨F, U, hU, hUF, hmem, -, hval, hF, hF', hJF⟩ := exists_scaledChart h hij
  set v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩
  obtain ⟨hv, -, hvI⟩ := torusDisc_equation hol (u := v) fun _ => rfl
  have hxO := S.mem_outerTuples_of_mem_torus h.two_mul_lt x.2.1
  have hext : diskExtension u' = fun z => F (diskExtension v z, x.1) := by
    funext z
    simp only [diskExtension]
    split_ifs <;> rw [hu.apply, hval] <;>
      exact congrArg (fun p => Θ (sumTuple x.1 p)) (pointDiffeo.apply_symm_apply _).symm
  have hvU : ∀ z, (diskExtension v z, x.1) ∈ U := fun z => by
    refine hmem _ hxO ?_
    simp only [diskExtension]
    split_ifs <;>
    · show pointDiffeo (pointDiffeo.symm _) ∈ _
      rw [pointDiffeo.apply_symm_apply]
      exact h.mem_crossNbhd (hu.mem_source _)
  have hFa := fun z => (hF.contMDiffAt (F.open_source.mem_nhds (hUF (hvU z))))
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := ((hFa z).comp z ((hv z hz).prodMk contMDiffAt_const)).contMDiffWithinAt
      (s := ball (0 : ℂ) 1)
    exact (congrArg (fun f => ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) ∞ f
      (ball (0 : ℂ) 1) z) hext).mpr h1
  have hd : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) (diskExtension u') z w =
      mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F
        (diskExtension v z, x.1) ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension v) z w, 0) :
          (Fin 1 → ℂ) × (Fin D.d → ℂ)) := fun w => by
    rw [hext]
    exact ContinuousLinearMap.ext_iff.1 (HasMFDerivAt.comp z
      ((hFa z).mdifferentiableAt (by simp)).hasMFDerivAt
      ((((hv z hz).mdifferentiableAt (by simp)).hasMFDerivAt).prodMk
        (hasMFDerivAt_const x.1 z))).mfderiv w
  have key := hJF r hr _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ (hvU z)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 1 → ℂ) (diskExtension v) z (1 : ℂ)) 0
  rw [map_zero] at key
  refine (hd _).trans (Eq.trans ?_ ((congrArg₂ (fun (p : SymmetricProductSpace (ModelSurface c)
    (D.d + 1)) (w : Fin (D.d + 1) → ℂ) => Scaling.scaledPath (fun _ _ => r) (J' i j)
      (stripCoordinate z) p w) (congrFun hext z) (hd 1)).trans key).symm)
  exact congrArg (fun b : Fin 1 → ℂ => mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ))
    𝓘(ℝ, Fin (D.d + 1) → ℂ) F (diskExtension v z, x.1) ((b, 0) : (Fin 1 → ℂ) × (Fin D.d → ℂ)))
      (hvI z hz)

/-- **The pair of a generator and an injective holomorphic disc of the torus** is regular for the
scalings of the path. -/
theorem isRegularDisc_scaledPath (hρ : ρ ≤ 2 * T.radius) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (he : T.IsDisc i j e) (hinj : Function.Injective e) {a b : AngleTorus}
    (hW : IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) a b e) :
    TR.IsRegularDisc p (Scaling.scaledPath (fun _ _ => r) (J' i j))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
      (Θ (sumTuple x.1 a)) (Θ (sumTuple x.1 b)) u' := by
  obtain ⟨F, U, hU, hUF, hmem, hUΘ, hval, hF, hF', hJF⟩ := exists_scaledChart h hij
  have hJ := isPath_pairData hij S
  set v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩
  have hreg := isRegularDisc_torusDisc T.isTorusSystem hij.ne hp hp' hW he.2 hinj (u := v)
    fun _ => rfl
  have hpv : ∀ z, pointDiffeo (v z) = e z := fun z => pointDiffeo.apply_symm_apply _
  have hxO := S.mem_outerTuples_of_mem_torus h.two_mul_lt x.2.1
  have hvU : ∀ z, (v z, x.1) ∈ U := fun z =>
    hmem _ hxO ((hpv z).symm ▸ h.mem_crossNbhd (hu.mem_source z))
  have hcorner : ∀ {z q}, e z = q → (pointDiffeo.symm q, x.1) ∈ U := by
    rintro z _ rfl
    exact hvU z
  obtain ⟨Δ₁⟩ := (torusMultiDiagram (by norm_num) T.isTorusSystem).nonempty_multiAnalyticData
  have key := isRegularDisc_prod_generator (D := D.pair i j hij.ne)
    (A := (Δ.pairData i j hij.ne).toNearlySymmetricData) (d := D.d + 1) (Nat.add_comm _ _) hp hp'
    ((Δ.pairData i j hij.ne).toNearlySymmetricData.isPath_scaledPath hJ hr) x
    (Δ₁.pairData i j hij.ne).isPath_complexStructurePath.1 hreg hF hF'
    ((Δ'.pairData i j hij.ne).toNearlySymmetricData.isPath_scaledPath (h.path i j hij) hr).1 hU hUF
    (Tα := torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    (Tβ := torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))
    (hcorner (hW.1 ⟨-Complex.I, by simp⟩ rfl)) (hcorner (hW.2.1 ⟨Complex.I, by simp⟩ rfl)) hvU
    (fun q hq => ?_) (fun q hq => ?_) (fun s hs q hq => ⟨_, hJF r hr s hs q hq⟩)
    (fun s hs τ => ?_) (u := u') fun z => ?_
  · rw [hval, pointDiffeo.apply_symm_apply, hval, pointDiffeo.apply_symm_apply] at key
    exact key
  · rw [hval]
    exact (h.apply_mem_torus_iff (hUΘ q hq) i).trans (and_comm.trans (and_congr_left'
      (mem_torus_iff_pointDiffeo (γ := fun _ => range (T.circle i))).symm))
  · rw [hval]
    exact (h.apply_mem_torus_iff (hUΘ q hq) j).trans (and_comm.trans (and_congr_left'
      (mem_torus_iff_pointDiffeo (γ := fun _ => range (T.circle j))).symm))
  · have hq : (stripForm v s, x.1) ∈ U ∧ pointDiffeo (stripForm v s) = stripForm e s := by
      simp only [stripForm, diskExtension]
      split_ifs <;> exact ⟨hvU _, hpv _⟩
    have := hJF r hr s.1 hs.1 _ hq.1 0 τ
    rw [hq.2, h.scaleToI_path_eq hu hij hρ he hs] at this
    exact this.trans (congrArg (fun α : Fin 1 → ℂ =>
      mfderiv ((𝓘(ℝ, Fin 1 → ℂ)).prod 𝓘(ℝ, Fin D.d → ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ) F
        (stripForm v s, x.1) ((α, Scaling.scaleToI r (Scaling.modelMap (J i j s.1 x.1)) τ) :
          (Fin 1 → ℂ) × (Fin D.d → ℂ))) (smul_zero _))
  · rw [hval, hpv, hu.apply]
    rfl

omit hr in
/-- **The sign of the pair of a generator and an injective holomorphic disc of the torus** is that
for the complex structure. -/
theorem diskSign_eq_complexPath (hρ : ρ ≤ 2 * T.radius)
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j} {a b : AngleTorus}
    (hx' : x'.1 = Θ (sumTuple x.1 a)) (hy' : y'.1 = Θ (sumTuple x.1 b))
    {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
    (hμ : IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) φ' 1)
    (hφ' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) (J' i j)
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
    (he : T.IsDisc i j e) (hinj : Function.Injective e)
    (hW : IsWhitneyDisk (range (T.circle i)) (range (T.circle j)) a b e)
    (o : CoherentOrientation {P | IsTamedPath
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
        (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) P}
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))) :
    o.diskSign (x := x') (y := y') (J' i j) φ' {w | IsTranslate u' w} =
      o.diskSign (x := x') (y := y')
        (complexPath (D.d + 1) (SymmetricProductSpace (ModelSurface c) (D.d + 1))) φ'
        {w | IsTranslate u' w} := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  set A := Δ'.pairData i j hij.ne
  have hJ' : A.IsPath (J' i j) := h.path i j hij
  have hT := FarFloer.Signs.isTamedPath_of_isPath hJ'
  have hθ : ∀ τ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hpath := fun τ => A.toNearlySymmetricData.isPath_scaledPath hJ' (hθ τ)
  have key := diskSign_eq_of_isRegularDisc A hμ (P := Icc (0 : ℝ) 1)
    (J := fun τ => Scaling.scaledPath (fun _ _ => Real.smoothTransition τ) (J' i j))
    (hT.continuous_scaledPath.comp continuous_subtype_val)
    (fun τ => hpath τ) (u := u')
    (fun τ => ⟨(hpath τ).1, hφ'.2.choose, hφ'.2.choose_spec.1,
      isHolomorphicDisk_scaledPath h hij hu (hθ τ) he.2⟩)
    (fun τ => hx' ▸ hy' ▸ isRegularDisc_scaledPath h hij hu (hθ τ) hρ Orientation.two_lt_four
      Orientation.four_ne_top he hinj hW) o ⟨1, right_mem_Icc.2 zero_le_one⟩
    ⟨0, left_mem_Icc.2 zero_le_one⟩
  simp only [Real.smoothTransition.one, Real.smoothTransition.zero] at key
  refine Eq.trans ?_ (key.trans (congrArg
    (fun P => o.diskSign (x := x') (y := y') P φ' {w | IsTranslate u' w}) (scaledPath_zero _)))
  exact FarFloer.Signs.diskSign_congr_path o
    (fun s hs => FarFloer.Signs.scaledPath_one_of_tamed hT hs)
    (FarFloer.Signs.isTamedPath_of_isPath (A := A) (Real.smoothTransition.one ▸ hpath 1)) hT _

end RefinedNotions.SignedNecks
