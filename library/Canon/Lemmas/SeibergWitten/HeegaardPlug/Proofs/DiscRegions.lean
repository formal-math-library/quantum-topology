/-
Lines that follow a disc are counted by maps through the field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.GuidedFamilies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SegmentWay
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillSegments
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightMaps
import Canon.Lemmas.SeibergWitten.HeegaardPlug.VariantData
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalCurves

/-!
# Guided lines are counted by normal maps

The line of a rigid surface leads from one generator to another. A solution that follows the disc
has a region: the solutions with nearly the same flux. They define a map between the complexes of
monopoles near the two generators. The labels of these monopoles are known for all fields between
the two ends and the field of the plug. So the map is homotopic to any map that goes along a fine
net of such fields.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_hasNormalRegions`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer
open Set Topology Uniformity FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface SymmetricProductSpace
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Exact one-forms are perturbations. -/
private theorem areForms_exactForm {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    {P : DataPath Y} {s : ℝ} {l : ℝ → Y → Fin 3 → ℝ} (hl : IsSmoothFunctionFamily l) :
    P.AreForms s fun t => exactForm (P.isLocalFrameOn s) (l t) where
  contMDiff := LargeField.isSmoothFunctionFamily_frameCurl hl
  isTame t := by
    borelize Y
    exact isTame_exactPerturbation (ContMDiff.comp (g := fun p : ℝ × Y => l p.1 p.2) hl
      (contMDiff_const.prodMk contMDiff_id))

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {s : ℝ} {Λ κ Q : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
  {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ} {r R E₀ h a ε E C v α v' : ℝ}
  {ξ₁ : Y → Fin 3 → ℝ} {k : κ} {q : Q}

/-- **Other properties** of the maps that count solutions: it is enough that they follow for late
data. -/
private theorem hasNormalRegion_of_eventually
    {L : (P.datum s).CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q}
    {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)}
    {IsNormal IsNormal' : ℕ → ∀ X X' : (P.datum s).LabelledDatum lab a,
      ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] (X'.toChange.datum.CriticalClass →₀ ℤ)) →
        Prop} (hL : DataPath.HasNormalRegion L hp IsNormal)
    (h : ∀ {φ : ℕ → ℕ} {q}, StrictMono φ → (P.datum s).TendsTo q
      (exactForm (P.datum s).isLocalFrameOn (L.primitive (-L.time))) → ∀ᶠ n in atTop,
        ∀ {X X' : (P.datum s).LabelledDatum lab a} {F}, X.perturbation = q n →
          X'.perturbation = p (φ n) → IsNormal (φ n) X X' F → IsNormal' (φ n) X X' F) :
    DataPath.HasNormalRegion L hp IsNormal' := by
  intro φ hφ X S β hX hβ
  filter_upwards [hL hφ S hX hβ, h (q := fun n => (S.early n).perturbation) hφ
    ⟨S.tendsToForm, fun n => (S.early n).isAdmissible⟩] with n ⟨F, h1, h2⟩ h3
  exact ⟨F, h3 rfl (congrArg SliceDatum.Change.perturbation (hX n)) h1, h2⟩

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx ha hm hm1

/-- The maps that count the solutions near a guided line go along the segment between the fields of
the two ends. -/
private theorem exists_holds_hasNormalRegion {C : (E.Surface × ℝ → ℝ) → ℝ}
    (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) {x y : E.spinGenerators s × ℕ}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j))
      x.1.1.1 y.1.1.1 u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2))
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1.1) {κ ℓ : ℝ} (hκ : 0 < κ)
    (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) → (∀ p ∈ Manifold3.circleSet E.upper ∩
        Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ D₁ : ℝ, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
        HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
          letI : MeasurableSpace Y := borel Y
          haveI : BorelSpace Y := ⟨rfl⟩
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
          ∀ (q : ℂ → E.SymProduct) (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o))
            (p : E.SymProduct) (k l i : ℕ) (δ₁ η₁ : ℝ) (σ₀ : Option ℂ)
            (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η q v (G x.1) G₂ p k l i δ₁ η₁
              σ₀), N.IsStill η y' G₂ → (F n).action y.1.1 + y.2 ≤ a → ∀ᶠ r in atTop,
          ∀ D, (F n).HasLabelDegrees Q
            (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D →
          let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
          let B := Q.opposite.datum r
          let α := (F n).reducibleValue (A n) / 4 * r ^ 2
          ∃ hw : Q.opposite.AreForms r fun t => r • AffineMap.lineMap G₂.field (G x.1).field
              (Real.smoothTransition t), ∀ (N₁ : hw.toPath.Net (Icc 0 1)) {κ' Q' : Type}
            {l' : Fin 2 → GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2}
            {ρ' : κ' → Weight} {η' : κ' → Y → Fin 3 → ℝ} {x₀ : Fin 2 → κ' → ℝ}
            {c₀ : Q' → ℝ → κ' → ℝ} {V' : Set ((κ' → ℝ) × (κ' → ℝ))} {J : Finset κ'}
            {r₀ E₀ h ε' E' C' v₀ v₁ : ℝ} {ξ₁ : Y → Fin 3 → ℝ} {k₀ : κ'} {q' : Q'}
            (L : B.CurveLine lab l' ρ' η' x₀ c₀ V' J r₀ r E₀ h a ε' E' C' v₀ α v₁ ξ₁ k₀ q'),
          E₀ ≤ D₁ * r → (l' 0).label = y → (l' 1).label = x →
          (l' 0).degree ≤ (l' 1).degree + 1 → L.primitive = (fun t =>
            r • stoppedForm B.frame R.field (G x.1) G₂ (Real.log r ^ 2) (-t)) →
          (∀ τ, (discMeans (fun h => C h.1) u τ, (F n).pageMeans B.isLocalFrameOn B.field
            fun t => L.path (t + τ)) ∈ V) →
          ∀ {p} (hp : ∀ n, IsTame B.isLocalFrameOn B.field (p n)),
            B.TendsToForm p (r • (G x.1).field) → DataPath.HasNormalRegion L hp fun _ X X' F =>
              X.IsEquiv X' F ∧ DataPath.IsNormalWay N₁ α (X.on hw 0) (X'.on hw 1) F := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Nonempty (E.spinGenerators s) := ⟨x.1⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hi (n : ℕ) : 0 < (F n).reducibleValue (A n) / 4 :=
    div_pos ((F n).reducibleValue_pos (A n)) four_pos
  obtain ⟨γ, η₀, C₂, hη₀, ε₂, hε₂, hclu⟩ := exists_holds_hasClusters (s := s) hE hD hz hF ht hcl
    hshort hwind hv hw hA hx' hLT haL hx ha hm hm1
  obtain ⟨ε₃, hε₃, hfam⟩ := exists_holds_isRegionFamily (s := s) hE hD hz hF ht hcl hshort hpos
    hwind hv hw hA hx' hLT haL hx hm hm1 hC hu hJ hn hy' hκ hℓ C₁ K₁ (ρ := 1 / 4)
    ⟨by norm_num, by norm_num⟩
    (β := fun n => 3 / 4 * ((F n).reducibleValue (A n) / 4))
    (γ := fun n => (F n).reducibleValue (A n) / 4) (fun n => by linarith [hi n])
    fun n => by linarith [hi n]
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 D₁ => ?_⟩
  obtain ⟨hε₁2, hε₁3⟩ := lt_min_iff.1 hε₁
  obtain ⟨V, hV, hfam⟩ := hfam ε₁ hε₁3 hfine K hK hK1 hK2 hK3 (max D₁ 0 + 5 * (π * (|a| + 5)) + 10)
  obtain ⟨μ, hμ, hμη⟩ : ∃ μ > 0, (E.genus + 1 - 1 : ℕ) * μ < η₀ :=
    ⟨η₀ / ((E.genus + 1 - 1 : ℕ) + 1), by positivity, by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm]
      nlinarith⟩
  have hvar := hA.holds_exists_isVariantFamily hF hD ht hv hw
    (x := fun j : Bool => (cond j y.1 x.1).1.1) (fun j => hgT _)
    (x' := fun j => cond j y' (x' x.1)) (by rintro (_ | _); exacts [hx' x.1, hy']) hμ
  refine ⟨V, hV, ((hfam.and (hclu ε₁ hε₁2 hfine K hK hK1 hK2 hK3 μ hμη)).and hvar).mono ?_⟩
  clear hfam hclu hvar
  intro n d H' μ' B η N _ ⟨⟨hfam, hclu⟩, f, hf, hvar⟩ G G₀ Q hG hQ hG₀ hs q v G₂ p k l i δ₁ η₁ σ₀ R
    hG₂ hya
  have hGfr : (G x.1).frame = N.frame := (hG.isStill x.1).frame_eq
  have hQe (r : ℝ) : Q.opposite.frame r = fun k y => -N.frame k y := by
    rw [← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  obtain ⟨Z, hZ, hZf⟩ := hvar true false G₂ (G x.1) hG₂ (hG.isStill x.1)
  obtain ⟨b, hb, hbZ⟩ := (hZ.isMildPath contDiff_id).exists_isZeroEnergy hm hm1
  obtain ⟨C₀, -, hJ3⟩ := DataPath.exists_forall_hasNormalRegion (P := Q.opposite) fun t => by
    rw [hQe, hQe]
  filter_upwards [hfam G G₀ Q hG hQ hG₀ hs q v G₂ p k l i δ₁ η₁ σ₀ R hG₂ C₀,
    hclu G G₀ Q hG hQ hG₀ hs hZ isCompact_Icc hbZ, eventually_ge_atTop 102]
    with r hfam hclu hr D hD'
  intro lab B α
  have hr0 : 0 < r := by linarith
  have hα : 0 < α := mul_pos (hi n) (by positivity)
  have hα' : α = (F n).reducibleValue (A n) / 4 * r ^ 2 := rfl
  have hBx (k) (y : Y) : Q.opposite.frame r k y = -(G x.1).frame k y := by rw [hQe, hGfr]
  have hB₂ (k) (y : Y) : Q.opposite.frame r k y = -G₂.frame k y := by rw [hQe, hG₂.frame_eq]
  set S := Real.log r ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  -- the end forms
  have hQf := Q.opposite.isLocalFrameOn r
  let ξ (u t : ℝ) : Y → Fin 3 → ℝ := r • AffineMap.lineMap (formField (Q.opposite.frame r) G₂.form)
    (stoppedForm (Q.opposite.frame r) R.field (G x.1) G₂ S (-t)) (Real.smoothTransition u)
  have hξ (u : ℝ) : ξ u (S + 1) = r • AffineMap.lineMap (formField (Q.opposite.frame r) G₂.form)
      (formField (Q.opposite.frame r) (G x.1).form) (Real.smoothTransition u) :=
    congrArg (fun f => r • AffineMap.lineMap _ f _) (stoppedForm_of_le hS le_rfl).1
  have hξ0 (t : ℝ) : ξ 0 t = r • formField (Q.opposite.frame r) G₂.form := by
    simp only [ξ, Real.smoothTransition.zero, AffineMap.lineMap_apply_zero]
  have hend (u : ℝ) : r • AffineMap.lineMap G₂.field (G x.1).field (Real.smoothTransition u) =
      exactForm hQf (ξ u (S + 1)) := by
    obtain ⟨H, hH, hH1, hH2⟩ := ExactField.exists_lineMap (G := G₂) (G' := G x.1)
      (hGfr.trans hG₂.frame_eq.symm) (Real.smoothTransition u)
    rw [hξ, ← hH2, ← H.exactForm_smul hQf (fun k y => by rw [hB₂, hH])]
    congr 2
    rw [hH1, AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    rfl
  have hw₀ : Q.opposite.AreForms r fun t => r • AffineMap.lineMap G₂.field (G x.1).field
      (Real.smoothTransition t) := by
    simp only [hend, hξ]
    have h1 (K : ExactField (-o)) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun p : ℝ × Y => formField (Q.opposite.frame r) K.form p.2 :=
      (contMDiff_formField hQf K.isSmoothForm).comp contMDiff_snd
    have h2 := (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp
      (((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).smul
        ((h1 (G x.1)).sub (h1 G₂))).add (h1 G₂))
    exact areForms_exactForm (h2.congr fun p => congrFun (congrArg (r • ·)
      (AffineMap.lineMap_apply_module' (formField (Q.opposite.frame r) G₂.form) _ _)) p.2)
  refine ⟨hw₀, fun N₁ {κ' Q' l' ρ' η' x₀ c₀ V' J r₀ E₀ h ε' E' C' v₀ v₁ ξ₁ k₀ q'} L hE₀ hly hlx
    hld hLp hLV {p} hp hpt => ?_⟩
  have hcl₀ := hclu D hD' hw₀.toPath hQ fun p _ =>
    ⟨funext₂ fun k y => (congrFun₂ (hQe r) k y).trans (by rw [(hZf p).1]), by
      obtain ⟨H, hH, hH1, hH2⟩ := ExactField.exists_lineMap (G := G₂) (G' := G x.1)
        (hGfr.trans hG₂.frame_eq.symm) (Real.smoothTransition p)
      refine congrArg (r • ·) (hH2.symm.trans (funext₂ fun y k => ?_))
      rw [ExactField.field_apply, ExactField.field_apply, (hZf p).1, hH, hG₂.frame_eq, (hZf p).2,
        ← hH1, extDeriv_add H.isSmoothForm (isSmoothForm_differential hf), differential,
        extDeriv_extDeriv (isSmoothForm_functionForm hf), add_zero]⟩
  have hξ1 : ξ 1 = L.primitive := by
    rw [hLp]
    funext t
    simp only [ξ, Real.smoothTransition.one, AffineMap.lineMap_apply_one]
    rfl
  have hflow (t : ℝ) : exactForm hQf (L.primitive t) =
      r • stoppedField R.field (G x.1) G₂ S (-t) := by
    rw [hLp]
    funext y k
    rw [← R.isMovingField.exactForm_stoppedForm hQf hBx]
    exact frameCurl_const_mul hQf r (fun j => (contMDiff_pi_space.1
      ((R.isMovingField.isSmoothFunctionFamily_stoppedForm hBx S).comp
        (contMDiff_const.prodMk contMDiff_id)) j y).mdifferentiableAt (by simp)) k
  have hline := L.isRigidLine
  have hs := hline.isMovingLine.smooth
  have hlab : IsLabelling B.isLocalFrameOn B.field lab :=
    (hcl₀.isClusterLabelling (right_mem_Icc.2 zero_le_one)).isLabelling
  have hearly := hlab.eventually_mem hs hline.isNondegenerate_left.1.toIsStationary.smooth
    hline.isMovingLine.tendsto_atBot L.isOnlyPair_left.mem
  have hlate := hlab.eventually_mem hs hline.isNondegenerate_right.1.toIsStationary.smooth
    hline.tendsto_atTop L.isOnlyPair_right.mem
  have hD₀ : D₁ * r ≤ (max D₁ 0 + 5 * (π * (|a| + 5)) + 10) * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr0.le
    have : 0 ≤ π * (|a| + 5) := by positivity
    linarith [le_max_left D₁ 0]
  obtain ⟨φ, hφ, hφ0, hφ1, hreg⟩ := hfam D hD' L.path
    ⟨hs, fun t _ => (hline.isMovingLine.flow t).trans (congrArg (fun w =>
      -MonopoleFloer.gradient B.isLocalFrameOn B.field (fun _ => (w, 0)) (L.path t)) (hflow t))⟩
    (fun a b hab => (L.integral_le a b hab).trans (hE₀.trans hD₀))
    ⟨l' 0, l' 1, hly, hlx, hld, hearly, hlate⟩ ⟨0, by simpa using hLV⟩
  refine fun {_} => hJ3 L le_rfl (hreg (l' 0)) hφ hξ1 ?_ (by positivity) le_rfl hr0
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ hw₀ hend hcl₀ N₁ hp ?_
  · exact hφ1.trans (congrArg (fun ξ => B.velocityFlux ξ L.path) hξ1)
  · have h1 : (a + 5) * (π * r) ≤ (|a| + 5) * (π * r) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self a]) (by positivity)
    have h2 : 0 ≤ max D₁ 0 * r := by positivity
    rw [div_inv_eq_mul]
    linarith
  · rw [hly]
    exact hya
  · exact ⟨by linarith, by linarith⟩
  · linarith
  · exact fun t => (hξ0 t).trans (hξ0 _).symm
  · linarith
  · have h1 := L.eq_right (le_max_left L.time (S + 1))
    rw [hLp] at h1
    have h2 := h1.symm.trans (congrArg (r • ·)
      (stoppedForm_of_le hS (le_max_right L.time (S + 1))).1)
    exact ((congrArg (exactForm hQf) h2).trans ((G x.1).exactForm_smul hQf hBx r)).symm ▸ hpt

/-- **Guided lines are counted by normal maps**: for a solution that follows a disc, the maps that
count the solutions with nearly the same flux go through the field of the plug. -/
theorem exists_holds_hasNormalRegions {C : (E.Surface × ℝ → ℝ) → ℝ}
    (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) {x y : E.spinGenerators s × ℕ}
    {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j))
      x.1.1.1 y.1.1.1 u)
    (hJ : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u, hu⟩) ((y.2 : ℤ) - x.2))
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1.1) {κ ℓ : ℝ} (hκ : 0 < κ)
    (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) → (∀ p ∈ Manifold3.circleSet E.upper ∩
        Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ D₁ : ℝ, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
        HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
          letI : MeasurableSpace Y := borel Y
          haveI : BorelSpace Y := ⟨rfl⟩
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
          ∀ (q : ℂ → E.SymProduct) (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o))
            (p : E.SymProduct) (k l i : ℕ) (δ₁ η₁ : ℝ) (σ₀ : Option ℂ)
            (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η q v (G x.1) G₂ p k l i δ₁ η₁
              σ₀), N.IsStill η y' G₂ → (F n).action y.1.1 + y.2 ≤ a → ∀ᶠ r in atTop,
          ∀ D, (F n).HasLabelDegrees Q
            (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D →
          let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
          let B := Q.opposite.datum r
          let h := (F n).reducibleValue (A n) / 4 * r ^ 2
          ∃ N₂ : Q.opposite.Nets r, ∀ {q₀ p} (hp : ∀ n, IsTame B.isLocalFrameOn B.field (p n)),
            B.TendsTo q₀ (r • G₀.field) → B.TendsTo p (r • (G x.1).field) →
            Q.opposite.HasNormalRegions r lab r (D₁ * r) (π * r)⁻¹ a h y x
              (fun t => r • stoppedForm B.frame R.field (G x.1) G₂ (Real.log r ^ 2) (-t))
              (fun z => ∀ τ, (discMeans (fun h => C h.1) u τ, (F n).pageMeans B.isLocalFrameOn
                B.field fun t => z (t + τ)) ∈ V) hp fun k => Q.opposite.IsNormalMap r h
                  (r • G₀.field) (r • G₂.field) (r • (G x.1).field) N₂ (q₀ k) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Nonempty (E.spinGenerators s) := ⟨x.1⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₂, hε₂, hreg⟩ := exists_holds_hasNormalRegion (s := s) hE hD hz hF ht hcl hshort hpos
    hwind hv hw hA hx' hLT haL hx ha hm hm1 hC hu hJ hn hy' hκ hℓ C₁ K₁
  obtain ⟨γ, η₀, C₂, hη₀, ε₃, hε₃, hclu⟩ := exists_holds_hasClusters (s := s) hE hD hz hF ht hcl
    hshort hwind hv hw hA hx' hLT haL hx ha hm hm1
  obtain ⟨ε₄, hε₄, hray⟩ := exists_holdsForStars_hasSegment (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx ha hm hm1 hy'
  obtain ⟨ε₅, hε₅, hray'⟩ := exists_holdsForStars_hasSegment (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx ha hm hm1 (hx' x.1)
  refine ⟨min (min ε₂ ε₃) (min ε₄ ε₅), by positivity, fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 D₁ => ?_⟩
  obtain ⟨h23, h45⟩ := lt_min_iff.1 hε₁
  obtain ⟨hε₁2, hε₁3⟩ := lt_min_iff.1 h23
  obtain ⟨hε₁4, hε₁5⟩ := lt_min_iff.1 h45
  obtain ⟨V, hV, hreg⟩ := hreg ε₁ hε₁2 hfine K hK hK1 hK2 hK3 D₁
  obtain ⟨μ, hμ, hμη⟩ : ∃ μ > 0, (E.genus + 1 - 1 : ℕ) * μ < η₀ :=
    ⟨η₀ / ((E.genus + 1 - 1 : ℕ) + 1), by positivity, by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm]
      nlinarith⟩
  have hvar := hA.holds_hasVariants hF hD ht hv hw
    (x := fun j : Bool => (cond j y.1 x.1).1.1) (fun j => hgT _)
    (x' := fun j => cond j y' (x' x.1)) (by rintro (_ | _); exacts [hx' x.1, hy']) hμ
  refine ⟨V, hV, (((hreg.and (hclu ε₁ hε₁3 hfine K hK hK1 hK2 hK3 μ hμη)).and
    ((hray ε₁ hε₁4 hfine K hK hK1 hK2 hK3).exists_scale.and
      (hray' ε₁ hε₁5 hfine K hK hK1 hK2 hK3).exists_scale)).and hvar).mono ?_⟩
  clear hreg hclu hvar hray hray'
  intro n d H' μ' B η N _ ⟨⟨⟨hreg, hclu⟩, ⟨_, hray⟩, _, hray'⟩, l₀, C₃, hN, hN0, hN1⟩ G G₀ Q hG hQ
    hG₀ hs q v G₂ p k l i δ₁ η₁ σ₀ R hG₂ hya
  have hQe (r : ℝ) : Q.opposite.frame r = fun k y => -N.frame k y := by
    rw [← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  obtain ⟨Z, Z', hZ', hway, hZ⟩ := hN.exists_isStraightWay_segment (hN0 G₀ hG.frame_eq hG.form_eq)
    (hN1 false (G x.1) (hG.isStill x.1)) (hN1 true G₂ hG₂)
  have hZf (p) : (Z' p).frame = N.frame := (hway.frame_eq p).trans hG₂.frame_eq
  have hb (p : ℝ × ℝ) : ∃ b, (Z' p).IsZeroEnergy m b := by
    obtain ⟨b, -, hb⟩ := (hZ'.isMildPath (γ := fun _ => p)
      contDiff_const).exists_isZeroEnergy hm hm1
    exact ⟨_, hb 0 (left_mem_Icc.2 zero_le_one)⟩
  choose b hb using hb
  filter_upwards [hreg G G₀ Q hG hQ hG₀ hs q v G₂ p k l i δ₁ η₁ σ₀ R hG₂ hya,
    hclu G G₀ Q hG hQ hG₀ hs hZ' ((isCompact_Icc (a := 0) (b := 7)).prod (isCompact_Icc (a := 0)
      (b := 1))) fun p _ => hb p, hray G G₀ Q hG hQ hG₀ hs (fun _ => G₂) fun _ => hG₂,
    hray' G G₀ Q hG hQ hG₀ hs (fun _ => G x.1) fun _ => hG.isStill x.1]
    with r hreg hclu hray hray' D hD'
  intro lab B h
  obtain ⟨hw₀, hreg⟩ := hreg D hD'
  obtain ⟨P₀, hP₀, hP₀d, hP₀f⟩ := hZ'.exists_dataPath hm (fun y h => by simpa [h] using hm1 y) r
  have hP₀Q (p) : P₀.frame p = Q.opposite.frame r := by rw [hP₀, hQe, hZf]
  obtain ⟨N₂, N₁, hdoor⟩ := hway.exists_isNormalMap (fun p => (hZ p).trans
    (AffineMap.lineMap_apply_module _ _ _).symm) (P := P₀) (fun p => ⟨hP₀Q p, hP₀f p⟩)
    (hP₀d.trans hQ.symm) ((hclu D hD' P₀ hP₀d fun p _ => ⟨hP₀ p, hP₀f p⟩).hasPathWays
      (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 7).prod (convex_Icc 0 1))) (hray' D hD')
    (hray D hD') hw₀
  refine ⟨N₂, fun {q₀ p} hp hq₀ hpt {κ' Q' l' ρ' η' x₀ c₀ V' J r₀ E' C' v₀ v₁ ξ₁ k₀ q'} L hly hlx
    hld hLp hLV => ?_⟩
  refine fun {_} => hasNormalRegion_of_eventually (L := L) (hp := hp)
    (IsNormal := fun _ X X' F => X.IsEquiv X' F ∧
      DataPath.IsNormalWay N₁ h (X.on hw₀ 0) (X'.on hw₀ 1) F)
    (IsNormal' := fun k => Q.opposite.IsNormalMap r h (r • G₀.field) (r • G₂.field)
      (r • (G x.1).field) N₂ (q₀ k)) (fun {_} => hreg N₁ L le_rfl hly hlx hld.le hLp hLV hp hpt.1)
    fun {φ q} hφ hq => ?_
  have hL : exactForm B.isLocalFrameOn (L.primitive (-L.time)) = r • G₂.field := by
    have h1 := L.eq_left (neg_le_neg (le_max_left L.time (Real.log r ^ 2 + 1)))
    have h2 : Real.log r ^ 2 + 1 ≤ - -max L.time (Real.log r ^ 2 + 1) := by simp
    rw [← h1, hLp]
    exact (congrArg (exactForm (Q.opposite.isLocalFrameOn r)) (congrArg (r • ·)
      (stoppedForm_of_le (sq_nonneg _) h2).2)).trans (G₂.exactForm_smul _
        (fun k y => by rw [hQe, hG₂.frame_eq]) r)
  exact (hdoor ⟨hq₀.1.comp hφ.tendsto_atTop, fun n => hq₀.2 (φ n)⟩ (hL ▸ hq)
    ⟨hpt.1.comp hφ.tendsto_atTop, fun n => hpt.2 (φ n)⟩).mono fun n h X X' F hX hX' hF =>
      h hX hX' hF.1 hF.2

end SeibergWitten.HeegaardPlug
