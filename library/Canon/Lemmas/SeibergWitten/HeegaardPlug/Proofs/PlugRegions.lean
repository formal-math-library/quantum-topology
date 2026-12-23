/-
The lines of rigid surfaces have regions of solutions.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ConstantDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscVacuum
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingRegion
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FollowedDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LevelEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillFamilies
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentClusters
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentZeroEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceSpeed

/-!
# Guided lines have regions of solutions

A rigid surface has a moving field that follows a holomorphic disc. We consider large multiples of
its one-forms, and of those between them and their late end. Solutions that follow the disc have
nearly the same flux, and those with this flux do not rise.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_isRegionLine`
-/

open Complex ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric
open MonopoleFloer Set Topology Uniformity
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open SymmetricProductSpace
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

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
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx'

/-- **Guided lines have regions of solutions**: the fluxes of the solutions that follow a disc are
nearly equal, and no solution from a label to the same label lies on the border. This holds for all
lines between the constant one at the late end and the guided one. -/
theorem exists_holds_isRegionLine (hLT : L ≤ T) {a : ℝ} (haL : a < L)
    (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {C : (E.Surface × ℝ → ℝ) → ℝ} (hC : letI : MeasurableSpace Y := borel Y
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
    (hℓ : 0 < ℓ) (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (1 / 2))
    {β γ : ℕ → ℝ} (hβ : ∀ n, 0 < β n) (hγ : ∀ n, β n < γ n) :
    ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ → ∀ K : Set E.Surface, IsClosed K →
      Disjoint K (c.symm '' closedBall 0 1) → (∀ p ∈ Manifold3.circleSet E.upper ∩
        Manifold3.circleSet E.lower, Disjoint K (chartDisc p ε₁)) →
      (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
      ∀ D₀ : ℝ, ∃ V ∈ 𝓤 (Weight × PageFunction c → ℝ),
        HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
          letI : MeasurableSpace Y := borel Y
          haveI : BorelSpace Y := ⟨rfl⟩
          ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
          (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
          ∀ (q : ℂ → E.SymProduct) (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o))
            (p : E.SymProduct) (k l i : ℕ) (δ₁ η₁ : ℝ) (σ₀ : Option ℂ)
            (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η q v (G x.1) G₂ p k l i δ₁ η₁
              σ₀), N.IsStill η y' G₂ → ∀ C₀ : ℝ, ∀ᶠ r in atTop,
          let B := Q.opposite.datum r
          let S := Real.log r ^ 2
          let ξ (u t : ℝ) : Y → Fin 3 → ℝ := r • AffineMap.lineMap (formField B.frame G₂.form)
            (stoppedForm B.frame R.field (G x.1) G₂ S (-t)) (Real.smoothTransition u)
          ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = 0 ∧ ∀ D, (F n).HasLabelDegrees Q
            (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ε₁ r K D →
          let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
          (∀ z, IsFlowOn B.isLocalFrameOn B.field
              (fun t _ => (r • stoppedField R.field (G x.1) G₂ S (-t), 0)) univ z →
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r) →
            (∃ l l', l.label = y ∧ l'.label = x ∧ l.degree ≤ l'.degree + 1 ∧
              (∀ᶠ t in atBot, z t ∈ lab l) ∧ ∀ᶠ t in atTop, z t ∈ lab l') →
            (∃ σ, ∀ τ, (discMeans (fun h => C h.1) u τ,
              (F n).pageMeans B.isLocalFrameOn B.field fun t => z (t + (σ + τ))) ∈ V) →
            |B.velocityFlux (ξ 1) z - φ 1| ≤ ρ / 2 * r) ∧
          ∀ u ∈ Icc (0 : ℝ) 1, ∀ φ', |φ' - φ u| ≤ ρ * r → ∀ l,
            B.IsRegionLine lab l r (ρ * r) (π * r)⁻¹ a (1 / 2) (D₀ * r) C₀ (β n * r ^ 2)
              (γ n * r ^ 2) ((F n).reducibleValue (A n) * r ^ 2) (S + 1) (ξ u) φ' := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have h0 (n : ℕ) (x : E.spinGenerators s) : 0 ≤ (F n).action x.1.1 := by
    obtain ⟨n', hn⟩ := hv.exists
    rw [hF.action_eq n, ← hF.action_eq n']
    refine PlugField.action_nonneg hn.hasMildZeros fun hp => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) hp).1
    exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
  have hz0 : c.symm 0 ∉ Manifold3.circleSet E.upper := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
  -- the disc and the constant discs
  let X (i : Option (E.spinGenerators s × Fin (⌊a⌋₊ + 1))) : E.spinGenerators s × ℕ :=
    i.elim x fun p => (p.1, p.2)
  let X' (i : Option (E.spinGenerators s × Fin (⌊a⌋₊ + 1))) : E.spinGenerators s × ℕ :=
    i.elim y fun p => (p.1, p.2)
  let U (i : Option (E.spinGenerators s × Fin (⌊a⌋₊ + 1))) :
      C(closedBall (0 : ℂ) 1, E.SymProduct) := i.elim u fun p => .const _ p.1.1.1
  have hU (i) : IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j))
      (X i).1.1.1 (X' i).1.1.1 (U i) := by
    cases i
    exacts [hu, isWhitneyDisk_constDisc (hgT _)]
  have hUJ (i) : IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _)
      (U i) := by
    cases i
    exacts [hJ, PlaneModel.isHolomorphicDisk_constDisk _ _]
  have hUn (i) : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨U i, hU i⟩)
        (((X' i).2 : ℤ) - (X i).2) := by
    cases i with
    | none => exact hn
    | some i =>
      have h1 := hasClassMultiplicity_constDisc (hgT i.1) hz0
      simpa [X, X', U] using h1
  obtain ⟨ε₁, hε₁, hflux⟩ := exists_forall_abs_integral_vacuum_le hD hF hw hA hm hm1
    (q := fun x : E.spinGenerators s => x.1.1) hgT ht hpos hwind hU hUJ hUn hκ hℓ C₁ K₁
      (fun h => C h.1) (half_pos hρ.1)
  obtain ⟨ε₂, hε₂, hfol⟩ := exists_holds_forall_follows (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx hm hm1 hC
  obtain ⟨μ, hμ, ε₃, hε₃, hend⟩ := exists_holds_forall_isLevelEnd (s := s) hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx hm hm1
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, fun ε' hε' hfine K hK hK1 hK2 hK3 D₀ => ?_⟩
  obtain ⟨hε'1, hε'⟩ := lt_min_iff.1 hε'
  obtain ⟨hε'2, hε'3⟩ := lt_min_iff.1 hε'
  obtain ⟨V, hV, hflux⟩ := hflux ε' hε'1 hfine a D₀ fun x k hk => by linarith [h0 0 x]
  refine ⟨V, hV, ?_⟩
  have hvar := hA.holds_exists_isVariantFamily hF hD ht hv hw
    (x := fun j : Bool => (cond j y.1 x.1).1.1) (fun j => hgT _)
    (x' := fun j => cond j y' (x' x.1)) (by rintro (_ | _); exacts [hx' x.1, hy']) hμ
  have hrad : HoldsForFineFields F w A P ν ε δ fun {_ _ H' _ B'} _ _ => H'.radius 0 < B' :=
    .of_isFlat ⟨0, 0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ => .of_forall
      fun _ H' _ _ => (eventually_gt_atTop (H'.radius 0)).mono fun _ h => .of_forall fun _ =>
        .of_forall fun _ _ _ => h⟩
  refine .of_hasSmallVolume (((hflux.and (hfol ε' hε'2 hfine K hK hK1 hK2 hK3 V hV D₀)).and
    ((hend ε' hε'3 hfine K hK hK1 hK2 hK3 D₀).and ((hvar.and hrad).and
      (hA.holds_integral_lineMap_le hw (ℓ := ℓ) hκ C₁ K₁ (β := fun n => (γ n - β n) / 2)
        fun n => half_pos (sub_pos.2 (hγ n)))))).mono ?_)
  intro n d H' μ' B' η N _ ⟨⟨hflux, hfol⟩, hend, ⟨⟨f, hf, hvar⟩, hrad⟩, hspeed⟩ hvol G G₀ Q hG hQm
    hG₀ hQs q v G₂ p k l i δ₁ η₁ σ₀ R hG₂ C₀
  -- the frames
  have hfr : (G x.1).frame = N.frame :=
    (R.isMovingField.frame_eq 0).symm.trans (R.isGuided.frame_eq 0)
  have hfr' : G₂.frame = N.frame := R.isMovingField.frame_end_eq.trans hfr
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y, ∀ k y, e k y = -N.frame k y :=
    ⟨_, fun _ _ => rfl⟩
  have hQe (r : ℝ) : Q.opposite.frame r = e := by
    funext k y
    rw [he, ← hG.frame_eq, ← hG.isFieldPath.frame_eq r]
    rfl
  have hef : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ :=
    hQe 0 ▸ Q.opposite.isLocalFrameOn 0
  have hdir := ExactField.direction_eq (G := N.toExactField) hm1
  have hopp : AreOpposite e N.frame (fun y => ∑ k, m y k • e k y) (fun y => N.vector (m y) y) 0 0 :=
    ⟨funext fun k => funext fun y => by rw [he, neg_neg], funext fun y => by
      simp [ExactField.vector, he], fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  -- the fields between the ends
  obtain ⟨Z, hZ, hZf⟩ := hvar true false G₂ (G x.1) hG₂ (hG.isStill x.1)
  have hZm : IsMildPath Z := hZ.isMildPath contDiff_id
  obtain ⟨b, hb, hbZ⟩ := hZm.exists_isZeroEnergy hm hm1
  obtain ⟨κ', hκ'⟩ := R.isMovingField.exists_isMotion_lineMap (F := F n) (e := e)
    (fun k y => by rw [he, hfr]) (hA.isClosed n)
      fun y => R.isGuided.form_eq_of_notMem R.isMovingField hrad
  filter_upwards [hflux q v ![G x.1, G₂] p k l i δ₁ η₁ R e hef he,
    hfol G G₀ Q hG hQm hG₀ hQs e hef κ',
    hend G G₀ Q hG hQm hG₀ hQs Z hZm (fun p _ => hZ.isVariant p) _ (hβ n),
    hspeed hvol q v (G x.1) G₂ p k l i δ₁ η₁ σ₀ R e hef he C₀, eventually_gt_atTop 0]
    with r hflux hfol hend hspeed hr
  intro B S ξ
  obtain rfl := hQm
  obtain rfl := hQe r
  have hS : 0 ≤ S := sq_nonneg _
  have hq (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hn := hdir.symm ▸ hm
  have hn1 (y : Y) := (congrArg (fun v => v y ⬝ᵥ v y) hdir).trans (hm1 y)
  obtain ⟨φ, hφ, hφ0, hflux'⟩ := R.exists_curvatureFlux_eq (hf := Q.opposite.isLocalFrameOn r)
    hopp hn hn1 hf hb (fun u hu => ⟨(hZ.isVariant u).hasMildZeros, (hZf u).1, (hZf u).2,
      hdir.symm ▸ hbZ u hu⟩) r hS
  have hest {u' : ℝ} (hu' : u' ∈ Icc (0 : ℝ) 1) (i) {z : ℝ → MonopoleFloer.Field Y} (D)
      (hz : IsFlowOn B.isLocalFrameOn B.field (fun t _ => (r • AffineMap.lineMap G₂.field
        (stoppedField R.field (G x.1) G₂ S (-t)) (Real.smoothTransition u'), 0)) univ z)
      (hzE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 z t) ^ 2 ≤ D₀ * r)
      (hl : ∃ l l', l.label = X' i ∧ l'.label = X i ∧ l.degree ≤ l'.degree + 1 ∧
        (∀ᶠ t in atBot, z t ∈ (F n).gradedSet Q.direction ε' r a D
          (fun x : E.spinGenerators s => x.1.1) l) ∧ ∀ᶠ t in atTop, z t ∈
            (F n).gradedSet Q.direction ε' r a D (fun x : E.spinGenerators s => x.1.1) l')
      (hσ : ∃ σ, ∀ τ, (discMeans (fun h => C h.1) (U i) τ,
        (F n).pageMeans B.isLocalFrameOn B.field fun t => z (t + (σ + τ))) ∈ V) :
      |B.velocityFlux (ξ u') z - φ u'| ≤ ρ / 2 * r := by
    obtain ⟨-, W, τ, hW, h1⟩ := hflux' u' hu'
    have h2 := hflux _ (hq u') D z i hz hzE hl hσ W τ hW
    refine (congrArg (|·|) (h1 z hz.1)).trans_le ?_
    rw [abs_mul, abs_of_pos hr, abs_mul, abs_of_nonneg (hq u').1, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hr.le
  refine ⟨φ, hφ, hφ0, fun D hD => ⟨fun z hz hzE hl hσ => ?_, fun u' hu' φ' hφ' l => ?_⟩⟩
  · refine hest (right_mem_Icc.2 zero_le_one) none D ?_ hzE hl hσ
    simpa using hz
  obtain ⟨F', H₁, hF', ⟨hH, hHf, hHv⟩, -, hF2⟩ := R.isMovingField.exists_lineMap
    (Real.smoothTransition u')
  have hZv {u : ℝ} {K : ExactField (-o)} (hK : K.frame = N.frame)
      (h : (Z u).form = K.form + differential (𝓡 3) f) : (Z u).field = K.field := by
    funext y k
    rw [ExactField.field_apply, ExactField.field_apply, (hZf u).1, hK, h, extDeriv_add
      K.isSmoothForm (isSmoothForm_differential hf), differential, extDeriv_extDeriv
        (isSmoothForm_functionForm hf), add_zero]
  have hlevel {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {K : ExactField (-o)} (hK : K.frame = N.frame)
      (h : (Z u).form = K.form + differential (𝓡 3) f) := hend D hD u hu (b u) (hbZ u hu)
    Q.opposite r (funext₂ fun k y => (he k y).trans (by rw [(hZf u).1])) rfl
      (r • formField B.frame K.form) (by
        rw [hZv hK h]
        exact K.exactForm_smul B.isLocalFrameOn (fun k y => (he k y).trans (by rw [hK])) r)
  refine hF'.isRegionLine (P := Q.opposite) (s := r)
    (fun k y => (he k y).trans (by rw [hH, hfr])) hS
    (hlevel (left_mem_Icc.2 zero_le_one) hfr' (by simpa using (hZf 0).2))
    (hlevel hu' (hH.trans hfr) (by rw [(hZf u').2, hHf]))
    (fun t => congrArg (r • ·) ((hF2 S (-t)).2 _).symm) ?_ (fun z hz hzE l hl => ?_) fun _ => ?_
  · have h1 : φ u' - B.velocityFlux (ξ u') 0 = 4 * π * r * (b 0 - b u') := (hflux' u' hu').1
    rw [div_inv_eq_mul]
    linarith [(abs_le.1 hφ').2, mul_pos hρ.1 hr]
  · simp only [(hF2 S _).1] at hz
    obtain ⟨h1, h2⟩ := hfol D hD _ (hκ' S hS _ (hq u')) z hz hzE l hl
    refine ⟨h1, fun hl' => ?_⟩
    obtain ⟨u₁, σ, h3, h4⟩ := h2 l hl' (by omega)
    obtain ⟨-, h3⟩ := h3.resolve_right fun h => by omega
    have hk : l.label.2 < ⌊a⌋₊ + 1 := by
      obtain ⟨t, ht, -⟩ := hl.exists
      exact Nat.lt_succ_of_le (Nat.le_floor (by linarith [h0 n l.label.1]))
    obtain rfl : u₁ = .const _ l.label.1.1.1 := ContinuousMap.ext h3
    have h5 := hest hu' (some (l.label.1, ⟨l.label.2, hk⟩)) D hz hzE
      ⟨l, l, rfl, rfl, by omega, hl, hl'⟩ ⟨σ, h4⟩
    rw [abs_sub_comm] at hφ'
    exact (abs_sub_le _ _ _).trans_lt ((add_le_add h5 hφ').trans_lt (by nlinarith [hρ.2]))
  · have h1 := mul_pos (sub_pos.2 (hγ n)) (sq_pos_of_pos hr)
    exact (add_le_add le_rfl (hspeed _ (hq u'))).trans_lt (by linarith)

end SeibergWitten.HeegaardPlug
