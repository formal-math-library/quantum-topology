/-
The energy of the solutions near the surfaces of holomorphic discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FirstLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.LineFall
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartFlux
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine
import Canon.Lemmas.SeibergWitten.VortexSurface.VelocityEnergy

/-!
# The energy of lines near discs

A field follows a holomorphic disc between two generators of a Heegaard diagram. For a large
multiple of it we bound the energy of the exact solutions near the surface of the disc. If the plug
is fine, the bound does not depend on the field: each bound of the energy bounds the flux of the
curvature, and this gives a bound that is better by half.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_integral_le`
-/

open Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A bound that is improved by half each time. -/
private theorem of_forall_half {P : ℝ → Prop} (hP : ∀ {E E' : ℝ}, E ≤ E' → P E → P E') {D E₀ : ℝ}
    (hD : 0 ≤ D) (h₀ : P E₀) (h : ∀ E ≥ 0, P E → P (D + 1 / 2 * (1 + E))) : P (2 * D + 2) := by
  have h1 (n : ℕ) : P (2 * D + 1 + |E₀| / 2 ^ n) := by
    induction n with
    | zero => exact hP (by simp; linarith [le_abs_self E₀]) h₀
    | succ n ih => exact hP (by rw [pow_succ]; field_simp; linarith) (h _ (by positivity) ih)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |E₀| (one_lt_two (α := ℝ))
  exact hP (by linarith [(div_le_one (by positivity)).2 hn.le]) (h1 n)

/-- There are numbers for which the monopoles have the degrees of their labels. -/
private theorem exists_forall_isGraded {M : Type} {S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    [ConnectedSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
    {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
    {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
    (F : PlugField o ι a b c thin T L) (Q : DataPath M) {r : ℝ} (hr : 0 < r) (d : M → Fin 3 → ℝ)
    (ε a' : ℝ) {J : Type*} (gen : J → SymmetricProductSpace S g) :
    ∃ E : SymmetricProductSpace S g × ℕ → MonopoleFloer.Field M → ℤ, ∀ w x,
      (Q.opposite.datum r).IsGraded (F.gradedSet d ε r a' E gen) w x := by
  have h0 (p : MonopoleFloer.Field (Q.opposite.datum r).Slice) : ∃ k,
      (∃ i, (Q.opposite.datum r).HasDegree p i) → (Q.opposite.datum r).HasDegree p k := by
    by_cases h : ∃ i, (Q.opposite.datum r).HasDegree p i
    exacts [h.imp fun _ h _ => h, ⟨0, fun h' => absurd h' h⟩]
  choose f hf using h0
  refine ⟨fun _ w => -f (w.1, √r • w.2), fun w x l _ p hp ⟨_, hpN⟩ => ?_⟩
  have h1 := neg_inj.1 hp.2.2
  rw [smul_inv_smul₀ (Real.sqrt_pos.2 hr).ne'] at h1
  exact h1 ▸ hf p (SliceDatum.exists_hasFlow (SliceDatum.zeroPart_mem_symmOps
    (D := Q.opposite.datum r) hpN.1.smooth))

/-- Stopped fields have vacua. -/
private theorem IsMovingField.exists_isVacuumData {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} {F : ℝ → ExactField o} {A : Set M} {G₁ G₂ : ExactField o}
    (h : IsMovingField F A G₁ G₂) {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (heG : G₁.frame = e)
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v))
    (hv1 : ∀ x, direction he v x ⬝ᵥ direction he v x = 1) (S : ℝ) :
    ∃ (W : ℝ → M → Fin 3 → ℝ) (τ : ℝ → M → Fin 3 → Fin 3 → ℝ), ∀ t,
      IsVacuumData he v (stoppedField F G₁ G₂ S t) (W t) (τ t) := by
  obtain ⟨C, hC⟩ := h.exists_derivSize_stoppedField_le 0
  obtain ⟨K, hK⟩ := h.exists_frameCurl_eq_stoppedField he heG
  borelize M
  obtain ⟨W, τ, hW, -⟩ := LargeField.exists_isVacuumData (W := ℝ) (he := fun _ => he)
    (u := fun _ => v) (v := stoppedField F G₁ G₂ S) (isFrameFamily_const he)
    (LargeField.isSmoothFunctionFamily_const hv) (fun _ => hv1) (hC S).1 fun t x => by
      obtain ⟨l, hl, hlt⟩ := hK S t
      simpa only [(hlt _).2] using FrameHodge.codifferential_frameCurl he hl x
  exact ⟨W, τ, hW⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hD : IsPlugDiagram E.upper E.lower c T) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hpos : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hD hF ht hpos hwind hv hw hA hLT haL hx'

/-- **The energy of the lines near the surfaces of discs** is at most a multiple of the strength,
which does not depend on the moving field. -/
theorem exists_holds_integral_le {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ y, m y ⬝ᵥ m y = 1) : ∃ ε₀ > 0, ∃ D : ℝ, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ {x y : E.spinGenerators s} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)},
      IsWhitneyDisk (torus fun j => range (E.upper j)) (torus fun j => range (E.lower j))
        x.1.1 y.1.1 u →
      IsHolomorphicDisk 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) (complexStructurePath _) u →
      ∀ {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ},
        (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) → ∀ {κ ℓ : ℝ}, 0 < κ → 0 < ℓ →
      ∀ (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m →
        ∀ (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o)), direction N.isFrame v = m →
        N.IsStill η y' G₂ → ∀ (k l i : ℕ) (δ₁ η₁ : ℝ) (σ₀ : Option ℂ)
          (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η
            (fun ζ => stripForm u (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k l i δ₁ η₁ σ₀),
        (F n).action x.1.1 + k ≤ a → (F n).action y.1.1 + l ≤ a →
        ∀ x₁ x₂ z, R.AreLines y.1.1 ε₁ x₁ x₂ z → ∀ᶠ r in atTop, ∀ t₀ t₁, t₀ ≤ t₁ →
          ∫ t in t₀..t₁, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ D * r := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hT {n k : ℕ} {y : E.spinGenerators s} (h : (F n).action y.1.1 + k ≤ a) : k < T := by
    obtain ⟨n', hn⟩ := hv.exists
    have h1 : 0 ≤ (F n).action y.1.1 := by
      rw [hF.action_eq n, ← hF.action_eq n']
      refine PlugField.action_nonneg hn.hasMildZeros fun hp => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT y) hp).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    linarith
  obtain ⟨ε₀, hε₀, D₀, hfall⟩ := exists_holds_integral_le_flux hD hF ht hv hw hA haL hLT hx' hm hm1
  refine ⟨ε₀, hε₀, 2 * max D₀ 0 + 2,
    fun ε' hε' hfine x y u hu hJ y' hy' κ ℓ hκ hℓ C₁ K₁ => ?_⟩
  refine ((hfall ε' hε' hfine x y y' hy').and (holds_abs_flux_le hD hF ht hpos hwind hw hA hm hm1
    (hgT x) (hgT y) hu hJ hfine hκ hℓ C₁ K₁ one_half_pos)).mono
      fun {n d H' μ B} η N _ ⟨hfall, hflux⟩ => ?_
  intro G G₀ Q hG hQ v G₂ hvN hG₂ k l i δ₁ η₁ σ₀ R hk hl x₁ x₂ z hz
  obtain rfl := hQ
  let B (E : ℝ) : Prop := ∀ᶠ r in atTop, ∀ t₀ t₁, t₀ ≤ t₁ →
    ∫ t in t₀..t₁, fieldNorm N.frame 0 (timeDeriv 1 (z r) t) ^ 2 ≤ E * r
  have hB {E E' : ℝ} (h : E ≤ E') (hE : B E) : B E' := by
    filter_upwards [hE, eventually_ge_atTop 0] with r h1 hr t₀ t₁ ht
    exact (h1 t₀ t₁ ht).trans (by gcongr)
  obtain ⟨E₀, h₀⟩ : ∃ E₀, B E₀ := by
    obtain ⟨E₀, h₀⟩ := hz.exists_hasZeroLimit
    refine ⟨4 * E₀, ?_⟩
    by_contra hcon
    obtain ⟨r, hr', hbad⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually hz.eventually_isMovingLine)
    obtain ⟨n, hn⟩ := (h₀ _ (hasBoundedDerivs_const N.isFrame contMDiff_const) (fun _ _ => rfl) r
      hr').eventually_integral_le.exists
    refine (hbad n).1 fun t₀ t₁ ht => ?_
    rw [mul_assoc]
    exact integral_fieldNorm_sq_le N.isFrame (hbad n).2.2.smooth hn ht
  refine of_forall_half hB (le_max_right D₀ 0) h₀ fun E' hE' hBE => ?_
  filter_upwards [hfall G G₀ Q hG rfl G₂ hG₂ _ κ ℓ C₁ _ v k l i δ₁ η₁ σ₀ R hvN hk hl,
    hflux v (G x) G₂ k l i δ₁ η₁ σ₀ R hvN (hT hl) x₁ x₂ z hz E' hE' hBE,
    AlignedField.RigidSurface.AreLines.eventually_exists_label hm1
      (gen := fun x : E.spinGenerators s => x.1.1) (x := x) (y := y) hz hk hl hG.isFieldPath
        hG.frame_eq hvN, eventually_gt_atTop 0] with r h1 h2 h3 hr t₀ t₁ ht
  obtain ⟨E', hE'⟩ := exists_forall_isGraded (F n) Q hr Q.direction ε' a
    fun x : E.spinGenerators s => x.1.1
  obtain ⟨left, right, l, hl0, hl1, hleft, hright, -, hline⟩ := h3 E' (hE' _ _) (hE' _ _)
  obtain ⟨W, τ, hW⟩ := R.isMovingField.exists_isVacuumData N.isFrame (hG.isStill x).frame_eq
    (v := v) (hvN.symm ▸ hm) (fun y => by rw [hvN, hm1]) (Real.log r ^ 2)
  have h5 (D : SliceDatum) (x : MonopoleFloer.Field D.Slice) :
      x = gaugeField D.isLocalFrameOn D.field (fun _ => 1) x := (gaugeField_one _).symm
  have h4 := h1 _ _ left right _ (z r) _ (const_mem_gaugeGroup norm_one) (fun _ => h5 _ _) hline
    (by simpa only [hl0] using hleft.2.1) (by simpa only [hl1] using hright.2.1) W τ hW t₀ t₁ ht
  refine h4.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right ?_ hr.le))
  exact add_le_add (le_max_left _ _) (h2 W τ hW)

end SeibergWitten.HeegaardPlug
