/-
The lines of a plug from a generator to itself.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PhaseSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.FollowedDiscs
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ReversedUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedForm

/-!
# Lines from a generator to itself

The solutions for large multiples of a stopped field that lead from a generator of a Heegaard
diagram to itself follow the disc that stays at this generator.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_followDisc_const`
-/

open Filter FloerAnalysis HeegaardFloer MonopoleFloer Set Uniformity
open FurtherProofs.MonopoleKnot
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold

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
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hwind hv hw hA hx'

/-- **Lines from a generator to itself** follow the constant disc. -/
theorem exists_holds_followDisc_const (hLT : L ≤ T) {a : ℝ} (haL : a < L)
    (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a) {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {C : (E.Surface × ℝ → ℝ) → ℝ} (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) : ∃ ε₀ > 0, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ V ∈ 𝓤 (Weight × PageFunction c → ℝ), ∀ D₀ : ℝ,
      HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ (K : ℝ → ExactField (-o)) (G₁ G₂ : ExactField (-o)), IsMovingField K (A n) G₁ G₂ →
          (∀ y ∉ A n, G₁.form y = (F n).form y ∧ ∀ i, G₁.frame i y = (F n).frame i y) →
        ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
          (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ), G₁.frame = e →
        ∀ u, direction he u = m → ∀ (x : E.spinGenerators s) (k : ℕ), (F n).action x.1.1 + k ≤ a →
        ∀ (r : ℕ → ℝ) (y₁ y₂ : ℕ → MonopoleFloer.Field Y) (z : ℕ → ℝ → MonopoleFloer.Field Y),
          Tendsto r atTop atTop → (∀ i,
            IsMovingLine he u
              (fun t => r i • stoppedField K G₁ G₂ (Real.log (r i) ^ 2) t) (y₁ i) (y₂ i) (z i) ∧
            (F n).HasLabel m ε₁ x.1.1 k ((y₁ i).1, (√(r i))⁻¹ • (y₁ i).2) ∧
            (F n).HasLabel m ε₁ x.1.1 k ((y₂ i).1, (√(r i))⁻¹ • (y₂ i).2) ∧
            ∀ a b, a ≤ b →
              ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z i) t) ^ 2 ≤ D₀ * r i) →
          ∃ (φ : ℕ → ℕ) (E' : ℝ → E.SymProduct × ℕ → MonopoleFloer.Field Y → ℤ)
            (R : PathSequence (-o)), StrictMono φ ∧ R.strength = r ∘ φ ∧
            (∀ i, R.path i = scaledPath (r (φ i)) (z (φ i))) ∧
            (F n).FollowDisc (A n) m ε₁ a D₀ E' (fun x : E.spinGenerators s => x.1.1)
              (fun h => C h.1) V (.const _ x.1.1) (x, k) (x, k) R := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgen : Function.Injective fun x : E.spinGenerators s => x.1.1 := fun x y h =>
    Subtype.ext (Subtype.ext h)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₂, hε₂, hfol⟩ := exists_holds_forall_follows hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT haL hx hm hm1 hC
  obtain ⟨ε₃, hε₃, hdeg⟩ := exists_holds_of_hasDegrees (s := s) hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT (fun x => (hx x).trans_lt haL) hm hm1
  refine ⟨min ε₂ ε₃, lt_min hε₂ hε₃, fun ε' hε' hfine V hV D₀ => ?_⟩
  obtain ⟨hε'1, hε'2⟩ := lt_min_iff.1 hε'
  obtain ⟨K₀, hK₀, hK1, hK2, hK3⟩ := hfine.exists_forall_hasLogOn hD
  obtain ⟨-, hdeg⟩ := hdeg ε' hε'2 hfine K₀ hK₀ hK1 hK2 hK3 (I := Unit)
    (fun _ {_ _ _ _ _} _ _ _ _ _ _ _ _ => True) fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ => trivial
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn)
  refine (((hfol ε' hε'1 hfine K₀ hK₀ hK1 hK2 hK3 V hV D₀).and hdeg).and hthin).mono
    fun {n _ _ _ _} η N _ ⟨⟨hfol, hdeg⟩, hthin⟩ => ?_
  rintro G G₀ Q hG hQ hG₀ hQs K G₁ G₂ hK hGF _ he rfl u hu x k hk r y₁ y₂ z hr hz
  -- the lines read backwards
  have hf := FurtherProofs.PropertyP.isLocalFrameOn_neg_fun he
  set f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y := fun k y => -G₁.frame k y
  let v y := ∑ j, m y j • f j y
  have hdir : direction hf v = m := funext fun y => direction_sum_smul hf (by
    simpa only [dotProduct, ← sq] using hm1 y)
  have hopp : AreOpposite G₁.frame f u (fun y => -u y) 0 0 :=
    ⟨rfl, rfl, fun _ => Prod.ext (neg_neg 0).symm neg_zero.symm⟩
  choose γ hγ hline using fun i => isMovingLine_reverseField (he := he) (he' := hf)
    (v := v) hopp ((hopp.direction he hf).trans (hu.trans hdir.symm)) (hz i).1
  obtain ⟨κ, hκ⟩ := hK.exists_isMotion (e := f) (fun _ _ => rfl) (hA.isClosed n) hGF
  -- a subsequence with increasing strengths
  obtain ⟨i₀, hi₀⟩ := eventually_atTop.1 (hr.eventually ((eventually_gt_atTop 0).and
    ((hdeg G G₀ Q hG hQ hG₀ hQs ()).and (hfol G G₀ Q hG hQ hG₀ hQs f hf κ))))
  obtain ⟨ψ, hψ, hrψ⟩ := strictMono_subseq_of_tendsto_atTop (hr.comp (tendsto_add_atTop_nat i₀))
  choose! D hD' using fun i (hi : i₀ ≤ i) => (hi₀ i hi).2.1.1
  have key (j : ℕ) (hj : i₀ ≤ j) :
      (∃ l l', l.label = (x, k) ∧ l'.label = (x, k) ∧ l.degree ≤ l'.degree + 1 ∧
        (∀ᶠ t in atBot, reverseField (z j) t ∈
          (F n).gradedSet m ε' (r j) a (D j) (fun x : E.spinGenerators s => x.1.1) l) ∧
        ∀ᶠ t in atTop, reverseField (z j) t ∈
          (F n).gradedSet m ε' (r j) a (D j) (fun x : E.spinGenerators s => x.1.1) l') ∧
      ∀ τ, (discMeans (fun h => C h.1) (.const _ x.1.1) τ,
        (F n).pageMeans hf v fun t => reverseField (z j) (t + τ)) ∈ V := by
    obtain ⟨hr0, -, hfol⟩ := hi₀ j hj
    obtain ⟨_, _, -, -, -, hE'⟩ := hD' j hj
    rw [hQ] at hE'
    have hlab := hthin.isLabelling hm1 hm hK1 hK2 (fun q z w hz hw => (hE' q z w hz hw).2) hf hgT hD
      ((hF.isFine_iff n).2 hfine) hK₀ hr0 a hgen
    have hs := isSmoothField_slice (hline j).smooth
    -- the labels of the ends
    have hend {l : Filter ℝ} [l.NeBot] [l.IsCountablyGenerated] {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
        {y : MonopoleFloer.Field Y} (hy : (F n).HasLabel m ε' x.1.1 k (y.1, (√(r j))⁻¹ • y.2))
        (h : TendsToField f l (reverseField (z j)) (gaugeField hf v g (oppositeField y))) :
        ∃ d : ℤ, ∀ᶠ t in l, reverseField (z j) t ∈ (F n).gradedSet m ε' (r j) a (D j)
          (fun x : E.spinGenerators s => x.1.1) ⟨(x, k), d⟩ := by
      set w := gaugeField hf v g (oppositeField y)
      have hw := h.isSmoothField hf hs
      have hmem : w ∈ (F n).gradedSet m ε' (r j) a (D j) (fun x : E.spinGenerators s => x.1.1)
          ⟨(x, k), -D j (x.1.1, k) (w.1, (√(r j))⁻¹ • w.2)⟩ := by
        refine ⟨hk, ⟨(w.1, (√(r j))⁻¹ • w.2), ⟨hw.1,
          ((√(r j))⁻¹ • ContinuousLinearMap.id ℝ _).contMDiff.comp hw.2⟩,
          hy.of_eq_spinorSMul hm1 hm hg fun q => ?_, fun q => by simp⟩, (neg_neg _).symm⟩
        rw [← hdir]
        exact (spinorSMul_smul _ _ _ _).symm
      obtain ⟨d, ρ, hρ, h1⟩ := hlab.exists_forall_mem hmem hw
      exact ⟨_, (((tendsToField_iff hf hs hw).1 h d).eventually_lt_const hρ).mono fun t ht =>
        h1 _ (hs t) ht⟩
    obtain ⟨d, hd⟩ := hend (hγ j) (hz j).2.2.1 (hline j).tendsto_atBot
    obtain ⟨g, hg, h1⟩ := (hline j).exists_tendsto_atTop
    obtain ⟨d', hd'⟩ := hend hg (hz j).2.1 h1
    obtain ⟨⟨l, hl, h2⟩, h3⟩ := hfol (D j) (hD' j hj) _ (hκ _ (sq_nonneg (Real.log (r j)))) _
      ⟨(hline j).smooth, fun t _ => (hline j).flow t⟩ (fun a b hab => by
        rw [integral_timeDeriv_reverseField (he := he) hopp]
        exact (hz j).2.2.2 _ _ (neg_le_neg hab)) ⟨(x, k), d⟩ hd
    obtain ⟨t, ht, ht'⟩ := (h2.and hd').exists
    obtain rfl := hlab.eq_of_mem ht ht'
    obtain h4 | h4 := hl
    · obtain rfl : d' = d := congrArg GradedLabel.degree h4
      obtain ⟨u', σ, h5, h6⟩ := h3 _ hd' (lt_add_one _).le
      obtain rfl : u' = .const _ x.1.1 := ContinuousMap.ext fun w =>
        (h5.resolve_right fun h => by omega).2 w
      refine ⟨⟨_, _, rfl, rfl, (lt_add_one _).le, hd, hd'⟩, fun τ => ?_⟩
      have h7 := h6 (τ - σ)
      rw [add_sub_cancel] at h7
      have h8 (t : ℝ) : discMeans (fun h : PageFunction c => C h.1) (.const _ x.1.1) t =
          discMeans (fun h : PageFunction c => C h.1) (.const _ x.1.1) 0 := by
        simp [discMeans, discMean, stripForm, diskExtension]
      rwa [h8, ← h8 (τ - σ)]
    · exact absurd h4.1 (lt_irrefl _)
  obtain ⟨E', R, hR, hRr, hRz⟩ := PlugField.exists_followDisc hm hm1 hf
    (fun i => hκ _ (sq_nonneg (Real.log (r (ψ i + i₀))))) hrψ
    (hr.comp ((tendsto_add_atTop_nat i₀).comp hψ.tendsto_atTop))
    (fun i => ⟨(hline (ψ i + i₀)).smooth, fun t _ => (hline (ψ i + i₀)).flow t⟩)
    (fun i a b hab => by
      rw [integral_timeDeriv_reverseField (he := he) hopp]
      exact (hz (ψ i + i₀)).2.2.2 _ _ (neg_le_neg hab))
    (q := fun x : E.spinGenerators s => x.1.1) (fun i => (key _ (Nat.le_add_left _ _)).1)
    (σ := fun _ => 0) fun i τ => by simpa using (key _ (Nat.le_add_left _ _)).2 τ
  refine ⟨fun i => ψ i + i₀, E', R, hψ.add_const i₀, hRr, fun i => (hRz i).trans ?_, hR⟩
  exact congrArg _ (funext fun t => by
    rw [sub_zero, reverseField, reverseField, neg_neg, oppositeField_oppositeField])

end SeibergWitten.HeegaardPlug
