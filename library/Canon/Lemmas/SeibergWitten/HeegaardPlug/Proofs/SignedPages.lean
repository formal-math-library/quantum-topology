/-
Cobordism maps lower the number of turns of a generator, with signs.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TorsionPeriod
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Classes
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineStars
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelDegrees
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MildPath
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovingCurveLine
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageSolutions
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ClusterLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PageSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.PassagesOfLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SegmentZeroEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SignedShifts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripSigns
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceEnd

/-!
# The action with signs

A variable acts on the clusters of a generator `x` by the lines of a page. For late scales, the
lines from the label with `i + 1` turns to the label with `i` turns count with the common signs of
these labels.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holdsForStars_hasSignedShifts`: **the action on the clusters of
  a generator**, with signs.
-/

open Filter Finsupp FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open ContinuousLog Metric MonopoleFloer Set SeibergWitten
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot (BorderFunction frameSign frameSign_mul_self)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Diagram

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {or : E.Orientations}
  {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}

variable (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (ht : (F 0).HasTime) (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody)
  (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
  (hpos : ∀ y, (F 0).field y ≠ 0 → 0 < (F 0).density y)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0) {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀) (Ω : StripSigns E or P ν δ₀) {a : ℝ} (haL : a < L)
  (hLT : L ≤ T) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA haL hLT hx hx' hm hm1

/-- **The action leads from `(x, i + 1)` to `(x, i)`**, with the common signs of these labels. -/
theorem exists_holdsForStars_hasSignedShifts (x : E.spinGenerators s) : ∃ n₁ : ℕ, ∀ n₀ ≥ n₁,
    HoldsForStars F w A P ν ε δ a x' m Empty.elim fun {n _ _ _ _} sc η N Q r _ G _ lab =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      (∀ {ρ}, (Q.opposite.datum r).IsLimitLine ρ → ∀ σ₀ e e',
        N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e → N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e' →
          ∀ i : ℕ, (F n).action x.1.1 + (i + 1) ≤ a →
            e (x' x, i + 1) * e (x' x, i) = e' (x' x, i + 1) * e' (x' x, i)) ∧
      ∀ {ρ κ}, (Q.opposite.datum r).IsLimitLine ρ → SliceDatum.IsPathSign ρ κ → ∀ σ₀ e,
        N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e →
          HasSignedShifts (A := fun x : E.spinGenerators s => (F n).action x.1.1) Q.opposite r x
            (r • (G x).field) lab a ρ κ fun i => e (x' x, i) := by
  have := AnalyticBridge.finite_generator E
  obtain ⟨B₀, hB₀⟩ := Finite.exists_le fun p : E.spinGenerators s ×
    (Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1)) => |x' p.1 p.2|
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max B₀ T)
  refine ⟨n₁, fun n₀ hn₀ => ?_⟩
  have hn₀ := hn₁.trans (Nat.cast_le.2 hn₀)
  borelize Y
  obtain ⟨X⟩ := (F 0).nonempty_pageDisc hD.closedBall_subset hD.lt
  obtain ⟨ψ, U, hU, hpass⟩ := exists_holds_exists_passageLine hE hD hz hF ht hcl hshort hpos hwind
    hv hw hA haL hLT hx hx' hm hm1 X
  obtain ⟨V, hV, hline⟩ := exists_holds_hasClockSign_page hE hD hz hF ht hcl hwind hv hw hA hx' Ω
    hm hm1 (fun x j => (hB₀ (x, j)).trans ((le_max_left _ _).trans hn₀))
    ((le_max_right _ _).trans hn₀) x X
  obtain ⟨O, hOU, hO, hO0⟩ := mem_nhds_iff.1 (inter_mem hU hV)
  obtain ⟨Z⟩ := X.nonempty_clocks hD.lt (hO.mem_nhds hO0)
  obtain ⟨κ, ℓ, C₁, K₁, hκ, hℓ, e₂, he₂, hline⟩ := hline Z (hOU.trans inter_subset_right)
  obtain ⟨e₀, he₀, hpass⟩ := hpass Z hO hO0 (hOU.trans inter_subset_left) x hκ hℓ C₁ K₁
  obtain ⟨e₁, he₁, hlab⟩ := exists_holds_isClusterLabelling hE hD hz hF ht hcl hshort hwind hv hw hA
    hx' hLT haL hx hm hm1
  refine ⟨min e₀ (min e₁ e₂), lt_min he₀ (lt_min he₁ he₂), fun ε₁ hε₁ hfine K hK hK1 hK2 hK3 => ?_⟩
  obtain ⟨hε₀, hε₁, hε₂⟩ := And.imp_right lt_min_iff.1 (lt_min_iff.1 hε₁)
  obtain ⟨C, hC⟩ : ∃ C, C = 5 * Real.pi * (|a| + 4) + 2 := ⟨_, rfl⟩
  have hC' : 4 * (a + 2) * Real.pi < C := by
    nlinarith [mul_nonneg Real.pi_pos.le (abs_nonneg a), Real.pi_pos,
      mul_le_mul_of_nonneg_left (le_abs_self a) Real.pi_pos.le]
  refine (((hpass ε₁ hε₀ hfine K hK hK1 hK2 hK3 C hC').and (hlab ε₁ hε₁ hfine K hK hK1 hK2 hK3
    (1 / 2) (by norm_num) C)).holdsWithScale.and (hline ε₁ hε₂ hfine)).mono
      fun {n d H μ B} sc η N h G G₀ Q hG hQm hG₀ hs G' _ => ?_
  obtain ⟨⟨hpass, hlab⟩, hline⟩ := h
  obtain ⟨hlabel, hpass⟩ := hpass G G₀ Q hG hQm hG₀ hs
  obtain ⟨β, -, hβ⟩ := hG₀.isMildPath_const.exists_isZeroEnergy hm hm1
  obtain ⟨_, b', -, -, hlab⟩ := hlab G G₀ Q hG hQm hG₀ hs (β 0) (hβ 0 ⟨le_rfl, zero_le_one⟩) 2
    (Q.datum 0).hasDegreePeriod_two
  have : Finite {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} :=
    ((finite_lt_nat ⌈T⌉₊).subset fun k hk => Nat.lt_ceil.2
      ((Nat.cast_lt.2 k.lt_succ_self).trans hk)).to_subtype
  choose v δ₁ η₁ R hδ₁ hη₁ hvm hvs hpage hends x₁ x₂ z hzl hsign using
    fun k : {k : ℕ // ((k + 1 : ℕ) : ℝ) < T} => hline G G₀ Q hG hQm hG₀ hs k.1 k.2
  have hpass := eventually_all.2 fun k => hpass (v k) k.1 _ _ (R k) k.2 (hδ₁ k) (hη₁ k) (hvm k)
    (hvs k) (hpage k) (hends k) _ _ _ (hzl k)
  filter_upwards [hlabel, hpass, eventually_all.2 hsign, hlab, eventually_ge_atTop 1] with r hlabel
    hpass hsign hlab hr D hdeg
  have hcl := ((hlab.2 D hdeg).2.2 x).1
  have hw₁ : r • (G₀.field + (1 : ℝ) • ((G x).field - G₀.field)) = r • (G x).field := by
    rw [one_smul, add_sub_cancel]
  have h0 : 0 ≤ (F n).action x.1.1 := hF.action_nonneg hD hv x.1 n
  have hkT {i : ℕ} (hi : (F n).action x.1.1 + (i + 1) ≤ a) : ((i + 1 : ℕ) : ℝ) < T := by
    push_cast
    linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (Q.opposite.datum r).Slice → Fin 3 → ℝ,
      exactForm (Q.opposite.datum r).isLocalFrameOn ξ = r • (G x).field :=
    ⟨_, (G x).exactForm_smul (Q.opposite.isLocalFrameOn r) (fun k y => congrArg Neg.neg <|
      congrFun₂ ((hG.isFieldPath.frame_eq r).trans (hG.frame_eq.trans (hG.isStill x).frame_eq.symm))
        k y) r⟩
  have hS {i : ℕ} (hi : (F n).action x.1.1 + (i + 1) ≤ a) : ∃ S : (Q.opposite.datum r).PassageLine
      (A := fun x : E.spinGenerators s => (F n).action x.1.1)
      ((F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1) (C * r) (X.point 0) ψ
        ξ x i,
      ∀ {ρ}, (Q.opposite.datum r).IsLimitLine ρ → ∀ σ₀ e, N.IsCommonSign Ω n₀ sc η Q r ρ σ₀ e →
        ∀ s₀ s₁, (Q.opposite.datum r).IsLimitAt (r • (G x).field) S.left s₀ →
          (Q.opposite.datum r).IsLimitAt (r • (G x).field) S.right s₁ →
            (Q.opposite.datum r).HasClockSign ρ (fun j : Fin 2 => (S.weight j.castSucc).1)
              (fun j => S.test j.castSucc) s₀ s₁ S.path
                (frameSign (Pi.basisFun ℝ (Fin 2)) * (e (x' x, i + 1) * e (x' x, i) : ℤˣ)) := by
    obtain ⟨S, hS1, hS2, hS3⟩ := hpass ⟨i, hkT hi⟩ D hdeg _ _ _ hcl (by norm_num)
      ⟨1, ⟨zero_le_one, le_rfl⟩, hw₁⟩ ξ hξ hi
    refine ⟨S, fun {ρ} hρ σ₀ e he => ?_⟩
    have h1 := S.isRigidLine
    rw [hξ, hS1, show (fun j : Fin 2 => (S.weight j.castSucc).1) = _ from funext hS2,
      show (fun j : Fin 2 => S.test j.castSucc) = _ from funext hS3] at h1
    rw [hS1, show (fun j : Fin 2 => (S.weight j.castSucc).1) = _ from funext hS2,
      show (fun j : Fin 2 => S.test j.castSucc) = _ from funext hS3]
    exact hsign ⟨i, hkT hi⟩ ρ hρ σ₀ e he _ _ h1
  refine ⟨fun {ρ} hρ σ₀ e e' he he' i hi => ?_, fun {ρ κ'} hρ hκ' σ₀ e he => ?_⟩
  · obtain ⟨S, hS⟩ := hS hi
    obtain ⟨s₀, h₀⟩ := S.isRigidLine.isNondegenerate_left.exists_isLimitAt
    obtain ⟨s₁, h₁⟩ := S.isRigidLine.isNondegenerate_right.exists_isLimitAt
    rw [hξ] at h₀ h₁
    have h1 := (hS hρ σ₀ e he s₀ s₁ h₀ h₁).eq (hS hρ σ₀ e' he' s₀ s₁ h₀ h₁)
    exact Units.ext (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (frameSign_mul_self _)) h1)
  · have h1 := hasSignedShifts_of_passageLine
      (A := fun x : E.spinGenerators s => (F n).action x.1.1) hcl (by positivity) (by norm_num)
      (by
        rw [div_inv_eq_mul, hC]
        nlinarith [mul_le_mul_of_nonneg_left (le_abs_self a)
          (mul_nonneg Real.pi_pos.le (zero_le_one.trans hr))])
      ⟨zero_le_one, le_rfl⟩ (hw₁.trans hξ.symm) (hp := by rw [hw₁]; exact hlabel D hdeg)
      hρ hκ' (e := fun i => e (x' x, i)) fun i hi => by
        obtain ⟨S, hS⟩ := hS hi
        rw [hw₁]
        exact ⟨S, hS hρ σ₀ e he⟩
    rwa [hw₁] at h1

end Diagram

end SeibergWitten.HeegaardPlug
