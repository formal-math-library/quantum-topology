/-
The solutions near the surfaces of rigid discs follow the discs.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesBetweenLabels
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscCompetitors
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.DiscLineEnergy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StartMeans

/-!
# The lines near rigid discs

A field follows a rigid disc between two generators of a Heegaard diagram. For each large multiple
of it there is an exact solution near the surface of the disc. It has the clocks of the disc at one
time, so it follows the disc at all times. It leads between all labels of the two generators whose
degrees differ by one, in different gauges.

## Main result

* `SeibergWitten.HeegaardPlug.exists_holds_exists_isRigidLine`
-/

open ContinuousLog Filter FloerAnalysis HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface Set Topology
open Uniformity
open scoped ContDiff Manifold Matrix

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
  (hA : IsAligning F w A P ν ε δ δ₀) (hLT : L ≤ T) {a : ℝ} (haL : a < L)
  (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hLT haL hx hx'

/-- **The lines near the surface of a rigid disc** lead between the labels of its ends, in all
degrees that differ by one, and they follow the disc. -/
theorem exists_holds_exists_isRigidLine {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {C : (E.Surface × ℝ → ℝ) → ℝ} (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) {x y : E.spinGenerators s} {i : ℕ} {Q : Type} [Finite Q]
    {u : Q → C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : ∀ q, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i (u q))
    (hui : ∀ q q' τ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      stripForm (u q) (s, t) = stripForm (u q') (s, t + τ)) → q = q')
    (hus : ∀ v, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i v → ∃ q τ,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, stripForm v (s, t) = stripForm (u q) (s, t + τ)) (q : Q)
    {y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
    (hy' : ∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ) :
    ∃ ε₀ > 0, ∃ D₁ : ℝ, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ W ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o)), direction N.isFrame v = m →
        N.IsStill η y' G₂ → ∀ (k : ℕ) (δ₁ η₁ : ℝ)
          (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η
            (fun ζ => stripForm (u q) (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + i) 1 δ₁ η₁),
        (F n).action y.1.1 + (k + i : ℕ) ≤ a → ∀ x₁ x₂ z, R.AreLines y.1.1 ε₁ x₁ x₂ z →
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
        let Suits (l : Fin 2 → GradedLabel act) := (l 0).label = (y, k + i) ∧ (l 1).label = (x, k) ∧
          (l 0).degree = (l 1).degree + 1 ∧ ∀ i, ∃ x ∈ lab (l i), IsSmoothField x
        (∃ l, Suits l) ∧ ∀ l, Suits l →
          ∃ (left right : MonopoleFloer.Field Y) (path : ℝ → MonopoleFloer.Field Y),
            (∃ γ ∈ gaugeGroup Y, ∀ t, path t =
              gaugeField B.isLocalFrameOn B.field γ (reverseField (z r) t)) ∧
            B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 23)
              (fun i t => R.weight i (-t)) R.test left right path ∧
            left ∈ lab (l 0) ∧ right ∈ lab (l 1) ∧
            (∀ᶠ t in atBot, path t ∈ lab (l 0)) ∧ (∀ᶠ t in atTop, path t ∈ lab (l 1)) ∧
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 path t) ^ 2 ≤ D₁ * r) ∧
            ∀ τ, (discMeans (fun h => C h.1) (u q) τ,
              (F n).pageMeans B.isLocalFrameOn B.field fun t => path (t + τ)) ∈ W := by
  classical
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hinj : Function.Injective fun x : E.spinGenerators s => x.1.1 :=
    Subtype.val_injective.comp Subtype.val_injective
  obtain ⟨hw', hJ, -, hi⟩ := hu q
  have hi' : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u q, hw'⟩) i := by rwa [hz]
  have hy'' (z j) : P j (Function.update x' y y' z j) ∈ SymmetricProductSpace.points z.1.1 := by
    obtain rfl | h := eq_or_ne z y
    · simpa using hy' j
    · simpa [h] using hx' z j
  obtain ⟨ε₁, hε₁, D₁, henergy⟩ := exists_holds_integral_le hD hF ht hpos hwind hv hw hA hLT haL hx'
    hm hm1
  obtain ⟨ε₂, hε₂, hmeans⟩ := exists_holds_abs_pageMeans_sub_lt hD hF hwind hA hm hm1 hw' hJ hi' hC
  obtain ⟨ε₃, hε₃, hturn⟩ := exists_holds_isReference (s := s) hE hD hz hF ht hcl hshort
    hwind hv hm hm1 hLT haL hw hA hx
  obtain ⟨ε₄, hε₄, hfollow⟩ := exists_forall_mem_of_sum_pageMeans_le hE hD hz hF ht hcl hshort hwind
    hv hw hA hLT haL hx hx' hm hm1 hC hu hui hus q
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), by positivity, D₁,
    fun ε' hε' hfine K hK hK1 hK2 hKlog W hW => ?_⟩
  simp only [lt_min_iff] at hε'
  obtain ⟨hε'1, hε'2, hε'3, hε'4⟩ := hε'
  obtain ⟨J, r₀, hr₀, hfollow⟩ := hfollow ε' hε'4 hfine K hK hK1 hK2 hKlog W hW
  obtain ⟨e, he, heJ⟩ : ∃ e > 0, J.card * e ^ 2 ≤ r₀ := by
    refine ⟨√(r₀ / (J.card + 1)), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity), mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  have hT (n k : ℕ) {x : E.spinGenerators s} (h : (F n).action x.1.1 + k ≤ a) : k < T := by
    obtain ⟨n', hn⟩ := hv.exists
    have h1 : 0 ≤ (F n).action x.1.1 := by
      rw [hF.action_eq n, ← hF.action_eq n']
      refine PlugField.action_nonneg hn.hasMildZeros fun hp => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) hp).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    linarith
  have hxy (n : ℕ) : (F n).action x.1.1 ≤ (F n).action y.1.1 + i := by
    rw [hF.action_eq]
    rcases (F 0).action_lt_of_isHolomorphicDisk hD hz hshort hw' hJ hi' with h | h
    · have h1 : x.1.1 = y.1.1 := (hw'.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (h _)
      rw [h1]
      exact le_add_of_nonneg_right (Nat.cast_nonneg i)
    · exact h.le
  have hthin : HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} _ _ => (F n).IsThin :=
    .of_eventually ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn)
  refine (((hA.holds_exists_page_eq hF hD hw (hgT x) (hx' x)).and
    (hthin.and (henergy ε' hε'1 hfine hw' hJ hy' hκ hℓ C₁ K₁))).and
      ((HoldsForFineFields.finite_forall fun j : J => hmeans ε' hε'2 hfine hκ hℓ C₁ j he D₁).and
        ((hturn ε' hε'3 hfine K hK hK1 hK2 hKlog x' _ hx' hy'').and (hfollow D₁)))).mono
          fun {n d H' μ B} η N _ h => ?_
  obtain ⟨⟨⟨hd, hμ, hB, -⟩, hthin, henergy⟩, hmeans, hturn, hfollow⟩ := h
  intro G G₀ Q hG hQ hG₀ hs v G₂ hvN hG₂ k δ₁ η₁ R ha' x₁ x₂ z hz
  obtain rfl := hQ
  obtain ⟨f, hf, hfN, hfQ⟩ : ∃ f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ ∧ (∀ k x, f k x = -N.frame k x) ∧
        ∀ r, (Q.opposite.datum r).frame = f :=
    ⟨_, (Q.opposite.datum 0).isLocalFrameOn, fun k x =>
      congrArg Neg.neg (congrFun (congrFun ((hG.isFieldPath.frame_eq 0).trans hG.frame_eq) k) x),
      fun r => funext fun i => funext fun y => congrArg Neg.neg (congrFun (congrFun
        ((hG.isFieldPath.frame_eq r).trans (hG.isFieldPath.frame_eq 0).symm) i) y)⟩
  have hkx : (F n).action x.1.1 + k ≤ a := by
    have h1 := hxy n
    push_cast at ha'
    linarith
  have hG' : N.IsStar η (Function.update x' y y') (Function.update G y G₂) G₀ Q :=
    { hG with
      isStill := fun z => by
        obtain rfl | h := eq_or_ne z y
        · simpa using hG₂
        · simpa [h] using hG.isStill z }
  obtain ⟨κ', hκ'⟩ := R.exists_isMotion hfN (hA.isClosed n) (by
    linarith [H'.strictMono_radius (by linarith : 0 < d + 1)])
  have hE := henergy G G₀ Q hG rfl v G₂ hvN hG₂ k _ 1 _ _ none R hkx ha' x₁ x₂ z hz
  have hlines := hz.eventually_forall_exists_isRigidLine hm1 (gen := fun x : E.spinGenerators s =>
    x.1.1) (x := x) (y := y) hD hthin ((hF.isFine_iff n).2 hfine) hK hK1 hK2 hgT hinj hkx ha'
    (hT _ _ hkx) (hT _ _ ha') hG.isFieldPath hG.frame_eq hvN (v := fun x => (G x).field)
    (v' := fun x => (Function.update G y G₂ x).field) rfl (by simp)
    ((hturn G _ G₀ Q hG hG' rfl hs).mono fun r h => h y (k + i)) hE
  have hmeans := fun j : J => hmeans j _ v (G x) G₂ k 1 _ _ none R hvN (hT _ _ ha') x₁ x₂ z hz hE f
    hf hfN
  filter_upwards [hlines, eventually_all.2 hmeans, hfollow G G₀ Q hG rfl hG₀ hs κ',
    hz.eventually_isMovingLine] with r h1 h2 h3 h4 D hD lab B' act Suits
  obtain rfl := hfQ r
  obtain ⟨hex, h1⟩ := h1 D hD
  refine ⟨hex, fun l hl => ?_⟩
  obtain ⟨left, right, path, ⟨γ, hγ, hpath⟩, hline, hleft, hright, hat, hat', hE⟩ := h1 l hl
  refine ⟨left, right, path, ⟨γ, hγ, hpath⟩, hline, hleft, hright, hat, hat', hE, ?_⟩
  refine ((h3 D hD _ (hκ' r) path ⟨hline.isMovingLine.smooth, fun t _ => hline.isMovingLine.flow t⟩
    hE ?_ (l 0) hat).2 (l 1) hat' hl.2.2.1.le).2 k hl.1 hl.2.1
  have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun p : ℝ × Y => (-p.1, p.2) :=
    (contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hs : IsSmoothFamily (reverseField (z r)) :=
    ⟨(h4.2.smooth.1.comp h0).neg, h4.2.smooth.2.comp h0⟩
  have h5 : (F n).pageMeans B'.isLocalFrameOn B'.field path =
      (F n).pageMeans B'.isLocalFrameOn B'.field (reverseField (z r)) := by
    rw [funext hpath]
    exact (F n).pageMeans_gaugeField (SeibergWitten.contMDiff_direction B'.isLocalFrameOn B'.field
      B'.contMDiff_field B'.field_ne_zero) B'.field_ne_zero hγ (isSmoothField_slice hs)
  rw [h5]
  refine (Finset.sum_le_card_nsmul J _ (e ^ 2) fun j hj => ?_).trans (by simpa using heJ)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h2 ⟨j, hj⟩).le 2

end SeibergWitten.HeegaardPlug
