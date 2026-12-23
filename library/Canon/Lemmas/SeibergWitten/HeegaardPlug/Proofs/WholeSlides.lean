/-
The entries of the slides of a turn, as products over small parts.
-/
import Canon.Lemmas.MonopoleFloer.Lines.PartEntries
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideEntry
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SlideParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.TurnCorners

/-!
# Entries of whole slides

In a slide of a turn, a line of a generator slides along a neck. We cut the slide into small parts.
There is one official solution along each part, and the entry of the normal maps along the whole
slide is the product of the signs of these solutions.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_hasEntry_turnSlide`: the entries of the slides of a turn.
-/

open ContinuousLog Filter HeegaardFloer Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SymmetricProductSpace
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real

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
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1) (hLT : L ≤ T) {a : ℝ}
  (haL : a < L) (hx : ∀ x : E.spinGenerators s, (F 0).action x.1.1 ≤ a)
  (ha : ∀ (x : E.spinGenerators s) (i : ℕ), (F 0).action x.1.1 + i ≠ a)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)

/-- The signs of the data of a family of one-forms. -/
private theorem hasSign_of_signs_on {Λ : Type*} {act : Λ → ℝ} {O : OfficialLines} {r r₁ a : ℝ}
    {lab : GradedLabel act → Set (MonopoleFloer.Field Y)} {Q : DataPath Y} {v : ℝ → Y → Fin 3 → ℝ}
    {hv : Q.AreForms r v} {p : ℝ} {X : (Q.datum r).LabelledDatum lab a}
    {g : X.toChange.datum.CriticalClass} {μ : ℤ}
    (h : O.signs r₁ act a (hv.toPath.datum p) lab (X.on hv p) g μ) :
    X.HasSign (O.line (Q.datum r)) (O.path (Q.datum r)) r₁ (v p) g μ := by
  obtain ⟨w, hw, hμ⟩ := h
  obtain rfl : v p = w := congrArg Prod.fst (congrFun hw 0)
  have h1 : O.line (hv.toPath.datum p) = O.line (Q.datum r) :=
    O.line_perturb (Q.datum r) (hv.isTame p)
  have h2 : O.path (hv.toPath.datum p) = O.path (Q.datum r) :=
    O.path_perturb (Q.datum r) (hv.isTame p)
  rw [h1, h2] at hμ
  obtain ⟨x, s, e, h3, h4, h5, h6, h7⟩ := hμ
  refine ⟨x, s, e, h3, h4, h5, ⟨h6.mul_self, h6.smul, h6.eq_one, fun s t => ?_⟩, h7⟩
  have h8 := h6.isMultiple s t
  obtain x | β := s <;> obtain y | γ := t <;> exact h8

variable (x : E.spinGenerators s) {y : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hy : ∀ j, P j (y j) ∈ points x.1.1) (j : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1))
  (i : Fin 2)
include hE hD hz hF ht hcl hshort hpos hwind hv hw hA hx' hLT haL hx ha hm hm1 hy

/-- **The entries of the slides of a turn.** The slide `i` of a turn is cut into parts from `t q` to
`t (q + 1)`, as fine as we like. If `z q r` are solutions of the surfaces of the parts, then the
normal maps have the product of their signs as the entry from the generator to itself. -/
theorem exists_holds_hasEntry_turnSlide :
    ∃ μ₀ > 0, ∃ ε₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K₀ : Set E.Surface, IsClosed K₀ → Disjoint K₀ (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K₀ (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K₀ → HasLogOn f univ) →
    ∀ δ₁ ∈ Ioc (0 : ℝ) (1 / 10), ∀ η₁ ∈ Ioc (0 : ℝ) (1 / 4),
    HoldsWithScale F w A P ν ε δ fun {n d _ _ _} σ η N =>
      letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ Z₀ Z₁ Θ K K', N.IsStill η y Z₀ → N.IsStill η (Function.update y j (y j + w)) Z₁ →
        N.IsTurnWay x.1.1 y j μ G₀ Z₀ Z₁ Θ K K' → ∀ k : ℕ, (F n).action x.1.1 + k ≤ a →
        let S := turnSlide w (y j + w) i d
        let K₁ := turnPart K i
        let n' (p : ℂ × ℝ) : Y := N.neck j (p.1 + S.curve (0, p.2), p.2)
        ∃ Z ζ Γ, ζ ∈ Ioc 0 (1 / 4) ∧ MapsTo n' (lineBox S.first S.last ζ) (N.handle j).target ∧
          IsSlidingLine K₁ (Θ i.succ) Z n' S.first S.last ζ ∧
          IsSpeedFamily K₁ (Θ i.succ) Z n' S.first S.last ζ Γ ∧
          -- the cut is as fine as the reader wants
          ∀ κ > 0, ∃ (M : ℕ) (t : ℕ → ℝ) (R : ∀ q : Fin M, N.SolvableSurface (K₁ 0).isFrame
              (fun y => (K₁ 0).vector (m y) y) (K₁ (t (q + 1))) (K₁ (t q)) k k 0 δ₁ η₁),
            t 0 = 0 ∧ t M = 1 ∧ (∀ q, t q ∈ Icc (0 : ℝ) 1) ∧
            (∀ q : Fin M, |t (q + 1) - t q| ≤ κ ∧ (R q).IsSliding Γ (Θ i.succ)
              (fun u => t q + (t (q + 1) - t q) * Real.smoothTransition (-u)) (![0, 1] i) x.1.1
              (![Function.update y j (y j + w), y] i) σ.bound ∧ (R q).HasTimes ∧ (R q).HasRoom σ) ∧
            ∀ (x₁ x₂ : Fin M → ℝ → MonopoleFloer.Field Y) (z : Fin M → ℝ → ℝ → _),
            (∀ q, (R q).AreLines x.1.1 x.1.1 ε₁ (x₁ q) (x₂ q) (z q)) →
            ∀ X₀ : DataPath Y, IsFieldPath X₀ (K₁ 0) → X₀.direction = m → ∀ᶠ r in atTop, ∀ D,
              (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field)
                ε₁ r K₀ D →
              let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
              let B := X₀.opposite.datum r
              let b (q : Fin M) (i : Fin 0) (t : ℝ) : ℝ := (R q).weight i (-t)
              let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
              ∃ left right : Fin M → MonopoleFloer.Field Y,
                (∀ q, B.IsRigidLine (fun t => r • ((R q).field (-t)).field) 23 (b q) (R q).test
                  (left q) (right q) (reverseField (z q r))) ∧
                ∀ (O : OfficialLines) (s₀ s₁ : Fin M → B.Limit) (e : Fin M → ℤˣ),
                  (∀ q : Fin M, B.IsLimitAt (r • (K₁ (t q)).field) (left q) (s₀ q) ∧
                    B.IsLimitAt (r • (K₁ (t (q + 1))).field) (right q) (s₁ q) ∧
                    B.HasClockSign (O.line B) (b q) (R q).test (s₀ q) (s₁ q) (reverseField (z q r))
                      (e q)) → ∃ r₁ > 0, ∀ X, IsFieldFamily m r K X → X.HasEntry
                        (Icc 0 6 ×ˢ Icc 0 1) ((F n).reducibleValue (A n) / 4 * r ^ 2) lab (x, k)
                        (O.signs r₁ act a) (![1, 4] i, 0) (![1, 4] i + 1, 0) ↑(∏ q, e q) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Nonempty (E.spinGenerators s) := ⟨x⟩
  obtain ⟨μ₁, hμ₁, ε₁, hε₁, hentry⟩ := exists_holds_hasEntry_slide hE hD hz hF ht hcl hshort hpos
    hwind hv hw hA hx' hLT haL hx ha hm hm1 x hy j i
  obtain ⟨μ₂, hμ₂, ε₂, hε₂, honly⟩ := exists_forall_turn_hasOnly hE hD hz hF ht hcl hshort hwind hv
    hw hA hx' hLT haL hx ha hm hm1
  obtain ⟨γ, η', C₁, hη', ε₃, hε₃, hclust⟩ := exists_holds_hasClusters hE hD hz hF ht hcl hshort
    hwind hv hw hA hx' hLT haL hx ha hm hm1
  obtain ⟨μ₃, hμ₃, hμη⟩ := exists_pos_mul_lt hη' (E.genus + 1 - 1 : ℕ)
  refine ⟨min μ₁ (min μ₂ μ₃), by positivity, min ε₁ (min ε₂ ε₃), by positivity,
    fun μ hμ ε' hε' hfine K₀ hK₀ hK1 hK2 hKlog δ₁ hδ₁ η₁ hη₁ => ?_⟩
  obtain ⟨hε'1, hε'2, hε'3⟩ : ε' < ε₁ ∧ ε' < ε₂ ∧ ε' < ε₃ := by simpa only [lt_min_iff] using hε'
  obtain ⟨hμ1, hμ2, hμ3⟩ : μ ≤ μ₁ ∧ μ ≤ μ₂ ∧ μ ≤ μ₃ := by simpa only [le_min_iff] using hμ.2
  refine ((exists_holds_slideParts (x' := x') hD hz hF hcl hwind hv hw hA hm1 x hy j i hδ₁.1
    hη₁.1).and ((hentry μ ⟨hμ.1, hμ1⟩ ε' hε'1 hfine K₀ hK₀ hK1 hK2 hKlog δ₁ hδ₁.2 η₁ hη₁.2).and
      ((honly μ ⟨hμ.1, hμ2⟩ ε' hε'2 hfine K₀ hK₀ hK1 hK2 hKlog x y hy j).and
        (hclust ε' hε'3 hfine K₀ hK₀ hK1 hK2 hKlog μ ((mul_le_mul_of_nonneg_left hμ3
          (Nat.cast_nonneg _)).trans_lt hμη)))).holdsWithScale).mono ?_
  rintro n d H μ' B σ η N ⟨hcut, hentry, honly, hclust⟩ G G₀ Q hG hQ hG₀ hQs Z₀ Z₁ Θ K K' hZ₀ hZ₁ hK
    k hk S K₁ n'
  have hkT : (k : ℝ) < T := by
    obtain ⟨n', hn'⟩ := hv.exists
    have h1 : 0 ≤ (F n).action x.1.1 := by
      rw [hF.action_eq n, ← hF.action_eq n']
      refine PlugField.action_nonneg hn'.hasMildZeros fun h => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1
        (mem_circleSet_of_mem_points (b := E.lower) ⟨x.1.2.2, x.1.2.1⟩ h).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    linarith
  obtain ⟨Z, ζ, Γ, hζ, hn, hZ, hΓ, hcut⟩ := hcut G G₀ Q hG hQ hQs Z₀ Z₁ μ Θ K K' hZ₀ hZ₁ hK k hkT
  obtain ⟨κ₁, hκ₁, hentry⟩ := hentry G G₀ Q hG hQ hG₀ hQs Z₀ Z₁ Θ K K' hZ₀ hZ₁ hK Z ζ Γ hζ hn hZ hΓ
  refine ⟨Z, ζ, Γ, hζ, hn, hZ, hΓ, fun κ hκ => ?_⟩
  obtain ⟨M, t, R, ht0, htM, ht, hR⟩ := hcut (min κ κ₁) (lt_min hκ hκ₁)
  refine ⟨M, t, R, ht0, htM, ht, fun q => ⟨(hR q).1.trans (min_le_left ..), (hR q).2⟩,
    fun x₁ x₂ z hz X₀ hX₀ hXm => ?_⟩
  have hM : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    exact zero_ne_one (ht0.symm.trans htM))
  have hentry (q : Fin M) := hentry (t q) (ht _) (t (q + 1)) (ht _)
    ((hR q).1.trans (min_le_right ..)) k hk (R q) σ.bound (hR q).2.1 (hR q).2.2.1 _ _ _ (hz q) X₀
    hX₀ hXm
  -- the data of the parts
  let Z' (q : Fin M) (u : ℝ) : ExactField (-o) := K₁ (t q + u * (t (q + 1) - t q))
  have hZ' (q : Fin M) : (F n).IsVariantFamily (A n) L μ (Z' q) :=
    (hK.isVariantFamily_slide i).comp (m := fun u => t q + u * (t (q + 1) - t q)) (by fun_prop)
  have hframe (r u : ℝ) : X₀.opposite.frame r = fun k y => -(K₁ u).frame k y :=
    congrArg (fun e k y => -e k y) ((hX₀.frame_eq r).trans ((hK.isSlide i).frame_eq u).symm)
  have hi : (![1, 4] i : ℝ) ∈ Icc (1 : ℝ) 4 := by fin_cases i <;> norm_num
  choose b hb using fun q : Fin M =>
    IsMildPath.exists_continuous_isZeroEnergy (fun hγ => (hZ' q).isMildPath hγ) hm hm1
  filter_upwards [eventually_all.2 hentry, eventually_all.2 fun q : Fin M =>
      honly G G₀ Q hG hQ hG₀ hQs Z₀ Z₁ Θ K K' hZ₀ hZ₁ hK K (![1, 4] i + t q, 0)
        (.inl ⟨rfl, ⟨by linarith [hi.1, (ht q).1], by linarith [hi.2, (ht q).2]⟩, rfl⟩),
    eventually_all.2 fun q : Fin M => hclust G G₀ Q hG hQ hG₀ hQs (hZ' q)
      (isCompact_Icc (a := 0) (b := 1)) fun u _ => (hb q).2 u]
    with r hentry honly hclust D hD'
  intro lab B b' act
  choose left right hrigid hentry using fun q => hentry q D hD'
  refine ⟨left, right, hrigid, fun O s₀ s₁ e he => ?_⟩
  choose r₁ hr₁ hentry using fun q =>
    hentry q (O.isLimitLine B) (O.isPathSign B) (he q).1 (he q).2.1 (he q).2.2
  obtain ⟨r₂, hr₂, hr⟩ : ∃ r₂ > 0, ∀ q, r₂ ≤ r₁ q := by
    obtain ⟨r₂, h1, h2⟩ := ((eventually_all.2 fun q => (eventually_le_nhds (hr₁ q)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨r₂, h2, h1⟩
  refine ⟨r₂, hr₂, fun X hX => ?_⟩
  have hw' (q : Fin M) : X₀.opposite.AreForms r fun u => r • (Z' q u).field :=
    ⟨((hZ' q).isMildPath contDiff_id).isSmoothFunctionFamily_field.const_smul r, fun u =>
      ExactField.isTame_opposite _ (hframe r _) _ r⟩
  have hτ : MapsTo (fun u : ℝ => (![1, 4] i + u, (0 : ℝ))) (Icc 0 1) (Icc 0 6 ×ˢ Icc 0 1) :=
    fun u hu => ⟨⟨by linarith [hi.1, hu.1], by linarith [hi.2, hu.2]⟩, le_rfl, zero_le_one⟩
  have h := DataPath.HasEntry.of_parts (P := X) (C := Icc 0 6 ×ˢ Icc 0 1) (σ := O.signs r₂ act a)
    (h := (F n).reducibleValue (A n) / 4 * r ^ 2) (l := (x, k)) hk
    (τ := fun u : ℝ => (![1, 4] i + u, (0 : ℝ))) (by fun_prop) hτ hM (t := t) (fun q _ => ht q)
    (Q := fun q => (hw' q).toPath) (c := fun q => (e q : ℤ))
    (fun q => hXm.trans hX.direction_eq.symm) (fun q u hu => ?_) (fun q => ?_) (fun q => ?_)
    (fun q hq => honly ⟨q, hq⟩ D hD' X hX O r₂ hr₂ k hk)
  · simpa [ht0, htM] using h
  · have h1 : K₁ (t q + u * (t (q + 1) - t q)) = K (![1, 4] i + (t q + u * (t (q + 1) - t q)), 0) :=
      turnPart_of_mem ((convex_Icc (0 : ℝ) 1).add_smul_sub_mem (ht q) (ht (q + 1)) hu)
    exact ⟨by rw [(hX.eq _).1, ← h1]; exact hframe r _, by rw [(hX.eq _).2, ← h1]; rfl⟩
  · exact (hclust q D hD' (hw' q).toPath hXm fun u _ => ⟨hframe r _, rfl⟩).hasPathWays isCompact_Icc
      (convex_Icc 0 1)
  · exact hentry q (hw' q) _ fun u _ X' g μ' h => (hasSign_of_signs_on h).mono (hr q)

end SeibergWitten.HeegaardPlug
