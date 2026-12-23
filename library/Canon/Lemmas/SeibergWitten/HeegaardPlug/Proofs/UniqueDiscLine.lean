/-
The solutions near the surface of a rigid disc are alone in their region.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierBalls
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FollowedUnique
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.RigidDiscLines

/-!
# The line of a rigid disc

A field follows a rigid disc between two generators of a Heegaard diagram, and the disc has a clock.
For each large multiple of the field there is an official solution near the surface of the disc. It
is the only solution with this value of the clock, for all small changes of the equations, among
those with nearly the same means at one time and nearly the same flux.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_isRigidLine`
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold
open MeasureTheory Metric MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexSurface Set Topology Uniformity
open scoped ContDiff ENNReal Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Exists

variable {M S : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Exact solutions near a rigid surface** whose ends have the zeros of generators. -/
private theorem exists_areLines_of_hasEnds (hD : IsPlugDiagram a b c T) (hg : 0 < g) :
    ∃ δ₀ η₀ : ℝ, 0 < δ₀ ∧ 0 < η₀ ∧ ∀ {thin : Set (S × ℝ)} {w d : ℝ}
      {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
      {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
      {K κ ℓ η δ₁ η₁ ε₀ : ℝ} {C : ℕ → ℝ} {u : (y : M) → TangentSpace (𝓡 3) y}
      {G₁ G₂ : ExactField o} {q : ℂ → SymmetricProductSpace S g} {x y : SymmetricProductSpace S g}
      {k m n : ℕ} {σ₀ : Option ℂ} (R : N.RigidSurface K κ ℓ C η q u G₁ G₂ x k m n δ₁ η₁ σ₀),
      δ₁ ≤ δ₀ → η₁ ≤ η₀ → 0 < w → 0 ≤ d → 0 < μ → H.radius (d + 1) + 1 ≤ B → (∀ y, u y ≠ 0) →
      ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) M)) → F.IsFine ε₀ →
      x ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) →
      y ∈ (torus fun j => range (a j)) ∩ (torus fun j => range (b j)) → R.HasEnds y →
      ∃ x₁ x₂ z, R.AreLines y ε₀ x₁ x₂ z := by
  obtain ⟨δ₀, η₀, hδ₀, hη₀, h⟩ := exists_areLines (M := M) (o := o) (ι := ι) (L := L) hD hg
  refine ⟨δ₀, η₀, hδ₀, hη₀, fun {_ _ d _ _ H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _}
    R hδ hη hw hd hμ hB hu hus hε hx hy hends => ?_⟩
  obtain ⟨G₁', h1, h2, h3, s₁, h4, h5⟩ := hends 0
  obtain ⟨G₂', h1', h2', h3', s₂, h4', h5'⟩ := hends 1
  refine h R hδ hη hw hμ ?_ hu hus hε ⟨h1, h2⟩ ⟨h1', h2'⟩ ?_
  · linarith [H.le_radius 0 le_rfl, H.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  · rintro p (rfl | rfl)
    exacts [⟨h3, hx, s₁, h4, h5⟩, ⟨h3', hy, s₂, h4', h5'⟩]

end Exists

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

/-- **The rigid line of a disc**: it follows the disc, and it is the only one with this clock. -/
theorem exists_forall_isRigidLine {m : Y → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
    {C : (E.Surface × ℝ → ℝ) → ℝ} (hC : letI : MeasurableSpace Y := borel Y
      haveI : BorelSpace Y := ⟨rfl⟩
      HasVacuumMeans F m C) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    ∃ δ₁ > 0, ∃ η₁ > 0, ∀ δ₂ ∈ Ioc 0 δ₁, ∀ η₂ ∈ Ioc 0 η₁, ∀ (x y : E.spinGenerators s) (i : ℕ)
      (Q : Type) [Finite Q] (u : Q → C(closedBall (0 : ℂ) 1, E.SymProduct)),
      (∀ q, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i (u q)) →
      (∀ q q' τ, (∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        stripForm (u q) (s, t) = stripForm (u q') (s, t + τ)) → q = q') →
      (∀ v, IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i v → ∃ q τ, ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ t, stripForm v (s, t) = stripForm (u q) (s, t + τ)) →
      ∀ q (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 (u q) 1)
        (H : Fin 1 → StripClock (fun ζ => stripForm (u q) (ζ.re, ζ.im)) (c.symm '' closedBall 0 1)),
        D.AreClocks H →
      ∀ (κ ℓ : ℝ) (C₁ : ℕ → ℝ) (K₁ : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ)
        (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ), 0 < κ → 0 < ℓ →
        (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) →
    ∃ ε₀ > 0, ∃ D₁ : ℝ, ∀ ε₁ < ε₀, (F 0).IsFine ε₁ →
    ∀ K : Set E.Surface, IsClosed K → Disjoint K (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower,
      Disjoint K (chartDisc p ε₁)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f K → HasLogOn f univ) →
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ δ' in 𝓝[>] 0, ∃ (J : Finset (Weight × PageFunction c)) (r₀ : ℝ), 0 < r₀ ∧
    ∀ W ∈ 𝓤 (Weight × PageFunction c → ℝ),
      HoldsInBalls F w A P ν ε δ ρ δ' fun {n d H' _ _} η N =>
        letI : MeasurableSpace Y := borel Y
        haveI : BorelSpace Y := ⟨rfl⟩
        ∀ G G₀ Q, N.IsStar η x' G G₀ Q → Q.direction = m → G₀.HasMildZeros →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
        ∀ (v : (y : Y) → TangentSpace (𝓡 3) y) (G₂ : ExactField (-o)),
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) → (∀ y, v y ≠ 0) →
        direction N.isFrame v = m → N.IsStill η y' G₂ →
        ∀ (k : ℕ) (R : N.RigidSurface (K₁ d H'.stretch H'.radius) κ ℓ C₁ η
          (fun ζ => stripForm (u q) (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + i) 1 δ₂ η₂),
        R.HasClocks H →
        R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k)
          (fun _ => k + i) (fun _ => (F n).short.rotation 0) R.ends
          (N.surface (fun ζ => stripForm (u q) (ζ.re, ζ.im)) R.curve) R.σ R.weight R.test →
        (F n).action y.1.1 + (k + i : ℕ) ≤ a →
        (∃ x₁ x₂ z, R.AreLines y.1.1 ε₁ x₁ x₂ z) ∧ ∀ x₁ x₂ z, R.AreLines y.1.1 ε₁ x₁ x₂ z →
        ∀ᶠ r in atTop, ∀ D, (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1)
          (fun x => (G x).field) ε₁ r K D →
        let lab := (F n).gradedSet m ε₁ r a D fun x : E.spinGenerators s => x.1.1
        let B := Q.opposite.datum r
        let act (l : E.spinGenerators s × ℕ) : ℝ := (F n).action l.1.1.1 + l.2
        let Suits (l : Fin 2 → GradedLabel act) := (l 0).label = (y, k + i) ∧ (l 1).label = (x, k) ∧
          (l 0).degree = (l 1).degree + 1 ∧ ∀ i, ∃ x ∈ lab (l i), IsSmoothField x
        let ξ t := r • stoppedForm B.frame R.field (G x) G₂ (Real.log r ^ 2) (-t)
        (∃ l, Suits l) ∧ ∀ l, Suits l →
          ∃ (left right : MonopoleFloer.Field Y) (path : ℝ → MonopoleFloer.Field Y)
            (h : B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 1 + 22)
              (fun i t => R.weight i (-t)) R.test left right path),
            (∃ γ ∈ gaugeGroup Y,
              path = fun t => gaugeField B.isLocalFrameOn B.field γ (reverseField (z r) t)) ∧
            left ∈ lab (l 0) ∧ right ∈ lab (l 1) ∧
            (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm B.frame 0 (timeDeriv 1 path t) ^ 2 ≤ D₁ * r) ∧
            (∀ τ, (discMeans (fun h => C h.1) (u q) τ,
              (F n).pageMeans B.isLocalFrameOn B.field fun t => path (t + τ)) ∈ W) ∧
            ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
              (Z : TameFamily B.isLocalFrameOn B.field X) (b : (ℝ → MonopoleFloer.Field Y) → ℝ),
              (∀ z, b z ≤ 0 → ∑ j ∈ J, ((F n).pageMeans B.isLocalFrameOn B.field z j -
                  discMeans (fun h => C h.1) (u q) 0 j) ^ 2 ≤ r₀ ∧
                |B.velocityFlux ξ z - B.velocityFlux ξ path| ≤ r) → h.IsOnlyIn Z b := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgT (x : E.spinGenerators s) : x.1.1 ∈ (torus fun j => range (E.upper j)) ∩
      torus fun j => range (E.lower j) := ⟨x.1.2.2, x.1.2.1⟩
  have hconst (x : E.spinGenerators s) : Nonempty (RegularDisc p E.upper E.lower (c.symm 0)
      x.1.1 x.1.1 (.const _ x.1.1) 0) := by
    obtain ⟨D⟩ := hE.nonempty_regularDisc_const hp hp' x.1.2
    exact hz ▸ D.nonempty_halfTurn
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := exists_areLines_of_hasEnds (M := Y) (o := -o)
    (ι := E.inclusion) (L := L) hD (by simpa using hE.genus_pos)
  refine ⟨min δ₁ (1 / 10), by positivity, min η₁ (1 / 4), by positivity,
    fun δ₂ hδ₂ η₂ hη₂ x y i Q _ u hu hui hus q D H hH κ ℓ C₁ K₁ y' hκ hℓ hy' => ?_⟩
  obtain ⟨hδ₂1, hδ₂2⟩ := le_min_iff.1 hδ₂.2
  obtain ⟨hη₂1, hη₂2⟩ := le_min_iff.1 hη₂.2
  obtain ⟨ε₁, hε₁, D₁, hstart⟩ := exists_holds_exists_isRigidLine hE hD hz hF ht hcl hshort hpos
    hwind hv hw hA hLT haL hx hx' hm hm1 hC hu hui hus q hy' hκ hℓ C₁ K₁
  obtain ⟨ε₂, hε₂, hcomp⟩ := exists_forall_exists_competitor (κ := κ) (ℓ := ℓ) hE hD hz hF ht hcl
    hshort hwind hv hw hA hLT haL hx hx' hm hm1 hC hu hui hus q hy' C₁ K₁
  obtain ⟨ε₃, hε₃, hline⟩ := exists_forall_gaugeField
    (q := fun x : E.spinGenerators s => x.1.1) hD hF hw hA hm hm1 ht hpos hwind hgT D hH hconst
      hκ hℓ C₁ fun h => C h.1
  refine ⟨min ε₁ (min ε₂ ε₃), by positivity, D₁, fun ε' hε' hfine K hK hK1 hK2 hKlog => ?_⟩
  obtain ⟨hε'1, hε'⟩ := lt_min_iff.1 hε'
  obtain ⟨hε'2, hε'3⟩ := lt_min_iff.1 hε'
  have hT (x : E.spinGenerators s) (k : ℕ) (h : (F 0).action x.1.1 + k ≤ a) : k < T := by
    obtain ⟨n, hn⟩ := hv.exists
    have h1 : 0 ≤ (F 0).action x.1.1 := by
      rw [← hF.action_eq n]
      refine PlugField.action_nonneg hn.hasMildZeros fun hp => ?_
      obtain ⟨i, hi⟩ := mem_iUnion.1 (mem_circleSet_of_mem_points (hgT x) hp).1
      exact disjoint_left.1 (hD.disjoint_lower i) hi ⟨0, by simp, rfl⟩
    linarith
  have hmult (k : ℕ) : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
      (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u q, D.isWhitneyDisk⟩)
        ((k + i : ℕ) - (k : ℕ) : ℤ) := by
    obtain ⟨h1, -, -, h4⟩ := hu q
    have h5 : HasClassMultiplicity SymmetricProductSpace.mk (fun j => range (E.upper j))
        (fun j => range (E.lower j)) (c.symm 0) (Quot.mk _ ⟨u q, h1⟩) i := by rwa [hz]
    rwa [Nat.cast_add, add_sub_cancel_left]
  filter_upwards [hline ε' hε'3 hfine a (max D₁ (4 * D₁ + 1)) hT, self_mem_nhdsWithin]
    with ρ hline hρ
  filter_upwards [hline, self_mem_nhdsWithin] with δ' ⟨V, hV, hline⟩ hδ'
  obtain ⟨J, r₀, hr₀, hcomp⟩ := hcomp ε' hε'2 hfine K hK hK1 hK2 hKlog V hV
  refine ⟨J, r₀, hr₀, fun W hW => ?_⟩
  refine (((((hstart ε' hε'1 hfine K hK hK1 hK2 hKlog (W ∩ V) (inter_mem hW hV)).and
    (hcomp D₁)).and ((hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ
      (hx' x) hy' hm hm1).and (hA.holds_exists_page_eq hF hD hw (hgT x) (hx' x)))).holdsInBalls
        hA hF hD ht hw hρ hδ').and hline).mono fun {n d H' μ B} η N _ h => ?_
  obtain ⟨⟨⟨h1, h2⟩, hends, hd, hμ, hB, -⟩, h3⟩ := h
  intro G G₀ Q hG hQ hG₀ hs v G₂ hvs hv0 hvN hG₂ k R hR hR' ha'
  obtain rfl := hQ
  have hends := hends R hvN (hG.isStill x) hG₂
  refine ⟨hlines R hδ₂1 hη₂1 hw hd hμ hB hv0 hvs ((hF.isFine_iff n).2 hfine) (hgT x) (hgT y) hends,
    fun x₁ x₂ zl hzl => ?_⟩
  obtain ⟨f, hf, hfN, hfQ⟩ : ∃ f : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ ∧ (∀ k x, f k x = -N.frame k x) ∧
        ∀ r, (Q.opposite.datum r).frame = f :=
    ⟨_, (Q.opposite.datum 0).isLocalFrameOn, fun k x =>
      congrArg Neg.neg (congrFun (congrFun ((hG.isFieldPath.frame_eq 0).trans hG.frame_eq) k) x),
      fun r => funext fun i => funext fun y => congrArg Neg.neg (congrFun (congrFun
        ((hG.isFieldPath.frame_eq r).trans (hG.isFieldPath.frame_eq 0).symm) i) y)⟩
  have h3 := h3 (K₁ d H'.stretch H'.radius) v ![G x, G₂] ![k, k + i] _ _ R hδ₂2 hη₂2 hR hR'
    hends hvN hvs (hmult k) x₁ x₂ zl hzl f hf hfN
  filter_upwards [h1 G G₀ Q hG rfl hG₀ hs v G₂ hvN hG₂ k _ _ R ha' x₁ x₂ zl hzl,
    h2 G G₀ Q hG rfl hG₀ hs v G₂ hvN hG₂ k _ _ R ha', h3, eventually_ge_atTop 0]
    with r h1 h2 h3 hr Dg hDg lab B act Suits ξ
  obtain rfl := hfQ r
  obtain ⟨hex, h1⟩ := h1 Dg hDg
  refine ⟨hex, fun l hl => ?_⟩
  obtain ⟨left, right, path, hpath, h, hleft, hright, hat₀, hat₀', hE, hW⟩ := h1 l hl
  rw [show Real.log r ^ 2 + 23 = Real.log r ^ 2 + 1 + 22 by ring] at h
  refine ⟨left, right, path, h, hpath.imp fun γ h => ⟨h.1, funext h.2⟩, hleft, hright, hE,
    fun τ => (hW τ).1, fun {X} _ _ _ Z b hb z' hz' hclock hbz hdrop hnear => ?_⟩
  obtain ⟨hsum, hflux⟩ := hb z' hbz
  obtain ⟨γ, hγ, hE', hat, hat', hV', left', right', hline', hgl, hgr⟩ := h2 Dg hDg l hl.1 hl.2.1
    hl.2.2.1 left right path h hleft hright hE Z z' hz' hsum hflux hdrop hnear
  let z₁ t := gaugeField (Q.opposite.datum r).isLocalFrameOn (Q.opposite.datum r).field γ (z' t)
  have h4 := h3 Dg ![z₁, path] ![left', left] ![right', right]
  have h5 := h4 (Fin.forall_fin_two.2 ⟨⟨hline', fun a b hab => (hE' a b hab).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hr), ⟨l 0, l 1, hl.1, hl.2.1, hl.2.2.1.le, hat,
      hat'⟩, hV'⟩, ⟨h.isMovingLine, fun a b hab => (hE a b hab).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr), ⟨l 0, l 1, hl.1, hl.2.1, hl.2.2.1.le, hat₀,
      hat₀'⟩, fun τ => (hW τ).2⟩⟩) hgl hgr hpath
  have hu := (Q.opposite.datum r).contMDiff_field
  have hu0 := (Q.opposite.datum r).field_ne_zero
  obtain ⟨γ', hγ', h5⟩ := h5 fun i =>
    (curvatureMean_gaugeField hu hu0 hγ _ _ hz'.1).trans (hclock i)
  exact ⟨fun y => γ y * γ' y, mul_mem_gaugeGroup hγ hγ', fun t =>
    (gaugeField_gaugeField hu0 hγ' hγ _).symm.trans (h5 t)⟩

end SeibergWitten.HeegaardPlug
