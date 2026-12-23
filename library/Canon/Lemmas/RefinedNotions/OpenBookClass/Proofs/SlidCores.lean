/-
Discs of slid circles and of the meridian of a knot.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SlidDiagram
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.OtherSide
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PointSystems
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SideDiagrams
import Canon.Lemmas.Links2.Proofs.EmbeddedDiagram.NullDiscs
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.SolidTorus
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.NonzeroTriple

/-!
# Discs of slid circles

In a handlebody with a knot the circles of a system bound discs, of which one meets the knot once
and the others miss it.  Only maps of discs are needed for the others, since a circle of the surface
that is null-homotopic off the knot bounds an embedded disc there.  So the binding of an open book
keeps such discs when the other circles of the wound family of a frame slide over each other.

## Main definitions

* `RefinedNotions.OpenBookClass.HasCoreDisc`: a disc that meets the knot once.

## Main results

* `RefinedNotions.OpenBookClass.exists_isEmbedding_disc`: embedded discs.
* `RefinedNotions.OpenBookClass.exists_discs_of_boundsDiscIn`: the discs of a system.
* `RefinedNotions.OpenBookClass.hasCoreDisc_core_last`: the meridian of an open book.
* `RefinedNotions.OpenBookClass.boundsDiscIn_of_systemsJoined`: the other circles.
-/

open Set Function Topology Metric FloerAnalysis HeegaardFloer
open FloerAnalysis.MOV (BoundsDiscIn)
open Published2.Links.EmbeddedDiagram
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The circle `β` bounds an embedded disc in `H` that meets the knot `K` in one point. -/
def HasCoreDisc {Y : Type*} [TopologicalSpace Y] (H : Set Y) (β : Circle → Y) (K : Set Y) : Prop :=
  ∃ F : closedBall (0 : ℂ) 1 → Y, IsEmbedding F ∧ range F ⊆ H ∧
    (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β u) ∧
    (range F ∩ K).ncard = 1

variable {M : Canon.ClosedOrientedManifold 3} {D : PointedDiagram} {U L : Set M.carrier}
  {ι : D.Surface → M.carrier}

/-- **A circle that bounds a map of a disc** on one side of the surface of a placed diagram, off a
closed set, bounds an embedded disc there. -/
theorem exists_isEmbedding_disc (h : MOV.IsPlaced D ∅ U ι) (hU : MOV.IsSide U) (hL : IsClosed L)
    {c : Circle → D.Surface} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hd : BoundsDiscIn (Uᶜ \ L) (ι ∘ c)) :
    ∃ F : closedBall (0 : ℂ) 1 → M.carrier, IsEmbedding F ∧ range F ⊆ Uᶜ \ L ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = ι (c u) := by
  have hUo : IsOpen U := BP.isOpen_of_isSide hU
  have hcl : closure (closure U)ᶜ = Uᶜ := hU.reverse.2.1
  obtain ⟨N, hN⟩ := hU
  obtain ⟨d, C, hC, hinj, hlow, -, hlev⟩ := h.exists_sideCollar hN
  have hS : Canon.IsSideCollar C U := ⟨hC, hinj, hlow, hUo, by
    rw [← h.range_eq]
    ext y
    simp only [mem_range, mem_image, mem_prod, mem_univ, mem_singleton_iff, true_and, Prod.exists]
    refine ⟨fun ⟨x, hx⟩ => ⟨d x, 0, rfl, (hlev x).trans hx⟩, ?_⟩
    rintro ⟨p, _, rfl, hp⟩
    exact ⟨d.symm p, by rw [← hlev, d.apply_symm_apply, hp]⟩⟩
  obtain ⟨f, hf, hfc⟩ := hd
  let γ : Canon.SimpleClosedCurve (𝓡 2) N.middle.surface.carrier :=
    .ofCircle (d ∘ c) (Surgery.isSmoothEmbedding_symm_comp d hc)
  obtain ⟨g, hg⟩ : ∃ g : ℂ → M.carrier, ∀ ζ : closedBall (0 : ℂ) 1, g ζ = f ζ :=
    ⟨extend Subtype.val f fun _ => f ⟨0, by simp⟩, Subtype.val_injective.extend_apply _ _⟩
  obtain ⟨e, he, -, hsub, hdis, hside, -, hrim⟩ := exists_discChart hS.turn
    N.middle.surface.orientation (γ := γ) isOpen_univ (subset_univ _) hL (D := g)
    (continuousOn_iff_continuous_domRestrict.2 (f.continuous.congr fun ζ => (hg ζ).symm))
    (fun z hz => hcl ▸ hg ⟨z, hz⟩ ▸ hf (mem_range_self _)) fun t => by
      have h1 : Complex.exp (2 * Real.pi * Complex.I * t) = Circle.exp (2 * Real.pi * t) := by
        rw [Circle.coe_exp]
        congr 1
        push_cast
        ring
      rw [h1]
      refine (hg (Circle.toClosedBall (Circle.exp (2 * Real.pi * t)))).trans
        ((hfc _ _ rfl).trans ?_)
      exact (hlev _).symm.trans (by simp [γ, Canon.SimpleClosedCurve.ofCircle])
  -- the disc at height zero
  have hsrc (z : closedBall (0 : ℂ) 1) : ((z : ℂ), (0 : ℝ)) ∈ e.source := hsub ⟨z.2, by simp⟩
  have hF : IsEmbedding fun z : closedBall (0 : ℂ) 1 => e ((z : ℂ), (0 : ℝ)) := by
    refine (Continuous.isClosedEmbedding ?_ fun z w h => Subtype.ext
      (congrArg Prod.fst (e.injOn (hsrc z) (hsrc w) h))).isEmbedding
    exact he.continuousOn.comp_continuous (by fun_prop) hsrc
  have hι : IsEmbedding (ι ∘ c) := h.isEmbedding.comp hc.isEmbedding
  have hcirc : IsEmbedding fun u : Circle => e ((u : ℂ), (0 : ℝ)) :=
    hF.comp (f := fun u : Circle => (⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
      closedBall (0 : ℂ) 1)) (IsEmbedding.subtypeVal.codRestrict _ _)
  have hr : range (ι ∘ c) = range fun u : Circle => e ((u : ℂ), (0 : ℝ)) := by
    refine Eq.trans ?_ (hrim.symm.trans (image_eq_range _ _))
    rw [show γ.range = range (d ∘ c) from Canon.SimpleClosedCurve.range_ofCircle _, ← range_comp]
    exact congrArg range (funext fun u => by simp [hlev])
  obtain ⟨F, hF1, hF2, -, hF3⟩ := Manifold3.exists_disc_of_range_eq hcirc hι hr hF
    fun z u hz => by rw [hz]
  refine ⟨F, hF1, ?_, hF3⟩
  rw [hF2]
  rintro _ ⟨z, rfl⟩
  refine ⟨hcl ▸ ?_, disjoint_left.1 hdis (e.map_source (hsrc z))⟩
  rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
  exacts [subset_closure ((hside _ (hsrc z)).1.2 h),
    frontier_subset_closure ((hside _ (hsrc z)).2.2 h)]

/-- **The discs of slid circles**: if one circle bounds an embedded disc that meets the knot once
and the others bound maps of discs off the knot, then those bound embedded discs off the knot. -/
theorem exists_discs_of_boundsDiscIn (h : MOV.IsPlaced D ∅ U ι) (hU : MOV.IsSide U)
    (hL : IsClosed L) {n : ℕ} {c : Fin n → Circle → D.Surface}
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i)) {m : Fin n}
    (hm : HasCoreDisc Uᶜ (ι ∘ c m) L) (hd : ∀ i, i ≠ m → BoundsDiscIn (Uᶜ \ L) (ι ∘ c i)) :
    ∃ F : Fin n → closedBall (0 : ℂ) 1 → M.carrier,
      (∀ i, IsEmbedding (F i) ∧ range (F i) ⊆ Uᶜ ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F i z = ι (c i u)) ∧
      ∃ i₀, (∀ i, i ≠ i₀ → Disjoint (range (F i)) L) ∧ (range (F i₀) ∩ L).ncard = 1 := by
  obtain ⟨F, h₁, h₂, h₃, h₄⟩ := hm
  choose G hG₁ hG₂ hG₃ using fun i (hi : i ≠ m) =>
    exists_isEmbedding_disc h hU hL (hc i) (hd i hi)
  classical
  refine ⟨fun i => if hi : i = m then F else G i hi, fun i => ?_, m, fun i hi => ?_,
    by simpa only [dif_pos] using h₄⟩
  · by_cases hi : i = m
    · simp only [dif_pos hi]
      exact hi ▸ ⟨h₁, h₂, h₃⟩
    · simp only [dif_neg hi]
      exact ⟨hG₁ i hi, (hG₂ i hi).trans sdiff_subset, hG₃ i hi⟩
  · simp only [dif_neg hi]
    exact (subset_sdiff.1 (hG₂ i hi)).2

section Tube

open Manifold3.TunnelFilling FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → EuclideanSpace ℝ (Fin 3) → Y} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {j : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- **The meridian** of a tube frame bounds a disc across the tube, which meets the knot once. -/
theorem hasCoreDisc_meridian (W : IsTubeFrame T φ j F a₀ δ₀ σ) (hj : IsEmbedding j) :
    HasCoreDisc (tunnelBody T φ) (j ∘ F.core (Fin.last t)) (range (K 0)) := by
  have hD : IsEmbedding fun z : closedBall (0 : ℂ) 1 => T 0 (a₀, (z : ℂ)) :=
    (((T.continuous 0).comp (continuous_const.prodMk
      continuous_subtype_val)).isClosedEmbedding fun z z' h =>
        Subtype.ext (T.disc_eq_of_apply_eq h)).isEmbedding
  have he : IsEmbedding fun u : Circle => T 0 (a₀, (u : ℂ)) :=
    hD.comp (f := fun u : Circle => (⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩ :
      closedBall (0 : ℂ) 1)) (IsEmbedding.subtypeVal.codRestrict _ _)
  have hs : slopeLoop T 1 0 0 1 (fun _ => a₀) = fun u : Circle => T 0 (a₀, (u : ℂ)) :=
    funext fun u => by simp [slopeLoop]
  obtain ⟨D, hD1, hD2, -, hD3⟩ := Manifold3.exists_disc_of_range_eq he
    (hj.comp (F.isSmoothEmbedding_core (Fin.last t)).isEmbedding)
    (by rw [range_comp, WindingFrame.core, W.level_core]; simp [upperCircle, hs]) hD
    fun z u hz => by rw [hz]
  refine ⟨D, hD1, ?_, hD3, ncard_eq_one.2 ⟨T 0 (a₀, 0), ?_⟩⟩
  · rw [hD2]
    rintro _ ⟨z, rfl⟩
    exact Or.inl (T.apply_mem_closedTube_iff.2 (mem_closedBall_zero_iff.1 z.2))
  · rw [hD2]
    refine subset_antisymm ?_ (singleton_subset_iff.2
      ⟨⟨⟨0, by simp⟩, rfl⟩, ⟨a₀, (T.core 0 a₀).symm⟩⟩)
    rintro _ ⟨⟨z, rfl⟩, s, hs⟩
    rw [← T.core 0 s, FurtherProofs.ContactClass.DualCore.tube_eq_iff] at hs
    exact congrArg (fun w => T 0 (a₀, w)) hs.2.symm

/-- The other cores of a tube frame bound discs in the tunnels, off the knot. -/
theorem boundsDiscIn_core (W : IsTubeFrame T φ j F a₀ δ₀ σ) (hj : IsEmbedding j)
    (hφ : IsTunnelCharts T.closedTube φ) (i : Fin t) :
    BoundsDiscIn (tunnelBody T φ \ range (K 0)) (j ∘ F.core i.castSucc) := by
  obtain ⟨E, hE, -, hEm, -, hEe⟩ := exists_tunnelDisc (f := fun _ => 0) continuous_const
    fun _ => by simp
  refine MOV.exists_disc_of_range_eq (f := fun u => φ i (sidePoint 0 u))
    (isSmoothEmbedding_sideCircle hφ i (z := 0) (by simp)).isEmbedding
    (hj.continuous.comp (F.isSmoothEmbedding_core _).isEmbedding.continuous) ?_
    ⟨⟨fun z => φ i (E z), (continuous_chart hφ i).comp hE⟩, ?_,
      fun z u h => congrArg (φ i) (hEe z u h)⟩
  · rw [range_comp, WindingFrame.core, W.level_core]
    simp [upperCircle]
  · rintro _ ⟨z, rfl⟩
    refine ⟨tunnelBody_eq hφ ▸ .inr (mem_iUnion.2 ⟨i, E z, ⟨(hEm z).2, (hEm z).1⟩, rfl⟩), ?_⟩
    rintro ⟨b, hb⟩
    exact (K.mem_complement _).1 (apply_mem_complement_of_abs_le T (continuous_chart hφ i)
      (hφ.2.2 i) (hEm z).1.le) 0 b hb

end Tube

section Book

open Manifold3 FloerAnalysis.Surgery FurtherProofs.ContactClass
open FloerAnalysis.TurnedTwoHandleTriple (reversed)

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The surface of a triple of the turned two-handle lies off the binding. -/
theorem toBase_mem_of_isTurnedTriple {X₀ : BasedThreeManifold} {T : Knot.Tube K}
    {E : DualTube X X₀ T} {D : MultiDiagram 3} {U : Set X₀.carrier} {e : D.Surface → X₀.carrier}
    (h : IsTurnedTriple E D U e) (hU : MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' U))
    (x : D.Surface) : E.toBase (e x) ∈ (E.toBase '' U)ᶜ \ range (K 0) := by
  have hx : E.toBase (e x) ∈ frontier (E.toBase '' U) :=
    h.placed_base.range_eq.subset (mem_range_self x)
  refine ⟨((BP.isOpen_of_isSide hU).frontier_eq.subset hx).2, ?_⟩
  rintro ⟨t, ht⟩
  have ht' : K 0 t ∈ T.closedTube := by
    rw [← T.core 0 t]
    exact T.apply_mem_closedTube_iff.2 (by simp)
  exact disjoint_left.1 h.disjoint ((E.toBase_mem_closedTube_iff _).1 (ht ▸ ht'))
    (frontier_subset_closure (h.placed.range_eq.subset (mem_range_self x)))

/-- The upper body of a book frame in the manifold of the binding. -/
theorem compl_image_upperBody :
    (B.dual.toBase '' B.upperBodyᶜ)ᶜ = tunnelBody (backTube B.tube) B.tunnel := by
  rw [← compl_compl (tunnelBody _ _)]
  exact congrArg compl (image_preimage_eq (tunnelBody (backTube B.tube) B.tunnel)ᶜ
    B.dual.toBase.surjective)

/-- The surface of a book frame in the manifold of the binding. -/
theorem toBase_comp_placed : B.dual.toBase ∘ B.placed = B.inclusion :=
  funext fun _ => B.dual.toBase.apply_symm_apply _

/-- **The meridian of an open book** bounds a disc that meets the binding once. -/
theorem hasCoreDisc_core_last (hF : B.IsFrame F) (hι : IsEmbedding (B.dual.toBase ∘ B.placed)) :
    HasCoreDisc (B.dual.toBase '' B.upperBodyᶜ)ᶜ
      (B.dual.toBase ∘ B.placed ∘ F.core (Fin.last B.number)) (range (K 0)) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  rw [← toBase_comp_placed] at hT
  exact compl_image_upperBody ▸ hasCoreDisc_meridian hT hι

/-- **Circles that slide over the wound family** of a frame without the longitude bound discs in the
upper body of the manifold of the binding, off the binding. -/
theorem boundsDiscIn_of_systemsJoined (hF : B.IsFrame F) {n : ℕ} {w : B.Surface}
    {hw : w ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
    (h₁ : IsTurnedTriple B.dual (F.bumpTriple n hw) B.upperBodyᶜ B.placed)
    (h₂ : MOV.IsSide (M := (reversed X).toClosed) (B.dual.toBase '' B.upperBodyᶜ))
    {c : Fin B.number → Circle → B.Surface} {z : B.Surface}
    (hj : MOV.SystemsJoined {z} (fun i : Fin B.number => F.wound (bumpShift n) i.castSucc) c) (k) :
    BoundsDiscIn ((B.dual.toBase '' B.upperBodyᶜ)ᶜ \ range (K 0))
      ((B.dual.toBase ∘ B.placed) ∘ c k) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  have hι : IsEmbedding (B.dual.toBase ∘ B.placed) := h₁.placed_base.isEmbedding
  have hoff := toBase_mem_of_isTurnedTriple h₁ h₂
  refine FloerTheory.TorsionNonvanishing.exists_disc_of_systemsJoined (o := X.orientation) hι hoff hj
    (fun i => ?_) k
  rw [WindingFrame.wound, update_of_ne (hT.index_eq ▸ Fin.castSucc_ne_last i)]
  refine exists_disc_graphCircle hι.continuous hoff (F.isBand _) translateHeight_spec.1.continuous
    translateHeight_spec.2.1 ?_
  rw [← toBase_comp_placed] at hT
  exact compl_image_upperBody ▸ boundsDiscIn_core hT hι B.isTunnelCharts i

end Book

end RefinedNotions.OpenBookClass

end
