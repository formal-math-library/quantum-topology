/-
Complex linear frames along the discs of a diagram that are standard near the edges.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.DiscRep
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeUnique
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OfficialFrames

/-!
# Frames along discs

The sign of a disc in Heegaard Floer homology is defined with complex linear frames along the strip.
The surface of the disc in the three-manifold is a sheet behind each edge, with its own frame. We
join the official frame of a disc to one that is the frame of the sheets near both edges.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsCornerFrame`: the frames at the corners of the discs.
* `SeibergWitten.HeegaardPlug.IsWideFrame`: the frames along a disc.

## Main results

* `SeibergWitten.HeegaardPlug.pointVelocity_of_tupleFrame`: the motion of one point in the frame of
  the collars.
* `SeibergWitten.HeegaardPlug.exists_wideFrame`: **frames along the discs of a diagram**.
* `SeibergWitten.HeegaardPlug.IsCornerFrame.exists_isWideFrame`: frames along the constant discs.
-/

open Complex FarFloer.Signs Filter FloerAnalysis FloerAnalysis.BP FloerAnalysis.GenericCurves
open FloerAnalysis.Orientation FloerAnalysis.TR HeegaardFloer HeegaardFloer.ClassMaslov
open HeegaardFloer.CurveFamily Metric Set SymmetricProductSpace Topology
open scoped ContDiff ENNReal Function Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ}

/-- The coordinate of the only point in a disc is differentiable. -/
theorem mdifferentiableAt_coordinate {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ} (hc : closedBall c r ⊆ φ.target)
    {s : SymmetricProductSpace S g} (hs : s ∈ onePoint φ c r g) :
    MDifferentiableAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) s :=
  have h := (contMDiffOn_coordinate hφ hc).contMDiffAt ((isOpen_onePoint hc).mem_nhds hs)
  ContMDiffAt.mdifferentiableAt (n := 1) ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩ one_ne_zero

/-- The motion of one point of a tuple in the frame of the collars. The point is the only one in a
disc of the chart `φ`. -/
theorem mfderiv_coordinate_tupleFrame {w δ : ℝ} {P : Fin g → ℂ → S} {C : Fin g → Set S}
    {ν : Fin g → ℂ × ℝ → ℂ} (hP : ∀ i, IsCollar (C i) w δ (P i))
    (hν : ∀ i, IsSqueeze w δ (P i) (ν i)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ} (hc : closedBall c r ⊆ φ.target)
    {s : SymmetricProductSpace S g} (hs : s ∈ onePoint φ c r g) {z : Fin g → ℂ}
    (hz : ∀ i, |(z i).im| < δ) (hsz : s = SymmetricProductSpace.mk fun i => P i (z i)) {i : Fin g}
    (hi : P i (z i) ∈ φ.source) (hir : ‖φ (P i (z i)) - c‖ < r) (v : Fin g → ℂ) :
    mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) s
        (tupleFrame P (fun i z => (√(ν i (z, 0)).im)⁻¹) z v) =
      fderiv ℝ (fun z => φ (P i z)) (z i) (collarFrame (ν i) (z i) (v i)) := by
  subst hsz
  have ho : IsOpen {z : ℂ | |z.im| < δ} := isOpen_lt (by fun_prop) continuous_const
  -- the motion of the points in the collars
  have h3 (k) : HasMFDerivAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (fun z' : Fin g → ℂ => P k (z' k)) z
      ((discDeriv (P k) (z k)).comp (ContinuousLinearMap.proj k)) :=
    (((hP k).contMDiffOn.contMDiffAt (ho.mem_nhds (hz k))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) k z).hasMFDerivAt
  have h4 := hasMFDerivAt_mk h3
  have h5 := hasMFDerivAt_iff_hasFDerivAt.1
    ((mdifferentiableAt_coordinate hφ hc hs).hasMFDerivAt.comp z h4)
  -- near the tuple the coordinate is that of the point in the collar
  have h6 : (fun z' : Fin g → ℂ => coordinate φ c r (SymmetricProductSpace.mk fun k => P k (z' k)))
      =ᶠ[𝓝 z] fun z' => φ (P i (z' i)) - c := by
    have h7 : ContinuousAt (fun z' : Fin g → ℂ => P i (z' i)) z := (h3 i).continuousAt
    have h8 : IsOpen {s | s ∈ φ.source ∧ ‖φ s - c‖ < r} :=
      (φ.continuousOn.sub continuousOn_const).norm.isOpen_inter_preimage φ.open_source isOpen_Iio
    filter_upwards [h4.continuousAt.eventually ((isOpen_onePoint hc).mem_nhds hs),
      h7.eventually (h8.mem_nhds ⟨hi, hir⟩)] with z' h9 h10
    exact coordinate_eq_of_mem h9 (mem_points_mk.2 ⟨i, rfl⟩) h10.1 h10.2
  have h7 : HasFDerivAt (fun z' : Fin g → ℂ => φ (P i (z' i)) - c)
      ((fderiv ℝ (fun z => φ (P i z)) (z i)).comp (ContinuousLinearMap.proj i)) z := by
    have h8 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (P i (z i)) :=
      (contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
        (φ.open_source.mem_nhds hi)
    have h9 : DifferentiableAt ℝ (fun z => φ (P i z)) (z i) :=
      (h8.comp (z i) ((hP i).contMDiffOn.contMDiffAt (ho.mem_nhds (hz i)))).contDiffAt
        |>.differentiableAt (by simp)
    exact (h9.hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) i z)).sub_const c
  have h8 := h7.unique (h5.congr_of_eventuallyEq h6.symm)
  have h9 := DFunLike.congr_fun h8 fun k => collarFrame (ν k) (z k) (v k)
  refine Eq.trans ?_ h9.symm
  exact congrArg (fun e => mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r)
    (SymmetricProductSpace.mk fun i => P i (z i))
      (quotientDeriv SymmetricProductSpace.mk (fun i => P i (z i)) e))
        (funext fun k => ((hν k).discDeriv_apply (hz k) _ (v k)).symm)

/-- **The motion of one point** of a tuple along a disc, in the frame of the collars. The point is
the only one in a disc of the chart `φ`. -/
theorem pointVelocity_of_tupleFrame {Tα Tβ : Set (SymmetricProductSpace S g)}
    {x y : SymmetricProductSpace S g} {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace S g → Fin g → ℂ} {V : Set ((ℝ × ℝ) × (Fin g → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S g)} {ρ R : ℝ}
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {w δ : ℝ} {P : Fin g → ℂ → S} {C : Fin g → Set S}
    {ν : Fin g → ℂ × ℝ → ℂ} (hP : ∀ i, IsCollar (C i) w δ (P i))
    (hν : ∀ i, IsSqueeze w δ (P i) (ν i)) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c : ℂ} {r : ℝ} (hc : closedBall c r ⊆ φ.target)
    {q : (ℝ × ℝ) × (Fin g → ℂ)} (hq : q ∈ V) {z : Fin g → ℂ} (hz : ∀ i, |(z i).im| < δ)
    (hqz : Φ q = SymmetricProductSpace.mk fun i => P i (z i)) (hqs : Φ q ∈ onePoint φ c r g)
    {i : Fin g} (hi : P i (z i) ∈ φ.source) (hir : ‖φ (P i (z i)) - c‖ < r) {X v : Fin g → ℂ}
    (hX : GLUB.fibreDeriv Φ q X = tupleFrame P (fun i z => (√(ν i (z, 0)).im)⁻¹) z v) :
    pointVelocity Φ φ c r q X =
      fderiv ℝ (fun z => φ (P i z)) (z i) (collarFrame (ν i) (z i) (v i)) := by
  have h1 := mdifferentiableAt_coordinate hφ hc hqs
  have h3 : HasMFDerivAt 𝓘(ℝ, (ℝ × ℝ) × (Fin g → ℂ)) 𝓘(ℝ, Fin g → ℂ) Φ q
      (GLUB.flatDeriv (E := Fin g → ℂ) Φ q) :=
    ((h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hq)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, (ℝ × ℝ) × (Fin g → ℂ)) (fun v => (q.1, v)) q.2
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin g → ℂ)) :=
    (hasFDerivAt_prodMk_right q.1 q.2).hasMFDerivAt
  let D : (Fin g → ℂ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, Fin g → ℂ) 𝓘(ℝ, ℂ) (coordinate φ c r) (Φ q)
  have h5 : HasFDerivAt (fun v => coordinate φ c r (Φ (q.1, v))) (D.comp (GLUB.fibreDeriv Φ q))
      q.2 :=
    hasMFDerivAt_iff_hasFDerivAt.1 (h1.hasMFDerivAt.comp q.2 (f := fun v => Φ (q.1, v))
      (HasMFDerivAt.comp q.2 (g := Φ) (f := fun v => (q.1, v)) h3 h4))
  have h6 : pointVelocity Φ φ c r q X = D (GLUB.fibreDeriv Φ q X) := by
    rw [pointVelocity, h5.fderiv]
    rfl
  rw [h6, hX]
  exact mfderiv_coordinate_tupleFrame hP hν hφ hc hqs hz hqz hi hir v

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A tuple with a point in each of `g` disjoint collars. -/
theorem eq_mk_of_mem_collars {P : Fin g ⊕ Fin g → ℂ → S} {δ : ℝ}
    (hPd : ∀ i j, i ≠ j → zeroSign i = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ}) (P j '' {z | |z.im| < δ})) {e : Fin g → Fin g ⊕ Fin g}
    (he : Function.Injective e) {ς : ℝ} (hς : ∀ n, zeroSign (e n) = ς) {z : Fin g ⊕ Fin g → ℂ}
    {s : SymmetricProductSpace S g} (hz : ∀ n, |(z (e n)).im| < δ ∧ P (e n) (z (e n)) ∈ points s) :
    s = SymmetricProductSpace.mk fun n => P (e n) (z (e n)) := by
  refine SymmetricProductSpace.ext (Multiset.eq_of_le_of_card_le
    ((Multiset.le_iff_subset ?_).2 fun x hx => ?_) ?_).symm
  · rw [points_mk, Multiset.coe_nodup]
    refine List.nodup_ofFn.2 fun m n hmn => by_contra fun h => ?_
    exact disjoint_left.1 (hPd _ _ (he.ne h) ((hς m).trans (hς n).symm)) ⟨_, (hz m).1, rfl⟩
      ⟨_, (hz n).1, hmn.symm⟩
  · obtain ⟨n, rfl⟩ := mem_points_mk.1 hx
    exact (hz n).2
  · rw [card_points, card_points]

section Frames

variable {a b : Fin g → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}

/-- For the corners `x` and all numbers `k` of turns, `Γ x k` is a path from the official frame at
the end `x` of a disc to one that is the frame of the collars near the edges. The whole turns are
moved to the middle of the strip. -/
structure IsCornerFrame (F : FramedTori (d := g) (torus (range ∘ a)) (torus (range ∘ b)))
    (P : Fin g ⊕ Fin g → ℂ → S) (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (δ ℓ : ℝ)
    (Γ : SymmetricProductSpace S g → ℤ → ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) : Prop where
  isFramePath {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (k : ℤ) : IsFramePath (fun σ p => Γ x k σ p.1) (Γ x k) (Γ x k)
  zero {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b)) (k : ℤ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Γ x k 0 s = 1
  endRotation_mul {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (k : ℤ) (σ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    endRotation (shiftEnd k (F.angle x)) s * Γ x k σ s =
      endRotation (F.angle x) s * Γ x 0 σ s * movedTurn k σ s
  edge_zero {z : Fin g → ℂ} (hz : ∀ i, |(z i).im| < δ)
    (hx : SymmetricProductSpace.mk (fun i => P (.inr i) (z i)) ∈
      torus (range ∘ a) ∩ torus (range ∘ b)) (k : ℤ) {s : ℝ} (hs : s ∈ Icc 0 ℓ) :
    let x := SymmetricProductSpace.mk fun i => P (.inr i) (z i)
    F.frameβ x ∘ endRotation (shiftEnd k (F.angle x)) s ∘ Γ x k 1 s =
      tupleFrame (fun i => P (.inr i)) (fun i z => (√(ν (.inr i) (z, 0)).im)⁻¹) z
  edge_one {z : Fin g → ℂ} (hz : ∀ i, |(z i).im| < δ)
    (hx : SymmetricProductSpace.mk (fun i => P (.inl i) (z i)) ∈
      torus (range ∘ a) ∩ torus (range ∘ b)) (k : ℤ) {s : ℝ} (hs : s ∈ Icc (1 - ℓ) 1) :
    let x := SymmetricProductSpace.mk fun i => P (.inl i) (z i)
    F.frameβ x ∘ endRotation (shiftEnd k (F.angle x)) s ∘ Γ x k 1 s =
      tupleFrame (fun i => P (.inl i)) (fun i z => (√(ν (.inl i) (z, 0)).im)⁻¹) z

/-- The frame `G` along the strip of a disc is complex linear and standard near the edges: its
vectors move one point each, as the frames of the collars do. -/
structure IsWideFrame (D : RegularDisc p a b s x y u n) (P : Fin g ⊕ Fin g → ℂ → S)
    (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (X : Fin g ⊕ Fin g → ℂ → ℂ) (ℓ : ℝ)
    (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G strip
  bijective {q : ℝ × ℝ} (hq : q ∈ strip) : Function.Bijective (G q)
  smul_I {q : ℝ × ℝ} (hq : q ∈ strip) (v : Fin g → ℂ) :
    GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G q (I • v)) =
      I • GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G q v)
  exists_norm_le : ∃ C, ∀ q ∈ strip, ‖G q‖ ≤ C ∧ ∀ v, ‖v‖ ≤ C * ‖G q v‖
  edge {i : Fin g} {j : Fin g ⊕ Fin g} (hj : j = .inl i ∨ j = .inr i) {ζ : ℂ}
    (hζ : ζ.re ∈ Ioc 0 ℓ) :
    let q := (1 / 2 + zeroSign j * (1 / 2 - ζ.re), ζ.im)
    ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ∀ (c : ℂ) (r : ℝ), closedBall c r ⊆ φ.target →
      stripForm u q ∈ onePoint φ c r g → P j (X j ζ) ∈ φ.source → ‖φ (P j (X j ζ)) - c‖ < r →
        ∀ v, pointVelocity D.chart φ c r (q, CR.rep D.curve q) (G q v) =
          fderiv ℝ (fun z => φ (P j z)) (X j ζ) (collarFrame (ν j) (X j ζ) (v i))

end Frames

/-- The limit of a frame along a constant strip that does not depend on the time. -/
private theorem frame_corner {Tα Tβ : Set (SymmetricProductSpace S g)}
    {x y : SymmetricProductSpace S g} {φ : WhitneyClass Tα Tβ x y}
    {F : FramedTori (d := g) Tα Tβ} {r : StripRep g (SymmetricProductSpace S g)} {k : ℤ}
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {W : ℝ → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    {l m : ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hr : r.IsOver φ) (hG : IsGauge F r x y k G)
    (hrx : ∀ p, r.map p = x) (hW : IsFramePath W l m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {f : (Fin g → ℂ) → Fin g → ℂ}
    (hf : ∀ t v, r.frame (s, t) (G (s, t) (W 1 (s, t) v)) = f v) (v : Fin g → ℂ) :
    F.frameβ x (endRotation (F.angle x) s (l 1 s v)) = f v := by
  have hl := (IsGauge.endLimit_frameInChart_mul hr hG hr.2.2.2.2.2.1
    (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hG.left).mul
      (hW.left 1 (right_mem_Icc.2 zero_le_one))
  have hA (t : ℝ) : (r.frameInChart x (s, t) * G (s, t) * W 1 (s, t)) v = f v := by
    rw [← hf t v]
    change chartDeriv x (r.map (s, t)) (r.frame (s, t) (G (s, t) (W 1 (s, t) v))) = _
    rw [hrx, chartDeriv_self]
    rfl
  refine eq_of_forall_dist_le fun ε hε => ?_
  have hε' : 0 < ε / (‖v‖ + 1) := by positivity
  obtain ⟨T, hT⟩ := hl.exists_norm_sub_le hε'
  have h : ‖(r.frameInChart x (s, -T) * G (s, -T) * W 1 (s, -T)) v -
      F.frameβ x (endRotation (F.angle x) s (l 1 s v))‖ ≤ ε / (‖v‖ + 1) * ‖v‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (hT (s, -T) ⟨hs, mem_univ _⟩ (by simp)) v
  rw [hA] at h
  rw [dist_comm, dist_eq_norm]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

/-- **Frames along the discs of a diagram.** The tori have frames that define the official signs.
The complex linear frame along a disc that belongs to them is joined to a frame whose vectors move
one point each near the edges, as the frames of the collars do. The limits of the path depend on the
corners alone. -/
theorem exists_wideFrame {a b : Fin g → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
    (hPd : ∀ i j, i ≠ j → zeroSign i = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ}) (P j '' {z | |z.im| < δ})) :
    ∃ F : FramedTori (d := g) (torus (range ∘ a)) (torus (range ∘ b)), F.ExtendsLocally ∧
      IsCoordinateFrame (torus (range ∘ a)) F.frameα ∧
      IsCoordinateFrame (torus (range ∘ b)) F.frameβ ∧ ∀ ℓ ∈ Ioc (0 : ℝ) (1 / 2),
        ∃ Γ, IsCornerFrame F P ν δ (ℓ / 5) Γ ∧
          ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x y : SymmetricProductSpace S g}
            {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)} {n : ℕ}
            (D : RegularDisc p a b s x y u n) {X : Fin g ⊕ Fin g → ℂ → ℂ},
            (∀ (j : Fin g ⊕ Fin g) (ζ : ℂ), ζ.re ∈ Ioo 0 ℓ → |(X j ζ).im| < δ ∧ P j (X j ζ) ∈
              points (stripForm u (1 / 2 + zeroSign j * (1 / 2 - ζ.re), ζ.im))) →
            let r := Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)
            ∃ (k : ℤ) (G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ))
              (W : ℝ → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)), IsGauge F r x y k G ∧
              IsFramePath W (Γ x 0) (Γ y k) ∧ (∀ q ∈ strip, W 0 q = 1) ∧
              IsWideFrame D P ν X (ℓ / 5) fun q => G q * W 1 q := by
  obtain ⟨F, hFe, hFa, hFb, hF⟩ := exists_framedTori_collar ha hb hab hw hδ
    (P := fun i => P (.inl i)) (Q := fun i => P (.inr i)) (fun i => (hP (.inl i)).1)
    (fun i => (hP (.inr i)).1) (fun i j hij => hPd _ _ (by simpa using hij) rfl)
    (fun i j hij => hPd _ _ (by simpa using hij) rfl)
    (fun i => (hP (.inl i)).2.isCollarWeight) fun i => (hP (.inr i)).2.isCollarWeight
  refine ⟨F, hFe, hFa, hFb, fun ℓ hℓ => ?_⟩
  obtain ⟨C, hC, hΓ⟩ := hF (ℓ / 5) (by linarith [hℓ.1]) (by linarith [hℓ.2])
  -- the frames at the corners are those along constant strips
  have hcorner {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
      {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : Fin g → ℂ} (hz : ∀ i, |(z i).im| < δ) :
      (s ≤ ℓ / 5 → x = SymmetricProductSpace.mk (fun i => P (.inr i) (z i)) → ∀ v,
        F.frameβ x (endRotation (F.angle x) s (turnedCollar (C x) 0 1 s v)) =
          tupleFrame (fun i => P (.inr i)) (fun i z => (√(ν (.inr i) (z, 0)).im)⁻¹) z v) ∧
      (1 - ℓ / 5 ≤ s → x = SymmetricProductSpace.mk (fun i => P (.inl i) (z i)) → ∀ v,
        F.frameβ x (endRotation (F.angle x) s (turnedCollar (C x) 0 1 s v)) =
          tupleFrame (fun i => P (.inl i)) (fun i z => (√(ν (.inl i) (z, 0)).im)⁻¹) z v) := by
    obtain ⟨φ, r, hr, hG, hrx⟩ := exists_stillDisc F hx
    obtain ⟨W, hW, -, hW1, hW2⟩ := hΓ hr hG
      (fun p _ _ => (hrx p).symm ▸ torus_subset_collarTuples (fun i => (hP (.inr i)).1) hδ hx.2)
      (fun p _ _ => (hrx p).symm ▸ torus_subset_collarTuples (fun i => (hP (.inl i)).1) hδ hx.1)
    exact ⟨fun h e => frame_corner hr hG hrx hW hs fun t =>
        hW1 (s, t) ⟨hs, mem_univ _⟩ h z hz ((hrx _).trans e),
      fun h e => frame_corner hr hG hrx hW hs fun t =>
        hW2 (s, t) ⟨hs, mem_univ _⟩ h z hz ((hrx _).trans e)⟩
  -- near the edges the turns do not matter
  have hedge {x : SymmetricProductSpace S g} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
      (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 5 * s ≤ 2 ∨ 3 ≤ 5 * s) :
      endRotation (shiftEnd k (F.angle x)) s * turnedCollar (C x) k 1 s =
        endRotation (F.angle x) s * turnedCollar (C x) 0 1 s := by
    rw [(hC x hx).endRotation_mul_turnedCollar _ k 1 hs, movedTurn_of_ge k (by norm_num),
      middleTurn_of_notMem k h, mul_one]
  refine ⟨fun x => turnedCollar (C x), {
    isFramePath := fun hx => (hC _ hx).isFramePath_turnedCollar
    zero := fun hx k _ hs => (hC _ hx).turnedCollar_zero k hs
    endRotation_mul := fun hx => (hC _ hx).endRotation_mul_turnedCollar _
    edge_zero := fun {z} hz hx k s hs => funext fun v =>
      (congrArg (F.frameβ _) (DFunLike.congr_fun (hedge hx k ⟨hs.1, by linarith [hs.2, hℓ.2]⟩
        (.inl (by linarith [hs.2, hℓ.2]))) v)).trans
          ((hcorner hx ⟨hs.1, by linarith [hs.2, hℓ.2]⟩ hz).1 hs.2 rfl v)
    edge_one := fun {z} hz hx k s hs => funext fun v =>
      (congrArg (F.frameβ _) (DFunLike.congr_fun (hedge hx k ⟨by linarith [hs.1, hℓ.2], hs.2⟩
        (.inr (by linarith [hs.1, hℓ.2]))) v)).trans
          ((hcorner hx ⟨by linarith [hs.1, hℓ.2], hs.2⟩ hz).2 hs.1 rfl v) },
    fun {p _ s x y u n} D {X} hX => ?_⟩
  intro r
  have hr := D.isOver_chartRep
  obtain ⟨k, G₀, hG, -⟩ := exists_gauge hFe hr
  have hmap (q : ℝ × ℝ) (hq : q ∈ strip) : r.map q = stripForm u q := (D.isSectionOf.2 q hq).symm
  -- the tuples near the edges
  have key {e : Fin g → Fin g ⊕ Fin g} (he : Function.Injective e) {ς : ℝ}
      (hς : ∀ n, zeroSign (e n) = ς) {ζ : ℂ} (hζ : ζ.re ∈ Ioo 0 ℓ) :
      stripForm u (1 / 2 + ς * (1 / 2 - ζ.re), ζ.im) =
        SymmetricProductSpace.mk fun n => P (e n) (X (e n) ζ) :=
    eq_mk_of_mem_collars hPd he hς (z := fun j => X j ζ) fun n =>
      ⟨(hX (e n) ζ hζ).1, hς n ▸ (hX (e n) ζ hζ).2⟩
  have h0 (q : ℝ × ℝ) (hq : q ∈ strip) (hqℓ : q.1 ≤ 4 * (ℓ / 5)) :
      r.map q ∈ collarTuples (fun i => P (.inr i)) δ := by
    obtain h | h := hq.1.1.eq_or_lt
    · refine torus_subset_collarTuples (fun i => (hP (.inr i)).1) hδ ?_
      have := (map_edge_mem hr q.2).2
      rwa [show q = (0, q.2) from Prod.ext h.symm rfl]
    · have hζ : (⟨q.1, q.2⟩ : ℂ).re ∈ Ioo 0 ℓ := ⟨h, by linarith [hℓ.1]⟩
      refine ⟨fun i => X (.inr i) ⟨q.1, q.2⟩, fun i => (hX _ _ hζ).1, ?_⟩
      have h2 := key Sum.inr_injective (ς := -1) (fun _ => rfl) hζ
      rw [show (1 / 2 + -1 * (1 / 2 - q.1), q.2) = q from Prod.ext (by ring) rfl] at h2
      exact ((hmap q hq).trans h2).symm
  have h1 (q : ℝ × ℝ) (hq : q ∈ strip) (hqℓ : 1 - 4 * (ℓ / 5) ≤ q.1) :
      r.map q ∈ collarTuples (fun i => P (.inl i)) δ := by
    obtain h | h := hq.1.2.eq_or_lt
    · refine torus_subset_collarTuples (fun i => (hP (.inl i)).1) hδ ?_
      have := (map_edge_mem hr q.2).1
      rwa [show q = (1, q.2) from Prod.ext h rfl]
    · have hζ : (⟨1 - q.1, q.2⟩ : ℂ).re ∈ Ioo 0 ℓ := ⟨sub_pos.2 h, by
        change 1 - q.1 < ℓ
        linarith [hℓ.1]⟩
      refine ⟨fun i => X (.inl i) ⟨1 - q.1, q.2⟩, fun i => (hX _ _ hζ).1, ?_⟩
      have h2 := key Sum.inl_injective (ς := 1) (fun _ => rfl) hζ
      rw [show (1 / 2 + 1 * (1 / 2 - (1 - q.1)), q.2) = q from Prod.ext (by ring) rfl] at h2
      exact ((hmap q hq).trans h2).symm
  obtain ⟨W, hW, hW0, hW1, hW2⟩ := hΓ hr hG h0 h1
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨k, G₀, W, hG, hW, hW0, {
    contDiffOn := hG.contDiffOn.mul (hW.contDiffOn 1 h1m)
    bijective := fun hq => ContinuousLinearMap.isUnit_iff_bijective.1
      ((hG.isUnit hq).mul (hW.isUnit 1 h1m _ hq))
    smul_I := fun {q} hq v =>
      have h2 : W 1 q (I • v) = I • W 1 q v := DFunLike.congr_fun (hW.commute 1 h1m q hq).eq v
      (congrArg (fun v => r.frame q (G₀ q v)) h2).trans (hG.map_smul_I q hq _)
    exists_norm_le := ?_
    edge := fun {i j} hj {ζ} hζ => ?_ }⟩
  · obtain ⟨h1, h2⟩ := hG.hasBoundedDeriv hr
    obtain ⟨C, hC⟩ := h1.2 0
    obtain ⟨C₁, hC₁⟩ := h2.2 0
    obtain ⟨C', hC'⟩ := (hW.hasBoundedDeriv h1m).2 0
    obtain ⟨C₁', hC₁'⟩ := (hW.hasBoundedDeriv_inverse h1m).2 0
    simp only [norm_iteratedFDerivWithin_zero] at hC hC₁ hC' hC₁'
    refine ⟨max (C * C') (C₁' * C₁), fun q hq => ⟨((norm_mul_le _ _).trans (mul_le_mul (hC q hq)
      (hC' q hq) (norm_nonneg _) ((norm_nonneg _).trans (hC q hq)))).trans (le_max_left _ _),
      fun v => ?_⟩⟩
    have h3 : v = Ring.inverse (W 1 q) (Ring.inverse (G₀ q) ((G₀ q * W 1 q) v)) := by
      have h4 : Ring.inverse (W 1 q) * (Ring.inverse (G₀ q) * (G₀ q * W 1 q)) = 1 := by
        rw [← mul_assoc (Ring.inverse (G₀ q)), Ring.inverse_mul_cancel _ (hG.isUnit hq), one_mul,
          Ring.inverse_mul_cancel _ (hW.isUnit 1 h1m q hq)]
      exact (DFunLike.congr_fun h4 v).symm
    calc ‖v‖ ≤ C₁' * (C₁ * ‖(G₀ q * W 1 q) v‖) := by
          conv_lhs => rw [h3]
          exact ((Ring.inverse (W 1 q)).le_of_opNorm_le (hC₁' q hq) _).trans
            (mul_le_mul_of_nonneg_left ((Ring.inverse (G₀ q)).le_of_opNorm_le (hC₁ q hq) _)
              ((norm_nonneg _).trans (hC₁' q hq)))
      _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · obtain ⟨ρ, hρ, hρ'⟩ := D.isSectionOf.1
    have hζ' : ζ.re ∈ Ioo 0 ℓ := ⟨hζ.1, by linarith [hζ.2, hℓ.1]⟩
    have hq : (1 / 2 + zeroSign j * (1 / 2 - ζ.re), ζ.im) ∈ strip := by
      have h2 := hζ.1
      have h3 := hζ'.2.trans_le hℓ.2
      norm_num at h3
      obtain rfl | rfl := hj
      · exact ⟨⟨by simp [zeroSign]; linarith, by simp [zeroSign]; linarith⟩, mem_univ _⟩
      · exact ⟨⟨by simp [zeroSign]; linarith, by simp [zeroSign]; linarith⟩, mem_univ _⟩
    intro q φ hφ c r' hc hqs hi hir v
    replace hqs : D.chart (q, CR.rep D.curve q) ∈ onePoint φ c r' g := by
      rwa [show D.chart (q, CR.rep D.curve q) = stripForm u q from hmap q hq]
    have hV := Transverse.mk_mem_source D.isDiscChart hq ((hρ' q).trans_lt hρ)
    obtain rfl | rfl := hj
    · have hz (i) := (hX (.inl i) ζ hζ').1
      have hqz : r.map q = SymmetricProductSpace.mk fun n => P (.inl n) (X (.inl n) ζ) :=
        (hmap q hq).trans (key Sum.inl_injective (ς := 1) (fun _ => rfl) hζ')
      exact pointVelocity_of_tupleFrame D.isDiscChart (fun i => (hP (.inl i)).1)
        (fun i => (hP (.inl i)).2) hφ hc hV hz hqz hqs hi hir (hW2 q hq (by
          simp only [q, zeroSign, Sum.elim_inl]
          linarith [hζ.2]) _ hz hqz v)
    · have hz (i) := (hX (.inr i) ζ hζ').1
      have hqz : r.map q = SymmetricProductSpace.mk fun n => P (.inr n) (X (.inr n) ζ) :=
        (hmap q hq).trans (key Sum.inr_injective (ς := -1) (fun _ => rfl) hζ')
      exact pointVelocity_of_tupleFrame D.isDiscChart (fun i => (hP (.inr i)).1)
        (fun i => (hP (.inr i)).2) hφ hc hV hz hqz hqs hi hir (hW1 q hq (by
          simp only [q, zeroSign, Sum.elim_inr]
          linarith [hζ.2]) _ hz hqz v)

/-- **The frame of a constant disc.** A common point of the tori is a constant disc. The frame at
this corner, with the whole turns in the middle, is a frame along the disc that is standard near the
edges. -/
theorem IsCornerFrame.exists_isWideFrame {a b : Fin g → Circle → S}
    {F : FramedTori (d := g) (torus (range ∘ a)) (torus (range ∘ b))} {w δ ℓ : ℝ}
    {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
    {Γ : SymmetricProductSpace S g → ℤ → ℝ → ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hΓ : IsCornerFrame F P ν δ ℓ Γ) (hℓ : ℓ ≤ 1)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ (P j) ∧ IsSqueeze w δ (P j) (ν j))
    (hPd : ∀ i j, i ≠ j → zeroSign i = zeroSign j →
      Disjoint (P i '' {z | |z.im| < δ}) (P j '' {z | |z.im| < δ}))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : S} {x : SymmetricProductSpace S g}
    (D : RegularDisc p a b s x x (.const _ x) 0) {X : Fin g ⊕ Fin g → ℂ}
    (hX : ∀ j, |(X j).im| < δ ∧ P j (X j) ∈ points x) (k : ℤ) :
    ∃ G, IsWideFrame D P ν (fun j _ => X j) ℓ G ∧ ∀ q ∈ strip, ∀ v,
      GLUB.fibreDeriv D.chart (q, CR.rep D.curve q) (G q v) =
        F.frameβ x (endRotation (shiftEnd k (F.angle x)) q.1 (Γ x k 1 q.1 v)) := by
  set r := Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)
  have hr := D.isOver_chartRep
  have hx := (mem_inter_of_isOver hr).1
  have hW := hΓ.isFramePath hx k
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmap (q : ℝ × ℝ) (hq : q ∈ strip) : r.map q = x :=
    (D.isSectionOf.2 q hq).symm.trans (stripForm_const x q)
  -- the frame of the coordinates along the disc
  let A := r.frameInChart x
  have hA (q : ℝ × ℝ) (hq : q ∈ strip) : A q = r.frame q := by
    change (chartDeriv x (r.map q)).comp (r.frame q) = _
    rw [hmap q hq, chartDeriv_self]
    rfl
  have hAs (q : ℝ × ℝ) (hq : q ∈ strip) :
      r.map q ∈ (extChartAt 𝓘(ℝ, Fin g → ℂ) x).source := by
    rw [hmap q hq]
    exact mem_extChartAt_source x
  have hAu (q : ℝ × ℝ) (hq : q ∈ strip) : IsUnit (A q) :=
    frameInChart_inverse (hr.2.1 q hq) (hAs q hq)
  have hAd : ContDiffOn ℝ ∞ A strip := fun q hq =>
    (contDiffWithinAt_frameInChart hr hq (hAs q hq)).1
  have hAl (σ : ℤˣ) : ∃ l, EndLimit A l σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) := by
    have h1 : r.HasEnd x σ := by
      obtain rfl | rfl := Int.units_eq_one_or σ
      exacts [hr.2.2.2.2.2.2, hr.2.2.2.2.2.1]
    obtain ⟨-, l, -, hl, -, h2, -⟩ := exists_rep_end hr h1
    exact ⟨l, h2, hl⟩
  -- the frame at the corner
  let E (q : ℝ × ℝ) := (F.frameβ x).restrictScalars ℝ *
    endRotation (shiftEnd k (F.angle x)) q.1 * Γ x k 1 q.1
  have hFu : IsUnit ((F.frameβ x).restrictScalars ℝ) :=
    ContinuousLinearMap.isUnit_iff_bijective.2 (F.bijective_β x hx.2)
  have hEu (q : ℝ × ℝ) (hq : q ∈ strip) : IsUnit (E q) :=
    (hFu.mul (isUnit_endRotation _ _)).mul (hW.isUnit 1 h1m q hq)
  have hEI (q : ℝ × ℝ) (hq : q ∈ strip) (v : Fin g → ℂ) : E q (I • v) = I • E q v := by
    have h1 : Γ x k 1 q.1 (I • v) = I • Γ x k 1 q.1 v :=
      DFunLike.congr_fun (hW.commute 1 h1m q hq).eq v
    change F.frameβ x (endRotation _ q.1 (Γ x k 1 q.1 (I • v))) = _
    rw [h1, endRotation_smul_I, map_smul]
    rfl
  have hRd : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => endRotation (shiftEnd k (F.angle x)) q.1) strip :=
    (contDiffOn_rotation _).comp contDiff_fst.contDiffOn fun q hq => hq.1
  have hEd : ContDiffOn ℝ ∞ E strip :=
    (contDiffOn_const.mul hRd).mul (hW.contDiffOn 1 h1m)
  have hEl (σ : ℤˣ) : ∃ l, EndLimit E l σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) := by
    have h1 : EndLimit (fun p : ℝ × ℝ => Γ x k 1 p.1) (Γ x k 1) σ := by
      obtain rfl | rfl := Int.units_eq_one_or σ
      exacts [hW.right 1 h1m, hW.left 1 h1m]
    exact ⟨_, ((EndLimit.const _ σ).mul
      (EndLimit.of_fst (contDiffOn_rotation _) σ)).mul h1, fun s hs =>
        (hFu.mul (isUnit_endRotation _ _)).mul (hW.isUnit_end 1 h1m s hs).1⟩
  -- the change between them
  let G (q : ℝ × ℝ) := Ring.inverse (A q) * E q
  have hGu (q : ℝ × ℝ) (hq : q ∈ strip) : IsUnit (G q) := (hAu q hq).ringInverse.mul (hEu q hq)
  have hGd : ContDiffOn ℝ ∞ G strip := (contDiffOn_inverse hAd hAu).mul hEd
  have hGl (σ : ℤˣ) : ∃ l, EndLimit G l σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s) := by
    obtain ⟨⟨l, hl, hlu⟩, m, hm, hmu⟩ := hAl σ, hEl σ
    exact ⟨_, (hl.inverse hlu).mul hm, fun s hs => (hlu s hs).ringInverse.mul (hmu s hs)⟩
  have hG (q : ℝ × ℝ) (hq : q ∈ strip) (v : Fin g → ℂ) : r.frame q (G q v) = E q v := by
    have h1 : A q * G q = E q := by
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (hAu q hq), one_mul]
    rw [← hA q hq]
    exact DFunLike.congr_fun h1 v
  refine ⟨G, {
    contDiffOn := hGd
    bijective := fun hq => ContinuousLinearMap.isUnit_iff_bijective.1 (hGu _ hq)
    smul_I := fun {q} hq v =>
      (hG q hq _).trans ((hEI q hq v).trans (congrArg (I • ·) (hG q hq v).symm))
    exists_norm_le := ?_
    edge := fun {i j} hj {ζ} hζ => ?_ }, hG⟩
  · obtain ⟨⟨l, hl, hlu⟩, m, hm, hmu⟩ := hGl 1, hGl (-1)
    obtain ⟨C, hC⟩ := (hasBoundedDeriv_of_endLimits hGd hl hm).2 0
    obtain ⟨C', hC'⟩ := (hasBoundedDeriv_of_endLimits (contDiffOn_inverse hGd hGu)
      (hl.inverse hlu) (hm.inverse hmu)).2 0
    simp only [norm_iteratedFDerivWithin_zero] at hC hC'
    refine ⟨max C C', fun q hq => ⟨(hC q hq).trans (le_max_left _ _), fun v => ?_⟩⟩
    have h1 := (Ring.inverse (G q)).le_of_opNorm_le ((hC' q hq).trans (le_max_right C _)) (G q v)
    rwa [show Ring.inverse (G q) (G q v) = v from
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hGu q hq)) v] at h1
  · -- the tuple in the collars
    have key {e : Fin g → Fin g ⊕ Fin g} (he : Function.Injective e) {ς : ℝ}
        (hς : ∀ n, zeroSign (e n) = ς) : x = SymmetricProductSpace.mk fun n => P (e n) (X (e n)) :=
      eq_mk_of_mem_collars hPd he hς fun n => hX (e n)
    obtain ⟨ρ, hρ, hρ'⟩ := D.isSectionOf.1
    intro q φ hφ c r' hc hqs hi hir v
    have hq : q ∈ strip := by
      have h1 := hζ.1
      have h2 := hζ.2.trans hℓ
      obtain rfl | rfl := hj
      · exact ⟨⟨by simp [q, zeroSign]; linarith, by simp [q, zeroSign]; linarith⟩, mem_univ _⟩
      · exact ⟨⟨by simp [q, zeroSign]; linarith, by simp [q, zeroSign]; linarith⟩, mem_univ _⟩
    have hV := Transverse.mk_mem_source D.isDiscChart hq ((hρ' q).trans_lt hρ)
    replace hqs : D.chart (q, CR.rep D.curve q) ∈ onePoint φ c r' g := by
      rwa [show D.chart (q, CR.rep D.curve q) = stripForm (.const _ x) q from
        (D.isSectionOf.2 q hq).symm]
    obtain rfl | rfl := hj
    · have h1 := key Sum.inl_injective (ς := 1) fun _ => rfl
      have h2 := hΓ.edge_one (fun i => (hX (.inl i)).1) (h1 ▸ hx) k (s := q.1)
        ⟨by simp [q, zeroSign]; linarith [hζ.2], hq.1.2⟩
      rw [← h1] at h2
      exact pointVelocity_of_tupleFrame D.isDiscChart (fun i => (hP (.inl i)).1)
        (fun i => (hP (.inl i)).2) hφ hc hV (fun i => (hX (.inl i)).1) ((hmap q hq).trans h1) hqs hi
          hir ((hG q hq v).trans (congrFun h2 v))
    · have h1 := key Sum.inr_injective (ς := -1) fun _ => rfl
      have h2 := hΓ.edge_zero (fun i => (hX (.inr i)).1) (h1 ▸ hx) k (s := q.1)
        ⟨hq.1.1, by simp [q, zeroSign]; linarith [hζ.2]⟩
      rw [← h1] at h2
      exact pointVelocity_of_tupleFrame D.isDiscChart (fun i => (hP (.inr i)).1)
        (fun i => (hP (.inr i)).2) hφ hc hV (fun i => (hX (.inr i)).1) ((hmap q hq).trans h1) hqs hi
          hir ((hG q hq v).trans (congrFun h2 v))

end SeibergWitten.HeegaardPlug
