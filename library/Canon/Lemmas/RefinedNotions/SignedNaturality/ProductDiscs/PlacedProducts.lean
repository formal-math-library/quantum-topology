/-
Products with the new crossing of a stabilisation, for diagrams of genus one.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.StabilisedSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.TurnedSpheres
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.FilledSections
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.RingLoop
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.SmoothFilling
import Canon.Lemmas.RefinedNotions.SignedNaturality.ProductDiscs.WidePart

/-!
# Products over the disc of a stabilisation

Let a diagram of genus one be stabilised.  Every class of its discs has a representative with a
companion in the stabilisation that is its product with the new crossing off the disc at which the
sum is formed.  The two have the same framings.

## Main results

* `RefinedNotions.SignedNaturality.exists_productRep_of_genus_eq_one`: the representatives.
-/

open scoped Manifold ContDiff
open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Stab FarFloer.Signs FarFloer.ContactIndependence
open FloerTheory.ConjugationDegree Supplements.ContactIndependence
open FloerTheory.SuturedShellSigns.PointPath (single singleDiffeo)
open SymmetricProductSpace (points)

noncomputable section

namespace RefinedNotions.SignedNaturality

section Surfaces

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  [CompactSpace S'] [ConnectedSpace S'] {κ : OpenPartialHomeomorph S ℂ}
  {e : OpenPartialHomeomorph S S'} {W A B : Set S'} {c : S'} {d n : ℕ} {a b : Fin d → Circle → S}
  {a' b' : Fin n → Circle → S'}

/-- **Products with a crossing, for one circle of each family.**  Let a surface without a small disc
be carried to another one, and let the circles there be the carried ones with a pair appended that
crosses in `c`.  Every class of discs of the first surface has a representative with a companion in
the second that is its product with `c` off a larger disc. -/
theorem exists_productRep_of_isAppendedPair [NeZero n] (hd : d = 1) (hn : n = d + 1)
    (h : IsAppendedPair e W A B c a b a' b') (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hball : closedBall 0 1 ⊆ κ.target) (hsrc : (κ.symm '' closedBall 0 (1 / 4))ᶜ ⊆ e.source)
    (hoff : ∀ i, Disjoint (κ.symm '' closedBall 0 1) (range (a i) ∪ range (b i)))
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a k (Circle.exp t))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b k (Circle.exp t))
    (ha' : IsCurveFamily a') (hb' : IsCurveFamily b') (hab' : Crosses a' b')
    (has' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => a' k (Circle.exp t))
    (hbs' : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b' k (Circle.exp t))
    (hJ : IsTamedPath (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (complexStructurePath _))
    {x₀ : SymmetricProductSpace S' n}
    (hS : ∀ (k : ℤ) (B : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)), IsUnit B → Commute B (Gauge.mulI n) →
      ∃ v Ψ, IsTurnedSphere B x₀ k v Ψ) {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b)) {x' y' : SymmetricProductSpace S' n}
    (hx' : points x' = c ::ₘ (points x).map e) (hy' : points y' = c ::ₘ (points y).map e)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) :
    ∃ (φ' : WhitneyClass (torus (range ∘ a')) (torus (range ∘ b')) x' y') (i : Fin d ↪ Fin n)
      (r : StripRep d (SymmetricProductSpace S d)) (r' : StripRep n (SymmetricProductSpace S' n))
      (f : StripBorder d), r.IsOver φ ∧ r'.IsOver φ' ∧
      (∀ F : SymmetricProductSpace S d → SymmetricProductSpace S' n,
        (∀ z, (∀ q ∈ points z, q ∉ κ.symm '' closedBall 0 1) →
          points (F z) = c ::ₘ (points z).map e) →
        ∀ p, (∀ q ∈ points (r.map p), q ∉ κ.symm '' closedBall 0 1) →
          r'.map p = F (r.map p) ∧ ∀ v, r'.frame p (extendCoord i v) = (show Fin n → ℂ from
            mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin n → ℂ) F (r.map p) (r.frame p v))) ∧
      IsSplitOff i (r.operator (complexStructurePath _)) (r'.operator (complexStructurePath _)) ∧
      f.IsFraming (r.operator (complexStructurePath _)) (stripSections d) (stripTargets d)
        (stripForms d) ∧
      (extendBorder i f).IsFraming (r'.operator (complexStructurePath _)) (stripSections n)
        (stripTargets n) (stripForms n) := by
  subst hn hd
  obtain ⟨θ, ξ, η, hg⟩ := h.exists_isGluedCrossing ha' hb' hab' has' hbs'
  have hcW : c ∈ W := h.lower_new (h.inter_eq.ge rfl).1
  have : CompactSpace (SymmetricProductSpace S' (1 + 1)) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  -- the tuples off the disc
  set U : Set (SymmetricProductSpace S 1) := {z | ∀ q ∈ points z, q ∉ κ.symm '' closedBall 0 1}
  have hU : IsOpen U := SymmetricProductSpace.isOpen_setOf_forall_mem
    ((isCompact_closedBall 0 1).image_of_continuousOn
      (κ.continuousOn_symm.mono hball)).isClosed.isOpen_compl
  have hUp : ∀ z ∈ U, (z, c) ∈ piece 1 e W := fun z hz => ⟨fun q hq => hsrc fun h =>
    hz q hq (image_mono (closedBall_subset_closedBall (by norm_num)) h), hcW⟩
  have hUb : ∀ z ∈ U, ∀ q ∈ points z, q ∉ κ.symm '' ball 0 1 := fun z hz q hq h =>
    hz q hq (image_mono ball_subset_closedBall h)
  have hUa : torus (range ∘ a) ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩ q hq
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
    exact fun h => disjoint_left.1 (hoff k) h (Or.inl (hp k))
  -- the filling of the disc
  obtain ⟨F, hF, hF'⟩ := exists_ringHomotopy hκ hball h.contMDiffOn h.contMDiffOn_symm
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num) (by norm_num) hsrc c x₀
  have hsm : ∀ w : ℂ, 1 / 4 < ‖w‖ → ‖w‖ < 1 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun w => gluePoint e (single (κ.symm w), c)) w := fun w hw hw' => by
    have ht : w ∈ κ.target := hball (mem_closedBall_zero_iff.2 hw'.le)
    have hp : (single (κ.symm w), c) ∈ piece 1 e W := by
      refine ⟨fun q hq => hsrc ?_, hcW⟩
      obtain ⟨-, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
      rw [mem_compl_iff, mem_image_closedBall_iff hball (by norm_num) ht]
      exact not_le.2 hw
    exact (contMDiffAt_gluePoint_left h.contMDiffOn h.contMDiffOn_symm hp).1.comp
      (g := fun z => gluePoint e (z, c)) w
      ((singleDiffeo.contMDiff _).comp w (((contMDiffOn_real
        (contMDiffOn_symm_of_mem_maximalAtlas hκ)).contMDiffAt
          (κ.open_target.mem_nhds ht)).of_le (by exact_mod_cast le_top)))
  obtain ⟨H, hH, hH', hH₀⟩ := exists_smoothFilling (d := 2) (r := 1 / 4) (ρ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num) hsm F (fun ζ => by simpa using hF ζ) hF'
  -- the framed section
  obtain ⟨G, hG⟩ := Orientation.exists_framedTori ha hb hab has hbs
  have hoff' : ∀ i, ∀ q ∈ range (a i) ∪ range (b i), q ∉ κ.symm '' ball 0 1 := fun i q hq h =>
    disjoint_left.1 (hoff i) (image_mono ball_subset_closedBall h) hq
  obtain ⟨j, E, hjE, hjU⟩ := exists_isFramedSection hg G hκ (ball_subset_closedBall.trans hball)
    (fun q hq => hsrc hq) (fun i q hq => hoff' i q (Or.inl hq))
    (fun i q hq => hoff' i q (Or.inr hq)) hH hH'
    fun k B hB hI =>
      let ⟨v, Ψ, h⟩ := hS k B hB hI
      ⟨v, Ψ, h.isFrameAt, hH₀ ▸ h.eq_point, h.frame_eq⟩
  obtain ⟨r, r', f, hr, hr', him, hsp, hf, hf'⟩ := hjE.exists_productRep
    (hasFlatCharts_tori ha hb hab has hbs) hG hJ hx hy φ
  have hj : ∀ {z z'}, z ∈ U → points z' = c ::ₘ (points z).map e → j z = z' := fun hz hz' =>
    (hjU _ (hUb _ hz)).1.trans (SymmetricProductSpace.ext ((points_gluePoint _).trans hz'.symm))
  obtain rfl := hj (hUa hx.1) hx'
  obtain rfl := hj (hUa hy.1) hy'
  refine ⟨_, _, r, r', f, hr, hr', fun F hF p hp => ?_, hsp, hf, hf'⟩
  have hFe : EqOn (fun z => gluePoint e (z, c)) F U := fun z hz =>
    SymmetricProductSpace.ext ((points_gluePoint _).trans (hF z hz).symm)
  refine ⟨(him p).1.trans (hj hp (hF _ hp)), fun v => ((him p).2 v).trans ?_⟩
  rw [(hjU _ (hUb _ hp)).2, outerFrame_inl,
    ← (contMDiffAt_gluePoint_left h.contMDiffOn h.contMDiffOn_symm (hUp _ hp)).2,
    (hFe.eventuallyEq_of_mem (hU.mem_nhds hp)).mfderiv_eq]
  rfl

end Surfaces

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **Products over the disc of a stabilisation**, for a diagram of genus one.  Every class of discs
has a representative `r` with a companion `r'` in the stabilisation that is its product with the new
crossing wherever `r` is off the disc.  The operator of `r'` is that of `r` with an invertible one
added, and a framing of the first is one of the second. -/
theorem exists_productRep_of_genus_eq_one (hh : K.IsPlacedBy ε D' J' h)
    (hgen : D'.genus = D.genus + 1) (hg : D.genus = 1) {x y : D.Generator} {x' y' : D'.Generator}
    (hx : K.AppendsCrossing ε h (x : D.SymProduct) (x' : D'.SymProduct))
    (hy : K.AppendsCrossing ε h (y : D.SymProduct) (y' : D'.SymProduct))
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y) :
    ∃ (φ' : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
        (x' : D'.SymProduct) y') (κ : Fin (D.genus + 1 - 1) ↪ Fin (D'.genus + 1 - 1))
      (r : StripRep (D.genus + 1 - 1) D.SymProduct) (r' : StripRep (D'.genus + 1 - 1) D'.SymProduct)
      (b : StripBorder (D.genus + 1 - 1)), r.IsOver φ ∧ r'.IsOver φ' ∧
      (∀ F : D.SymProduct → D'.SymProduct,
        (∀ z ∈ {z : D.SymProduct | ∀ q ∈ points z, q ∉ K.chart.symm '' closedBall 0 1},
          K.AppendsCrossing ε h z (F z)) →
        ∀ p, (∀ q ∈ points (r.map p), q ∉ K.chart.symm '' closedBall 0 1) →
          r'.map p = F (r.map p) ∧ ∀ v, r'.frame p (extendCoord κ v) =
            (show Fin (D'.genus + 1 - 1) → ℂ from mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
              𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) F (r.map p) (r.frame p v))) ∧
      IsSplitOff κ (r.operator (complexStructurePath D.SymProduct))
        (r'.operator (complexStructurePath D'.SymProduct)) ∧
      b.IsFraming (r.operator (complexStructurePath D.SymProduct)) (stripSections _)
        (stripTargets _) (stripForms _) ∧
      (extendBorder κ b).IsFraming (r'.operator (complexStructurePath D'.SymProduct))
        (stripSections _) (stripTargets _) (stripForms _) := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hd' : 0 < D'.genus + 1 - 1 := by omega
  set P := AnalyticBridge.pointed D hd
  set P' := AnalyticBridge.pointed D' hd'
  have : CompactSpace D.Surface := P.isOfType.compactSpace
  have : CompactSpace D'.Surface := P'.isOfType.compactSpace
  have : ConnectedSpace D'.Surface := P'.isOfType.connectedSpace
  have : NeZero (D'.genus + 1 - 1) := ⟨hd'.ne'⟩
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨ha', hb', hab'⟩ := RationalGrading.crossing_families D'
  obtain ⟨φ', κ, r, r', b, hr, hr', him, hsp, hf, hf'⟩ := exists_productRep_of_isAppendedPair
    (d := D.genus + 1 - 1) (n := D'.genus + 1 - 1) (by omega) (by omega)
    (isAppendedPair_placedMap hh) K.chart_mem K.closedBall_subset
    ((compl_subset_compl.2 (image_mono (closedBall_subset_closedBall ε.2.2.le))).trans
      (K.isPlumbing ε).1.ge)
    (fun i => K.disjoint_disc.mono_right (union_subset
      (fun q hq => Or.inl (Or.inl (mem_iUnion.2 ⟨i, hq⟩)))
      fun q hq => Or.inl (Or.inr (mem_iUnion.2 ⟨i, hq⟩))))
    ha hb hab P.contMDiff_lower P.contMDiff_upper ha' hb' hab' P'.contMDiff_lower P'.contMDiff_upper
    (D.isTamedPath (AnalyticBridge.data D hd).isPath_complexStructurePath) (x₀ := x'.1)
    (fun k B hB hI => exists_isTurnedSphere (D := P') rfl (by show 2 ≤ D'.genus + 1 - 1; omega) x'
      hB hI k) x.2 y.2 (points_of_appendsCrossing hx) (points_of_appendsCrossing hy) φ
  exact ⟨φ', κ, r, r', b, hr, hr',
    fun F hF => him F fun z hz => points_of_appendsCrossing (hF z hz), hsp, hf, hf'⟩

end RefinedNotions.SignedNaturality
