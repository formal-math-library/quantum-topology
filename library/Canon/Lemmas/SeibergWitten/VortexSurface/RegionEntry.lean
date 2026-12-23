/-
Entries of normal maps for families of lines whose last one has one solution.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FineNets
import Canon.Lemmas.MonopoleFloer.Lines.VariantSteps
import Canon.Lemmas.MonopoleFloer.Signs.VariantSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.GeneratorEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.LevelVariants
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalLines
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionNumber
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionOnly
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionSolution

/-!
# Entries of normal maps for lines with one solution

A family of lines begins with a line that rests.  All of them begin at one one-form, and their late
one-forms are a path.  Let the last line have one solution between the only monopoles with a label.
Then the normal maps along the path have the sign of this solution as an entry.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_hasEntry`
-/

open Filter Finsupp MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface
open FurtherProofs.InstantonKnot (BorderFunction)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l m : GradedLabel A}
  {R E₀ h₀ a b ε E C v α v' S φ : ℝ} {ξ : ℝ → D.Slice → Fin 3 → ℝ} {ξ₀ : D.Slice → Fin 3 → ℝ}
  {x y : MonopoleFloer.Field D.Slice}

/-- Actions are not much smaller than zero. -/
private theorem IsLevelEnd.neg_two_le (h : D.IsLevelEnd lab h₀ b a ε E v v' ξ₀) (hε : ε ≤ 1 / 2)
    (hx : IsStationary D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ₀) x)
    (hm : x ∈ lab m) : -2 ≤ A m.label := by
  obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps hx.smooth)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 := h.isClusterLabelling.neg_one_le h0 hx (zeroPart_mem_symmOps hx.smooth) (by simp) hk
  have h2 := (abs_le.1 (h.isClusterLabelling.abs_level_sub_le h0 hx
    (zeroPart_mem_symmOps hx.smooth) (by simp) hk hm)).2
  linarith

/-- **Late generators** with the label of a monopole that is alone with it are near this
monopole. -/
private theorem IsLevelEnd.eventually_exists_mem (h : D.IsLevelEnd lab h₀ b a ε E v v' ξ₀)
    {hξ : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ₀)}
    (hx : (D.perturb hξ).IsNondegenerate x) (hxm : D.IsOnlyPair lab m ξ₀ x) (hm : A m.label ≤ a)
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : D.TendsToForm q (exactForm D.isLocalFrameOn ξ₀)) {r : ℝ} (hr : 0 < r) : ∀ᶠ n in atTop,
      ∀ X : D.LabelledDatum lab a, X.perturbation = q n → ∀ g, X.label g = m.label →
        ∃ y ∈ lab m, g.IsRepresentedBy y ∧ IsNearPair D.isLocalFrameOn D.field 0 r y x := by
  obtain ⟨x', hx'x, h1⟩ := h.isClusterLabelling.exists_tendsto (t := 0) (by simp) hq hx hxm.mem
    fun y hy l hl hlm => by
      obtain ⟨g, hg, rfl⟩ := hxm.exists_eq hy hl hlm
      exact ⟨_, inv_mem_gaugeGroup hg, gaugeField_inv_gaugeField D.field_ne_zero hg y⟩
  filter_upwards [h1, hx'x.eventually_le_const hr] with n ⟨h2, h3, _, h5⟩ h6 X hX g hg
  rw [← hX] at h3 h5
  obtain ⟨σ, hσ, -, h7⟩ := HasClusters.exists_forall_eq (D := X.datum) X.hasClusters
    ⟨h3, X.mem_allowed h3.toIsStationary h2 hm⟩ h2 hm h5
  obtain rfl := h7 g hg
  exact ⟨x' n, h2, hσ, _, const_mem_gaugeGroup norm_one, by rwa [gaugeField_one]⟩

/-- Whether a pair is nondegenerate depends on the one-form only. -/
private theorem isNondegenerate_of_eq {ξ₁ : D.Slice → Fin 3 → ℝ} (hξ : ξ₀ = ξ₁)
    {h : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ₀)}
    {h' : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ₁)}
    (hx : (D.perturb h).IsNondegenerate x) : (D.perturb h').IsNondegenerate x := by
  subst hξ
  exact hx

/-- The ends of a rigid solution are nondegenerate for the one-forms before and after they move. -/
private theorem IsRegionLine.isNondegenerate
    (h : D.IsRegionLine lab l R E₀ h₀ a ε E C v α v' S ξ φ) {b : Fin 0 → ℝ → ℝ}
    {η : Fin 0 → D.Slice → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : D.IsRigidLine (fun t => exactForm D.isLocalFrameOn (ξ t)) (S + 22) b η x y z)
    (h₁ : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn (ξ (-S))))
    (h₂ : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn (ξ S))) :
    (D.perturb h₁).IsNondegenerate x ∧ (D.perturb h₂).IsNondegenerate y :=
  ⟨isNondegenerate_of_eq (h.eq_left (by linarith)) hz.isNondegenerate_left,
    isNondegenerate_of_eq (h.eq_right (by linarith)) hz.isNondegenerate_right⟩

/-- Gauge transforms of a solution in the region lie in the region, and have the same energy. -/
private theorem IsRegionLine.forall_le_and_lt
    (h : D.IsRegionLine lab l R E₀ h₀ a ε E C v α v' S ξ φ) {z u : ℝ → MonopoleFloer.Field D.Slice}
    (hu : IsSmoothFamily u) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    (hz : ∀ t, gaugeField D.isLocalFrameOn D.field g (u t) = z t) {K : ℝ}
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 u t) ^ 2 ≤ K)
    (hφ : |D.velocityFlux ξ u - φ| < R) :
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ K) ∧
      |D.velocityFlux ξ z - φ| < R := by
  obtain rfl := funext hz
  refine ⟨fun a b hab => ?_, by rwa [h.isPathCondition.apply_gaugeField hu hg]⟩
  simpa only [timeDeriv_gaugeField D.isLocalFrameOn _ hu,
    fieldNorm_zero_turnField D.field_ne_zero hg] using hE a b hab

/-- A solution in the region of a line leads from a label to the same label, if its ends have the
same action. -/
private theorem IsRegionLine.isOnlyPair_right
    (h : D.IsRegionLine lab l R E₀ h₀ a ε E C v α v' S ξ φ) {z : ℝ → MonopoleFloer.Field D.Slice}
    (hz : IsMovingLine D.isLocalFrameOn D.field (fun t => exactForm D.isLocalFrameOn (ξ t)) x y z)
    (hzy : TendsToField D.frame atTop z y)
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E)
    (hφ : |D.velocityFlux ξ z - φ| ≤ R) (hx : IsSmoothField x) (hy : IsSmoothField y)
    (hxl : x ∈ lab l) (hm : m.label = l.label) (hym : D.IsOnlyPair lab m (ξ S) y) :
    D.IsOnlyPair lab l (ξ S) y := by
  obtain ⟨b, b', h₁, -⟩ := h.exists_isLevelEnd
  have hlab := h₁.isClusterLabelling.isLabelling
  obtain ⟨m', hm', h1⟩ := h.exists_le ⟨hz.smooth, fun t _ => hz.flow t⟩ hE hφ le_rfl
    (hlab.eventually_mem hz.smooth hx hz.tendsto_atBot hxl)
  obtain ⟨t, ht, ht'⟩ := (h1.and (hlab.eventually_mem hz.smooth hy hzy hym.mem)).exists
  obtain rfl := hlab.eq_of_mem ht ht'
  obtain rfl | hm' := hm'
  · exact hym
  · exact (hm'.1.ne (congrArg A hm)).elim

/-- Generators are not joined to themselves: the differential of a multiple of a generator does not
contain it. -/
private theorem differential_apply_eq_zero {X : D.LabelledDatum lab a}
    (h : IsClusterMap A a X.label X.degree X.label X.degree (-1) X.counted.differential) {l : Λ}
    (hl : A l ≤ a) {g : X.toChange.datum.CriticalClass} (hg : ∀ i, X.label i = l ↔ i = g)
    {z : X.toChange.datum.CriticalClass →₀ ℤ} (hz : ∀ i, z i ≠ 0 → X.label i = l) :
    X.counted.differential z g = 0 := by
  obtain ⟨c, rfl⟩ := support_subset_singleton'.1 fun i hi =>
    Finset.mem_singleton.2 ((hg i).1 (hz i (mem_support_iff.1 hi)))
  have h1 {ι : Type} (F : (ι →₀ ℤ) →ₗ[ℤ] (ι →₀ ℤ)) (i : ι) :
      F (single i c) i = c * F (single i 1) i := by
    simpa using congrArg (· i) (F.map_smul c (single i 1))
  refine (h1 _ g).trans (mul_eq_zero_of_right c ?_)
  by_contra h1
  have hgl : X.label g = l := (hg g).2 rfl
  rcases h g (hgl ▸ hl) g h1 with h2 | h2
  · omega
  · exact h2.1.false

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)

section Forms

variable {P} {s : ℝ} {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)}
  {a : ℝ} {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w) (p : ℝ)

/-- Data for a family of one-forms are data for the metric. -/
private theorem exists_eq_on (X : (hw.toPath.datum p).LabelledDatum lab a) :
    ∃ X₀ : (P.datum s).LabelledDatum lab a, X = X₀.on hw p :=
  ⟨{  perturbation := X.perturbation
      isTame := X.isTame
      allowed := X.allowed
      gaugeField_mem := X.gaugeField_mem
      isAdmissible := X.isAdmissible
      isRegular := X.isRegular
      orientation := X.orientation
      point := X.point
      cut := X.cut
      label := X.label
      degree := X.degree
      hasClusters := X.hasClusters
      mem_allowed := X.mem_allowed }, rfl⟩

/-- Data for a family of one-forms may differ by their allowed pairs only. -/
private theorem isVariant_on {X Z : (P.datum s).LabelledDatum lab a} (h : X.IsVariant Z) :
    (X.on hw p).IsVariant (Z.on hw p) := by
  obtain ⟨S, hS, hr, l, d, hc, hm, rfl⟩ := h
  exact ⟨S, hS, hr, l, d, hc, hm, rfl⟩

end Forms

/-- **Lines with one solution.**  The normal maps along the path of the late one-forms of a family
of lines have the sign of the only solution of the last line as an entry. -/
theorem exists_forall_hasEntry (hP : ∀ t, P.frame t = P.frame 0) : ∃ C₀ > 0, ∀ {s : ℝ}
    {Λ : Type} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : GradedLabel A}
    {R E₀ h a ε E C v i v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}, C₀ ≤ C →
    (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v i v' S Ξ φ → ContDiff ℝ ∞ φ → 0 < h →
    ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 100 * (E₀ + (a + 5) / h + R + 20) ≤ E → A l.label ≤ a →
    v ∈ Ioo (i / 2) i → i < v' → (∀ t, Ξ 0 t = Ξ 0 (-S)) → |φ 0| < R →
    ∀ {w : ℝ → Y → Fin 3 → ℝ} (hw : P.AreForms s w),
    (∀ u, w u = exactForm (Y := Y) (P.isLocalFrameOn s) (Ξ u S)) →
    ∀ {κ γ η' E' : ℝ} {b' : ℝ → ℝ}, hw.toPath.HasClusters (Icc 0 1) lab a κ b' γ η' E' i →
    -- the solution of the last line
    ∀ {b : Fin 0 → ℝ → ℝ} {η : Fin 0 → Y → Fin 3 → ℝ} {x y : MonopoleFloer.Field Y}
      {z : ℝ → MonopoleFloer.Field Y}, (P.datum s).IsRigidLine
        (fun t => exactForm (P.datum s).isLocalFrameOn (Ξ 1 t)) (S + 22) b η x y z →
    (P.datum s).IsOnlyPair lab l (Ξ 1 (-S)) x →
    (∃ l', l'.label = l.label ∧ (P.datum s).IsOnlyPair lab l' (Ξ 1 S) y) →
    (∀ x' y' u, IsMovingLine (P.datum s).isLocalFrameOn (P.datum s).field
        (fun t => exactForm (P.datum s).isLocalFrameOn (Ξ 1 t)) x' y' u →
      (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm (P.datum s).frame 0 (timeDeriv 1 u t) ^ 2 ≤ E) →
      (∃ g ∈ gaugeGroup Y, gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g x' = x) →
      (∃ g ∈ gaugeGroup Y, gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g y' = y) →
        ∃ g ∈ gaugeGroup Y, ∀ t,
          gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g (u t) = z t) →
    -- the signs
    ∀ {ς : (P.datum s).Limit → (P.datum s).Limit → BorderFunction (P.datum s).spinc.pairs.jets
        (Lp PairSpace 2 (P.datum s).metric.cylinder.volume)} {χ : (P.datum s).LimitPath → ℤ}
      {s₀ s₁ : (P.datum s).Limit} {n : ℤ}, (P.datum s).IsLimitLine ς → SliceDatum.IsPathSign ς χ →
    (P.datum s).IsLimitAt (exactForm (P.datum s).isLocalFrameOn (Ξ 1 (-S))) x s₀ →
    (P.datum s).IsLimitAt (exactForm (P.datum s).isLocalFrameOn (Ξ 1 S)) y s₁ →
    (P.datum s).HasClockSign ς b η s₀ s₁ z n → ∃ r₁ > 0, ∀ σ : SignSystem A a,
      (∀ u ∈ ({0, 1} : Set ℝ), ∀ (X : (P.datum s).LabelledDatum lab a) g μ,
        σ (hw.toPath.datum u) lab (X.on hw u) g μ →
          X.HasSign ς χ r₁ (exactForm (P.datum s).isLocalFrameOn (Ξ u S)) g μ) →
      hw.toPath.HasEntry (Icc 0 1) i lab l.label σ 0 1 n := by
  borelize Y
  obtain ⟨C₁, hC₁, hsol⟩ := exists_forall_exists_isMovingLine hP
  obtain ⟨C₂, -, hmap⟩ := exists_isRegionMap hP
  obtain ⟨C₃, -, hway⟩ := exists_forall_isNormalWay hP
  refine ⟨max C₁ (max C₂ C₃), lt_max_of_lt_left hC₁, ?_⟩
  intro s Λ A lab l R E₀ h a ε E C v i v' S Ξ φ hC hΞ hφ hh hε hR hE₀ hE hl hv hv' h0 hφ0 w hw hwΞ
    κ γ η' E' b' hcl b η x y z hz hx ⟨l', hl', hy⟩ honly ς χ s₀ s₁ n hς hχ hs₀ hs₁ hn
  simp only [max_le_iff] at hC
  obtain ⟨hC₁', hC₂', hC₃'⟩ := hC
  have H := hΞ.isRegionLine (s := 1) ⟨zero_le_one, le_rfl⟩
  have hS := H.nonneg
  obtain ⟨c, c', h₁, h₂, -⟩ := H.exists_isLevelEnd
  -- the ends are nondegenerate
  obtain ⟨hxn, hyn⟩ := H.isNondegenerate hz (h₁.isClusterLabelling.isTame 0)
    (h₂.isClusterLabelling.isTame 0)
  have ha : 0 ≤ (a + 5) / h :=
    div_nonneg (by linarith [h₁.neg_two_le hε hxn.1.toIsStationary hx.mem]) hh.le
  have hK : 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E := by linarith
  -- the solution lies in the region
  obtain ⟨hzE, hzφ⟩ : (∀ t t', t ≤ t' → ∫ τ in t..t', fieldNorm (P.datum s).frame 0
      (timeDeriv 1 z τ) ^ 2 ≤ 5 * (E₀ + (a + 5) / h + R + 20) + 2) ∧
      |(P.datum s).velocityFlux (Ξ 1) z - φ 1| < R := by
    obtain ⟨x', y', u, hu, hux, huy, huφ, huE⟩ := hsol hC₁' hΞ hφ hh hε hR hE₀ hK hl hv hv' h0 hφ0
      hw hwΞ hcl hx hl' hy hxn hyn
    obtain ⟨g, hg, hgz⟩ := honly x' y' u hu (fun t t' h => (huE t t' h).trans hK) hux huy
    exact H.forall_le_and_lt hu.smooth hg hgz huE huφ
  have hy' := H.isOnlyPair_right hz.isMovingLine hz.tendsto_atTop
    (fun t t' h => (hzE t t' h).trans hK) hzφ.le hxn.1.smooth hyn.1.smooth hx.mem hl' hy
  obtain ⟨r₁, hr₁, hnum⟩ := exists_forall_isCountMap_apply (P := P) (lab := lab) (a := a) H.isSmooth
    hS (fun _ => H.eq_left) (fun _ => H.eq_right) hz (H.isOnlyIn hz hx hy' hzE hzφ.le (by linarith)
      honly) hzφ hς hχ hn hs₀ hs₁
  refine ⟨r₁, hr₁, fun σ hσ => ?_⟩
  have hways := hcl.hasWays isCompact_Icc (convex_Icc 0 1)
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hΞ0 : Ξ 0 S = Ξ 1 (-S) := (h0 S).trans (hΞ.eq_left 1 le_rfl).symm
  have e0 : w 0 = exactForm (P.datum s).isLocalFrameOn (Ξ 1 (-S)) :=
    (hwΞ 0).trans (congrArg (exactForm (P.datum s).isLocalFrameOn) hΞ0)
  -- fewer early pairs
  have hval {v : Y → Fin 3 → ℝ} (hv : w 0 = v)
      (hξ : IsTame (P.datum s).isLocalFrameOn (P.datum s).field fun _ => (v, 0))
      (hf : HasFlatConnection (P.datum s).isLocalFrameOn (P.datum s).field)
      {y : MonopoleFloer.Field Y}
      (hy : IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (fun _ => (v, 0)) y) :
      (∃ m, y ∈ lab m ∧ A m.label ≤ a) → ((P.datum s).perturb hξ).value y 0 ≤ i / 2 := by
    subst hv
    exact (hcl.value i0 hf y hy).1
  have h₁' : (P.datum s).IsLevelEnd lab h c a ε E (i / 2) v' (Ξ 1 (-S)) := {
    isClusterLabelling := h₁.isClusterLabelling
    value_mem := fun hξ _ hf hy => ⟨hval e0 hξ hf hy, (h₁.value_mem hξ hf hy).2⟩ }
  obtain ⟨α₀, hα₀, hα₀'⟩ := exists_between hv.1
  refine hcl.hasEntry_of_isVariant hways i0 i1 hl fun N {q q'} hq hq' => ?_
  have hq0 : (P.datum s).TendsToForm q (exactForm (P.datum s).isLocalFrameOn (Ξ 1 (-S))) :=
    e0 ▸ hq.1
  have hq1 : (P.datum s).TendsToForm q' (exactForm (P.datum s).isLocalFrameOn (Ξ 1 S)) :=
    hwΞ 1 ▸ hq'.1
  by_contra hcon
  obtain ⟨ψ, hψ, k1⟩ := extraction_of_frequently_atTop ((not_eventually.1 hcon).and_eventually
    ((h₁'.eventually_exists_isRestriction hcl.exists_lt ⟨hα₀, hα₀'.trans (hv.2.trans hv')⟩ hq0).and
      (h₂.eventually_exists_isRestriction hcl.exists_lt ⟨hv.2, hv'⟩ hq1)))
  have hψ' := hψ.tendsto_atTop
  have k2 (m : ℕ) : ∃ (X X' : (P.datum s).LabelledDatum lab a) (g : _) (g' : _) (μ μ' : ℤ),
      X.perturbation = q (ψ m) ∧ X'.perturbation = q' (ψ m) ∧
      (∀ i, X.label i = l.label ↔ i = g) ∧ (∀ i, X'.label i = l.label ↔ i = g') ∧
      X.HasSign ς χ r₁ (exactForm (P.datum s).isLocalFrameOn (Ξ 1 (-S))) g μ ∧
      X'.HasSign ς χ r₁ (exactForm (P.datum s).isLocalFrameOn (Ξ 1 S)) g' μ' ∧
      ∀ (Z Z' : (P.datum s).LabelledDatum lab a) (j j') (F), X.IsVariant Z → X'.IsVariant Z' →
        (∀ i, Z.label i = l.label ↔ i = j) → (∀ i, Z'.label i = l.label ↔ i = j') →
        IsNormalWay N i (Z.on hw 0) (Z'.on hw 1) F → Z.IsEquiv Z' F →
          F (single j 1) j' ≠ n * (μ * μ') := by
    have k3 := (k1 m).1
    simp only [not_forall, exists_prop] at k3
    obtain ⟨X, X', g, g', μ, μ', hX, hX', hg, hg', hμ, hμ', hne⟩ := k3
    obtain ⟨X, rfl⟩ := exists_eq_on hw 0 X
    obtain ⟨X', rfl⟩ := exists_eq_on hw 1 X'
    refine ⟨X, X', g, g', μ, μ', hX, hX', hg, hg', hΞ0 ▸ hσ 0 (by simp) X g μ hμ,
      hσ 1 (by simp) X' g' μ' hμ', fun Z Z' j j' F hZ hZ' hj hj' hF hFe hFj => hne ?_⟩
    obtain ⟨F', hF'⟩ := hFe.exists_inverse
    exact ⟨Z.on hw 0, Z'.on hw 1, j, j', F, isVariant_on hw 0 hZ, isVariant_on hw 1 hZ', hj, hj',
      hF, hF'.isClusterMap, hFj⟩
  choose X X' g g' μ μ' hX hX' hg hg' hμ hμ' hne using k2
  choose Z E₁ hZ hZe hZα using fun m => (k1 m).2.1 (X m) (hX m)
  choose Z' E₂ hZ' hZe' hZα' using fun m => (k1 m).2.2 (X' m) (hX' m)
  choose j hj gx hgx hjx using fun m => (hZ m).1.exists_forall_label_eq_iff hl (hg m)
  choose j' hj' gx' hgx' hjx' using fun m => (hZ' m).1.exists_forall_label_eq_iff hl (hg' m)
  have hjl (m : ℕ) : (Z m).label (j m) = l.label := (hj m _).2 rfl
  have hjl' (m : ℕ) : (Z' m).label (j' m) = l.label := (hj' m _).2 rfl
  have hZp (m : ℕ) : (Z m).perturbation = q (ψ m) := (hZ m).1.perturbation_eq.symm.trans (hX m)
  have hZp' (m : ℕ) : (Z' m).perturbation = q' (ψ m) := (hZ' m).1.perturbation_eq.symm.trans (hX' m)
  have t0 : (P.datum s).TendsToForm (fun m => (Z m).perturbation)
      (exactForm (P.datum s).isLocalFrameOn (Ξ 1 (-S))) := by
    simpa only [hZp] using hq0.comp hψ'
  have t1 : (P.datum s).TendsToForm (fun m => (Z' m).perturbation)
      (exactForm (P.datum s).isLocalFrameOn (Ξ 1 S)) := by
    simpa only [hZp'] using hq1.comp hψ'
  -- the map that counts the solutions in the region
  obtain ⟨p, β, hp, hβ, k3⟩ := hmap hC₂' H hα₀' (X := Z) (X' := Z') t0 t1
    (fun m => (congrArg SliceDatum.Change.allowed (hZα m)).subset)
    (fun m => (congrArg SliceDatum.Change.allowed (hZα' m)).superset) (S' := S + 22) (by linarith)
    (by linarith)
  have k4 := hway hC₃' hΞ hφ hh hε hR hE₀ hK hl hv hv' h0 hφ0 hw hwΞ hcl N hZα' (S' := S + 22)
    (fun t ht => (H.eq_left (by linarith)).trans (H.eq_left (by linarith)).symm)
    (fun t ht => (H.eq_right (by linarith)).trans (H.eq_right (by linarith)).symm) (by linarith) hp
    hβ
  have k5 (r : ℝ) (hr : 0 < r) := hψ'.eventually (h₁.eventually_exists_mem hxn hx hl hq0 hr)
  have k6 (r : ℝ) (hr : 0 < r) := hψ'.eventually (h₂.eventually_exists_mem hyn hy' hl hq1 hr)
  have k7 := hnum hp hβ (g := j) (g' := j') fun r hr => by
    filter_upwards [k5 r hr, k6 r hr] with m h3 h4
    obtain ⟨y₁, -, h5⟩ := h3 (Z m) (hZp m) (j m) (hjl m)
    obtain ⟨y₂, -, h6⟩ := h4 (Z' m) (hZp' m) (j' m) (hjl' m)
    exact ⟨⟨y₁, h5⟩, y₂, h6⟩
  obtain ⟨m, ⟨f, hf⟩, k4, k5, k7, k8⟩ := (k3.and (k4.and ((k5 1 one_pos).and (k7.and
    (hψ'.eventually (hways.eventually_isClusterMap i1 hq')))))).exists
  obtain ⟨y₀, hy₀, hy₀', -⟩ := k5 (Z m) (hZp m) (j m) (hjl m)
  obtain ⟨F, hF, hFN, u, hu, hFu⟩ := k4 ⟨y₀, hy₀, hy₀'⟩ (fun i => (hj m i).1) hf.isCountMap
  refine hne m (Z m) (Z' m) (j m) (j' m) F (hZ m).1 (hZ' m).1 (hj m) (hj' m) hFN hF ?_
  obtain ⟨s₀', hs₀', e, he, hE₀⟩ := ((hμ m).of_isVariant hς (hZ m).1 ((hjl m).trans
    ((hg m _).2 rfl).symm) (hgx m) (hjx m)).exists_hasEndSign hχ hx (hjl m)
  obtain ⟨s₁', hs₁', e', he', hE₁⟩ := ((hμ' m).of_isVariant hς (hZ' m).1 ((hjl' m).trans
    ((hg' m _).2 rfl).symm) (hgx' m) (hjx' m)).exists_hasEndSign hχ hy' (hjl' m)
  have k9 := hFu (j' m) (hjl' m)
  rw [SliceDatum.differential_apply_eq_zero (X := Z' m) (k8 ((Z' m).on hw 1) (hZp' m)) hl (hj' m)
    hu, add_zero, k7 hf.isCountMap he he' (hs₀'.eq hs₀ ▸ hE₀) (hs₁'.eq hs₁ ▸ hE₁)] at k9
  exact k9.symm.trans (mul_comm _ _)

end DataPath

end FurtherProofs.MonopoleKnot
