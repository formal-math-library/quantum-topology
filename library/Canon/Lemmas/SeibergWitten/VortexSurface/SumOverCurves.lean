/-
The differential of monopole Floer homology between two labels as a sum over curves.
-/
import Canon.Lemmas.MonopoleFloer.Levels.FunctionalSum
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveCycle

/-!
# The differential is a sum over curves

For each of finitely many curves let there be a rigid solution of the equations for a moving
one-form that follows this curve.  Then the differential between the two labels, for all regular
data near the last one-form, is a sum of functionals, one for each curve.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_eventually_followsCurves`: trajectories for
  near perturbations.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isFunctionalSum_of_isSeen`: the differential,
  with a property of the functionals.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_isFunctionalSum`: the differential.
-/

open Filter Finsupp Function Manifold MonopoleFloer Set
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Topology Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- **Trajectories for near perturbations** follow the curves at an end of a line, too. -/
theorem SliceDatum.exists_forall_eventually_followsCurves {κ Q : Type*}
    {x : Fin 2 → κ → ℝ} (hx : x 0 ≠ x 1) {c : Q → ℝ → κ → ℝ}
    (hc : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1)))
    {V : Set ((κ → ℝ) × (κ → ℝ))} (hV : V ∈ 𝓤 (κ → ℝ)) :
    ∃ V₀ ∈ 𝓤 (κ → ℝ), ∀ V' ⊆ V₀, ∀ {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
      {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {l : Fin 2 → GradedLabel A}
      {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ} {h a ε E v v' : ℝ} {ξ : D.Slice → Fin 3 → ℝ},
      A (l 1).label < A (l 0).label → (l 0).degree = (l 1).degree + 1 →
      (∀ j, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) →
      D.IsCurveEnd lab l ρ η x c V' h a ε E v v' ξ →
      ∀ {p : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice},
        D.TendsToForm p (exactForm D.isLocalFrameOn ξ) → ∀ᶠ n in atTop,
          D.FollowsCurves lab l (D.curvatureMeans ρ η) x c V (fun _ => -1) E fun _ => p n := by
  obtain ⟨V₀, hV₀, h1⟩ := exists_forall_followsCurves hx hc hV
  refine ⟨V₀, hV₀, fun V' hV' {D Λ A lab l ρ η h a ε E v v' ξ} hA hd hη hξ {p} hp => ?_⟩
  obtain ⟨b, hb⟩ := hξ.exists_isClusterLabelling
  have h2 := hp.isTameFamily (hb.isTame 0)
  have h3 := h1 hb.isLabelling (lt_of_le_of_ne (.inr ⟨hA, by omega⟩) fun h => ?_)
    (fun m h3 h4 => ?_) (fun j => isPathCondition_curvatureMeans (hη j)) (B := fun _ => -1)
    (fun _ _ _ _ _ _ => tendsto_const_nhds) (w := fun _ => exactForm D.isLocalFrameOn ξ) ?_
    (S := 0) (N := 0)
    (fun σ _ => ⟨fun _ _ => rfl, hb.isTame 0, hb.keepsLabels ⟨le_rfl, zero_le_one⟩ (fun _ => 1) 0,
      hξ.followsCurves.mono hV'⟩) (hξ.followsCurves.mono hV') (p := fun n _ => p n) h2.1
    (fun _ => h2.2) ⟨0, fun _ _ _ _ _ => rfl⟩ (β := 0) tendsto_const_nhds
  · simpa using h3
  · exact hA.ne (congrArg (A ·.label) h)
  · obtain rfl | h3 := h3
    · exact .inr rfl
    obtain rfl | h4 := h4
    · exact .inl rfl
    · omega
  · have h3 := (isTameFamily_const D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (m := ⊤)
      (hb.isTame 0)).isSmoothField 0 0 (x := 0) ⟨contMDiff_const, contMDiff_const⟩
    exact h3.1.comp contMDiff_snd

namespace DataPath

variable {κ Q : Type*} {δ : κ → κ} {x : Fin 2 → κ → ℝ} (hx : x 0 ≠ x 1) {c : Q → ℝ → κ → ℝ}
  (hc : ∀ q k τ, HasDerivAt (fun τ => c q τ k) (c q τ (δ k)) τ)
  (hcx : ∀ q, Tendsto (c q) atBot (𝓝 (x 0)) ∧ Tendsto (c q) atTop (𝓝 (x 1)))
  (hci : Injective fun p : Q × ℝ => c p.1 p.2) (hcn : ∀ q τ i, c q τ ≠ x i) {k : Q → κ}
  (hk : ∀ q, c q 0 (δ (k q)) ≠ 0)
include hx hc hcx hci hcn hk

/-- **The differential is a sum over curves**, of functionals `ζ q` for which `Φ q` holds, if this
is so in the end for all functionals that see the cycle of the line `L q`. -/
theorem exists_forall_isFunctionalSum_of_isSeen [Fintype Q] :
    ∃ (K₀ : Q → Finset κ) (r₀ : Q → ℝ), (∀ q, 0 < r₀ q) ∧ ∀ (K : Q → Finset κ) (r : Q → ℝ),
      (∀ q, K₀ q ⊆ K q ∧ r q ∈ Ioo 0 (r₀ q)) → ∃ V ∈ 𝓤 (κ → ℝ),
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y),
      (∀ t, P.frame t = P.frame 0) → ∃ C > 0, ∀ {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
        {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
        {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {h a ε R E₀ E v α v' : ℝ} {ξ₁ : Y → Fin 3 → ℝ},
      (P.datum s).HasShifts lab → (∀ i, ∃ x ∈ lab (l i), IsSmoothField x) →
      A (l 1).label < A (l 0).label → (l 0).degree = (l 1).degree + 1 → A (l 0).label ≤ a →
      (∃ l, a < A l) →
      (∀ j, ρ (δ j) = (ρ j).velocity ∧ η (δ j) = η j ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) →
      0 < h → ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → α < v' →
      (P.datum s).IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁ →
      ∀ (L : ∀ q, (P.datum s).CurveLine lab l ρ η x c V (K q) (r q) R E₀ h a ε E C v α v' ξ₁
        (k q) q),
      (∀ q, ∑ j ∈ K q, ((P.datum s).curvatureMeans ρ η (L q).path j - c q 0 j) ^ 2 < r q) ∧
      ∀ {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
        (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
        (P.datum s).TendsToForm p (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) →
      ∀ {Φ : Q → ℕ → ∀ X : (P.datum s).LabelledDatum lab a, X.toChange.datum.CriticalClass →
          ((X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ) → Prop},
        (∀ q {φ : ℕ → ℕ}, StrictMono φ → ∀ {X : ℕ → (P.datum s).LabelledDatum lab a}
          (F : CurveEquations (L q) X) {t : ∀ n, (X n).toChange.datum.CriticalClass} {β : ℕ → ℝ},
          (∀ n, (X n).toChange = (P.datum s).lowChange (hp (φ n)) α) →
          (∀ r > 0, ∀ᶠ n in atTop, ∃ y, (t n).IsRepresentedBy y ∧
            IsNearPair (P.datum s).isLocalFrameOn (P.datum s).field 0 r y (L q).right) →
          (∀ n, (F.early n).degree (F.generator n) = 0) → Tendsto β atTop (𝓝 0) →
          ∀ᶠ n in atTop, ∀ ζ, F.IsSeen (β n) n (t n) ζ → Φ q (φ n) (X n) (t n) ζ) →
        ∀ᶠ n in atTop,
          ∀ X : (P.datum s).LabelledDatum lab a, X.toChange = (P.datum s).lowChange (hp n) α →
          ∀ t, X.label t = (l 1).label → X.degree t = 0 → (∀ g, X.label g = (l 1).label → g = t) →
            ∃ ζ : Q → (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ,
              IsFunctionalSum A X.label X.degree X.counted.differential (l 0).label t
                (fun q => if 0 < c q 0 (δ (k q)) then -1 else 1) ζ ∧
              ∀ q, (∀ g, X.label g ≠ (l 0).label → ζ q (single g 1) = 0) ∧ Φ q n X t (ζ q) := by
  classical
  obtain ⟨K₁, r₁, hr₁, h1⟩ :=
    SliceDatum.LabelledDatum.exists_forall_isClock hc hcx hci hcn hk
  obtain ⟨K₂, r₂, hr₂, h2⟩ := exists_forall_of_isSeen hx hc hcx hci hcn hk
  refine ⟨fun q => K₁ q ∪ K₂ q, fun q => min (r₁ q) (r₂ q), fun q => lt_min (hr₁ q) (hr₂ q),
    fun K r hK => ?_⟩
  obtain ⟨V₁, hV₁, h1⟩ := h1 K r fun q => ⟨Finset.subset_union_left.trans (hK q).1,
    (hK q).2.1, (hK q).2.2.trans_le (min_le_left _ _)⟩
  obtain ⟨ν, hν, V₂, hV₂, h2⟩ := h2 K r fun q => ⟨Finset.subset_union_right.trans (hK q).1,
    (hK q).2.1, (hK q).2.2.trans_le (min_le_right _ _)⟩
  obtain ⟨V₃, hV₃, h3⟩ := SliceDatum.exists_forall_eventually_followsCurves hx hcx hV₁
  refine ⟨V₂ ∩ V₃, inter_mem hV₂ hV₃, fun {Y} _ _ _ _ _ _ P hP => ?_⟩
  obtain ⟨C, hC, h2⟩ := h2 (V₂ ∩ V₃) inter_subset_left P hP
  refine ⟨C, hC, fun {s Λ A lab l ρ η h a ε R E₀ E v α v' ξ₁} hS hl hA hd ha ha' hη hh hε hR hE₀ hE
    hα hend L => ?_⟩
  replace h2 q := h2 hS hA hd ha ha' (fun j => (hη j).2.2) hh hε hR hE hα hend (L q)
  refine ⟨fun q => (h2 q).1, fun {p} hp hpw {Φ} hΦ => ?_⟩
  obtain ⟨S, hS'⟩ : ∃ S : ℝ, ∀ q, ∀ j ∈ insert (k q) (K q : Set κ), ∀ t, S < |t| →
      (ρ j).1 t = 0 := by
    have h4 : IsCompact (⋃ q, ⋃ j ∈ insert (k q) (K q), tsupport (ρ j).1) :=
      isCompact_iUnion fun q => (insert (k q) (K q)).isCompact_biUnion fun j _ => (ρ j).2.2
    obtain ⟨S, hS'⟩ := h4.isBounded.exists_norm_le
    refine ⟨S, fun q j hj t ht => by_contra fun h5 => ht.not_ge (hS' t ?_)⟩
    exact mem_iUnion₂.2 ⟨q, j, mem_iUnion.2 ⟨by simpa using hj, subset_tsupport _ h5⟩⟩
  -- the cycles, and what is asked of the functionals
  have hcyc := eventually_all.2 fun q => (h2 q).2 (hS' q) hp hpw (Φ := fun n X t ζ =>
    (∃ z, (∀ g, z g ≠ 0 → X.label g = (l 0).label) ∧
      (∀ g, X.label g = (l 0).label → X.counted.differential z g = 0) ∧ IsUnit (ζ z)) ∧
        Φ q n X t ζ) fun {φ} hφ {X} F {t β} hX ht hF hβ =>
      ((F.eventually_exists_cycle (fun j => (hη j).2.2) hR (h2 q).1 ht β).and
        (hΦ q hφ F hX ht hF hβ)).mono fun n hn ζ hζ => ⟨hn.1 ζ hζ, hn.2 ζ hζ⟩
  obtain ⟨b, hb⟩ := hend.exists_isClusterLabelling
  have h01 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hfol := h3 _ inter_subset_right hA hd (fun j => (hη j).2.2) hend hpw
  obtain ⟨β, hβ, hkeep⟩ := hpw.exists_keepsLabels hb.isLabelling (hb.isTame 0)
    (hb.keepsLabels h01 (fun _ => 1) 0)
  filter_upwards [hcyc, hfol, hkeep, hb.eventually_isLevelled rfl h01 hpw (ε := 1) (by linarith)
    one_pos] with n hcyc hfol hkeep hlev X hX t ht ht0 ht1
  have hXp : p n = X.perturbation := (congrArg SliceDatum.Change.perturbation hX).symm
  rw [hXp] at hfol hkeep hlev
  have hlev : X.toChange.datum.IsLevelled lab h b a 1 :=
    ⟨(hlev X.isTame).neg_two_le, (hlev X.isTame).exists_mem, (hlev X.isTame).abs_sub_le⟩
  have hE' : 4 * ((a + 4) / h) ≤ E := by
    obtain ⟨y, hy, m, hm⟩ := X.hasClusters.exists_mem (ht ▸ hA.le.trans ha)
    obtain ⟨j, hj⟩ := SliceDatum.exists_hasFlow
      (SliceDatum.zeroPart_mem_symmOps (D := X.toChange.datum) hy.isMonopole.smooth)
    have h4 := hlev.neg_two_le hy.isMonopole.toIsStationary hj
    have h5 := (abs_le.1 (hlev.abs_sub_le hy.isMonopole.toIsStationary hj hm)).2
    rw [← (X.hasClusters.eq_of_mem hy hj hm).1, ht] at h5
    have h6 : 0 ≤ (a + 4) / h := div_nonneg (by linarith) hh.le
    have h7 : (a + 4) / h ≤ (a + 5) / h := by gcongr; norm_num
    linarith
  obtain ⟨h', r', h4, h5, h6, h7⟩ := h1 hb.isLabelling hS hl hA hd ha hh hlev le_rfl hE' hkeep
    (SliceDatum.isObservable_curvatureMeans (D := X.counted.toSliceDatum) hη S) (hfol.shift S) ht
    ht0 ht1 hν
  have h8 (q : Q) := hcyc q X hX t ht ht0 ht1 (h4 q).1 (h4 q).2 (h5 q)
  let T (v : ℝ × Y → PairSpace) := (P.datum s).curvatureMeans ρ η fun t =>
    (X.counted.pathEquiv.symm v).2 (t + S)
  let ζ (q : Q) := X.clockNumber (fun v => T v (k q) - h' q)
    (fun v => ∑ j ∈ K q, (T v j - c q 0 j) ^ 2 - r' q) (l 0).label t
  have h9 (q : Q) (g : X.toChange.datum.CriticalClass) (hg : X.label g ≠ (l 0).label) :
      ζ q (single g 1) = 0 := by
    simp [ζ, SliceDatum.LabelledDatum.clockNumber, hg]
  refine ⟨ζ, ⟨fun {g} hg hg0 => (h6 g hg hg0).trans (Finset.sum_congr rfl fun q _ =>
      congrArg (· * ζ q (single g 1)) (by split_ifs <;> rfl)),
    fun {g} hg q => h9 q g fun h8 => hg.ne (congrArg A h8), fun {g} hg q => h7 g hg q,
      fun q => (h8 q).1⟩, fun q => ⟨h9 q, (h8 q).2⟩⟩

/-- **The differential is a sum over curves**: one for each rigid solution. -/
theorem exists_forall_isFunctionalSum [Fintype Q] :
    ∃ (K₀ : Q → Finset κ) (r₀ : Q → ℝ), (∀ q, 0 < r₀ q) ∧ ∀ (K : Q → Finset κ) (r : Q → ℝ),
      (∀ q, K₀ q ⊆ K q ∧ r q ∈ Ioo 0 (r₀ q)) → ∃ V ∈ 𝓤 (κ → ℝ),
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y),
      (∀ t, P.frame t = P.frame 0) → ∃ C > 0, ∀ {s : ℝ} {Λ : Type*} {A : Λ → ℝ}
        {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {l : Fin 2 → GradedLabel A}
        {ρ : κ → Weight} {η : κ → Y → Fin 3 → ℝ} {h a ε R E₀ E v α v' : ℝ} {ξ₁ : Y → Fin 3 → ℝ},
      (P.datum s).HasShifts lab → (∀ i, ∃ x ∈ lab (l i), IsSmoothField x) →
      A (l 1).label < A (l 0).label → (l 0).degree = (l 1).degree + 1 → A (l 0).label ≤ a →
      (∃ l, a < A l) →
      (∀ j, ρ (δ j) = (ρ j).velocity ∧ η (δ j) = η j ∧ ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (η j)) →
      0 < h → ε ≤ 1 / 2 → 0 < R → 0 ≤ E₀ → 5 * (E₀ + (a + 5) / h + R + 20) + 2 ≤ E → α < v' →
      (P.datum s).IsCurveEnd lab l ρ η x c V h a ε E v v' ξ₁ →
      (∀ q, Nonempty ((P.datum s).CurveLine lab l ρ η x c V (K q) (r q) R E₀ h a ε E C v α v' ξ₁
        (k q) q)) →
      ∀ {p : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
        (hp : ∀ n, IsTame (P.datum s).isLocalFrameOn (P.datum s).field (p n)),
        (∀ n, IsAdmissiblePerturbation (P.datum s).isLocalFrameOn (P.datum s).field (p n)) →
        (P.datum s).TendsToForm p (exactForm (Y := Y) (P.isLocalFrameOn s) ξ₁) → ∀ᶠ n in atTop,
          ∀ X : (P.datum s).LabelledDatum lab a, X.toChange = (P.datum s).lowChange (hp n) α →
          ∀ t, X.label t = (l 1).label → X.degree t = 0 → (∀ g, X.label g = (l 1).label → g = t) →
            ∃ (ε : Q → ℤˣ) (ζ : Q → (X.toChange.datum.CriticalClass →₀ ℤ) →ₗ[ℤ] ℤ),
              IsFunctionalSum A X.label X.degree X.counted.differential (l 0).label t ε ζ := by
  obtain ⟨K₀, r₀, hr₀, h1⟩ := exists_forall_isFunctionalSum_of_isSeen hx hc hcx hci hcn hk
  refine ⟨K₀, r₀, hr₀, fun K r hK => (h1 K r hK).imp fun V hV => ⟨hV.1, fun {Y} _ _ _ _ _ _ P hP =>
    (hV.2 P hP).imp fun C hC => ⟨hC.1, ?_⟩⟩⟩
  intro s Λ A lab l ρ η h a ε R E₀ E v α v' ξ₁ hS hl hA hd ha ha' hη hh hε hR hE₀ hE hα hend hL p hp
    _ hpw
  exact ((hC.2 hS hl hA hd ha ha' hη hh hε hR hE₀ hE hα hend fun q => (hL q).some).2 hp hpw
    (Φ := fun _ _ _ _ _ => True) fun _ _ _ _ _ _ _ _ _ _ _ => .of_forall fun _ _ _ => trivial).mono
      fun n hn X hX t ht ht0 ht1 => (hn X hX t ht ht0 ht1).elim fun ζ hζ => ⟨_, ζ, hζ.1⟩

end DataPath

end FurtherProofs.MonopoleKnot
