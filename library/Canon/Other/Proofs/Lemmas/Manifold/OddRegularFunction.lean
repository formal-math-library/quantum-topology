import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Morse.Existence
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Odd functions with regular zeros

For a free smooth involution of a compact manifold, an odd smooth function without zeros on the
boundary can be changed away from the boundary to an odd one whose zeros are regular: near a
point moved off itself an odd bump adds a small constant, and by the theorem of Morse and Sard
almost every constant makes the zeros there regular.

## Main results

* `exists_odd_regularZeros_eq_near_boundary`.
-/

open Set Function Filter MeasureTheory
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The zeros of `g` in `D` are regular. -/
def HasRegularZerosOn (I : ModelWithCorners ℝ E H) (g : M → ℝ) (D : Set M) : Prop :=
  ∀ y ∈ D, g y = 0 → ¬IsCriticalPoint I g y

omit [FiniteDimensional ℝ E] in
/-- A smooth family keeps regular zeros on a compact set of interior points. -/
theorem eventually_hasRegularZerosOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → M → ℝ} (hF : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {D : Set M}
    (hD : IsCompact D) (hDI : D ⊆ I.interior M) {p : P} (h : HasRegularZerosOn I (F p) D) :
    ∀ᶠ q in 𝓝 p, HasRegularZerosOn I (F q) D :=
  hD.eventually_forall_of_forall_eventually fun x hx ↦ by
    by_cases h0 : F p x = 0
    · exact (eventually_not_isCriticalPoint hF (hDI hx) (h x hx h0)).mono fun z hz _ ↦ hz
    · exact (hF.continuous.continuousAt.eventually
        (isOpen_ne.mem_nhds (show uncurry F (p, x) ≠ 0 from h0))).mono
        fun z hz hz' ↦ absurd hz' hz

/-- Near an interior point, inside the domain of a chart, almost every constant is not the value
of a smooth function at a critical point. -/
theorem frequently_regular_add_const {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) (x : M)
    {K : Set M} (hK : K ⊆ (chartAt H x).source ∩ I.interior M) :
    ∃ᶠ c in 𝓝 (0 : ℝ), ∀ y ∈ K, g y + c = 0 → ¬IsCriticalPoint I g y := by
  set c := extChartAt I x
  set U : Set E := interior c.target
  have hG : ContDiffOn ℝ ∞ (g ∘ c.symm) U :=
    (contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))).mono
      interior_subset
  have hnull := volume_image_critical_eq_zero isOpen_interior hG
  refine frequently_iff.2 fun {V} hV ↦ ?_
  obtain ⟨O, hOV, hO, h0⟩ := _root_.mem_nhds_iff.1 hV
  set S := (g ∘ c.symm) '' {p ∈ U | fderiv ℝ (g ∘ c.symm) p = 0}
  have hnot : ¬Neg.neg '' O ⊆ S := fun h ↦
    (((Homeomorph.neg ℝ).isOpenMap O hO).measure_pos volume ⟨_, mem_image_of_mem _ h0⟩).ne'
      (measure_mono_null h hnull)
  obtain ⟨_, ⟨t, ht, rfl⟩, htS⟩ := not_subset.1 hnot
  refine ⟨t, hOV ht, fun y hy hy0 hcrit ↦ htS ?_⟩
  obtain ⟨hys, hyi⟩ := hK hy
  have hyc : y ∈ c.source := by rwa [extChartAt_source]
  refine ⟨c y, ⟨?_, ?_⟩, ?_⟩
  · exact (ModelWithCorners.mem_interior_range_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H y) (chart_mem_atlas H x) (mem_chart_source H y) hys).1
        ((I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H y)
          (mem_chart_source H y)).1 hyi)
  · exact (isCriticalPoint_iff_fderiv_extend_eq_zero
      (IsManifold.subset_maximalAtlas (chart_mem_atlas H x)) hys hyi
      (hg.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).1 hcrit
  · rw [Function.comp_apply, c.left_inv hyc]
    linarith

variable [T2Space M] [CompactSpace M] (τ : M ≃ₘ^∞⟮I, I⟯ M)

/-- Around an interior point moved off itself there is an odd function, equal to one near a
compact neighbourhood and supported in a compact set of interior points. -/
theorem exists_odd_bump (hinv : ∀ x, τ (τ x) = x) {x : M} (hx : I.IsInteriorPoint x)
    (hfree : τ x ≠ x) :
    ∃ (K L : Set M) (h : M → ℝ), IsCompact K ∧ IsCompact L ∧ K ∈ 𝓝 x ∧
      K ⊆ (chartAt H x).source ∩ I.interior M ∧ L ⊆ I.interior M ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ y, h (τ y) = -h y) ∧ (∀ y ∉ L, h y = 0) ∧ ∀ y ∈ K, h =ᶠ[𝓝 y] fun _ ↦ 1 := by
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hfree.symm
  have hW : U ∩ τ ⁻¹' V ∩ I.interior M ∈ 𝓝 x :=
    ((hU.inter (hV.preimage τ.continuous)).inter (I.isOpen_interior (n := ∞) (by simp))).mem_nhds
      ⟨⟨hxU, hxV⟩, hx⟩
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 hW
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 b.eventuallyEq_one
  have hOs : O ⊆ tsupport b := fun y hy ↦ subset_tsupport _ (by simp [hO y hy])
  obtain ⟨K, hK, hxK, hKO⟩ := exists_compact_subset hOo hxO
  refine ⟨K, tsupport b ∪ τ ⁻¹' tsupport b, fun y ↦ b y - b (τ y), hK,
    b.hasCompactSupport.union (((isClosed_tsupport _).preimage τ.continuous).isCompact),
    mem_interior_iff_mem_nhds.1 hxK, fun y hy ↦ ⟨b.tsupport_subset_chartAt_source (hOs (hKO hy)),
      (hb (hOs (hKO hy))).2⟩, ?_, fun y ↦ b.contMDiffAt.sub
        (b.contMDiffAt.comp y τ.contMDiff.contMDiffAt),
    fun y ↦ by simp [hinv], ?_, fun y hy ↦ ?_⟩
  · rintro y (hy | hy)
    · exact (hb hy).2
    · refine ((I.isInteriorPoint_or_isBoundaryPoint y).resolve_right fun hy' ↦ ?_)
      exact (I.disjoint_interior_boundary (M := M)).le_bot
        ⟨(hb hy).2, ((τ.isLocalDiffeomorph y).isBoundaryPoint_iff (by simp)).1 hy'⟩
  · intro y hy
    show b y - b (τ y) = 0
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (Or.inl h),
      image_eq_zero_of_notMem_tsupport fun h ↦ hy (Or.inr h), sub_zero]
  · filter_upwards [hOo.mem_nhds (hKO hy)] with z hz
    have hτz : τ z ∉ tsupport b := fun h ↦
      disjoint_left.1 hUV (hb h).1.1 (hb (hOs hz)).1.2
    simp [hO z hz, image_eq_zero_of_notMem_tsupport hτz]

/-- An odd smooth function for a free involution, without zeros on the boundary, can be changed
away from the boundary to an odd one whose zeros are regular interior points. -/
theorem exists_odd_regularZeros_eq_near_boundary (hinv : ∀ x, τ (τ x) = x)
    (hfree : ∀ x, τ x ≠ x) {g₀ : M → ℝ} (hg₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ g₀)
    (hodd : ∀ x, g₀ (τ x) = -g₀ x) (hb : ∀ x ∈ I.boundary M, g₀ x ≠ 0) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, g (τ x) = -g x) ∧
      (∀ x, g x = 0 → I.IsInteriorPoint x ∧ ¬IsCriticalPoint I g x) ∧
      ∀ x ∈ I.boundary M, g =ᶠ[𝓝 x] g₀ := by
  classical
  have hint : g₀ ⁻¹' {0} ⊆ I.interior M := fun x hx ↦ by
    rw [← I.compl_boundary]
    exact fun h ↦ hb x h hx
  choose! K L h hK hL hxK hKI hLI hh hhodd hh0 hh1 using
    fun x (hx : x ∈ I.interior M) ↦ exists_odd_bump τ hinv hx (hfree x)
  obtain ⟨t, ht, htZ⟩ := (isClosed_singleton.preimage hg₀.continuous).isCompact.elim_nhds_subcover
    (fun x ↦ interior (K x)) fun x hx ↦ interior_mem_nhds.2 (hxK x (hint hx))
  set Lall : Set M := ⋃ x ∈ t, L x
  have hLall : IsCompact Lall :=
    t.finite_toSet.isCompact_biUnion fun x hx ↦ hL x (hint (ht x hx))
  have hLallI : Lall ⊆ I.interior M := iUnion₂_subset fun x hx ↦ hLI x (hint (ht x hx))
  set Z : Set M := (⋃ x ∈ t, interior (K x))ᶜ
  have hZ : IsCompact Z := (isOpen_biUnion fun _ _ ↦ isOpen_interior).isClosed_compl.isCompact
  have main : ∀ s ⊆ t, ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x, g (τ x) = -g x) ∧
      (∀ y ∉ Lall, g y = g₀ y) ∧ (∀ y ∈ Z, g y ≠ 0) ∧ HasRegularZerosOn I g (⋃ x ∈ s, K x) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨g₀, hg₀, hodd, fun _ _ ↦ rfl, fun y hy h0 ↦ hy (htZ h0), by
        simp [HasRegularZerosOn]⟩
    | insert a s ha ih =>
      intro hst
      obtain ⟨g, hg, hgodd, hout, hgZ, hreg⟩ := ih ((Finset.subset_insert a s).trans hst)
      have hat : a ∈ t := hst (Finset.mem_insert_self a s)
      have hai := hint (ht a hat)
      have hsI : ∀ x ∈ s, x ∈ I.interior M := fun x hx ↦
        hint (ht x (hst (Finset.mem_insert_of_mem hx)))
      set F : ℝ → M → ℝ := fun c y ↦ g y + c * h a y
      have hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (uncurry F) :=
        (hg.comp contMDiff_snd).add (contMDiff_fst.smul ((hh a hai).comp contMDiff_snd))
      have hF0 : F 0 = g := funext fun y ↦ by simp [F]
      have hne : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ y ∈ Z, F c y ≠ 0 :=
        hZ.eventually_forall_of_forall_eventually fun y hy ↦
          hF.continuous.continuousAt.eventually
            (isOpen_ne.mem_nhds (show uncurry F (0, y) ≠ 0 from
              (congrFun hF0 y).trans_ne (hgZ y hy)))
      have hold := eventually_hasRegularZerosOn hF
        (s.finite_toSet.isCompact_biUnion fun x hx ↦ hK x (hsI x hx))
        (iUnion₂_subset fun x hx ↦ (hKI x (hsI x hx)).trans inter_subset_right)
        (hF0.symm ▸ hreg : HasRegularZerosOn I (F 0) _)
      obtain ⟨c, hca, hcs, hcZ⟩ :=
        ((frequently_regular_add_const hg a (hKI a hai)).and_eventually (hold.and hne)).exists
      refine ⟨F c, contMDiff_member hF c, fun y ↦ ?_, fun y hy ↦ ?_, hcZ, fun y hy ↦ ?_⟩
      · simp only [F, hgodd, hhodd a hai]
        ring
      · simp only [F]
        rw [hh0 a hai y fun h' ↦ hy (mem_biUnion hat h'), mul_zero, add_zero, hout y hy]
      · simp only [Finset.set_biUnion_insert] at hy
        rcases hy with hy | hy
        swap
        · exact hcs y hy
        intro hy0 hcrit
        have hev : F c =ᶠ[𝓝 y] fun z ↦ g z + c :=
          (hh1 a hai y hy).mono fun z hz ↦ by simp [F, hz]
        refine hca y hy (hev.eq_of_nhds ▸ hy0) ⟨hg.mdifferentiableAt (by simp), ?_⟩
        have h2 := hcrit.2
        rw [hev.mfderiv_eq] at h2
        refine Eq.trans ?_ h2
        exact ((((hg.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ, ℝ) g y)).hasMFDerivAt.add
          (hasMFDerivAt_const c y)).mfderiv.trans (add_zero _)).symm
  obtain ⟨g, hg, hgodd, hout, hgZ, hreg⟩ := main t subset_rfl
  refine ⟨g, hg, hgodd, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (not_not.1 fun hxZ ↦ hgZ x hxZ hx)
    exact ⟨(hKI a (hint (ht a ha)) (interior_subset hxa)).2,
      hreg x (mem_biUnion ha (interior_subset hxa)) hx⟩
  · exact Filter.eventually_of_mem (hLall.isClosed.isOpen_compl.mem_nhds fun h' ↦
      (I.disjoint_interior_boundary (M := M)).le_bot ⟨hLallI h', hx⟩) hout

end Canon
