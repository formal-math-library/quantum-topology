/-
Two framings of the same cores in an oriented three-manifold differ by a power of `-A³` in the
Kauffman bracket skein module.
-/
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.CoverTwist
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.BandFamilyOpens
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.Fibred.Basic

/-!
# Framings of the same cores in a three-manifold

Let `M` be an oriented three-manifold, Hausdorff, with or without boundary, compact or not.
Two families of bands of `M` with the same cores sweep out framed links which differ only in
their framings, and in the Kauffman bracket skein module of `M` the class of one is a power of
`-A³` times the class of the other (`Skein.exists_zpow_smul_mk_eq_of_core_eq`).  In particular
the submodule spanned by the class of a framed link depends only on the cores of its bands.

The proof changes one component at a time.  Around the core of the component a tube
`π : ℝ³ → M` is chosen in the complement of the other components
(`Skein.CoreTube.exists_isLatticeCover_tube`); it is a cover of its image with fibres the
cosets of `ℤ e₀`.  The two bands of the component, made thinner, lift to bands of `ℝ³` modulo
`ℤ e₀` with the same core (`Skein.CoreTube.exists_lift`), so in the skein module of the
complement of the other components their classes differ by a power of `-A³`
(`Skein.IsLatticeCover.exists_zpow_smul_mk_eq_of_core_eq`).  The homomorphism
`Skein.SkeinModule.unionRight`, which adds the other components, carries this to `M`.  For the
intermediate families, with the bands of the second family on some components and those of
the first on the others (`Skein.hybridBands`), to be families of bands, all bands are first
made thinner, which does not change the classes.

## Main definitions and results

* `Skein.CoreTube.lift`, `Skein.CoreTube.exists_lift`: thin bands along the core of a tube lift
  into the tube.
* `Skein.CoreTube.isLatticeCover_codRestrict`, `Skein.CoreTube.preserves_codRestrict`: a tube
  with values in an open subset is a tube of the open subset.
* `Skein.exists_zpow_smul_mk_eq_of_update`: changing the framing of one component multiplies
  the class by a power of `-A³`.
* `Skein.exists_zpow_smul_mk_eq_of_core_eq`: two families of bands with the same cores have
  classes differing by a power of `-A³`.
* `Skein.Fibred.coreSpan_eq_span_singleton`: the span of the classes of the framed links with
  given cores is spanned by the class of any one of them.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

namespace CoreTube

/-! ### Lifting a band into a tube -/

section Lift

variable {π : EuclideanSpace ℝ (Fin 3) → M} {o : Manifold.Orientation I M} {f : ℝ × ℝ → M}

/-- The parameters of a map `f` of the plane over which `f` lifts through the tube `π` to a
point whose first coordinate is within `1/4` of the first parameter. -/
def liftDomain (π : EuclideanSpace ℝ (Fin 3) → M) (f : ℝ × ℝ → M) : Set (ℝ × ℝ) :=
  {p | ∃ q : EuclideanSpace ℝ (Fin 3), π q = f p ∧ |q 0 - p.1| < 1 / 4}

/-- The lift of a map `f` of the plane through the tube `π`: over the lift domain, the point of
the fibre of `π` over `f p` whose first coordinate is within `1/4` of the first parameter. -/
def lift (π : EuclideanSpace ℝ (Fin 3) → M) (f : ℝ × ℝ → M) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  open Classical in if h : p ∈ liftDomain π f then h.choose else 0

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The lift is a lift. -/
theorem lift_spec {p : ℝ × ℝ} (h : p ∈ liftDomain π f) :
    π (lift π f p) = f p ∧ |lift π f p 0 - p.1| < 1 / 4 := by
  unfold lift
  rw [dif_pos h]
  exact h.choose_spec

omit [IsManifold I ∞ M] in
/-- The lift is the only point of the fibre whose first coordinate is within `1/4` of the first
parameter. -/
theorem lift_eq
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    {p : ℝ × ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hq : π q = f p) (hq0 : |q 0 - p.1| < 1 / 4) :
    lift π f p = q := by
  obtain ⟨h1, h2⟩ := lift_spec (π := π) (f := f) ⟨q, hq, hq0⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπ.2.2.2 _ _).1 (h1.trans hq.symm))
  have hk' : lift π f p = q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
    rw [hk]
    abel
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk'
  simp only [add_zsmul_single_apply, if_true] at h0
  have hk0 : k = 0 := by
    have h3 : |(k : ℝ)| < 1 := by
      rw [abs_lt] at h2 hq0 ⊢
      constructor <;> linarith
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [hk', hk0, zero_smul, add_zero]

/-- Near a parameter of the lift domain, the parameters lie in the lift domain and the lift is
the composition of the map with a local inverse of the tube. -/
theorem exists_lift_eventuallyEq
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {p : ℝ × ℝ} (hp : p ∈ liftDomain π f) :
    ∃ σ : M → EuclideanSpace ℝ (Fin 3), ContMDiffAt I (𝓡 3) ∞ σ (f p) ∧
      ∀ᶠ p' in 𝓝 p, p' ∈ liftDomain π f ∧ lift π f p' = σ (f p') := by
  obtain ⟨h1, h2⟩ := lift_spec hp
  have hloc := isLocalDiffeomorphAt_of_preserves hπ.1 ho (lift π f p)
  have hσ : ContMDiffAt I (𝓡 3) ∞ hloc.localInverse (π (lift π f p)) :=
    hloc.localInverse_contMDiffAt
  have hσq : hloc.localInverse (π (lift π f p)) = lift π f p :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hmem : π (lift π f p) ∈ hloc.localInverse.source := hloc.localInverse_mem_source
  rw [h1] at hσ hσq hmem
  refine ⟨hloc.localInverse, hσ, ?_⟩
  have hsrc : ∀ᶠ p' in 𝓝 p, f p' ∈ hloc.localInverse.source :=
    hf.continuous.continuousAt.preimage_mem_nhds (hloc.localInverse.open_source.mem_nhds hmem)
  have hcont : ContinuousAt (fun p' : ℝ × ℝ => hloc.localInverse (f p') 0 - p'.1) p :=
    ((EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt.comp
      (hσ.continuousAt.comp (f := f) hf.continuous.continuousAt)).sub continuous_fst.continuousAt
  have hnear : ∀ᶠ p' in 𝓝 p, |hloc.localInverse (f p') 0 - p'.1| < 1 / 4 :=
    hcont.abs.eventually_lt continuousAt_const (by
      change |hloc.localInverse (f p) 0 - p.1| < 1 / 4
      rw [hσq]
      exact h2)
  filter_upwards [hsrc, hnear] with p' hp1 hp2
  have hπ' : π (hloc.localInverse (f p')) = f p' := hloc.localInverse_right_inv hp1
  exact ⟨⟨_, hπ', hp2⟩, lift_eq hπ hπ' hp2⟩

/-- The lift domain is open. -/
theorem isOpen_liftDomain
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) : IsOpen (liftDomain π f) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨σ, -, hσ⟩ := exists_lift_eventuallyEq hπ ho hf hp
  exact hσ.mono fun p' h => h.1

/-- The lift is smooth on the lift domain. -/
theorem contDiffOn_lift
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) : ContDiffOn ℝ ∞ (lift π f) (liftDomain π f) := by
  intro p hp
  obtain ⟨σ, hσsm, hσ⟩ := exists_lift_eventuallyEq hπ ho hf hp
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (σ ∘ f) p := hσsm.comp p hf.contMDiffAt
  exact ((contMDiffAt_iff_contDiffAt.1 h1).congr_of_eventuallyEq
    (hσ.mono fun p' h => h.2)).contDiffWithinAt

omit [IsManifold I ∞ M] in
/-- The lift domain of a map of period `1` in the first variable is invariant under the integer
translations of the first variable, which translate the lift along the first axis. -/
theorem lift_add_int
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (hper : ∀ s t, f (s + 1, t) = f (s, t)) {s t : ℝ} (h : (s, t) ∈ liftDomain π f) (k : ℤ) :
    (s + k, t) ∈ liftDomain π f ∧
      lift π f (s + k, t) =
        lift π f (s, t) + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨h1, h2⟩ := lift_spec h
  have hπ' : π (lift π f (s, t) + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) =
      f (s + k, t) := by
    rw [apply_add_int_of_periodic hper, ← h1]
    exact (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by abel⟩)
  have h0 : |(lift π f (s, t) +
      k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 - (s + k)| < 1 / 4 := by
    rw [add_zsmul_single_apply, if_pos rfl,
      show lift π f (s, t) 0 + (k : ℝ) - (s + k) = lift π f (s, t) 0 - s by ring]
    exact h2
  exact ⟨⟨_, hπ', h0⟩, lift_eq hπ hπ' h0⟩

omit [IsManifold I ∞ M] in
/-- If the core of `f` is the image of the first axis, it lies in the lift domain and lifts to
the first axis. -/
theorem lift_axis
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (hcore : ∀ s, f (s, 0) = π !₂[s, 0, 0]) (s : ℝ) :
    (s, (0 : ℝ)) ∈ liftDomain π f ∧ lift π f (s, 0) = !₂[s, 0, 0] := by
  have h0 : |(!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 - s| < 1 / 4 := by simp
  exact ⟨⟨_, (hcore s).symm, h0⟩, lift_eq hπ (hcore s).symm h0⟩

/-- **Lifting thin bands into a tube.**  Let `π` be an orientation-preserving tube, with fibres
the cosets of the integer multiples of the first basis vector, and `f` a smooth map of the plane
of period `1` in the first variable whose core is the image of the first axis.  Then for every
small `w` the thinner map `(s, t) ↦ f (s, w * t)` lifts on the strip `|t| ≤ 1` to a smooth map
`F` into `ℝ³` which the translation of the first variable by `1` translates by the first basis
vector, and whose core is the first axis. -/
theorem exists_lift
    (hπ : IsLatticeCover I π (AddSubgroup.zmultiples
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))))
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hper : ∀ s t, f (s + 1, t) = f (s, t))
    (hcore : ∀ s, f (s, 0) = π !₂[s, 0, 0]) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, |w| ≤ ε → ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ F ∧
      (∀ s t, F (s + 1, t) = F (s, t) + EuclideanSpace.single 0 1) ∧
      (∀ s, F (s, 0) = !₂[s, 0, 0]) ∧ ∀ s t, |t| ≤ 1 → π (F (s, t)) = f (s, w * t) := by
  have hopen := isOpen_liftDomain hπ ho hf
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := isCompact_Icc.prod isCompact_singleton
  obtain ⟨d, hd, hsub⟩ := hK.exists_thickening_subset_open hopen (by
    rintro ⟨s, t⟩ ⟨-, ht⟩
    have ht' : t = 0 := ht
    rw [ht']
    exact (lift_axis hπ hcore s).1)
  have hstrip : ∀ s t : ℝ, |t| < d → (s, t) ∈ liftDomain π f := by
    intro s t ht
    have hmem : ((Int.fract s, t) : ℝ × ℝ) ∈
        Metric.thickening d (Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)) := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(Int.fract s, 0), ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero]
      exact ht
    have h := (lift_add_int hπ hper (hsub hmem) ⌊s⌋).1
    rwa [Int.fract_add_floor] at h
  obtain ⟨κ, hκ, hκid, hκlt⟩ := exists_contDiff_stripClamp (η := 1) one_pos
  refine ⟨d / 2, by positivity, fun w hw => ?_⟩
  have hin : ∀ s t : ℝ, (s, w * κ t) ∈ liftDomain π f := fun s t => by
    refine hstrip _ _ ?_
    rw [abs_mul]
    have h1 := hκlt t
    have h2 := abs_nonneg w
    have h3 := abs_nonneg (κ t)
    nlinarith
  have hκ0 : κ 0 = 0 := hκid 0 (by simp)
  refine ⟨fun p => lift π f (p.1, w * κ p.2), ?_, fun s t => ?_, fun s => ?_, fun s t ht => ?_⟩
  · exact (contDiffOn_lift hπ ho hf).comp_contDiff
      (contDiff_fst.prodMk (contDiff_const.mul (hκ.comp contDiff_snd))) fun p => hin p.1 p.2
  · have h := (lift_add_int hπ hper (hin s t) 1).2
    simp only [Int.cast_one, one_smul] at h
    exact h
  · simp only [hκ0, mul_zero]
    exact (lift_axis hπ hcore s).2
  · have h := hin s t
    rw [hκid t ht] at h
    change π (lift π f (s, w * κ t)) = f (s, w * t)
    rw [hκid t ht]
    exact (lift_spec h).1

end Lift

/-! ### Tubes in an open subset -/

section Opens

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I ∞ M] in
/-- A cover with values in an open subset is a cover of the open subset. -/
theorem isLatticeCover_codRestrict {π : V → M} {Γ : AddSubgroup V} (hπ : IsLatticeCover I π Γ)
    (U : TopologicalSpace.Opens M) (hU : ∀ x, π x ∈ U) :
    IsLatticeCover I (fun x => (⟨π x, hU x⟩ : U)) Γ := by
  have hsm : ContMDiff 𝓘(ℝ, V) I ∞ (fun x => (⟨π x, hU x⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U (fun x => (⟨π x, hU x⟩ : U))).1 hπ.1
  refine ⟨hsm, fun x => ?_, fun x => (isInteriorPoint_opens_iff _).2 (hπ.2.2.1 x), fun x y => ?_⟩
  · have h1 : MDifferentiableAt I I (Subtype.val : U → M) (⟨π x, hU x⟩ : U) :=
      (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
    have h2 : MDifferentiableAt 𝓘(ℝ, V) I (fun x => (⟨π x, hU x⟩ : U)) x :=
      hsm.mdifferentiableAt (by simp)
    have h3 : mfderiv 𝓘(ℝ, V) I π x =
        (mfderiv I I (Subtype.val : U → M) (⟨π x, hU x⟩ : U)).comp
          (mfderiv 𝓘(ℝ, V) I (fun x => (⟨π x, hU x⟩ : U)) x) :=
      mfderiv_comp x h1 h2
    have h4 := hπ.2.1 x
    rw [h3] at h4
    exact Function.Injective.of_comp h4
  · rw [← hπ.2.2.2 x y, Subtype.mk.injEq]

/-- An orientation-preserving map of `ℝ³` with values in an open subset preserves orientation
as a map into the open subset with the restricted orientation. -/
theorem preserves_codRestrict {π : EuclideanSpace ℝ (Fin 3) → M} {o : Manifold.Orientation I M}
    (hsm : ContMDiff (𝓡 3) I ∞ π) (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    (U : TopologicalSpace.Opens M) (hU : ∀ x, π x ∈ U) :
    (Manifold.Orientation.euclidean 3).Preserves (o.restrictOpens U)
      (fun x => (⟨π x, hU x⟩ : U)) := by
  intro x
  have hsm' : ContMDiff (𝓡 3) I ∞ (fun x => (⟨π x, hU x⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U (fun x => (⟨π x, hU x⟩ : U))).1 hsm
  exact Manifold.Orientation.PreservesAt.of_comp_left (g := (Subtype.val : U → M))
    (f := fun x => (⟨π x, hU x⟩ : U)) (o.restrictOpens_preserves U _) (ho x)
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    (hsm'.mdifferentiableAt (by simp))

end Opens

end CoreTube

/-! ### One component -/

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The set swept out by a family of bands is the union of one band and of the set swept out
by the others. -/
theorem bandSet_eq_union_succAbove {m : ℕ} (d : Fin (m + 1) → ℝ × ℝ → M) (a : Fin (m + 1)) :
    bandSet d = bandSet (fun _ : Fin 1 => d a) ∪ bandSet fun j => d (a.succAbove j) := by
  ext x
  simp only [bandSet, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove a i with rfl | ⟨j, rfl⟩
    · exact Or.inl ⟨0, s, t, ht, rfl⟩
    · exact Or.inr ⟨j, s, t, ht, rfl⟩
  · rintro (⟨_, s, t, ht, rfl⟩ | ⟨j, s, t, ht, rfl⟩)
    · exact ⟨a, s, t, ht, rfl⟩
    · exact ⟨_, s, t, ht, rfl⟩


/-- **Changing the framing of one component.**  Let `c` and `c'` be two families of bands of an
oriented three-manifold which differ in one component only, of which they have the same core.
Then in the Kauffman bracket skein module the class of the framed link swept out by `c'` is a
power of `-A³` times the class of the framed link swept out by `c`. -/
theorem exists_zpow_smul_mk_eq_of_update [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c c' : Fin n → ℝ × ℝ → M} (hc : IsBandFamily I c) (hc' : IsBandFamily I c') (a : Fin n)
    (hne : ∀ i, i ≠ a → c' i = c i) (hcore : ∀ s, c' a (s, 0) = c a (s, 0))
    {L L' : FramedLink I M} (hL : (L : Set M) = bandSet c) (hL' : (L' : Set M) = bandSet c') :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.pos; omega⟩
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- the other components and their complement
  have hrest : IsBandFamily I fun j => c (a.succAbove j) :=
    hc.reindex Fin.succAbove_right_injective
  set Lrest : FramedLink I M := ⟨bandSet fun j => c (a.succAbove j), m, _, hrest, rfl⟩ with hLrest
  set U : TopologicalSpace.Opens M := ⟨(Lrest : Set M)ᶜ, Lrest.isClosed_coe.isOpen_compl⟩ with hU
  have hcoreU : ∀ s, c a (s, 0) ∈ (U : Set M) := by
    rintro s ⟨j, s', t', ht', h⟩
    exact Fin.succAbove_ne a j (hc.2.2.2.1 _ _ s' t' s 0 ht' h0 h).1
  -- the tube along the core
  obtain ⟨π, hπ, ho, hπax, hπU⟩ := CoreTube.exists_isLatticeCover_tube o hE (hc.1 a) (hc.2.1 a)
    (fun s => hc.2.2.1 a s 0 h0) (fun s s' h => (hc.2.2.2.1 a a s 0 s' 0 h0 h0 h).2.2)
    (fun s => hc.2.2.2.2 a s 0 h0) U.isOpen hcoreU
  -- the lifts of the two thin bands
  obtain ⟨ε, hε, hlift⟩ := CoreTube.exists_lift hπ ho (hc.1 a) (hc.2.1 a)
    fun s => (hπax s).symm
  obtain ⟨ε', hε', hlift'⟩ := CoreTube.exists_lift hπ ho (hc'.1 a) (hc'.2.1 a)
    fun s => (hcore s).trans (hπax s).symm
  set w : ℝ := min (min ε ε') 1 with hwdef
  have hw : 0 < w := lt_min (lt_min hε hε') one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  obtain ⟨F, hF, hFper, hFax, hFπ⟩ := hlift w (by
    rw [abs_of_pos hw]
    exact (min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨F', hF', hF'per, hF'ax, hF'π⟩ := hlift' w (by
    rw [abs_of_pos hw]
    exact (min_le_left _ _).trans (min_le_right _ _))
  have hd : IsBandFamily I (thinBand w c) := hc.thinBand hw hw1
  have hd' : IsBandFamily I (thinBand w c') := hc'.thinBand hw hw1
  -- the lifts are bands modulo the period
  have hπe : ∀ q : EuclideanSpace ℝ (Fin 3), π (q + EuclideanSpace.single 0 1) = π q := fun q =>
    (hπ.2.2.2 _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by rw [one_smul]; abel⟩)
  have hb1 : IsBandFamily I fun (_ : Fin 1) (p : ℝ × ℝ) => π (F p) :=
    IsBandFamily.of_eqOn_strip
      (hd.reindex (σ := fun _ : Fin 1 => a) fun i j _ => Subsingleton.elim i j)
      (fun _ => hπ.1.comp hF.contMDiff) (fun _ s t => by rw [hFper, hπe])
      fun _ s t ht => by rw [hFπ s t ht, thinBand_apply]
  have hb1' : IsBandFamily I fun (_ : Fin 1) (p : ℝ × ℝ) => π (F' p) :=
    IsBandFamily.of_eqOn_strip
      (hd'.reindex (σ := fun _ : Fin 1 => a) fun i j _ => Subsingleton.elim i j)
      (fun _ => hπ.1.comp hF'.contMDiff) (fun _ s t => by rw [hF'per, hπe])
      fun _ s t ht => by rw [hF'π s t ht, thinBand_apply]
  have hBF := hπ.isBandFamilyMod_of_isBandFamily (b := fun _ : Fin 1 => F) (fun _ => hF) hb1
  have hBF' := hπ.isBandFamilyMod_of_isBandFamily (b := fun _ : Fin 1 => F') (fun _ => hF') hb1'
  -- the tube in the complement of the other components
  have hπU' : ∀ q, π q ∈ U := fun q => hπU (mem_range_self q)
  have hπUc := CoreTube.isLatticeCover_codRestrict hπ U hπU'
  have hoU := CoreTube.preserves_codRestrict hπ.1 ho U hπU'
  obtain ⟨k, hk⟩ := hπUc.exists_zpow_smul_mk_eq_of_core_eq hoU R A hBF hBF'
    fun _ s => by rw [hF'ax, hFax]
  refine ⟨k, ?_⟩
  -- the thin links
  have hrestd : IsBandFamily I fun j => thinBand w c (a.succAbove j) :=
    hd.reindex Fin.succAbove_right_injective
  set Lrestd : FramedLink I M := ⟨bandSet fun j => thinBand w c (a.succAbove j), m, _, hrestd, rfl⟩
    with hLrestd
  set Ld : FramedLink I M := ⟨bandSet (thinBand w c), m + 1, _, hd, rfl⟩ with hLd
  set Ld' : FramedLink I M := ⟨bandSet (thinBand w c'), m + 1, _, hd', rfl⟩ with hLd'
  have hdisj : Disjoint (range (Subtype.val : U → M)) (Lrestd : Set M) := by
    rw [Subtype.range_coe_subtype]
    refine disjoint_left.2 fun x hxU hx => hxU ?_
    obtain ⟨j, s, t, ht, rfl⟩ := hx
    refine ⟨j, s, w * t, ?_, (thinBand_apply w c _ s t).symm⟩
    rw [abs_mul, abs_of_pos hw]
    exact (mul_le_of_le_one_right hw.le ht).trans hw1
  have hsub := contMDiff_subtype_val (n := ∞) (I := I) (U := U)
  have hK : (Ld : Set M) = Subtype.val '' (hπUc.link hBF : Set U) ∪ (Lrestd : Set M) := by
    change bandSet (thinBand w c) = _
    rw [bandSet_eq_union_succAbove (thinBand w c) a, hπUc.coe_link hBF, image_image,
      ← bandSet_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hFπ s t ht).trans (thinBand_apply w c a s t).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, ((hFπ s t ht).trans (thinBand_apply w c a s t).symm).symm⟩
  have hK' : (Ld' : Set M) = Subtype.val '' (hπUc.link hBF' : Set U) ∪ (Lrestd : Set M) := by
    change bandSet (thinBand w c') = _
    rw [bandSet_eq_union_succAbove (thinBand w c') a, hπUc.coe_link hBF', image_image,
      ← bandSet_comp]
    have hrest' : (fun j => thinBand w c' (a.succAbove j)) =
        fun j => thinBand w c (a.succAbove j) := by
      funext j p
      simp only [thinBand, hne _ (Fin.succAbove_ne a j)]
    rw [hrest']
    congr 1
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, (hF'π s t ht).trans (thinBand_apply w c' a s t).symm⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨i, s, t, ht, ((hF'π s t ht).trans (thinBand_apply w c' a s t).symm).symm⟩
  have e1 := SkeinModule.unionRight_mk_of_coe_eq (R := R) (A := A) hsub Subtype.val_injective
    (o.restrictOpens_preserves U) hdisj hK
  have e2 := SkeinModule.unionRight_mk_of_coe_eq (R := R) (A := A) hsub Subtype.val_injective
    (o.restrictOpens_preserves U) hdisj hK'
  rw [SkeinModule.mk_eq_of_isotopic o R A (FramedLink.bandIsotopic_thinBand hc' hw hw1 hL' rfl :
      L'.BandIsotopic Ld').isotopic,
    SkeinModule.mk_eq_of_isotopic o R A (FramedLink.bandIsotopic_thinBand hc hw hw1 hL rfl :
      L.BandIsotopic Ld).isotopic, ← e1, ← e2, hk, map_smul]

/-! ### All components -/

/-- The hybrid of two families of bands: the bands of the second family on the components of
`S`, those of the first on the others. -/
def hybridBands {n : ℕ} (b b' : Fin n → ℝ × ℝ → M) (S : Finset (Fin n)) (i : Fin n) : ℝ × ℝ → M :=
  if i ∈ S then b' i else b i

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The hybrid on no component is the first family. -/
theorem hybridBands_empty {n : ℕ} (b b' : Fin n → ℝ × ℝ → M) : hybridBands b b' ∅ = b := by
  funext i
  simp [hybridBands]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The hybrid on all components is the second family. -/
theorem hybridBands_univ {n : ℕ} (b b' : Fin n → ℝ × ℝ → M) :
    hybridBands b b' Finset.univ = b' := by
  funext i
  simp [hybridBands]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Adding a component to `S` changes the hybrid on this component only. -/
theorem hybridBands_insert_of_ne {n : ℕ} (b b' : Fin n → ℝ × ℝ → M) (S : Finset (Fin n))
    {a i : Fin n} (hi : i ≠ a) : hybridBands b b' (insert a S) i = hybridBands b b' S i := by
  simp [hybridBands, hi]

omit [IsManifold I ∞ M] in
/-- A hybrid of two families of bands with the same cores is a family of germs of bands. -/
theorem isBandGerm_hybridBands {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) (S : Finset (Fin n)) :
    IsBandGerm I (hybridBands b b' S) := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hax : ∀ i s, hybridBands b b' S i (s, 0) = b i (s, 0) := fun i s => by
    unfold hybridBands
    split_ifs
    · exact hcore i s
    · rfl
  have hcase : ∀ i, hybridBands b b' S i = b' i ∨ hybridBands b b' S i = b i := fun i => by
    unfold hybridBands
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
  · rcases hcase i with h | h <;> rw [h]
    · exact hb'.1 i
    · exact hb.1 i
  · rcases hcase i with h | h <;> rw [h]
    · exact hb'.2.1 i s t
    · exact hb.2.1 i s t
  · rcases hcase i with h | h <;> rw [h]
    · exact hb'.2.2.1 i s 0 h0
    · exact hb.2.2.1 i s 0 h0
  · rw [hax, hax] at h
    obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 h0 h0 h
    exact ⟨hij, hk⟩
  · rw [hax]
    exact hb.2.2.2.2 i s 0 h0

/-- **Two framings of the same cores.**  Let `M` be an oriented three-manifold and `b`, `b'`
two families of bands of `M` with the same cores.  Then in the Kauffman bracket skein module of
`M` the class of the framed link swept out by `b'` is a power of `-A³` times the class of the
framed link swept out by `b`. -/
theorem exists_zpow_smul_mk_eq_of_core_eq [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) {L L' : FramedLink I M}
    (hL : (L : Set M) = bandSet b) (hL' : (L' : Set M) = bandSet b') :
    ∃ k : ℤ, SkeinModule.mk o R A L' =
      (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
  -- a width for which all the hybrids are families of bands
  have hex : ∀ S : Finset (Fin n), ∃ ε : ℝ, 0 < ε ∧ ∀ w : ℝ, 0 < w → w ≤ ε →
      IsBandFamily I (thinBand w (hybridBands b b' S)) := by
    intro S
    have hg := isBandGerm_hybridBands hb hb' hcore S
    obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily_thinBand
      (Φ := fun _ => hybridBands b b' S) (fun i => (hg.1 i).comp contDiff_snd.contMDiff)
      (fun _ _ => hg)
    exact ⟨ε, hε, fun w hw hwε => h 0 ⟨le_rfl, zero_le_one⟩ w hw hwε⟩
  choose ε hε hband using hex
  set w : ℝ := min (Finset.univ.inf' Finset.univ_nonempty ε) 1 with hw
  have hw0 : 0 < w := lt_min ((Finset.lt_inf'_iff _).2 fun S _ => hε S) one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  have hH : ∀ S, IsBandFamily I (thinBand w (hybridBands b b' S)) := fun S =>
    hband S w hw0 ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ S)))
  -- one component at a time
  have key : ∀ S : Finset (Fin n), ∀ K : FramedLink I M,
      (K : Set M) = bandSet (thinBand w (hybridBands b b' S)) →
      ∃ k : ℤ, SkeinModule.mk o R A K =
        (((-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro K hK
      refine ⟨0, ?_⟩
      rw [zpow_zero, Units.val_one, one_smul]
      rw [hybridBands_empty] at hK
      exact (SkeinModule.mk_eq_of_isotopic o R A
        (FramedLink.bandIsotopic_thinBand hb hw0 hw1 hL hK).isotopic).symm
    | insert a S ha ih =>
      intro K hK
      obtain ⟨k₁, hk₁⟩ := ih ⟨_, n, _, hH S, rfl⟩ rfl
      obtain ⟨k₂, hk₂⟩ := exists_zpow_smul_mk_eq_of_update o hE R A (hH S) (hH (insert a S)) a
        (fun i hi => by
          funext p
          simp only [thinBand, hybridBands_insert_of_ne b b' S hi])
        (fun s => by
          rw [thinBand_apply, thinBand_apply, mul_zero]
          simp [hybridBands, ha, hcore])
        (L := ⟨_, n, _, hH S, rfl⟩) rfl hK
      exact ⟨k₂ + k₁, by rw [hk₂, hk₁, smul_smul, zpow_add, Units.val_mul]⟩
  obtain ⟨k, hk⟩ := key Finset.univ ⟨_, n, _, hH Finset.univ, rfl⟩ rfl
  refine ⟨k, ?_⟩
  rw [← hk]
  exact SkeinModule.mk_eq_of_isotopic o R A
    (FramedLink.bandIsotopic_thinBand hb' hw0 hw1 hL'
      (congrArg (fun c => bandSet (thinBand w c)) (hybridBands_univ b b'))).isotopic

end Skein

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The framed links with given cores span a cyclic submodule.**  In the Kauffman bracket
skein module of an oriented three-manifold, the span of the classes of the framed links with
cores `c` is spanned by the class of any one framed link with these cores. -/
theorem coreSpan_eq_span_singleton [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ}
    {c : Fin n → ℝ → M} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hbc : ∀ i s, b i (s, 0) = c i s) {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    coreSpan o R A c = Submodule.span R {SkeinModule.mk o R A L} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro x ⟨b', L', hb', hL', hb'c, rfl⟩
    obtain ⟨k, hk⟩ := exists_zpow_smul_mk_eq_of_core_eq o hE R A hb hb'
      (fun i s => (hb'c i s).trans (hbc i s).symm) hL hL'
    rw [SetLike.mem_coe, hk]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rintro x rfl
    exact Submodule.subset_span ⟨b, L, hb, hL, hbc, rfl⟩

end Skein.Fibred
