/-
Paths near one without low discs for the hat flavour have none either.
-/
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantMember
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.AreaBound
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.LimitMultiplicity
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.MissedPoints
import Canon.Lemmas.RefinedNotions.SignedNaturality.SmallChanges.Proofs.LimitChain
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.HatLimits
import Canon.StatementNotions.SignedPerturbation

/-!
# Low discs of nearby paths

Let paths of almost complex structures on a symmetric product tend to a path of the data of a
diagram with one basepoint, and let them be the complex structures of nearby surfaces on one
neighbourhood of the diagonal.  Discs of bounded multiplicity leave a chain of discs of the limit
path, and those that avoid the basepoint leave discs that avoid it.  So if the limit path has no low
discs for the hat flavour, then eventually the other paths have none.

## Main definitions

* `RefinedNotions.SignedNaturality.IsNearbyOn V Φ τ J a₀ J₀ l`: the paths `J i` tend to `J₀`.

## Main results

* `RefinedNotions.SignedNaturality.hasNoLowDiscs_hat_iff`: low discs for the hat flavour.
* `RefinedNotions.SignedNaturality.IsNearbyOn.isClassMultiplicity_zero_of_tendsto`: limits of discs
  without multiplicity at the basepoint have none there.
* `RefinedNotions.SignedNaturality.IsNearbyOn.eventually_hasNoLowDiscs`: the nearby paths.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration SymmetricProductSpace
open FarFloer.Sutured (isNearlySymmetricPathFor_mono)
open FurtherProofs.ContactClass StatementNotions

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- For the hat flavour strips can break into discs in hat pieces. -/
theorem hasNoLowDiscs_hat_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    {G : Set (SymmetricProductSpace S d)}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} :
    HasNoLowDiscs .hat a b z G J ↔ ∀ x ∈ G, ∀ y ∈ G, ∀ (φ : WhitneyClass (torus a) (torus b) x y),
      ∀ μ ≤ (0 : ℤ), IsMaslovIndex a b φ μ → IsHatPiece a b z G φ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ, ∀ p, u p = x := by
  refine forall₂_congr fun x hx => forall₂_congr fun y hy => forall_congr' fun φ =>
    forall₂_congr fun μ hμ => forall_congr' fun hφ => imp_congr_left ?_
  constructor
  · rintro ⟨x', hx', y', hy', ψ, hψ, ⟨i, hi, j, hj, hz⟩, hle⟩
    obtain rfl : i = 0 := hi
    obtain rfl : j = 0 := hj
    exact ⟨x', hx', y', hy', ψ, hψ, hz, hle⟩
  · rintro ⟨x', hx', y', hy', ψ, hψ, hz, hle⟩
    exact ⟨x', hx', y', hy', ψ, hψ, ⟨0, rfl, 0, rfl, hz⟩, hle⟩

variable {D : PointedDiagram} (V : Set (SymmetricProductSpace D.Surface D.d)) {E : Type*}
  [NormedAddCommGroup E] {R : E → Type*} [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)]
  [∀ a, RiemannSurface (R a)] [∀ a, Nonempty (R a)]
  (Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d) {ι : Type*} (τ : ι → E)
  (J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (a₀ : E)
  (J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (l : Filter ι)

/-- Along `l` the parameters `τ i` tend to `a₀` and the paths `J i` of almost complex structures
tend to `J₀`.  On the neighbourhood `V` of the diagonal they are the complex structures of the
surfaces `R (τ i)`, pulled back by `Φ (τ i)`.  Their discs are smooth up to the boundary, have
exponential ends and have domains without negative coefficient. -/
structure IsNearbyOn : Prop where
  tendsto_param : Tendsto τ l (𝓝 a₀)
  tendsto_path : Tendsto J l (𝓝 J₀)
  isAlmostComplexPath : ∀ᶠ i in l, IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) (J i)
  eq_pullback : ∀ᶠ i in l, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, J i s x =
    pullbackPath (Φ (τ i)) (complexStructurePath (SymmetricProductSpace (R (τ i)) D.d)) s x
  disc : ∀ᶠ i in l, ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
      (IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
        HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u x.1 y.1) ∧
      ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p

namespace IsNearbyOn

variable {V Φ τ J a₀ J₀ l} (H : IsNearbyOn V Φ τ J a₀ J₀ l) [NormedSpace ℝ E] {A : AnalyticData D}
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)}
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ V) (hV : IsOpen V)
  (hdiag : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V)
  (hVA : V ⊆ A.nearDiagonal) (hJ₀ : A.IsPath J₀)

include H hF hWV hV hdiag hVA hJ₀

/-- **The energies are bounded by the multiplicities**, with one constant. -/
theorem exists_eventually_energy_le
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, ∀ M : ℕ,
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n → n ≤ (M : ℤ)) →
      energy G (ball 0 1) (diskExtension u) ≤ C * M := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨-, ⟨-, -, -, -, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := SignedNaturality.exists_eventually_energy_le G hF
    (isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
      (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)) hV hdiag (hT.mono_left hVA) hg
    hWV (isNearlySymmetricPathFor_mono hdiag hVA hJ₀) H.tendsto_param H.tendsto_path
    H.isAlmostComplexPath H.eq_pullback
  refine ⟨C, ?_⟩
  filter_upwards [hC, H.disc] with i hi hsm x y φ u hu M hM
  obtain ⟨⟨hsmu, hexp⟩, -⟩ := hsm x y φ u hu
  refine hi x.1 y.1 φ u hu (EN.energy_ball_ne_top hsmu hexp) M fun q hq => hM q ?_
  rwa [iUnion_union_distrib] at hq

/-- **No multiplicity in the limit.**  If discs without multiplicity at the basepoint converge to a
disc of the limit path off finitely many points, it has no multiplicity there, either. -/
theorem isClassMultiplicity_zero_of_tendsto {i : ℕ → ι} (hi : Tendsto i atTop l)
    {x y : ℕ → D.Generator} {φ : ∀ n, Cls D.lower D.upper (x n) (y n)}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x n).1 (y n).1 (φ n)) {M : ℕ}
    (hM : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ r,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) r → r ≤ (M : ℤ)) {m : Fin D.k}
    (hz : ∀ n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) (φ n) 0)
    {F : Type*} [PseudoMetricSpace F] {e : SymmetricProductSpace D.Surface D.d → F}
    (he : Topology.IsInducing e) {c : ℕ → ℝ} {b : Set (ℝ × ℝ)} (hb : b.Finite)
    {p q : D.Generator} {ψ : Cls D.lower D.upper p q}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) p.1 q.1 ψ)
    (hlim : TendstoLocallyUniformlyOn (fun n z => e (stripForm (u n) (z.1, z.2 + c n)))
      (fun z => e (stripForm v z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ b)) :
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) ψ 0 := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨-, ⟨-, -, hAo, -, hBV, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := H.exists_eventually_energy_le hF hWV hV hdiag hVA hJ₀ G
  -- a closed neighbourhood of the basepoint
  set O : Set D.Surface := (⋃ i, (range ∘ D.lower) i ∪ (range ∘ D.upper) i)ᶜ with hO
  have hOo : IsOpen O := (isClosed_iUnion_of_finite fun i =>
    (D.isClosed_circles i).1.union (D.isClosed_circles i).2).isOpen_compl
  have hwO : D.w m ∈ O := by
    simp only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or]
    exact fun j => D.w_notMem_circle m j
  obtain ⟨K, hK, hKc, hKsub⟩ := exists_mem_nhds_isClosed_subset
    (((hOo.connectedComponentIn (x := D.w m)).inter (isOpen_setOf_divisor_subset hAo)).mem_nhds
      ⟨mem_connectedComponentIn hwO, fun t ⟨j, hj⟩ => hBV ⟨t, ⟨j, hj ▸ A.w_mem m⟩, rfl⟩⟩)
  refine isClassMultiplicity_zero_of_missed hJ₀ hv he hb (i := m)
    (f := fun n z => comparisonMap h Φ (τ (i n)) (stripForm (u n) (z.1, z.2 + c n))) (fun n => ?_)
    ?_ isOpen_interior (mem_interior_iff_mem_nhds.2 hK) fun O' hO'K hO'o hne => ?_
  · exact ((SymFamily.symmetricMap (h (τ (i n))).symm).continuous.comp
      (Φ (τ (i n))).continuous).comp_continuousOn ((StripDisc.continuousOn_stripForm (u n)).comp
        (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1, z.2 + c n)).continuousOn
          fun z hz => ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩)
  · have hunif := Metric.tendstoUniformly_iff.1
      (hF.tendstoUniformly_comparisonMap he.continuous (H.tendsto_param.comp hi))
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hlim ⊢
    intro ε hε z hz
    obtain ⟨t, ht, hev⟩ := hlim (ε / 2) (half_pos hε) z hz
    refine ⟨t, ht, ?_⟩
    filter_upwards [hev, hunif (ε / 2) (half_pos hε)] with n hn hn' w hw
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add (hn w hw)
      (hn' (stripForm (u n) (w.1, w.2 + c n)))).trans_eq (add_halves ε))
  · have hev := eventually_exists_notMem_points G hF
      (isChartNull_iUnion fun k => (isChartNull_range
        (D.lower_isSmoothEmbedding k).contMDiff).union
          (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)) hV hdiag (hT.mono_left hVA)
      hg hWV (isNearlySymmetricPathFor_mono hdiag hVA hJ₀) H.tendsto_param H.tendsto_path
      H.isAlmostComplexPath H.eq_pullback hKc
      (fun s hs t ht => hJ₀.2.1 s hs _ (by
        obtain ⟨k, hk⟩ := ht
        exact (hKsub hk).2 t ⟨k, rfl⟩)) hO'o hne (hO'K.trans interior_subset) (C * M)
    refine ((hi.eventually (hC.and hev)).mono fun n ⟨hn, hn'⟩ => ?_).frequently
    have hE : energy G (ball 0 1) (diskExtension (u n)) ≤ ((C * M : ℝ≥0) : ℝ≥0∞) := by
      exact_mod_cast hn _ _ (φ n) (u n) (hu n) M (hM n)
    obtain ⟨r, hr, hrn⟩ := hn' _ _ (φ n) (u n) (hu n) hE fun r hr k hk => by
      have hr' := (hKsub (interior_subset (hO'K hr.1))).1
      have hoff := connectedComponentIn_subset _ _ hr'
      simp only [hO, mem_compl_iff, mem_iUnion, mem_union, not_exists, not_or] at hoff
      exact (DiagramClasses.hasClassMultiplicity_unique (fun j => (hoff j).1) (fun j => (hoff j).2)
        hk (CLS.hasClassMultiplicity_of_mem_connectedComponentIn
          (fun j => (D.isClosed_circles j).1) (fun j => (D.isClosed_circles j).2) hwO hr'
          (hz n))).le
    refine ⟨r, hr, fun z hz => ?_⟩
    rw [StripDisc.stripForm_eq]
    exact hrn _ (StripDisc.stripMap_mem_ball (by
      rw [StripDisc.re_equivRealProdCLM_symm]
      exact hz.1))

/-- **Discs of one domain.**  If the limit path has no low discs in hat pieces, discs of index at
most zero of nearby paths in hat pieces with one domain are not all different from constants. -/
theorem exists_forall_eq_of_isDomain (hk : D.k = 1) {m : Fin D.k} {S : Set D.Generator}
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hlow : HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) J₀)
    {i : ℕ → ι} (hi : Tendsto i atTop l) {x y : D.Generator} (hx : x ∈ S)
    {φ : ℕ → Cls D.lower D.upper x y} {μ : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) (μ n)) (hμ0 : ∀ n, μ n ≤ 0)
    (hφ : ∀ n, IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) (φ n))
    {f : D.Surface → ℤ} (hf : ∀ n, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ n) f) {M : ℕ}
    (hM : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ M)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n)) : ∃ n, ∀ z, u n z = x.1 := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC⟩ := H.exists_eventually_energy_le hF hWV hV hdiag hVA hJ₀ G
  obtain ⟨B, hB⟩ := exists_forall_dirichletIntegral_stripForm_le G T.contMDiff
    (isCompact_univ : IsCompact (univ : Set (SymmetricProductSpace D.Surface D.d)))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually (hC.and H.disc))
  have hdir : ∀ n ≥ K, ∀ M' : ℕ,
      (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ M') →
        dirichletIntegral (e ∘ stripForm (u n)) univ ≤ ENNReal.ofReal (B * (C * M') : ℝ≥0) := by
    intro n hn M' hM'
    refine (hB (u n) (diskExtension (u n)) (fun _ _ => rfl) (mapsTo_univ _ _)
      fun z hz => (((hu n).2.2.2.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt
        (by simp)).mdifferentiableWithinAt).trans ?_
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    gcongr
    exact_mod_cast (hK n hn).1 x y (φ n) (u n) (hu n) M' fun q hq r hr =>
      ((hf n q hq r).1 hr).trans_le (hM' q hq)
  have hiK : Tendsto (fun n => i (n + K)) atTop l := hi.comp (tendsto_add_atTop_nat K)
  obtain ⟨σ, k, c, b, p, v, ψ, hσ, rfl, rfl, hv, hsum⟩ := exists_limit_chain hk hJ₀
    (J := fun n => J (i (n + K))) (H.tendsto_path.comp hiK) T (φ := fun n => φ (n + K))
    (u := fun n => u (n + K)) (fun n => hu _)
    (fun n => ((hK _ le_add_self).2 _ _ _ _ (hu _)).1.1) (fun n => hf _)
    fun n => hdir _ le_add_self M hM
  have hw := D.w_notMem m
  have hfw : 0 = f (D.w m) := by
    obtain ⟨f', hf', hf0⟩ := ((hK K le_rfl).2 _ _ _ _ (hu K)).2
    obtain ⟨_, _, _, _, χ, -, hχ, hle⟩ := hφ K
    have h1 := (hf K _ hw _).2 rfl
    exact le_antisymm ((hf0 _ hw).trans_eq ((hf' _ hw _).1 h1).symm)
      (hle _ (fun h => hw (by rwa [iUnion_union_distrib] at h)) _ _ h1 hχ)
  have hzψ : ∀ j, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) (ψ j) 0 :=
    fun j => H.isClassMultiplicity_zero_of_tendsto hF hWV hV hdiag hVA hJ₀
      (hiK.comp hσ.tendsto_atTop) (u := fun n => u (σ n + K)) (fun n => hu _) (M := M)
      (fun n q hq r hr => ((hf _ q hq r).1 hr).trans_le (hM q hq)) (fun n => (hf _ _ hw _).2 hfw)
      T.isClosedEmbedding.isInducing (hv j).2.1 (hv j).1 (hv j).2.2
  choose g hg using fun j => exists_isDomain (ψ j)
  obtain ⟨L, hL⟩ := hsum g hg
  obtain rfl : L = 0 := by
    have h1 := hL _ hw
    rw [← hfw, Finset.sum_eq_zero fun j _ => ((hg j _ hw _).1 (hzψ j)).symm] at h1
    omega
  have hg0 : ∀ j, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g j q := fun j q hq =>
    GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ₀ (hv j).1 hq ((hg j q hq _).2 rfl)
  choose ν hν _ using fun j => TR.existsUnique_isMaslovIndex (ψ j)
  have hνsum := D.index_eq_sum_add_of_chain (hμ (σ 0 + K)) rfl rfl hν (K := 0) fun q hq =>
    ⟨fun j => g j q, fun j => (hg j q hq _).2 rfl, (hf _ q hq _).2 (hL q hq).symm⟩
  have hmem : ∀ j, p j ∈ S := fun j => by
    induction j using Fin.induction with
    | zero => exact hx
    | succ j hj => exact hS _ hj _ ⟨ψ j⟩
  have hconst : ∀ j, ν j ≤ 0 → ∀ z, v j z = (p j.castSucc).1 := fun j hj =>
    hasNoLowDiscs_hat_iff.1 hlow _ (mem_image_of_mem _ (hmem _)) _ (mem_image_of_mem _ (hmem _))
      (ψ j) (ν j) hj (hν j) ((hφ 0).of_le fun q hq r s hr hs => by
        rw [(hg j q hq r).1 hr, (hf 0 q hq s).1 hs, hL q hq, add_zero]
        exact Finset.single_le_sum (f := fun j => g j q) (fun j _ => hg0 j q hq)
          (Finset.mem_univ j)) (v j) (hv j).1
  have hν0 : ∀ j, 0 ≤ ν j := fun j => by
    by_contra! h
    obtain ⟨z, z', hne⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses (p j.castSucc).2 (hν j) h.ne (hv j).1.2.choose
      (hv j).1.2.choose_spec.1
    exact hne ((hconst j h.le z).trans (hconst j h.le z').symm)
  have hνz : ∀ j, ν j = 0 := fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hν0 j).1
    (le_antisymm (by linarith [hμ0 (σ 0 + K)]) (Finset.sum_nonneg fun j _ => hν0 j)) j
      (Finset.mem_univ j)
  -- without multiplicities there is no energy
  have hf0 : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0 := fun q hq => by
    rw [hL q hq, add_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hmiss : ∀ z, q ∉ points (v j z) := fun z => by
      rw [hconst j (hνz j).le z]
      exact Stab.notMem_points_of_mem_torus (notMem_of_mem_offCurves hq).1 (p j.castSucc).2.1
    have h1 := Stab.hasClassMultiplicity_zero_of_notMem_points (hv j).1.2.choose hmiss
    rw [(hv j).1.2.choose_spec.1] at h1
    exact ((hg j q hq 0).1 h1).symm
  have h0 := hdir K le_rfl 0 fun q hq => (hf0 q hq).le
  rw [Nat.cast_zero, mul_zero, mul_zero, NNReal.coe_zero, ENNReal.ofReal_zero,
    nonpos_iff_eq_zero] at h0
  have hu0 := D.eq_const_of_dirichletIntegral_eq_zero T (hu K)
    ((hK K le_rfl).2 _ _ _ _ (hu K)).1.1 h0
  exact ⟨K, fun z => (hu0 z).trans ((hu0 StripPath.bottomPoint).symm.trans
    ((hu K).2.choose.1 _ rfl))⟩

/-- **Nearby paths have no low discs**, if the limit path has none, for the hat flavour. -/
theorem eventually_hasNoLowDiscs [l.IsCountablyGenerated] (hk : D.k = 1) {m : Fin D.k}
    {S : Set D.Generator}
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hanti : FlavourLevels.HasDomainAntichain D S)
    (hlow : HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) J₀) :
    ∀ᶠ i in l, HasNoLowDiscs .hat (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S)
      (J i) := by
  have := D.finite_generator
  simp_rw [hasNoLowDiscs_hat_iff]
  suffices h : ∀ x : ↥S, ∀ y : ↥S, ∀ᶠ i in l, ∀ (φ : Cls D.lower D.upper x.1 y.1), ∀ μ ≤ (0 : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 φ, ∀ p, u p = x.1.1 by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (h x)] with i hi
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hi ⟨x, hx⟩ ⟨y, hy⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ μ hμ0 hμ hφ u hu p hp using hbad
  -- a subsequence with one domain
  obtain ⟨r, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have hnn : ∀ᶠ n in atTop, ∀ j a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w j) (φ n) a → 0 ≤ a := by
    filter_upwards [hi.eventually H.disc] with n hn j a ha
    obtain ⟨-, f, hf, hf0⟩ := hn x y _ _ (hu n)
    exact (hf0 _ (hoff j)).trans_eq ((hf _ (hoff j) a).1 ha).symm
  obtain ⟨k, hk'⟩ : ∃ k, ∃ᶠ n in atTop, exponent D.lower D.upper w (φ n) = k := by
    by_contra! hcon
    obtain ⟨n, hn, hn'⟩ := (hnn.and ((finite_exponent_isHatPiece hk m hanti hw x
      y).eventually_all.2 fun k _ => hcon k)).exists
    exact hn' _ ⟨φ n, hφ n, hn, rfl⟩ rfl
  obtain ⟨ρ, hρ, hρk⟩ := extraction_of_frequently_atTop (hk'.and_eventually hnn)
  obtain ⟨f, hf⟩ := exists_isDomain (φ (ρ 0))
  have hM : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ (∑ j, k j : ℕ) := by
    intro q hq
    have hq' : q ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := fun h =>
      hq (by rwa [iUnion_union_distrib] at h)
    obtain ⟨z, hz, hzq⟩ := A.meetsEveryRegion q hq'
    obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    have h1 := exponent_apply hoff (CLS.hasClassMultiplicity_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hq' hzq
      ((hf q hq _).2 rfl))
    rw [(hρk 0).1] at h1
    have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
    omega
  obtain ⟨n, hn⟩ := H.exists_forall_eq_of_isDomain hF hWV hV hdiag hVA hJ₀ hk hS hlow
    (hi.comp hρ.tendsto_atTop) hx (fun n => hμ (ρ n)) (fun n => hμ0 _) (fun n => hφ _)
    (fun n q hq a => (A.multiplicity_congr_of_exponent hw (hρk n).2 (hρk 0).2
      ((hρk n).1.trans (hρk 0).1.symm) q hq a).trans (hf q hq a)) hM (u := fun n => u (ρ n))
    fun n => hu _
  exact hp _ (hn _)

end IsNearbyOn

end RefinedNotions.SignedNaturality
