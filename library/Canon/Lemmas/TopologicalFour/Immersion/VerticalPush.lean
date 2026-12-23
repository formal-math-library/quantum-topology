/-
Pushing the zero section of a product with a line inside a given open set.
-/
import Canon.Lemmas.Manifold.GermExtension

/-!
# Vertical pushes of the zero section

In `P × ℝ` the zero section can be pushed onto the graph of a compactly supported function `g`
by a family of diffeomorphisms supported in any open set which contains the segments swept out.
The end of the family is the fibrewise translation by `g` near every point of the zero section,
so that the differential along the pushed section is that of the graph.  If only the graph over a
line `ℝ × 0` matters, the open set need only contain what is swept out over that line: the
function is cut off in the other directions.

These pushes are the finger move and the Whitney move once a neighbourhood of the arc or of the
disc has been straightened.

## Main results

* `TopologicalFour.exists_supportedFamily_graphPush`: the push onto the graph of a function.
* `TopologicalFour.exists_supportedFamily_linePush`: the push with prescribed values on a line.
-/

open Set Function Filter Metric Manifold
open scoped ContDiff Topology

noncomputable section

namespace TopologicalFour

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Push of the zero section onto a graph.**  If the segments from `(p, 0)` to `(p, g p)` over
the support of `g` lie in the open set `O`, a family supported in `O` ends in a diffeomorphism
which is `(p, r) ↦ (p, r + g p)` near every point of the zero section. -/
theorem exists_supportedFamily_graphPush {O : Set (P × ℝ)} (hO : IsOpen O) {g : P → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hsweep : ∀ p ∈ tsupport g, ∀ s ∈ Icc (0 : ℝ) 1, (p, s * g p) ∈ O) :
    ∃ Θ : ℝ → P × ℝ → P × ℝ, IsSupportedFamily O Θ ∧
      ∀ p, ∀ᶠ z in 𝓝 (p, (0 : ℝ)), Θ 1 z = (z.1, z.2 + g z.1) := by
  have hswept : IsCompact ((fun q : P × ℝ => (q.1, q.2 * g q.1)) ''
      (tsupport g ×ˢ Icc (0 : ℝ) 1)) :=
    (hc.isCompact.prod isCompact_Icc).image
      (continuous_fst.prodMk (continuous_snd.mul (hg.continuous.comp continuous_fst)))
  obtain ⟨R, hR⟩ := hswept.isBounded.subset_ball (0 : P × ℝ)
  have hsupp : tsupport g ⊆ ball 0 R := fun p hp => by
    have := hR ⟨(p, 0), ⟨hp, left_mem_Icc.2 zero_le_one⟩, rfl⟩
    simpa using mem_ball_zero_iff.1 this
  let f : ℝ → P × ℝ → P × ℝ := fun s z => (z.1, z.2 + s * g z.1)
  have hf : ContDiff ℝ ∞ (uncurry f) :=
    (contDiff_fst.comp contDiff_snd).prodMk ((contDiff_snd.comp contDiff_snd).add
      (contDiff_fst.mul (hg.comp (contDiff_fst.comp contDiff_snd))))
  have hfs : ∀ s, ContDiff ℝ ∞ (f s) := fun s => hf.comp (contDiff_const.prodMk contDiff_id)
  have hinv : ∀ s z, f (-s) (f s z) = z := fun s z =>
    Prod.ext rfl (by simp only [f]; ring)
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hext⟩ :=
    exists_supportedFamily_extending (K := closedBall (0 : P) R ×ˢ {(0 : ℝ)})
      (O := O ∩ ball 0 R) (V := (tsupport g)ᶜ ×ˢ univ) (f := f)
      ((isCompact_closedBall _ _).prod isCompact_singleton) isOpen_univ (subset_univ _)
      hf.contDiffOn (fun z _ => by simp [f]) (hO.inter isOpen_ball)
      ((isClosed_tsupport g).isOpen_compl.prod isOpen_univ)
      (fun s z hz => by simp [f, image_eq_zero_of_notMem_tsupport hz.1.1])
      (fun s _ => (LeftInverse.injective (hinv s)).injOn)
      (fun s _ z _ => by
        have d1 := (hfs s).differentiable (by simp)
        have d2 := (hfs (-s)).differentiable (by simp)
        have e : (fderiv ℝ (f (-s)) (f s z)).comp (fderiv ℝ (f s) z) =
            ContinuousLinearMap.id ℝ (P × ℝ) := by
          rw [← fderiv_comp z (d2 _) (d1 z), show f (-s) ∘ f s = id from funext (hinv s), fderiv_id]
        have hi : Injective (fderiv ℝ (f s) z : P × ℝ →ₗ[ℝ] P × ℝ) :=
          LeftInverse.injective (g := fderiv ℝ (f (-s)) (f s z)) fun v => congr($e v)
        exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
      (fun s hs z hz => by
        obtain ⟨p, r⟩ := z
        obtain rfl : r = 0 := hz.2
        by_cases hp : p ∈ tsupport g
        · refine Or.inl ?_
          rw [show f s (p, 0) = (p, s * g p) from Prod.ext rfl (zero_add _)]
          exact ⟨hsweep p hp s hs, hR ⟨(p, s), ⟨hp, hs⟩, rfl⟩⟩
        · exact Or.inr ⟨hp, mem_univ _⟩)
  refine ⟨Θ, hΘ.mono inter_subset_left, fun p => ?_⟩
  by_cases hp : p ∈ closedBall (0 : P) R
  · filter_upwards [hext.filter_mono (nhds_le_nhdsSet (mk_mem_prod hp (mem_singleton (0 : ℝ))))] with z hz
    rw [hz 1, hτ1]
    simp [f]
  · have hev : ∀ᶠ z in 𝓝 (p, (0 : ℝ)), z.1 ∈ (closedBall (0 : P) R)ᶜ :=
      continuous_fst.continuousAt.preimage_mem_nhds (isClosed_closedBall.isOpen_compl.mem_nhds hp)
    filter_upwards [hev] with z hz
    rw [hΘ.eq_of_notMem 1 fun h => hz ?_, image_eq_zero_of_notMem_tsupport
      fun h => hz (ball_subset_closedBall (hsupp h)), add_zero]
    exact mem_closedBall_zero_iff.2 ((norm_fst_le z).trans (mem_ball_zero_iff.1 h.2).le)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Push with prescribed values on a line.**  If over the line `ℝ × 0` of `ℝ × V` the segments
from the zero section to the graph of `h` lie in the open set `O`, some extension `g` of `h`,
everywhere a multiple of `h` by a factor in `[0, 1]`, is realised by a push supported in `O`. -/
theorem exists_supportedFamily_linePush {O : Set ((ℝ × V) × ℝ)} (hO : IsOpen O) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
    (hsweep : ∀ x ∈ tsupport h, ∀ s ∈ Icc (0 : ℝ) 1, (((x, 0), s * h x) : (ℝ × V) × ℝ) ∈ O) :
    ∃ (Θ : ℝ → (ℝ × V) × ℝ → (ℝ × V) × ℝ) (g : ℝ × V → ℝ), IsSupportedFamily O Θ ∧
      ContDiff ℝ ∞ g ∧ (∀ x, g (x, 0) = h x) ∧
      (∀ p, ∃ s ∈ Icc (0 : ℝ) 1, g p = s * h p.1) ∧
      ∀ p, ∀ᶠ z in 𝓝 (p, (0 : ℝ)), Θ 1 z = (z.1, z.2 + g z.1) := by
  have hcont : Continuous fun q : (ℝ × ℝ) × V => (((q.1.1, q.2), q.1.2 * h q.1.1) : (ℝ × V) × ℝ) :=
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      ((continuous_snd.comp continuous_fst).mul
        (hh.continuous.comp (continuous_fst.comp continuous_fst)))
  obtain ⟨S, T, -, hT, hS, hT0, hST⟩ := generalized_tube_lemma
    (hc.isCompact.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))) (isCompact_singleton (x := (0 : V)))
    (hO.preimage hcont) (by
      rintro ⟨⟨x, s⟩, w⟩ ⟨⟨hx, hs⟩, rfl⟩
      exact hsweep x hx s hs)
  obtain ⟨β, hβ, hβI, hβ1, C, hC, hCT, hβ0⟩ :=
    exists_contDiff_eq_one_near (isCompact_singleton (x := (0 : V))) hT hT0
  let g : ℝ × V → ℝ := fun p => β p.2 * h p.1
  have hg : ContDiff ℝ ∞ g := (hβ.comp contDiff_snd).mul (hh.comp contDiff_fst)
  have hzero : ∀ p, p ∉ tsupport h ×ˢ C → g p = 0 := fun p hp => by
    by_cases hp1 : p.1 ∈ tsupport h
    · simp [g, hβ0 p.2 fun hp2 => hp ⟨hp1, hp2⟩]
    · simp [g, image_eq_zero_of_notMem_tsupport hp1]
  have hcl : IsCompact (tsupport h ×ˢ C) := hc.isCompact.prod hC
  have hgsupp : tsupport g ⊆ tsupport h ×ˢ C :=
    closure_minimal (fun p hp => by_contra fun hne => hp (hzero p hne)) hcl.isClosed
  obtain ⟨Θ, hΘ, hΘg⟩ := exists_supportedFamily_graphPush hO hg
    (hcl.of_isClosed_subset (isClosed_tsupport g) hgsupp) fun p hp s hs => by
      obtain ⟨hp1, hp2⟩ := hgsupp hp
      have h1 := hβI p.2
      have := hST (a := ((p.1, s * β p.2), p.2))
        ⟨hS ⟨hp1, mul_nonneg hs.1 h1.1, mul_le_one₀ hs.2 h1.1 h1.2⟩, hCT hp2⟩
      simpa [g, mul_assoc] using this
  exact ⟨Θ, g, hΘ, hg, fun x => by simp [g, hβ1.self_of_nhdsSet 0 rfl],
    fun p => ⟨_, hβI p.2, rfl⟩, hΘg⟩

end TopologicalFour
