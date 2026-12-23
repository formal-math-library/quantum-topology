/-
The value of a relative framed link does not change along a family of collared relative links.
-/
import Canon.Lemmas.Skein.Fibred.FragmentationTimes
import Canon.Lemmas.Skein.Fibred.Invariance
import Canon.Lemmas.Skein.RelFibred.GeneralPosition
import Canon.Lemmas.Skein.RelFibred.Hybrid
import Canon.Lemmas.Skein.RelFibred.LocalStep
import Canon.Lemmas.Skein.RelFibred.SameGermsRel
import Canon.Lemmas.Skein.RelFibred.Span.GoodParam
import Canon.Lemmas.Skein.RelFibred.ThinBack

/-!
# Invariance of the value along a family of collared relative links

Let `p : W → F` be a smoothly fibred map with a section `s` from an oriented three-manifold to a
surface with boundary, and let `(b u, a u)`, `0 ≤ u ≤ 1`, be a smooth family of parametrised
relative framed links whose rectangles have collars at the framed points, in standard position.
A regular relative band germ has a value in the module of link diagrams of the marked surface
(`Skein.RelFibred.IsValueOn`).  This file shows that the two ends of the family have the same
value.

The family is read through its thin germs (`Skein.RelFibred.thinGerm`), a family of closed band
germs.  This family is cut into fragments which move in one fibre chart
(`Skein.Fibred.exists_chain_times_of_isBandGerm`); the fragments are thin hybrids of the family
(`Skein.RelFibred.thinHybrid`), and each thin hybrid is read back as a hybrid with rectangles
(`Skein.RelFibred.hybridBand`, `Skein.RelFibred.hybridRect`).  One chain of diffeomorphisms
which fix the points over the zone of the collars puts all the junctions of the fragments in
general position (`Skein.Fibred.exists_chain_diffeomorph_isRegularGerm`).  Along the chain, and
along every fragment, the value does not change by the invariance in one fibre chart
(`Skein.RelFibred.IsRelGermFamily.isValueOn_eq_of_local`).

## Main results

* `Skein.RelFibred.isRegularGermOn_hybrid`: the hybrid of a regular thin hybrid is regular.
* `Skein.RelFibred.isLocalFamilyOn_of_support`: maps which move only the points of a closed set
  over a disc carry a relative band germ through a family which moves only over the disc.
* `Skein.RelFibred.isValueOn_hybrid_congr`: hybrids with the same thin hybrid have the same
  value.
* `Skein.RelFibred.isValueOn_hybrid_of_local`: the value along a family of hybrids which moves
  in one fibre chart.
* `Skein.IsRelFamily.isValueOn_eq`: the two ends of a family of collared relative links have
  the same value.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

variable {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ δ₀ w : ℝ}
  {n m : ℕ}

/-! ### Regular hybrids -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **Hybrids of regular thin hybrids are regular.**  In the situation of
`Skein.RelFibred.isRelBandGerm_hybrid` let the members of the family be clean over the zone and
let the thin hybrid, carried along by `Θ`, be a regular band germ.  Then the hybrid, carried
along by `Θ`, is a regular relative band germ. -/
theorem isRegularGermOn_hybrid (hp : IsSmoothlyFibred o p) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W}
    (hba : IsRelFamily I univ ξ b a) (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u))
    (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀) (hw : 0 < w)
    (hclean : ∀ u ∈ Icc (0 : ℝ) 1, IsClean p s χ δ (b u) (a u))
    (hzone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
      ∃ j, x = Fin.natAdd n j ∧
        ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    {ι : ℝ → ℝ} (hιs : ContDiff ℝ ∞ ι)
    (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ)
    {τ : Fin (n + m) → ℝ → ℝ} (hτs : ∀ x, ContDiff ℝ ∞ (τ x))
    (hτ : ∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1) {Θ : W ≃ₘ⟮I, I⟯ W}
    (hΘ : ∀ x, p x ∈ zone χ δ → Θ x = x)
    (hg : IsRegularGerm o p fun x q => Θ (thinHybrid δ w b a τ x q)) :
    IsRegularGermOn o p (relGerm (fun i q => Θ (hybridBand b τ i q))
      (fun j q => Θ (hybridRect a ι τ j q))) (relPer n m) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hδ' : δ < 1 / 2 := hδ₀.trans_lt (hcol 0 h0).2.1
  have hrel := isRelBandGerm_hybrid hps hst hba hcol hδ hδ₀ hw hzone hιs hι hτs hτ hΘ hg.1
  have hcl := isClean_hybrid hclean ι hτ Θ.injective hΘ
  have hfun : (fun i => (fun x q => Θ (thinHybrid δ w b a τ x q)) (Fin.castAdd m i)) =
      fun i q => Θ (hybridBand b τ i q) := by
    funext i q
    simp only [thinHybrid_castAdd]
  have h2 := isRegularGermOn_of_isRegularGerm_of_stadium hp hps hst hw
    (g := fun x q => Θ (thinHybrid δ w b a τ x q)) (a := fun j q => Θ (hybridRect a ι τ j q))
    (by rw [hfun]; exact hrel)
    (fun j σ hσ t => congrArg Θ (thinHybrid_natAdd_eq_hybridRect hδ hδ' w b a hι τ j hσ t))
    (by rw [hfun]; exact hcl) hg
  rw [hfun] at h2
  exact h2

/-! ### Families moved by diffeomorphisms -/

omit [IsManifold I ∞ W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] in
/-- A family of injective maps of `W` starting at the identity and moving only points of a
closed set which lies over the closed unit disc of a chart of the base carries a relative band
germ through a family which moves only over the unit disc. -/
theorem isLocalFamilyOn_of_support {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (hba : IsRelBandGerm I s χ δ b a)
    {φ : ℝ → W → W} {B : Set W} (hB : IsClosed B)
    (hBp : ∀ x ∈ B, p x ∈ e.symm '' Metric.closedBall 0 1) (hφ0 : ∀ x, φ 0 x = x)
    (hφi : ∀ v, Function.Injective (φ v)) (hsupp : ∀ v x, φ v x ≠ x → x ∈ B) :
    IsLocalFamilyOn p e 1 (fun v => relGerm (fun i q => φ v (b i q)) (fun j q => φ v (a j q)))
      (relPer n m) := by
  have key : ∀ (γ : ℝ × ℝ → W) (σ : ℝ), ContinuousAt (fun t : ℝ => γ (σ, t)) 0 →
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ᶠ t in 𝓝 (0 : ℝ), φ u (γ (σ, t)) = φ 0 (γ (σ, t))) ∨
        ∀ u ∈ Icc (0 : ℝ) 1, p (φ u (γ (σ, 0))) ∈ e.symm '' Metric.closedBall 0 1 := by
    intro γ σ hc
    by_cases hx : γ (σ, 0) ∈ B
    · refine Or.inr fun u _ => hBp _ ?_
      by_cases hfix : φ u (γ (σ, 0)) = γ (σ, 0)
      · rw [hfix]
        exact hx
      · by_contra hy
        have h2 : φ u (φ u (γ (σ, 0))) = φ u (γ (σ, 0)) := by
          by_contra h'
          exact hy (hsupp u _ h')
        exact hfix (hφi u h2)
    · refine Or.inl fun u _ => ?_
      filter_upwards [hc.preimage_mem_nhds (hB.isOpen_compl.mem_nhds hx)] with t ht
      rw [hφ0]
      by_contra hne
      exact ht (hsupp u _ hne)
  intro x σ hσ
  induction x using Fin.addCases with
  | left i =>
    simp only [relGerm_castAdd]
    exact key (b i) σ ((hba.isBandGerm.1 i).continuous.continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt)
  | right j =>
    simp only [relGerm_natAdd]
    rw [window_eq_Icc (relPer_natAdd j)] at hσ
    have hc : ContinuousOn (fun t : ℝ => a j (σ, t)) (Icc (-1) 1) :=
      (hba.contMDiffOn j).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨hσ, ht⟩
    exact key (a j) σ (hc.continuousAt (Icc_mem_nhds (by norm_num) one_pos))

omit [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [TopologicalSpace F] in
/-- Two systems which agree on strips around their centre lines have the same germs. -/
theorem sameGermsOver_of_forall_eq {N : ℕ} {g g' : Fin N → ℝ × ℝ → W} {per : Fin N → Bool}
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x, ∀ σ ∈ window per x, ∀ t, |t| < ε → g x (σ, t) = g' x (σ, t)) (p : W → F)
    (Ω : Set F) : SameGermsOver p Ω g per g' per := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < ε :=
    (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by rw [abs_zero]; exact hε))
  constructor
  · intro x σ hσ _
    exact ⟨x, σ, hσ, id, id, contDiffAt_id, by simp, rfl, contDiffAt_id, by simp, rfl,
      eventually_nhdsWithin_of_forall fun s hs => hev.mono fun t ht => h x s hs t ht⟩
  · intro x σ hσ _
    exact ⟨x, σ, hσ, id, id, contDiffAt_id, by simp, rfl, contDiffAt_id, by simp, rfl,
      eventually_nhdsWithin_of_forall fun s hs => hev.mono fun t ht => (h x s hs t ht).symm⟩

/-! ### The value along hybrids -/

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **Hybrids with the same thin hybrid have the same value.** -/
theorem isValueOn_hybrid_congr (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    {b : ℝ → Fin n → ℝ × ℝ → W} {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hw : 0 < w) (hw' : w ≤ δ / 4)
    (hzone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
      ∃ j, x = Fin.natAdd n j ∧
        ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    {ι : ℝ → ℝ} (hιs : ContDiff ℝ ∞ ι)
    (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ)
    {τ τ' : Fin (n + m) → ℝ → ℝ} (hτs : ∀ x, ContDiff ℝ ∞ (τ x))
    (hτ : ∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1) (hτs' : ∀ x, ContDiff ℝ ∞ (τ' x))
    (hτ' : ∀ x σ, τ' x σ ∈ Icc (0 : ℝ) 1) {Θ : W ≃ₘ⟮I, I⟯ W}
    (hΘ : ∀ x, p x ∈ zone χ δ → Θ x = x)
    (hg : IsBandGerm I fun x q => Θ (thinHybrid δ w b a τ x q))
    (h : thinHybrid δ w b a τ = thinHybrid δ w b a τ') {Bd : Set F} {x : LoopSkein T R A Bd}
    (hx : IsValueOn R A T o p (relGerm (fun i q => Θ (hybridBand b τ i q))
      (fun j q => Θ (hybridRect a ι τ j q))) (relPer n m) x) :
    IsValueOn R A T o p (relGerm (fun i q => Θ (hybridBand b τ' i q))
      (fun j q => Θ (hybridRect a ι τ' j q))) (relPer n m) x := by
  have hrel := isRelBandGerm_hybrid hps hst hba hcol hδ hδ₀ hw hzone hιs hι hτs hτ hΘ hg
  have hrel' := isRelBandGerm_hybrid hps hst hba hcol hδ hδ₀ hw hzone hιs hι hτs' hτ' hΘ
    (h ▸ hg)
  refine (hrel.isValueOn_iff_of_sameGermsOver hrel' hps hst ?_).1 hx
  refine sameGermsOver_of_forall_eq (half_pos hw) (fun x σ hσ t ht => ?_) p univ
  rw [relGerm_comp_left, relGerm_comp_left]
  exact congrArg Θ
    (relGerm_hybrid_eq_of_thinHybrid_eq hps hst hba hcol hδ hδ₀ hw' hι hτ hτ' h hσ ht)

/-- **The value along a family of hybrids which moves in one fibre chart.**  Let the hybrids
of the times `τ u` of a family of collared parametrised relative links, carried along by
diffeomorphisms `Φ u` which fix the points over the zone, move only over the unit disc of the
base chart of a fibre chart, and let the thin hybrids of the times `τ 0` and `τ 1`, carried
along by `Φ 0` and `Φ 1`, be regular.  Then a value of the hybrid of the times `τ 0` is a value
of the hybrid of the times `τ 1`. -/
theorem isValueOn_hybrid_of_local [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hw : 0 < w) (hclean : ∀ u ∈ Icc (0 : ℝ) 1, IsClean p s χ δ (b u) (a u))
    (hzone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
      ∃ j, x = Fin.natAdd n j ∧
        ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    {ι : ℝ → ℝ} (hιs : ContDiff ℝ ∞ ι)
    (hι : ∀ σ ∈ Icc (0 : ℝ) (1 / 2), ι (Real.stadiumLam δ σ) = σ)
    {τ : ℝ → Fin (n + m) → ℝ → ℝ} (hτs : ∀ x, ContDiff ℝ ∞ fun q : ℝ × ℝ => τ q.1 x q.2)
    (hτ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, τ u x σ ∈ Icc (0 : ℝ) 1) {Φ : ℝ → W ≃ₘ⟮I, I⟯ W}
    (hΦs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => Φ q.1 q.2)
    (hΦ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, p x ∈ zone χ δ → Φ u x = x)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I fun x q => Φ u (thinHybrid δ w b a (τ u) x q))
    (hr0 : IsRegularGerm o p fun x q => Φ 0 (thinHybrid δ w b a (τ 0) x q))
    (hr1 : IsRegularGerm o p fun x q => Φ 1 (thinHybrid δ w b a (τ 1) x q))
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → W} (hψ : IsFibreChart o p e ψ)
    (hloc : IsLocalFamilyOn p e 1 (fun u => relGerm (fun i q => Φ u (hybridBand b (τ u) i q))
      (fun j q => Φ u (hybridRect a ι (τ u) j q))) (relPer n m))
    {x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx : IsValueOn R A T o p (relGerm (fun i q => Φ 0 (hybridBand b (τ 0) i q))
      (fun j q => Φ 0 (hybridRect a ι (τ 0) j q))) (relPer n m) x) :
    IsValueOn R A T o p (relGerm (fun i q => Φ 1 (hybridBand b (τ 1) i q))
      (fun j q => Φ 1 (hybridRect a ι (τ 1) j q))) (relPer n m) x := by
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hτs' : ∀ u x, ContDiff ℝ ∞ (τ u x) := fun u x =>
    (hτs x).comp (contDiff_const.prodMk contDiff_id)
  have hfam := isRelGermFamily_hybrid hps hst hba hcol hδ hδ₀ hw hzone hιs hι hτs hτ hΦs hΦ hg
  have hreg0 := isRegularGermOn_hybrid hp hps hst hba hcol hδ hδ₀ hw hclean hzone hιs hι
    (hτs' 0) (hτ 0 hu0) (hΦ 0 hu0) hr0
  have hreg1 := isRegularGermOn_hybrid hp hps hst hba hcol hδ hδ₀ hw hclean hzone hιs hι
    (hτs' 1) (hτ 1 hu1) (hΦ 1 hu1) hr1
  obtain ⟨y, hy⟩ := hreg1.exists_isValueOn hp hps hst (hfam.2.2 1 hu1)
    (isClean_hybrid hclean ι (hτ 1 hu1) (Φ 1).injective (hΦ 1 hu1)) R A T
  have hxy : x = y := IsRelGermFamily.isValueOn_eq_of_local hp hps hst hT sdiff_subset hψ hfam
    hloc hreg0 hreg1 hx hy
  rw [hxy]
  exact hy

/-! ### Invariance -/

/-- **Invariance of the value along a family of collared relative links.**  Let `b u`, `a u`,
`0 ≤ u ≤ 1`, be a smooth family of parametrisations of relative framed links in a three-manifold
smoothly fibred over a surface with a section, with ends in standard position and collars of
size `δ₀`.  Let `δ ≤ δ₀` and `w ≤ δ / 4` be sizes such that the members of the family are clean
over the zone of size `δ`, their thin germs have only collar points over the zone, the thin
hybrids of the family are regular over the zone, and the thin germs of the two ends are
regular.  Then the two ends have the same value. -/
theorem _root_.Skein.IsRelFamily.isValueOn_eq [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {b : ℝ → Fin n → ℝ × ℝ → W}
    {a : ℝ → Fin m → ℝ × ℝ → W} (hba : IsRelFamily I univ ξ b a)
    (hcol : ∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ₀ (a u)) (hδ : 0 < δ) (hδ₀ : δ ≤ δ₀)
    (hw : 0 < w) (hw' : w ≤ δ / 4)
    (hclean : ∀ u ∈ Icc (0 : ℝ) 1, IsClean p s χ δ (b u) (a u))
    (hzone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x σ, p (thinGerm δ w (b u) (a u) x (σ, 0)) ∈ zone χ δ →
      ∃ j, x = Fin.natAdd n j ∧
        ((Real.stadium δ w (σ, 0)).1 ≤ δ ∨ 1 - δ ≤ (Real.stadium δ w (σ, 0)).1))
    (hhyb : ∀ τ : Fin (n + m) → ℝ → ℝ, (∀ x σ, τ x σ ∈ Icc (0 : ℝ) 1) →
      IsRegularGermOver o p (fun x q => thinGerm δ w (b (τ x q.1)) (a (τ x q.1)) x q)
        (zone χ δ))
    (h0 : IsRegularGerm o p (thinGerm δ w (b 0) (a 0)))
    (h1 : IsRegularGerm o p (thinGerm δ w (b 1) (a 1)))
    {x₀ x₁ : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})}
    (hx₀ : IsValueOn R A T o p (relGerm (b 0) (a 0)) (relPer n m) x₀)
    (hx₁ : IsValueOn R A T o p (relGerm (b 1) (a 1)) (relPer n m) x₁) : x₀ = x₁ := by
  have hu0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hδ' : δ < 1 / 2 := hδ₀.trans_lt (hcol 0 hu0).2.1
  obtain ⟨ι, hιs, hι⟩ := Real.exists_contDiff_leftInverse_stadiumLam hδ hδ'
  have hG : IsGermFamily I fun u => thinGerm δ w (b u) (a u) :=
    isGermFamily_thinGerm hba hδ hδ' hw hw'
  -- the image of a member of the family under a diffeomorphism which fixes the zone
  have hendreg : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ Θ : W ≃ₘ⟮I, I⟯ W, (∀ x, p x ∈ zone χ δ → Θ x = x) →
      IsRegularGerm o p (fun x q => Θ (thinGerm δ w (b ε) (a ε) x q)) →
      IsRelBandGerm I s χ δ (fun i q => Θ (b ε i q)) (fun j q => Θ (a ε j q)) ∧
        IsRegularGermOn o p (relGerm (fun i q => Θ (b ε i q)) (fun j q => Θ (a ε j q)))
          (relPer n m) := by
    intro ε hε Θ hΘ hr
    exact ⟨isRelBandGerm_hybrid hps hst hba hcol hδ hδ₀ hw hzone hιs hι (τ := fun _ _ => ε)
        (fun _ => contDiff_const) (fun _ _ => hε) hΘ hr.1,
      isRegularGermOn_hybrid hp hps hst hba hcol hδ hδ₀ hw hclean hzone hιs hι
        (τ := fun _ _ => ε) (fun _ => contDiff_const) (fun _ _ => hε) hΘ hr⟩
  -- if `W` is empty there are no curves
  rcases isEmpty_or_nonempty W with hW | hW
  · have hb : b 1 = b 0 := funext fun i => funext fun q => (hW.false (b 0 i q)).elim
    have ha : a 1 = a 0 := funext fun j => funext fun q => (hW.false (a 0 j q)).elim
    rw [hb, ha] at hx₁
    have h2 := hendreg 0 hu0 (Diffeomorph.refl I W ∞) (fun _ _ => rfl) h0
    exact IsValueOn.unique hp hps hst h2.1 h2.2.1 hx₀ hx₁
  obtain ⟨N, K, e, ψ, C, U, τ, hK0, hKstep, hKN, hloc, hτ⟩ :=
    exists_chain_times_of_isBandGerm hp.1 hG.1 hG.2
  have hKτ : ∀ k < N, ∀ u, K k u = thinHybrid δ w b a (τ k u) := fun k hk u =>
    funext fun i => funext fun q => (hτ k hk).2.2 u i q
  -- the times of the junctions
  set Tj : ℕ → Fin (n + m) → ℝ → ℝ := fun k => if k < N then τ k 0 else fun _ _ => 1 with hTj
  have hTj1 : ∀ k x σ, Tj k x σ ∈ Icc (0 : ℝ) 1 := by
    intro k x σ
    by_cases hk : k < N
    · simp only [hTj, if_pos hk]
      exact (hτ k hk).2.1 0 hu0 x σ
    · simp only [hTj, if_neg hk]
      exact hu1
  have hTjs : ∀ k x, ContDiff ℝ ∞ (Tj k x) := by
    intro k x
    by_cases hk : k < N
    · simp only [hTj, if_pos hk]
      exact ((hτ k hk).1 x).comp (contDiff_const.prodMk contDiff_id)
    · simp only [hTj, if_neg hk]
      exact contDiff_const
  have hKT : ∀ k ≤ N, K k 0 = thinHybrid δ w b a (Tj k) := by
    intro k hk
    rcases hk.lt_or_eq with hk | rfl
    · rw [hKτ k hk 0]
      simp only [hTj, if_pos hk]
    · rw [hKN]
      simp only [hTj, lt_irrefl, if_false]
      rfl
  -- the junction germs are band germs, regular over the zone
  have hgerm : ∀ j : Fin (N + 1), IsBandGerm I (K j 0) := by
    intro j
    rcases Nat.lt_or_ge (j : ℕ) N with hj | hj
    · exact (hloc j hj).1.2 0 hu0
    · have hjN : (j : ℕ) = N := le_antisymm (Nat.lt_succ_iff.1 j.2) hj
      rw [hjN, hKN]
      exact hG.2 1 hu1
  have hregZ : ∀ j : Fin (N + 1), IsRegularGermOver o p (K j 0) (zone χ δ) := fun j => by
    rw [hKT j (Nat.lt_succ_iff.1 j.2)]
    exact hhyb (Tj j) (hTj1 j)
  -- general position of all the junction germs by one chain of diffeomorphisms
  obtain ⟨L, Θ, hΘ0, hchain, hsmallm, hreg, hkeep⟩ :=
    exists_chain_diffeomorph_isRegularGerm hp.1 (g := fun j : Fin (N + 1) => K j 0) hgerm
      (Q := zone χ δ) (W := zone χ δ) (isClosed_zone hst (by linarith)) le_rfl hregZ
      (K := fun k : Fin N => C k) (U := fun k : Fin N => U k)
      (fun k => (hloc k k.2).2.2.1) (fun k => (hloc k k.2).2.2.2.1)
      (fun k => (hloc k k.2).2.2.2.2.1)
  have hsmall : ∀ k : Fin N, Θ L '' C k ⊆ U k := fun k => hsmallm L le_rfl k
  have hΘfix : ∀ l ≤ L, ∀ x, p x ∈ zone χ δ → Θ l x = x := by
    intro l
    induction l with
    | zero => exact fun _ x _ => hΘ0 x
    | succ l ih =>
      intro hm x hx
      obtain ⟨e', ψ', B, φ, -, -, -, -, -, -, hφQ, -, hΘs, -, -⟩ := hchain l hm
      rw [hΘs, ih (Nat.le_of_succ_le hm) x hx, hφQ 1 x hx]
  -- a member of the family has the same value as its images along the chain
  have hends : ∀ ε ∈ Icc (0 : ℝ) 1,
      ∀ x : LoopSkein T R A ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
      (∀ l ≤ L, IsRegularGerm o p fun i q => Θ l (thinGerm δ w (b ε) (a ε) i q)) →
      IsValueOn R A T o p (relGerm (b ε) (a ε)) (relPer n m) x →
      ∀ l ≤ L, IsValueOn R A T o p
        (relGerm (fun i q => Θ l (b ε i q)) (fun j q => Θ l (a ε j q))) (relPer n m) x := by
    intro ε hε x hgreg hx l
    induction l with
    | zero =>
      intro _
      have hfb : (fun i q => Θ 0 (b ε i q)) = b ε := funext fun i => funext fun q => hΘ0 _
      have hfa : (fun j q => Θ 0 (a ε j q)) = a ε := funext fun j => funext fun q => hΘ0 _
      rw [hfb, hfa]
      exact hx
    | succ l ih =>
      intro hm
      have hm' : l < L := hm
      obtain ⟨e', ψ', B, φ, hchart, hBc, hBp, hφsm, hφ0, hsupp, hφQ, -, hΘs, -, -⟩ :=
        hchain l hm'
      have hxm := ih hm'.le
      have hΦ0 : (Θ l).trans (φ 0) = Θ l := Diffeomorph.ext fun y => hφ0 _
      have hΦ1 : (Θ l).trans (φ 1) = Θ (l + 1) := Diffeomorph.ext fun y => (hΘs y).symm
      have hrelm := (hendreg ε hε (Θ l) (hΘfix l hm'.le) (hgreg l hm'.le)).1
      have h2 := isValueOn_hybrid_of_local hp hps hst hT hba hcol hδ hδ₀ hw hclean hzone hιs hι
        (τ := fun _ _ _ => ε) (fun _ => contDiff_const) (fun _ _ _ _ => hε)
        (Φ := fun v => (Θ l).trans (φ v))
        (hφsm.comp (contMDiff_fst.prodMk ((Θ l).contMDiff.comp contMDiff_snd)))
        (fun v _ x hx => by
          change φ v (Θ l x) = x
          rw [hΘfix l hm'.le x hx, hφQ v x hx])
        (fun v _ => (hG.2 ε hε).comp_diffeomorph ((Θ l).trans (φ v)))
        (by rw [hΦ0]; exact hgreg l hm'.le) (by rw [hΦ1]; exact hgreg (l + 1) hm)
        hchart (isLocalFamilyOn_of_support hrelm hBc hBp hφ0 (fun v => (φ v).injective) hsupp)
        (by rw [hΦ0]; exact hxm)
      rw [hΦ1] at h2
      exact h2
  -- the two ends stay regular along the chain
  have h0' : IsRegularGerm o p (K (0 : Fin (N + 1)) 0) := by
    change IsRegularGerm o p (K 0 0)
    rw [hK0]
    exact h0
  have h1' : IsRegularGerm o p (K (Fin.last N) 0) := by
    change IsRegularGerm o p (K N 0)
    rw [hKN]
    exact h1
  have hkeep0 : ∀ l ≤ L, IsRegularGerm o p fun i q => Θ l (thinGerm δ w (b 0) (a 0) i q) := by
    intro l hm
    have h2 := hkeep 0 h0' l hm
    have h3 : K ((0 : Fin (N + 1)) : ℕ) 0 = thinGerm δ w (b 0) (a 0) := hK0
    simp only [h3] at h2
    exact h2
  have hkeep1 : ∀ l ≤ L, IsRegularGerm o p fun i q => Θ l (thinGerm δ w (b 1) (a 1) i q) := by
    intro l hm
    have h2 := hkeep (Fin.last N) h1' l hm
    have h3 : K ((Fin.last N : Fin (N + 1)) : ℕ) 0 = thinGerm δ w (b 1) (a 1) := hKN
    simp only [h3] at h2
    exact h2
  -- the images of the junction hybrids under the last diffeomorphism all have the value `x₀`
  have hmid : ∀ k ≤ N, IsValueOn R A T o p
      (relGerm (fun i q => Θ L (hybridBand b (Tj k) i q))
        (fun j q => Θ L (hybridRect a ι (Tj k) j q))) (relPer n m) x₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hx := hends 0 hu0 x₀ hkeep0 hx₀ L le_rfl
      refine isValueOn_hybrid_congr hps hst hba hcol hδ hδ₀ hw hw' hzone hιs hι
        (τ := fun _ _ => 0) (τ' := Tj 0) (fun _ => contDiff_const) (fun _ _ => hu0) (hTjs 0)
        (hTj1 0) (hΘfix L le_rfl) (hkeep0 L le_rfl).1 ?_ hx
      rw [← hKT 0 (Nat.zero_le N), hK0]
      rfl
    | succ k ih =>
      intro hk
      have hk' : k < N := hk
      obtain ⟨hfam, hchart, -, -, -, hUp, hor⟩ := hloc k hk'
      have hxk := ih hk'.le
      have hTk : Tj k = τ k 0 := by simp only [hTj, if_pos hk']
      rw [hTk] at hxk
      have hrk := hreg ⟨k, Nat.lt_succ_of_lt hk'⟩
      have hrk1 := hreg ⟨k + 1, Nat.succ_lt_succ hk'⟩
      have hx1 := isValueOn_hybrid_of_local hp hps hst hT hba hcol hδ hδ₀ hw hclean hzone hιs hι
        (τ := τ k) (hτ k hk').1 (hτ k hk').2.1 (Φ := fun _ => Θ L)
        ((Θ L).contMDiff.comp contMDiff_snd) (fun _ _ => hΘfix L le_rfl)
        (fun u hu => by
          rw [← hKτ k hk' u]
          exact (hfam.2 u hu).comp_diffeomorph (Θ L))
        (by rw [← hKτ k hk' 0]; exact hrk)
        (by rw [← hKτ k hk' 1, hKstep k hk']; exact hrk1)
        hchart
        (isLocalFamilyOn_hybrid hps hst hba hcol hδ hδ₀ hw hι (hτ k hk').2.1 (C := C k)
          (fun y hy => image_mono Metric.ball_subset_closedBall
            (hUp _ (hsmall ⟨k, hk'⟩ ⟨y, hy, rfl⟩)))
          (by
            intro x σ
            have h2 := hor x σ
            simp only [hKτ k hk'] at h2
            exact h2))
        hxk
      refine isValueOn_hybrid_congr hps hst hba hcol hδ hδ₀ hw hw' hzone hιs hι
        (τ := τ k 1) (τ' := Tj (k + 1))
        (fun x => ((hτ k hk').1 x).comp (contDiff_const.prodMk contDiff_id))
        ((hτ k hk').2.1 1 hu1) (hTjs _) (hTj1 _) (hΘfix L le_rfl) ?_ ?_ hx1
      · rw [← hKτ k hk' 1]
        exact (hfam.2 1 hu1).comp_diffeomorph (Θ L)
      · rw [← hKτ k hk' 1, hKstep k hk', hKT (k + 1) hk]
  -- the other end
  have hxN := hmid N le_rfl
  have hTN : Tj N = fun _ _ => 1 := by simp only [hTj, lt_irrefl, if_false]
  rw [hTN] at hxN
  have h2 := hendreg 1 hu1 (Θ L) (hΘfix L le_rfl) (hkeep1 L le_rfl)
  exact IsValueOn.unique hp hps hst h2.1 h2.2.1 hxN (hends 1 hu1 x₁ hkeep1 hx₁ L le_rfl)

end Skein.RelFibred
