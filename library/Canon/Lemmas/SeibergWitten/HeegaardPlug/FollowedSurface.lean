/-
Rigid surfaces and the limits of solutions that follow them.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EqualClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuided
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedBounds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceClocks
import Canon.Lemmas.SeibergWitten.MovingPath.StaticZeroForm

/-!
# Limits of solutions along a rigid surface

We compare the data of a rigid surface with those of the field of the plug, in which the limits of
solutions are taken.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.eventually_eq_form`: the two-forms of the
  zeros.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.isStill_of_tendsto`: the ends.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.integral_clock_eq`: the clocks.
-/

open Complex Filter FloerAnalysis FloerAnalysis.GenericCurves HeegaardFloer Manifold MeasureTheory
open Metric MonopoleFloer Set SymmetricProductSpace Topology
open SeibergWitten.LargeField SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {C : ℕ → ℝ}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The edges of a disc tend to the points of its ends. -/
private theorem mem_points_of_tendsto [RiemannSurface S]
    {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) x y u)
    {f : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {G : ℝ → ExactField o} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
    (h : N.IsGuided K κ ℓ η (fun ζ => stripForm u (ζ.re, ζ.im)) G
      (fun j => (N.guide j (f j)).curve) V)
    (hf : ∀ j, IsEdge (zeroSign j) κ (2 * ℓ) C (ν j) (f j)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hμ : μ ∈ Ioo 0 ℓ) (hε : ε ∈ Ioo 0 (1 / 2)) (hδ : 0 < δ) (hd : 0 ≤ d)
    {l : Filter ℝ} {z : SymmetricProductSpace S g} (hz : l = atBot ∧ z = x ∨ l = atTop ∧ z = y)
    {x' : Fin g ⊕ Fin g → ℝ} (hx' : ∀ j, Tendsto (fun s => f j (s, 0)) l (𝓝 (x' j : ℂ)))
    (j : Fin g ⊕ Fin g) : P j (x' j) ∈ points z := by
  have hl : 0 < 1 - 2 * ε + 2 * μ := by linarith [hε.2, hμ.1]
  have h1 := N.tendsto_guide hμ.1 (by linarith [hμ.1, hμ.2] : μ < 2 * ℓ) hκ hδ hδ₀ (hP j).2 (hf j)
    (hz.imp And.left And.left) (hx' j) (t := 0) ⟨le_rfl, N.delay_pos hμ.1 hd j⟩
  rw [N.curve_guide hμ.1 j _ _ (by linarith [hμ.1])] at h1
  have h2 : ContinuousAt (P j) (x' j) := (hP j).1.contMDiffOn.continuousOn.continuousAt
    ((isOpen_lt continuous_im.abs continuous_const).mem_nhds (by simpa using hδ₀))
  have h3 : 1 / 2 + zeroSign j * (1 / 2 - ε + 0) ∈ Icc ε (1 - ε) := by
    rcases zeroSign_eq j with h3 | h3 <;> rw [h3] <;> constructor <;> linarith [hε.2]
  have h4 : Tendsto (fun s => narrowDisc ε μ (fun ζ => stripForm u (ζ.re, ζ.im))
      ⟨1 / 2 + zeroSign j * (1 / 2 - ε + 0), s⟩) l (𝓝 z) := by
    have h4 : Tendsto (fun s : ℝ => ((1 / 2 + zeroSign j * (1 / 2 - ε + 0) - (ε - μ)) /
        (1 - 2 * ε + 2 * μ), s / (1 - 2 * ε + 2 * μ))) l
          (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) := by
      refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 (.of_forall fun s =>
        ⟨⟨div_nonneg (by linarith [h3.1, hμ.1]) hl.le,
          (div_le_one hl).2 (by linarith [h3.2, hμ.1])⟩, trivial⟩)⟩
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [tendsto_id.atBot_div_const hl, tendsto_id.atTop_div_const hl]
    have h5 : Tendsto (stripForm u) (comap Prod.snd l ⊓ 𝓟 (Icc (0 : ℝ) 1 ×ˢ univ)) (𝓝 z) := by
      rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [GLUB.tendsto_stripForm_atBot hu, GLUB.tendsto_stripForm_atTop hu]
    refine (h5.comp h4).congr fun s => ?_
    simp [narrowDisc, -ofReal_sub, -ofReal_add]
  have : l.NeBot := by rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> infer_instance
  exact isClosed_setOf_snd_mem_points.mem_of_tendsto (h4.prodMk_nhds (h2.tendsto.comp h1))
    (.of_forall fun s => (h.points_eq j s 0 ⟨by linarith [hμ.1, hμ.2], le_rfl⟩ _).2 ⟨j, rfl, rfl⟩)

/-- **The edges end** at points of the ends of the disc, and the fields of the ends are guided by
these points. -/
theorem AlignedField.RigidSurface.isStill_of_tendsto [RiemannSurface S]
    {x : Fin 2 → SymmetricProductSpace S g}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    (hu : IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) (x 0) (x 1) u)
    {v : (y : M) → TangentSpace (𝓡 3) y} {G : Fin 2 → ExactField o} {y : SymmetricProductSpace S g}
    {k m n : ℕ} {δ₁ η₁ : ℝ} (R : N.RigidSurface K κ ℓ C η (fun ζ => stripForm u (ζ.re, ζ.im)) v
      (G 0) (G 1) y k m n δ₁ η₁) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hP : ∀ j, IsCollar (range (Sum.elim a b j)) w δ₀ (P j) ∧ IsSqueeze w δ₀ (P j) (ν j))
    (hκ : 0 < κ) (hμ : μ ∈ Ioo 0 ℓ) (hε : ε ∈ Ioo 0 (1 / 2)) (hδ : 0 < δ) (hd : 0 ≤ d) {i : Fin 2}
    {x' : Fin g ⊕ Fin g → ℝ}
    (hx' : ∀ j, Tendsto (fun s => R.edge j (s, 0)) (![atBot, atTop] i) (𝓝 (x' j : ℂ))) :
    (∀ j, P j (x' j) ∈ points (x i) ∧ |x' j| ≤ C 0) ∧ N.IsStill η x' (G i) := by
  have hi : (![atBot, atTop] i : Filter ℝ).NeBot := by
    fin_cases i
    exacts [atBot_neBot, atTop_neBot]
  refine ⟨fun j => ⟨?_, ?_⟩, ?_⟩
  · refine mem_points_of_tendsto hu (f := R.edge) (V := R.guide) (G := R.field)
      (funext R.curve_eq ▸ R.isGuided) R.isEdge hδ₀ hP hκ hμ hε hδ hd ?_ hx' j
    fin_cases i
    exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]
  · have h1 := le_of_tendsto (hx' j).norm (.of_forall fun s =>
      (R.isEdge j).norm_le s 0 ⟨by linarith [hμ.1, hμ.2], by linarith [hμ.1, hμ.2]⟩)
    rwa [norm_real] at h1
  · obtain ⟨x'', h1⟩ := R.exists_isStill
    obtain ⟨h2, h3⟩ := h1 i
    obtain rfl : x' = x'' i := funext fun j => ofReal_injective (tendsto_nhds_unique (hx' j) (h3 j))
    fin_cases i
    exacts [h2, h2]

end

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {C : ℕ → ℝ}

/-- **The two-forms of the zeros** are those of the plug off the set where its field moves. -/
theorem AlignedField.RigidSurface.eventually_eq_form [T2Space M] [CompactSpace M]
    {q : ℂ → SymmetricProductSpace S g} {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o}
    {x : SymmetricProductSpace S g} {k m n : ℕ} {δ₁ η₁ : ℝ}
    (R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁) (hA : IsClosed A) (hB : H.radius 0 < B)
    (hμ : 0 < μ) (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isFrame v))
    (hdir1 : ∀ y, direction N.isFrame v y ⬝ᵥ direction N.isFrame v y = 1) {Q : PathSequence o}
    (hQ : Q.direction = direction N.isFrame v) {A' : Set M} {D : ℝ} (h : IsFieldSequence F A' ε D Q)
    {z : ℕ → ℝ → MonopoleFloer.Field M} (hz : ∀ i, Q.path i = scaledPath (Q.strength i) (z i))
    {s : ℕ → ℝ} {τ : ℕ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ i, IsZeroForm N.isFrame v (fun t => R.perturbation (Q.strength i) (t + s i)) (z i)
      (τ i)) {l : Filter ℕ} (hl : l ≤ atTop) :
    ∀ᶠ i in l, ∀ p : ℝ × M, p.2 ∉ A → τ i p = Q.form i p := by
  have h1 : IsSameOn N.isFrame F.isFrame v (fun y => F.vector (direction N.isFrame v y) y) N.field
      F.field Aᶜ :=
    ⟨hA.isOpen_compl, fun y hy k => N.frame_eq y hy k, fun y _ => (direction_sum_smul F.isFrame
      (by simpa only [dotProduct, ← sq] using hdir1 y)).symm,
      fun y hy => (N.field_eq_of_notMem hA hB hy).1⟩
  filter_upwards [hl (Q.tendsto_strength.eventually_gt_atTop 0)] with i hi p hp
  have h2 := Q.isWindingForm i
  rw [h.field_eq i, hz i, hQ] at h2
  refine h1.eq_of_isZeroForm hdir hdir1 N.contMDiff (fun y hy => ?_)
    (w := fun t => stoppedField R.field G₁ G₂ (Real.log (Q.strength i) ^ 2) (t + s i))
    (fun t y hy => ?_) hi (hτ i) h2 hp
  · rw [(N.field_eq_of_notMem hA hB hy).1]
    exact (N.field_eq_of_notMem hA hB hy).2
  · exact R.isMovingField.stoppedField_mem (convex_singleton (N.field y)) isClosed_singleton
      (fun s => (R.isGuided.eventually_field_eq_of_notMem hμ hy).self_of_nhds s)
      (sq_nonneg (Real.log (Q.strength i))) _

open Classical in
/-- **The clocks** of the limits of two sequences show the same time, if the sequences have the same
means and the second limit is the disc. -/
theorem AlignedField.RigidSurface.integral_clock_eq [T2Space M] [CompactSpace M] [RiemannSurface S]
    (hD : IsPlugDiagram a b c T) {q : ℂ → SymmetricProductSpace S g}
    {v : (y : M) → TangentSpace (𝓡 3) y} {G₁ G₂ : ExactField o} {x : SymmetricProductSpace S g}
    {k m n : ℕ} {δ₁ η₁ : ℝ} (R : N.RigidSurface K κ ℓ C η q v G₁ G₂ x k m n δ₁ η₁)
    {Cl : Fin n → StripClock q (c.symm '' closedBall 0 1)} (hCl : R.HasClocks Cl) (hA : IsClosed A)
    (hdir1 : ∀ y, direction N.isFrame v y ⬝ᵥ direction N.isFrame v y = 1) (hε : ε ∈ Ioo 0 (1 / 4))
    (hμ : 0 < μ) {Q : Fin 2 → PathSequence o} (hQ : ∀ l, (Q l).direction = direction N.isFrame v)
    {A' : Set M} {D : ℝ} (h : ∀ l, IsFieldSequence F A' ε D (Q l)) {r : ℕ → ℝ}
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field M}
    (hz : ∀ l i, (Q l).path i = scaledPath (r i) (z l i))
    (hm : ∀ i j, curvatureMean N.isFrame v (R.weight j) (R.test j) (z 0 i) =
      curvatureMean N.isFrame v (R.weight j) (R.test j) (z 1 i))
    {N' : Fin 2 → ℂ → S → ℕ∞} {B' E' : Fin 2 → ℂ → ℂ → ℕ∞}
    (hL : ∀ l, HasFieldLimit (Q l) F ε (N' l) (B' l) (E' l)) {U : ℂ → SymmetricProductSpace S g}
    (hU : ∀ ζ : ℂ, ζ.re ∈ Ioo ε (1 - ε) → ∀ p ≠ c.symm 0, N' 0 ζ p = (points (U ζ)).count p ∧
      N' 1 ζ p = (points (narrowDisc ε μ q ζ)).count p) (i : Fin n)
    (hi : ∀ x ∈ tsupport (Cl i).re, (1 - 2 * ε + 2 * μ) * x + (ε - μ) ∈ Ioo ε (1 - ε)) :
    ∫ ζ : ℂ, (Cl i).re ζ.re * (Cl i).im ζ.im * ((points (U
        ((1 - 2 * ε + 2 * μ : ℝ) * ζ + (ε - μ : ℝ)))).map (Cl i).weight).sum =
      ∫ ζ : ℂ, (Cl i).re ζ.re * (Cl i).im ζ.im * ((points (q ζ)).map (Cl i).weight).sum := by
  obtain ⟨hw, θ, hθ, hθ'⟩ := hCl i
  refine HasFieldLimit.integral_clock_eq hD (h 0) (hL 0) (h 1) (hL 1) ((hQ 1).trans (hQ 0).symm) hε
    hμ hU (Cl i) rfl hi hθ' fun j => ?_
  have h1 (z : ℝ → MonopoleFloer.Field M) := F.curvatureMean_pageField hA (he := N.isFrame)
    (fun k y hy => N.frame_eq y hy k) hdir1 (h := θ) (fun y hy => hθ ▸
      image_eq_zero_of_notMem_tsupport fun h => (R.notMem_tsupport i y h).1 (.inl hy))
    (R.weight i) z
  have h2 := hm j i
  rw [hθ, h1, h1, hw] at h2
  rw [hQ, hz, hz]
  exact h2

end SeibergWitten.HeegaardPlug
