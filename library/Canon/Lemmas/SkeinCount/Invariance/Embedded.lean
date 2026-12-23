/-
Lemmas only: the local term at a transverse embedding.
-/
import Canon.Lemmas.SkeinCount.Invariance.Term

/-!
# The local term at a transverse embedding

Where the boundary class and the linking number of the nearby transverse embeddings are constant,
a local sum `w` of weights gives the local term `w z^(-χ) a^k L`
(`SkeinsOnBranes.WeightedScheme.HasLocalWeight.hasLocalTerm`).
-/

open Set Filter Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.WeightedScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B}

/-- The local term at a curve near which the transverse embeddings have one boundary class and
one linking number: the sum of their weights times the monomial of these values. -/
theorem HasLocalWeight.hasLocalTermWith {k : S.Param → S.Point → ℤ} {γ : ℝ → S.Param}
    (hγ : Continuous γ) {T : Set ℝ} {t₀ : ℝ} {c : S.Point} {w K : ℤ} {L₀ : OrientedLinkClass IM M}
    (hw : S.HasLocalWeight γ T t₀ c w)
    (hstab : ∀ᶠ p in 𝓝 (S.time (γ t₀), c), ∀ l, S.time l = p.1 → p.2 ∈ S.moduli l →
      (S.curve p.2).IsEmbedded → (S.curve p.2).IsTransverse B p.1 →
      k l p.2 = K ∧
        ∀ L, (S.curve p.2).HasLink B p.1 L → L = L₀) :
    S.HasLocalTermWith k γ T t₀ {c} (Finsupp.single L₀
      (HahnSeries.single (-(S.curve c).smoothedEuler) (w • framing M K))) := by
  intro V hV hcV
  obtain ⟨I, hI, W, hW, hIW⟩ := mem_nhds_prod_iff.1 hstab
  obtain ⟨U, hU, hcU, hUV, -, hev⟩ := hw (V ∩ W ∩
      {c' | (S.curve c').smoothedEuler = (S.curve c).smoothedEuler})
    (inter_mem (inter_mem (hV.mem_nhds (hcV rfl)) hW)
      (S.hasCurveTopology.1.eventually_eq c))
  refine ⟨U, hU, singleton_subset_iff.2 hcU, fun x hx => (hUV hx).1.1, ?_⟩
  have hs : ∀ᶠ t in 𝓝[T] t₀, S.time (γ t) ∈ I :=
    mem_nhdsWithin_of_mem_nhds ((S.continuous_time.comp hγ).continuousAt.preimage_mem_nhds hI)
  filter_upwards [hev, hs] with t ⟨hfin, hsum⟩ htI link hlink
  refine ⟨hfin, ?_⟩
  have key : ∀ x ∈ U ∩ S.moduli (γ t),
      k (γ t) x = K ∧
        ∀ L, (S.curve x).HasLink B (S.time (γ t)) L → L = L₀ := fun x hx =>
    hIW (mk_mem_prod htI (hUV hx.1).1.2) (γ t) rfl hx.2 (hlink x hx).1 (hlink x hx).2.1
  rw [S.finsum_termWith_eq_single hfin (fun x hx => (hUV hx.1).2) (fun x hx => (key x hx).1)
    (fun x hx => (key x hx).2 _ (hlink x hx).2.2) hsum]
  convert Submodule.zero_mem _
  exact sub_self (Finsupp.single L₀ _)

/-- The local term at a curve near which the transverse embeddings have one boundary class and
one linking number. -/
theorem HasLocalWeight.hasLocalTerm {γ : ℝ → S.Param} (hγ : Continuous γ) {T : Set ℝ} {t₀ : ℝ}
    {c : S.Point} {w k : ℤ} {L₀ : OrientedLinkClass IM M} (hw : S.HasLocalWeight γ T t₀ c w)
    (hstab : ∀ᶠ p in 𝓝 (S.time (γ t₀), c), ∀ l, S.time l = p.1 → p.2 ∈ S.moduli l →
      (S.curve p.2).IsEmbedded → (S.curve p.2).IsTransverse B p.1 →
      (S.curve p.2).chainNumber B p.1 = k ∧
        ∀ L, (S.curve p.2).HasLink B p.1 L → L = L₀) :
    S.HasLocalTerm γ T t₀ {c} (Finsupp.single L₀
      (HahnSeries.single (-(S.curve c).smoothedEuler) (w • framing M k))) :=
  hw.hasLocalTermWith (k := fun l c => (S.curve c).chainNumber B (S.time l)) hγ
    (hstab.mono fun p hp l hl => by simpa only [hl] using hp l hl)

end SkeinsOnBranes.WeightedScheme

end
