/-
The signs of monopoles on composites of continuations which have complex signs.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PairStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.FibreMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.CompositeSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.UnionSums

/-!
# Signs of composites and complex signs

Two four-manifolds are joined along longer and longer necks.  A monopole on the composite which is
near a matched pair of monopoles on the parts has the product of their signs, up to one sign for
each composite.  At complex linear limits complex signs multiply.  So this sign is the product of
the signs by which the orientations differ from the complex ones there.

## Main results

* `FurtherProofs.InstantonKnot.MultipliesAlong.of_isMultiple`: signs which differ by factors.
* `FurtherProofs.MonopoleKnot.SpincBundle.Continuation.signsMultiply_of_isComplexSign`
-/

open scoped Manifold ContDiff Topology
open Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι : Type*} {l : Filter ι} {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
  {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ : ι → ℤ}
  {𝒟 : ∀ i, Set (E i →L[ℝ] F i)} {σ τ : ∀ i, BorderFunction (E i) (F i)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)}
  {σ₁ τ₁ : BorderFunction E₁ F₁} {𝒟₂ : Set (E₂ →L[ℝ] F₂)} {σ₂ τ₂ : BorderFunction E₂ F₂}

/-- Signs which multiply also do so if they are changed by common factors. -/
theorem MultipliesAlong.of_isMultiple {c : ι → ℤ} {c₁ c₂ : ℤ}
    (h : MultipliesAlong l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hτ : ∀ i, IsMultiple (c i) (𝒟 i) (σ i) (τ i))
    (hτ₁ : IsMultiple c₁ 𝒟₁ σ₁ τ₁) (hτ₂ : IsMultiple c₂ 𝒟₂ σ₂ τ₂) (hc : ∀ i, c i * c i = 1)
    (hc₁ : c₁ * c₁ = 1) (hc₂ : c₂ * c₂ = 1) :
    MultipliesAlong l P (fun i => c i * (c₁ * c₂) * χ i) 𝒟 τ 𝒟₁ τ₁ 𝒟₂ τ₂ where
  toIsGlueingAlong := h.toIsGlueingAlong
  orients i := (h.orients i).of_isMultiple (hτ i) (hc i)
  orients_first := h.orients_first.of_isMultiple hτ₁ hc₁
  orients_second := h.orients_second.of_isMultiple hτ₂ hc₂
  exists_eq p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂ := by
    obtain ⟨ε, hε, e⟩ := h.exists_eq hS₁ hS₂ i₁ i₂
    obtain ⟨ε', hε', e'⟩ := h.isExhausting.exists_isInvertible_glued (isInvertible_together i₁ i₂)
    rw [corner_together] at e'
    refine ⟨min ε ε', lt_min hε hε', ?_⟩
    filter_upwards [e, e'] with i f f' T hT s
    rw [hτ i _ (by rwa [Pieces.corner_glued]) (f' T (s.mono (min_le_right _ _))),
      f T hT (s.mono (min_le_left _ _)), hτ₁ S₁ hS₁ i₁, hτ₂ S₂ hS₂ i₂]
    linear_combination -((-1) ^ (p₁ * (p₂ + q₂)) * c i * χ i * σ₁ S₁ * σ₂ S₂) *
      (c₂ * c₂ * hc₁ + hc₂)

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

theorem pairI_comp_pairI : pairI ∘L pairI = -.id ℝ PairSpace :=
  ContinuousLinearMap.ext pairI_pairI

namespace SpincBundle

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {A : S.pairs.jets →L[ℝ] S.pairs.jets}

/-- The complex structure in the frames of the manifold itself. -/
theorem IsPairI.jetValue_eq (hA : S.IsPairI 1 A) (u : S.pairs.jets) :
    S.pairs.jetValue (A u) = pairI.compLpL 2 T.volume (S.pairs.jetValue u) := by
  refine Lp.ext ?_
  filter_upwards [hA.coeFn_jetValue u, pairI.coeFn_compLpL (p := 2) (S.pairs.jetValue u)]
    with x h1 h2
  exact h1.trans ((DFunLike.congr_fun framePairI_one _).trans h2.symm)

end Structure

namespace Continuation

variable {E E' E'' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [I'.Boundaryless] [SigmaCompactSpace L]
  [T2Space L] [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [I''.Boundaryless] [SigmaCompactSpace R]
  [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {t : L → ℝ} {t' : R → ℝ} [I.Boundaryless]
  {M : ℕ → Type*} [∀ n, TopologicalSpace (M n)] [∀ n, ChartedSpace H (M n)]
  [∀ n, IsManifold I ∞ (M n)] [∀ n, MeasurableSpace (M n)] [∀ n, BorelSpace (M n)]
  [∀ n, SigmaCompactSpace (M n)] [∀ n, T2Space (M n)] {T : ∀ n, MetricFrame I (M n) 4}
  {S : ∀ n, SpincBundle (T n)} {r : ℕ → ℝ} {X : ∀ n, LongNeck T' t T'' t' (T n) (r n)}
  {N N' N'' : CountedDatum} {V' : S'.Continuation N N'} {V'' : S''.Continuation N' N''}
  {V : ∀ n, (S n).Continuation N N''}

set_option maxHeartbeats 1000000 in
/-- **Monopoles on composites** have the product of the signs of their parts and of the complex
signs of the continuations. -/
theorem signsMultiply_of_isComplexSign (hr : Tendsto r atTop atTop)
    (hX : ∀ n, IsNeckOf (X n) (S n) V'.swap V'') (hV : ∀ n, HasOuterEnds (X n) V'.swap V'' (V n))
    (hI' : ∀ u, S'.pairs.IsSmooth u → S'.pairs.IsSmooth fun x => pairI (u x))
    (hI'' : ∀ u, S''.pairs.IsSmooth u → S''.pairs.IsSmooth fun x => pairI (u x))
    {η' η'' : ℤˣ} {η : ℕ → ℤˣ} (hη' : V'.IsComplexSign η') (hη'' : V''.IsComplexSign η'')
    (hη : ∀ n, (V n).IsComplexSign (η n)) :
    SignsMultiply X V' V'' V fun n => η n * (η' * η'') := by
  obtain ⟨ρ', o', σ', e', c'⟩ := hη'
  obtain ⟨ρ'', o'', σ'', e'', c''⟩ := hη''
  choose ρ o σ e c using hη
  obtain ⟨χ, hχ, key⟩ := exists_multipliesAlong hr hX hV σ' σ'' σ
  have hI (n) (u) (hu : (S n).pairs.IsSmooth u) : (S n).pairs.IsSmooth fun x => pairI (u x) :=
    (X n).isSmooth_apply (isIdentification_pairs (hX n).isIdentification_plus_left)
      (isIdentification_pairs (hX n).isIdentification_plus_right) hI' hI'' hu
  obtain ⟨A', hA'⟩ := V'.exists_isPairI hI' 1
  obtain ⟨A'', hA''⟩ := V''.exists_isPairI hI'' 1
  choose A hA using fun n => (V n).exists_isPairI (hI n) 1
  obtain ⟨a⟩ : Nonempty N.ComplexTerm := inferInstance
  obtain ⟨b⟩ : Nonempty N'.ComplexTerm := inferInstance
  obtain ⟨d⟩ : Nonempty N''.ComplexTerm := inferInstance
  let x : ∀ k, (slices N N' k).ComplexTerm := Sum.rec (fun _ => a) fun _ => b
  let y : ∀ k, (slices N' N'' k).ComplexTerm := Sum.rec (fun _ => b) fun _ => d
  let w : ∀ k, (slices N N'' k).ComplexTerm := Sum.rec (fun _ => a) fun _ => d
  have m := key (fun k => .inr (x k)) (fun k => .inr (y k)) (fun k => .inr (w k)) rfl rfl rfl
  have g := m.toIsGlueingAlong
  have h𝒟 (n : ℕ) : ∀ B ∈ (V n).operators (fun k => .inr (w k)) 1,
      PropertyP.IsAlmostComplex (A n) (pairI.compLpL 2 (T n).volume) B :=
    fun _ => (V n).isAlmostComplex_of_mem_operators (hI n) (hA n)
  have h𝒟' : ∀ B ∈ V'.operators (fun k => .inr (x k)) 1,
      PropertyP.IsAlmostComplex A' (pairI.compLpL 2 T'.volume) B :=
    fun _ => V'.isAlmostComplex_of_mem_operators hI' hA'
  have h𝒟'' : ∀ B ∈ V''.operators (fun k => .inr (y k)) 1,
      PropertyP.IsAlmostComplex A'' (pairI.compLpL 2 T''.volume) B :=
    fun _ => V''.isAlmostComplex_of_mem_operators hI'' hA''
  have s := fun n : ℕ => (g.whole n).orients_complexSigns (hA n).comp_self
    (compLpL_comp_self pairI_comp_pairI) (h𝒟 n)
  have s' := g.first.orients_complexSigns hA'.comp_self (compLpL_comp_self pairI_comp_pairI) h𝒟'
  have s'' := g.second.orients_complexSigns hA''.comp_self (compLpL_comp_self pairI_comp_pairI)
    h𝒟''
  have m₁ := ({
    toIsGlueingAlong := g
    orients := s
    orients_first := s'
    orients_second := s''
    exists_eq := fun _ _ _ _ _ _ h₁ h₂ i₁ i₂ => by
      refine g.isExhausting.exists_complexSigns_eq ?_ (fun n => (hA n).comp_self)
        (fun _ => compLpL_comp_self pairI_comp_pairI) hA'.comp_self
        (compLpL_comp_self pairI_comp_pairI) hA''.comp_self (compLpL_comp_self pairI_comp_pairI)
        h𝒟 h𝒟' h𝒟'' _ _ h₁ h₂ i₁ i₂
      exact .of_forall fun n => (X n).isComplex_pieces pairI _ _ (hA n).jetValue_eq
        hA'.jetValue_eq hA''.jetValue_eq } : MultipliesAlong _ _ (fun _ => 1) _ _ _ _ _ _)
  have m₂ := m₁.of_isMultiple (fun n => c n w 1 (A n) (hA n)) (c' x 1 A' hA') (c'' y 1 A'' hA'')
    (fun _ => Int.units_coe_mul_self _) (Int.units_coe_mul_self _) (Int.units_coe_mul_self _)
  have h0 : σ'.parity (fun k => .inr (x k)) = 0 := (σ'.hasParity (fun k => .inr (x k)) 1).unique
    (hasParity_of_isAlmostComplex hA'.comp_self (compLpL_comp_self pairI_comp_pairI)
      fun _ => V'.isAlmostComplex_of_mem_operators hI' hA') m.first
  have h1 := m.eventuallyEq m₂
  simp only [h0, zero_mul, ZMod.val_zero, pow_zero, mul_one] at h1
  refine signsMultiply_of_multipliesAlong hX e' e'' e fun x y w hx hw hw' =>
    (key x y w hx hw hw').congr (h1.mono fun n hn => ?_)
  exact congrArg (· * _) (hn.trans (by push_cast; rfl))

end Continuation

end SpincBundle

end FurtherProofs.MonopoleKnot
