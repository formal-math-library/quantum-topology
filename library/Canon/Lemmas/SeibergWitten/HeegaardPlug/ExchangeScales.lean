/-
The lines over fine fields can be exchanged.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierPlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExchangeScale

/-!
# The exchange over fine fields

Two lines over a fine field can exchange the fields in the handles, if the bound for the exchange in
the numbers of their strips is not small.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.exists_holds_isExchangeScale`: the scales of fine fields
  are fit for the exchange.
-/

open Filter SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **The lines over fine fields can be exchanged**, with one bound for all of them. -/
theorem IsAligning.exists_holds_isExchangeScale (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w) :
    ∃ E > 0, HoldsWithScale F w A P ν ε δ fun {_ _ _ _ _} s _ N => ∀ Z : StripSize g,
      N.IsStripSize s Z → E ≤ Z.exchange → N.IsExchangeScale s Z := by
  obtain ⟨K, hK, h⟩ := exists_exchange_le
  refine ⟨32 * K, by positivity, .of_isFlat ⟨156, 3, 1, one_pos,
    fun l d H a₀ a₁ b₁ hl hd hH hH' _ => ?_⟩⟩
  filter_upwards [hA.tendsto.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hε
  refine .of_forall fun M => .of_forall fun _ H' hr _ => ?_
  filter_upwards [eventually_ge_atTop (b₁ + l)] with B hB
  refine .of_forall fun η => ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ N _ Z hZ hE
  replace hμ : 0 < μ := hμ
  set s : FineScale w d := ⟨H, l, a₀, a₁, b₁, hH, M⟩
  obtain ⟨h1, h2⟩ := h s hH'
  have hε0 := hA.pos_left n
  have hc : 0 < 1 - 2 * ε n := by linarith
  obtain ⟨h3, h4⟩ := hA.barrierPlace_spec N s hl hw (by linarith) (by linarith) hμ
  have h5 := hH.add_le_tubeLength
  have h6 : K / μ ≤ Z.exchange / (8 * Z.r) := by
    rw [hZ.r_eq, div_le_div_iff₀ hμ (by positivity)]
    nlinarith
  refine ⟨hμ, ⟨hε0, hε.le⟩, hB, hZ, fun j r hr' => ?_, ?_, fun y => (h2 N hμ hB hr y).trans h6,
    fun x => (h1 _ _ x (by positivity)).trans (le_trans ?_ h6)⟩
  · rw [← h3 j]
    exact N.rayPlace_eq_add s hl hw (by linarith) (by linarith) (by linarith) j
  · rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ hμ]
    linarith
  · rw [mul_div_assoc']
    gcongr
    nlinarith

end SeibergWitten.HeegaardPlug
