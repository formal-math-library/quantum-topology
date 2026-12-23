/-
Maps of the covering given on the lifted pieces.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.PieceLifts
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.Homotopy.Lifting

/-!
# Gluing maps on lifted pieces

Lifts of one map through a local homeomorphism, given on every lifted piece, fit together when
they agree at one point of each hexagon and of each triangle.  A map of the universal cover that
commutes with the deck transformations and whose map of the base has compact preimages of
convergent sequences is a homeomorphism.

## Main results

* `FundamentalShadowLink.PieceLift.exists_glue`.
* `exists_homeomorph_of_equivariant`.
-/

noncomputable section

open Set Topology Filter

namespace FundamentalShadowLink.PieceLift

variable {g : ℕ} {D : FundamentalShadowLink g} {E E' Z : Type*} [TopologicalSpace E]
  [TopologicalSpace E'] [T2Space E'] [TopologicalSpace Z] {p : E → D.Complement}

/-- **Gluing.**  Lifts `Φ L` of `G` through `dev` that agree at a point of each hexagon and of each
triangle fit together. -/
theorem exists_glue (hp : IsCoveringMap p) {dev : E' → Z} (hdev : IsLocalHomeomorph dev)
    (G : E → Z) (Φ : D.PieceLift p → C(OpenPiece, E'))
    (hΦ : ∀ L q, dev (Φ L q) = G (L.toMap q))
    (hhex : ∀ L j, ∃ q ∈ hexagon j, Φ (hexFlip hp L j) q = Φ L q)
    (htri : ∀ L i, ∃ q ∈ triangle i,
      Φ (cross hp L i) (permPiece (D.gluing (L.vertex, i)) q) = Φ L q) :
    ∃ F : E → E', Continuous F ∧ (∀ L q, F (L.toMap q) = Φ L q) ∧ ∀ e, dev (F e) = G e := by
  have hsep : IsSeparatedMap dev := fun x y _ hne => t2_separation hne
  have hex : ∀ L j, EqOn (Φ (hexFlip hp L j)) (Φ L) (hexagon j) := fun L j => by
    obtain ⟨q, hq, he⟩ := hhex L j
    refine hsep.eqOn_of_comp_eqOn hdev.isLocallyInjective (isPreconnected_hexagon j)
      (Φ _).continuous.continuousOn (Φ L).continuous.continuousOn (fun r hr => ?_) hq he
    show dev _ = dev _
    rw [hΦ, hΦ, hexFlip_toMap hp hr]
  have tri : ∀ L i, EqOn (fun q => Φ (cross hp L i) (permPiece (D.gluing (L.vertex, i)) q)) (Φ L)
      (triangle i) := fun L i => by
    obtain ⟨q, hq, he⟩ := htri L i
    refine hsep.eqOn_of_comp_eqOn hdev.isLocallyInjective (isPreconnected_triangle i)
      ((Φ _).comp (permPiece _)).continuous.continuousOn (Φ L).continuous.continuousOn
      (fun r hr => ?_) hq he
    show dev _ = dev _
    rw [hΦ, hΦ, cross_toMap hp hr]
  choose Lof qof hof using fun e => exists_toMap_eq hp e
  have hwell : ∀ L q, Φ (Lof (L.toMap q)) (qof (L.toMap q)) = Φ L q := fun L q => by
    rcases neighbours hp (hof (L.toMap q)).symm with
      ⟨hL, hq⟩ | ⟨j, hj, hL, hq⟩ | ⟨i, hi, hq, hL | ⟨j, hj, hL⟩⟩
    · rw [hL, hq]
    · rw [hL, hq]; exact hex L j hj
    · rw [hL, hq]; exact tri L i hi
    · rw [hL, hq, hex _ _ (permPiece_mem_hexagon hj)]
      exact tri L i hi
  refine ⟨fun e => Φ (Lof e) (qof e), (continuous_iff hp).2 fun L => ?_, hwell, fun e => ?_⟩
  · exact (Φ L).continuous.congr fun q => (hwell L q).symm
  · rw [hΦ, hof]

end FundamentalShadowLink.PieceLift

/-- A local homeomorphism of the universal cover that commutes with the deck transformations is a
homeomorphism when sequences whose images downstairs converge have convergent subsequences. -/
theorem exists_homeomorph_of_equivariant {E M : Type*} [TopologicalSpace E] [MetricSpace M]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → M}
    (hp : IsCoveringMap p) (hpsurj : Function.Surjective p) {F : E → E} (hF : IsLocalHomeomorph F)
    (heq : ∀ φ : E ≃ₜ E, p ∘ φ = p → ∀ e, F (φ e) = φ (F e))
    (hprop : ∀ (e : ℕ → E) (y : M), Tendsto (fun n => p (F (e n))) atTop (𝓝 y) →
      ∃ (x : M) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => p (e (φ n))) atTop (𝓝 x)) :
    IsHomeomorph F := by
  choose s hs using hpsurj
  have hdown : ∀ e, p (F (s (p e))) = p (F e) := fun e => by
    obtain ⟨φ, hφ, hφe⟩ := hp.exists_homeomorph_of_simplyConnected hp e (s (p e)) (hs (p e)).symm
    rw [← hφe, heq φ hφ, ← Function.comp_apply (f := p), hφ]
  let f : M → M := fun x => p (F (s x))
  have hf : ∀ e, f (p e) = p (F e) := hdown
  have hfp : f ∘ p = p ∘ F := funext hf
  have hfl : IsLocalHomeomorph f := by
    refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 ?_
    have := (hp.isLocalHomeomorph.comp hF)
    exact IsLocalHomeomorphOn.of_comp_right
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 (hfp ▸ this))
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hp.isLocalHomeomorph) |>.mono
        (fun x _ => ⟨s x, trivial, hs x⟩)
  have hseq : ∀ (u : ℕ → M) (y : M), Tendsto (fun n => f (u n)) atTop (𝓝 y) →
      ∃ (x : M) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => u (φ n)) atTop (𝓝 x) := fun u y hu => by
    obtain ⟨x, φ, hφ, hx⟩ := hprop (fun n => s (u n)) y hu
    exact ⟨x, φ, hφ, by simpa only [hs] using hx⟩
  have hclosed : IsClosedMap f := fun C hC => by
    refine isSeqClosed_iff_isClosed.1 fun v y hv hy => ?_
    choose u huC hu using hv
    obtain ⟨x, φ, hφ, hx⟩ := hseq u y (by simpa only [hu] using hy)
    refine ⟨x, hC.mem_of_tendsto hx (Eventually.of_forall fun n => huC _), ?_⟩
    exact tendsto_nhds_unique ((hfl.continuous.tendsto x).comp hx)
      (by simpa only [Function.comp_def, hu] using hy.comp hφ.tendsto_atTop)
  have hfin : ∀ y, (f ⁻¹' {y}).Finite := fun y => by
    have hcpt : IsCompact (f ⁻¹' {y}) := IsSeqCompact.isCompact fun u hu => by
      obtain ⟨x, φ, hφ, hx⟩ := hseq u y (by simp [show ∀ n, f (u n) = y from hu])
      exact ⟨x, (isClosed_singleton.preimage hfl.continuous).mem_of_tendsto hx
        (Eventually.of_forall fun n => hu _), φ, hφ, hx⟩
    refine hcpt.finite (IsDiscrete.of_openPartialHomeomorph f subset_rfl fun e _ => ?_)
    obtain ⟨φ, he, hφ⟩ := hfl e
    exact ⟨φ, he, hφ.symm⟩
  have hfc : IsCoveringMap f := isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => hfin y)
      ((isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.1 hfl).mono (subset_univ _)))
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  obtain ⟨G₁, ⟨hG₁0, hG₁⟩, -⟩ := hfc.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ (F e₀)
    (p e₀) (hf e₀)
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := hp.existsUnique_continuousMap_lifts G₁ (F e₀) e₀ hG₁0.symm
  have hFG : F ∘ G = id := hp.eq_of_comp_eq (hF.continuous.comp G.continuous) continuous_id
    (funext fun x => by
      show p (F (G x)) = p x
      rw [← hf, show p (G x) = G₁ x from congrFun hG x]
      exact congrFun hG₁ x) (F e₀) (by simp [hG0])
  have hG₁F : G₁ ∘ F = p := hfc.eq_of_comp_eq (G₁.continuous.comp hF.continuous) hp.continuous
    (funext fun x => by
      show f (G₁ (F x)) = f (p x)
      rw [hf]
      exact congrFun hG₁ (F x)) e₀ hG₁0
  have hGF : G ∘ F = id := hp.eq_of_comp_eq (G.continuous.comp hF.continuous) continuous_id
    (funext fun x => (congrFun hG (F x)).trans (congrFun hG₁F x)) e₀ hG0
  exact (Homeomorph.mk ⟨F, G, congrFun hGF, congrFun hFG⟩ hF.continuous G.continuous).isHomeomorph
