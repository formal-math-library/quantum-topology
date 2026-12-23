/-
The monopoles of stretched manifolds from compactness and separation along sequences.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration
import Canon.Lemmas.SeibergWitten.Cylinder.GluedConfiguration.Moduli
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SobolevBound
import Canon.Lemmas.SeibergWitten.LinearizationFredholm.Operator

/-!
# The monopoles of a stretched manifold

Along a family of framed manifolds let finitely many configurations have fields of their own, with
bijections from the configurations of one field.  Let every sequence of monopoles of that field
have a subsequence whose images, after gauge, approach one of the configurations, let nearby
monopoles be gauge equivalent to nearby points of the slices, and let two of the configurations
near which there are monopoles with gauge equivalent preimages be the same.  These statements along
sequences give the uniform closeness and separation needed for the bijection of moduli spaces.  On stretched manifolds the
embedding in `L⁴` and the residual of glued configurations come for free.

## Main results

* `SeibergWitten.Cylinder.eventually_exists_gauge_near_of_seq`: closeness from compactness.
* `SeibergWitten.Cylinder.exists_separation_of_seq`: separation from limits.
* `SeibergWitten.Cylinder.eventually_exists_moduliList_of_seq`: the bijection.
* `SeibergWitten.Cylinder.IsCollar.eventually_exists_glued_moduliList`: on stretched manifolds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Filter Manifold Quaternion MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

section Family

variable {α ι : Type*} {l : Filter α} [l.IsCountablyGenerated]
  {e : α → Fin 3 → (x : M) → TangentSpace I x} {he : ∀ n, IsLocalFrameOn I E ∞ (e n) univ}
  {u : α → (x : M) → TangentSpace I x} {v : α → ι → (x : M) → TangentSpace I x}
  {η : α → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
  {Q : ∀ n, ι → (Configuration (he n) ≃ Configuration (he n))}
  {c : ∀ n, ι → Configuration (he n)}

/-- **Closeness from compactness along sequences**: if monopoles have subsequences approaching
the configurations after gauge and nearby monopoles can be moved into the slices, every
monopole is in the end gauge equivalent to a small point of one of the slices. -/
theorem eventually_exists_gauge_near_of_seq (hE : finrank ℝ E = 3)
    (hQm : ∀ n i m, IsMonopole (he n) (u n) (η n) m ↔ IsMonopole (he n) (v n i) (η n) (Q n i m))
    (hlim : ∀ (φ : ℕ → α) (m : ∀ k, Configuration (he (φ k))), Tendsto φ atTop l →
      (∀ k, IsMonopole (he (φ k)) (u (φ k)) (η (φ k)) (m k)) →
      ∃ (ψ : ℕ → ℕ) (i : ι) (g : ∀ k, Configuration (he (φ (ψ k)))), StrictMono ψ ∧
        (∀ k, GaugeEquivalent (he (φ (ψ k))) (v (φ (ψ k)) i) (Q (φ (ψ k)) i (m (ψ k))) (g k)) ∧
        Tendsto (fun k => ‖g k - c (φ (ψ k)) i‖) atTop (𝓝 0))
    (hslice : ∀ r > 0, ∃ ε > 0, ∀ᶠ n in l, ∀ i m, IsMonopole (he n) (v n i) (η n) m →
      ‖m - c n i‖ ≤ ε → ∃ h, ‖h‖ ≤ r ∧ IsInSlice (he n) (v n i) (c n i) h ∧
        GaugeEquivalent (he n) (v n i) m (c n i + h)) :
    ∀ r > 0, ∀ᶠ n in l, ∀ m, IsMonopole (he n) (u n) (η n) m → ∃ i, ∃ h, ‖h‖ ≤ r ∧
      IsInSlice (he n) (v n i) (c n i) h ∧
        GaugeEquivalent (he n) (v n i) (Q n i m) (c n i + h) := by
  intro r hr
  obtain ⟨ε, hε, hev⟩ := hslice r hr
  by_contra hbad
  obtain ⟨φ, hφ, hφbad⟩ :=
    exists_seq_forall_of_frequently ((not_eventually.1 hbad).and_eventually hev)
  have hex : ∀ k, ∃ m, IsMonopole (he (φ k)) (u (φ k)) (η (φ k)) m ∧ ∀ i h, ‖h‖ ≤ r →
      IsInSlice (he (φ k)) (v (φ k) i) (c (φ k) i) h →
        ¬GaugeEquivalent (he (φ k)) (v (φ k) i) (Q (φ k) i m) (c (φ k) i + h) := fun k => by
    have h := (hφbad k).1
    push Not at h
    exact h
  choose m hm hno using hex
  obtain ⟨ψ, i, g, -, hg, hgc⟩ := hlim φ m hφ hm
  obtain ⟨k, hk⟩ := (hgc.eventually (ge_mem_nhds hε)).exists
  obtain ⟨h, hh, hs, heq⟩ :=
    (hφbad (ψ k)).2 i (g k) (((hg k).isMonopole_iff hE).1 ((hQm _ i _).1 (hm _))) hk
  exact hno (ψ k) i h hh hs ((hg k).trans hE heq)

omit [T2Space M] [CompactSpace M] in
/-- **Separation from limits**: if configurations near which monopoles are asymptotically gauge
equivalent have the same index, the monopoles in their neighbourhoods of some size are separated
modulo gauge. -/
theorem exists_separation_of_seq
    (hsep : ∀ (φ : ℕ → α) (i j : ι) (h k : ∀ m, Configuration (he (φ m))), Tendsto φ atTop l →
      Tendsto (fun m => ‖h m‖) atTop (𝓝 0) → Tendsto (fun m => ‖k m‖) atTop (𝓝 0) →
      (∀ m, IsMonopole (he (φ m)) (v (φ m) i) (η (φ m)) (c (φ m) i + h m) ∧
        IsMonopole (he (φ m)) (v (φ m) j) (η (φ m)) (c (φ m) j + k m) ∧
        GaugeEquivalent (he (φ m)) (u (φ m)) ((Q (φ m) i).symm (c (φ m) i + h m))
          ((Q (φ m) j).symm (c (φ m) j + k m))) → i = j)
    [Finite ι] :
    ∃ δ > 0, ∀ᶠ n in l, ∀ i j (h k : Configuration (he n)), ‖h‖ ≤ δ → ‖k‖ ≤ δ →
      IsMonopole (he n) (v n i) (η n) (c n i + h) → IsMonopole (he n) (v n j) (η n) (c n j + k) →
      GaugeEquivalent (he n) (u n) ((Q n i).symm (c n i + h)) ((Q n j).symm (c n j + k)) →
      i = j := by
  by_contra hbad
  push Not at hbad
  obtain ⟨b, hb⟩ := l.exists_antitone_basis
  have hex : ∀ m : ℕ, ∃ n ∈ b m, ∃ (i j : ι) (h k : Configuration (he n)),
      ‖h‖ ≤ 1 / (m + 1 : ℝ) ∧ ‖k‖ ≤ 1 / (m + 1 : ℝ) ∧
        (IsMonopole (he n) (v n i) (η n) (c n i + h) ∧ IsMonopole (he n) (v n j) (η n) (c n j + k) ∧
          GaugeEquivalent (he n) (u n) ((Q n i).symm (c n i + h)) ((Q n j).symm (c n j + k))) ∧
        i ≠ j := fun m => by
    obtain ⟨n, ⟨i, j, h, k, h1, h2, h3, h4, h5, h6⟩, hnb⟩ :=
      ((hbad (1 / (m + 1 : ℝ)) Nat.one_div_pos_of_nat).and_eventually
        (hb.toHasBasis.mem_of_mem (i := m) trivial)).exists
    exact ⟨n, hnb, i, j, h, k, h1, h2, ⟨h3, h4, h5⟩, h6⟩
  choose φ hφb i j h k hh hk hg hne using hex
  have hφ : Tendsto φ atTop l := hb.tendsto hφb
  -- one pair of indices occurs infinitely often
  obtain ⟨⟨i₀, j₀⟩, hinf⟩ :=
    Finite.exists_infinite_fiber fun m => ((i m, j m) : ι × ι)
  have hset : {m | (i m, j m) = (i₀, j₀)}.Infinite := Set.infinite_coe_iff.1 hinf
  obtain ⟨ψ, hψ, hij⟩ := extraction_of_frequently_atTop
    (Nat.frequently_atTop_iff_infinite.2 hset)
  have hlim : Tendsto (fun m => 1 / ((ψ m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
  have hi : ∀ m, i (ψ m) = i₀ := fun m => (Prod.ext_iff.1 (hij m)).1
  have hj : ∀ m, j (ψ m) = j₀ := fun m => (Prod.ext_iff.1 (hij m)).2
  refine hne (ψ 0) ?_
  rw [hi, hj]
  refine hsep (φ ∘ ψ) i₀ j₀ (fun m => h (ψ m)) (fun m => k (ψ m))
    (hφ.comp hψ.tendsto_atTop) (squeeze_zero (fun _ => norm_nonneg _) (fun m => hh _) hlim)
    (squeeze_zero (fun _ => norm_nonneg _) (fun m => hk _) hlim) fun m => ?_
  have := hg (ψ m)
  rwa [hi, hj] at this

/-- **The bijection from statements along sequences.** -/
theorem eventually_exists_moduliList_of_seq [Finite ι] (hE : finrank ℝ E = 3)
    (hv : ∀ n i, ContMDiff I I.tangent ∞ (fun x => (⟨x, v n i x⟩ : TangentBundle I M)) ∧
      ∀ x, v n i x ≠ 0)
    (hη : ∀ n, MemLp (fun x => (fun k => η n x ![e n (k + 1) x, e n (k + 2) x] : Fin 3 → ℝ)) 2
      (frameVolume (e n)))
    (hcl : ∀ n, IsWeaklyClosed (e n) (η n))
    (hQm : ∀ n i m, IsMonopole (he n) (u n) (η n) m ↔ IsMonopole (he n) (v n i) (η n) (Q n i m))
    (hQg : ∀ n i m m', GaugeEquivalent (he n) (u n) m m' ↔
      GaugeEquivalent (he n) (v n i) (Q n i m) (Q n i m'))
    {c₀ S : ℝ} (hc₀ : 0 ≤ c₀) (hS0 : 0 ≤ S)
    (hS : ∀ n (J : ↥(frameSobolevJets V₈ (he n))),
      eLpNorm (fun y => (J.1 y).1) 4 (frameVolume (e n)) ≤ ENNReal.ofReal (S * ‖J‖))
    (hval : ∀ n i, MemLp (fun y => ((c n i).1 y).1) 4 (frameVolume (e n)))
    (hinv : ∀ i, ∀ᶠ n in l,
      ∀ T : ↥(frameSobolevJets V₈ (he n)) →L[ℝ] Lp TripleSpace 2 (frameVolume (e n)),
        (∀ J, T J =ᵐ[frameVolume (e n)] fun y => tripleEquiv
          (linearizationSymbol (he n) (v n i) y ((c n i).1 y).1.1 ((c n i).1 y).1.2 (J.1 y))) →
        Function.Bijective T ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T J‖)
    (hres : ∀ i, Tendsto (fun n => eLpNorm (fun y => seibergWittenAt (he n) (v n i) (η n) y
      ((c n i).1 y)) 2 (frameVolume (e n))) l (𝓝 0))
    (hlim : ∀ (φ : ℕ → α) (m : ∀ k, Configuration (he (φ k))), Tendsto φ atTop l →
      (∀ k, IsMonopole (he (φ k)) (u (φ k)) (η (φ k)) (m k)) →
      ∃ (ψ : ℕ → ℕ) (i : ι) (g : ∀ k, Configuration (he (φ (ψ k)))), StrictMono ψ ∧
        (∀ k, GaugeEquivalent (he (φ (ψ k))) (v (φ (ψ k)) i) (Q (φ (ψ k)) i (m (ψ k))) (g k)) ∧
        Tendsto (fun k => ‖g k - c (φ (ψ k)) i‖) atTop (𝓝 0))
    (hslice : ∀ r > 0, ∃ ε > 0, ∀ᶠ n in l, ∀ i m, IsMonopole (he n) (v n i) (η n) m →
      ‖m - c n i‖ ≤ ε → ∃ h, ‖h‖ ≤ r ∧ IsInSlice (he n) (v n i) (c n i) h ∧
        GaugeEquivalent (he n) (v n i) m (c n i + h))
    (hsep : ∀ (φ : ℕ → α) (i j : ι) (h k : ∀ m, Configuration (he (φ m))), Tendsto φ atTop l →
      Tendsto (fun m => ‖h m‖) atTop (𝓝 0) → Tendsto (fun m => ‖k m‖) atTop (𝓝 0) →
      (∀ m, IsMonopole (he (φ m)) (v (φ m) i) (η (φ m)) (c (φ m) i + h m) ∧
        IsMonopole (he (φ m)) (v (φ m) j) (η (φ m)) (c (φ m) j + k m) ∧
        GaugeEquivalent (he (φ m)) (u (φ m)) ((Q (φ m) i).symm (c (φ m) i + h m))
          ((Q (φ m) j).symm (c (φ m) j + k m))) → i = j)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in l, ∃ z : ι → Configuration (he n),
      (∀ i, ‖Q n i (z i) - c n i‖ ≤ r ∧ IsMonopole (he n) (u n) (η n) (z i) ∧
        IsInSlice (he n) (v n i) (c n i) (Q n i (z i) - c n i)) ∧
      ∀ m, IsMonopole (he n) (u n) (η n) m → ∃! i, GaugeEquivalent (he n) (u n) m (z i) := by
  obtain ⟨δ, hδ, hsep'⟩ := exists_separation_of_seq hsep
  have hclose := eventually_exists_gauge_near_of_seq hE hQm hlim hslice
  have hex : ∀ n i, ∃ T : ↥(frameSobolevJets V₈ (he n)) →L[ℝ]
      Lp TripleSpace 2 (frameVolume (e n)), ∀ J, T J =ᵐ[frameVolume (e n)] fun y => tripleEquiv
        (linearizationSymbol (he n) (v n i) y ((c n i).1 y).1.1 ((c n i).1 y).1.2 (J.1 y)) :=
    fun n i => ⟨linearizationL hE (he n) (hv n i) (hval n i).toLp, fun J => by
      filter_upwards [coeFn_linearizationL hE (he n) (hv n i) (hval n i).toLp J,
        (hval n i).coeFn_toLp] with y h1 h2
      rw [h1, h2]⟩
  choose T hT using hex
  -- restrict to the indices where the operators are invertible
  set P : Set α := {n | ∀ i, Function.Bijective (T n i) ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T n i J‖}
  have hP : P ∈ l := eventually_all.2 fun i => (hinv i).mono fun n hn => hn _ (hT n i)
  have hP' : range ((↑) : P → α) ∈ l := by rwa [Subtype.range_coe]
  rw [← map_comap_of_mem hP', eventually_map]
  exact eventually_exists_moduliList hE (fun n : P => hv n) (fun n => hη n) (fun n => hcl n)
    (fun n => hQm n) (fun n => hQg n) (fun n i => hT n i) (fun n i => (n.2 i).1.2) hc₀ hS0 (fun n i => (n.2 i).2) (fun n => hS n)
    (fun i => (hres i).comp tendsto_comap) hδ (hsep'.comap _)
    (fun r hr => (hclose r hr).comap _) hr

end Family

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N]
  {e₀ : Fin 3 → (x : M) → TangentSpace I x} {he₀ : IsLocalFrameOn I E ∞ e₀ univ}
  {u₀ : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}
  {e' : Fin 3 → (x : N) → TangentSpace I x} {he' : IsLocalFrameOn I E ∞ e' univ}

/-- **The monopoles of a stretched manifold**: glued configurations of finitely many monopoles
on the manifold with ends, of fields whose monopoles and gauge classes are those of one field,
are in bijection with the monopoles modulo gauge of this field. -/
theorem IsCollar.eventually_exists_glued_moduliList (hU : IsCollar he₀ u₀ U τ)
    (hE : finrank ℝ E = 3) {α ι : Type*} [Finite ι] {l : Filter α} [l.IsCountablyGenerated]
    {ρ : α → ℝ → ℝ} (hρ : ∀ n, IsNeckProfile (ρ n)) {u : α → (x : M) → TangentSpace I x}
    {v : α → ι → (x : M) → TangentSpace I x}
    (hv : ∀ n i, ContMDiff I I.tangent ∞ (fun x => (⟨x, v n i x⟩ : TangentBundle I M)) ∧
      ∀ x, v n i x ≠ 0)
    {η : α → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, MemLp (fun x => (fun k => η n x ![stretchFrame U τ (ρ n) e₀ (k + 1) x,
      stretchFrame U τ (ρ n) e₀ (k + 2) x] : Fin 3 → ℝ)) 2
        (frameVolume (stretchFrame U τ (ρ n) e₀)))
    (hcl : ∀ n, IsWeaklyClosed (stretchFrame U τ (ρ n) e₀) (η n))
    {Q : ∀ n, ι → (Configuration (hU.isLocalFrameOn_stretchFrame (hρ n)) ≃
      Configuration (hU.isLocalFrameOn_stretchFrame (hρ n)))}
    (hQm : ∀ n i m, IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) (η n) m ↔
      IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) (η n) (Q n i m))
    (hQg : ∀ n i m m', GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) m m' ↔
      GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) (Q n i m) (Q n i m'))
    {w : ι → (x : N) → TangentSpace I x}
    {η' : ι → (x : N) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {j : α → OpenPartialHomeomorph N M} {δ : α → ℝ} {χ : α → N → ℝ} {χ' : α → M → ℝ}
    {A : α → Set N}
    (hG : ∀ n i, IsGlueing (hU.isLocalFrameOn_stretchFrame (hρ n)) he' (v n i) (w i) (η n) (η' i)
      (j n) (δ n) (χ n) (χ' n) (A n))
    (hδ : Tendsto δ l (𝓝 0)) (hA : ∀ x, ∀ᶠ n in l, x ∉ A n)
    {R : ∀ n, ι → Configuration (hU.isLocalFrameOn_stretchFrame (hρ n))}
    {d : ι → Configuration he'} (hd4 : ∀ i, MemLp (fun x => ((d i).1 x).1) 4 (frameVolume e'))
    {c : ∀ n, ι → Configuration (hU.isLocalFrameOn_stretchFrame (hρ n))}
    (hc : ∀ n i, IsGlued (j n) (χ' n) (R n i) (d i) (c n i))
    (hR : ∀ n i, ∀ᵐ y ∂frameVolume (stretchFrame U τ (ρ n) e₀), χ' n y ≠ 1 →
      seibergWittenAt (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) (η n) y ((R n i).1 y) = 0)
    (hd : ∀ n i, ∀ᵐ x ∂frameVolume e', x ∈ (j n).source → χ n x ≠ 0 →
      seibergWittenAt he' (w i) (η' i) x ((R n i).1 (j n x) + (d i).1 x) = 0)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hinv : ∀ i, ∀ᶠ n in l,
      ∀ T : ↥(frameSobolevJets V₈ (hU.isLocalFrameOn_stretchFrame (hρ n))) →L[ℝ]
          Lp TripleSpace 2 (frameVolume (stretchFrame U τ (ρ n) e₀)),
        (∀ J, T J =ᵐ[frameVolume (stretchFrame U τ (ρ n) e₀)] fun y => tripleEquiv
          (linearizationSymbol (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) y
            ((c n i).1 y).1.1 ((c n i).1 y).1.2 (J.1 y))) →
        Function.Bijective T ∧ ∀ J, ‖J‖ ≤ c₀ * ‖T J‖)
    (hlim : ∀ (φ : ℕ → α)
      (m : ∀ k, Configuration (hU.isLocalFrameOn_stretchFrame (hρ (φ k)))), Tendsto φ atTop l →
      (∀ k, IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ (φ k))) (u (φ k)) (η (φ k)) (m k)) →
      ∃ (ψ : ℕ → ℕ) (i : ι)
        (g : ∀ k, Configuration (hU.isLocalFrameOn_stretchFrame (hρ (φ (ψ k))))), StrictMono ψ ∧
        (∀ k, GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (hρ (φ (ψ k)))) (v (φ (ψ k)) i)
          (Q (φ (ψ k)) i (m (ψ k))) (g k)) ∧
        Tendsto (fun k => ‖g k - c (φ (ψ k)) i‖) atTop (𝓝 0))
    (hslice : ∀ r > 0, ∃ ε > 0, ∀ᶠ n in l, ∀ i m,
      IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) (η n) m →
      ‖m - c n i‖ ≤ ε → ∃ h, ‖h‖ ≤ r ∧
        IsInSlice (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) (c n i) h ∧
        GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) m (c n i + h))
    (hsep : ∀ (φ : ℕ → α) (i i' : ι)
      (h k : ∀ m, Configuration (hU.isLocalFrameOn_stretchFrame (hρ (φ m)))), Tendsto φ atTop l →
      Tendsto (fun m => ‖h m‖) atTop (𝓝 0) → Tendsto (fun m => ‖k m‖) atTop (𝓝 0) →
      (∀ m, IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ (φ m))) (v (φ m) i) (η (φ m))
          (c (φ m) i + h m) ∧
        IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ (φ m))) (v (φ m) i') (η (φ m))
          (c (φ m) i' + k m) ∧
        GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (hρ (φ m))) (u (φ m))
          ((Q (φ m) i).symm (c (φ m) i + h m)) ((Q (φ m) i').symm (c (φ m) i' + k m))) → i = i')
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in l, ∃ z : ι → Configuration (hU.isLocalFrameOn_stretchFrame (hρ n)),
      (∀ i, ‖Q n i (z i) - c n i‖ ≤ r ∧
        IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) (η n) (z i) ∧
        IsInSlice (hU.isLocalFrameOn_stretchFrame (hρ n)) (v n i) (c n i)
          (Q n i (z i) - c n i)) ∧
      ∀ m, IsMonopole (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) (η n) m →
        ∃! i, GaugeEquivalent (hU.isLocalFrameOn_stretchFrame (hρ n)) (u n) m (z i) := by
  obtain ⟨S, hS0, hS⟩ := hU.exists_eLpNorm_four_le_stretchFrame (V := V₈) hE
  obtain ⟨S', -, hS'⟩ := hU.exists_eLpNorm_four_le_stretchFrame (V := C₇) hE
  refine eventually_exists_moduliList_of_seq hE hv hη hcl hQm hQg hc₀ hS0
    (fun n J => hS _ (hρ n) J)
    (fun n i => ⟨continuous_fst.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (c n i).1),
      (hS' _ (hρ n) (c n i)).trans_lt ENNReal.ofReal_lt_top⟩) hinv
    (fun i => ?_) hlim hslice hsep hr
  exact tendsto_eLpNorm_seibergWittenAt_glued (fun n => hG n i) (fun n => hc n i)
    (fun n => hR n i) (fun n => hd n i) (hd4 i) hδ hA

end SeibergWitten.Cylinder
