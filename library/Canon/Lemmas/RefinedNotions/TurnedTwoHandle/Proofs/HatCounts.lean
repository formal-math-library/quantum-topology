/-
Discs and triangles of the hat complexes for data near given ones.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.HatData

/-!
# Counts near data that are regular away from the basepoints

Let three paths and a family over the triangle on an admissible multi-diagram have regular discs and
triangles of low index as far as these avoid the basepoints.  Then all paths near them have their
hat differentials, and over any three such paths there is a regular family with their triangle map.

## Main results

* `RefinedNotions.eventually_hatDifferential_eq`: the paths.
* `RefinedNotions.eventually_exists_isFamilyOver`: the families.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherProofs.FloerNaturality
open FurtherProofs.ContactClass FurtherProofs.NeckTriangles
open scoped Manifold Topology ENNReal

noncomputable section

namespace RefinedNotions

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
  (Δ : MultiAnalyticData D) (hD : D.IsAdmissible)
include hD

/-- Near a path whose low discs without the basepoints are regular all paths have its hat
differential. -/
theorem eventually_hatDifferential_eq (hij : i ≠ j) {P : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hP' : IsLowHatRegular (D.pair i j hij) P) :
    ∀ᶠ R in nearPaths Δ hij P,
      (D.pair i j hij).hatDifferential R = (D.pair i j hij).hatDifferential P := by
  refine (FloerTheory.BorderedUniqueness.eventually_forall_finite_and_ncard_eq
    ((toBasedMultiData Δ).pairData i j hij) (p := 3) (by norm_num) ENNReal.ofNat_ne_top
    (hD.pair hij) hP (w := D.w) (fun m => ((toBasedMulti D).pair i j hij).w_notMem m) Subset.rfl
    fun x y ψ μ hμ hψ hψμ u hu hne => (hP' x y ψ μ hψ hψμ hμ u hu hne).2).mono fun R hR => ?_
  refine congrArg (Finsupp.linearCombination (ZMod 2)) (funext fun x => finsum_congr fun y =>
    congrArg (Finsupp.single y) (finsum_congr fun φ => ?_))
  split_ifs with h
  · exact congrArg Nat.cast (hR x y φ (fun m => (h.2.2 m).1) h.1).2
  · rfl

/-- **Over all paths near those of a family** whose low triangles without the basepoints are regular
there is a regular family with its triangle map. -/
theorem eventually_exists_isFamilyOver (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {P Q R : D.PathOn}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hQ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Q)
    (hR : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric R)
    (hP' : IsLowHatRegular (D.pair i j hij) P) (hQ' : IsLowHatRegular (D.pair j l hjl) Q)
    (hR' : IsLowHatRegular (D.pair i l hil) R) {K : D.FamilyOn} {T : ℝ} (hT : 1 ≤ T)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric P Q R T K) (hK' : IsHatRegularFamily D i j l K) :
    ∀ᶠ p in nearPaths Δ hij P ×ˢ nearPaths Δ hjl Q ×ˢ nearPaths Δ hil R, ∃ L,
      IsFamilyOver Δ i j l p.1 p.2.1 p.2.2 L ∧
        triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w L =
          triangleMap (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) D.w K := by
  by_contra hne
  have c₁ : (nearPaths Δ hij P).IsCountablyGenerated :=
    (Δ.pairData i j hij).isCountablyGenerated_nhdsWithin_isPath hP
  have c₂ : (nearPaths Δ hjl Q).IsCountablyGenerated :=
    (Δ.pairData j l hjl).isCountablyGenerated_nhdsWithin_isPath hQ
  have c₃ : (nearPaths Δ hil R).IsCountablyGenerated :=
    (Δ.pairData i l hil).isCountablyGenerated_nhdsWithin_isPath hR
  have hmem : ∀ᶠ p in nearPaths Δ hij P ×ˢ nearPaths Δ hjl Q ×ˢ nearPaths Δ hil R,
      (Δ.pairData i j hij).IsPath p.1 ∧ (Δ.pairData j l hjl).IsPath p.2.1 ∧
        (Δ.pairData i l hil).IsPath p.2.2 :=
    eventually_mem_nhdsWithin.prod_mk (eventually_mem_nhdsWithin.prod_mk eventually_mem_nhdsWithin)
  obtain ⟨p, hlim, hp⟩ :=
    exists_seq_forall_of_frequently ((not_eventually.1 hne).and_eventually hmem)
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  let J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    ![P, Q, R]
  let J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun n => ![(p n).1, (p n).2.1, (p n).2.2]
  have hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (J₀ k) := fun k => by fin_cases k <;> assumption
  have hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (J n k) := fun n k => by
    fin_cases k
    exacts [(hp n).2.1, (hp n).2.2.1, (hp n).2.2.2]
  have hlim' : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (J₀ k)) := fun k => by
    fin_cases k
    exacts [(tendsto_fst.comp hlim).mono_right nhdsWithin_le_nhds,
      ((tendsto_fst.comp tendsto_snd).comp hlim).mono_right nhdsWithin_le_nhds,
      ((tendsto_snd.comp tendsto_snd).comp hlim).mono_right nhdsWithin_le_nhds]
  obtain ⟨L, hL, hLlim⟩ := FloerTheory.BorderedUniqueness.exists_seq_tendsto_triangleFamily
    (hF i j).1 (hF j l).1 hT hJ₀ hK hJ hlim'
    fun n => holdsForGenericTriangleFamily_isFamilyOver Δ hij hjl hil (hJ n 0) (hJ n 1) (hJ n 2)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hL
  obtain ⟨n, hn⟩ := (FloerTheory.BorderedUniqueness.eventually_ncard_rigidTriangles_eq
    (toBasedMultiData Δ) (p := 3) (w := D.w) hij hjl hil (by norm_num) ENNReal.ofNat_ne_top hD
    (fun m h => (mem_iUnion.1 h).elim fun a => D.w_notMem m a) Subset.rfl hJ₀ hK hP'.exists_one_le
    hQ'.exists_one_le hR'.exists_one_le (Start := fun _ _ => True) (fun _ _ _ _ _ _ _ _ => id)
    (fun _ _ _ _ _ _ _ _ => id) (fun x y v c μ _ hμ hc hcμ u hu => hK' x y v c μ hc hcμ hμ u hu)
    (J := fun n => J (n + n₀)) (fun n => hJ _) (F := fun n => L (n + n₀))
    (fun n => (hn₀ _ le_add_self).1) (hLlim.comp (tendsto_add_atTop_nat n₀))
    ((hlim' 1).comp (tendsto_add_atTop_nat n₀))
    (Eventually.of_forall fun n x y v c _ hc _ _ => hc)).exists
  refine (hp (n + n₀)).1 ⟨L (n + n₀), (hn₀ _ le_add_self).2, ?_⟩
  refine congrArg (fun f => (Finsupp.linearCombination (ZMod 2) f).comp
    (finsuppTensorFinsupp' (ZMod 2) _ _).toLinearMap) (funext fun q => finsum_congr fun v => ?_)
  exact congrArg (fun k : ℕ => Finsupp.single v (k : ZMod 2)) (hn q.1 q.2 v trivial)

end RefinedNotions

end
