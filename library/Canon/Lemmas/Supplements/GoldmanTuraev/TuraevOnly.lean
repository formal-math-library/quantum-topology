/-
A special expansion that carries Turaev's cobracket but not the framed one.
-/
import Canon.Lemmas.GoldmanTuraev.Assembly.ExpansionOperations
import Canon.Lemmas.Supplements.GoldmanTuraev.SixLetters

/-!
# Turaev's cobracket without the framed one

On a disc with six holes some special expansion carries Turaev's cobracket to `δ^alg`, as far as
pairs of nonempty cyclic words see it, but does not carry the framed cobracket to `δ^alg`.

## Main results

* `Supplements.exists_carriesTuraev_not_carriesFramed`: the expansion.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace Supplements

open GoldmanTuraev KV

variable (K : Type*) [Field K] [CharZero K]

/-- **Turaev's cobracket only**: on a disc with six holes some special expansion carries Turaev's
cobracket to `δ^alg` but not the framed cobracket. -/
theorem exists_carriesTuraev_not_carriesFramed {P : PlanarSurface 6} {γ : Fin 6 → P.Pi}
    (hγ : P.IsStandardSystem γ) :
    ∃ (θ : P.Pi →* Ass K (Fin 6)) (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin 6)),
      IsSpecialExpansion γ θ ∧ IsInducedMap θ f ∧ CarriesTuraevCobracket γ θ f divCobracket ∧
        ¬CarriesFramedCobracket γ θ f divCobracket := by
  obtain ⟨u, hu, hsum, hT, hF⟩ := exists_tuple_six_letters K
  obtain ⟨θ, hθ, -, hfit⟩ := exists_isSpecialExpansion_tanExp hγ hu hsum
  obtain ⟨f, hf⟩ := exists_isInducedMap P.classOf_surjective θ
  obtain ⟨c, hc, hδ⟩ := exists_hasFormulas K hγ
  have key : ∀ cd, (∀ a, pairCoeff f cd (framedTuraevCobracket K P a) =
      divCobracket (extendLoops f a) cd) ↔ ∀ x, Finsupp.linearCombination K
        (fun p => transClass u p.1 cd.1 * transClass u p.2 cd.2) (Gap.classCobracket K x) =
          divCobracket (transClass u x) cd := fun cd =>
    pairCoeff_cobracket_iff hc.surjective (hc.apply_class hθ hfit hf) hc.cobracket cd
  refine ⟨θ, f, hθ, hf, ⟨hθ.isGroupLike, hf, ?_⟩, fun h => hF fun x => funext fun cd => ?_⟩
  · refine carriesModulo_of_transport hθ.isGroupLike hf
      (fun _ hz _ hcd => pairCoeff_eq_zero_of_mem_trivialPairs hf hz hcd)
      (fun _ hcd => wordLift_tmul_mem_trivialPairs γ hcd) fun x a ha cd hcd => ?_
    rw [hδ] at ha
    have hz := pairCoeff_eq_zero_of_mem_trivialPairs hf ((Submodule.Quotient.eq _).1 ha) hcd
    rw [map_sub, sub_eq_zero] at hz
    refine hz.trans ((key cd).2 (fun x => ?_) x)
    exact (linearCombination_transPair_apply u _ cd).symm.trans (hT x cd hcd.1 hcd.2)
  · exact (linearCombination_transPair_apply u _ cd).trans
      ((key cd).1 (fun a => h.pairCoeff_cobracket a cd) x)

end Supplements

end
