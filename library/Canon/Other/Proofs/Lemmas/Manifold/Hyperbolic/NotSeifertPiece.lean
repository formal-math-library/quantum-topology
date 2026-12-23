import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CommensurableClass
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.EssentialFibre
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.SeifertFibred.FibreClass

/-!
# A hyperbolic piece with a torus end forbids Seifert fibrations

Let a manifold contain an open piece that is hyperbolic of finite volume, injective on
fundamental groups and containing one of its torus ends. The longitude of some deep fibre would
be essential in the end, so in the piece, and commensurable with its conjugates there, which is
impossible.

## Main results

* `Canon.not_isSeifertFibred_of_hyperbolicPiece`
-/

noncomputable section

open Set Topology Function

namespace Canon

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]

/-- A manifold with a π₁-injective hyperbolic piece of finite volume around one of its torus ends
is not Seifert fibred. -/
theorem not_isSeifertFibred_of_hyperbolicPiece [ConnectedSpace M]
    (hM : manifoldInterior 3 M = univ) {v : ℝ} (hQ : HasHyperbolicVolume Q v) (i : C(Q, M))
    (hi : IsOpenEmbedding i) (hinj : ∀ x, Injective (FundamentalGroup.map i x))
    (e : C(Torus × Ioc (0 : ℝ) 1, Q)) (he : IsClosedEmbedding (i.comp e))
    (ho : IsOpen (i.comp e '' {x | (x.2 : ℝ) < 1})) : ¬IsSeifertFibred M := by
  rintro ⟨hMo, F, hF⟩
  have := hMo.1.t2Space
  have : Nonempty Q := ⟨e ((1, 1), ⟨1, by norm_num⟩)⟩
  have hQo := hMo.of_isOpenEmbedding hi
  have heQ : IsClosedEmbedding e :=
    ⟨IsEmbedding.of_comp e.continuous i.continuous he.isEmbedding, by
      rw [show range e = i ⁻¹' range (i.comp e) by
        rw [ContinuousMap.coe_comp, range_comp, hi.injective.preimage_image]]
      exact he.isClosed_range.preimage i.continuous⟩
  have hoQ : IsOpen (e '' {x | (x.2 : ℝ) < 1}) := by
    rw [show e '' {x | (x.2 : ℝ) < 1} = i ⁻¹' (i.comp e '' {x | (x.2 : ℝ) < 1}) by
      rw [ContinuousMap.coe_comp, image_comp, hi.injective.preimage_image]]
    exact ho.preimage i.continuous
  obtain ⟨p, k, φ, w, b, hk, hφ, hfib, hb, hne⟩ :=
    TorusEnd.exists_essential_turn hMo.1 hM hF (i.comp e) he ho
  set a : FundamentalGroup Q (e (b 1)) := FundamentalGroup.map e (b 1) (curveClass b)
  have ha : a = 1 := hQ.eq_one_of_commensurable_conj hQo fun g => by
    obtain ⟨n, hn, j, hj⟩ := hF.exists_pow_conj_eq_zpow hMo.1 hM hk hφ hfib ((i.comp e).comp b)
      hb (FundamentalGroup.map i (e (b 1)) g)
    refine ⟨n, hn, j, hinj _ ?_⟩
    have hclass : curveClass ((i.comp e).comp b) = FundamentalGroup.map i (e (b 1)) a :=
      (fundamentalGroup_map_comp (i.comp e) b _).trans (fundamentalGroup_map_comp i e _)
    rw [map_pow, map_mul, map_mul, map_inv, map_zpow, ← hclass]
    exact hj
  exact hne (hQ.injective_fundamentalGroupMap_torusEnd heQ hoQ (b 1) (ha.trans (map_one _).symm))

end Canon

end
