/-
Source, target and folding as maps between sets of strata.
-/
import Canon.Lemmas.TQFT.Defect.WallSides
import Canon.Lemmas.TQFT.Defect.StarFolding
import Canon.Geometry.Manifold.Stratified.Oriented.Cylinder

/-!
# Source, target and folding as maps

* `Cycle.map_injective`: an injective map is injective on cyclic lists.
* `existsUnique_sourceTarget`, `existsUnique_folding`: the incidences as maps between sets of
  strata.
* `Cylinder.prod_mem_strataOfDim`: a stratum times the interval is a stratum of the cylinder.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

universe u

theorem Cycle.map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Cycle.map f) := by
  intro a b
  induction a using Quotient.inductionOn' with
  | h l =>
    induction b using Quotient.inductionOn' with
    | h l' =>
      intro h
      obtain ⟨n, hn⟩ := Quotient.exact' (show Quotient.mk'' (l.map f) = Quotient.mk'' (l'.map f)
        from h)
      rw [← List.map_rotate] at hn
      exact Quotient.sound' ⟨n, List.map_injective_iff.2 hf hn⟩

namespace OrientedStratified

namespace Stratification

variable {X : Type u} [TopologicalSpace X] {S : Stratification halfSpace 3 X}

theorem existsUnique_sourceTarget (hS : S.IsAdmissible) (p : S.strataOfDim 2 × ℤˣ) :
    ∃! r : S.strataOfDim 3 × S.strataOfDim 3, S.IsSourceTarget p.2 p.1 r.1 r.2 := by
  obtain ⟨⟨β, γ⟩, h, huniq⟩ := existsUnique_isSourceTarget hS p.2 p.1.2
  refine ⟨(⟨β, h.2.1⟩, ⟨γ, h.2.2.1⟩), h, fun r hr => ?_⟩
  have h1 := huniq (r.1.1, r.2.1) hr
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))

theorem existsUnique_folding (hS : S.IsAdmissible) (s : S.strataOfDim 1) :
    ∃! w : S.strataOfDim 3 ⊕ Cycle (S.strataOfDim 2 × ℤˣ),
      S.IsFolding s (w.map Subtype.val (Cycle.map (Prod.map Subtype.val id))) := by
  obtain ⟨w, hw, huniq⟩ := existsUnique_isFolding hS s.2
  suffices ∃ v : S.strataOfDim 3 ⊕ Cycle (S.strataOfDim 2 × ℤˣ),
      v.map Subtype.val (Cycle.map (Prod.map Subtype.val id)) = w by
    obtain ⟨v, rfl⟩ := this
    exact ⟨v, hw, fun v' hv' => Sum.map_injective.2 ⟨Subtype.val_injective,
      Cycle.map_injective (Subtype.val_injective.prodMap Function.injective_id)⟩ (huniq _ hv')⟩
  obtain ⟨-, x, -, p, ε, η, e, -, h⟩ := hw
  rcases h with ⟨-, β, hβ, rfl, -⟩ | ⟨-, T, hT, rfl, -⟩
  · exact ⟨.inl ⟨β, hβ⟩, rfl⟩
  · refine ⟨.inr (loopWord ε η fun α => ⟨T α, hT α⟩), ?_⟩
    rw [Sum.map_inr]
    refine congrArg Sum.inr ?_
    simp only [loopWord]
    split_ifs
    · rw [Cycle.map_coe, List.map_ofFn]
      rfl
    · rw [Cycle.map_coe, List.map_reverse, List.map_ofFn]
      rfl

end Stratification

namespace Cylinder

variable {n : ℕ} (M : Mfd.{u} n)

theorem prod_mem_strataOfDim {j : ℕ} {T : Set M.carrier} (hT : T ∈ M.strat.strataOfDim j) :
    T ×ˢ (univ : Set unitInterval) ∈ (strat M).strataOfDim (j + 1) := by
  obtain ⟨x, hx, rfl⟩ := hT
  have hx' : (x, (0 : unitInterval)) ∈ (strat M).stratum (j + 1) :=
    (mem_stratum_iff M _ _).2 ⟨j, rfl, hx⟩
  refine ⟨(x, 0), hx', Subset.antisymm ?_ ?_⟩
  · refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.prod isPreconnected_univ)
      ⟨mem_connectedComponentIn hx, trivial⟩ fun p hp => (mem_stratum_iff M _ _).2
        ⟨j, rfl, connectedComponentIn_subset _ _ hp.1⟩
  · intro p hp
    refine ⟨?_, trivial⟩
    have hsub : Prod.fst '' connectedComponentIn ((strat M).stratum (j + 1)) (x, (0 : unitInterval))
        ⊆ M.strat.stratum j := by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨i, hi, hqi⟩ := (mem_stratum_iff M _ _).1 (connectedComponentIn_subset _ _ hq)
      rwa [Nat.succ_injective hi]
    exact (isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn)
      |>.subset_connectedComponentIn ⟨_, mem_connectedComponentIn hx', rfl⟩ hsub ⟨p, hp, rfl⟩

end Cylinder

end OrientedStratified
