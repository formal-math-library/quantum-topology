import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Weights
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphPoint
import Canon.Lemmas.SatakeTheory.PointWindow.RationalLoops

/-!
# Points of a fixed level, translated far in the dominant chamber

Every loop is a product `u t^l a` of a loop `u` in the unipotent radical, a power of the coordinate
and an arc.  For loops of a fixed level finitely many `l` occur, and the functions on the unipotent
radical have poles of bounded order at `u`.  So for a cocharacter `m` far in the dominant chamber
the loop `t^m u t^(-m)` is an arc.

## Main results

* `HopfAlgebra.BorelTorus.exists_eq_mul_loopPoint_mul`: the decomposition of these loops.
* `HopfAlgebra.BorelTorus.exists_loopPoint_mul_eq_arcLoop`: their translates.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LaurentSeries PositiveGradedBialgebra
open Multiplicative (ofAdd)

namespace SatakeTheory.OneLabel

open HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- Functions have poles of bounded order on the loops of a fixed level. -/
theorem exists_mem_degreeGE (a : H) : ∃ D : ℕ, ∀ g : LoopGroup k H k, HasLevel ρ N g →
    g.val.ofConv a ∈ degreeGE (-(D : ℤ)) := by
  have ha : a ∈ Algebra.adjoin k _ := ρ.generates ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    obtain ⟨j, a, b, rfl | rfl⟩ := ha
    · exact ⟨N, fun g hg => hg.1 j a b⟩
    · refine ⟨N, fun g hg => ?_⟩
      rw [← MatrixRealisation.inv_apply]
      exact hg.2 j a b
  | algebraMap r =>
    refine ⟨0, fun g _ => ?_⟩
    rw [AlgHom.commutes, Nat.cast_zero, neg_zero]
    exact algebraMap_mem_degreeGE r
  | add a b _ _ ha hb =>
    obtain ⟨D, hD⟩ := ha
    obtain ⟨D', hD'⟩ := hb
    refine ⟨max D D', fun g hg => ?_⟩
    rw [map_add]
    exact add_mem (degreeGE_anti (by omega) (hD g hg)) (degreeGE_anti (by omega) (hD' g hg))
  | mul a b _ _ ha hb =>
    obtain ⟨D, hD⟩ := ha
    obtain ⟨D', hD'⟩ := hb
    refine ⟨D + D', fun g hg => ?_⟩
    rw [map_mul]
    exact degreeGE_anti (by omega) (mul_mem_degreeGE (hD g hg) (hD' g hg))

end SatakeTheory.OneLabel

namespace HopfAlgebra.BorelTorus

open SatakeTheory.OneLabel

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  (hH : IsReductive k H) [ConnectedSpace (PrimeSpectrum H)] (ρ : MatrixRealisation k H) (N : ℕ)

include hH

/-- **The Iwasawa decomposition of loops of a fixed level.** -/
theorem exists_eq_mul_loopPoint_mul : ∃ S : Set (X →+ ℤ), S.Finite ∧ ∀ g : LoopGroup k H k,
    HasLevel ρ N g → ∃ l ∈ S, ∃ (u : LoopGroup k H k) (a : ArcGroup k H k),
      (∀ b ∈ P.radical, u.val.ofConv b = 0) ∧ HasLevel ρ (N + N) u ∧
        g = u * P.loopPoint l * ArcGroup.toLoopGroup k H k a := by
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, hlpos, -, hrad, -, -⟩ := P.exists_cellDatum hH
  obtain ⟨n, _, V, -, hband, -⟩ := ρ.exists_windowModel D.torus
  refine ⟨{l | ∀ i, V.exps l i ∈ Set.Icc (-(N : ℤ)) N}, ?_, fun g hg => ?_⟩
  · exact ((Set.Finite.pi fun _ : Fin n => Set.finite_Icc (-(N : ℤ)) N).preimage
      (V.exps_injective b hsurj).injOn).subset fun l hl i _ => hl i
  obtain ⟨u, hu, l, a, rfl⟩ := D.exists_loopUnipotent_mul b g
  have h1 := (hband _ _).2 (hasLevel_iff_isBounded.1 hg)
  rw [(V.lattice_eq_iff (g' := u * D.tpow (ofAdd l))).2 ⟨a⁻¹, by simp [mul_assoc]⟩] at h1
  have h2 := V.exps_bound_of_inBand b hu h1
  refine ⟨l, h2, u, a, ?_, ?_, by rw [loopPoint_eq_tpow hev htor]⟩
  · rw [hrad]
    exact (D.setOf_radicalIdeal_eq_loopUnipotent F htor b hlpos).superset hu
  · have h3 : HasLevel ρ N (D.tpow (ofAdd l)) := hasLevel_iff_isBounded.2 ((hband _ _).1 (by
      rw [V.lattice_tpow]
      exact inBand_monomial h2))
    have h4 := HasLevel.mul (R := .of k k) (hasLevel_iff_isBounded.2 ((hband _ _).1 h1))
      ⟨h3.2, by rw [inv_inv]; exact h3.1⟩
    rwa [mul_inv_cancel_right] at h4

/-- **Points of a fixed level, translated far in the dominant chamber.** -/
theorem exists_loopPoint_mul_eq_arcLoop [Algebra.FinitePresentation k H]
    [P.radical.IsHopfIdeal k] : ∃ d : ℤ, ∀ m : X →+ ℤ, (∀ α ∈ P.positiveRoots, d ≤ m α) →
      ∀ g : LoopGroup k H k, HasLevel ρ N g →
        ∃ l : X →+ ℤ, loopQuotientPoint k H (.of k k) g ∈ P.semiInfiniteOrbit l ∧
          P.IsDominant (m + l) ∧ ∃ n a, P.loopPoint m * g =
            P.arcLoop (R := .of k k) (m + l) n * ArcGroup.toLoopGroup k H k a := by
  classical
  obtain ⟨S, hS, hS'⟩ := exists_eq_mul_loopPoint_mul (P := P) hH ρ N
  obtain ⟨deg, I, _, G, hA, hdeg⟩ := P.exists_generators_radical hH
  choose f hf using fun i => Ideal.Quotient.mk_surjective (G.elem i)
  choose D hD using fun i => exists_mem_degreeGE ρ (N + N) (f i)
  obtain ⟨d, hd⟩ := ((Set.finite_range fun i => (D i : ℤ)).union
    (hS.image2 (fun (l : X →+ ℤ) α => -l α) P.finite_positiveRoots)).bddAbove
  refine ⟨d, fun m hm g hg => ?_⟩
  obtain ⟨l, hl, u, a, hu, hu', rfl⟩ := hS' g hg
  refine ⟨l, ⟨u, hu, loopQuotientPoint_ground_eq_iff.2 ⟨a, by simp [mul_assoc]⟩⟩,
    fun α hα => ?_, ?_⟩
  · have h1 := hd (.inr (Set.mem_image2_of_mem hl hα))
    have h2 := hm α hα
    simp only [AddMonoidHom.add_apply] at h1 ⊢
    omega
  obtain ⟨u, rfl⟩ := exists_subgroupPoints_eq P.radical hu
  -- the conjugate of `u` by `t^m` is an arc
  let v := (CharacterAction.conjugation P.isNormalised_radical).act (loopCharacter k m) u
  have ht (m : X →+ ℤ) : pointsMap k H (mapCoeffAlgHom (Algebra.ofId k k)) (P.loopPoint m) =
      P.loopPoint m := rfl
  have hv : subgroupPoints P.radical v = P.loopPoint m * subgroupPoints P.radical u *
      (P.loopPoint m)⁻¹ := by
    rw [← ht, P.map_loopPoint (R := .of k k)]
    exact CharacterAction.subgroupPoints_act P.isNormalised_radical _ u
  have h1 (i : I) : G.coord v i ∈ degreeGE 0 := by
    have h2 : G.coord v i = HahnSeries.single (m (G.degree i)) 1 * G.coord u i := by
      simp only [v]
      rw [CharacterAction.act_eq_scale _ G hA, G.coord_scale]
      rfl
    have h3 : G.coord u i ∈ degreeGE (-(D i : ℤ)) := by
      have h4 := hD i _ hu'
      rwa [subgroupPoints_apply, hf] at h4
    rw [h2]
    refine degreeGE_anti ?_ (mul_mem_degreeGE (single_mem_degreeGE _ _) h3)
    have h5 := hd (.inl (Set.mem_range_self i))
    have h6 := hm _ (hdeg i)
    omega
  choose p hp using fun i => mem_degreeGE_zero_iff.1 (h1 i)
  have hn : ArcGroup.toLoopGroup k H k (subgroupPoints P.radical ((G.pointsEquiv hA).symm p)) =
      subgroupPoints P.radical v := by
    refine (pointsMap_subgroupPoints P.radical (ofPowerSeriesAlgHom k k) _).trans (congrArg _ ?_)
    refine G.ext_coord hA fun i => ?_
    rw [G.coord_pointsMap, G.coord_pointsEquiv_symm, hp]
  refine ⟨(G.pointsEquiv hA).symm p, a, ?_⟩
  rw [arcLoop, hn, hv, ht, loopPoint_add]
  group

end HopfAlgebra.BorelTorus

end
