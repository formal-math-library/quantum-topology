/-
The fundamental cycle modulo two of a space of flags.
-/
import Canon.Lemmas.Links5.Proofs.FlagSpace
import Canon.Lemmas.SingularHomology.Reflection
import Canon.Lemmas.TopManifold.ModTwoFundamental.Constancy

/-!
# The fundamental cycle modulo two of a space of flags

If every face of the simplices of a space of flags lies in two simplices, then the boundary of the
sum of all simplices is even.  A point inside a simplex lies in no other one, so the local class of
the sum there is the generator.  If the space is a manifold, then the local class is different from
zero at every point.

## Main definitions

* `Links5.FlagSpace.simplex`: the simplex of a flag.
* `Links5.FlagSpace.flagChain`: the sum of the simplices of all flags.

## Main results

* `Links5.FlagSpace.isModTwoCycle_flagChain`
* `Links5.FlagSpace.modTwoClass_flagChain_ne_zero`
-/

open AlgebraicTopology Set Topology

noncomputable section

namespace Links5

/-- A sum whose terms are equal in pairs is even. -/
theorem exists_sum_eq_two_zsmul {ι M : Type*} [Fintype ι] [AddCommGroup M] {e : Equiv.Perm ι}
    (he : ∀ x, e (e x) = x) (hne : ∀ x, e x ≠ x) {f : ι → M} (hf : ∀ x, f (e x) = f x) :
    ∃ b, ∑ x, f x = (2 : ℤ) • b := by
  let N : AddSubgroup M := (zsmulAddGroupHom (2 : ℤ)).range
  have h : ∑ x, QuotientAddGroup.mk' N (f x) = 0 := by
    refine Finset.sum_involution (fun x _ => e x) (fun x _ => ?_) (fun x _ _ => hne x)
      (fun _ _ => Finset.mem_univ _) fun x _ => he x
    rw [hf, ← map_add, ← two_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨f x, rfl⟩
  rw [← map_sum] at h
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
  exact ⟨b, hb.symm⟩

namespace FlagSpace

variable {X : Type} {n : ℕ}

/-- The simplex of a flag. -/
def simplex (s : Fin (n + 1) → Equiv.Perm X) (x : X) :
    C(stdSimplex ℝ (Fin (n + 1)), FlagSpace s) :=
  ⟨point s x, continuous_point x⟩

/-- The simplex of a flag is embedded. -/
theorem isEmbedding_simplex (s : Fin (n + 1) → Equiv.Perm X) (x : X) :
    IsEmbedding (simplex s x) :=
  have : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ _)
  ((continuous_point x).isClosedEmbedding fun _ _ h => (point_eq_point_iff.1 h).1).isEmbedding

/-- The simplex of a flag is a neighbourhood of the points inside it. -/
theorem range_simplex_mem_nhds (s : Fin (n + 1) → Equiv.Perm X) (x : X)
    {z : stdSimplex ℝ (Fin (n + 1))} (hz : ∀ i, z.1 i ≠ 0) :
    range (simplex s x) ∈ 𝓝 (simplex s x z) := by
  refine Filter.mem_of_superset ((isOpen_star z.1 x).mem_nhds (point_mem_star x z)) ?_
  rintro p ⟨y, hp, hy, -⟩
  obtain rfl := hy.eq_of_forall_ne hz
  exact ⟨_, hp.symm⟩

variable [Fintype X]

/-- The sum of the simplices of all flags. -/
def flagChain (s : Fin (n + 1) → Equiv.Perm X) : singularChain (FlagSpace s) n :=
  ∑ x, Finsupp.single (SingularSimplex.ofMap (simplex s x)) 1

variable {s : Fin (n + 2) → Equiv.Perm X}

/-- If every flag has neighbours, then the sum of the simplices is a cycle modulo two. -/
theorem isModTwoCycle_flagChain (hs : ∀ i x, s i (s i x) = x) (hne : ∀ i x, s i x ≠ x)
    (S : Set (FlagSpace s)) : IsModTwoCycle S (flagChain s) := by
  let f : Fin (n + 2) → X → singularChain (FlagSpace s) n := fun i x =>
    Finsupp.single (SingularSimplex.ofMap ((simplex s x).comp
      ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩)) 1
  have hf : ∀ i x, f i (s i x) = f i x := fun i x => by
    refine congrArg (fun g => Finsupp.single (SingularSimplex.ofMap g) (1 : ℤ)) ?_
    ext z
    exact point_step (stdFace_apply_self i z) x
  choose b hb using fun i => exists_sum_eq_two_zsmul (hs i) (hne i) (hf i)
  refine ⟨∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • b i, 0, zero_mem _, ?_⟩
  rw [add_zero, Finset.smul_sum, singularChainBoundary, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm, ← hb, LinearMap.smul_apply, flagChain, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, SingularSimplex.δ_ofMap]

/-- The local class of the sum of the simplices at a point inside one of them. -/
theorem modTwoClass_flagChain_of_forall_ne (hs : ∀ i x, s i (s i x) = x) (hne : ∀ i x, s i x ≠ x)
    (x : X) {b : stdSimplex ℝ (Fin (n + 2))} (hb : ∀ i, b.1 i ≠ 0) :
    modTwoClass {simplex s x b}ᶜ (n + 1) (flagChain s) =
      relativeHomology.ofSimplex (ZMod 2) univ {simplex s x b}ᶜ (subset_univ _) (n + 1)
        (simplex s x) := by
  classical
  let r : singularChain (FlagSpace s) (n + 1) :=
    ∑ y ∈ Finset.univ.erase x, Finsupp.single (SingularSimplex.ofMap (simplex s y)) 1
  have hr : r ∈ singularChainsIn (FlagSpace s) {simplex s x b}ᶜ (n + 1) :=
    sum_mem fun y hy => by
      rw [mem_singularChainsIn_iff]
      intro σ hσ t
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
      rw [SingularSimplex.toMap_ofMap]
      intro e
      obtain ⟨rfl, h⟩ := point_eq_point_iff.1 (mem_singleton_iff.1 e)
      exact (Finset.mem_erase.1 hy).1 (h.eq_of_forall_ne hb)
  have hr' : IsModTwoCycle {simplex s x b}ᶜ r :=
    ⟨0, _, singularChainBoundary_mem_singularChainsIn (n := n + 1) hr, by simp⟩
  have h2 : flagChain s - r = Finsupp.single (SingularSimplex.ofMap (simplex s x)) 1 := by
    rw [sub_eq_iff_eq_add, flagChain, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have h3 := modTwoClass_sub (isModTwoCycle_flagChain hs hne _) hr'
  rwa [modTwoClass_eq_zero_of_mem hr, sub_zero, h2, modTwoClass_single, eq_comm] at h3

/-- **The sum of the simplices of a manifold is a fundamental cycle modulo two**: its local class is
different from zero at every point. -/
theorem modTwoClass_flagChain_ne_zero
    (hM : TopManifold.IsTopologicalManifold (n + 1) (FlagSpace s))
    (hs : ∀ i x, s i (s i x) = x) (hne : ∀ i x, s i x ≠ x) (p : FlagSpace s) :
    modTwoClass {p}ᶜ (n + 1) (flagChain s) ≠ 0 := by
  obtain ⟨b, hb, hloc⟩ :=
    relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds_of_commRing.{0, 0} (ZMod 2) n
  intro hp
  obtain ⟨x, z, rfl⟩ := exists_point p
  have hx : IsPreconnected (range (simplex s x)) := isPreconnected_range (simplex s x).continuous
  have h0 : modTwoClass {simplex s x b}ᶜ (n + 1) (flagChain s) = 0 :=
    hx.subset_isClopen (TopManifold.isClopen_setOf_modTwoClass_eq_zero hM
      (isModTwoCycle_flagChain hs hne _)) ⟨_, ⟨z, rfl⟩, hp⟩ ⟨b, rfl⟩
  rw [modTwoClass_flagChain_of_forall_ne hs hne x hb] at h0
  refine zero_ne_one ((hloc (simplex s x) (isEmbedding_simplex s x)
    (range_simplex_mem_nhds s x hb)).1 (a₁ := 0) (a₂ := 1) ?_)
  simp [h0]

end FlagSpace

end Links5
