/-
The cores of a trivial union, and the factor `-2` of a trivial component at `A = -1`.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.CharacterRing.Inverse
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.TrivialKnot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Contractible

/-!
# The cores of a trivial union

The union of a framed link `L` with a trivial framed knot has the core curves of `L` and one
more, the centre line of the standard flat annulus in a coordinate ball.  This curve is the
image of a circle of `ℝ³` under a continuous map of `ℝ³`, so it is homotopic to a constant map
and is represented by the trivial element of the fundamental group.

Together with the second skein relation, `[L ⊔ O] = -(A² + A⁻²) [L]`, this gives one of the five
topological facts from which `Skein.exists_linearEquiv_groupSkeinAlgebra_of` derives the
isomorphism of the skein module at `A = -1` with the skein algebra of the fundamental group.

## Main results

* `Skein.IsTrivialUnion.exists_hasCores`: core curves of a trivial union.
* `Skein.IsTrivialUnion.hasCoreClasses`: core classes of a trivial union.
* `Skein.exists_hasCoreClasses_one_cons`: framed links with core classes `s` and `1, s` whose
  classes in the skein module differ by the factor `-(A² + A⁻²)`.
* `Skein.exists_hasCoreClasses_one_cons_neg_one`: the same at `A = -1` over `ℂ`, with the
  factor `-2`.
-/

open scoped Manifold ContDiff

namespace Skein

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Core curves of a trivial union.**  If `L'` is the union of the framed link `L` and a
trivial framed knot, then core curves of `L` together with one more curve `c₀`, which is
homotopic to a constant map, are core curves of `L'`. -/
theorem IsTrivialUnion.exists_hasCores {L L' : FramedLink I M} (h : IsTrivialUnion o L L')
    {k : ℕ} {c : Fin k → C(Circle, M)} (hc : L.HasCores c) :
    ∃ c₀ : C(Circle, M), c₀.Nullhomotopic ∧ L'.HasCores (Fin.cons c₀ c) := by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  obtain ⟨b, hb, hL, hcb⟩ := hc
  have hone := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hset : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hsub : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) ⊆ φ '' standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact Set.mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)
  have happ := hone.append hb ((hL ▸ hdisj).mono_left hsub)
  -- the centre line of the flat annulus, in `ℝ³` and in `M`
  let κ : C(Circle, EuclideanSpace ℝ (Fin 3)) := (isBandFamily_tiltedBand 0).coreLoop 0
  let Φ : C(EuclideanSpace ℝ (Fin 3), M) := ⟨φ, hφ.1.continuous⟩
  have hκ : (Φ.comp κ).Nullhomotopic :=
    ((id_nullhomotopic (EuclideanSpace ℝ (Fin 3))).comp_left κ).comp_right Φ
  have hΦκ : ∀ s : ℝ, Φ.comp κ (Circle.exp (2 * Real.pi * s)) = φ (tiltedBand 0 (s, 0)) :=
    fun s => congrArg φ ((isBandFamily_tiltedBand 0).coreLoop_exp 0 s)
  refine ⟨Φ.comp κ, hκ, ?_⟩
  have hcores : L'.HasCores (Fin.append (fun _ : Fin 1 => Φ.comp κ) c) := by
    refine ⟨_, happ, ?_, fun i s => ?_⟩
    · rw [hL', bandSet_append, hset, hL, Set.union_comm]
    · induction i using Fin.addCases with
      | left i => rw [Fin.append_left, Fin.append_left]; exact hΦκ s
      | right j => rw [Fin.append_right, Fin.append_right]; exact hcb j s
  have hre := hcores.reindex (finCongr (add_comm k 1))
  have hfun : (fun i => Fin.append (fun _ : Fin 1 => Φ.comp κ) c (finCongr (add_comm k 1) i)) =
      Fin.cons (Φ.comp κ) c := by
    funext i
    induction i using Fin.cases with
    | zero =>
      have h0 : finCongr (add_comm k 1) 0 = Fin.castAdd k (0 : Fin 1) := Fin.ext rfl
      rw [h0, Fin.append_left, Fin.cons_zero]
    | succ j =>
      have hj : finCongr (add_comm k 1) j.succ = Fin.natAdd 1 j :=
        Fin.ext (by simp [add_comm])
      rw [hj, Fin.append_right, Fin.cons_succ]
  rwa [hfun] at hre

/-- **Core classes of a trivial union.**  In a path connected manifold, if `L'` is the union of
the framed link `L` and a trivial framed knot and `L` has the core classes `s`, then `L'` has
the core classes `1, s`. -/
theorem IsTrivialUnion.hasCoreClasses [PathConnectedSpace M] {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') {x : M} {s : Multiset (FundamentalGroup M x)}
    (hs : L.HasCoreClasses x s) : L'.HasCoreClasses x (1 ::ₘ s) := by
  obtain ⟨k, c, γ, hc, hγ, rfl⟩ := hs
  obtain ⟨c₀, hc₀, hc'⟩ := h.exists_hasCores hc
  refine ⟨k + 1, Fin.cons c₀ c, Fin.cons 1 γ, hc', fun i => ?_, ?_⟩
  · induction i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_zero]
      exact FundamentalGroup.representsLoop_one_iff.2 ⟨PathConnectedSpace.joined _ _, hc₀⟩
    | succ j => rw [Fin.cons_succ, Fin.cons_succ]; exact hγ j
  · rw [Fin.univ_val_map, Fin.univ_val_map, List.ofFn_cons, Multiset.cons_coe]

/-- **A trivial component.**  In a connected Hausdorff oriented manifold of dimension three in
which every finite family of elements of the fundamental group is represented by the core
curves of a framed link, every multiset `s` of elements of the fundamental group has framed
links `L`, `L'` with core classes `s` and `1, s` such that `[L'] = -(A² + A⁻²) [L]` in the skein
module. -/
theorem exists_hasCoreClasses_one_cons [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R]
    (A : Rˣ) (x : M)
    (hreal : ∀ (k : ℕ) (γ : Fin k → FundamentalGroup M x),
      ∃ (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c ∧
        ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (s : Multiset (FundamentalGroup M x)) :
    ∃ L L' : FramedLink I M, L.HasCoreClasses x s ∧ L'.HasCoreClasses x (1 ::ₘ s) ∧
      SkeinModule.mk o R A L' =
        -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk o R A L) := by
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨y, hy⟩ := (I.dense_interior (M := M)).nonempty
  obtain ⟨L, hL⟩ := FramedLink.exists_hasCoreClasses hreal s
  obtain ⟨L', hL', hmk⟩ := SkeinModule.exists_isTrivialUnion_mk o R A hE L hy
  exact ⟨L, L', hL, hL'.hasCoreClasses hL, hmk⟩

/-- **A trivial component at `A = -1`.**  In the setting of
`Skein.exists_hasCoreClasses_one_cons`, over `ℂ` at `A = -1` the classes of the two framed links
differ by the factor `-2`. -/
theorem exists_hasCoreClasses_one_cons_neg_one [T2Space M] [ConnectedSpace M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) (x : M)
    (hreal : ∀ (k : ℕ) (γ : Fin k → FundamentalGroup M x),
      ∃ (L : FramedLink I M) (c : Fin k → C(Circle, M)), L.HasCores c ∧
        ∀ i, FundamentalGroup.RepresentsLoop (γ i) (c i))
    (s : Multiset (FundamentalGroup M x)) :
    ∃ L L' : FramedLink I M, L.HasCoreClasses x s ∧ L'.HasCoreClasses x (1 ::ₘ s) ∧
      SkeinModule.mk o ℂ (-1) L' = -(2 : ℂ) • SkeinModule.mk o ℂ (-1) L := by
  obtain ⟨L, L', hL, hL', hmk⟩ := exists_hasCoreClasses_one_cons o hE ℂ (-1) x hreal s
  refine ⟨L, L', hL, hL', ?_⟩
  rw [hmk, neg_smul]
  norm_num

end Skein
