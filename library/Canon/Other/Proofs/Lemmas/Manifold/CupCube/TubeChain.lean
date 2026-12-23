import Canon.Other.Proofs.Lemmas.Manifold.Chart.SimplexModTwo
import Canon.Other.Proofs.Lemmas.Manifold.ModTwoFundamentalClass
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwoCocycle

/-!
# A chain round the core of a tube

In a tube `g : ℝ × ℂ → M` of period one the product of a triangle about `0` and the circle is a
chain of six straight simplices. Its boundary misses the core, and modulo two it is not null at a
point of the core inside one of them.

## Main results

* `Canon.IsCoverTubeFamily.isCycleAway_tubeChain`
* `Canon.IsCoverTubeFamily.not_isNullAwayMod_two_tubeChain`
-/

noncomputable section

open Set Module
open scoped Topology

namespace Canon

variable {M : Type} [TopologicalSpace M]

/-- Disjoint tubes of period one in the first variable, injective modulo the period. -/
structure IsCoverTubeFamily {ι : Type*} (g : ι → C(ℝ × ℂ, M)) : Prop where
  periodic : ∀ i t z, g i (t + 1, z) = g i (t, z)
  isOpenMap : ∀ i, IsOpenMap (g i)
  eq_imp : ∀ i j p q, g i p = g j q → i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k

/-- The cores of a family of tubes. -/
def coverTubeCores {ι : Type*} (g : ι → C(ℝ × ℂ, M)) : Set M :=
  ⋃ i, range fun t : ℝ => g i (t, 0)

namespace TubeChain

/-- The corners of a triangle with centroid `0`. -/
def corner : Fin 3 → ℂ := ![Complex.I, -1 - Complex.I, 1]

/-- The corners over the height `s` and `s + 1/2` of the three simplices of a prism. -/
def vertices (s : ℝ) : Fin 3 → Fin 4 → ℝ × ℂ :=
  ![![(s, corner 0), (s + 1 / 2, corner 0), (s + 1 / 2, corner 1), (s + 1 / 2, corner 2)],
    ![(s, corner 0), (s, corner 1), (s + 1 / 2, corner 1), (s + 1 / 2, corner 2)],
    ![(s, corner 0), (s, corner 1), (s, corner 2), (s + 1 / 2, corner 2)]]

/-- The simplices of a prism in the tube. -/
def prismPiece (f : C(ℝ × ℂ, M)) (s : ℝ) (i : Fin 3) : SingularSimplex M 3 :=
  f.comp (straightSimplex (vertices s i))

/-- The triangle of the tube over the height `s`. -/
def disc (f : C(ℝ × ℂ, M)) (s : ℝ) : SingularSimplex M 2 :=
  f.comp (straightSimplex fun k => (s, corner k))

/-- The prism over the height `s`, of height one half. -/
def prism (f : C(ℝ × ℂ, M)) (s : ℝ) : singularChains M 3 :=
  (prismPiece f s 0).toChain - (prismPiece f s 1).toChain + (prismPiece f s 2).toChain

/-- The chain round the tube: two prisms of height one half. -/
def tubeChain (f : C(ℝ × ℂ, M)) : singularChains M 3 :=
  prism f 0 + prism f (1 / 2)

/-- A convex combination of two of the corners is not zero. -/
theorem combination_ne_zero (a b : Fin 3) {u v : ℝ} (huv : u + v = 1) :
    u • corner a + v • corner b ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases a <;> fin_cases b <;> simp [corner] at hre him <;> linarith

/-- A straight simplex over two of the corners misses the core. -/
theorem straightSimplex_snd_ne_zero {n : ℕ} {v : Fin (n + 1) → ℝ × ℂ} (a b : Fin 3)
    (h : ∀ k, (v k).2 = corner a ∨ (v k).2 = corner b) (t : stdSimplex ℝ (Fin (n + 1))) :
    (straightSimplex v t).2 ≠ 0 := by
  classical
  let p : Fin (n + 1) → Prop := fun k => (v k).2 = corner a
  have e : (straightSimplex v t).2 =
      (∑ k ∈ Finset.univ.filter p, t k) • corner a +
        (∑ k ∈ Finset.univ.filter (¬p ·), t k) • corner b := by
    rw [straightSimplex_apply, Prod.snd_sum, ← Finset.sum_filter_add_sum_filter_not _ p,
      Finset.sum_smul, Finset.sum_smul]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k hk => ?_)
      (Finset.sum_congr rfl fun k hk => ?_)
    · show t k • (v k).2 = _
      rw [(Finset.mem_filter.1 hk).2]
    · show t k • (v k).2 = _
      rw [(h k).resolve_left (Finset.mem_filter.1 hk).2]
  rw [e]
  exact combination_ne_zero a b ((Finset.sum_filter_add_sum_filter_not _ p _).trans t.2.2)

/-- The face of a straight simplex in a map. -/
theorem face_comp_straightSimplex {n : ℕ} (f : C(ℝ × ℂ, M)) (v : Fin (n + 2) → ℝ × ℂ)
    (i : Fin (n + 2)) :
    SingularSimplex.face (f.comp (straightSimplex v) : SingularSimplex M (n + 1)) i =
      f.comp (straightSimplex (v ∘ i.succAbove)) := by
  rw [SingularSimplex.face, ContinuousMap.comp_assoc]
  exact congrArg f.comp (ContinuousMap.ext fun t => (straightSimplex_comp v i.succAbove t).symm)

end TubeChain

open TubeChain

variable {ι : Type*} {g : ι → C(ℝ × ℂ, M)}

/-- A point of a tube is off the cores exactly when its second coordinate is not zero. -/
theorem IsCoverTubeFamily.notMem_coverTubeCores (hg : IsCoverTubeFamily g) {i : ι} {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) :
    g i p ∉ coverTubeCores g := fun h => by
  obtain ⟨j, s, e⟩ := mem_iUnion.1 h
  exact hp (hg.eq_imp _ _ _ _ e).2.1.symm

/-- The boundary of the chain round a tube misses all cores. -/
theorem IsCoverTubeFamily.isCycleAway_tubeChain (hg : IsCoverTubeFamily g) (i : ι) :
    IsCycleAway (coverTubeCores g) (tubeChain (g i)) := by
  have off : ∀ (v : Fin 3 → ℝ × ℂ) (a b : Fin 3), (∀ k, (v k).2 = corner a ∨ (v k).2 = corner b) →
      SingularSimplex.toChain (n := 2) ((g i).comp (straightSimplex v)) ∈
        chainsWithin (coverTubeCores g)ᶜ 2 := fun v a b h => toChain_mem_chainsOf (by
    rintro _ ⟨t, rfl⟩
    exact hg.notMem_coverTubeCores (straightSimplex_snd_ne_zero a b h t))
  have hb : ∀ s : ℝ, singularBoundary M 2 (prism (g i) s) -
      ((disc (g i) (s + 1 / 2)).toChain - (disc (g i) s).toChain) ∈
        chainsWithin (coverTubeCores g)ᶜ 2 := fun s => by
    simp only [prism, map_add, map_sub, singularBoundary_toChain, Nat.reduceAdd, Fin.sum_univ_four,
      prismPiece,
      face_comp_straightSimplex]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, show ((-1 : ℤ)) ^ 2 = 1 by norm_num,
      show ((-1 : ℤ)) ^ 3 = -1 by norm_num]
    have top : vertices s 0 ∘ (0 : Fin 4).succAbove = fun k => (s + 1 / 2, corner k) := by
      ext1 k; fin_cases k <;> rfl
    have bottom : vertices s 2 ∘ (3 : Fin 4).succAbove = fun k => (s, corner k) := by
      ext1 k; fin_cases k <;> rfl
    have mid₁ : vertices s 1 ∘ (1 : Fin 4).succAbove = vertices s 0 ∘ (1 : Fin 4).succAbove := by
      ext1 k; fin_cases k <;> rfl
    have mid₂ : vertices s 2 ∘ (2 : Fin 4).succAbove = vertices s 1 ∘ (2 : Fin 4).succAbove := by
      ext1 k; fin_cases k <;> rfl
    rw [top, bottom, mid₁, mid₂]
    convert add_mem (add_mem
      (sub_mem (off (vertices s 0 ∘ (2 : Fin 4).succAbove) 0 2
          (fun k => by fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl))
        (off (vertices s 0 ∘ (3 : Fin 4).succAbove) 0 1
            (fun k => by fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl)))
      (sub_mem (off (vertices s 1 ∘ (3 : Fin 4).succAbove) 0 1
          (fun k => by fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl))
        (off (vertices s 1 ∘ (0 : Fin 4).succAbove) 1 2
            (fun k => by fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl))))
      (sub_mem (off (vertices s 2 ∘ (0 : Fin 4).succAbove) 1 2
          (fun k => by fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl))
        (off (vertices s 2 ∘ (1 : Fin 4).succAbove) 0 2
            (fun k => by fin_cases k <;> first | exact Or.inl rfl | exact Or.inr rfl))) using 1
    simp only [disc]
    abel
  have hper : disc (g i) (1 / 2 + 1 / 2) = disc (g i) 0 := ContinuousMap.ext fun t => by
    have e : straightSimplex (fun k : Fin 3 => ((1 / 2 + 1 / 2 : ℝ), corner k)) t =
        straightSimplex (fun k : Fin 3 => ((0 : ℝ), corner k)) t + (1, 0) := by
      simp only [straightSimplex_apply]
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum, ← Finset.sum_mul, stdSimplex.sum_eq_one]; norm_num
      · simp [Prod.snd_sum]
    show g i _ = g i _
    rw [e]
    obtain ⟨u, z⟩ := straightSimplex (fun k : Fin 3 => ((0 : ℝ), corner k)) t
    simpa using hg.periodic i u z
  rw [isCycleAway_succ, tubeChain, map_add]
  have h1 := add_mem (hb 0) (hb (1 / 2))
  rw [zero_add, hper] at h1
  convert h1 using 1
  abel

variable [T2Space M]

/-- The chain round a tube is not null modulo two at a point of its core inside the last simplex
of the first prism. -/
theorem IsCoverTubeFamily.not_isNullAwayMod_two_tubeChain (hg : IsCoverTubeFamily g) (i : ι) :
    ¬IsNullAwayMod 2 {g i (1 / 12, 0)} (tubeChain (g i)) := by
  intro hnull
  let t₀ : stdSimplex ℝ (Fin 4) :=
    ⟨![1 / 3, 1 / 3, 1 / 6, 1 / 6], fun k => by fin_cases k <;> simp,
      by simp [Fin.sum_univ_four]; norm_num⟩
  have ht : ∀ k, t₀ k = ![(1 / 3 : ℝ), 1 / 3, 1 / 6, 1 / 6] k := fun _ => rfl
  have hx : straightSimplex (vertices 0 2) t₀ = ((1 / 12 : ℝ), (0 : ℂ)) := by
    rw [straightSimplex_apply]
    refine Prod.ext ?_ ?_
    · simp [Fin.sum_univ_four, vertices, ht]; norm_num
    · refine Complex.ext ?_ ?_ <;> simp [Fin.sum_univ_four, vertices, corner, ht] <;> norm_num
  have hpiece : prismPiece (g i) 0 2 t₀ = g i (1 / 12, 0) := congrArg (g i) hx
  -- the other five simplices miss the point
  have hoff : ∀ (s : ℝ) (k : Fin 3), (s = 0 ∧ k ≠ 2) ∨ s = 1 / 2 →
      (prismPiece (g i) s k).toChain ∈ chainsWithin {g i (1 / 12, 0)}ᶜ 3 := fun s k hsk =>
    toChain_mem_chainsOf (by
      rintro _ ⟨t, rfl⟩ (e : g i (straightSimplex (vertices s k) t) = g i (1 / 12, 0))
      obtain ⟨-, hz, n, hn⟩ := hg.eq_imp _ _ _ _ e.symm
      have hsum : t 0 + t 1 + t 2 + t 3 = 1 := by
        rw [← Fin.sum_univ_four (f := fun l => t l)]; exact stdSimplex.sum_eq_one t
      have hpos : ∀ k, 0 ≤ t k := fun k => t.2.1 k
      have := hpos 0; have := hpos 1; have := hpos 2; have := hpos 3
      have hre := congrArg Complex.re hz
      have him := congrArg Complex.im hz
      have expand : ∀ v : Fin 4 → ℝ × ℂ, straightSimplex v t =
          t 0 • v 0 + t 1 • v 1 + t 2 • v 2 + t 3 • v 3 := fun v => by
        rw [straightSimplex_apply]; exact Fin.sum_univ_four _
      rw [expand] at hn hre him
      simp only [Prod.fst_add, Prod.snd_add] at hn hre him
      have hs : s = 0 ∨ s = 1 / 2 := hsk.imp And.left id
      have hn0 : n = 0 := by
        have h1 : (n : ℝ) < 1 := by
          rcases hs with rfl | rfl <;> fin_cases k <;>
            simp [vertices, corner] at hn <;> linarith
        have h2 : (-1 : ℝ) < n := by
          rcases hs with rfl | rfl <;> fin_cases k <;>
            simp [vertices, corner] at hn <;> linarith
        have h1' : n < 1 := by exact_mod_cast h1
        have h2' : -1 < n := by exact_mod_cast h2
        omega
      subst hn0
      rcases hs with rfl | rfl <;> fin_cases k <;>
        simp [vertices, corner] at hn hre him hsk <;> linarith)
  have hsplit : tubeChain (g i) - (prismPiece (g i) 0 2).toChain ∈
      chainsWithin {g i (1 / 12, 0)}ᶜ 3 := by
    have h1 := add_mem
      (sub_mem (hoff 0 0 (.inl ⟨rfl, by decide⟩)) (hoff 0 1 (.inl ⟨rfl, by decide⟩)))
      (add_mem (sub_mem (hoff (1 / 2) 0 (.inr rfl)) (hoff (1 / 2) 1 (.inr rfl)))
        (hoff (1 / 2) 2 (.inr rfl)))
    convert h1 using 1
    simp only [tubeChain, prism]
    abel
  let e : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let strip : Set (ℝ × ℂ) := Ioo (-(1 / 4) : ℝ) (3 / 4) ×ˢ univ
  have hinj : InjOn (g i) strip := fun p hp q hq h => by
    obtain ⟨-, h2, n, hn⟩ := hg.eq_imp _ _ _ _ h
    have h1 : (n : ℝ) < 1 := by linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    have h1' : (-1 : ℝ) < n := by linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
    have h3 : n < 1 := by exact_mod_cast h1
    have h3' : -1 < n := by exact_mod_cast h1'
    obtain rfl : n = 0 := by omega
    exact Prod.ext (by simpa using hn.symm) h2
  let ψ : OpenPartialHomeomorph (ℝ × ℂ) M :=
    OpenPartialHomeomorph.ofContinuousOpen hinj.toPartialEquiv (g i).continuous.continuousOn
      (hg.isOpenMap i) (isOpen_Ioo.prod isOpen_univ)
  let φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    ψ.symm.trans e.symm.toHomeomorph.toOpenPartialHomeomorph
  let v : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k => e.symm (vertices 0 2 k)
  have hev : ∀ t, e (straightSimplex v t) = straightSimplex (vertices 0 2) t := fun t => by
    simp [straightSimplex_apply, map_sum, v]
  have hstrip : ∀ t, straightSimplex (vertices 0 2) t ∈ strip := fun t => by
    have hmem : ∀ k, vertices 0 2 k ∈ strip := fun k => by
      fin_cases k <;> simp [vertices, strip] <;> norm_num
    exact straightSimplex_mem ((convex_Ioo _ _).prod convex_univ) hmem t
  have hv : ∀ t, straightSimplex v t ∈ φ.target := fun t => by
    refine ⟨trivial, ?_⟩
    show e (straightSimplex v t) ∈ strip
    rw [hev]
    exact hstrip t
  have hσ : ∀ t, prismPiece (g i) 0 2 t = φ.symm (straightSimplex v t) := fun t => by
    show g i _ = g i (e (straightSimplex v t))
    rw [hev]
  have hind : LinearIndependent ℝ (simplexEdges v) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 := congrArg e hc
    simp only [map_sum, map_smul, simplexEdges, map_sub, v, e.apply_symm_apply, map_zero] at h0
    have h1 := congrArg Prod.fst h0
    have h2 := congrArg (fun p : ℝ × ℂ => p.2.re) h0
    have h3 := congrArg (fun p : ℝ × ℂ => p.2.im) h0
    simp [Fin.sum_univ_three, vertices, corner] at h1 h2 h3
    fin_cases k <;> simp <;> linarith
  refine not_isNullAwayMod_two_chartSimplex φ hind
    (t₀ := t₀) (fun k => by rw [ht]; fin_cases k <;> simp) hv hσ ?_
  rw [hpiece]
  obtain ⟨w, a, ha⟩ := hnull
  refine ⟨w, a, ?_⟩
  convert sub_mem ha hsplit using 1
  abel

end Canon

end
