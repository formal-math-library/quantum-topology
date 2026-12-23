import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscFamilies
import Mathlib.Topology.Homotopy.Path

/-!
# Homotopies of families of discs seen through their centres

A path of embeddings of discs can be deformed through families in which the discs may overlap, as
long as each disc stays embedded and the centres stay apart: shrinking the discs by a common small
factor makes such a deformation one of embeddings.

## Main results

* `Canon.DiscEmbeddings.homotopic_of_distinct_centres`
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M] {o : SurfaceOrientation M} {r : ℕ}

namespace DiscConfiguration

/-- One of several discs. -/
def select (i : Fin r) : DiscConfiguration 1 r where
  target _ := i
  centre := 0
  scale := 1
  scale_ne_zero _ := by simp
  inside _ := by simp
  separated a b h _ := absurd (Subsingleton.elim a b) h

theorem toFun_select (i : Fin r) (q : Fin 1 × PlaneDisc) : (select i).toFun q = (i, q.2) :=
  Prod.ext rfl (Subtype.ext (by simp [toFun, select]))

theorem toFun_shrink_one (h : (1 : ℝ) ∈ Ioc (0 : ℝ) 1) (q : Fin r × PlaneDisc) :
    (shrink r 1 h).toFun q = q :=
  Prod.ext rfl (Subtype.ext (by simp [toFun, shrink]))

end DiscConfiguration

/-- One disc of a family of maps of discs. -/
def singleDisc (f : C(Fin r × PlaneDisc, M)) (i : Fin r) : C(Fin 1 × PlaneDisc, M) :=
  f.comp ⟨fun q => (i, q.2), by fun_prop⟩

/-- Discs which are positively embedded one by one and are disjoint are positively embedded. -/
theorem isPositiveEmbedding_of_singleDisc {f : C(Fin r × PlaneDisc, M)}
    (h : ∀ i, IsPositiveEmbedding o (singleDisc f i)) (hf : Function.Injective f) :
    IsPositiveEmbedding o f := by
  refine ⟨.of_continuous_injective_isOpenMap f.continuous hf fun U hU => ?_,
    fun i z hz => (h i).2 0 z hz⟩
  rw [show U = ⋃ i, Prod.mk i '' (Prod.mk i ⁻¹' U) by ext ⟨i, z⟩; simp, image_iUnion]
  refine isOpen_iUnion fun i => ?_
  rw [← image_comp]
  exact ((h i).1.comp (Homeomorph.uniqueProd (Fin 1) PlaneDisc).symm.isOpenEmbedding).isOpenMap _
    (hU.preimage (Continuous.prodMk_right i))

/-- Small factors, times of a deformation, and two points of the closed disc. -/
abbrev ShrinkDomain : Type :=
  ↥(Icc (0 : ℝ) (1 / 2)) × (I × I) × ↥(closedBall (0 : ℂ) 1) × ↥(closedBall (0 : ℂ) 1)

namespace DiscEmbeddings

variable {H : C((I × I) × (Fin r × PlaneDisc), M)}

/-- For centres which stay apart, the discs shrunk enough are disjoint. -/
theorem exists_shrink_injective [T2Space M]
    (hH : ∀ s i, IsPositiveEmbedding o (singleDisc (H.curry s) i))
    (hne : ∀ s i j, i ≠ j → H (s, (i, planeDiscCentre)) ≠ H (s, (j, planeDiscCentre))) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ ≤ 1), ρ ≤ ε → ∀ s,
      Function.Injective fun q => H (s, (DiscConfiguration.shrink r ρ ⟨h0, h1⟩).toFun q) := by
  have hmem : ∀ (ρ : Icc (0 : ℝ) (1 / 2)) (u : closedBall (0 : ℂ) 1),
      ((ρ : ℝ) : ℂ) * (u : ℂ) ∈ ball (0 : ℂ) 1 := fun ρ u => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ρ.2.1]
    calc (ρ : ℝ) * ‖(u : ℂ)‖ ≤ 1 / 2 * 1 := mul_le_mul ρ.2.2 (mem_closedBall_zero_iff.1 u.2)
          (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  let g₁ : Fin r → ShrinkDomain → M := fun i x => H (x.2.1, (i, ⟨_, hmem x.1 x.2.2.1⟩))
  let g₂ : Fin r → ShrinkDomain → M := fun i x => H (x.2.1, (i, ⟨_, hmem x.1 x.2.2.2⟩))
  have hg₁ : ∀ i, Continuous (g₁ i) := fun i => H.continuous.comp
    (Continuous.prodMk (by fun_prop) (continuous_const.prodMk
      (Continuous.subtype_mk (by fun_prop) _)))
  have hg₂ : ∀ i, Continuous (g₂ i) := fun i => H.continuous.comp
    (Continuous.prodMk (by fun_prop) (continuous_const.prodMk
      (Continuous.subtype_mk (by fun_prop) _)))
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let C : Set ShrinkDomain := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x | g₁ i x = g₂ j x}
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
      isClosed_iUnion_of_finite fun _ => isClosed_eq (hg₁ i) (hg₂ j)
  have hK : IsClosed ((fun x : ShrinkDomain => (x.1 : ℝ)) '' C) :=
    (hC.isCompact.image (by fun_prop)).isClosed
  have h0 : (0 : ℝ) ∉ (fun x : ShrinkDomain => (x.1 : ℝ)) '' C := by
    rintro ⟨x, hx, hx0⟩
    simp only [C, mem_iUnion, mem_ofPred_eq] at hx
    obtain ⟨i, j, hij, h⟩ := hx
    have hc : ∀ u : closedBall (0 : ℂ) 1,
        (⟨_, hmem x.1 u⟩ : PlaneDisc) = planeDiscCentre := fun u =>
      Subtype.ext (by simp [planeDiscCentre, show ((x.1 : ℝ) : ℂ) = 0 by simpa using hx0])
    simp only [g₁, g₂, hc] at h
    exact hne _ i j hij h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0
  refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num),
    (min_le_right _ _).trans (by norm_num), fun ρ hρ0 hρ1 hρ s => ?_⟩
  rintro ⟨i, z⟩ ⟨j, w⟩ h
  rcases eq_or_ne i j with rfl | hij
  · let c := DiscConfiguration.shrink r ρ ⟨hρ0, hρ1⟩
    have h' : ((0 : Fin 1), (c.toFun (i, z)).2) = (0, (c.toFun (i, w)).2) :=
      (hH s i).1.injective h
    have h'' : (c.toFun (i, z)).2 = (c.toFun (i, w)).2 :=
      congrArg (fun a : Fin 1 × PlaneDisc => a.2) h'
    exact c.injective_toFun (Prod.ext rfl h'')
  · exfalso
    have hρε := hρ.trans (min_le_left _ _)
    refine hball (show ρ ∈ ball 0 ε by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hρ0.le]; linarith) ?_
    refine ⟨(⟨ρ, hρ0.le, hρ.trans (min_le_right _ _)⟩, s, ⟨z, ball_subset_closedBall z.2⟩,
      ⟨w, ball_subset_closedBall w.2⟩), ?_, rfl⟩
    simp only [C, mem_iUnion, mem_ofPred_eq]
    refine ⟨i, j, hij, ?_⟩
    convert h using 1 <;>
      exact congrArg (fun u : PlaneDisc => H (s, (_, u)))
        (Subtype.ext (by simp [DiscConfiguration.shrink]))

variable [T2Space M] {x y : DiscEmbeddings o r}

/-- Two paths of embeddings are homotopic when some deformation of one into the other keeps each
disc embedded and the centres apart. -/
theorem homotopic_of_distinct_centres (p q : Path x y) (H : C((I × I) × (Fin r × PlaneDisc), M))
    (hH : ∀ s i, IsPositiveEmbedding o (singleDisc (H.curry s) i))
    (hne : ∀ s i j, i ≠ j → H (s, (i, planeDiscCentre)) ≠ H (s, (j, planeDiscCentre)))
    (h0 : ∀ t z, H ((0, t), z) = (p t).1 z) (h1 : ∀ t z, H ((1, t), z) = (q t).1 z)
    (hl : ∀ u z, H ((u, 0), z) = x.1 z) (hr : ∀ u z, H ((u, 1), z) = y.1 z) :
    p.Homotopic q := by
  obtain ⟨ε, hε, hε1, hinj⟩ := exists_shrink_injective hH hne
  let γ : C(I, I) := ⟨fun t => projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1), by fun_prop⟩
  let β : I → ℝ := fun t => min 1 (min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))))
  have hγ0 : γ 0 = 0 := projIcc_of_le_left (h := zero_le_one) (by norm_num)
  have hγ1 : γ 1 = 1 := projIcc_of_right_le (h := zero_le_one) (by norm_num)
  have hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 1 := fun t =>
    ⟨le_min zero_le_one (le_min (by linarith [t.2.1]) (by linarith [t.2.2])), min_le_left _ _⟩
  have hγβ : ∀ t, β t < 1 → γ t = 0 ∨ γ t = 1 := fun t ht => by
    rcases min_lt_iff.1 ht with h | h
    · exact absurd h (lt_irrefl _)
    rcases min_lt_iff.1 h with h | h
    · exact .inl (projIcc_of_le_left (h := zero_le_one) (by linarith))
    · exact .inr (projIcc_of_right_le (h := zero_le_one) (by linarith))
  let φ : I × I → ℝ := fun v => 1 - (1 - ε) * (β v.1 * β v.2)
  have hφ : ∀ v, 0 < φ v ∧ φ v ≤ 1 := fun v => by
    have h2 := mul_le_one₀ (hβ v.1).2 (hβ v.2).1 (hβ v.2).2
    have h3 := mul_nonneg (hβ v.1).1 (hβ v.2).1
    constructor <;> simp only [φ] <;> nlinarith
  let c : I × I → DiscConfiguration r r := fun v =>
    DiscConfiguration.shrink r (φ v) (hφ v)
  let f : C((I × I) × (Fin r × PlaneDisc), M) :=
    H.comp ⟨fun w => ((γ w.1.1, γ w.1.2), (c w.1).toFun w.2), by
      refine Continuous.prodMk (by fun_prop) ?_
      refine Continuous.prodMk (continuous_fst.comp continuous_snd) (Continuous.subtype_mk ?_ _)
      simp only [c, φ, β, DiscConfiguration.shrink, Pi.zero_apply]
      fun_prop⟩
  have hf : ∀ v, IsPositiveEmbedding o (f.curry v) := fun v => by
    refine isPositiveEmbedding_of_singleDisc (fun i => ?_) ?_
    · have h : singleDisc (f.curry v) i = ((DiscConfiguration.shrink 1 (φ v)
          (hφ v)).precomp ⟨_, hH (γ v.1, γ v.2) i⟩ : DiscEmbeddings o 1).1 :=
        ContinuousMap.ext fun q => rfl
      rw [h]
      exact Subtype.prop _
    · by_cases hv : β v.1 * β v.2 = 1
      · exact hinj (φ v) (hφ v).1 (hφ v).2 (le_of_eq (by simp [φ, hv])) (γ v.1, γ v.2)
      · have hend : ∃ e : DiscEmbeddings o r, ∀ z, H ((γ v.1, γ v.2), z) = e.1 z := by
          rcases (hβ v.1).2.eq_or_lt with h | h
          · rcases (hβ v.2).2.eq_or_lt with h' | h'
            · exact absurd (by rw [h, h', one_mul]) hv
            · rcases hγβ v.2 h' with e | e <;> rw [e]
              exacts [⟨x, hl _⟩, ⟨y, hr _⟩]
          · rcases hγβ v.1 h with e | e <;> rw [e]
            exacts [⟨p _, h0 _⟩, ⟨q _, h1 _⟩]
        obtain ⟨e, he⟩ := hend
        intro a b hab
        exact (c v).injective_toFun (e.2.1.injective ((he _).symm.trans (hab.trans (he _))))
  have hone : ∀ v : I × I, φ v = 1 → ∀ z, (c v).toFun z = z := fun v hv z => by
    simp only [c, hv]
    exact DiscConfiguration.toFun_shrink_one _ z
  refine Path.Homotopic.trans ⟨Path.Homotopy.reparam p γ γ.continuous hγ0 hγ1⟩
    (Path.Homotopic.trans ?_ (Path.Homotopic.symm
      ⟨Path.Homotopy.reparam q γ γ.continuous hγ0 hγ1⟩))
  have hside : ∀ (v : I × I), β v.1 = 0 ∨ β v.2 = 0 → φ v = 1 := fun v hv => by
    rcases hv with h | h <;> simp [φ, h]
  have hβ0 : β 0 = 0 := by simp [β]
  have hβ1 : β 1 = 0 := by simp [β]
  refine ⟨
    { toFun := fun v => ⟨f.curry v, hf v⟩
      continuous_toFun := f.curry.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (ContinuousMap.ext fun z => ?_)
      map_one_left := fun t => Subtype.ext (ContinuousMap.ext fun z => ?_)
      prop' := ?_ }⟩
  · show H ((γ 0, γ t), (c (0, t)).toFun z) = (p (γ t)).1 z
    rw [hone _ (hside _ (.inl hβ0)), hγ0, h0]
  · show H ((γ 1, γ t), (c (1, t)).toFun z) = (q (γ t)).1 z
    rw [hone _ (hside _ (.inl hβ1)), hγ1, h1]
  · rintro u t (rfl | rfl) <;> refine Subtype.ext (ContinuousMap.ext fun z => ?_)
    · show H ((γ u, γ 0), (c (u, 0)).toFun z) = (p (γ 0)).1 z
      rw [hone _ (hside _ (.inr hβ0)), hγ0, hl, p.source]
    · show H ((γ u, γ 1), (c (u, 1)).toFun z) = (p (γ 1)).1 z
      rw [hone _ (hside _ (.inr hβ1)), hγ1, hr, p.target]

end DiscEmbeddings

end Canon

end
