import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.StableHurewicz
import Canon.CobordismProgram.InfiniteLoop
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.SimplexDegree

/-!
# Slant chains of families of loops

A chain of a space of loops of dimension `r`, crossed with the chain of the cube and evaluated, is
a chain `r` degrees up in the target.  Modulo the base point cycles go to cycles and boundaries to
boundaries, and a simplex with frontier at the constant loop goes, up to a sign, to the chain of
the loop of dimension `r` higher that it defines.

## Main definitions

* `StableMappingClass.crossCube`: a chain times the cube.
* `StableMappingClass.slantChain`: its evaluation at a stage of a spectrum.

## Main results

* `StableMappingClass.exists_isNullAway_adjointLoop_sub`: the comparison with loops.
-/

noncomputable section

namespace StableMappingClass

open Canon Canon.CubeLoop Canon.LinkHomology CobordismProgram Set
open scoped unitInterval Topology Topology.Homotopy

section Prism

variable {X : Type} [TopologicalSpace X] {n : ℕ} {A : Set X}

/-- The prism over chains missing `A` misses `A` times the open interval. -/
theorem prismChain_mem_compl {c : singularChains X n} (hc : c ∈ chainsWithin Aᶜ n) :
    prismChain X 1 n c ∈ chainsWithin (A ×ˢ Ioo (0 : ℝ) 1)ᶜ (n + 1) :=
  chainsWithin_mono (fun p (hp : p ∈ Aᶜ ×ˢ univ) (hin : p ∈ A ×ˢ Ioo (0 : ℝ) 1) => hp.1 hin.1)
    (prismChain_mem_chainsWithin 1 hc)

/-- An end of a prism misses `A` times the open interval. -/
theorem pushChain_end_mem_compl {h : ℝ} (hh : h ∉ Ioo (0 : ℝ) 1) (c : singularChains X n) :
    pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ h)) n c ∈
      chainsWithin (A ×ˢ Ioo (0 : ℝ) 1)ᶜ n :=
  pushChain_mem ((ContinuousMap.id X).prodMk (ContinuousMap.const _ h)) (B := (A ×ˢ Ioo (0 : ℝ) 1)ᶜ)
    (fun x (hin : (x, h) ∈ A ×ˢ Ioo (0 : ℝ) 1) => hh hin.2) c

/-- The prism over a cycle away from `A` is one away from `A` times the open interval. -/
theorem isCycleAway_prismChain {c : singularChains X n} (hc : IsCycleAway A c) :
    IsCycleAway (A ×ˢ Ioo (0 : ℝ) 1) (prismChain X 1 n c) := by
  cases n with
  | zero =>
    rw [isCycleAway_succ, singularBoundary_prismChain_zero]
    exact sub_mem (pushChain_end_mem_compl (by simp) c) (pushChain_end_mem_compl (by simp) c)
  | succ n =>
    rw [isCycleAway_succ, singularBoundary_prismChain]
    exact sub_mem (sub_mem (pushChain_end_mem_compl (by simp) c)
      (pushChain_end_mem_compl (by simp) c)) (prismChain_mem_compl (isCycleAway_succ.1 hc))

/-- The prism over a null chain away from `A` is one away from `A` times the open interval. -/
theorem isNullAway_prismChain {c : singularChains X n} (hc : IsNullAway A c) :
    IsNullAway (A ×ˢ Ioo (0 : ℝ) 1) (prismChain X 1 n c) := by
  obtain ⟨a, ha⟩ := hc
  refine ⟨-prismChain X 1 (n + 1) a, ?_⟩
  have e : prismChain X 1 n c - singularBoundary (X × ℝ) (n + 1) (-prismChain X 1 (n + 1) a) =
      prismChain X 1 n (c - singularBoundary X n a) +
        (pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ (1 : ℝ))) (n + 1) a -
          pushChain ((ContinuousMap.id X).prodMk (ContinuousMap.const _ (0 : ℝ))) (n + 1) a) := by
    rw [map_neg, singularBoundary_prismChain, map_sub]
    abel
  rw [e]
  exact add_mem (prismChain_mem_compl ha)
    (sub_mem (pushChain_end_mem_compl (by simp) a) (pushChain_end_mem_compl (by simp) a))

end Prism

section Cross

variable {L M : Type} [TopologicalSpace L] [TopologicalSpace M]

/-- The new coordinate of a cube put in front. -/
def consCoord (L : Type) [TopologicalSpace L] (r : ℕ) :
    C((L × (Fin r → ℝ)) × ℝ, L × (Fin (r + 1) → ℝ)) :=
  (ContinuousMap.fst.comp ContinuousMap.fst).prodMk
    ((consMap r).comp ((ContinuousMap.snd.comp ContinuousMap.fst).prodMk ContinuousMap.snd))

/-- A chain times the fundamental chain of the cube. -/
def crossCube (L : Type) [TopologicalSpace L] :
    ∀ (r n : ℕ), singularChains L n →+ singularChains (L × (Fin r → ℝ)) (n + r)
  | 0, n => pushChain ((ContinuousMap.id L).prodMk (ContinuousMap.const _ 0)) n
  | r + 1, n => (pushChain (consCoord L r) (n + r + 1)).comp
      ((prismChain (L × (Fin r → ℝ)) 1 (n + r)).comp (crossCube L r n))

/-- The open cube over a subset. -/
def openBox (A : Set L) (r : ℕ) : Set (L × (Fin r → ℝ)) :=
  {p | p.1 ∈ A ∧ ∀ i, 0 < p.2 i ∧ p.2 i < 1}

/-- The new coordinate keeps the complement of the open cube. -/
theorem mapsTo_consCoord (A : Set L) (r : ℕ) :
    MapsTo (consCoord L r) (openBox A r ×ˢ Ioo (0 : ℝ) 1)ᶜ (openBox A (r + 1))ᶜ := by
  rintro ⟨⟨l, v⟩, s⟩ hp ⟨hl, hv⟩
  refine hp ⟨⟨hl, fun i => ?_⟩, ?_⟩
  · simpa [consCoord, consMap] using hv i.succ
  · simpa [consCoord, consMap] using hv 0

/-- A cycle away from `A` times the cube is one away from the open cube over `A`. -/
theorem isCycleAway_crossCube {n : ℕ} {A : Set L} {c : singularChains L n}
    (hc : IsCycleAway A c) : ∀ r, IsCycleAway (openBox A r) (crossCube L r n c)
  | 0 => hc.pushChain _ fun _ hl hin => hl hin.1
  | r + 1 => (isCycleAway_prismChain (isCycleAway_crossCube hc r)).pushChain _
      (mapsTo_consCoord A r)

/-- A null chain away from `A` times the cube is one away from the open cube over `A`. -/
theorem isNullAway_crossCube {n : ℕ} {A : Set L} {c : singularChains L n}
    (hc : IsNullAway A c) : ∀ r, IsNullAway (openBox A r) (crossCube L r n c)
  | 0 => hc.pushChain _ fun _ hl hin => hl hin.1
  | r + 1 => (isNullAway_prismChain (isNullAway_crossCube hc r)).pushChain _
      (mapsTo_consCoord A r)

/-- A chain times the cube is natural. -/
theorem crossCube_pushChain (h : C(L, M)) {n : ℕ} (c : singularChains L n) :
    ∀ r, crossCube M r n (pushChain h n c) =
      pushChain (h.prodMap (ContinuousMap.id _)) (n + r) (crossCube L r n c)
  | 0 => by
    show pushChain _ n (pushChain h n c) = pushChain _ n (pushChain _ n c)
    rw [← pushChain_comp, ← pushChain_comp]
    rfl
  | r + 1 => by
    show pushChain (consCoord M r) _ (prismChain _ 1 (n + r) (crossCube M r n (pushChain h n c))) =
      pushChain _ _ (pushChain (consCoord L r) _ _)
    rw [crossCube_pushChain h c r, ← pushChain_prismChain]
    refine (pushChain_comp _ _ _).symm.trans (Eq.trans ?_ (pushChain_comp _ _ _))
    exact congrArg (fun φ : C((L × (Fin r → ℝ)) × ℝ, M × (Fin (r + 1) → ℝ)) =>
      pushChain φ (n + r + 1) (prismChain (L × (Fin r → ℝ)) 1 (n + r) (crossCube L r n c)))
      (ContinuousMap.ext fun _ => rfl)

/-- The last `N` of `N + r` coordinates. -/
def lowIndex (N r : ℕ) (i : Fin N) : Fin (N + r) := ⟨r + i, by omega⟩

/-- The first `r` of `N + r` coordinates. -/
def highIndex (N r : ℕ) (i : Fin r) : Fin (N + r) := ⟨i, by omega⟩

/-- The two blocks of coordinates of a cube. -/
def splitCube (N r : ℕ) : C(Fin (N + r) → ℝ, (Fin N → ℝ) × (Fin r → ℝ)) :=
  ⟨fun y => (fun i => y (lowIndex N r i), fun i => y (highIndex N r i)), by fun_prop⟩

/-- The chain of the long cube, split, is the chain of the short one times the cube. -/
theorem pushChain_splitCube_cubeChain (N : ℕ) : ∀ r,
    pushChain (splitCube N r) (N + r) (cubeChain (N + r)) =
      crossCube (Fin N → ℝ) r N (cubeChain N)
  | 0 => by
    show pushChain (splitCube N 0) N (cubeChain N) = pushChain _ N (cubeChain N)
    congr 1
    exact congrArg (pushChain · N) (ContinuousMap.ext fun y => Prod.ext
      (funext fun i => congrArg y (Fin.ext (Nat.zero_add _))) (funext fun i => i.elim0))
  | r + 1 => by
    show pushChain (splitCube N (r + 1)) (N + r + 1) (pushChain (consMap (N + r)) _
      (prismChain _ 1 (N + r) (cubeChain (N + r)))) = pushChain (consCoord _ r) _
        (prismChain _ 1 (N + r) (crossCube (Fin N → ℝ) r N (cubeChain N)))
    rw [← pushChain_splitCube_cubeChain N r, ← pushChain_prismChain]
    refine (pushChain_comp _ _ _).symm.trans ((congrArg (fun φ => pushChain φ (N + r + 1) _)
      (ContinuousMap.ext fun p => Prod.ext (funext fun i => ?_) (funext fun i => ?_))).trans
        (pushChain_comp _ _ _))
    · show (Fin.cons p.2 p.1 : Fin (N + r + 1) → ℝ) (lowIndex N (r + 1) i) = p.1 (lowIndex N r i)
      rw [show lowIndex N (r + 1) i = (lowIndex N r i).succ from
        Fin.ext (show r + 1 + (i : ℕ) = r + i + 1 by omega), Fin.cons_succ]
    · show (Fin.cons p.2 p.1 : Fin (N + r + 1) → ℝ) (highIndex N (r + 1) i) =
        (Fin.cons p.2 fun j => p.1 (highIndex N r j) : Fin (r + 1) → ℝ) i
      cases i using Fin.cases with
      | zero => exact (congrArg _ (Fin.ext rfl : highIndex N (r + 1) 0 = 0)).trans rfl
      | succ j =>
        rw [show highIndex N (r + 1) j.succ = (highIndex N r j).succ from Fin.ext rfl,
          Fin.cons_succ, Fin.cons_succ]

end Cross

section Slant

variable (E : SequentialSpectrum.{0}) (r : ℕ)

/-- A loop evaluated at a point, continued constantly outside the cube. -/
def evalStage : C(loopStage E r × (Fin r → ℝ), E.space r) :=
  ⟨fun p => p.1 (toUnitCube r p.2), continuous_eval.comp
    (continuous_fst.prodMk ((toUnitCube r).continuous.comp continuous_snd))⟩

/-- The slant chain of a chain of loops of one stage. -/
def slantChain (n : ℕ) : singularChains (loopStage E r) n →+ singularChains (E.space r) (n + r) :=
  (pushChain (evalStage E r) (n + r)).comp (crossCube _ r n)

/-- Evaluation outside the open cube gives the base point. -/
theorem mapsTo_evalStage : MapsTo (evalStage E r) (openBox ({GenLoop.const}ᶜ) r)ᶜ
    ({E.base r}ᶜ)ᶜ := by
  rintro ⟨γ, v⟩ hp
  rw [compl_compl]
  show γ (toUnitCube r v) = E.base r
  by_cases hγ : γ = GenLoop.const
  · rw [hγ]; rfl
  · obtain ⟨i, hi⟩ := not_forall.1 fun hv => hp ⟨hγ, hv⟩
    refine γ.2 _ ⟨i, ?_⟩
    by_cases h0 : 0 < v i
    · exact .inr (projIcc_of_right_le zero_le_one (not_lt.1 fun h1 => hi ⟨h0, h1⟩))
    · exact .inl (projIcc_of_le_left zero_le_one (not_lt.1 h0))

/-- A slant chain of a cycle away from the other loops is one away from the other points. -/
theorem isCycleAway_slantChain {n : ℕ} {c : singularChains (loopStage E r) n}
    (hc : IsCycleAway ({GenLoop.const}ᶜ) c) :
    IsCycleAway ({E.base r}ᶜ) (slantChain E r n c) :=
  (isCycleAway_crossCube hc r).pushChain _ (mapsTo_evalStage E r)

/-- A slant chain of a null chain away from the other loops is one away from the other points. -/
theorem isNullAway_slantChain {n : ℕ} {c : singularChains (loopStage E r) n}
    (hc : IsNullAway ({GenLoop.const}ᶜ) c) :
    IsNullAway ({E.base r}ᶜ) (slantChain E r n c) :=
  (isNullAway_crossCube hc r).pushChain _ (mapsTo_evalStage E r)

variable {E r} {N : ℕ}

/-- A simplex of loops with frontier at the constant loop as a loop of dimension `r` higher. -/
def adjointLoop {τ : SingularSimplex (loopStage E r) N}
    (hτ : ∀ t ∈ simplexFrontier N, τ t = GenLoop.const) :
    Ω^ (Fin (N + r)) (E.space r) (E.base r) :=
  ⟨⟨fun y => simplexLoop hτ (fun i => y (lowIndex N r i)) fun i => y (highIndex N r i),
    continuous_eval.comp (((simplexLoop hτ).1.continuous.comp
      (continuous_pi fun i => continuous_apply (lowIndex N r i))).prodMk
        (continuous_pi fun i => continuous_apply (highIndex N r i)))⟩, fun y ⟨j, hj⟩ => by
    show simplexLoop hτ _ _ = E.base r
    by_cases hjr : (j : ℕ) < r
    · exact (simplexLoop hτ _).2 _ ⟨⟨j, hjr⟩, hj⟩
    · have hb : simplexLoop hτ (fun i => y (lowIndex N r i)) = GenLoop.const :=
        (simplexLoop hτ).2 _ ⟨⟨(j : ℕ) - r, by omega⟩, by
          show y _ = 0 ∨ y _ = 1
          rwa [show lowIndex N r ⟨(j : ℕ) - r, by omega⟩ = j from
            Fin.ext (show r + ((j : ℕ) - r) = j by omega)]⟩
      rw [hb]; rfl⟩

/-- The chain of the loop of a simplex is, up to a sign, the simplex, away from the other
points. -/
theorem exists_isNullAway_extend_simplexLoop_sub (M : ℕ) : ∃ u : ℤˣ,
    ∀ (X : Type) [TopologicalSpace X] (x₀ : X) (τ : SingularSimplex X (M + 1))
      (hτ : ∀ t ∈ simplexFrontier (M + 1), τ t = x₀),
      IsNullAway ({x₀}ᶜ) (pushChain (extend (simplexLoop hτ)) (M + 1) (cubeChain (M + 1)) -
        (u : ℤ) • τ.toChain) := by
  obtain ⟨u, hu⟩ := exists_isNullAway_cubeToBall_sub (M + 1)
  let j := (ballToCube (M + 1)).comp (simplexToCube (M + 1))
  have h := hu.pushChain (ballToCube (M + 1)) (mapsTo_ballToCube (M + 1))
  rw [map_sub, map_zsmul, ← pushChain_comp, pushChain_congr (g := ContinuousMap.id _)
    (fun x hx => ballToCube_cubeToBall hx) (cubeChain_mem_chainsWithin _), pushChain_id,
    pushChain_toChain] at h
  -- the frontier of the simplex lands outside the open cube
  have hj : IsCycleAway (openCube (M + 1)) (SingularSimplex.toChain j) := by
    rw [isCycleAway_succ, ← ContinuousMap.comp_id j, ← pushChain_toChain,
      ← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin j (B := (openCube (M + 1))ᶜ) (fun t ht hin => ?_)
      (singularBoundary_id_mem_simplexFrontier M)
    obtain ⟨i, hi⟩ := simplexUnitCube_mem_boundary_iff.2 ht
    have hm := hin i
    have e : (simplexUnitCube (M + 1) t i : ℝ) = j t i :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hm.1.le, hm.2.le⟩)
    rcases hi with hi | hi <;> rw [hi] at e
    · exact hm.1.ne e
    · exact hm.2.ne' e
  have hn := isNullAway_openCube_of_isNullAway_cubeCenter
    ((isCycleAway_cubeChain (A := openCube (M + 1)) fun x hx => hx).sub (hj.zsmul u)) h
  refine ⟨u, fun X _ x₀ τ hτ => ?_⟩
  have h' := hn.pushChain (extend (simplexLoop hτ)) (B := {x₀}ᶜ) fun y hy => by
    rw [compl_compl]
    obtain ⟨i, hi⟩ := not_forall.1 (show ¬∀ i, 0 < y i ∧ y i < 1 from hy)
    refine (simplexLoop hτ).2 _ ⟨i, ?_⟩
    by_cases h0 : 0 < y i
    · exact .inr (projIcc_of_right_le zero_le_one (not_lt.1 fun h1 => hi ⟨h0, h1⟩))
    · exact .inl (projIcc_of_le_left zero_le_one (not_lt.1 h0))
  have e : (extend (simplexLoop hτ)).comp j = τ :=
    ContinuousMap.ext fun t => congrArg τ ((simplexUnitCube (M + 1)).symm_apply_apply t)
  rwa [map_sub, map_zsmul, pushChain_toChain, e] at h'

/-- **The slant chain of a simplex is, up to a sign, the chain of its adjoint loop.** -/
theorem exists_isNullAway_adjointLoop_sub (M : ℕ) : ∃ u : ℤˣ,
    ∀ (τ : SingularSimplex (loopStage E r) (M + 1))
      (hτ : ∀ t ∈ simplexFrontier (M + 1), τ t = GenLoop.const),
      IsNullAway ({E.base r}ᶜ)
        (pushChain (extend (adjointLoop hτ)) (M + 1 + r) (cubeChain (M + 1 + r)) -
          (u : ℤ) • slantChain E r (M + 1) τ.toChain) := by
  obtain ⟨u, hu⟩ := exists_isNullAway_extend_simplexLoop_sub M
  refine ⟨u, fun τ hτ => ?_⟩
  have h := isNullAway_slantChain E r (hu _ GenLoop.const τ hτ)
  rw [map_sub, map_zsmul] at h
  have e :
      slantChain E r (M + 1) (pushChain (extend (simplexLoop hτ)) (M + 1) (cubeChain (M + 1))) =
      pushChain (extend (adjointLoop hτ)) (M + 1 + r) (cubeChain (M + 1 + r)) := by
    show pushChain (evalStage E r) _ (crossCube _ r (M + 1) _) = _
    rw [crossCube_pushChain, ← pushChain_splitCube_cubeChain, ← pushChain_comp, ← pushChain_comp]
    exact congrArg (fun φ => pushChain φ _ _) (ContinuousMap.ext fun y => rfl)
  rwa [e] at h

end Slant

end StableMappingClass
