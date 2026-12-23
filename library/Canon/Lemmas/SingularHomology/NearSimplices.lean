/-
Families of singular simplices near given ones, and the chain homotopy between them.
-/
import Canon.Lemmas.Manifold.DeRhamPeriods.Chains
import Canon.Lemmas.SingularHomology.DoubledPrism

/-!
# Near singular simplices are homotopic

Let short segments `s (x, y, t)` between near points of a space be given.  When each simplex of a
chain is replaced by a simplex near it, in a way compatible with faces, the segments between them
give a chain homotopy from the chain to the new one.

## Main results

* `SingularSubdivision.sbdry_nearPrism`: the chain homotopy.
* `SingularSubdivision.nearPrism_mem_chainsIn`: where it lies.
-/

open Set Topology Finsupp Manifold.DeRhamPeriods

noncomputable section

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X]

/-- The projection of the doubled simplex that identifies the two copies of each vertex. -/
def fold (n : ℕ) : C(Splx (n + 1 + n), Splx n) :=
  affine fun l => stdSimplex.vertex
    (Sum.elim id id ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))

/-- The projection of the doubled simplex that identifies the vertices of each copy. -/
def height (n : ℕ) : C(Splx (n + 1 + n), Splx 1) :=
  affine fun l => stdSimplex.vertex
    (Sum.elim (fun _ => 0) (fun _ => 1) ((finSumFinEquiv (m := n + 1) (n := n + 1)).symm l))

theorem fold_doubledVertex (n : ℕ) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    fold n (doubledVertex n x) = stdSimplex.vertex (Sum.elim id id x) := by
  show affine _ (stdSimplex.vertex (finSumFinEquiv (m := n + 1) (n := n + 1) x)) = _
  rw [affine_vertex, Equiv.symm_apply_apply]

theorem height_doubledVertex (n : ℕ) (x : Fin (n + 1) ⊕ Fin (n + 1)) :
    height n (doubledVertex n x) = stdSimplex.vertex (Sum.elim (fun _ => 0) (fun _ => 1) x) := by
  show affine _ (stdSimplex.vertex (finSumFinEquiv (m := n + 1) (n := n + 1) x)) = _
  rw [affine_vertex, Equiv.symm_apply_apply]

/-- An affine map with one value on the vertices is constant. -/
theorem affine_const {k n : ℕ} (p : Splx n) (t : Splx k) : affine (fun _ => p) t = p := by
  ext l
  rw [affine_apply, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

theorem fold_inl (n : ℕ) (t : Splx n) : fold n (affine (doubledVertex n ∘ Sum.inl) t) = t := by
  rw [fold, affine_affine]
  refine Eq.trans (congrArg (fun v => affine v t) (funext fun m => ?_)) (affine_vertices t)
  exact fold_doubledVertex n (Sum.inl m)

theorem fold_inr (n : ℕ) (t : Splx n) : fold n (affine (doubledVertex n ∘ Sum.inr) t) = t := by
  rw [fold, affine_affine]
  refine Eq.trans (congrArg (fun v => affine v t) (funext fun m => ?_)) (affine_vertices t)
  exact fold_doubledVertex n (Sum.inr m)

theorem height_inl (n : ℕ) (t : Splx n) :
    height n (affine (doubledVertex n ∘ Sum.inl) t) = stdSimplex.vertex 0 := by
  rw [height, affine_affine]
  refine Eq.trans (congrArg (fun v => affine v t) (funext fun m => ?_)) (affine_const _ t)
  exact height_doubledVertex n (Sum.inl m)

theorem height_inr (n : ℕ) (t : Splx n) :
    height n (affine (doubledVertex n ∘ Sum.inr) t) = stdSimplex.vertex 1 := by
  rw [height, affine_affine]
  refine Eq.trans (congrArg (fun v => affine v t) (funext fun m => ?_)) (affine_const _ t)
  exact height_doubledVertex n (Sum.inr m)

theorem fold_doubledFace (n : ℕ) (i : Fin (n + 2)) (t : Splx (n + 1 + n)) :
    fold (n + 1) (doubledFace n i t) = face n i (fold n t) := by
  rw [fold, doubledFace, affine_affine, face_eq_affine, fold, affine_affine]
  refine congrArg (fun v => affine v t) (funext fun l => ?_)
  refine (fold_doubledVertex (n + 1) _).trans ?_
  rw [affine_vertex]
  cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> rfl

theorem height_doubledFace (n : ℕ) (i : Fin (n + 2)) (t : Splx (n + 1 + n)) :
    height (n + 1) (doubledFace n i t) = height n t := by
  rw [height, doubledFace, affine_affine, height]
  refine congrArg (fun v => affine v t) (funext fun l => ?_)
  refine (height_doubledVertex (n + 1) _).trans ?_
  cases (finSumFinEquiv (m := n + 1) (n := n + 1)).symm l <;> rfl

variable (s : X × X × ℝ → X) (new : ∀ n, C(Splx n, X) → C(Splx n, X))

/-- The doubled simplex of segments from a simplex to the new one. -/
def nearDouble (n : ℕ) (σ : C(Splx n, X)) (t : Splx (n + 1 + n)) : X :=
  s (σ (fold n t), new n σ (fold n t), height n t 1)

open Classical in
/-- The doubled simplex of segments from a simplex to the new one, constant along the segments
where these are not continuous. -/
def nearSimplex (n : ℕ) (σ : C(Splx n, X)) : C(Splx (n + 1 + n), X) :=
  if h : Continuous (nearDouble s new n σ) then ⟨nearDouble s new n σ, h⟩ else σ.comp (fold n)

variable {s new}

/-- The chain homotopy from a chain to the chain of the new simplices. -/
theorem sbdry_nearPrism {n : ℕ} {c : SChain X (n + 1)} (hs₀ : ∀ x y, s (x, y, 0) = x)
    (hs₁ : ∀ x y, s (x, y, 1) = y)
    (hc : ∀ σ ∈ c.support, Continuous (nearDouble s new (n + 1) σ) ∧
      ∀ i, (new (n + 1) σ).comp (face n i) = new n (σ.comp (face n i))) :
    sbdry X (n + 1) (prismChain (nearSimplex s new) (n + 1) c) +
        prismChain (nearSimplex s new) n (sbdry X n c) =
      c.mapDomain (new (n + 1)) - c := by
  rw [sbdry_prismChain n fun σ hσ => ⟨?_, fun i => ?_⟩]
  · congr 1
    rw [moveChain, linearCombination_apply, mapDomain]
    refine Finsupp.sum_congr fun σ hσ => ?_
    rw [smul_single, smul_eq_mul, mul_one]
    refine congrArg (fun τ => single τ (c σ)) (ContinuousMap.ext fun t => ?_)
    rw [nearSimplex, dif_pos (hc σ hσ).1]
    show s (σ (fold _ (affine _ t)), new _ σ (fold _ (affine _ t)), height _ (affine _ t) 1) = _
    rw [fold_inr, height_inr]
    simp [hs₁]
  · refine ContinuousMap.ext fun t => ?_
    rw [nearSimplex, dif_pos (hc σ hσ).1]
    show s (σ (fold _ (affine _ t)), new _ σ (fold _ (affine _ t)), height _ (affine _ t) 1) = _
    rw [fold_inl, height_inl]
    simp [hs₀]
  · have h : ∀ t, nearDouble s new (n + 1) σ (doubledFace n i t) =
        nearDouble s new n (σ.comp (face n i)) t := fun t => by
      rw [nearDouble, nearDouble, fold_doubledFace, height_doubledFace, ← (hc σ hσ).2 i]
      rfl
    have h' : Continuous (nearDouble s new n (σ.comp (face n i))) := by
      rw [← funext h]
      exact (hc σ hσ).1.comp (doubledFace n i).continuous
    rw [nearSimplex, dif_pos (hc σ hσ).1, nearSimplex, dif_pos h']
    exact ContinuousMap.ext h

/-- The homotopy of a chain lies in a set that contains the segments from its simplices to the new
ones. -/
theorem nearPrism_mem_chainsIn {n : ℕ} {c : SChain X n} {S : Set X}
    (hs₀ : ∀ x y, s (x, y, 0) = x)
    (hc : ∀ σ ∈ c.support, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, s (σ x, new n σ x, t) ∈ S) :
    prismChain (nearSimplex s new) n c ∈ chainsIn S (n + 1) := by
  rw [prismChain, linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  have hr : range (nearSimplex s new n σ) ⊆ S := by
    rintro _ ⟨t, rfl⟩
    rw [nearSimplex]
    split_ifs with h
    · exact hc σ hσ _ _ ⟨stdSimplex.zero_le _ _, stdSimplex.le_one _ _⟩
    · have := hc σ hσ (fold n t) 0 ⟨le_rfl, zero_le_one⟩
      rwa [hs₀] at this
  refine smallSupp_iff_mem_chainsIn.1 (smallSupp_real _ _ fun w _ => ⟨S, rfl, ?_⟩)
  rintro _ ⟨t, rfl⟩
  exact hr ⟨affine w t, rfl⟩

end SingularSubdivision
