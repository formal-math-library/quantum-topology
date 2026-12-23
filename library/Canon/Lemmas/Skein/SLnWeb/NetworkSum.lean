import Canon.Skein.Graph.TensorEvaluation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Contraction of the matrices of a graph with alternating tensors

For a graph all of whose vertices are `n`-valent sources or sinks and a matrix on every edge, the
network sum contracts the matrices with the alternating tensor at every vertex. The ends of the
edges are in bijection with the pairs of a vertex and a number, so the tensor at a vertex is a
determinant with one nonzero entry in each row. This gives the two facts on which the trace
functions of graphs rest: matrices of determinant one attached to the vertices do not change the
sum, and the product of the tensors at a source and a sink is a signed sum of products of deltas.

## Main results

* `Skein.SLnWeb.sum_prod_mul_sgnTensor`: a matrix acting on all indices of the alternating
  tensor multiplies it by its determinant.
* `Skein.SLnWeb.sgnTensor_mul_sgnTensor`: the product of two alternating tensors.
* `Skein.SLnWeb.networkSum_gauge`: invariance under a change of frames at the vertices.
-/

universe v

open scoped MatrixGroups

noncomputable section

namespace Skein.SLnWeb

open Matrix

variable {K : Type v} [CommRing K] {n : ℕ}

/-- The alternating tensor at an index assignment: the determinant of the matrix whose `k`-th row
is the unit vector with index `a k`. -/
def sgnTensor (a : Fin n → Fin n) : K :=
  ((1 : Matrix (Fin n) (Fin n) K).submatrix a id).det

/-- A matrix acting on every index of the alternating tensor multiplies it by its determinant. -/
theorem sum_prod_mul_sgnTensor (M : Matrix (Fin n) (Fin n) K) (c : Fin n → Fin n) :
    ∑ a : Fin n → Fin n, (∏ k, M (c k) (a k)) * sgnTensor a = sgnTensor c * M.det := by
  classical
  have h1 : M.submatrix c id = (1 : Matrix (Fin n) (Fin n) K).submatrix c id * M := by
    ext k j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [sgnTensor, ← det_mul, ← h1]
  have h2 : M.submatrix c id = fun k => ∑ j, M (c k) j • Pi.single j (1 : K) := by
    ext k j
    simp [Pi.single_apply, Finset.sum_apply]
  rw [h2]
  symm
  refine (MultilinearMap.map_sum (Matrix.detRowAlternating).toMultilinearMap
    fun k j => M (c k) j • (Pi.single j (1 : K) : Fin n → K)).trans
    (Finset.sum_congr rfl fun a _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  refine congrArg Matrix.det ?_
  ext k j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- The product of two alternating tensors is the signed sum over the permutations `τ` of the
products of the deltas between the index `l` of the second and the index `τ l` of the first. -/
theorem sgnTensor_mul_sgnTensor (a b : Fin n → Fin n) :
    sgnTensor (K := K) a * sgnTensor b =
      ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign τ : ℤ) : K) *
        ∏ l, if a (τ l) = b l then 1 else 0 := by
  classical
  rw [sgnTensor, sgnTensor, ← det_transpose (M := (1 : Matrix _ _ K).submatrix b id), ← det_mul,
    det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  simp [Matrix.mul_apply, Matrix.one_apply]

variable (D : SikoraGraph)

/-- The ends of the edges at a vertex of a graph in `𝒢_n` all begin there or all end there, and
there are `n` of them. -/
theorem ncard_vertexOf (hD : D.IsGn n) (u : D.V) :
    Set.ncard {h : D.E × Bool | D.vertexOf h = u} = n := by
  rcases hD u with h | h
  · have hs : {h : D.E × Bool | D.vertexOf h = u} =
        (fun e => (e, false)) '' {e | D.src e = u} := by
      ext ⟨e, b⟩
      cases b <;> simp [SikoraGraph.vertexOf, h.2 e]
    rw [hs, Set.ncard_image_of_injective _ fun e e' he => congrArg Prod.fst he, h.1]
  · have hs : {h : D.E × Bool | D.vertexOf h = u} =
        (fun e => (e, true)) '' {e | D.tgt e = u} := by
      ext ⟨e, b⟩
      cases b <;> simp [SikoraGraph.vertexOf, h.2 e]
    rw [hs, Set.ncard_image_of_injective _ fun e e' he => congrArg Prod.fst he, h.1]

/-- For a graph in `𝒢_n` there is exactly one end of an edge with a given number at a given
vertex. -/
theorem existsUnique_end (hD : D.IsGn n) (x : D.V × Fin n) :
    ∃! h : D.E × Bool, D.vertexOf h = x.1 ∧ D.incidenceIndex h = x.2 + 1 := by
  have hb : Set.BijOn D.incidenceIndex {h | D.vertexOf h = x.1}
      (Set.Icc 1 (Set.ncard {h | D.vertexOf h = x.1})) := D.incidenceIndex_bijOn x.1
  rw [ncard_vertexOf D hD] at hb
  obtain ⟨h, hh, hi⟩ := hb.surjOn (show (x.2 : ℕ) + 1 ∈ Set.Icc 1 n from
    ⟨Nat.le_add_left _ _, x.2.isLt⟩)
  exact ⟨h, ⟨hh, hi⟩, fun h' ⟨hv, hi'⟩ => hb.injOn hv hh (hi'.trans hi.symm)⟩

/-- The end of an edge with a given number at a given vertex. -/
def endEquiv (hD : D.IsGn n) : D.V × Fin n ≃ D.E × Bool :=
  Equiv.ofBijective (fun x => (existsUnique_end D hD x).exists.choose) <| by
    constructor
    · intro x y hxy
      have hx := (existsUnique_end D hD x).exists.choose_spec
      have hy := (existsUnique_end D hD y).exists.choose_spec
      simp only at hxy
      rw [hxy] at hx
      exact Prod.ext (hx.1.symm.trans hy.1)
        (Fin.ext (Nat.succ_injective (hx.2.symm.trans hy.2)))
    · intro h
      have hb : Set.BijOn D.incidenceIndex {h' | D.vertexOf h' = D.vertexOf h}
          (Set.Icc 1 (Set.ncard {h' | D.vertexOf h' = D.vertexOf h})) :=
        D.incidenceIndex_bijOn (D.vertexOf h)
      rw [ncard_vertexOf D hD] at hb
      have hi : 1 ≤ D.incidenceIndex h ∧ D.incidenceIndex h ≤ n := hb.mapsTo rfl
      refine ⟨(D.vertexOf h, ⟨D.incidenceIndex h - 1, by omega⟩), ?_⟩
      exact (existsUnique_end D hD _).unique (existsUnique_end D hD _).exists.choose_spec
        ⟨rfl, (Nat.sub_add_cancel hi.1).symm⟩

/-- The vertex of the end with a given number at a given vertex is that vertex. -/
theorem vertexOf_endEquiv (hD : D.IsGn n) (u : D.V) (k : Fin n) :
    D.vertexOf (endEquiv D hD (u, k)) = u :=
  (existsUnique_end D hD (u, k)).exists.choose_spec.1

/-- The end with a given number at a given vertex has that number. -/
theorem incidenceIndex_endEquiv (hD : D.IsGn n) (u : D.V) (k : Fin n) :
    D.incidenceIndex (endEquiv D hD (u, k)) = k + 1 :=
  (existsUnique_end D hD (u, k)).exists.choose_spec.2

/-- An end of an edge is the end with a given number at a given vertex if it lies at this vertex
and has this number. -/
theorem endEquiv_eq (hD : D.IsGn n) {u : D.V} {k : Fin n} {h : D.E × Bool}
    (hv : D.vertexOf h = u) (hi : D.incidenceIndex h = k + 1) : endEquiv D hD (u, k) = h :=
  (existsUnique_end D hD (u, k)).unique
    ⟨vertexOf_endEquiv D hD u k, incidenceIndex_endEquiv D hD u k⟩ ⟨hv, hi⟩

/-- The end with any number at a source is a beginning. -/
theorem snd_endEquiv_of_isSource (hD : D.IsGn n) {u : D.V} (hu : D.IsSource n u) (k : Fin n) :
    (endEquiv D hD (u, k)).2 = false := by
  have hv := vertexOf_endEquiv D hD u k
  rcases he : endEquiv D hD (u, k) with ⟨e, b⟩
  rw [he] at hv
  cases b
  · rfl
  · exact absurd hv (hu.2 e)

/-- The end with any number at a sink is an end. -/
theorem snd_endEquiv_of_isSink (hD : D.IsGn n) {u : D.V} (hu : D.IsSink n u) (k : Fin n) :
    (endEquiv D hD (u, k)).2 = true := by
  have hv := vertexOf_endEquiv D hD u k
  rcases he : endEquiv D hD (u, k) with ⟨e, b⟩
  rw [he] at hv
  cases b
  · exact absurd hv (hu.2 e)
  · rfl

/-- The tensor at a vertex of a graph in `𝒢_n` is the alternating tensor of the indices in the
order of the numbering. -/
theorem vertexTensor_eq (hD : D.IsGn n) (u : D.V) (f : D.E × Bool → Fin n) :
    D.vertexTensor K n u f = sgnTensor fun k => f (endEquiv D hD (u, k)) := by
  classical
  have hdet : sgnTensor (K := K) (fun k => f (endEquiv D hD (u, k))) =
      ∑ σ : Equiv.Perm (Fin n), if ∀ k, f (endEquiv D hD (u, k)) = σ k
        then ((Equiv.Perm.sign σ : ℤ) : K) else 0 := by
    rw [sgnTensor, ← det_transpose, det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
    rw [Units.smul_def, zsmul_eq_mul]
    split_ifs with h
    · rw [Finset.prod_eq_one fun k _ => if_pos (h k), mul_one]
    · obtain ⟨k, hk⟩ := not_forall.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk), mul_zero]
  have hb : ∀ b : Bool, (∀ k, (endEquiv D hD (u, k)).2 = b) →
      (∑ σ : Equiv.Perm (Fin n), if ∀ e, D.vertexOf (e, b) = u →
          ∃ k : Fin n, D.incidenceIndex (e, b) = k + 1 ∧ f (e, b) = σ k
        then ((Equiv.Perm.sign σ : ℤ) : K) else 0) =
        sgnTensor fun k => f (endEquiv D hD (u, k)) := by
    intro b hbk
    rw [hdet]
    refine Finset.sum_congr rfl fun σ _ => if_congr ⟨fun h k => ?_, fun h e he => ?_⟩ rfl rfl
    · have he : endEquiv D hD (u, k) = ((endEquiv D hD (u, k)).1, b) := Prod.ext rfl (hbk k)
      obtain ⟨k', hi, hf⟩ := h _ (he ▸ vertexOf_endEquiv D hD u k)
      rw [← he, incidenceIndex_endEquiv] at hi
      obtain rfl : k = k' := Fin.ext (Nat.succ_injective hi)
      rw [he]
      exact hf
    · obtain ⟨⟨u', k⟩, hk⟩ := (endEquiv D hD).surjective (e, b)
      obtain rfl : u' = u := by
        rw [← vertexOf_endEquiv D hD u' k, hk, he]
      exact ⟨k, by rw [← hk, incidenceIndex_endEquiv], by rw [← hk]; exact h k⟩
  have hempty : ∀ b : Bool, (¬ ∃ e, D.vertexOf (e, b) = u) →
      (∀ k, (endEquiv D hD (u, k)).2 = !b) := by
    intro b hne k
    by_contra hb'
    refine hne ⟨(endEquiv D hD (u, k)).1, ?_⟩
    have he : endEquiv D hD (u, k) = ((endEquiv D hD (u, k)).1, b) :=
      Prod.ext rfl (by revert hb'; cases (endEquiv D hD (u, k)).2 <;> cases b <;> simp)
    rw [← he]
    exact vertexOf_endEquiv D hD u k
  unfold SikoraGraph.vertexTensor
  rw [Fintype.prod_bool]
  rcases hD u with h | h
  · rw [if_neg (fun ⟨e, he⟩ => h.2 e he), one_mul]
    by_cases hex : ∃ e, D.vertexOf (e, false) = u
    · rw [if_pos hex]
      exact hb false (snd_endEquiv_of_isSource D hD h)
    · have hn : IsEmpty (Fin n) := ⟨fun k => Bool.false_ne_true
        ((snd_endEquiv_of_isSource D hD h k).symm.trans (hempty false hex k))⟩
      rw [if_neg hex, sgnTensor, det_isEmpty]
  · rw [if_neg (fun ⟨e, he⟩ => h.2 e he : ¬ ∃ e, D.vertexOf (e, false) = u), mul_one]
    by_cases hex : ∃ e, D.vertexOf (e, true) = u
    · rw [if_pos hex]
      exact hb true (snd_endEquiv_of_isSink D hD h)
    · have hn : IsEmpty (Fin n) := ⟨fun k => Bool.false_ne_true.symm
        ((snd_endEquiv_of_isSink D hD h k).symm.trans (hempty true hex k))⟩
      rw [if_neg hex, sgnTensor, det_isEmpty]

open scoped Classical in
/-- The network sum of a graph with a matrix on every edge: over all assignments of indices to
the ends of the edges, the product of the entries of the matrices, the beginning giving the row,
and of the tensors at the vertices. -/
def networkSum (M : D.E → Matrix (Fin n) (Fin n) K) : K :=
  ∑ᶠ f : D.E × Bool → Fin n,
    (∏ᶠ e, M e (f (e, false)) (f (e, true))) * ∏ᶠ v, D.vertexTensor K n v f

/-- The network sum with finite sums and products. -/
theorem networkSum_eq [Fintype D.E] [DecidableEq D.E] [Fintype D.V]
    (M : D.E → Matrix (Fin n) (Fin n) K) :
    networkSum D M = ∑ f : D.E × Bool → Fin n,
      (∏ e, M e (f (e, false)) (f (e, true))) * ∏ v, D.vertexTensor K n v f := by
  rw [networkSum, finsum_eq_sum_of_fintype]
  simp only [finprod_eq_prod_of_fintype]

/-- Matrices attached to the vertices and acting on all the indices at them multiply the product of
the tensors by their determinants. -/
theorem sum_prod_vertexTensor [Fintype D.E] [DecidableEq D.E] [Fintype D.V] (hD : D.IsGn n)
    (Q : D.V → Matrix (Fin n) (Fin n) K) (g : D.E × Bool → Fin n) :
    ∑ f : D.E × Bool → Fin n, (∏ h, Q (D.vertexOf h) (g h) (f h)) *
        ∏ v, D.vertexTensor K n v f =
      (∏ v, D.vertexTensor K n v g) * ∏ v, (Q v).det := by
  classical
  let η := endEquiv D hD
  let Φ : (D.E × Bool → Fin n) ≃ (D.V → Fin n → Fin n) :=
    (Equiv.arrowCongr η.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)
  rw [← Finset.prod_mul_distrib]
  simp only [vertexTensor_eq D hD, ← sum_prod_mul_sgnTensor]
  rw [Fintype.prod_sum, ← Equiv.sum_comp Φ.symm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← η.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun k _ => ?_
    simp [Φ, η, vertexOf_endEquiv]
  · refine Finset.prod_congr rfl fun v _ => congrArg _ (funext fun k => ?_)
    simp [Φ, η]

open scoped Classical in
/-- **Change of frames at the vertices**: if the matrices of one assignment are those of another
multiplied on the left by a matrix at the beginning and on the right by a matrix at the end, all of
determinant one, then the two network sums are equal. -/
theorem networkSum_gauge (hD : D.IsGn n) (A B : D.V → Matrix (Fin n) (Fin n) K)
    (hA : ∀ v, (A v).det = 1) (hB : ∀ v, (B v).det = 1)
    (M : D.E → Matrix (Fin n) (Fin n) K) :
    networkSum D (fun e => A (D.src e) * M e * B (D.tgt e)) = networkSum D M := by
  have := Fintype.ofFinite D.E
  have := Fintype.ofFinite D.V
  rw [networkSum_eq, networkSum_eq]
  -- at a source the left matrix acts on the indices, at a sink the right one
  let Q : D.V → Matrix (Fin n) (Fin n) K := fun v =>
    if D.IsSource n v then (A v).transpose else B v
  have hQ : ∀ v, (Q v).det = 1 := fun v => by
    by_cases h : D.IsSource n v <;> simp [Q, h, hA, hB]
  have hsrc : ∀ e, D.IsSource n (D.src e) := fun e =>
    (hD (D.src e)).resolve_right fun h => h.2 e rfl
  have htgt : ∀ e, ¬ D.IsSource n (D.tgt e) := fun e h => h.2 e rfl
  have hexp : ∀ (f : D.E × Bool → Fin n),
      (∏ e, (A (D.src e) * M e * B (D.tgt e)) (f (e, false)) (f (e, true))) =
        ∑ g : D.E × Bool → Fin n,
          (∏ h, Q (D.vertexOf h) (g h) (f h)) * ∏ e, M e (g (e, false)) (g (e, true)) := by
    intro f
    have hterm : ∀ e, (A (D.src e) * M e * B (D.tgt e)) (f (e, false)) (f (e, true)) =
        ∑ p : Bool → Fin n, (∏ b, Q (D.vertexOf (e, b)) (p b) (f (e, b))) *
          M e (p false) (p true) := by
      intro e
      let ψ : Fin n × Fin n ≃ (Bool → Fin n) :=
        (Equiv.boolArrowEquivProd (Fin n)).symm
      rw [← ψ.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul, Fintype.prod_bool]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [ψ, Equiv.boolArrowEquivProd, Q, SikoraGraph.vertexOf, hsrc e, htgt e]
      ring
    simp only [hterm]
    rw [Fintype.prod_sum, ← Equiv.sum_comp (Equiv.curry D.E Bool (Fin n))]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib, ← Fintype.prod_prod_type']
    simp
  simp only [hexp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h := sum_prod_vertexTensor D hD Q g
  rw [Finset.prod_eq_one fun v _ => hQ v, mul_one] at h
  rw [← h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

end Skein.SLnWeb
