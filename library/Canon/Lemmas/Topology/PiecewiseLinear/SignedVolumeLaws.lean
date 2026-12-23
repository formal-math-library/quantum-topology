/-
Laws of signed volumes, positive cubes and orientation-preserving PL homeomorphisms.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolume
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Positive
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Convex.Intrinsic

/-!
# Laws of signed volumes

* `Geometry.SimplicialComplex.Orientation.HasSignedVolume.unique`: signed volumes are unique.
* `Geometry.SimplicialComplex.Orientation.IsPositiveCube.not_reverse`: no cube is positive for an
  orientation and for its reverse.
* `Geometry.SimplicialComplex.Orientation.IsPreservedBy.trans`: orientation-preserving PL
  homeomorphisms compose.
* `Geometry.SimplicialComplex.Orientation.IsPreservedBy.not_reverse`: one of them cannot carry an
  orientation both to an orientation and to its reverse.
* `Geometry.SimplicialComplex.image_cube_subset_simplexUnion`: in `ℝⁿ` an embedded cube lies in
  the `n`-simplices of a finite complex around it.

Cells of a finite cover of a simplex are detected on the moment curve: some cell meets it in
`n + 1` points, which are affinely independent by the Vandermonde determinant.
-/

noncomputable section

open Set Geometry

namespace Geometry.SimplicialComplex

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

/-- Two combinations of affinely independent points with the same total weight agree only when
their weights do. -/
theorem weights_eq {ι : Type*} [Fintype ι] {q : ι → E} (hq : AffineIndependent ℝ q)
    {w v : ι → ℝ} (h1 : ∑ i, w i = ∑ i, v i) (h : ∑ i, w i • q i = ∑ i, v i • q i) : w = v :=
  funext fun i => sub_eq_zero.1 <| affineIndependent_iff.1 hq Finset.univ (w - v)
    (by simp [h1]) (by simp [sub_smul, h]) i (Finset.mem_univ i)

/-- The points of the convex hull of finitely many points are their convex combinations. -/
theorem exists_weights {ι : Type*} [Fintype ι] {q : ι → E} {x : E}
    (hx : x ∈ convexHull ℝ (range q)) :
    ∃ w ∈ _root_.stdSimplex ℝ ι, ∑ i, w i • q i = x := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ q
  have hL : range q ⊆ L '' _root_.stdSimplex ℝ ι := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i,
      by simp [L, Fintype.linearCombination_apply, Pi.single_apply]⟩
  obtain ⟨w, hw, rfl⟩ := convexHull_min hL ((convex_stdSimplex ℝ ι).linear_image L) hx
  exact ⟨w, hw, by simp [L, Fintype.linearCombination_apply]⟩

/-- A convex combination of points of a convex set lies in it. -/
theorem combination_mem {ι : Type*} [Fintype ι] {q : ι → E} {S : Set E} (hS : Convex ℝ S)
    (hq : ∀ i, q i ∈ S) {w : ι → ℝ} (hw : w ∈ _root_.stdSimplex ℝ ι) : ∑ i, w i • q i ∈ S :=
  hS.sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hq i

/-- If equal convex combinations of `q` come only from equal ones of the affinely independent
points `p`, then `q` is affinely independent. -/
theorem affineIndependent_of_combinations {p : Fin (n + 1) → E} {q : Fin (n + 1) → F}
    (hp : AffineIndependent ℝ p)
    (h : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ v ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
      ∑ i, w i • q i = ∑ i, v i • q i → ∑ i, w i • p i = ∑ i, v i • p i) :
    AffineIndependent ℝ q := by
  rw [affineIndependent_iff_of_fintype]
  intro a ha hsum i
  rw [Finset.weightedVSub_eq_linear_combination _ ha] at hsum
  let S : ℝ := ∑ j, max (a j) 0
  have hneg : ∑ j, max (-a j) 0 = S := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine neg_eq_zero.1 (Eq.trans ?_ ha)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rcases le_total 0 (a j) with hj | hj <;> simp [hj]
  have hsplit : ∀ j, max (a j) 0 - max (-a j) 0 = a j := fun j => by
    rcases le_total 0 (a j) with hj | hj <;> simp [hj]
  rcases (Finset.sum_nonneg fun j _ => le_max_right (a j) 0 : 0 ≤ S).lt_or_eq with hS | hS
  · have hw : ∀ b : Fin (n + 1) → ℝ, (∀ j, 0 ≤ b j) → ∑ j, b j = S →
        (fun j => b j / S) ∈ _root_.stdSimplex ℝ (Fin (n + 1)) := fun b hb hb1 =>
      ⟨fun j => div_nonneg (hb j) hS.le, by rw [← Finset.sum_div, hb1, div_self hS.ne']⟩
    have hv := hw _ (fun j => le_max_right (-a j) 0) hneg
    have hu := hw _ (fun j => le_max_right (a j) 0) rfl
    have heq : ∑ j, (max (a j) 0 / S) • q j = ∑ j, (max (-a j) 0 / S) • q j := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
        ((Finset.smul_sum (r := S⁻¹) (f := fun j => a j • q j) (s := Finset.univ)).symm.trans
          (by rw [hsum, smul_zero]))
      rw [← sub_smul, ← sub_div, hsplit, smul_smul, div_eq_inv_mul]
    have := (div_left_inj' hS.ne').1
      (congrFun (weights_eq hp (hu.2.trans hv.2.symm) (h _ hu _ hv heq)) i)
    rw [← hsplit i, this, sub_self]
  · have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right (a j) 0).1 hS.symm i
      (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => le_max_right (-a j) 0).1
      (hneg.trans hS.symm) i (Finset.mem_univ i)
    rw [← hsplit i, h1, h2, sub_zero]

/-- If finitely many cells cover the standard simplex, one of them has `n + 1` points with a
nonzero determinant. -/
theorem exists_cell_det_ne_zero {ι : Type*} [Finite ι] (A : ι → (Fin (n + 1) → ℝ) → Prop)
    (hA : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∃ i, A i w) :
    ∃ (i : ι) (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), Q.det ≠ 0 ∧
      (∀ j, Q j ∈ _root_.stdSimplex ℝ (Fin (n + 1))) ∧ ∀ j, A i (Q j) := by
  let tot : ℕ → ℝ := fun k => ∑ l : Fin (n + 1), ((k : ℝ) + 1) ^ (l : ℕ)
  have htot : ∀ k, 0 < tot k := fun k =>
    Finset.sum_pos (fun l _ => by positivity) Finset.univ_nonempty
  let pt : ℕ → Fin (n + 1) → ℝ := fun k l => ((k : ℝ) + 1) ^ (l : ℕ) / tot k
  have hpt : ∀ k, pt k ∈ _root_.stdSimplex ℝ (Fin (n + 1)) := fun k =>
    ⟨fun l => div_nonneg (by positivity) (htot k).le,
      by simp only [pt, ← Finset.sum_div]; exact div_self (htot k).ne'⟩
  choose c hc using fun k => hA _ (hpt k)
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber c
  let k : Fin (n + 1) → ℕ := fun j => Infinite.natEmbedding (c ⁻¹' {i}) j
  have hk : Function.Injective k :=
    Subtype.val_injective.comp ((Infinite.natEmbedding _).injective.comp Fin.val_injective)
  refine ⟨i, Matrix.of fun j => pt (k j), ?_, fun j => hpt _, fun j => ?_⟩
  · have hm : (Matrix.of fun j => pt (k j)) =
        Matrix.of fun j l => (tot (k j))⁻¹ * Matrix.vandermonde (fun j => (k j : ℝ) + 1) j l := by
      ext j l
      simp [pt, div_eq_inv_mul]
    rw [hm, Matrix.det_mul_column]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (htot _).ne')
      (Matrix.det_vandermonde_ne_zero_iff.2 fun a b hab => hk ?_)
    exact_mod_cast add_right_cancel hab
  · have hj : c (k j) = i := (Infinite.natEmbedding (c ⁻¹' {i}) j).2
    rw [← hj]
    exact hc (k j)

namespace Orientation

variable [DecidableEq E] [DecidableEq F] [DecidableEq G] {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ F} {M' : SimplicialComplex ℝ G} {ω : K.Orientation n}
  {ω' : L.Orientation n} {ω'' : M'.Orientation n}

omit [DecidableEq E] in
/-- The listing of an `n`-simplex is affinely independent. -/
theorem affineIndependent_of_isOrderedFace' [DecidableEq E] {u : Fin (n + 1) → E}
    (hu : K.IsOrderedFace u) : AffineIndependent ℝ u :=
  (K.indep hu.2).comp_embedding
    ⟨fun i => (⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩ : Finset.univ.image u),
      fun _ _ h => hu.1 (congrArg Subtype.val h)⟩

/-- An `n`-simplex lies in the polyhedron. -/
theorem convexHull_subset_space' {u : Fin (n + 1) → E} (hu : K.IsOrderedFace u) :
    convexHull ℝ (range u) ⊆ K.space := by
  simpa using K.convexHull_subset_space hu.2

/-- The `n`-simplices lie in the polyhedron. -/
theorem simplexUnion_subset_space : simplexUnion K n ⊆ K.space := fun _ ⟨_, hu, hx⟩ =>
  convexHull_subset_space' hu hx

/-- A finite complex has finitely many listings of `n`-simplices. -/
theorem finite_orderedFaces (hK : K.faces.Finite) :
    {u : Fin (n + 1) → E | K.IsOrderedFace u}.Finite :=
  (Finite.pi' fun _ => hK.biUnion fun s _ => s.finite_toSet).subset fun _ hu i =>
    mem_biUnion hu.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- In a finite complex a set in the union of the `n`-simplices is covered by finitely many. -/
theorem exists_cover_iff (hK : K.faces.Finite) (S : Set E) :
    (∃ U : Finset (Fin (n + 1) → E), (∀ u ∈ U, K.IsOrderedFace u) ∧
      S ⊆ ⋃ u ∈ U, convexHull ℝ (range u)) ↔ S ⊆ simplexUnion K n := by
  constructor
  · rintro ⟨U, hU, hS⟩ x hx
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (hS hx)
    exact ⟨u, hU u hu, hxu⟩
  · intro hS
    refine ⟨(finite_orderedFaces hK).toFinset, fun u hu => (finite_orderedFaces hK).mem_toFinset.1 hu,
      fun x hx => ?_⟩
    obtain ⟨u, hu, hxu⟩ := hS hx
    exact mem_iUnion₂.2 ⟨u, (finite_orderedFaces hK).mem_toFinset.2 hu, hxu⟩

/-- If every face lies in an `n`-simplex, the `n`-simplices fill the polyhedron. -/
theorem simplexUnion_eq_space
    (h : ∀ s ∈ K.faces, ∃ u : Fin (n + 1) → E, K.IsOrderedFace u ∧ (s : Set E) ⊆ range u) :
    simplexUnion K n = K.space := by
  refine Subset.antisymm simplexUnion_subset_space fun x hx => ?_
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨u, hu, hsu⟩ := h s hs
  exact ⟨u, hu, convexHull_mono hsu hxs⟩

/-- Points of one `n`-simplex have a signed volume. -/
theorem exists_hasSignedVolume (ω : K.Orientation n) {u : Fin (n + 1) → E}
    (hu : K.IsOrderedFace u) {p : Fin (n + 1) → E} (hp : ∀ i, p i ∈ convexHull ℝ (range u)) :
    ∃ c, ω.HasSignedVolume p c := by
  choose M hM hMp using fun i => exists_weights (hp i)
  exact ⟨_, u, Matrix.of M, hu, fun i j => (hM i).1 j, fun i => (hM i).2,
    fun i => (hMp i).symm, rfl⟩

/-- The signed volume is multiplied by the determinant of convex combinations. -/
theorem HasSignedVolume.combination {p : Fin (n + 1) → E} {c : ℝ} (h : ω.HasSignedVolume p c)
    {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : ∀ j, Q j ∈ _root_.stdSimplex ℝ (Fin (n + 1))) :
    ω.HasSignedVolume (fun i => ∑ j, Q i j • p j) (Q.det * c) := by
  obtain ⟨u, M, hu, h0, h1, hp, rfl⟩ := h
  refine ⟨u, Q * M, hu,
    fun i j => (Finset.sum_nonneg fun k _ => mul_nonneg ((hQ i).1 k) (h0 k j)).trans_eq
      Matrix.mul_apply.symm,
    fun i => ?_, fun i => ?_, by rw [Matrix.det_mul]; ring⟩
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h1, (hQ i).2]
  · simp only [hp, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm

/-- Points have a signed volume other than `0` exactly when they are affinely independent. -/
theorem HasSignedVolume.ne_zero_iff {p : Fin (n + 1) → E} {c : ℝ} (h : ω.HasSignedVolume p c) :
    c ≠ 0 ↔ AffineIndependent ℝ p := by
  obtain ⟨u, M, hu, -, h1, hp, rfl⟩ := h
  have hω : (ω.toFun u : ℝ) ≠ 0 := by
    rcases ω.toFun_eq_one_or u hu with e | e <;> simp [e]
  have hcomb : ∀ a : Fin (n + 1) → ℝ, ∑ i, a i • p i = ∑ j, Matrix.vecMul a M j • u j := fun a => by
    simp only [hp, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have htot : ∀ a : Fin (n + 1) → ℝ, ∑ j, Matrix.vecMul a M j = ∑ i, a i := fun a => by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h1]
  rw [mul_ne_zero_iff, and_iff_right hω, affineIndependent_iff_of_fintype]
  constructor
  · intro hdet a ha hsum i
    rw [Finset.weightedVSub_eq_linear_combination _ ha, hcomb] at hsum
    have h0 : Matrix.vecMul a M = 0 :=
      weights_eq (v := 0) (affineIndependent_of_isOrderedFace' hu) (by simp [htot, ha])
        (by simpa using hsum)
    by_contra hi
    exact hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨a, fun e => hi (by simp [e]), h0⟩)
  · intro hind hdet
    obtain ⟨a, ha0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    have hs : ∑ i, a i = 0 := by rw [← htot, ha]; simp
    exact ha0 (funext fun i => hind a hs
      (by rw [Finset.weightedVSub_eq_linear_combination _ hs, hcomb, ha]; simp) i)

/-- The signed volume of `n + 1` points does not depend on the `n`-simplex and the listing. -/
theorem HasSignedVolume.unique {p : Fin (n + 1) → E} {c c' : ℝ} (h : ω.HasSignedVolume p c)
    (h' : ω.HasSignedVolume p c') : c = c' := by
  by_cases hc : c = 0
  · by_contra hne
    exact h.ne_zero_iff.not_right.1 (by simpa using hc) (h'.ne_zero_iff.1 fun e => hne (hc.trans e.symm))
  obtain ⟨u, M, hu, h0, h1, hp, rfl⟩ := h
  obtain ⟨u', M', hu', h0', h1', hp', rfl⟩ := h'
  have hdet : M.det ≠ 0 := fun e => hc (by simp [e])
  have hmem : ∀ i, p i ∈ convexHull ℝ (range u) ∧ p i ∈ convexHull ℝ (range u') := fun i => by
    rw [hp i]
    refine ⟨combination_mem (convex_convexHull ℝ _)
      (fun j => subset_convexHull ℝ _ (mem_range_self j)) ⟨h0 i, h1 i⟩, ?_⟩
    rw [← hp i, hp' i]
    exact combination_mem (convex_convexHull ℝ _)
      (fun j => subset_convexHull ℝ _ (mem_range_self j)) ⟨h0' i, h1' i⟩
  have hmaps : ∀ j, u j ∈ range u' := fun j => by
    by_contra hj
    refine hdet (Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_)
    have hsub : p i ∈ convexHull ℝ (u '' {j}ᶜ) := by
      refine convexHull_mono ?_ (K.inter_subset_convexHull hu.2 hu'.2
        ⟨by simpa using (hmem i).1, by simpa using (hmem i).2⟩)
      rintro x ⟨hx, hx'⟩
      simp only [Finset.coe_image, Finset.coe_univ, image_univ] at hx hx'
      obtain ⟨k, rfl⟩ := hx
      exact ⟨k, fun hk => hj (hk ▸ hx'), rfl⟩
    have : u '' {j}ᶜ ⊆ Fintype.linearCombination ℝ u ''
        (_root_.stdSimplex ℝ (Fin (n + 1)) ∩ {w | w j = 0}) := by
      rintro _ ⟨k, hk, rfl⟩
      refine ⟨Pi.single k 1, ⟨single_mem_stdSimplex ℝ k, ?_⟩,
        by simp [Fintype.linearCombination_apply, Pi.single_apply]⟩
      exact Pi.single_eq_of_ne (Ne.symm (by simpa using hk)) _
    obtain ⟨w, ⟨hw, hwj⟩, hwp⟩ := convexHull_min this
      (((convex_stdSimplex ℝ _).inter (fun x hx y hy a b _ _ _ => by
        simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply] at hx hy ⊢
        simp [hx, hy])).linear_image _) hsub
    rw [weights_eq (affineIndependent_of_isOrderedFace' hu) ((h1 i).trans hw.2.symm)
      (by rw [← hp i, ← hwp]; simp [Fintype.linearCombination_apply])]
    exact hwj
  choose π hπ using hmaps
  have hinj : Function.Injective π := fun a b e => hu.1 (by rw [← hπ a, ← hπ b, e])
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective π ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  have hu_eq : u = u' ∘ τ := funext fun j => (hπ j).symm
  have hM : M' = M.submatrix id τ.symm := by
    ext i j
    refine congrFun (weights_eq (affineIndependent_of_isOrderedFace' hu') (w := M' i)
      (v := fun j => M i (τ.symm j)) ?_ ?_) j
    · rw [h1' i, τ.symm.sum_comp (fun j => M i j), h1 i]
    · rw [← hp' i, hp i, hu_eq]
      exact Eq.trans (by simp) (Equiv.sum_comp τ fun j => M i (τ.symm j) • u' j)
  rw [hu_eq, ω.toFun_comp_perm, hM, Matrix.det_permute']
  simp only [Equiv.Perm.sign_symm]
  push_cast
  ring

/-- Reversing the orientation negates signed volumes. -/
theorem hasSignedVolume_reverse {p : Fin (n + 1) → E} {c : ℝ} :
    ω.reverse.HasSignedVolume p c ↔ ω.HasSignedVolume p (-c) := by
  constructor <;> rintro ⟨u, M, hu, h0, h1, hp, hc⟩ <;> refine ⟨u, M, hu, h0, h1, hp, ?_⟩
  · simp [hc, Orientation.reverse]
  · simp [Orientation.reverse, ← hc]

/-- In any piece of a finite complex that a cube covers, some small simplex has nonzero volumes
on both sides. -/
theorem IsPositiveCube.exists_volumes {g : (Fin n → ℝ) → E} (h : ω.IsPositiveCube g) :
    ∃ (p : Fin (n + 1) → Fin n → ℝ) (c : ℝ), (∀ i, p i ∈ Icc (-1) 1) ∧
      (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
        g (∑ i, w i • p i) = ∑ i, w i • g (p i)) ∧
      ω.HasSignedVolume (fun i => g (p i)) c ∧ standardVolume p ≠ 0 ∧ c ≠ 0 := by
  obtain ⟨⟨hinj, T, hT, -, S, hS, hST, hS'⟩, ⟨U, hU, hgU⟩, -⟩ := h
  let v : Fin (n + 1) → Fin n → ℝ := Fin.cons 0 fun k => Pi.single k 1
  have hv : ∀ i, v i ∈ Icc (-1 : Fin n → ℝ) 1 := fun i => by
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [v]
    · simp only [v, Fin.cons_succ]
      constructor <;> intro l <;> by_cases hl : l = k <;> simp [hl]
  have hvol : rowsDet v = 1 := by
    rw [rowsDet, Matrix.det_of_isLowerTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      refine Fin.cases ?_ (fun k => ?_) i <;> simp [v]
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j <;> intro hij
      · simp at hij
      · simp [v]
      · exact absurd (OrderDual.toDual_lt_toDual.1 hij) (Fin.not_lt.2 (Fin.zero_le _))
      · have : l ≠ k := fun e => by simp [e] at hij
        simp [v, this]
  have : Finite S.faces := hS.to_subtype
  obtain ⟨⟨⟨t, ht⟩, ⟨u, hu⟩⟩, Q, hdet, hQ, hA⟩ := exists_cell_det_ne_zero
    (fun (i : S.faces × U) w => (∑ j, w j • v j) ∈ convexHull ℝ (i.1.1 : Set (Fin n → ℝ)) ∧
      g (∑ j, w j • v j) ∈ convexHull ℝ (range i.2.1))
    (fun w hw => by
      have hx := combination_mem (convex_Icc _ _) hv hw
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 ((hST.trans hT).ge hx)
      obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (hgU ⟨_, hx, rfl⟩)
      exact ⟨(⟨t, ht⟩, ⟨u, hu⟩), hxt, hxu⟩)
  obtain ⟨a, ha⟩ := hS' t ht
  let p : Fin (n + 1) → Fin n → ℝ := fun i => ∑ j, Q i j • v j
  have hp : ∀ i, p i ∈ Icc (-1 : Fin n → ℝ) 1 := fun i =>
    combination_mem (convex_Icc _ _) hv (hQ i)
  have hga : ∀ x ∈ convexHull ℝ (t : Set (Fin n → ℝ)), g x = a x := fun x hx =>
    ha ⟨x, hST ▸ S.convexHull_subset_space ht hx⟩ hx
  have haff : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
      g (∑ i, w i • p i) = ∑ i, w i • g (p i) := fun w hw => by
    rw [hga _ (combination_mem (convex_convexHull ℝ _) (fun i => (hA i).1) hw),
      Finset.sum_congr rfl fun i _ => show w i • g (p i) = w i • a (p i) by rw [hga _ (hA i).1],
      ← Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
      Finset.map_affineCombination _ _ _ hw.2,
      Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
    rfl
  have hvp : standardVolume p ≠ 0 := by
    rw [show standardVolume p = rowsDet p from rfl,
      rowsDet_combination v p Q (fun i => (hQ i).2) (fun i => rfl), hvol, mul_one]
    exact hdet
  have hpind : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_of_fintype]
    intro b hb hsum i
    rw [Finset.weightedVSub_eq_linear_combination _ hb] at hsum
    by_contra hi
    refine hvp (Matrix.exists_vecMul_eq_zero_iff.1 ⟨b, fun e => hi (by simp [e]), funext fun l => ?_⟩)
    refine Fin.cases ?_ (fun k => ?_) l
    · simpa [Matrix.vecMul, dotProduct] using hb
    · simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hsum k
  obtain ⟨c, hc⟩ := exists_hasSignedVolume ω (hU u hu) (p := fun i => g (p i)) fun i => (hA i).2
  refine ⟨p, c, hp, haff, hc, hvp, hc.ne_zero_iff.2 ?_⟩
  refine affineIndependent_of_combinations hpind fun w hw w' hw' e => ?_
  exact hinj (combination_mem (convex_Icc _ _) hp hw) (combination_mem (convex_Icc _ _) hp hw')
    (by rw [haff w hw, haff w' hw']; exact e)

/-- No cube is positive for an orientation and for its reverse. -/
theorem IsPositiveCube.not_reverse {g : (Fin n → ℝ) → E} (h : ω.IsPositiveCube g) :
    ¬ω.reverse.IsPositiveCube g := by
  intro h'
  obtain ⟨p, c, hp, haff, hc, hv, hc0⟩ := h.exists_volumes
  have h1 := h.2.2 p c hp haff hc
  have h2 := h'.2.2 p (-c) hp haff (hasSignedVolume_reverse.2 (by simpa using hc))
  exact mul_ne_zero hv hc0 (le_antisymm (by linarith) h1)

/-- In a simplex whose image stays among the `n`-simplices of a finite complex, some small
simplex goes affinely into one of them, with nonzero volumes. -/
theorem exists_piece (e : PLEquiv K L) (ω' : L.Orientation n) {u : Fin (n + 1) → E}
    (hu : K.IsOrderedFace u) {p : Fin (n + 1) → K.space}
    (hp : ∀ i, (p i : E) ∈ convexHull ℝ (range u))
    (hind : AffineIndependent ℝ fun i => (p i : E))
    (hL : ∀ x : K.space, (x : E) ∈ convexHull ℝ (range u) →
      (e.toEquiv x : F) ∈ simplexUnion L n) :
    ∃ (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (q : Fin (n + 1) → K.space) (c : ℝ),
      Q.det ≠ 0 ∧ (∀ j, Q j ∈ _root_.stdSimplex ℝ (Fin (n + 1))) ∧
      (∀ i, (q i : E) = ∑ j, Q i j • (p j : E)) ∧
      (∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ x : K.space,
        (x : E) = ∑ i, w i • (q i : E) → (e.toEquiv x : F) = ∑ i, w i • (e.toEquiv (q i) : F)) ∧
      ω'.HasSignedVolume (fun i => (e.toEquiv (q i) : F)) c ∧ c ≠ 0 := by
  obtain ⟨-, T, hT, hTK, hT'⟩ := e.isPLMap_toFun
  have hUfin : {u : Fin (n + 1) → F | L.IsOrderedFace u}.Finite :=
    finite_orderedFaces e.isPLMap_invFun.1
  have := hT.to_subtype
  have := hUfin.to_subtype
  obtain ⟨⟨⟨t, ht⟩, ⟨u', hu'⟩⟩, Q, hdet, hQ, hA⟩ := exists_cell_det_ne_zero
    (fun (i : T.faces × {u : Fin (n + 1) → F | L.IsOrderedFace u}) w =>
      ∃ x : K.space, (x : E) = ∑ j, w j • (p j : E) ∧
        (x : E) ∈ convexHull ℝ (i.1.1 : Set E) ∧
        (e.toEquiv x : F) ∈ convexHull ℝ (range i.2.1))
    (fun w hw => by
      have hx := combination_mem (convex_convexHull ℝ _) hp hw
      have hxK := convexHull_subset_space' hu hx
      obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 (hTK.ge hxK)
      obtain ⟨u', hu', hxu⟩ := hL ⟨_, hxK⟩ hx
      exact ⟨(⟨t, ht⟩, ⟨u', hu'⟩), ⟨_, hxK⟩, rfl, hxt, hxu⟩)
  choose q hqv hqt hqu using hA
  obtain ⟨a, ha⟩ := hT' t ht
  have haff : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ x : K.space,
      (x : E) = ∑ i, w i • (q i : E) →
        (e.toEquiv x : F) = ∑ i, w i • (e.toEquiv (q i) : F) := fun w hw x hx => by
    have hxt : (x : E) ∈ convexHull ℝ (t : Set E) :=
      hx ▸ combination_mem (convex_convexHull ℝ _) hqt hw
    have e1 : (e.toEquiv x : F) = a x := ha x hxt
    have e2 : ∀ i, (e.toEquiv (q i) : F) = a (q i) := fun i => ha (q i) (hqt i)
    rw [e1, Finset.sum_congr rfl fun i _ =>
        show w i • (e.toEquiv (q i) : F) = w i • a (q i) by rw [e2],
      hx, ← Finset.affineCombination_eq_linear_combination _ _ _ hw.2,
      Finset.map_affineCombination _ _ _ hw.2,
      Finset.affineCombination_eq_linear_combination _ _ _ hw.2]
    rfl
  obtain ⟨c₀, hc₀⟩ := exists_hasSignedVolume (ω := ω') hu' hqu
  obtain ⟨M, hM, hMp⟩ : ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      (∀ i, M i ∈ _root_.stdSimplex ℝ (Fin (n + 1))) ∧ ∀ i, ∑ j, M i j • u j = (p i : E) := by
    choose M hM hMp using fun i => exists_weights (hp i)
    exact ⟨M, hM, hMp⟩
  have hqind : AffineIndependent ℝ fun i => (q i : E) := by
    rw [affineIndependent_iff_of_fintype]
    intro b hb hsum i
    rw [Finset.weightedVSub_eq_linear_combination _ hb] at hsum
    have htot : ∑ j, Matrix.vecMul b Q j = 0 := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, (hQ _).2, hb]
    have h0 : Matrix.vecMul b Q = 0 := weights_eq (v := 0) hind (by simpa using htot) (by
      refine Eq.trans ?_ (hsum.trans (by simp))
      simp only [hqv, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm)
    by_contra hi
    exact hdet (Matrix.exists_vecMul_eq_zero_iff.1 ⟨b, fun e => hi (by simp [e]), h0⟩)
  refine ⟨Q, q, c₀, hdet, hQ, hqv, haff, hc₀, hc₀.ne_zero_iff.2 ?_⟩
  refine affineIndependent_of_combinations hqind fun w hw w' hw' heq => ?_
  have hmem : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∑ i, w i • (q i : E) ∈ K.space :=
    fun w hw => convexHull_subset_space' hu
      (combination_mem (convex_convexHull ℝ _)
        (fun i => hqv i ▸ combination_mem (convex_convexHull ℝ _) hp (hQ i)) hw)
  have := (haff w hw ⟨_, hmem w hw⟩ rfl).trans (heq.trans (haff w' hw' ⟨_, hmem w' hw'⟩ rfl).symm)
  exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext this))

/-- A PL homeomorphism over the identity preserves each orientation. -/
theorem isPreservedBy_of_forall_eq (e : PLEquiv K K) (he : ∀ x, e.toEquiv x = x) :
    ω.IsPreservedBy ω e := by
  refine ⟨fun x => by rw [he], fun p c c' _ hc hc' => ?_⟩
  simp only [he] at hc'
  rw [hc.unique hc']
  exact mul_self_nonneg c'

/-- Reversing both orientations changes nothing. -/
theorem isPreservedBy_reverse_iff {e : PLEquiv K L} :
    ω.reverse.IsPreservedBy ω'.reverse e ↔ ω.IsPreservedBy ω' e := by
  refine and_congr_right fun _ => ⟨fun h p c c' ha hc hc' => ?_, fun h p c c' ha hc hc' => ?_⟩
  · simpa using h p (-c) (-c') ha (hasSignedVolume_reverse.2 (by simpa using hc))
      (hasSignedVolume_reverse.2 (by simpa using hc'))
  · simpa using h p (-c) (-c') ha (hasSignedVolume_reverse.1 hc) (hasSignedVolume_reverse.1 hc')

/-- The inverse of an orientation-preserving PL homeomorphism preserves orientation. -/
theorem IsPreservedBy.symm {e : PLEquiv K L} (h : ω.IsPreservedBy ω' e) :
    ω'.IsPreservedBy ω e.symm := by
  refine ⟨fun y => ?_, fun p c c' ha hc hc' => ?_⟩
  · simpa [PLEquiv.symm] using (h.1 (e.toEquiv.symm y)).symm
  · have hc0 := hc
    obtain ⟨u, M, hu, h0, h1, hp, -⟩ := hc0
    refine (mul_comm c c').symm ▸ h.2 (fun i => e.toEquiv.symm (p i)) c' c (fun w hw x hx => ?_)
      hc' (by simpa using hc)
    have hy : ∑ i, w i • (p i : F) ∈ L.space := convexHull_subset_space' hu <| by
      refine combination_mem (convex_convexHull ℝ _) (fun i => ?_) hw
      rw [show (p i : F) = _ from hp i]
      exact combination_mem (convex_convexHull ℝ _) (fun j => subset_convexHull ℝ _ (mem_range_self j))
        ⟨h0 i, h1 i⟩
    have hx' : e.toEquiv.symm ⟨_, hy⟩ = x := Subtype.ext ((ha w hw ⟨_, hy⟩ rfl).trans hx.symm)
    rw [← hx']
    simp

/-- Orientation-preserving PL homeomorphisms compose. -/
theorem IsPreservedBy.trans {e : PLEquiv K L} {f : PLEquiv L M'} (h : ω.IsPreservedBy ω' e)
    (h' : ω'.IsPreservedBy ω'' f) : ω.IsPreservedBy ω'' (e.trans f) := by
  refine ⟨fun x => (h.1 x).trans (h'.1 _), fun p c c'' ha hc hc'' => ?_⟩
  by_cases hz : c = 0
  · simp [hz]
  have hc0 := hc
  obtain ⟨u, M, hu, h0, h1, hp, -⟩ := hc0
  have hpu : ∀ i, (p i : E) ∈ convexHull ℝ (range u) := fun i => by
    rw [show (p i : E) = _ from hp i]
    exact combination_mem (convex_convexHull ℝ _) (fun j => subset_convexHull ℝ _ (mem_range_self j))
      ⟨h0 i, h1 i⟩
  obtain ⟨Q, q, c', hdet, hQ, hq, haff, hc', hc'0⟩ := exists_piece e ω' hu hpu
    (hc.ne_zero_iff.1 hz) (fun x hx => (h.1 x).1 ⟨u, hu, hx⟩)
  have hqc : ω.HasSignedVolume (fun i => (q i : E)) (Q.det * c) := by
    simpa only [← hq] using hc.combination hQ
  have hfe : ∀ i, ((e.trans f).toEquiv (q i) : G) = ∑ j, Q i j • ((e.trans f).toEquiv (p j) : G) :=
    fun i => ha (Q i) (hQ i) (q i) (hq i)
  have hqc'' : ω''.HasSignedVolume (fun i => ((e.trans f).toEquiv (q i) : G)) (Q.det * c'') := by
    simpa only [← hfe] using hc''.combination hQ
  have ha' : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∀ y : L.space,
      (y : F) = ∑ i, w i • (e.toEquiv (q i) : F) →
        (f.toEquiv y : G) = ∑ i, w i • (f.toEquiv (e.toEquiv (q i)) : G) := fun w hw y hy => by
    have hxK : ∑ i, w i • (q i : E) ∈ K.space := convexHull_subset_space' hu
      (combination_mem (convex_convexHull ℝ _)
        (fun i => hq i ▸ combination_mem (convex_convexHull ℝ _) hpu (hQ i)) hw)
    have hey : e.toEquiv ⟨_, hxK⟩ = y := Subtype.ext ((haff w hw ⟨_, hxK⟩ rfl).trans hy.symm)
    let v : Fin (n + 1) → ℝ := fun j => ∑ i, w i * Q i j
    have hv : v ∈ _root_.stdSimplex ℝ (Fin (n + 1)) :=
      ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hQ i).1 j), by
        simp only [v]
        rw [Finset.sum_comm]
        simp [← Finset.mul_sum, (hQ _).2, hw.2]⟩
    have hfx := ha v hv ⟨_, hxK⟩ (by
      simp only [v, hq, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm)
    rw [← hey]
    refine hfx.trans ?_
    have hfe' : ∀ i, (f.toEquiv (e.toEquiv (q i)) : G) =
        ∑ j, Q i j • ((e.trans f).toEquiv (p j) : G) := hfe
    simp only [hfe', v, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  have s1 := h.2 q _ _ haff hqc hc'
  have s2 := h'.2 (fun i => e.toEquiv (q i)) _ _ ha' hc' hqc''
  have s := mul_nonneg s1 s2
  have hd : 0 < Q.det ^ 2 * c' ^ 2 := by positivity
  exact (mul_nonneg_iff_of_pos_left hd).1 (le_trans s (le_of_eq (by ring)))

/-- A PL homeomorphism cannot carry an orientation of some `n`-simplices both to an orientation
and to its reverse. -/
theorem IsPreservedBy.not_reverse {e : PLEquiv K L} (h : ω.IsPreservedBy ω' e)
    (hK : ∃ u : Fin (n + 1) → E, K.IsOrderedFace u) : ¬ω.IsPreservedBy ω'.reverse e := by
  intro h'
  obtain ⟨u, hu⟩ := hK
  let p : Fin (n + 1) → K.space := fun i =>
    ⟨u i, convexHull_subset_space' hu (subset_convexHull ℝ _ ⟨i, rfl⟩)⟩
  obtain ⟨Q, q, c', hdet, hQ, hq, haff, hc', hc'0⟩ := exists_piece e ω' hu (p := p)
    (fun i => subset_convexHull ℝ _ ⟨i, rfl⟩) (affineIndependent_of_isOrderedFace' hu)
    (fun x hx => (h.1 x).1 ⟨u, hu, hx⟩)
  have hq' : ω.HasSignedVolume (fun i => (q i : E)) ((ω.toFun u : ℝ) * Q.det) :=
    ⟨u, Q, hu, fun i => (hQ i).1, fun i => (hQ i).2, hq, rfl⟩
  have h1 := h.2 q _ _ haff hq' hc'
  have h2 := h'.2 q _ (-c') haff hq' (hasSignedVolume_reverse.2 (by simpa using hc'))
  have hω : (ω.toFun u : ℝ) ≠ 0 := by
    rcases ω.toFun_eq_one_or u hu with e | e <;> simp [e]
  exact mul_ne_zero (mul_ne_zero hω hdet) hc'0 (le_antisymm (by linarith) h1)

end Orientation

/-- In `ℝⁿ` a cube embedded in a finite complex lies in the union of its `n`-simplices. -/
theorem image_cube_subset_simplexUnion {K : SimplicialComplex ℝ (Fin n → ℝ)}
    (hK : K.faces.Finite) {g : (Fin n → ℝ) → Fin n → ℝ} (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (h : g '' Icc (-1) 1 ⊆ K.space) : g '' Icc (-1) 1 ⊆ Orientation.simplexUnion K n := by
  classical
  let C : Set (Fin n → ℝ) := ⋃ s ∈ {s | s ∈ K.faces ∧ s.card = n + 1}, convexHull ℝ (s : Set _)
  have hCU : C ⊆ Orientation.simplexUnion K n := fun x hx => by
    obtain ⟨s, ⟨hs, hcard⟩, hxs⟩ := mem_iUnion₂.1 hx
    let u : Fin (n + 1) → Fin n → ℝ := fun i => (s.equivFinOfCardEq hcard).symm i
    have hu : Finset.univ.image u = s := Finset.eq_of_subset_of_card_le
      (fun y hy => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact ((s.equivFinOfCardEq hcard).symm i).2)
      (by rw [Finset.card_image_of_injective _
          (show Function.Injective u from Subtype.val_injective.comp (Equiv.injective _)),
        Finset.card_univ, Fintype.card_fin, hcard])
    refine ⟨u, ⟨Subtype.val_injective.comp (Equiv.injective _), hu.symm ▸ hs⟩, ?_⟩
    rw [← image_univ, ← Finset.coe_univ, ← Finset.coe_image, hu]
    exact hxs
  have hCc : IsClosed C := (hK.subset fun s hs => hs.1).isClosed_biUnion fun s _ =>
    (s.finite_toSet.isClosed_convexHull ℝ)
  have hthin : ∀ s ∈ K.faces, s.card ≠ n + 1 →
      interior (convexHull ℝ (s : Set (Fin n → ℝ))) = ∅ := by
    intro s hs hcard
    by_contra hne
    refine hcard ?_
    have htop := interior_convexHull_nonempty_iff_affineSpan_eq_top.1 (nonempty_iff_ne_empty.2 hne)
    have := (K.indep hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.1 (by simpa using htop)
    simpa using this
  have hint : interior K.space ⊆ C := by
    refine fun x hx => by_contra fun hxC => ?_
    let R : Set (Finset (Fin n → ℝ)) := {s | s ∈ K.faces ∧ s.card ≠ n + 1}
    have hR : R.Finite := hK.subset fun s hs => hs.1
    have hsub : interior K.space \ C ⊆ ⋃ s ∈ R, convexHull ℝ (s : Set (Fin n → ℝ)) := by
      rintro y ⟨hy, hyC⟩
      obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 (interior_subset hy)
      exact mem_iUnion₂.2 ⟨s, ⟨hs, fun hc => hyC (mem_iUnion₂.2 ⟨s, ⟨hs, hc⟩, hys⟩)⟩, hys⟩
    have hempty : interior (⋃ s ∈ R, convexHull ℝ (s : Set (Fin n → ℝ))) = ∅ :=
      Set.Finite.induction_on_subset R hR (by simp) fun {a s} ha _ _ ih => by
        rw [biUnion_insert, interior_union_isClosed_of_interior_empty
          (a.finite_toSet.isClosed_convexHull ℝ) ih]
        exact hthin a ha.1 ha.2
    exact (hempty ▸ (interior_maximal hsub (isOpen_interior.sdiff hCc)) ⟨hx, hxC⟩ :
      x ∈ (∅ : Set (Fin n → ℝ)))
  refine fun y hy => hCU (hCc.closure_subset_iff.2 ?_ (show y ∈ closure (g '' interior (Icc (-1) 1))
    from ?_))
  · rintro _ ⟨p, hp, rfl⟩
    exact hint (interior_mono h
      (Brouwer.mem_interior_image_of_injOn rfl hg.continuousOn hg.1 hp))
  · obtain ⟨p, hp, rfl⟩ := hy
    refine ((hg.continuousOn p hp).mono interior_subset).mem_closure_image ?_
    rw [(convex_Icc (𝕜 := ℝ) (-1 : Fin n → ℝ) 1).closure_interior_eq_closure_of_nonempty_interior
      ⟨0, zero_mem_interior_cube n⟩]
    exact subset_closure hp

/-- In `ℝⁿ` a PL embedded cube of a finite complex that multiplies determinants by a nonnegative
number is positive. -/
theorem isPositiveCube_of_rowsDet {K : SimplicialComplex ℝ (Fin n → ℝ)} (hK : K.faces.Finite)
    {g : (Fin n → ℝ) → Fin n → ℝ} (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (h : g '' Icc (-1) 1 ⊆ K.space) {r : ℝ} (hr : 0 ≤ r)
    (hdet : ∀ p : Fin (n + 1) → Fin n → ℝ, rowsDet (fun i => g (p i)) = r * rowsDet p) :
    (euclideanOrientation K).IsPositiveCube g := by
  refine ⟨hg, (Orientation.exists_cover_iff hK _).2 (image_cube_subset_simplexUnion hK hg h),
    fun p c _ _ hc => ?_⟩
  obtain ⟨u, M, hu, -, h1, hp, rfl⟩ := hc
  have e1 := rowsDet_combination u _ M h1 hp
  rw [hdet] at e1
  have hpos := euclideanOrientation_apply hu
  by_cases hr0 : r = 0
  · have : M.det * rowsDet u = 0 := by rw [← e1, hr0, zero_mul]
    have hM : M.det = 0 := (mul_eq_zero.1 this).resolve_right (right_ne_zero_of_mul hpos.ne')
    simp [hM]
  refine nonneg_of_mul_nonneg_left ?_ (mul_pos (lt_of_le_of_ne hr (Ne.symm hr0)) hpos)
  rw [show Orientation.standardVolume p = rowsDet p from rfl]
  have key : rowsDet p * ((((euclideanOrientation K).toFun u : ℝ)) * M.det) *
      (r * (((euclideanOrientation K).toFun u : ℝ) * rowsDet u)) =
      (((euclideanOrientation K).toFun u : ℝ) * (r * rowsDet p)) ^ 2 := by
    linear_combination (-(((euclideanOrientation K).toFun u : ℝ)) ^ 2 * r * rowsDet p) * e1
  rw [key]
  exact sq_nonneg _

/-- In `ℝⁿ` a cube that multiplies determinants by a negative number is not positive. -/
theorem not_isPositiveCube_of_rowsDet {K : SimplicialComplex ℝ (Fin n → ℝ)}
    {g : (Fin n → ℝ) → Fin n → ℝ} {r : ℝ} (hr : r < 0)
    (hdet : ∀ p : Fin (n + 1) → Fin n → ℝ, rowsDet (fun i => g (p i)) = r * rowsDet p) :
    ¬(euclideanOrientation K).IsPositiveCube g := by
  intro h
  obtain ⟨p, c, hp, haff, hc, hv, hc0⟩ := h.exists_volumes
  have h1 := h.2.2 p c hp haff hc
  obtain ⟨u, M, hu, -, hM, hpu, rfl⟩ := hc
  have e1 := rowsDet_combination u _ M hM hpu
  rw [hdet] at e1
  have hω := euclideanOrientation_apply hu
  rw [show Orientation.standardVolume p = rowsDet p from rfl] at h1 hv
  have h2 : r * ((rowsDet p * (((euclideanOrientation K).toFun u : ℝ) * M.det)) *
      (((euclideanOrientation K).toFun u : ℝ) * rowsDet u)) =
      (((euclideanOrientation K).toFun u : ℝ) * (r * rowsDet p)) ^ 2 := by
    linear_combination (-(((euclideanOrientation K).toFun u : ℝ)) ^ 2 * r * rowsDet p) * e1
  have hne : ((euclideanOrientation K).toFun u : ℝ) * (r * rowsDet p) ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul hω.ne') (mul_ne_zero hr.ne hv)
  nlinarith [pow_two_pos_of_ne_zero hne, mul_nonneg (mul_nonneg h1 hω.le) (neg_nonneg.2 hr.le)]

end Geometry.SimplicialComplex
