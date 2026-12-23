/-
The normal form of a family in pieces from the forms of the members.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.Bracket
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.CoreForm
import Canon.Lemmas.Manifold3.KKT.Universality.Reduction
import Canon.Lemmas.Manifold3.KKT.Universality.Surplus.Surplus

/-!
# The normal form from the forms of the members

Let the pieces of the members be those of open sets in the neighbourhoods, and at pairs of points
of two members, off the cores, let the form be the image of the contraction of three one-forms of
each member, one triple for each state.  If the unchanged triple has no triple product and the
changed one has that of the node forms times a number, the family has the normal form.  The new
cores are left out, being null.

## Main definitions and results

* `Manifold3.ParallelGluing.pushCovectors`: one-forms carried to the result of a surgery.
* `Manifold3.SplitFamily.hasNormalForm_of_members`: the normal form.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open Jacobi Jacobi.Diagram KKT.Node Clasper

/-- The model space of a three-manifold. -/
private abbrev 𝔼 : Type := EuclideanSpace ℝ (Fin 3)

namespace ParallelGluing

variable {M : Type*} [TopologicalSpace M] [ChartedSpace 𝔼 M] [IsManifold (𝓡 3) ∞ M] {ι : Type*}
  {N : Type*} [TopologicalSpace N] [ChartedSpace 𝔼 N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N} (G : ParallelGluing oM κ I oN)

open Classical in
/-- Covectors on the manifold carried to the result of the surgery, zero at the new cores. -/
def pushCovectors (α : M → Fin 3 → 𝔼 →ₗ[ℝ] ℝ) (y : N) (k : Fin 3) : 𝔼 →ₗ[ℝ] ℝ :=
  if hy : y ∈ G.map '' (coresOn κ I)ᶜ then
    (α hy.choose k).comp
      (show 𝔼 →L[ℝ] 𝔼 from mfderiv (𝓡 3) (𝓡 3) G.map hy.choose).inverse.toLinearMap
  else 0

/-- Their values on the images of vectors. -/
theorem pushCovectors_map (α : M → Fin 3 → 𝔼 →ₗ[ℝ] ℝ) {x : M} (hx : x ∉ coresOn κ I) (k : Fin 3)
    (u : 𝔼) :
    G.pushCovectors α (G.map x) k (mfderiv (𝓡 3) (𝓡 3) G.map x u) = α x k u := by
  have hy : G.map x ∈ G.map '' (coresOn κ I)ᶜ := mem_image_of_mem _ hx
  rw [pushCovectors, dif_pos hy, G.injOn_map hy.choose_spec.1 hx hy.choose_spec.2]
  set T : 𝔼 →L[ℝ] 𝔼 := mfderiv (𝓡 3) (𝓡 3) G.map x with hT
  obtain ⟨T', hT'⟩ : ∃ T' : 𝔼 ≃L[ℝ] 𝔼, (T' : 𝔼 →L[ℝ] 𝔼) = T :=
    ⟨(LinearEquiv.ofBijective T.toLinearMap (G.bijective_mfderiv_map hx)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  show α x k (T.inverse (T u)) = α x k u
  rw [← hT', ContinuousLinearMap.inverse_equiv]
  exact congrArg _ (T'.symm_apply_apply u)

end ParallelGluing

variable {M : BordismB.ClosedOrientedManifold 3} {k : ℕ}
  {S : Fin k → GraphClasper M.orientation (∅ : Set M.carrier)}
  {κ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → M.carrier} {U O : Fin k → Set M.carrier}

/-- The new cores of a result of surgery are null and form a closed set. -/
theorem isClosed_newCores_and_null {s : Finset (Fin k)} {N : BordismB.ClosedOrientedManifold 3}
    (G : ParallelGluing M.orientation (memberTubes κ) (memberSet S s) N.orientation) :
    IsClosed (⋃ p : memberSet S s, range fun t : ℝ => G.tube p (t, 0)) ∧
      ∀ c, MeasureTheory.volume
        (chartPiece c (⋃ p : memberSet S s, range fun t : ℝ => G.tube p (t, 0))) = 0 := by
  have hs : ∀ p : memberSet S s, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t : ℝ => G.tube p (t, 0) := fun p =>
    (G.contMDiff_tube p p.2).comp (contDiff_id.prodMk contDiff_const).contMDiff
  exact ⟨isClosed_iUnion_of_finite fun p => Manifold.isClosed_range_of_periodic (hs p).continuous
      fun t => G.tube_periodic p p.2 t 0,
    volume_chartPiece_iUnion_eq_zero fun p c => volume_chartPiece_range_eq_zero (hs p) c⟩

/-- **The normal form from the forms of the members.** -/
theorem SplitFamily.hasNormalForm_of_members {P : SplitFamily k} {D : Diagram (Fin k) Empty}
    {lam : ℝ} (hU : Pairwise fun i j => Disjoint (U i) (U j)) (hO : ∀ i, O i ⊆ U i)
    (G : ∀ I, ParallelGluing M.orientation (memberTubes κ) (memberSet S I)
      (P.manifold I).orientation)
    (hpiece : ∀ I i, P.piece I (some i) = (G I).piece (O i))
    {ends : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes × Fin 3 ≃
      Fin (S i).numEdges × Bool}
    {twist : ∀ i, Fin (S i).numEdges → Bool}
    {χ : ∀ i, Fin (S i).numLeaves ⊕ Fin (S i).numDiskLeaves ⊕ Fin (S i).numNodes →
      ℝ × ℂ → M.carrier}
    (hχ : ∀ i, IsAtlas M.orientation ∅ (S i).leaf (S i).diskLeaf (S i).node (S i).edge (ends i)
      (twist i) (χ i))
    (hUχ : ∀ i, U i = ⋃ c, χ i c '' chartDomain c)
    (hκ : ∀ i x t (w : ℂ), ‖w‖ ≤ 1 →
      κ i (ends i x) (t, w) = χ i (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))))
    {v : ∀ i, Fin (S i).numNodes} {l : ∀ i, Fin 3 → Fin (S i).numLeaves}
    (hl : ∀ i a, (ends i (Sum.inl (l i a))).1 = (ends i (Sum.inr (Sum.inr (v i, a)))).1)
    (hsupp : ∀ i, χ i (Sum.inr (Sum.inr (v i))) '' tripleSupport ⊆ O i)
    {σ : Fin 3 → ℝ} (α : Fin k → Bool → M.carrier → Fin 3 → 𝔼 →ₗ[ℝ] ℝ)
    (hfalse : ∀ i, ∀ x ∈ O i, tripleForm (α i false) x = 0)
    (htrue : ∀ i, ∀ x ∈ O i, x ∉ coresOn (memberTubes κ) (memberSet S {i}) →
      ∀ u : Fin 3 → 𝔼, tripleForm (α i true) x u = (∏ a, σ a) * nodeTriple (χ i) (v i) x u)
    (hform : ∀ I i j, i ≠ j → ∀ x ∈ O i, x ∉ coresOn (memberTubes κ) (memberSet S I) →
      ∀ y ∈ O j, y ∉ coresOn (memberTubes κ) (memberSet S I) → ∀ a b : 𝔼 × 𝔼,
        P.form I ((G I).map x, (G I).map y)
          ![(mfderiv (𝓡 3) (𝓡 3) (G I).map x a.1, mfderiv (𝓡 3) (𝓡 3) (G I).map y a.2),
            (mfderiv (𝓡 3) (𝓡 3) (G I).map x b.1, mfderiv (𝓡 3) (𝓡 3) (G I).map y b.2)] =
        lam * ∑ p, ∑ q, if D.slotPair (i, p) = (j, q) then
          α i (decide (i ∈ I)) x p a.1 * α j (decide (j ∈ I)) y q b.2 -
            α i (decide (i ∈ I)) x p b.1 * α j (decide (j ∈ I)) y q a.2 else 0) :
    P.HasNormalForm D lam (-∏ a, σ a) := by
  classical
  have hS : ∀ i, (S i).IsSurgeryTube (U i) (κ i) := fun i =>
    ⟨ends i, twist i, χ i, hχ i, hUχ i, hκ i⟩
  choose ρ hρ using fun I =>
    SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) (P.manifold I).carrier
  let Z : ∀ I, Set (P.manifold I).carrier := fun I =>
    ⋃ p : memberSet S I, range fun t : ℝ => (G I).tube p (t, 0)
  have hold : ∀ I i, ∀ z ∈ P.piece I (some i) \ Z I,
      ∃ x ∈ O i, x ∉ coresOn (memberTubes κ) (memberSet S I) ∧ (G I).map x = z := by
    rintro I i z ⟨hz, hz'⟩
    rw [hpiece] at hz
    rcases hz with ⟨x, hx, rfl⟩ | ⟨c, hc, -, t, rfl⟩
    · exact ⟨x, hx.1, hx.2, rfl⟩
    · exact absurd (mem_iUnion.2 (⟨⟨c, hc⟩, t, rfl⟩ :
        ∃ p : memberSet S I, (G I).tube c (t, 0) ∈ range fun t : ℝ => (G I).tube p (t, 0))) hz'
  have hown : ∀ i (s : Finset (Fin k)) x, x ∈ O i → x ∈ coresOn (memberTubes κ) (memberSet S s) →
      i ∈ s ∧ x ∈ coresOn (memberTubes κ) (memberSet S {i}) := by
    intro i s x hx hc
    obtain ⟨p, hp, t, rfl⟩ := mem_coresOn.1 hc
    have hpi : p.1 = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hU hne) (memberTubes_mem hS p t (by simp)) (hO i hx)
    exact ⟨hpi ▸ mem_memberSet.1 hp,
      mem_coresOn.2 ⟨p, mem_memberSet.2 (Finset.mem_singleton.2 hpi), t, rfl⟩⟩
  have hsurj : ∀ I x, x ∉ coresOn (memberTubes κ) (memberSet S I) →
      Surjective (mfderiv (𝓡 3) (𝓡 3) (G I).map x) := fun I x hx =>
    ((G I).bijective_mfderiv_map hx).2
  let β : ∀ I, Fin k → (P.manifold I).carrier → Fin 3 → 𝔼 →ₗ[ℝ] ℝ := fun I i =>
    (G I).pushCovectors (α i (decide (i ∈ I)))
  have hβ : ∀ I i x, x ∉ coresOn (memberTubes κ) (memberSet S I) → ∀ u : Fin 3 → 𝔼,
      tripleForm (β I i) ((G I).map x) (fun a => mfderiv (𝓡 3) (𝓡 3) (G I).map x (u a)) =
        tripleForm (α i (decide (i ∈ I))) x u := fun I i x hx u =>
    congrArg Matrix.det (Matrix.ext fun a b => (G I).pushCovectors_map _ hx a (u b))
  refine ⟨β, fun _ b => if b then ∏ a, σ a else 0, ρ, hρ,
    ⟨Z, fun I => isClosed_newCores_and_null (G I), fun I i j hij z hz w hw _ a b => ?_⟩,
    fun I i => ?_, fun i => by simp⟩
  · obtain ⟨x, hx, hx', rfl⟩ := hold I i z hz
    obtain ⟨y, hy, hy', rfl⟩ := hold I j w hw
    obtain ⟨a₁, ha₁⟩ := hsurj I x hx' a.1
    obtain ⟨a₂, ha₂⟩ := hsurj I y hy' a.2
    obtain ⟨b₁, hb₁⟩ := hsurj I x hx' b.1
    obtain ⟨b₂, hb₂⟩ := hsurj I y hy' b.2
    have h := hform I i j hij x hx hx' y hy hy' (a₁, a₂) (b₁, b₂)
    rw [ha₁, ha₂, hb₁, hb₂] at h
    refine h.trans (congrArg (lam * ·) (Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => ?_))
    rw [← (G I).pushCovectors_map (α i (decide (i ∈ I))) hx' p a₁,
      ← (G I).pushCovectors_map (α i (decide (i ∈ I))) hx' p b₁,
      ← (G I).pushCovectors_map (α j (decide (j ∈ I))) hy' q a₂,
      ← (G I).pushCovectors_map (α j (decide (j ∈ I))) hy' q b₂]
    erw [ha₁, ha₂, hb₁, hb₂]
  · borelize (P.manifold I).carrier
    borelize M.carrier
    have hA : MeasurableSet (P.piece I (some i) \ Z I) :=
      MeasurableSet.diff (P.measurableSet_piece I _)
        (isClosed_newCores_and_null (G I)).1.measurableSet
    rw [← regionSum_sdiff_null (isClosed_newCores_and_null (G I)).2]
    by_cases hi : i ∈ I
    · have hN : O i ⊆ ⋃ c, χ i c '' chartDomain c := hUχ i ▸ hO i
      let γ : M.carrier → Fin 3 → 𝔼 →ₗ[ℝ] ℝ := fun x a =>
        (show 𝔼 [⋀^Fin 1]→L[ℝ] ℝ from Manifold.angularForm (𝓡 3) (leafWinding (χ i) (l i a)) x
          ).toMultilinearMap.toLinearMap ![0] 0 +
        σ a • (show 𝔼 [⋀^Fin 1]→L[ℝ] ℝ from Manifold.angularForm (𝓡 3)
          (nodeWinding (χ i) (v i) a) x).toMultilinearMap.toLinearMap ![0] 0
      have hval : ∀ x, x ∉ coresOn (memberTubes κ) (memberSet S I) → ∀ a u,
          (G I).pushCovectors γ ((G I).map x) a (mfderiv (𝓡 3) (𝓡 3) (G I).map x u) =
            memberForm (χ i) (v i) (l i) σ x a u := fun x hx a u => by
        refine ((G I).pushCovectors_map γ hx a u).trans ?_
        have e : ∀ w : 𝔼, Function.update (![0] : Fin 1 → 𝔼) 0 w = ![w] := fun w => by
          funext j; fin_cases j; simp
        exact congrArg₂ (fun p q : ℝ => p + σ a * q)
          (congrArg (show 𝔼 [⋀^Fin 1]→L[ℝ] ℝ from Manifold.angularForm (𝓡 3)
            (leafWinding (χ i) (l i a)) x) (e u))
          (congrArg (show 𝔼 [⋀^Fin 1]→L[ℝ] ℝ from Manifold.angularForm (𝓡 3)
            (nodeWinding (χ i) (v i) a) x) (e u))
      have hb : decide (i ∈ I) = true := decide_eq_true hi
      have hcs : ∀ x ∈ χ i (Sum.inr (Sum.inr (v i))) '' tripleSupport,
          x ∉ coresOn (memberTubes κ) (memberSet S I) := fun x hx hc => by
        obtain ⟨p, hp, t, rfl⟩ := mem_coresOn.1 (hown i I x (hsupp i hx) hc).2
        obtain ⟨j, c⟩ := p
        obtain rfl : j = i := Finset.mem_singleton.1 (mem_memberSet.1 hp)
        obtain ⟨y, rfl⟩ := (ends j).surjective c
        exact tube_notMem_image_tripleSupport (hχ j) (v j) y t (w := 0) (by simp)
          (hκ j y t 0 (by simp) ▸ (show κ j (ends j y) (t, 0) ∈ _ from hx))
      rw [regionSum_congr (G := vertexProduct fun _ : Fin 1 => tripleForm ((G I).pushCovectors γ))
        (fun _ => hA) fun z u hz _ => ?_]
      · simp only [hb]
        refine regionSum_tripleForm_changed (hχ i) (hl i) (hρ I) (f := (G I).map) hA
          (fun x hx => ⟨((G I).contMDiffAt_map (hcs x hx)).mdifferentiableAt (by simp),
            (G I).preservesAt_map x (hcs x hx),
            ⟨hpiece I i ▸ (G I).map_mem_piece (hsupp i hx) (hcs x hx), fun hz => ?_⟩,
            hval x (hcs x hx)⟩)
          (fun x hx y hy e => (G I).injOn_map (hcs x hx) (hcs y hy) e) fun z hz hne => ?_
        · obtain ⟨p, t, ht⟩ := mem_iUnion.1 hz
          exact (G I).tube_notMem p p.2 t ⟨x, hcs x hx, ht.symm⟩
        · obtain ⟨x, hx, hx', rfl⟩ := hold I i z hz
          exact tripleForm_eq_zero_of_notMem (hχ i) (hl i) (hN hx) (hsurj I x hx')
            (hval x hx') fun e => hne (mem_image_of_mem _ e)
      · obtain ⟨x, hx, hx', hxz⟩ := hold I i (z 0) (hz 0)
        simp only [vertexProduct, Fin.prod_univ_one]
        rw [← hxz]
        choose u' hu' using fun a => hsurj I x hx' (u (0, a))
        have hxc : x ∉ coresOn (memberTubes κ) (memberSet S {i}) := fun hc => hx' <| by
          obtain ⟨p, hp, t, rfl⟩ := mem_coresOn.1 hc
          exact mem_coresOn.2 ⟨p, mem_memberSet.2
            (Finset.mem_singleton.1 (mem_memberSet.1 hp) ▸ hi), t, rfl⟩
        rw [show (fun a => u (0, a)) = fun a => mfderiv (𝓡 3) (𝓡 3) (G I).map x (u' a) from
          funext fun a => (hu' a).symm]
        erw [hβ I i x hx' u', hb, htrue i x hx hxc u',
          tripleForm_map (hχ i) (hl i) (hN hx) (hval x hx') u']
    · simp only [decide_eq_false hi, Bool.false_eq_true, if_false]
      rw [regionSum_congr (G := fun x u => (0 : ℝ) * (fun _ _ => (1 : ℝ)) x u) (fun _ => hA)
        fun z u hz _ => ?_, regionSum_const_mul, zero_mul]
      obtain ⟨x, hx, hx', hxz⟩ := hold I i (z 0) (hz 0)
      choose u' hu' using fun a => hsurj I x hx' (u (0, a))
      simp only [vertexProduct, Fin.prod_univ_one, zero_mul]
      rw [← hxz, show (fun a => u (0, a)) = fun a => mfderiv (𝓡 3) (𝓡 3) (G I).map x (u' a) from
        funext fun a => (hu' a).symm]
      erw [hβ I i x hx' u', decide_eq_false hi, hfalse i x hx]
      rfl

end Manifold3

end
