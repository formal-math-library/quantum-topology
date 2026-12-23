import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldIndices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CorrespondsSubdivide
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldIndex

/-!
# The indices of fields that are singular fields near the flags

A field that is, next to a barycentre, the singular field of a triangulation or its negative has
there the index of that field. The zeros of the singular field of a barycentric subdivision off a
full subcomplex are the barycentres of the simplices of the flags that end off it, and those where
a greatest coordinate is off it come from the flags that start off it. A field read in space with
its zeros at finitely many given points has as chain of indices the sum over these points.

## Main results

* `Canon.SmoothTriangulation.fieldIndex_pullVector_of_eventuallyEq`
* `Canon.SmoothTriangulation.fieldIndex_pullVector_of_eventuallyEq_neg`
* `Canon.SmoothTriangulation.exists_flag_of_stiefelField_eq_zero`
* `Canon.FieldDegree.isSingularField_image_and_sum_fieldIndex`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace FieldDegree

/-- A field with its zeros among finitely many different points, of known indices, is singular
there and has as chain of indices their sum. -/
theorem isSingularField_image_and_sum_fieldIndex {Z : Set (EuclideanSpace ℝ (Fin 3))}
    {g : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    (hg : ContinuousOn g Z) {Φ : Type*} [Fintype Φ] {u : Φ → (EuclideanSpace ℝ (Fin 3))}
        (hu : Function.Injective u)
    (huZ : ∀ φ, u φ ∈ Z) (hzero : ∀ x ∈ Z, g x = 0 → x ∈ range u) {k : Φ → ℤ}
    (hk : ∀ φ, fieldIndex g (u φ) = k φ) :
    IsSingularField Z g (Finset.univ.map ⟨u, hu⟩) ∧
      ∑ p ∈ Finset.univ.map ⟨u, hu⟩, fieldIndex g p • pointChain p =
        ∑ φ, k φ • pointChain (u φ) := by
  refine ⟨⟨hZ, hg, ?_, fun x hx hP h0 => ?_⟩, by rw [Finset.sum_map]; simp [hk]⟩
  · simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, image_univ]
    exact range_subset_iff.2 huZ
  · obtain ⟨φ, rfl⟩ := hzero x hx h0
    exact hP (by simp)

end FieldDegree

namespace SmoothTriangulation

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  (T T' : SmoothTriangulation 3 M) {f : (EuclideanSpace ℝ (Fin 3)) → M}
      {x : (EuclideanSpace ℝ (Fin 3))}
  {X : ∀ q : M, TangentSpace (𝓡 3) q} {s : Finset (Fin T.numVertices)}

omit [IsManifold (𝓡 3) ∞ M] [Nonempty M] in
theorem pullVector_eventuallyEq {Y : ∀ q : M, TangentSpace (𝓡 3) q}
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (h : ∀ᶠ q in 𝓝 (f x), X q = Y q) :
    pullVector f X =ᶠ[𝓝 x] pullVector f Y :=
  (hf.contMDiffAt.continuousAt.eventually h).mono fun y hy => by simp only [pullVector, hy]

/-- A field that is the singular field next to a barycentre has its index there. -/
theorem fieldIndex_pullVector_of_eventuallyEq (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hs : s ∈ T.complex.faces) (hx : f x = T.extend (simplexBarycentre s))
    (hX : ∀ᶠ q in 𝓝 (f x), X q = T.stiefelField q) :
    fieldIndex (pullVector f X) x = (-1) ^ (s.card - 1) :=
  (fieldIndex_congr (pullVector_eventuallyEq hf hX)).trans
    (T.fieldIndex_pullVector_stiefelField hf hs hx)

/-- A field that is minus the singular field next to a barycentre has the opposite index there. -/
theorem fieldIndex_pullVector_of_eventuallyEq_neg
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hs : s ∈ T.complex.faces)
    (hx : f x = T.extend (simplexBarycentre s))
    (hX : ∀ᶠ q in 𝓝 (f x), X q = -T.stiefelField q) :
    fieldIndex (pullVector f X) x = -(-1) ^ (s.card - 1) :=
  (fieldIndex_congr (pullVector_eventuallyEq hf hX)).trans
    (T.fieldIndex_pullVector_neg_stiefelField hf hs hx)

variable {T T'} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {ι : Type*} {face : ι → Finset (Fin T.numVertices)}
  {q : ι → Prop} {m : ℕ}

/-- A zero of the singular field of a barycentric subdivision off the subcomplex spanned by `C` is
the barycentre of the simplex of a flag that ends off it; if a greatest coordinate is off `C`, the
flag starts off it. -/
theorem exists_flag_of_stiefelField_eq_zero
    (hlin : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • simplexBarycentre (F v) ∧
        T'.homeo x = T.homeo y)
    (hne : ∀ v, (F v).Nonempty) (hF : Function.Injective F)
    (hchain : ∀ s ∈ T'.complex.faces, ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v)
    (hface : Function.Injective face) (hm : ∀ r, (face r).card ≤ m + 1)
    (hrange : ∀ r, ∃ v, F v = face r) (hsurj : ∀ v, ∃ r, face r = F v)
    (hq : ∀ r, q r ↔ ¬face r ⊆ C) (y : geometricRealization T.complex)
    (h0 : T'.stiefelField (T.homeo y) = 0) (hy : ∃ i ∉ C, (y : Fin T.numVertices → ℝ) i ≠ 0) :
    ∃ f : EndingFlag (fun r s => face r ⊂ face s) q m,
      EndingFlag.simplexOf F f ∈ T'.complex.faces ∧
        T.homeo y = T'.extend (simplexBarycentre (EndingFlag.simplexOf F f)) ∧
        ((∃ i ∉ C, ∀ j, (y : Fin T.numVertices → ℝ) j ≤ (y : Fin T.numVertices → ℝ) i) →
          q f.first) := by
  classical
  have hb : T.homeo y ∈ T'.barycentres :=
    by_contra fun hp => T'.stiefelField_ne_zero_of_notMem_barycentres hp h0
  obtain ⟨z, ⟨σ, hσ, hz⟩, hzy⟩ := hb
  obtain ⟨y', hy', hyy⟩ := hlin z
  obtain rfl : y = y' := T.homeo.injective (hzy.symm.trans hyy)
  rw [hz] at hy'
  obtain ⟨i, hiC, hi⟩ := hy
  obtain ⟨v, hv, hvi⟩ : ∃ v ∈ σ, i ∈ F v := by
    rw [hy', Finset.sum_apply] at hi
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
    exact ⟨v, by_contra fun h => hv (by simp [simplexBarycentre, h]),
      by_contra fun h => hv (by simp [simplexBarycentre, h])⟩
  have hup : ∀ {r s}, q r → face r ⊂ face s → q s := fun hr hrs =>
    (hq _).2 fun h => (hq _).1 hr (hrs.subset.trans h)
  obtain ⟨r, hr⟩ := hsurj v
  obtain ⟨f, rfl⟩ := EndingFlag.exists_simplexOf_eq (m := m) hF hface hm hne hup hsurj
    (hchain σ hσ) ⟨v, hv, r, hr, (hq r).2 fun h => hiC (h (hr ▸ hvi))⟩
  refine ⟨f, hσ, ?_, fun ⟨i, hiC, hmax⟩ => (hq _).2 fun h => hiC (h ?_)⟩
  · rw [← hzy, ← T'.extend_apply z, hz]
  · rw [hy'] at hmax
    exact EndingFlag.mem_first_of_forall_le hrange hne hmax

/-- In the coordinates of the triangulation the barycentre of a simplex of the subdivision is the
mean of the barycentres of its faces. -/
theorem extend_simplexBarycentre_eq
    (hlin : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • simplexBarycentre (F v) ∧
        T'.homeo x = T.homeo y)
    {σ : Finset (Fin T'.numVertices)} (hσ : σ ∈ T'.complex.faces) :
    T'.extend (simplexBarycentre σ) =
      T.extend (∑ v, simplexBarycentre σ v • simplexBarycentre (F v)) := by
  obtain ⟨y, hy, hyy⟩ := hlin ⟨simplexBarycentre σ, mem_iUnion₂.2 ⟨σ, hσ,
    simplexBarycentre_mem_closedSimplex (T'.complex.isRelLowerSet_faces hσ).1⟩⟩
  rw [← hy, T.extend_apply, ← hyy]
  exact T'.extend_apply (⟨simplexBarycentre σ, _⟩ : geometricRealization T'.complex)

end SmoothTriangulation

end Canon

end
