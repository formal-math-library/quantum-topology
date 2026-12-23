/-
When an edge group of a tree of pieces has infinite index in the group of its vertex.
-/
import Canon.Lemmas.Manifold3.Pattern.TreeDecomposition

/-!
# Pieces that are no interval bundles

In a tree of pieces the reflection group of the faces crossing an edge has infinite index in that
of the faces kept at the start of the edge as soon as this holds for the acting groups, or the
piece has two non-adjacent kept faces of which one does not cross the edge: their reflections
generate an infinite dihedral group, of which only finitely many elements lie in the edge group.
So a piece that meets an ideal vertex of an earlier region off the next surface is no interval
bundle over a side.

## Main results

* `Manifold3.Pattern.TreeOfPieces.relIndex_edgeGroup_eq_zero_of_stabilizer`: from the acting groups.
* `Manifold3.Pattern.TreeOfPieces.relIndex_edgeGroup_eq_zero_of_not_adj`: from two faces.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open CoxeterExtension

namespace CoxeterExtension

variable {F : Type} {D : SimpleGraph F}


/-- Non-zero powers of the product of two non-adjacent reflections lie in no group of faces
omitting the first. -/
theorem simple_mul_simple_pow_notMem_setGroup {u v : F} (huv : u ≠ v) (hD : ¬ D.Adj u v)
    {A : Set F} (hu : u ∉ A) {n : ℕ} (hn : n ≠ 0) :
    (D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple v) ^ n ∉
      setGroup D A := by
  classical
  set a : Equiv.Perm ℤ := Equiv.neg ℤ
  set b : Equiv.Perm ℤ := Equiv.subLeft 1
  have hb : b * b = 1 := Equiv.ext fun m => by simp [b]
  set f : F → Equiv.Perm ℤ := fun x => if x = u then a else if x = v then b else 1 with hf
  have hf₂ : ∀ x, f x * f x = 1 := fun x => by
    simp only [hf]
    split_ifs
    · exact Equiv.ext fun m => by simp [a]
    · exact hb
    · simp
  have hfc : ∀ x y, D.Adj x y → Commute (f x) (f y) := fun x y hxy => by
    simp only [hf]
    split_ifs <;>
      first
        | exact Commute.refl _
        | exact Commute.one_left _
        | exact Commute.one_right _
        | (subst_vars; exact absurd hxy hD)
        | (subst_vars; exact absurd hxy.symm hD)
  set Φ := D.coxeterLift f hf₂ hfc
  intro h
  have hle : setGroup D A ≤ (Subgroup.zpowers b).comap Φ := by
    rw [setGroup, Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    have hxu : x ≠ u := fun h => hu (h ▸ hx)
    show Φ (D.coxeterMatrix.toCoxeterSystem.simple x) ∈ Subgroup.zpowers b
    rw [D.coxeterLift_simple]
    simp only [hf, if_neg hxu]
    split_ifs
    · exact Subgroup.mem_zpowers b
    · exact one_mem _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hle h)
  have hΦ : Φ ((D.coxeterMatrix.toCoxeterSystem.simple u *
      D.coxeterMatrix.toCoxeterSystem.simple v) ^ n) = (a * b) ^ n := by
    simp [Φ, hf, D.coxeterLift_simple, huv.symm]
  have htr : ∀ (i : ℕ) (m : ℤ), ((a * b) ^ i) m = m - i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro m
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [a, b]
      ring
  rw [hΦ] at hk
  have hb2 : b ^ (2 : ℤ) = 1 := by rw [zpow_two, hb]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [zpow_mul, hb2, one_zpow] at hk
    have := Equiv.congr_fun hk 0
    simp [htr] at this
    omega
  · rw [zpow_add, zpow_mul, hb2, one_zpow, one_mul, zpow_one] at hk
    have h0 := Equiv.congr_fun hk 0
    have h1 := Equiv.congr_fun hk 1
    simp [htr, b] at h0 h1
    omega

end CoxeterExtension

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F} [MulAction G V]
  [MulAction G K] [MulAction G N] {σ : F → F → F → SignType}
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)

/-- An edge group has infinite index in its vertex group if the stabiliser of the edge has
infinite index in that of the vertex. -/
theorem relIndex_edgeGroup_eq_zero_of_stabilizer {e : V × V}
    (h : (MulAction.stabilizer G e.2).relIndex (MulAction.stabilizer G e.1) = 0) :
    (𝒯.edgeGroup hD e).relIndex (𝒯.vertexGroup hD e.1) = 0 := by
  have hle : (MulAction.stabilizer G e.1).map (incl hD) ≤ 𝒯.vertexGroup hD e.1 := le_sup_left
  refine Subgroup.relIndex_eq_zero_of_le_right hle ?_
  rw [← Subgroup.relIndex_comap]
  refine Subgroup.relIndex_eq_zero_of_le_left (fun g hg => ?_) h
  have := ((𝒯.mem_edgeGroup_iff hD).1 hg).2.1
  simpa using this

/-- An edge group has infinite index in its vertex group if the vertex keeps two non-adjacent
faces of which the first does not cross the edge. -/
theorem relIndex_edgeGroup_eq_zero_of_not_adj {e : V × V} {u v : F}
    (hu : u ∈ 𝒯.parentFaces e.1) (hv : v ∈ 𝒯.parentFaces e.1) (hu' : u ∉ 𝒯.parentFaces e.2)
    (huv : u ≠ v) (hadj : ¬ D.Adj u v) :
    (𝒯.edgeGroup hD e).relIndex (𝒯.vertexGroup hD e.1) = 0 := by
  by_contra hne
  have hz : gen hD u * gen hD v ∈ 𝒯.vertexGroup hD e.1 :=
    mul_mem (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨u, hu, rfl⟩))
      (Subgroup.mem_sup_right (Subgroup.subset_closure ⟨v, hv, rfl⟩))
  obtain ⟨m, hm, -, hmem⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero hne hz
  have hl := ((𝒯.mem_edgeGroup_iff hD).1 hmem.1).2.2
  rw [gen, gen, ← map_mul, ← map_pow, SemidirectProduct.left_inl] at hl
  exact simple_mul_simple_pow_notMem_setGroup huv hadj hu' (by omega) hl

end Manifold3.Pattern.TreeOfPieces
