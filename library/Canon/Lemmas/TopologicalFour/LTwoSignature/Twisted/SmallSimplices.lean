/-
Small simplices for twisted singular chains.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.Chains

/-!
# Small simplices for twisted chains

For a family of subsets whose interiors cover the space, an equivariant operator on twisted
chains vanishes on small simplices and is a homotopy from the identity to a map with values in
small chains.  It is the lift of the sum of the subdivision homotopies of the standard simplex up
to the depth of the simplex.

## Main results

* `TopologicalFour.Twisted.hop`: the operator.
* `TopologicalFour.Twisted.smallSupp_hop_zero`, `TopologicalFour.Twisted.smallSupp_hop`:
  `1 - ∂ hop - hop ∂` takes values in small chains.
-/

open CategoryTheory Simplicial Opposite SingularSubdivision Finsupp

universe u

noncomputable section

namespace TopologicalFour.Twisted

variable {n k m : ℕ}

/-- The sum of the first `m` homotopies `hty ∘ sdⁱ` of the barycentric subdivision. -/
def telescope (m k : ℕ) :
    TupleComplex.Chain (Splx n) k →ₗ[ℤ] TupleComplex.Chain (Splx n) (k + 1) :=
  ∑ i ∈ Finset.range m, TupleComplex.hty bary k ∘ₗ TupleComplex.sd bary k ^ i

theorem telescope_apply (c : TupleComplex.Chain (Splx n) k) :
    telescope m k c =
      ∑ i ∈ Finset.range m, TupleComplex.hty bary k ((TupleComplex.sd bary k)^[i] c) := by
  simp [telescope, LinearMap.sum_apply, Module.End.pow_apply]

theorem telescope_succ (c : TupleComplex.Chain (Splx n) k) :
    telescope (m + 1) k c =
      telescope m k c + TupleComplex.hty bary k ((TupleComplex.sd bary k)^[m] c) := by
  simp [telescope_apply, Finset.sum_range_succ]

/-- The telescoped homotopy formula in the lowest degree. -/
theorem bdry_telescope_zero (c : TupleComplex.Chain (Splx n) 1) :
    TupleComplex.bdry (Splx n) 1 (telescope m 1 c) = c - (TupleComplex.sd bary 1)^[m] c := by
  induction m with
  | zero => simp [telescope_apply]
  | succ m ih =>
    rw [telescope_succ, map_add, ih, TupleComplex.bdry_hty_zero, Function.iterate_succ_apply']
    abel

/-- The telescoped homotopy formula. -/
theorem bdry_telescope (c : TupleComplex.Chain (Splx n) (k + 2)) :
    TupleComplex.bdry (Splx n) (k + 2) (telescope m (k + 2) c) +
        telescope m (k + 1) (TupleComplex.bdry (Splx n) (k + 1) c) =
      c - (TupleComplex.sd bary (k + 2))^[m] c := by
  induction m with
  | zero => simp [telescope_apply]
  | succ m ih =>
    have hs : (TupleComplex.sd bary (k + 1))^[m] (TupleComplex.bdry (Splx n) (k + 1) c) =
        TupleComplex.bdry (Splx n) (k + 1) ((TupleComplex.sd bary (k + 2))^[m] c) :=
      ((Function.Semiconj.iterate_right (f := TupleComplex.bdry (Splx n) (k + 1))
        (fun c => TupleComplex.bdry_sd bary (k + 1) c)) m c).symm
    rw [telescope_succ, telescope_succ, map_add, hs, Function.iterate_succ_apply',
      add_add_add_comm, ih, TupleComplex.bdry_hty]
    abel

/-- Affine simplices carry iterated subdivisions to iterated subdivisions. -/
theorem map_sd_iterate (w : Fin (k + 1) → Splx n) {j : ℕ}
    (c : TupleComplex.Chain (Splx k) j) :
    TupleComplex.map (affine w) j ((TupleComplex.sd bary j)^[m] c) =
      (TupleComplex.sd bary j)^[m] (TupleComplex.map (affine w) j c) :=
  Function.Semiconj.iterate_right (f := TupleComplex.map (affine w) j)
    (fun c => (TupleComplex.map_sd bary bary (affine w) (affine_respects_bary w) j c)) m c

/-- Affine simplices carry telescoped homotopies to telescoped homotopies. -/
theorem map_telescope (w : Fin (k + 1) → Splx n) {j : ℕ}
    (c : TupleComplex.Chain (Splx k) j) :
    TupleComplex.map (affine w) (j + 1) (telescope m j c) =
      telescope m j (TupleComplex.map (affine w) j c) := by
  simp only [telescope_apply, map_sum,
    TupleComplex.map_hty bary bary (affine w) (affine_respects_bary w), map_sd_iterate]

/-- A tuple is the image of the vertices under its affine simplex. -/
theorem map_affine_vertices (w : Fin (k + 1) → Splx n) :
    TupleComplex.map (affine w) (k + 1) (single (vertices k) 1) = single w 1 := by
  rw [TupleComplex.map_single]
  exact congrArg (fun v => single v 1) (funext fun i => affine_vertex w i)

variable {X : Type u} [TopologicalSpace X] {G : Type*} [Group G] {a : Simplex X 1 → G}
  (𝒰 : Set (Set X))

/-- All simplices of the twisted chain are small. -/
def SmallSupp (c : Chain X G n) : Prop :=
  ∀ p ∈ c.support, IsSmall 𝒰 (SingularSimplex.toMap p.1)

/-- All tuples of the chain of points of the standard simplex give small pieces of `σ`. -/
def SmallTuples (σ : C(Splx n, X)) (c : TupleComplex.Chain (Splx n) (k + 1)) : Prop :=
  ∀ w ∈ c.support, IsSmall 𝒰 (σ.comp (affine w))

/-- The homotopy of the theorem on small simplices, on the simplex `σ` with trivial sheet. -/
def hopOne (a : Simplex X 1 → G) (σ : Simplex X n) : Chain X G (n + 1) :=
  lift (.stdSimplex n) a (SingularSimplex.toMap σ) (stdSimplex.vertex 0) (n + 1)
    (telescope (depth 𝒰 (SingularSimplex.toMap σ)) (n + 1) (single (vertices n) 1))

/-- The homotopy of the theorem on small simplices, on twisted chains. -/
def hop (a : Simplex X 1 → G) (n : ℕ) : Chain X G n →ₗ[ℤ] Chain X G (n + 1) :=
  extend (hopOne 𝒰 a)

theorem hop_translate (g : G) (c : Chain X G n) :
    hop 𝒰 a n (translate g n c) = translate g (n + 1) (hop 𝒰 a n c) :=
  extend_translate _ g c

variable {𝒰}

omit [Group G] in
theorem SmallSupp.add {c d : Chain X G n} (hc : SmallSupp 𝒰 c) (hd : SmallSupp 𝒰 d) :
    SmallSupp 𝒰 (c + d) := by
  classical
  intro p hp
  rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
  exacts [hc p h, hd p h]

theorem SmallTuples.add {σ : C(Splx n, X)} {c d : TupleComplex.Chain (Splx n) (k + 1)}
    (hc : SmallTuples 𝒰 σ c) (hd : SmallTuples 𝒰 σ d) : SmallTuples 𝒰 σ (c + d) := by
  classical
  intro p hp
  rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
  exacts [hc p h, hd p h]

theorem SmallTuples.zsmul {σ : C(Splx n, X)} {c : TupleComplex.Chain (Splx n) (k + 1)}
    (hc : SmallTuples 𝒰 σ c) (r : ℤ) : SmallTuples 𝒰 σ (r • c) :=
  fun p hp => hc p (Finsupp.support_smul hp)

theorem smallTuples_sum {ι : Type*} (s : Finset ι) {σ : C(Splx n, X)}
    (c : ι → TupleComplex.Chain (Splx n) (k + 1)) (hc : ∀ i ∈ s, SmallTuples 𝒰 σ (c i)) :
    SmallTuples 𝒰 σ (∑ i ∈ s, c i) := by
  classical
  intro p hp
  obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
  exact hc i hi p hpi

omit [Group G] in
/-- Small tuples lift to small chains. -/
theorem SmallTuples.smallSupp_lift {σ : C(Splx n, X)} {c : TupleComplex.Chain (Splx n) (k + 1)}
    (hc : SmallTuples 𝒰 σ c) (z : Splx n) : SmallSupp 𝒰 (lift (.stdSimplex n) a σ z k c) := by
  classical
  intro p hp
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  rw [toMap_image]
  exact hc w hw

/-- Small pieces of pieces are small pieces. -/
theorem SmallTuples.map_affine {σ : C(Splx n, X)} (w : Fin (k + 1) → Splx n) {j : ℕ}
    {c : TupleComplex.Chain (Splx k) (j + 1)} (hc : SmallTuples 𝒰 (σ.comp (affine w)) c) :
    SmallTuples 𝒰 σ (TupleComplex.map (affine w) (j + 1) c) := by
  classical
  intro p hp
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  have h := hc u hu
  rwa [ContinuousMap.comp_assoc, affine_comp_affine] at h

/-- The homotopy of the subdivision keeps small tuples small. -/
theorem SmallTuples.map_hty {σ : C(Splx n, X)} {c : TupleComplex.Chain (Splx n) (k + 1)}
    (hc : SmallTuples 𝒰 σ c) : SmallTuples 𝒰 σ (TupleComplex.hty bary (k + 1) c) := by
  classical
  intro p hp
  obtain ⟨w, hw, hpw⟩ := Finset.mem_biUnion.1 (support_apply_subset _ _ hp)
  rw [← map_affine_vertices w,
    ← TupleComplex.map_hty bary bary (affine w) (affine_respects_bary w)] at hpw
  exact SmallTuples.map_affine w (fun u _ => (hc w hw).comp (affine u)) p hpw

/-- From its depth on, the subdivisions of a simplex are small. -/
theorem smallTuples_sd_iterate (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx n, X)) {i : ℕ}
    (hi : depth 𝒰 σ ≤ i) :
    SmallTuples 𝒰 σ ((TupleComplex.sd bary (n + 1))^[i] (single (vertices n) 1)) :=
  fun w hw => fine_of_depth_le h𝒰 σ hi n w (chainMeshLE_sd_iterate_vertices n i w hw)

/-- The operator vanishes on small simplices. -/
theorem hop_of_isSmall {σ : Simplex X n} (g : G) (h : IsSmall 𝒰 (SingularSimplex.toMap σ)) :
    hop 𝒰 a n (single (σ, g) 1) = 0 := by
  rw [hop, extend_single, hopOne, depth_eq_zero h, telescope_apply]
  simp

/-- The operator on a face, as the lift of a chain of tuples of the simplex. -/
theorem hop_single_face (ha : IsCocycle a) (σ : Simplex X (n + 1)) (i : Fin (n + 2)) :
    hop 𝒰 a n (lift (.stdSimplex (n + 1)) a (SingularSimplex.toMap σ) (stdSimplex.vertex 0) n
        (single (vertices (n + 1) ∘ i.succAbove) 1)) =
      lift (.stdSimplex (n + 1)) a (SingularSimplex.toMap σ) (stdSimplex.vertex 0) (n + 1)
        (telescope (depth 𝒰 ((SingularSimplex.toMap σ).comp (face n i))) (n + 1)
          (single (vertices (n + 1) ∘ i.succAbove) 1)) := by
  rw [lift_single, hop, extend_single, hopOne, lift_toMap_image _ ha]
  congr 1
  change TupleComplex.map (affine _) _ _ = _
  rw [map_telescope, map_affine_vertices, toMap_image, face_eq_affine]
  rfl

variable (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (ha : IsCocycle a)
include h𝒰 ha

/-- In degree zero `1 - ∂ hop` takes values in small chains. -/
theorem smallSupp_hop_zero (σ : Simplex X 0) :
    SmallSupp 𝒰 (single (σ, (1 : G)) 1 - bdry a 0 (hop 𝒰 a 0 (single (σ, (1 : G)) 1))) := by
  rw [hop, extend_single, translate_one, hopOne, bdry_lift _ ha, bdry_telescope_zero, map_sub,
    lift_vertices ha, sub_sub_cancel]
  exact (smallTuples_sd_iterate h𝒰 _ le_rfl).smallSupp_lift _

/-- In positive degrees `1 - ∂ hop - hop ∂` takes values in small chains. -/
theorem smallSupp_hop (σ : Simplex X (n + 1)) :
    SmallSupp 𝒰 (single (σ, (1 : G)) 1 - bdry a (n + 1) (hop 𝒰 a (n + 1) (single (σ, (1 : G)) 1))
      - hop 𝒰 a n (bdry a n (single (σ, (1 : G)) 1))) := by
  set f := SingularSimplex.toMap σ with hf
  set L := fun j => lift (.stdSimplex (n + 1)) a f (stdSimplex.vertex 0) j
  set F : Fin (n + 2) → TupleComplex.Chain (Splx (n + 1)) (n + 1) :=
    fun i => single (vertices (n + 1) ∘ i.succAbove) 1
  have h₁ : bdry a (n + 1) (hop 𝒰 a (n + 1) (single (σ, (1 : G)) 1)) =
      L (n + 1) (single (vertices (n + 1)) 1)
        - L (n + 1) ((TupleComplex.sd bary (n + 2))^[depth 𝒰 f] (single (vertices (n + 1)) 1))
        - ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          L (n + 1) (telescope (depth 𝒰 f) (n + 1) (F i)) := by
    rw [hop, extend_single, translate_one, hopOne, bdry_lift _ ha,
      eq_sub_of_add_eq (bdry_telescope _), map_sub, map_sub, TupleComplex.bdry_single]
    simp only [map_sum, map_smul]
    rfl
  have h₂ : hop 𝒰 a n (bdry a n (single (σ, (1 : G)) 1)) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        L (n + 1) (telescope (depth 𝒰 (f.comp (face n i))) (n + 1) (F i)) := by
    rw [← lift_vertices ha, bdry_lift _ ha, TupleComplex.bdry_single]
    simp only [map_sum, map_smul, hop_single_face ha]
    rfl
  rw [h₁, h₂, ← lift_vertices ha]
  have key : SmallTuples 𝒰 f
      ((TupleComplex.sd bary (n + 2))^[depth 𝒰 f] (single (vertices (n + 1)) 1) +
        ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
          (telescope (depth 𝒰 f) (n + 1) (F i)
            - telescope (depth 𝒰 (f.comp (face n i))) (n + 1) (F i))) := by
    refine (smallTuples_sd_iterate h𝒰 f le_rfl).add (smallTuples_sum _ _ fun i _ => .zsmul ?_ _)
    rw [telescope_apply, telescope_apply, ← Finset.sum_Ico_eq_sub _ (depth_face_le h𝒰 f i)]
    refine smallTuples_sum _ _ fun j hj => SmallTuples.map_hty ?_
    change SmallTuples 𝒰 f ((TupleComplex.sd bary (n + 1))^[j]
      (single (vertices (n + 1) ∘ i.succAbove) 1))
    rw [← map_affine_vertices (vertices (n + 1) ∘ i.succAbove), ← map_sd_iterate]
    refine SmallTuples.map_affine _ ?_
    rw [← face_eq_affine]
    exact smallTuples_sd_iterate h𝒰 _ (Finset.mem_Ico.1 hj).1
  have key' := key.smallSupp_lift (a := a) (stdSimplex.vertex 0)
  simp only [map_add, map_sum, map_smul, map_sub, smul_sub, Finset.sum_sub_distrib] at key'
  convert key' using 1
  simp only [L, hf]
  abel

end TopologicalFour.Twisted
