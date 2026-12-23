/-
The permutation modules of a semi-simplicial set of lists and their boundary maps.
-/
import Canon.Lemmas.StableMappingClass.Acyclic.Chains
import Canon.Lemmas.StableMappingClass.Stability.PermutationModule

/-!
# Semi-simplicial sets of lists with a group action

A family `S k` of lists of length `k` of points of a `G`-set, closed under deleting an entry and
under `G`, gives the representations `ℤ[S k]` and equivariant boundary maps between them, `S 0`
being the augmentation.  Exactness in the sense of the chains on lists is exactness of these.
-/

open CategoryTheory Finsupp

noncomputable section

namespace StableMappingClass.GroupStability

/-- A family of lists closed under deleting entries and under the group. -/
structure ListComplex (G X : Type) [Group G] [MulAction G X] where
  /-- The lists with `k` entries. -/
  faces : ℕ → Set (List X)
  length_eq : ∀ {k l}, l ∈ faces k → l.length = k
  eraseIdx_mem : ∀ {k l} (i : Fin (k + 1)), l ∈ faces (k + 1) → l.eraseIdx i ∈ faces k
  map_smul_mem : ∀ (g : G) {k l}, l ∈ faces k → l.map (g • ·) ∈ faces k

variable {G X : Type} [Group G] [MulAction G X] (C : ListComplex G X)

namespace ListComplex

/-- The lists with `k` entries, as a type. -/
def Face (k : ℕ) : Type := {l : List X // l ∈ C.faces k}

/-- The underlying list. -/
abbrev Face.list {C : ListComplex G X} {k : ℕ} (w : C.Face k) : List X := w.1

/-- The entrywise action on the faces. -/
instance (k : ℕ) : MulAction G (C.Face k) where
  smul g w := ⟨w.list.map (g • ·), C.map_smul_mem g w.2⟩
  one_smul w := Subtype.ext <| by
    change w.list.map ((1 : G) • ·) = w.list
    simp
  mul_smul g h w := Subtype.ext <| by
    change w.list.map ((g * h) • ·) = (w.list.map (h • ·)).map (g • ·)
    simp [mul_smul, Function.comp_def]

/-- Deleting the entry `i`. -/
def face {k : ℕ} (i : Fin (k + 1)) (w : C.Face (k + 1)) : C.Face k :=
  ⟨w.list.eraseIdx i, C.eraseIdx_mem i w.2⟩

/-- Deleting an entry commutes with the action. -/
theorem face_smul {k : ℕ} (i : Fin (k + 1)) (g : G) (w : C.Face (k + 1)) :
    C.face i (g • w) = g • C.face i w :=
  Subtype.ext (List.eraseIdx_map _ _ _)

/-- The representation on the chains with `k` vertices. -/
abbrev chains (k : ℕ) : Rep.{0} ℤ G := permRep (Rep.trivial ℤ G ℤ) (C.Face k)

/-- The boundary, before its equivariance is recorded. -/
def boundaryLin (k : ℕ) : (C.Face (k + 1) →₀ ℤ) →ₗ[ℤ] (C.Face k →₀ ℤ) :=
  lsum (R := ℤ) ℤ fun w => ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • lsingle (C.face i w)

/-- The boundary of a single face, as a linear map. -/
theorem boundaryLin_single (k : ℕ) (w : C.Face (k + 1)) (r : ℤ) :
    C.boundaryLin k (single w r) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • single (C.face i w) r := by
  rw [boundaryLin, lsum_single]
  simp

/-- The boundary of the chains. -/
def boundary (k : ℕ) : C.chains (k + 1) ⟶ C.chains k :=
  Rep.ofHom ⟨C.boundaryLin k, fun g => lhom_ext fun w (r : ℤ) => by
    change C.boundaryLin k (permRepresentation (Rep.trivial ℤ G ℤ) _ g (single w r)) =
      permRepresentation (Rep.trivial ℤ G ℤ) _ g (C.boundaryLin k (single w r))
    rw [permRepresentation_single]
    erw [C.boundaryLin_single, C.boundaryLin_single, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, permRepresentation_single, C.face_smul]⟩

/-- The boundary of a single face is the alternating sum of its faces. -/
theorem boundary_single (k : ℕ) (w : C.Face (k + 1)) (r : ℤ) :
    (C.boundary k).hom (single w r) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • single (C.face i w) r :=
  C.boundaryLin_single k w r

/-- The map of chains deleting the entry `i`. -/
def faceMap {k : ℕ} (i : Fin (k + 1)) : C.chains (k + 1) ⟶ C.chains k :=
  Rep.ofHom ⟨lmapDomain ℤ ℤ (C.face i), fun g => lhom_ext fun w (r : ℤ) => by
    change lmapDomain ℤ ℤ (C.face i)
        (permRepresentation (Rep.trivial ℤ G ℤ) _ g (single w r)) =
      permRepresentation (Rep.trivial ℤ G ℤ) _ g (lmapDomain ℤ ℤ (C.face i) (single w r))
    have h : ∀ (v : C.Face (k + 1)) (x : ℤ),
        lmapDomain ℤ ℤ (C.face i) (single v x) = single (C.face i v) x := fun _ _ =>
      mapDomain_single
    rw [permRepresentation_single]
    erw [h, h, permRepresentation_single]
    rw [C.face_smul]⟩

/-- Deleting an entry on a single face. -/
theorem faceMap_single {k : ℕ} (i : Fin (k + 1)) (w : C.Face (k + 1)) (r : ℤ) :
    (C.faceMap i).hom (single w r) = single (C.face i w) r :=
  mapDomain_single

/-- The boundary is the alternating sum of the maps deleting an entry. -/
theorem boundary_eq_sum (k : ℕ) :
    C.boundary k = ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) • C.faceMap i := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (lhom_ext fun w r => ?_))
  refine (C.boundary_single k w r).trans ?_
  let ev : (C.chains (k + 1) ⟶ C.chains k) →+ (C.Face k →₀ ℤ) :=
    AddMonoidHom.mk' (fun φ => φ.hom (single w r)) fun φ φ' => by rw [Rep.add_hom]; rfl
  refine Eq.trans ?_ (map_sum ev _ _).symm
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_zsmul]
    exact congrArg _ (C.faceMap_single i w r).symm

/-- Chains on faces as chains on lists. -/
def toLists (k : ℕ) : (C.Face k →₀ ℤ) →ₗ[ℤ] (List X →₀ ℤ) :=
  lmapDomain ℤ ℤ Face.list

/-- A single face as a single list. -/
theorem toLists_single (k : ℕ) (w : C.Face k) (r : ℤ) :
    C.toLists k (single w r) = single w.list r :=
  mapDomain_single

/-- Faces are determined by their lists. -/
theorem toLists_injective (k : ℕ) : Function.Injective (C.toLists k) :=
  mapDomain_injective Subtype.val_injective

end ListComplex

/-- The recursive boundary of a list is the alternating sum of the lists with one entry less. -/
theorem bdList_eq_sum {V : Type} (l : List V) :
    Acyclic.bdList l =
      ∑ i ∈ Finset.range l.length, (-1 : ℤ) ^ i • single (l.eraseIdx i) (1 : ℤ) := by
  induction l with
  | nil => simp [Acyclic.bdList]
  | cons a l ih =>
    rw [Acyclic.bdList, ih, List.length_cons, Finset.sum_range_succ', map_sum, add_comm]
    simp [pow_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]

namespace ListComplex

/-- The boundary of the chains is that of the chains on lists. -/
theorem toLists_boundary (k : ℕ) (c : C.Face (k + 1) →₀ ℤ) :
    C.toLists k (C.boundaryLin k c) = Acyclic.bd (C.toLists (k + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single w r =>
    rw [boundaryLin_single, map_sum, toLists_single, Acyclic.bd_single, bdList_eq_sum,
      C.length_eq w.2, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range
        (fun i => r • ((-1 : ℤ) ^ i • single (w.list.eraseIdx i) (1 : ℤ)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, toLists_single, smul_comm, smul_single_one]
    rfl

/-- The boundary squares to zero. -/
theorem boundary_comp_boundary (k : ℕ) : C.boundary (k + 1) ≫ C.boundary k = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  refine C.toLists_injective k ?_
  change C.toLists k (C.boundaryLin k (C.boundaryLin (k + 1) x)) = C.toLists k 0
  rw [toLists_boundary, toLists_boundary, Acyclic.bd_bd, map_zero]

/-- A chain on lists of `k` entries comes from the faces. -/
theorem exists_toLists_eq {k : ℕ} {y : List X →₀ ℤ}
    (hy : y ∈ supported ℤ ℤ (C.faces k)) : ∃ x, C.toLists k x = y := by
  have hy' : ↑y.support ⊆ Set.range (Face.list : C.Face k → List X) := fun l hl =>
    ⟨⟨l, (mem_supported ℤ y).1 hy hl⟩, rfl⟩
  exact ⟨_, mapDomain_comapDomain _ Subtype.val_injective _ hy'⟩

/-- The chains lie on the lists of `k` entries. -/
theorem toLists_mem (k : ℕ) (x : C.Face k →₀ ℤ) :
    C.toLists k x ∈ supported ℤ ℤ (C.faces k) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add]; exact add_mem hv hw
  | single w r => rw [toLists_single]; exact single_mem_supported ℤ r w.2

/-- Exactness on lists gives exactness of the boundary. -/
theorem exists_boundary_eq (k : ℕ)
    (h : ∀ z ∈ supported ℤ ℤ (C.faces (k + 1)), Acyclic.bd z = 0 →
      ∃ y ∈ supported ℤ ℤ (C.faces (k + 2)), Acyclic.bd y = z)
    (x : C.chains (k + 1)) (hx : (C.boundary k).hom x = 0) :
    ∃ y, (C.boundary (k + 1)).hom y = x := by
  obtain ⟨y, hy, hyx⟩ := h (C.toLists (k + 1) x) (C.toLists_mem _ x) (by
    rw [← toLists_boundary]
    exact (congrArg (C.toLists k) hx).trans (map_zero _))
  obtain ⟨y', rfl⟩ := C.exists_toLists_eq hy
  exact ⟨y', C.toLists_injective _ ((C.toLists_boundary _ _).trans hyx)⟩

/-- A face with one vertex makes the augmentation surjective. -/
theorem boundary_zero_surjective (w : C.Face 1) : Function.Surjective (C.boundary 0).hom := by
  intro x
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨a, ha⟩ := hu
    obtain ⟨b, hb⟩ := hv
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | single v r =>
    refine ⟨single w r, (C.boundary_single 0 w r).trans ?_⟩
    have hv : C.face 0 w = v := Subtype.ext ((List.length_eq_zero_iff.1
      (C.length_eq (C.face 0 w).2)).trans (List.length_eq_zero_iff.1 (C.length_eq v.2)).symm)
    simp [hv]

end ListComplex

end StableMappingClass.GroupStability
