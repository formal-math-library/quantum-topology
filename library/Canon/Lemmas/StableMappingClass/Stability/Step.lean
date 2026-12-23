/-
The homological stability step for one action on a nearly acyclic complex.
-/
import Canon.Lemmas.GroupHomology.DirectSum
import Canon.Lemmas.StableMappingClass.Stability.Criterion
import Canon.Lemmas.StableMappingClass.Stability.ListComplex
import Canon.Lemmas.StableMappingClass.Stability.Shapiro

/-!
# The stability step

A group `G` acts on a complex of lists, transitively on each kind of face, the stabiliser of the
standard face with `k` entries being the image of `L k`, faces of the standard face differing
from the next standard face by an element commuting with its stabiliser.  If the inclusions
`L (k + 1) → L k` are bijective on `H_j` for the even `k` in low total degree, then
`L 1 → L 0 = G` is bijective on `H_q`.
-/

open CategoryTheory groupHomology Finsupp

noncomputable section

namespace StableMappingClass.GroupStability

/-- The identity coefficient map of trivial modules along a homomorphism. -/
def trivialHom {L G : Type} [Group L] [Group G] (f : L →* G) :
    Rep.trivial ℤ L ℤ ⟶ Rep.res f (Rep.trivial ℤ G ℤ) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-- The map of integral homology induced by a homomorphism. -/
abbrev trivialMap {L G : Type} [Group L] [Group G] (f : L →* G) (j : ℕ) :
    groupHomology (Rep.trivial ℤ L ℤ) j ⟶ groupHomology (Rep.trivial ℤ G ℤ) j :=
  map f (trivialHom f) j

/-- The data of the stability step: standard faces, their stabilisers and their faces. -/
structure StandardFaces {G X : Type} [Group G] [MulAction G X] (C : ListComplex G X)
    (L : ℕ → Type) [∀ k, Group (L k)] (m : ℕ) where
  /-- The inclusion of the stabiliser of the standard face with `k` entries. -/
  incl : ∀ k, L k →* G
  /-- The inclusion of each stabiliser in the next. -/
  down : ∀ k, L (k + 1) →* L k
  /-- The standard face with `k` entries. -/
  base : ∀ k, k ≤ m → C.Face k
  incl_comp_down : ∀ k, k < m → (incl k).comp (down k) = incl (k + 1)
  incl_injective : ∀ k, k ≤ m → Function.Injective (incl k)
  smul_base : ∀ k (hk : k ≤ m) l, incl k l • base k hk = base k hk
  mem_range : ∀ k (hk : k ≤ m) g, g • base k hk = base k hk → g ∈ (incl k).range
  transitive : ∀ k (hk : k ≤ m) (w : C.Face k), ∃ g : G, g • base k hk = w
  face_eq : ∀ k (hk : k + 1 ≤ m) (i : Fin (k + 1)), ∃ h : G,
    (∀ l, Commute h (incl (k + 1) l)) ∧
      h • base k (by omega) = C.face i (base (k + 1) hk)

namespace StandardFaces

variable {G X : Type} [Group G] [MulAction G X] {C : ListComplex G X}
  {L : ℕ → Type} [∀ k, Group (L k)] {m : ℕ} (D : StandardFaces C L m)

/-- The inclusion of a face fixed by the image of `f`. -/
def faceHom {M : Type} [Group M] (f : M →* G) {k : ℕ} (w : C.Face k)
    (hw : ∀ l, f l • w = w) : Rep.trivial ℤ M ℤ ⟶ Rep.res f (C.chains k) :=
  Rep.ofHom ⟨lsingle w, fun l => LinearMap.ext fun r => by
    change single w r = permRepresentation (Rep.trivial ℤ G ℤ) _ (f l) (single w r)
    rw [permRepresentation_single, hw]
    rfl⟩

/-- Shapiro's lemma at a standard face. -/
theorem bijective_map_base (k : ℕ) (hk : k ≤ m) (j : ℕ) :
    Function.Bijective (map (D.incl k) (faceHom (D.incl k) (D.base k hk) (D.smul_base k hk)) j) :=
  bijective_map_pointHom (D.incl_injective k hk) (D.smul_base k hk) (D.mem_range k hk)
    (D.transitive k hk) j (Rep.trivial ℤ G ℤ)

/-- The face `i` of a standard face is fixed by its stabiliser. -/
theorem smul_face {k : ℕ} (hk : k + 1 ≤ m) (i : Fin (k + 1)) (l : L (k + 1)) :
    D.incl (k + 1) l • C.face i (D.base (k + 1) hk) = C.face i (D.base (k + 1) hk) := by
  rw [← C.face_smul, D.smul_base]

/-- The standard face with one entry less is fixed by the stabiliser too. -/
theorem smul_base_incl_succ {k : ℕ} (hk : k + 1 ≤ m) (l : L (k + 1)) :
    D.incl (k + 1) l • D.base k (by omega) = D.base k (by omega) := by
  rw [← D.incl_comp_down k (by omega), MonoidHom.comp_apply]
  exact D.smul_base k (by omega) _

/-- All faces of a standard face induce the same map of homology. -/
theorem map_face {k : ℕ} (hk : k + 1 ≤ m) (i : Fin (k + 1)) (j : ℕ) :
    map (D.incl (k + 1))
        (faceHom _ (C.face i (D.base (k + 1) hk)) (D.smul_face hk i)) j =
      map (D.incl (k + 1)) (faceHom _ (D.base k (by omega)) (D.smul_base_incl_succ hk)) j := by
  obtain ⟨h, hcomm, hh⟩ := D.face_eq k hk i
  refine map_eq_of_commute (D.incl (k + 1)) _ _ h hcomm (fun r => ?_) j
  change single (C.face i (D.base (k + 1) hk)) r =
    permRepresentation (Rep.trivial ℤ G ℤ) _ h (single (D.base k (by omega)) r)
  rw [permRepresentation_single, hh]
  rfl

/-- The boundary at a standard face is zero for an even number of entries and the inclusion of
stabilisers for an odd one. -/
theorem map_boundary {k : ℕ} (hk : k + 1 ≤ m) (j : ℕ) :
    map (D.incl (k + 1)) (faceHom _ (D.base (k + 1) hk) (D.smul_base (k + 1) hk)) j ≫
        homMap j (C.boundary k) =
      if Even k then trivialMap (D.down k) j ≫
        map (D.incl k) (faceHom _ (D.base k (by omega)) (D.smul_base k (by omega))) j
      else 0 := by
  have hcomp : map (D.incl (k + 1)) (faceHom _ (D.base (k + 1) hk) (D.smul_base (k + 1) hk)) j ≫
      homMap j (C.boundary k) = ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        map (D.incl (k + 1))
          (faceHom _ (C.face i (D.base (k + 1) hk)) (D.smul_face hk i)) j := by
    rw [C.boundary_eq_sum]
    let F : (C.chains (k + 1) ⟶ C.chains k) →+
        (groupHomology (C.chains (k + 1)) j ⟶ groupHomology (C.chains k) j) :=
      AddMonoidHom.mk' (homMap j) fun φ φ' => map_id_add φ φ' j
    rw [show homMap j _ = F _ from rfl, map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Preadditive.comp_zsmul]
    exact congrArg _ (map_map_eq (D.incl (k + 1)) (MonoidHom.id G)
      (faceHom (D.incl (k + 1)) (D.base (k + 1) hk) (D.smul_base (k + 1) hk)) (C.faceMap i)
      (faceHom (D.incl (k + 1)) (C.face i (D.base (k + 1) hk)) (D.smul_face hk i))
      (fun r => (C.faceMap_single i (D.base (k + 1) hk) r).symm) j)
  rw [hcomp, Finset.sum_congr rfl (fun i _ => by rw [D.map_face hk i j]), ← Finset.sum_smul,
    Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i)]
  rcases Nat.even_or_odd k with he | ho
  · rw [if_pos he, Finset.sum_range_succ, neg_one_geom_sum, if_pos he, he.neg_one_pow, zero_add,
      one_smul, map_map_eq (D.down k) (D.incl k) (trivialHom (D.down k))
        (faceHom _ (D.base k (by omega)) (D.smul_base k (by omega)))
        (faceHom _ (D.base k (by omega))
          fun l => D.smul_base k (by omega) (D.down k l)) (fun _ => rfl) j]
    exact map_congr (D.incl_comp_down k (by omega)).symm rfl j
  · rw [if_neg (Nat.not_even_iff_odd.2 ho), neg_one_geom_sum, if_pos ho.add_one, zero_smul]

include D in
/-- **The stability step.** -/
theorem bijective_trivialMap_down {q : ℕ} (hm : q + 3 ≤ m)
    (hexact : ∀ k, k ≤ q → ∀ z ∈ supported ℤ ℤ (C.faces (k + 1)), Acyclic.bd z = 0 →
      ∃ y ∈ supported ℤ ℤ (C.faces (k + 2)), Acyclic.bd y = z)
    (hind : ∀ j k, j < q → Even k → 2 ≤ k → j + k ≤ q + 2 →
      Function.Bijective (trivialMap (D.down k) j)) :
    Function.Bijective (trivialMap (D.down 0) q) := by
  have hsq : ∀ j k (hk : k + 1 ≤ m), Even k → ∀ u,
      homMap j (C.boundary k) (map (D.incl (k + 1))
          (faceHom _ (D.base (k + 1) hk) (D.smul_base (k + 1) hk)) j u) =
        map (D.incl k) (faceHom _ (D.base k (by omega)) (D.smul_base k (by omega))) j
          (trivialMap (D.down k) j u) := fun j k hk he u =>
    congrArg (fun f => f.hom u) ((D.map_boundary hk j).trans (if_pos he))
  have hbij : ∀ j k (hk : k + 1 ≤ m), Even k → (Function.Bijective (trivialMap (D.down k) j) ↔
      Function.Bijective (homMap j (C.boundary k))) := by
    intro j k hk he
    have e1 : Function.Bijective (fun u => homMap j (C.boundary k) (map (D.incl (k + 1))
        (faceHom _ (D.base (k + 1) hk) (D.smul_base (k + 1) hk)) j u)) ↔
        Function.Bijective (homMap j (C.boundary k)) :=
      Function.Bijective.of_comp_iff _ (D.bijective_map_base (k + 1) hk j)
    simp only [hsq j k hk he] at e1
    exact (Function.Bijective.of_comp_iff' (D.bijective_map_base k (by omega) j) _).symm.trans e1
  refine (hbij q 0 (by omega) Even.zero).2 ?_
  refine bijective_homMap_augmentation (K := C.chains) (d := C.boundary)
    C.boundary_comp_boundary (fun i hi x hx => C.exists_boundary_eq i (hexact i hi) x hx)
    (fun j i hj he h2 hji => (hbij j i (by omega) he).1 (hind j i hj he h2 hji))
    (C.boundary_zero_surjective (D.base 1 (by omega))) fun x => ?_
  obtain ⟨u, rfl⟩ := (D.bijective_map_base 2 (by omega) q).2 x
  exact congrArg (fun f => f.hom u)
    ((D.map_boundary (k := 1) (by omega) q).trans (if_neg (by decide)))

end StandardFaces

end StableMappingClass.GroupStability
