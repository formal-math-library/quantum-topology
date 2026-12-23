/-
Twisted cochains on simplices of small diameter.
-/
import Canon.Lemmas.SingularHomology.SmallChainMap
import Canon.Lemmas.TopologicalFour.LTwoSignature.Pullback
import Canon.Lemmas.TopologicalFour.LTwoSignature.Twisted.SmallSimplices

/-!
# Twisted cochains on simplices of small diameter

When the values of `a` on short edges are the values of `c` on their end points, twisted chains
on short simplices are untwisted chains with sheets given by `c`: the twisted coboundary is the
pullback along the boundary, and the twisted subdivision operators are those of singular chains.
The chain map `1 - ∂ hop - hop ∂` to small chains acts on twisted cochains, and a cocycle differs
from its composite with it by a coboundary.

## Main results

* `TopologicalFour.Twisted.cobdry_ofMap`, `TopologicalFour.Twisted.ev_toSmallOne_ofMap`.
* `TopologicalFour.Twisted.cobdry_smallCochain`, `TopologicalFour.Twisted.eq_smallCochain_add`.
-/

open CategoryTheory Simplicial Opposite SingularSubdivision Finsupp
open TopologicalFour.LTwo (IsLocalCocycle pullback)

noncomputable section

namespace TopologicalFour.Twisted

section Small

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {a : Simplex X 1 → G}
  (𝒰 : Set (Set X)) {M : Type*} [AddCommGroup M] (act : G →* AddMonoid.End M) {n : ℕ}

/-- The chain map to small twisted chains, on a simplex with trivial sheet. -/
def toSmallOne (a : Simplex X 1 → G) (n : ℕ) : Simplex X n → Chain X G n :=
  match n with
  | 0 => fun σ => single (σ, 1) 1 - bdry a 0 (hopOne 𝒰 a σ)
  | n + 1 => fun σ =>
      single (σ, 1) 1 - bdry a (n + 1) (hopOne 𝒰 a σ) - hop 𝒰 a n (bdryOne a σ)

/-- The operator on a simplex with trivial sheet. -/
theorem hop_single_one (σ : Simplex X n) : hop 𝒰 a n (single (σ, 1) 1) = hopOne 𝒰 a σ := by
  rw [hop, extend_single, translate_one]

/-- The boundary of a simplex with trivial sheet. -/
theorem bdry_single_one (σ : Simplex X (n + 1)) :
    bdry a n (single (σ, 1) 1) = bdryOne a σ := by
  rw [bdry, extend_single, translate_one]

/-- A twisted cochain on small simplices as one on all simplices. -/
def smallCochain (a : Simplex X 1 → G) (n : ℕ) (φ : Simplex X n → M) : Simplex X n → M :=
  fun σ => ev act φ (toSmallOne 𝒰 a n σ)

/-- The twisted coboundary commutes with passing to small simplices. -/
theorem cobdry_smallCochain (ha : IsCocycle a) (φ : Simplex X n → M) :
    cobdry act a (smallCochain 𝒰 act a n φ) =
      smallCochain 𝒰 act a (n + 1) (cobdry act a φ) := by
  funext σ
  have key : ev act (smallCochain 𝒰 act a n φ) =
      ev act φ ∘ₗ extend (toSmallOne 𝒰 a n) := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [ev_single, extend_single, ev_translate, smallCochain]
  have hb : bdry a (n + 1) ∘ₗ hop 𝒰 a (n + 1) = extend fun τ =>
      bdry a (n + 1) (hopOne 𝒰 a τ) := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [hop, extend_single, bdry_translate]
  have hpi : extend (toSmallOne 𝒰 a n) (bdryOne a σ) = bdry a n (toSmallOne 𝒰 a (n + 1) σ) := by
    have hsplit : bdry a n (toSmallOne 𝒰 a (n + 1) σ) =
        bdryOne a σ - bdry a n (hop 𝒰 a n (bdryOne a σ)) := by
      simp only [toSmallOne, map_sub, bdry_single_one, bdry_bdry ha, sub_zero]
    rw [hsplit]
    cases n with
    | zero =>
      have : extend (toSmallOne 𝒰 a 0) = LinearMap.id - bdry a 0 ∘ₗ hop 𝒰 a 0 := by
        refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
        simp [extend_single, toSmallOne, hop, bdry_translate, translate_single]
      rw [this]
      rfl
    | succ n =>
      have : extend (toSmallOne 𝒰 a (n + 1)) = LinearMap.id - bdry a (n + 1) ∘ₗ hop 𝒰 a (n + 1)
          - hop 𝒰 a n ∘ₗ bdry a n := by
        refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
        simp [extend_single, toSmallOne, hop, bdry, translate_single,
          extend_translate]
      rw [this, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearMap.id_apply, ← bdry_single_one σ, bdry_bdry ha, map_zero,
        sub_zero]
  show ev act (smallCochain 𝒰 act a n φ) (bdryOne a σ) = ev act (cobdry act a φ) _
  rw [key, LinearMap.comp_apply, hpi, ev_cobdry]

/-- A twisted cocycle of degree zero is its composite with the map to small chains. -/
theorem eq_smallCochain_zero {φ : Simplex X 0 → M} (hφ : cobdry act a φ = 0) :
    φ = smallCochain 𝒰 act a 0 φ := by
  funext σ
  simp only [smallCochain, toSmallOne]
  rw [map_sub, ← ev_cobdry act φ, hφ, show ev act (0 : Simplex X 1 → M) = 0 from
      Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp [ev_single]),
    LinearMap.zero_apply, sub_zero, ev_single]
  simp

/-- A twisted cocycle differs from its composite with the map to small chains by a
coboundary. -/
theorem eq_smallCochain_add {φ : Simplex X (n + 1) → M} (hφ : cobdry act a φ = 0) :
    φ = smallCochain 𝒰 act a (n + 1) φ + cobdry act a fun τ => ev act φ (hopOne 𝒰 a τ) := by
  have key : ev act (fun τ => ev act φ (hopOne 𝒰 a τ)) = ev act φ ∘ₗ hop 𝒰 a n := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    simp [ev_single, hop, extend_single, ev_translate]
  funext σ
  rw [Pi.add_apply, smallCochain, cobdry, key, LinearMap.comp_apply, toSmallOne, map_sub, map_sub,
    ← ev_cobdry act φ, hφ, show ev act (0 : Simplex X (n + 2) → M) = 0 from
      Finsupp.lhom_ext' fun p => LinearMap.ext_ring (by simp [ev_single]),
    LinearMap.zero_apply, sub_zero, sub_add_cancel, ev_single]
  simp

end Small

section Metric

variable {X : Type*} [PseudoMetricSpace X] {G : Type*} [Group G]

/-- The sets of diameter at most `ρ`. -/
def diamCover (ρ : ℝ) : Set (Set X) := {U | ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ρ}

/-- The values of `a` on edges of diameter at most `ρ` are those of `c` on the end points. -/
def IsEdgeValue (ρ : ℝ) (c : X → X → G) (a : Simplex X 1 → G) : Prop :=
  ∀ e : C(Splx 1, X), IsSmall (diamCover ρ) e →
    a (SingularSimplex.ofMap e) = c (e (vertices 1 0)) (e (vertices 1 1))

/-- A point of reference of a simplex: its vertex `0`. -/
def simplexPos {n : ℕ} (σ : C(Splx n, X)) : X := σ (vertices n 0)

variable {a : Simplex X 1 → G} {c : X → X → G} {ρ : ℝ}
  {M : Type*} [AddCommGroup M] (act : G →* AddMonoid.End M) {n k : ℕ}

/-- A simplex of small diameter has its points close. -/
theorem dist_le_of_isSmall {σ : C(Splx n, X)} (h : IsSmall (diamCover ρ) σ) (t u : Splx n) :
    dist (σ t) (σ u) ≤ ρ := by
  obtain ⟨U, hU, hσ⟩ := h
  exact hU _ (hσ ⟨t, rfl⟩) _ (hσ ⟨u, rfl⟩)

omit [Group G] in
/-- A label in a simplex of small diameter is the value of `c` on the end points. -/
theorem label_ofMap (hac : IsEdgeValue ρ c a) {σ : C(Splx n, X)} (h : IsSmall (diamCover ρ) σ)
    (p q : Splx n) :
    label (.stdSimplex n) a (SingularSimplex.toMap (SingularSimplex.ofMap σ)) p q =
      c (σ p) (σ q) := by
  rw [label, image, SingularSimplex.toMap_ofMap]
  refine (hac _ (h.comp _)).trans ?_
  simp [Straightening.stdSimplex, vertices, affine_vertex]

/-- Values of twisted cochains on the lift of a chain of points of a simplex of small diameter. -/
theorem ev_lift_ofMap (hac : IsEdgeValue ρ c a) {σ : C(Splx n, X)}
    (h : IsSmall (diamCover ρ) σ) (φ : Simplex X k → M)
    (d : TupleComplex.Chain (Splx n) (k + 1)) :
    ev act φ (lift (.stdSimplex n) a (SingularSimplex.toMap (SingularSimplex.ofMap σ))
        (stdSimplex.vertex 0) k d) =
      linearCombination ℤ (fun τ => act (c (simplexPos σ) (simplexPos τ))
        (φ (SingularSimplex.ofMap τ))) (real σ k d) := by
  suffices hs : ev act φ ∘ₗ lift (.stdSimplex n) a
      (SingularSimplex.toMap (SingularSimplex.ofMap σ)) (stdSimplex.vertex 0) k =
      linearCombination ℤ (fun τ => act (c (simplexPos σ) (simplexPos τ))
        (φ (SingularSimplex.ofMap τ))) ∘ₗ real σ k from LinearMap.congr_fun hs d
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, lift_single, ev_single, real_single, linearCombination_single,
    one_smul, label_ofMap hac h, simplexPos, vertices]
  rw [image, SingularSimplex.toMap_ofMap]
  simp [Straightening.stdSimplex, affine_vertex]

/-- The twisted coboundary on simplices of small diameter is the pullback along the boundary. -/
theorem cobdry_ofMap (hac : IsEdgeValue ρ c a) (ha : IsCocycle a) {σ : C(Splx (n + 1), X)}
    (h : IsSmall (diamCover ρ) σ) (φ : Simplex X n → M) :
    cobdry act a φ (SingularSimplex.ofMap σ) =
      pullback act c simplexPos simplexPos (sbdry X n) (φ ∘ SingularSimplex.ofMap) σ := by
  rw [cobdry, ← bdry_single_one, ← lift_vertices ha, bdry_lift _ ha, ev_lift_ofMap act hac h,
    ← sbdry_real, real_vertices]
  rfl

/-- The chain map to small twisted chains on a simplex of small diameter is that of singular
chains. -/
theorem ev_toSmallOne_ofMap (hac : IsEdgeValue ρ c a) (ha : IsCocycle a) (𝒰 : Set (Set X))
    {σ : C(Splx n, X)} (h : IsSmall (diamCover ρ) σ) (φ : Simplex X n → M) :
    ev act φ (toSmallOne 𝒰 a n (SingularSimplex.ofMap σ)) =
      pullback act c simplexPos simplexPos (toSmall 𝒰 n) (φ ∘ SingularSimplex.ofMap) σ := by
  set f := SingularSimplex.toMap (SingularSimplex.ofMap σ)
  have hf : f = σ := SingularSimplex.toMap_ofMap σ
  have hreal : ∀ {j : ℕ} (τ : C(Splx j, X)) (m : ℕ),
      Dsum X j m (single τ 1) = real τ (j + 1) (telescope m (j + 1) (single (vertices j) 1)) := by
    intro j τ m
    simp [Dsum_apply, telescope_apply, map_sum, Sd_iterate_single, Th_real]
  cases n with
  | zero =>
    simp only [toSmallOne]
    rw [← lift_vertices ha, hopOne, bdry_lift _ ha, ← map_sub,
      ev_lift_ofMap act hac h, map_sub (real σ 0), real_vertices, ← sbdry_real, ← hreal,
      SingularSimplex.toMap_ofMap, ← hop_single]
    rfl
  | succ n =>
    have hface : hop 𝒰 a n (bdryOne a (SingularSimplex.ofMap σ)) =
        lift (.stdSimplex (n + 1)) a f (stdSimplex.vertex 0) (n + 1)
          (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • telescope (depth 𝒰 (f.comp (face n i)))
            (n + 1) (single (vertices (n + 1) ∘ i.succAbove) 1)) := by
      rw [← bdry_single_one, ← lift_vertices ha, bdry_lift _ ha, TupleComplex.bdry_single]
      simp only [map_sum, map_smul, hop_single_face ha]
      rfl
    simp only [toSmallOne]
    rw [hface, ← lift_vertices ha, hopOne, bdry_lift _ ha, ← map_sub, ← map_sub,
      ev_lift_ofMap act hac h, map_sub (real σ (n + 1)), map_sub (real σ (n + 1)), real_vertices,
      ← sbdry_real, ← hreal, hf, SingularSimplex.toMap_ofMap, ← hop_single]
    have hfaces : real σ (n + 1) (∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        telescope (depth 𝒰 (σ.comp (face n i))) (n + 1)
          (single (vertices (n + 1) ∘ i.succAbove) 1)) =
        SingularSubdivision.hop 𝒰 n (sbdry X n (single σ 1)) := by
      rw [sbdry_single, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, hop_single, hreal, face_eq_affine, real_comp_affine, map_telescope,
        map_affine_vertices]
    rw [hfaces]
    rfl

end Metric

end TopologicalFour.Twisted
