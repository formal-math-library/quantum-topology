/-
Singular chains twisted by a group valued cocycle.
-/
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# Twisted singular chains

A function `a` on the singular `1`-simplices of `X` with values in a group `G` that multiplies on
triangles stands for a homomorphism of the fundamental groupoid to `G`.  Twisted chains are the
combinations of pairs of a simplex and a group element; they are the chains of the covering that
`a` defines, with the group element as the sheet of the vertex `0`.

A family of straight simplices in a space `Z`, such as the affine simplices of a standard simplex
or of a prism over it, is carried by a map `Z → X` to twisted chains compatibly with boundaries.
So an identity between chains of tuples of points gives one between twisted chains.

## Main definitions

* `TopologicalFour.Twisted.IsCocycle a`: the values of `a` multiply on triangles.
* `TopologicalFour.Twisted.Straightening Z`: straight simplices in `Z`.
* `TopologicalFour.Twisted.lift`: tuples of points of `Z` as twisted chains.
* `TopologicalFour.Twisted.bdry`: the twisted boundary.
* `TopologicalFour.Twisted.ev`, `TopologicalFour.Twisted.cobdry`: values of twisted cochains and
  their coboundary.
-/

open CategoryTheory Simplicial Opposite SingularSubdivision Finsupp

universe u

noncomputable section

namespace TopologicalFour.Twisted

/-- The singular `n`-simplices of `X`. -/
abbrev Simplex (X : Type u) [TopologicalSpace X] (n : ℕ) : Type u :=
  (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌

/-- Twisted chains: combinations of simplices, each with a group element. -/
abbrev Chain (X : Type u) [TopologicalSpace X] (G : Type*) (n : ℕ) :=
  (Simplex X n × G) →₀ ℤ

/-- Straight simplices in a space: one with given vertices for every tuple, so that restriction
along an affine simplex of the standard simplex gives the straight simplex of the image points. -/
structure Straightening (Z : Type*) [TopologicalSpace Z] where
  /-- The straight simplex with the given vertices. -/
  aff : ∀ {k : ℕ}, (Fin (k + 1) → Z) → C(Splx k, Z)
  /-- Its vertices are the given ones. -/
  aff_vertex : ∀ {k : ℕ} (v : Fin (k + 1) → Z) (i : Fin (k + 1)),
    aff v (stdSimplex.vertex i) = v i
  /-- It restricts along affine simplices to straight simplices. -/
  aff_comp : ∀ {k j : ℕ} (v : Fin (k + 1) → Z) (w : Fin (j + 1) → Splx k),
    (aff v).comp (affine w) = aff fun i => aff v (w i)

/-- The affine simplices of a standard simplex. -/
def Straightening.stdSimplex (n : ℕ) : Straightening (Splx n) where
  aff v := affine v
  aff_vertex := affine_vertex
  aff_comp := affine_comp_affine

variable {X : Type u} [TopologicalSpace X] {G : Type*} [Group G]
variable {Z : Type*} [TopologicalSpace Z] (S : Straightening Z)
variable {a : Simplex X 1 → G} {n k : ℕ}

/-- The values of `a` multiply on triangles. -/
def IsCocycle (a : Simplex X 1 → G) : Prop :=
  ∀ τ : Simplex X 2, a ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
    a ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) = a ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)

/-- The straight simplex on the points `w`, read through `F`. -/
def image (F : C(Z, X)) (w : Fin (k + 1) → Z) : Simplex X k :=
  SingularSimplex.ofMap (F.comp (S.aff w))

/-- The faces of a straight simplex are straight. -/
theorem δ_image (F : C(Z, X)) (w : Fin (k + 2) → Z) (i : Fin (k + 2)) :
    (TopCat.toSSet.obj (TopCat.of X)).δ i (image S F w) = image S F (w ∘ i.succAbove) := by
  rw [image, SingularSimplex.δ_ofMap, image]
  congr 1
  change F.comp ((S.aff w).comp (face k i)) = _
  rw [face_eq_affine, S.aff_comp]
  congr 2
  funext j
  exact S.aff_vertex w _

/-- The map of a straight simplex. -/
theorem toMap_image (F : C(Z, X)) (w : Fin (k + 1) → Z) :
    SingularSimplex.toMap (image S F w) = F.comp (S.aff w) :=
  SingularSimplex.toMap_ofMap _

/-- A straight simplex in a straight simplex is straight. -/
theorem image_toMap_image {j : ℕ} (F : C(Z, X)) (w : Fin (k + 1) → Z)
    (u : Fin (j + 1) → Splx k) :
    image (.stdSimplex k) (SingularSimplex.toMap (image S F w)) u =
      image S F (S.aff w ∘ u) := by
  rw [toMap_image, image, image]
  exact congrArg SingularSimplex.ofMap
    (by rw [ContinuousMap.comp_assoc]; exact congrArg F.comp (S.aff_comp w u))

/-- Every simplex is the straight simplex on the vertices, read through itself. -/
theorem image_vertices (σ : Simplex X n) :
    image (.stdSimplex n) (SingularSimplex.toMap σ) (vertices n) = σ := by
  rw [image]
  conv_rhs => rw [← SingularSimplex.ofMap_toMap σ]
  exact congrArg SingularSimplex.ofMap
    (ContinuousMap.ext fun t => congrArg (SingularSimplex.toMap σ) (affine_vertices t))

/-- The value of `a` on the straight segment from `p` to `q`, read through `F`. -/
def label (a : Simplex X 1 → G) (F : C(Z, X)) (p q : Z) : G := a (image S F ![p, q])

/-- Labels multiply along straight segments. -/
theorem label_mul (ha : IsCocycle a) (F : C(Z, X)) (p q r : Z) :
    label S a F p q * label S a F q r = label S a F p r := by
  have h := ha (image S F ![p, q, r])
  rw [δ_image, δ_image, δ_image] at h
  have e₂ : ![p, q, r] ∘ (2 : Fin 3).succAbove = ![p, q] := by
    funext i; fin_cases i <;> rfl
  have e₀ : ![p, q, r] ∘ (0 : Fin 3).succAbove = ![q, r] := by
    funext i; fin_cases i <;> rfl
  have e₁ : ![p, q, r] ∘ (1 : Fin 3).succAbove = ![p, r] := by
    funext i; fin_cases i <;> rfl
  rw [e₂, e₀, e₁] at h
  exact h

/-- The label of a constant segment is trivial. -/
theorem label_self (ha : IsCocycle a) (F : C(Z, X)) (p : Z) : label S a F p p = 1 :=
  left_eq_mul.1 (label_mul S ha F p p p).symm

omit [Group G] in
/-- Labels inside a straight simplex are labels. -/
theorem label_toMap_image (F : C(Z, X)) (w : Fin (k + 1) → Z) (p q : Splx k) :
    label (.stdSimplex k) a (SingularSimplex.toMap (image S F w)) p q =
      label S a F (S.aff w p) (S.aff w q) := by
  rw [label, label, image_toMap_image]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- The translate of a twisted chain by a group element. -/
def translate (g : G) (n : ℕ) : Chain X G n →ₗ[ℤ] Chain X G n :=
  lmapDomain ℤ ℤ fun p => (p.1, g * p.2)

theorem translate_single (g : G) (p : Simplex X n × G) (c : ℤ) :
    translate g n (single p c) = single (p.1, g * p.2) c := by
  simp [translate, lmapDomain_apply, mapDomain_single]

theorem translate_translate (g h : G) (c : Chain X G n) :
    translate g n (translate h n c) = translate (g * h) n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single p c => simp [translate_single, mul_assoc]

theorem translate_one (c : Chain X G n) : translate 1 n c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single p c => simp [translate_single]

/-- The extension of an assignment on simplices to an equivariant map of twisted chains. -/
def extend (D : Simplex X n → Chain X G k) : Chain X G n →ₗ[ℤ] Chain X G k :=
  linearCombination ℤ fun p => translate p.2 k (D p.1)

theorem extend_single (D : Simplex X n → Chain X G k) (p : Simplex X n × G) :
    extend D (single p 1) = translate p.2 k (D p.1) := by
  simp [extend]

theorem extend_translate (D : Simplex X n → Chain X G k) (g : G) (c : Chain X G n) :
    extend D (translate g n c) = translate g k (extend D c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p c => simp [translate_single, extend, translate_translate]

/-- A tuple of points of `Z` as a twisted chain: the straight simplex, on the sheet got by
following the straight segment from the base point `z` to the vertex `0`. -/
def lift (a : Simplex X 1 → G) (F : C(Z, X)) (z : Z) (k : ℕ) :
    TupleComplex.Chain Z (k + 1) →ₗ[ℤ] Chain X G k :=
  lmapDomain ℤ ℤ fun w => (image S F w, label S a F z (w 0))

omit [Group G] in
theorem lift_single (F : C(Z, X)) (z : Z) (w : Fin (k + 1) → Z) :
    lift S a F z k (single w 1) = single (image S F w, label S a F z (w 0)) 1 := by
  simp [lift, lmapDomain_apply, mapDomain_single]

/-- A simplex with the trivial sheet is the lift of its vertices. -/
theorem lift_vertices (ha : IsCocycle a) (σ : Simplex X n) :
    lift (.stdSimplex n) a (SingularSimplex.toMap σ) (stdSimplex.vertex 0) n
        (single (vertices n) 1) = single (σ, 1) 1 := by
  rw [lift_single, image_vertices]
  exact congrArg (fun g => single (σ, g) 1) (label_self _ ha _ _)

/-- The boundary of a simplex with the trivial sheet: the face opposite the vertex `0` moves to
the sheet of the vertex `1`. -/
def bdryOne (a : Simplex X 1 → G) (σ : Simplex X (n + 1)) : Chain X G n :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ,
      label (.stdSimplex (n + 1)) a (SingularSimplex.toMap σ) (stdSimplex.vertex 0)
        (stdSimplex.vertex (i.succAbove 0))) 1

/-- The twisted boundary. -/
def bdry (a : Simplex X 1 → G) (n : ℕ) : Chain X G (n + 1) →ₗ[ℤ] Chain X G n :=
  extend (bdryOne a)

theorem bdry_translate (g : G) (c : Chain X G (n + 1)) :
    bdry a n (translate g (n + 1) c) = translate g n (bdry a n c) :=
  extend_translate _ g c

/-- Lifting tuples commutes with boundaries. -/
theorem bdry_lift (ha : IsCocycle a) (F : C(Z, X)) (z : Z) (c : TupleComplex.Chain Z (k + 2)) :
    bdry a k (lift S a F z (k + 1) c) = lift S a F z k (TupleComplex.bdry Z (k + 1) c) := by
  suffices h : bdry a k ∘ₗ lift S a F z (k + 1) =
      lift S a F z k ∘ₗ TupleComplex.bdry Z (k + 1) from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, lift_single, bdry, extend_single, bdryOne,
    TupleComplex.bdry_single, map_sum, map_smul, translate_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [δ_image, label_toMap_image, S.aff_vertex, S.aff_vertex, label_mul S ha]
  rfl

/-- Lifting tuples of a straight simplex, and translating to its sheet, is lifting their
images. -/
theorem lift_toMap_image (ha : IsCocycle a) (F : C(Z, X)) (z : Z) (w : Fin (k + 1) → Z)
    {j : ℕ} (c : TupleComplex.Chain (Splx k) (j + 1)) :
    translate (label S a F z (w 0)) j
        (lift (.stdSimplex k) a (SingularSimplex.toMap (image S F w)) (stdSimplex.vertex 0) j c) =
      lift S a F z j (TupleComplex.map (S.aff w) (j + 1) c) := by
  suffices h : translate (label S a F z (w 0)) j ∘ₗ
      lift (.stdSimplex k) a (SingularSimplex.toMap (image S F w)) (stdSimplex.vertex 0) j =
      lift S a F z j ∘ₗ TupleComplex.map (S.aff w) (j + 1) from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun u => ?_
  simp only [LinearMap.comp_apply, lift_single, translate_single, TupleComplex.map_single,
    image_toMap_image, label_toMap_image, S.aff_vertex, label_mul S ha]
  rfl

/-- The twisted boundary squares to zero. -/
theorem bdry_bdry (ha : IsCocycle a) (c : Chain X G (n + 2)) :
    bdry a n (bdry a (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single p m =>
    have h : (single p m : Chain X G (n + 2)) = m • translate p.2 (n + 2) (single (p.1, 1) 1) := by
      simp [translate_single]
    rw [h, map_smul, map_smul, bdry_translate, bdry_translate, ← lift_vertices ha, bdry_lift _ ha,
      bdry_lift _ ha, TupleComplex.bdry_bdry]
    simp

section Cochain

variable {M : Type*} [AddCommGroup M] (act : G →* AddMonoid.End M)

/-- The value of a twisted cochain on a twisted chain: on the sheet `g` the value is moved by
`g`. -/
def ev (φ : Simplex X n → M) : Chain X G n →ₗ[ℤ] M :=
  linearCombination ℤ fun p => act p.2 (φ p.1)

theorem ev_single (φ : Simplex X n → M) (p : Simplex X n × G) :
    ev act φ (single p 1) = act p.2 (φ p.1) := by
  simp [ev]

theorem ev_translate (φ : Simplex X n → M) (g : G) (c : Chain X G n) :
    ev act φ (translate g n c) = act g (ev act φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p m => simp [ev, translate_single, map_zsmul]

/-- The twisted coboundary. -/
def cobdry (a : Simplex X 1 → G) (φ : Simplex X n → M) : Simplex X (n + 1) → M :=
  fun σ => ev act φ (bdryOne a σ)

/-- The twisted coboundary is dual to the twisted boundary. -/
theorem ev_cobdry (φ : Simplex X n → M) (c : Chain X G (n + 1)) :
    ev act (cobdry act a φ) c = ev act φ (bdry a n c) := by
  suffices h : ev act (cobdry act a φ) = ev act φ ∘ₗ bdry a n from LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [bdry, extend_single, ev_translate, ev_single, cobdry]

/-- The twisted coboundary squares to zero. -/
theorem cobdry_cobdry (ha : IsCocycle a) (φ : Simplex X n → M) :
    cobdry act a (cobdry act a φ) = 0 := by
  funext σ
  rw [cobdry, ev_cobdry, Pi.zero_apply]
  have h : bdryOne a σ = bdry a (n + 1) (single (σ, 1) 1) := by
    rw [bdry, extend_single, translate_one]
  rw [h, bdry_bdry ha, map_zero]

end Cochain

end TopologicalFour.Twisted
