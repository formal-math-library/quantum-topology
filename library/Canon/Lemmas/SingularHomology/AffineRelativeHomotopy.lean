import Canon.Lemmas.SingularHomology.AffineRelativeMoves
import Mathlib.Topology.Homotopy.Basic

/-!
# Quadrilaterals and homotopies for relative classes of affine chains

This file continues `Canon.Lemmas.SingularHomology.AffineRelativeMoves`.

* A quadrilateral with vertices `a b c d` in cyclic order is the chain
  `TupleComplex.quad a b c d = tri a b c + tri a c d` of two triangles; its class modulo `B`,
  `relativeHomology.ofSquare`, makes sense when `Φ` maps the four sides into `B`, whatever
  happens on the diagonal.  The rules: rotation and reflection of the vertices
  (`relativeHomology.ofSquare_rot`, `relativeHomology.ofSquare_reflect`) and moving the
  vertices (`relativeHomology.ofSquare_prism`).
* **Change of the domain** (`relativeHomology.ofAffineChain_map`,
  `relativeHomology.ofTriangle_congr_of_convex`, `relativeHomology.ofSquare_congr_of_convex`):
  the class of a chain does not change when the convex set and the map are replaced by others
  that give the same singular simplices, for instance two maps that agree on a convex set
  containing the vertices.
* The prism over a triangle (`TupleComplex.prismChain`) has boundary the difference of the two
  triangles minus the prisms over the edges (`TupleComplex.bdry_prismChain`).
* **Homotopy invariance** (`relativeHomology.ofAffineChain_eq_of_homotopy`,
  `relativeHomology.ofTriangle_eq_of_homotopy`): if `H` is a homotopy from `Φ₀` to `Φ₁` and,
  at every time, `H` maps into `B` the segments that carry the boundary of a chain `c` of
  triangles, then `c` has the same class through `Φ₀` and through `Φ₁`.  The proof realises
  the prisms in the convex set `[0, 1] × Q`.
* **Two parametrisations** (`relativeHomology.ofTriangle_comp_eq_of_convex`): for a map `σ`
  on a convex set `Ω` and two maps `f`, `g : Q → Ω` that send each point of an edge into a
  common convex set mapped into `B` by `σ`, the classes of the triangle through `σ ∘ f` and
  through `σ ∘ g` agree, by the straight-line homotopy.
-/

open Finsupp

universe u v w

namespace TupleComplex

variable {V W : Type*}

/-- The chain of the quadrilateral with vertices `a`, `b`, `c`, `d` in cyclic order, cut into
two triangles by the diagonal from `a` to `c`. -/
noncomputable abbrev quad (a b c d : V) : Chain V 3 := tri a b c + tri a c d

/-- The boundary of a quadrilateral is the chain of its four sides; the diagonal cancels. -/
theorem bdry_quad (a b c d : V) :
    bdry V 2 (quad a b c d) =
      single ![a, b] 1 + single ![b, c] 1 + single ![c, d] 1 - single ![a, d] 1 := by
  rw [map_add, bdry_tri, bdry_tri]
  abel

/-- The prism over an edge: the chain of the two triangles into which the quadrilateral swept
by the edge `a₀ a₁` moving to `b₀ b₁` is cut. -/
noncomputable abbrev edgePrism (a₀ a₁ b₀ b₁ : V) : Chain V 3 := tri a₀ b₀ b₁ - tri a₀ a₁ b₁

/-- The prism over a triangle: the chain of the three tetrahedra into which the prism swept by
the triangle `a₀ a₁ a₂` moving to `b₀ b₁ b₂` is cut. -/
noncomputable abbrev prismChain (a₀ a₁ a₂ b₀ b₁ b₂ : V) : Chain V 4 :=
  single ![a₀, b₀, b₁, b₂] 1 - single ![a₀, a₁, b₁, b₂] 1 + single ![a₀, a₁, a₂, b₂] 1

/-- The boundary of the prism over a triangle is the difference of the two triangles minus
the prisms over the three edges, taken with the signs of the boundary of the triangle. -/
theorem bdry_prismChain (a₀ a₁ a₂ b₀ b₁ b₂ : V) :
    bdry V 3 (prismChain a₀ a₁ a₂ b₀ b₁ b₂) =
      tri b₀ b₁ b₂ - tri a₀ a₁ a₂ -
        (edgePrism a₁ a₂ b₁ b₂ - edgePrism a₀ a₂ b₀ b₂ + edgePrism a₀ a₁ b₀ b₁) := by
  rw [map_add, map_sub, bdry_single_quadruple, bdry_single_quadruple, bdry_single_quadruple]
  simp only [edgePrism]
  abel

/-- The prism operator between two maps of the vertices: a triple goes to the prism over it,
from its image under `φ₀` to its image under `φ₁`. -/
noncomputable def prismOp (φ₀ φ₁ : V → W) : Chain V 3 →ₗ[ℤ] Chain W 4 :=
  Finsupp.linearCombination ℤ fun w : Fin 3 → V =>
    prismChain (φ₀ (w 0)) (φ₀ (w 1)) (φ₀ (w 2)) (φ₁ (w 0)) (φ₁ (w 1)) (φ₁ (w 2))

/-- The edge prism operator between two maps of the vertices: a pair goes to the prism over
it, from its image under `φ₀` to its image under `φ₁`. -/
noncomputable def edgePrismOp (φ₀ φ₁ : V → W) : Chain V 2 →ₗ[ℤ] Chain W 3 :=
  Finsupp.linearCombination ℤ fun u : Fin 2 → V =>
    edgePrism (φ₀ (u 0)) (φ₀ (u 1)) (φ₁ (u 0)) (φ₁ (u 1))

/-- The prism operator on a single triple. -/
theorem prismOp_single (φ₀ φ₁ : V → W) (w : Fin 3 → V) :
    prismOp φ₀ φ₁ (single w 1) =
      prismChain (φ₀ (w 0)) (φ₀ (w 1)) (φ₀ (w 2)) (φ₁ (w 0)) (φ₁ (w 1)) (φ₁ (w 2)) := by
  rw [prismOp, Finsupp.linearCombination_single, one_smul]

/-- The edge prism operator on a single pair. -/
theorem edgePrismOp_single (φ₀ φ₁ : V → W) (u : Fin 2 → V) :
    edgePrismOp φ₀ φ₁ (single u 1) = edgePrism (φ₀ (u 0)) (φ₀ (u 1)) (φ₁ (u 0)) (φ₁ (u 1)) := by
  rw [edgePrismOp, Finsupp.linearCombination_single, one_smul]

/-- The prism operator is a chain homotopy between the maps induced by `φ₀` and `φ₁`, in
degree two: `∂ P c = φ₁ c - φ₀ c - P ∂ c`. -/
theorem bdry_prismOp (φ₀ φ₁ : V → W) (c : Chain V 3) :
    bdry W 3 (prismOp φ₀ φ₁ c) =
      map φ₁ 3 c - map φ₀ 3 c - edgePrismOp φ₀ φ₁ (bdry V 2 c) := by
  suffices hs : bdry W 3 ∘ₗ prismOp φ₀ φ₁ =
      map φ₁ 3 - map φ₀ 3 - edgePrismOp φ₀ φ₁ ∘ₗ bdry V 2 from LinearMap.congr_fun hs c
  refine hom_ext fun w => ?_
  have h1 : φ₁ ∘ w = ![φ₁ (w 0), φ₁ (w 1), φ₁ (w 2)] := by
    funext i; fin_cases i <;> rfl
  have h0 : φ₀ ∘ w = ![φ₀ (w 0), φ₀ (w 1), φ₀ (w 2)] := by
    funext i; fin_cases i <;> rfl
  have hb : bdry V 2 (single w 1) =
      single ![w 1, w 2] 1 - single ![w 0, w 2] 1 + single ![w 0, w 1] 1 := by
    have hw : w = ![w 0, w 1, w 2] := by
      funext i; fin_cases i <;> rfl
    conv_lhs => rw [hw]
    exact bdry_tri _ _ _
  rw [LinearMap.comp_apply, prismOp_single, bdry_prismChain, LinearMap.sub_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, hb, map_single, map_single, h0, h1, map_add,
    map_sub, edgePrismOp_single, edgePrismOp_single, edgePrismOp_single]
  rfl

end TupleComplex

namespace AlgebraicTopology

open TupleComplex

variable {E : Type w} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Q : Set E} {X : Type u} [TopologicalSpace X]

section QuadMoves

variable (hQ : Convex ℝ Q) {Φ : C(Q, X)} {B : Set X} {a b c d m n : Q}

/-- The boundary of a quadrilateral whose four sides `Φ` maps into `B` is a thin chain. -/
theorem bdry_quad_mem_thinChains (hab : SegmentMapsTo Φ B a b) (hbc : SegmentMapsTo Φ B b c)
    (hcd : SegmentMapsTo Φ B c d) (had : SegmentMapsTo Φ B a d) :
    bdry Q 2 (quad a b c d) ∈ thinChains hQ Φ B 1 := by
  rw [bdry_quad]
  exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (single_mem_thinChains (hab.affineMapsTo_pair hQ) 1)
    (single_mem_thinChains (hbc.affineMapsTo_pair hQ) 1))
    (single_mem_thinChains (hcd.affineMapsTo_pair hQ) 1))
    (single_mem_thinChains (had.affineMapsTo_pair hQ) 1)

/-- Rotating the vertices of a quadrilateral does not change its chain, modulo boundaries,
when `Φ` maps the sides `a b` and `a d` into `B`. -/
theorem quad_rot_mem (c : Q) (hab : SegmentMapsTo Φ B a b) (had : SegmentMapsTo Φ B a d) :
    quad b c d a - quad a b c d ∈ relAffineBoundaries hQ Φ B 1 := by
  have h1 : tri b d a - tri a b d ∈ relAffineBoundaries hQ Φ B 1 := rot_mem hQ hab had
  convert Submodule.sub_mem _ h1 (flip_mem hQ (Φ := Φ) (B := B) a b c d) using 1
  simp only [quad]
  abel

/-- Reversing the cyclic order of the vertices of a quadrilateral changes the sign of its
chain, modulo boundaries, when `Φ` maps the four sides into `B`. -/
theorem quad_reflect_mem (hab : SegmentMapsTo Φ B a b) (hbc : SegmentMapsTo Φ B b c)
    (hcd : SegmentMapsTo Φ B c d) (had : SegmentMapsTo Φ B a d) :
    quad a d c b + quad a b c d ∈ relAffineBoundaries hQ Φ B 1 := by
  have h1 : tri a d c + tri a c d ∈ relAffineBoundaries hQ Φ B 1 := swap12_mem' hQ had hcd
  have h2 : tri a c b + tri a b c ∈ relAffineBoundaries hQ Φ B 1 := swap12_mem hQ hab hbc
  convert Submodule.add_mem _ h1 h2 using 1
  simp only [quad]
  abel

/-- Moving the vertices of a quadrilateral: the quadrilaterals `a₀ a₁ a₂ a₃` and
`b₀ b₁ b₂ b₃` differ by a boundary modulo `B` when `Φ` maps into `B` the four tetrahedra
spanned by a side of the first and the corresponding side of the second. -/
theorem quad_prism_mem {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Q}
    (h01 : AffineMapsTo hQ Φ B ![a₀, a₁, b₀, b₁]) (h12 : AffineMapsTo hQ Φ B ![a₁, a₂, b₁, b₂])
    (h23 : AffineMapsTo hQ Φ B ![a₂, a₃, b₂, b₃]) (h03 : AffineMapsTo hQ Φ B ![a₀, a₃, b₀, b₃]) :
    quad b₀ b₁ b₂ b₃ - quad a₀ a₁ a₂ a₃ ∈ relAffineBoundaries hQ Φ B 1 := by
  have e1 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (prismChain a₀ a₁ a₂ b₀ b₁ b₂)
  have e2 := bdry_mem_relAffineBoundaries (hQ := hQ) (Φ := Φ) (B := B) (k := 1)
    (prismChain a₀ a₂ a₃ b₀ b₂ b₃)
  rw [bdry_prismChain] at e1 e2
  have face : ∀ {p q r s : Q} (_ : AffineMapsTo hQ Φ B ![p, q, r, s]),
      edgePrism p q r s ∈ relAffineBoundaries hQ Φ B 1 := by
    intro p q r s hpqrs
    have h1 : ![p, q, r, s] ∘ (1 : Fin 4).succAbove = ![p, r, s] := by
      funext i; fin_cases i <;> rfl
    have h2 : ![p, q, r, s] ∘ (2 : Fin 4).succAbove = ![p, q, s] := by
      funext i; fin_cases i <;> rfl
    exact Submodule.sub_mem _ (single_mem_relAffineBoundaries (h1 ▸ hpqrs.comp_succAbove 1) 1)
      (single_mem_relAffineBoundaries (h2 ▸ hpqrs.comp_succAbove 2) 1)
  convert Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ e1 e2) (face h01)) (face h12)) (face h23)) (face h03) using 1
  simp only [quad, edgePrism]
  abel

end QuadMoves

section SquareClasses

variable (R : Type v) [CommRing R] (hQ : Convex ℝ Q) (A B : Set X) (h : B ⊆ A)

/-- The class in `H_2(A, B; R)` of the affine quadrilateral with vertices `a`, `b`, `c`, `d`
(in cyclic order) of a convex set `Q`, mapped to `X` by `Φ`: the class of the chain of the two
triangles `a b c` and `a c d`.  It is meaningful when `Φ` maps the four sides into `B`. -/
noncomputable abbrev relativeHomology.ofSquare (Φ : C(Q, X)) (a b c d : Q) :
    relativeHomology R A B h 2 :=
  relativeHomology.ofAffineChain R hQ A B h Φ 2 (quad a b c d)

variable {A B} {Φ : C(Q, X)} {a b c d m n : Q}

/-- Rotating the vertices of a quadrilateral does not change its class, when `Φ` maps the
sides `a b` and `a d` into `B`. -/
theorem relativeHomology.ofSquare_rot (c : Q) (hab : SegmentMapsTo Φ B a b)
    (had : SegmentMapsTo Φ B a d) :
    relativeHomology.ofSquare R hQ A B h Φ b c d a =
      relativeHomology.ofSquare R hQ A B h Φ a b c d :=
  relativeHomology.ofAffineChain_eq_of_sub_mem R hQ h (quad_rot_mem hQ c hab had)

/-- Reversing the cyclic order of the vertices of a quadrilateral changes the sign of its
class, when `Φ` maps the four sides into `B`. -/
theorem relativeHomology.ofSquare_reflect (hab : SegmentMapsTo Φ B a b)
    (hbc : SegmentMapsTo Φ B b c) (hcd : SegmentMapsTo Φ B c d) (had : SegmentMapsTo Φ B a d) :
    relativeHomology.ofSquare R hQ A B h Φ a d c b =
      -relativeHomology.ofSquare R hQ A B h Φ a b c d :=
  relativeHomology.ofAffineChain_eq_neg_of_add_mem R hQ h (quad_reflect_mem hQ hab hbc hcd had)

/-- **Moving a quadrilateral.**  The quadrilaterals `a₀ a₁ a₂ a₃` and `b₀ b₁ b₂ b₃` have the
same class when `Φ` maps into `B` the four tetrahedra spanned by a side of the first and the
corresponding side of the second. -/
theorem relativeHomology.ofSquare_prism {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : Q}
    (h01 : AffineMapsTo hQ Φ B ![a₀, a₁, b₀, b₁]) (h12 : AffineMapsTo hQ Φ B ![a₁, a₂, b₁, b₂])
    (h23 : AffineMapsTo hQ Φ B ![a₂, a₃, b₂, b₃]) (h03 : AffineMapsTo hQ Φ B ![a₀, a₃, b₀, b₃]) :
    relativeHomology.ofSquare R hQ A B h Φ b₀ b₁ b₂ b₃ =
      relativeHomology.ofSquare R hQ A B h Φ a₀ a₁ a₂ a₃ :=
  relativeHomology.ofAffineChain_eq_of_sub_mem R hQ h (quad_prism_mem hQ h01 h12 h23 h03)

variable (hΦ : ∀ x, Φ x ∈ A)

include hΦ

end SquareClasses

section Reparametrisation

variable (R : Type v) [CommRing R] (hQ : Convex ℝ Q) {A B : Set X} (h : B ⊆ A)
  {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] [ContinuousAdd E']
  [ContinuousSMul ℝ E'] {Q' : Set E'} (hQ' : Convex ℝ Q') {Φ : C(Q, X)} {Ψ : C(Q', X)} {k : ℕ}

/-- Change of the convex set: if a map `φ : Q → Q'` of the vertices is such that the affine
simplices of `Q'` on the images of the tuples of `Q`, read through `Ψ`, are the affine
simplices of `Q` read through `Φ`, then the realisation through `Ψ` of the image of a chain of
tuples is its realisation through `Φ`. -/
theorem affineTupleChain_map (φ : Q → Q')
    (hφ : ∀ w : Fin (k + 1) → Q,
      Ψ.comp (affineSimplex hQ' (φ ∘ w)) = Φ.comp (affineSimplex hQ w))
    (c : Chain Q (k + 1)) :
    affineTupleChain R hQ' Ψ k (TupleComplex.map φ (k + 1) c) = affineTupleChain R hQ Φ k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]
  | single w n =>
    have hn : (single w n : Chain Q (k + 1)) = n • single w 1 := by simp
    rw [hn, map_zsmul, map_zsmul, map_zsmul, map_single, affineTupleChain_single,
      affineTupleChain_single, hφ]

/-- Change of the convex set, for relative classes: under the hypothesis of
`affineTupleChain_map`, the class through `Ψ` of the image of a chain of tuples is its class
through `Φ`. -/
theorem relativeHomology.ofAffineChain_map (hΦ : ∀ x, Φ x ∈ A) (hΨ : ∀ x, Ψ x ∈ A) (φ : Q → Q')
    (hφ : ∀ w : Fin (k + 1) → Q,
      Ψ.comp (affineSimplex hQ' (φ ∘ w)) = Φ.comp (affineSimplex hQ w))
    (c : Chain Q (k + 1)) :
    relativeHomology.ofAffineChain R hQ' A B h Ψ k (TupleComplex.map φ (k + 1) c) =
      relativeHomology.ofAffineChain R hQ A B h Φ k c := by
  rw [relativeHomology.ofAffineChain_of_mem R hQ' h hΨ,
    relativeHomology.ofAffineChain_of_mem R hQ h hΦ, relAffineChain_apply, relAffineChain_apply,
    affineTupleChain_map R hQ hQ' (Φ := corestrict Φ A hΦ) (Ψ := corestrict Ψ A hΨ) φ]
  intro w
  ext t
  exact DFunLike.congr_fun (hφ w) t

/-- Two continuous maps `Φ` and `Ψ`, defined on two convex sets of the same vector space,
which agree at the common points of a convex set `K`, give the same singular simplex on every
tuple of points of `K`. -/
theorem comp_affineSimplex_eq_of_convex {Q₁ Q₂ : Set E} (hQ₁ : Convex ℝ Q₁) (hQ₂ : Convex ℝ Q₂)
    {Φ : C(Q₁, X)} {Ψ : C(Q₂, X)} {K : Set E} (hK : Convex ℝ K)
    (hΦΨ : ∀ (z₁ : Q₁) (z₂ : Q₂), (z₁ : E) = z₂ → (z₁ : E) ∈ K → Φ z₁ = Ψ z₂)
    {w₁ : Fin (k + 1) → Q₁} {w₂ : Fin (k + 1) → Q₂} (hw : ∀ i, (w₁ i : E) = w₂ i)
    (hwK : ∀ i, (w₁ i : E) ∈ K) :
    Φ.comp (affineSimplex hQ₁ w₁) = Ψ.comp (affineSimplex hQ₂ w₂) := by
  ext t
  refine hΦΨ _ _ ?_ (affineSimplex_mem_of_convex hQ₁ w₁ hK hwK t)
  rw [affineSimplex_apply_coe, affineSimplex_apply_coe]
  exact Finset.sum_congr rfl fun i _ => by rw [hw i]

/-- **Change of the domain of a triangle.**  If `Φ` on `Q₁` and `Ψ` on `Q₂` agree at the
common points of a convex set `K` that contains the three vertices, the triangle has the same
class through `Φ` and through `Ψ`. -/
theorem relativeHomology.ofTriangle_congr_of_convex {Q₁ Q₂ : Set E} (hQ₁ : Convex ℝ Q₁)
    (hQ₂ : Convex ℝ Q₂) {Φ : C(Q₁, X)} {Ψ : C(Q₂, X)} {K : Set E} (hK : Convex ℝ K)
    (hΦΨ : ∀ (z₁ : Q₁) (z₂ : Q₂), (z₁ : E) = z₂ → (z₁ : E) ∈ K → Φ z₁ = Ψ z₂)
    {a₁ b₁ c₁ : Q₁} {a₂ b₂ c₂ : Q₂} (ha : (a₁ : E) = a₂) (hb : (b₁ : E) = b₂)
    (hc : (c₁ : E) = c₂) (haK : (a₁ : E) ∈ K) (hbK : (b₁ : E) ∈ K) (hcK : (c₁ : E) ∈ K) :
    relativeHomology.ofTriangle R hQ₁ A B h Φ a₁ b₁ c₁ =
      relativeHomology.ofTriangle R hQ₂ A B h Ψ a₂ b₂ c₂ := by
  have e := comp_affineSimplex_eq_of_convex hQ₁ hQ₂ hK hΦΨ (w₁ := ![a₁, b₁, c₁])
    (w₂ := ![a₂, b₂, c₂]) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
  show relativeHomology.ofSimplex R A B h 2 _ = relativeHomology.ofSimplex R A B h 2 _
  rw [e]

/-- **Change of the domain of a quadrilateral.**  If `Φ` on `Q₁` and `Ψ` on `Q₂`, both with
values in `A`, agree at the common points of a convex set `K` that contains the four
vertices, the quadrilateral has the same class through `Φ` and through `Ψ`. -/
theorem relativeHomology.ofSquare_congr_of_convex {Q₁ Q₂ : Set E} (hQ₁ : Convex ℝ Q₁)
    (hQ₂ : Convex ℝ Q₂) {Φ : C(Q₁, X)} {Ψ : C(Q₂, X)} (hΦ : ∀ x, Φ x ∈ A) (hΨ : ∀ x, Ψ x ∈ A)
    {K : Set E} (hK : Convex ℝ K)
    (hΦΨ : ∀ (z₁ : Q₁) (z₂ : Q₂), (z₁ : E) = z₂ → (z₁ : E) ∈ K → Φ z₁ = Ψ z₂)
    {a₁ b₁ c₁ d₁ : Q₁} {a₂ b₂ c₂ d₂ : Q₂} (ha : (a₁ : E) = a₂) (hb : (b₁ : E) = b₂)
    (hc : (c₁ : E) = c₂) (hd : (d₁ : E) = d₂) (haK : (a₁ : E) ∈ K) (hbK : (b₁ : E) ∈ K)
    (hcK : (c₁ : E) ∈ K) (hdK : (d₁ : E) ∈ K) :
    relativeHomology.ofSquare R hQ₁ A B h Φ a₁ b₁ c₁ d₁ =
      relativeHomology.ofSquare R hQ₂ A B h Ψ a₂ b₂ c₂ d₂ := by
  have e1 := comp_affineSimplex_eq_of_convex hQ₁ hQ₂ hK hΦΨ (w₁ := ![a₁, b₁, c₁])
    (w₂ := ![a₂, b₂, c₂]) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
  have e2 := comp_affineSimplex_eq_of_convex hQ₁ hQ₂ hK hΦΨ (w₁ := ![a₁, c₁, d₁])
    (w₂ := ![a₂, c₂, d₂]) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
  show relativeHomology.ofAffineChain R hQ₁ A B h Φ 2
      (single ![a₁, b₁, c₁] 1 + single ![a₁, c₁, d₁] 1) =
    relativeHomology.ofAffineChain R hQ₂ A B h Ψ 2
      (single ![a₂, b₂, c₂] 1 + single ![a₂, c₂, d₂] 1)
  rw [relativeHomology.ofAffineChain_of_mem R hQ₁ h hΦ,
    relativeHomology.ofAffineChain_of_mem R hQ₂ h hΨ]
  congr 1
  rw [map_add, map_add, relAffineChain_single, relAffineChain_single, relAffineChain_single,
    relAffineChain_single]
  have e1' : corestrict (Φ.comp (affineSimplex hQ₁ ![a₁, b₁, c₁])) A (fun _ => hΦ _) =
      corestrict (Ψ.comp (affineSimplex hQ₂ ![a₂, b₂, c₂])) A (fun _ => hΨ _) := by
    ext t
    exact DFunLike.congr_fun e1 t
  have e2' : corestrict (Φ.comp (affineSimplex hQ₁ ![a₁, c₁, d₁])) A (fun _ => hΦ _) =
      corestrict (Ψ.comp (affineSimplex hQ₂ ![a₂, c₂, d₂])) A (fun _ => hΨ _) := by
    ext t
    exact DFunLike.congr_fun e2 t
  rw [e1', e2']

end Reparametrisation

section Homotopy

variable (hQ : Convex ℝ Q)

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
include hQ in
/-- The product of the unit interval with a convex set is convex. -/
theorem convex_Icc_prod : Convex ℝ ((Set.Icc (0 : ℝ) 1) ×ˢ Q) :=
  (convex_Icc 0 1).prod hQ

/-- The point `(s, x)` of the convex set `[0, 1] × Q`. -/
def timeSlice (s : unitInterval) (x : Q) : ((Set.Icc (0 : ℝ) 1) ×ˢ Q : Set (ℝ × E)) :=
  ⟨((s : ℝ), (x : E)), ⟨s.2, x.2⟩⟩

variable {Φ₀ Φ₁ : C(Q, X)}

/-- A homotopy between two maps on `Q`, as a continuous map on the convex subset `[0, 1] × Q`
of the product vector space. -/
def homotopyOnProd (H : Φ₀.Homotopy Φ₁) : C(((Set.Icc (0 : ℝ) 1) ×ˢ Q : Set (ℝ × E)), X) where
  toFun p := H (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
  continuous_toFun := by
    refine H.continuous.comp (Continuous.prodMk ?_ ?_)
    · exact Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    · exact Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _

/-- The affine simplex of `[0, 1] × Q` on the time `s` copies of a tuple of points of `Q`,
read through a homotopy, is the affine simplex of `Q` read through the homotopy at time
`s`. -/
theorem homotopyOnProd_affineSimplex (H : Φ₀.Homotopy Φ₁) (s : unitInterval) {k : ℕ}
    (w : Fin (k + 1) → Q) (t : stdSimplex ℝ (Fin (k + 1))) :
    homotopyOnProd H (affineSimplex (convex_Icc_prod hQ) (timeSlice s ∘ w) t) =
      H (s, affineSimplex hQ w t) := by
  have hp : ((affineSimplex (convex_Icc_prod hQ) (timeSlice s ∘ w) t :
      ((Set.Icc (0 : ℝ) 1) ×ˢ Q : Set (ℝ × E))) : ℝ × E) =
      ((s : ℝ), ((affineSimplex hQ w t : Q) : E)) := by
    rw [affineSimplex_apply_coe, affineSimplex_apply_coe]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Function.comp_apply, timeSlice, Prod.smul_fst, smul_eq_mul]
      rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
    · rw [Prod.snd_sum]
      simp only [Function.comp_apply, timeSlice, Prod.smul_snd]
  show H (_, _) = H (s, affineSimplex hQ w t)
  congr 1
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))

/-- If at every time a homotopy maps the segment from `x` to `y` into `B`, then, as a map on
`[0, 1] × Q`, it maps into `B` the affine simplex of every tuple of points that lie over this
segment. -/
theorem affineMapsTo_homotopyOnProd (H : Φ₀.Homotopy Φ₁) {B : Set X} {x y : Q}
    (hxy : ∀ (s : unitInterval) (z : Q), (z : E) ∈ segment ℝ (x : E) (y : E) → H (s, z) ∈ B)
    {k : ℕ} {w : Fin (k + 1) → ((Set.Icc (0 : ℝ) 1) ×ˢ Q : Set (ℝ × E))}
    (hw : ∀ i, (w i : ℝ × E).2 ∈ segment ℝ (x : E) (y : E)) :
    AffineMapsTo (convex_Icc_prod hQ) (homotopyOnProd H) B w :=
  AffineMapsTo.of_convex (S := (LinearMap.snd ℝ ℝ E) ⁻¹' segment ℝ (x : E) (y : E))
    ((convex_segment _ _).linear_preimage _) hw (fun p hp => hxy _ ⟨p.1.2, p.2.2⟩ hp)

variable (R : Type v) [CommRing R] {A B : Set X} (h : B ⊆ A)

/-- **Homotopy invariance of the relative class of a chain of triangles.**  Let `H` be a
homotopy, with values in `A`, between two maps `Φ₀` and `Φ₁` on a convex set `Q`, and `c` a
chain of triples of points of `Q` whose boundary is carried by pairs `(x, y)` such that, at
every time, `H` maps the segment from `x` to `y` into `B`.  Then `c` has the same class in
`H_2(A, B; R)` through `Φ₀` and through `Φ₁`. -/
theorem relativeHomology.ofAffineChain_eq_of_homotopy (H : Φ₀.Homotopy Φ₁) (hH : ∀ p, H p ∈ A)
    {c : Chain Q 3}
    (hc : bdry Q 2 c ∈ Finsupp.supported ℤ ℤ {u : Fin 2 → Q | ∀ (s : unitInterval) (z : Q),
      (z : E) ∈ segment ℝ (u 0 : E) (u 1 : E) → H (s, z) ∈ B}) :
    relativeHomology.ofAffineChain R hQ A B h Φ₀ 2 c =
      relativeHomology.ofAffineChain R hQ A B h Φ₁ 2 c := by
  have hΨ : ∀ p, homotopyOnProd H p ∈ A := fun p => hH _
  have hΦ₀ : ∀ x, Φ₀ x ∈ A := fun x => by
    rw [← H.apply_zero]
    exact hH _
  have hΦ₁ : ∀ x, Φ₁ x ∈ A := fun x => by
    rw [← H.apply_one]
    exact hH _
  have e0 := relativeHomology.ofAffineChain_map R hQ h (convex_Icc_prod hQ) hΦ₀ hΨ
    (timeSlice 0) (k := 2) (fun w => by
      ext t
      exact (homotopyOnProd_affineSimplex hQ H 0 w t).trans (H.apply_zero _)) c
  have e1 := relativeHomology.ofAffineChain_map R hQ h (convex_Icc_prod hQ) hΦ₁ hΨ
    (timeSlice 1) (k := 2) (fun w => by
      ext t
      exact (homotopyOnProd_affineSimplex hQ H 1 w t).trans (H.apply_one _)) c
  rw [← e0, ← e1]
  symm
  refine relativeHomology.ofAffineChain_eq_of_sub_mem R _ h ?_
  have hb := bdry_prismOp (timeSlice (Q := Q) 0) (timeSlice 1) c
  have hd : TupleComplex.map (timeSlice (Q := Q) 1) 3 c - TupleComplex.map (timeSlice 0) 3 c =
      bdry _ 3 (prismOp (timeSlice 0) (timeSlice 1) c) +
        edgePrismOp (timeSlice 0) (timeSlice 1) (bdry Q 2 c) := by
    rw [hb]
    abel
  rw [hd]
  refine Submodule.add_mem _ (bdry_mem_relAffineBoundaries _)
    (mem_relAffineBoundaries_of_mem_thinChains ?_)
  have key : Finsupp.supported ℤ ℤ {u : Fin 2 → Q | ∀ (s : unitInterval) (z : Q),
      (z : E) ∈ segment ℝ (u 0 : E) (u 1 : E) → H (s, z) ∈ B} ≤
      (thinChains (convex_Icc_prod hQ) (homotopyOnProd H) B 2).comap
        (edgePrismOp (timeSlice 0) (timeSlice 1)) := by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    show edgePrismOp (timeSlice 0) (timeSlice 1) (single u 1) ∈
      thinChains (convex_Icc_prod hQ) (homotopyOnProd H) B 2
    rw [edgePrismOp_single]
    refine Submodule.sub_mem _ (single_mem_thinChains ?_ 1) (single_mem_thinChains ?_ 1)
    · refine affineMapsTo_homotopyOnProd hQ H hu fun i => ?_
      fin_cases i
      · exact left_mem_segment ℝ _ _
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
    · refine affineMapsTo_homotopyOnProd hQ H hu fun i => ?_
      fin_cases i
      · exact left_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
      · exact right_mem_segment ℝ _ _
  exact key hc

/-- **Homotopy invariance of the relative class of a triangle.**  If `H` is a homotopy with
values in `A` from `Φ₀` to `Φ₁` which at every time maps the three edges of the triangle
`a b c` into `B`, the triangle has the same class through `Φ₀` and through `Φ₁`. -/
theorem relativeHomology.ofTriangle_eq_of_homotopy (H : Φ₀.Homotopy Φ₁) (hH : ∀ p, H p ∈ A)
    {a b c : Q}
    (hab : ∀ (s : unitInterval) (z : Q), (z : E) ∈ segment ℝ (a : E) (b : E) → H (s, z) ∈ B)
    (hbc : ∀ (s : unitInterval) (z : Q), (z : E) ∈ segment ℝ (b : E) (c : E) → H (s, z) ∈ B)
    (hac : ∀ (s : unitInterval) (z : Q), (z : E) ∈ segment ℝ (a : E) (c : E) → H (s, z) ∈ B) :
    relativeHomology.ofTriangle R hQ A B h Φ₀ a b c =
      relativeHomology.ofTriangle R hQ A B h Φ₁ a b c := by
  have hΦ₀ : ∀ x, Φ₀ x ∈ A := fun x => by
    rw [← H.apply_zero]
    exact hH _
  have hΦ₁ : ∀ x, Φ₁ x ∈ A := fun x => by
    rw [← H.apply_one]
    exact hH _
  rw [relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ₀,
    relativeHomology.ofTriangle_eq_ofAffineChain R hQ h hΦ₁]
  refine relativeHomology.ofAffineChain_eq_of_homotopy hQ R h H hH ?_
  rw [bdry_tri]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Finsupp.single_mem_supported ℤ 1 hbc)
    (Finsupp.single_mem_supported ℤ 1 hac)) (Finsupp.single_mem_supported ℤ 1 hab)

end Homotopy

section StraightLine

variable {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E'] [ContinuousAdd E']
  [ContinuousSMul ℝ E'] {Ω : Set E'}

/-- The straight-line homotopy between two maps `f` and `g` into a convex set `Ω`, followed by
a continuous map `σ` on `Ω`: at time `τ` it is `σ ((1 - τ) f + τ g)`. -/
def straightLineHomotopy (hΩ : Convex ℝ Ω) (σ : C(Ω, X)) (f g : C(Q, Ω)) :
    (σ.comp f).Homotopy (σ.comp g) where
  toFun p := σ ⟨(1 - (p.1 : ℝ)) • (f p.2 : E') + (p.1 : ℝ) • (g p.2 : E'),
    hΩ (f p.2).2 (g p.2).2 (sub_nonneg.2 p.1.2.2) p.1.2.1 (sub_add_cancel 1 _)⟩
  continuous_toFun := by
    refine σ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  map_zero_left x := by
    show σ _ = σ (f x)
    congr 1
    apply Subtype.ext
    simp
  map_one_left x := by
    show σ _ = σ (g x)
    congr 1
    apply Subtype.ext
    simp

/-- For every point `z` of the segment from `a` to `b`, the points `f z` and `g z` lie in a
common convex set that `σ` maps into `B`. -/
def SegmentJointlyMapsTo (σ : C(Ω, X)) (B : Set X) (f g : C(Q, Ω)) (a b : Q) : Prop :=
  ∀ z : Q, (z : E) ∈ segment ℝ (a : E) (b : E) → ∃ K : Set E', Convex ℝ K ∧
    (∀ ω : Ω, (ω : E') ∈ K → σ ω ∈ B) ∧ (f z : E') ∈ K ∧ (g z : E') ∈ K

omit [ContinuousAdd E] [ContinuousSMul ℝ E] [ContinuousAdd E'] [ContinuousSMul ℝ E'] in
/-- If `f` and `g` map the segment from `a` to `b` into one convex set that `σ` maps into
`B`, the condition `SegmentJointlyMapsTo` holds. -/
theorem SegmentJointlyMapsTo.of_convex {σ : C(Ω, X)} {B : Set X} {f g : C(Q, Ω)} {a b : Q}
    {K : Set E'} (hK : Convex ℝ K) (hKB : ∀ ω : Ω, (ω : E') ∈ K → σ ω ∈ B)
    (hf : ∀ z : Q, (z : E) ∈ segment ℝ (a : E) (b : E) → (f z : E') ∈ K)
    (hg : ∀ z : Q, (z : E) ∈ segment ℝ (a : E) (b : E) → (g z : E') ∈ K) :
    SegmentJointlyMapsTo σ B f g a b :=
  fun z hz => ⟨K, hK, hKB, hf z hz, hg z hz⟩

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- Under `SegmentJointlyMapsTo`, the straight-line homotopy maps the segment into `B` at
every time. -/
theorem SegmentJointlyMapsTo.straightLineHomotopy_mem (hΩ : Convex ℝ Ω) {σ : C(Ω, X)}
    {B : Set X} {f g : C(Q, Ω)} {a b : Q} (hab : SegmentJointlyMapsTo σ B f g a b)
    (τ : unitInterval) (z : Q) (hz : (z : E) ∈ segment ℝ (a : E) (b : E)) :
    straightLineHomotopy hΩ σ f g (τ, z) ∈ B := by
  obtain ⟨K, hK, hKB, hf, hg⟩ := hab z hz
  exact hKB _ (hK hf hg (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel 1 _))

variable (hQ : Convex ℝ Q) (R : Type v) [CommRing R] {A B : Set X} (h : B ⊆ A)

/-- **Two parametrisations of a triangle in a convex set.**  Let `σ` be a continuous map on a
convex set `Ω`, with values in `A`, and `f`, `g` two continuous maps from `Q` to `Ω`.  If, for
each edge of the triangle `a b c`, the maps `f` and `g` send every point of the edge into a
common convex set that `σ` maps into `B`, then the triangle has the same class through
`σ ∘ f` and through `σ ∘ g`: the straight-line homotopy keeps the edges in `B`. -/
theorem relativeHomology.ofTriangle_comp_eq_of_convex (hΩ : Convex ℝ Ω) (σ : C(Ω, X))
    (hσ : ∀ ω, σ ω ∈ A) (f g : C(Q, Ω)) {a b c : Q} (hab : SegmentJointlyMapsTo σ B f g a b)
    (hbc : SegmentJointlyMapsTo σ B f g b c) (hac : SegmentJointlyMapsTo σ B f g a c) :
    relativeHomology.ofTriangle R hQ A B h (σ.comp f) a b c =
      relativeHomology.ofTriangle R hQ A B h (σ.comp g) a b c :=
  relativeHomology.ofTriangle_eq_of_homotopy hQ R h (straightLineHomotopy hΩ σ f g)
    (fun _ => hσ _) (hab.straightLineHomotopy_mem hΩ) (hbc.straightLineHomotopy_mem hΩ)
    (hac.straightLineHomotopy_mem hΩ)

end StraightLine

end AlgebraicTopology

