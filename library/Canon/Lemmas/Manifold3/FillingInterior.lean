/-
Interiors of Dehn fillings, fillings along families of coefficient curves, and marked boundary
tori of the solid torus and of the thickened torus.
-/
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.BoundaryComponent
import Canon.Lemmas.Manifold3.DehnFilling
import Canon.Lemmas.Manifold3.DehnFillingAnnulus
import Canon.Lemmas.Manifold3.DehnFillingExists
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Manifold3.TopologicalBoundaryTori
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.Torus.CircleCurve
import Mathlib.Data.Countable.Small
import Mathlib.Topology.Instances.Shrink

/-!
# Interiors of Dehn fillings

Lemmas on the complement of the boundary of a space obtained by Dehn filling, used for the
fillings of the interior of a manifold with boundary tori.

* `TopManifold.complBoundaryHomeomorph`: a homeomorphism restricts to the complements of the
  boundaries.
* `Manifold3.IsDehnFilling.exists_homeomorph_small`: a Dehn filling of `N` is homeomorphic to a
  space in the universe of `N`.
* `Manifold3.isDehnFilling_subtype_iff`: a family of tori may be indexed by a subtype that is the
  whole index type.
* `Manifold3.exists_isDehnFilling_zpow`: for pairwise disjoint parametrised tori `τ i` in the
  boundary of a 3-manifold and coprime pairs `(p i, q i)`, there is a Dehn filling along the
  curves `u ↦ τ i (u ^ p i, u ^ q i)`.
* `Manifold3.BoundaryTori.exists_isDehnFilling_curve`: distinct boundary tori of a manifold have
  a filling along the curves of given coprime pairs.
* `Manifold3.nonempty_homeomorph_compl_boundary_solidTorus`,
  `Manifold3.nonempty_homeomorph_compl_boundary_thickenedTorus`: the interiors of the solid torus
  `D² × S¹` and of the thickened torus are the open solid torus and the open thickened torus,
  which are not compact.
* `Manifold3.exists_boundaryTori_closedBall_prod_circle`,
  `Manifold3.exists_boundaryTori_annulus_prod_circle`: the solid torus and the thickened torus
  with their boundary tori marked by the coordinates.
* `Manifold3.isDehnFilling_solidTorus_curve_iff`: the fillings of the marked solid torus along
  the curve with coefficients `(a, b)`, in the coordinates of the solid torus.
-/

open Set Metric Topology

namespace TopManifold

variable {n : ℕ} [NeZero n] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism restricts to a homeomorphism between the complements of the boundaries. -/
def complBoundaryHomeomorph (n : ℕ) [NeZero n] (e : X ≃ₜ Y) :
    ↥(boundary n X)ᶜ ≃ₜ ↥(boundary n Y)ᶜ :=
  e.subtype fun x => by
    rw [mem_compl_iff, mem_compl_iff, ← preimage_boundary (n := n) e, mem_preimage]

/-- The complement of an empty boundary is the whole space. -/
def complBoundaryHomeomorphOfEqEmpty (h : boundary n X = ∅) : ↥(boundary n X)ᶜ ≃ₜ X :=
  (Homeomorph.setCongr (by rw [h, compl_empty])).trans (Homeomorph.Set.univ X)

end TopManifold

namespace Manifold3

universe u v w

section General

variable {ι : Type*} [Finite ι] {N : Type v} [TopologicalSpace N] {T : ι → Set N}
  {c : ι → Circle → N} {M : Type w} [TopologicalSpace M]

/-- A Dehn filling of a space `N` is homeomorphic to a space in the universe of `N`: it is
covered by the images of `N` and of finitely many solid tori. -/
theorem IsDehnFilling.exists_homeomorph_small (h : IsDehnFilling N T c M) :
    ∃ (M' : Type v) (_ : TopologicalSpace M'), Nonempty (M ≃ₜ M') := by
  obtain ⟨j, g, hg⟩ := h.exists_gluing
  have : Small.{v} ι := Countable.toSmall ι
  have : Small.{v} M := by
    refine small_of_surjective
      (f := Sum.elim j fun x : ι × (closedBall (0 : ℂ) 1 × Circle) => g x.1 x.2) fun y => ?_
    have hy : y ∈ range j ∪ ⋃ i, range (g i) := hg.2.2.2.1 ▸ mem_univ y
    rcases hy with ⟨x, rfl⟩ | hy
    · exact ⟨Sum.inl x, rfl⟩
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
      exact ⟨Sum.inr (i, x), rfl⟩
  exact ⟨Shrink.{v} M, inferInstance, ⟨Shrink.homeomorph M⟩⟩

/-- The tori and the slope curves of a Dehn filling may be reindexed along a bijection. -/
theorem isDehnFilling_comp_equiv_iff {κ : Type*} [Finite κ] (σ : κ ≃ ι) :
    IsDehnFilling N (fun k => T (σ k)) (fun k => c (σ k)) M ↔ IsDehnFilling N T c M := by
  constructor
  · rintro ⟨hN, hT, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩
    refine ⟨hN, fun i => ?_, j, fun i => g (σ.symm i), hj, fun i => hg _,
      fun i k hik => hdis _ _ (σ.symm.injective.ne hik), ?_, fun i => ?_, fun i => ?_,
      fun i u => ?_⟩
    · simpa using hT (σ.symm i)
    · rw [← hcov]
      congr 1
      exact σ.symm.surjective.iUnion_comp fun k => range (g k)
    · simpa using hint (σ.symm i)
    · simpa using hbd (σ.symm i)
    · simpa using hmer (σ.symm i) u
  · rintro ⟨hN, hT, j, g, hj, hg, hdis, hcov, hint, hbd, hmer⟩
    refine ⟨hN, fun k => hT _, j, fun k => g (σ k), hj, fun k => hg _,
      fun i k hik => hdis _ _ (σ.injective.ne hik), ?_, fun k => hint _, fun k => hbd _,
      fun k u => hmer _ u⟩
    rw [← hcov]
    congr 1
    exact σ.surjective.iUnion_comp fun i => range (g i)

/-- A family of tori and slope curves indexed by a subtype that is the whole index type has the
same Dehn fillings as the family itself. -/
theorem isDehnFilling_subtype_iff {P : ι → Prop} (hP : ∀ i, P i) :
    IsDehnFilling N (fun i : {i // P i} => T i) (fun i => c i) M ↔ IsDehnFilling N T c M :=
  isDehnFilling_comp_equiv_iff (Equiv.subtypeUnivEquiv hP)

/-- A Dehn filling along all of the boundary is its own interior: the complement of its boundary
is the whole space. -/
theorem IsDehnFilling.nonempty_homeomorph_compl_boundary (h : IsDehnFilling N T c M)
    (hT : ⋃ i, T i = TopManifold.boundary 3 N) :
    Nonempty (M ≃ₜ ↥(TopManifold.boundary 3 M)ᶜ) :=
  ⟨(TopManifold.complBoundaryHomeomorphOfEqEmpty (h.boundary_eq_empty hT)).symm⟩

end General

/-- Existence of Dehn fillings along coefficient curves: for pairwise disjoint tori in the
boundary of a 3-manifold `N`, parametrised by closed embeddings `τ i` of `S¹ × S¹`, and coprime
pairs `(p i, q i)`, there is a space obtained from `N` by Dehn filling along these tori with the
curves `u ↦ τ i (u ^ p i, u ^ q i)` as slopes. -/
theorem exists_isDehnFilling_zpow {ι : Type u} [Finite ι] {N : Type v} [TopologicalSpace N]
    (hN : TopManifold.IsTopologicalManifold 3 N) (τ : ι → Circle × Circle → N)
    (hτ : ∀ i, IsClosedEmbedding (τ i))
    (hdisj : ∀ i k, i ≠ k → Disjoint (range (τ i)) (range (τ k)))
    (hb : ∀ i, range (τ i) ⊆ TopManifold.boundary 3 N) (p q : ι → ℤ)
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    ∃ (M : Type (max u v)) (_ : TopologicalSpace M),
      IsDehnFilling N (fun i => range (τ i)) (fun i u => τ i (u ^ p i, u ^ q i)) M := by
  choose a b hab using hpq
  -- the changes of coordinates of the tori that take the first circle to the slope curve
  let A : ι → Circle × Circle ≃ₜ Circle × Circle := fun i =>
    { toFun := fun x => (x.1 ^ p i * x.2 ^ (-b i), x.1 ^ q i * x.2 ^ a i)
      invFun := fun x => (x.1 ^ a i * x.2 ^ b i, x.1 ^ (-q i) * x.2 ^ p i)
      left_inv := fun x => Prod.ext (Torus.unimodular_inv_fst (hab i) x.1 x.2)
        (Torus.unimodular_inv_snd (hab i) x.1 x.2)
      right_inv := fun x => Prod.ext (Torus.unimodular_fst (hab i) x.1 x.2)
        (Torus.unimodular_snd (hab i) x.1 x.2)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hA : ∀ i (u : Circle), A i (u, 1) = (u ^ p i, u ^ q i) := fun i u =>
    Prod.ext (by show u ^ p i * 1 ^ (-b i) = u ^ p i; rw [one_zpow, mul_one])
      (by show u ^ q i * 1 ^ a i = u ^ q i; rw [one_zpow, mul_one])
  have hr : ∀ i, range (τ i ∘ A i) = range (τ i) := fun i => (A i).surjective.range_comp (τ i)
  obtain ⟨M, tM, h⟩ := exists_isDehnFilling (fun i => τ i ∘ A i)
    (fun i => (hτ i).comp (A i).isClosedEmbedding)
    (fun i k hik => by rw [hr, hr]; exact hdisj i k hik) hN (fun i => by rw [hr]; exact hb i)
  refine ⟨M, tM, ?_⟩
  have hT : (fun i => range (τ i ∘ A i)) = fun i => range (τ i) := funext hr
  have hc : (fun i (u : Circle) => (τ i ∘ A i) (u, 1)) = fun i u => τ i (u ^ p i, u ^ q i) := by
    funext i u
    exact congrArg (τ i) (hA i u)
  rw [hT, hc] at h
  exact h

section BoundaryTori

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}
  (T : BoundaryTori M k)

/-- Existence of the fillings of boundary tori along coefficient curves: for a family of distinct
boundary tori `T (f i)` of a second countable Hausdorff manifold and coprime pairs `p i`, there
is a space obtained by attaching solid tori along these tori with the curves of the pairs as
slopes. -/
theorem BoundaryTori.exists_isDehnFilling_curve [T2Space M] [SecondCountableTopology M]
    {ι : Type} [Finite ι] {f : ι → Fin k} (hf : Function.Injective f) (p : ι → ℤ × ℤ)
    (hp : ∀ i, IsCoprime (p i).1 (p i).2) :
    ∃ (W : Type u) (_ : TopologicalSpace W),
      IsDehnFilling M (fun i => range (T.torus (f i)))
        (fun i => T.curve (f i) (p i).1 (p i).2) W :=
  exists_isDehnFilling_zpow (TopManifold.IsTopologicalManifold.of_chartedSpace (X := M))
    (fun i => T.torus (f i))
    (fun i => (T.isEmbedding (f i)).continuous.isClosedEmbedding (T.isEmbedding (f i)).injective)
    (fun _ _ hij => T.disjoint (hf.ne hij))
    (fun i => T.iUnion_range_eq_boundary ▸ subset_iUnion (fun i => range (T.torus i)) (f i))
    (fun i => (p i).1) (fun i => (p i).2) hp

end BoundaryTori

section Models

/-- For a subset `S` of the plane, the part of `S × Y` that lies over the complement of a set
`B` is the product `(S ∖ B) × Y`. -/
def prodDiffHomeomorph (S B : Set ℂ) (Y : Type*) [TopologicalSpace Y] :
    {x : S × Y // (x.1 : ℂ) ∉ B} ≃ₜ ↥(S \ B) × Y where
  toFun x := (⟨x.1.1, x.1.1.2, x.2⟩, x.1.2)
  invFun y := ⟨(⟨y.1, y.1.2.1⟩, y.2), y.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.prodMk
    (Continuous.subtype_mk
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)) _)
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := Continuous.subtype_mk
    (Continuous.prodMk (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)
      continuous_snd) _

/-- The interior of the solid torus `D² × S¹`, the complement of its boundary, is the open solid
torus. -/
theorem nonempty_homeomorph_compl_boundary_solidTorus :
    Nonempty (↥(TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle))ᶜ ≃ₜ
      ball (0 : ℂ) 1 × Circle) := by
  have h1 : (TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × Circle))ᶜ =
      {x | (x.1 : ℂ) ∉ sphere (0 : ℂ) 1} := by
    rw [TopManifold.boundary_solidTorus]
    ext x
    simp
  have h2 : closedBall (0 : ℂ) 1 \ sphere (0 : ℂ) 1 = ball (0 : ℂ) 1 := closedBall_sdiff_sphere
  exact ⟨(Homeomorph.setCongr h1).trans ((prodDiffHomeomorph _ _ Circle).trans
    ((Homeomorph.setCongr h2).prodCongr (Homeomorph.refl Circle)))⟩

/-- The interior of the thickened torus, the product of the annulus `1/4 ≤ ‖x‖ ≤ 2` and the
circle, is the open thickened torus. -/
theorem nonempty_homeomorph_compl_boundary_thickenedTorus :
    Nonempty (↥(TopManifold.boundary 3
        (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle))ᶜ ≃ₜ
      ↥(ball (0 : ℂ) 2 \ closedBall (0 : ℂ) (1 / 4)) × Circle) := by
  have h1 : (TopManifold.boundary 3 (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle))ᶜ =
      {x | (x.1 : ℂ) ∉ sphere (0 : ℂ) 2 ∪ sphere (0 : ℂ) (1 / 4)} := by
    rw [AnnulusFilling.boundary_annulus_prod_circle]
    ext x
    simp
  have h2 : (closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) \
      (sphere (0 : ℂ) 2 ∪ sphere (0 : ℂ) (1 / 4)) =
      ball (0 : ℂ) 2 \ closedBall (0 : ℂ) (1 / 4) := by
    ext z
    simp only [mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, mem_union,
      mem_sphere_iff_norm, sub_zero, not_lt, not_or, not_le]
    constructor
    · rintro ⟨⟨h2, h4⟩, hn2, hn4⟩
      exact ⟨lt_of_le_of_ne h2 hn2, lt_of_le_of_ne h4 (Ne.symm hn4)⟩
    · rintro ⟨h2, h4⟩
      exact ⟨⟨h2.le, h4.le⟩, h2.ne, h4.ne'⟩
  exact ⟨(Homeomorph.setCongr h1).trans ((prodDiffHomeomorph _ _ Circle).trans
    ((Homeomorph.setCongr h2).prodCongr (Homeomorph.refl Circle)))⟩

/-- The open solid torus is not compact. -/
theorem not_compactSpace_ball_prod_circle : ¬ CompactSpace (ball (0 : ℂ) 1 × Circle) := by
  intro h
  have h1 : IsCompact (range fun x : ball (0 : ℂ) 1 × Circle => (x.1 : ℂ)) :=
    isCompact_range (continuous_subtype_val.comp continuous_fst)
  have h2 : (range fun x : ball (0 : ℂ) 1 × Circle => (x.1 : ℂ)) = ball (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.1.2
    · intro hz
      exact ⟨(⟨z, hz⟩, 1), rfl⟩
  rw [h2] at h1
  have h3 := h1.isClosed.closure_eq
  rw [closure_ball (0 : ℂ) one_ne_zero] at h3
  have h4 : (1 : ℂ) ∈ ball (0 : ℂ) 1 := h3 ▸ mem_closedBall_zero_iff.2 norm_one.le
  rw [mem_ball_zero_iff, norm_one] at h4
  exact lt_irrefl _ h4

/-- The solid torus `D² × S¹` with its boundary torus marked: for some atlas over the half-space
it has one boundary torus, parametrised so that `(u, v)` has disc coordinate `u` and circle
coordinate `v`. -/
theorem exists_boundaryTori_closedBall_prod_circle :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (closedBall (0 : ℂ) 1 × Circle))
      (T : BoundaryTori (closedBall (0 : ℂ) 1 × Circle) 1),
      ∀ u v : Circle, ((T.torus 0 (u, v)).1 : ℂ) = u ∧ (T.torus 0 (u, v)).2 = v := by
  obtain ⟨cs, T, hT⟩ := exists_boundaryTori_of_isTopologicalManifold
    TopManifold.isTopologicalManifold_solidTorus (fun _ : Fin 1 => torusToSolidTorus)
    (fun _ => isEmbedding_torusToSolidTorus) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (by rw [iUnion_const, range_torusToSolidTorus, TopManifold.boundary_solidTorus])
  exact ⟨cs, T, fun u v => by rw [hT]; exact ⟨rfl, rfl⟩⟩

/-- A parametrised torus of `S × S¹`, for a subset `S` of the plane, whose point `(u, v)` has
the coordinates `(r u, v)`, is the torus `‖x‖ = ‖r‖`. -/
theorem range_eq_of_coord {S : Set ℂ} {τ : Circle × Circle → S × Circle} {r : ℂ} (hr : r ≠ 0)
    (h : ∀ u v : Circle, ((τ (u, v)).1 : ℂ) = r * u ∧ (τ (u, v)).2 = v) :
    range τ = {x | ‖(x.1 : ℂ)‖ = ‖r‖} := by
  ext x
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    show ‖((τ (u, v)).1 : ℂ)‖ = ‖r‖
    rw [(h u v).1, norm_mul, Circle.norm_coe, mul_one]
  · intro hx
    have hx' : ‖(x.1 : ℂ) / r‖ = 1 := by
      rw [norm_div, show ‖(x.1 : ℂ)‖ = ‖r‖ from hx, div_self (norm_ne_zero_iff.2 hr)]
    refine ⟨(SolidTorusExtension.toCircle ((x.1 : ℂ) / r) hx', x.2), ?_⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · refine ((h _ _).1).trans ?_
      show r * ((x.1 : ℂ) / r) = (x.1 : ℂ)
      field_simp
    · exact (h _ _).2

/-- The torus `‖x‖ = r` of the thickened torus, the product of the annulus `1/4 ≤ ‖x‖ ≤ 2` and
the circle, parametrised by `(u, v) ↦ (r u, v)`. -/
noncomputable def annulusTorus (r : ℝ) (hr : 1 / 4 ≤ r ∧ r ≤ 2) (x : Circle × Circle) :
    ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle :=
  (⟨(r : ℂ) * (x.1 : ℂ), by
    have hn : ‖(r : ℂ) * (x.1 : ℂ)‖ = r :=
      AnnulusFilling.norm_real_mul_circle (by linarith [hr.1]) x.1
    exact ⟨mem_closedBall_zero_iff.2 (hn.le.trans hr.2), fun h => by
      rw [mem_ball_zero_iff, hn] at h
      linarith [hr.1]⟩⟩, x.2)

/-- The parametrisation of the torus `‖x‖ = r` of the thickened torus is an embedding. -/
theorem isEmbedding_annulusTorus (r : ℝ) (hr : 1 / 4 ≤ r ∧ r ≤ 2) :
    IsEmbedding (annulusTorus r hr) := by
  have hc : Continuous (annulusTorus r hr) :=
    Continuous.prodMk (Continuous.subtype_mk
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)) _) continuous_snd
  refine (hc.isClosedEmbedding fun x y hxy => ?_).isEmbedding
  have h1 : (r : ℂ) * (x.1 : ℂ) = (r : ℂ) * (y.1 : ℂ) :=
    congrArg (fun z : ↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle => (z.1 : ℂ)) hxy
  have hr0 : (r : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    linarith [hr.1]
  have h2 : (annulusTorus r hr x).2 = (annulusTorus r hr y).2 := congrArg Prod.snd hxy
  exact Prod.ext (Circle.ext (mul_left_cancel₀ hr0 h1)) h2

/-- The thickened torus with its two boundary tori marked: for some atlas over the half-space,
the product of the annulus `1/4 ≤ ‖x‖ ≤ 2` and the circle has two boundary tori, the outer one
parametrised so that `(u, v)` has the coordinates `(2 u, v)`, and the inner one so that `(u, v)`
has the coordinates `(u / 4, v)`. -/
theorem exists_boundaryTori_annulus_prod_circle :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3)
        (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle))
      (T : BoundaryTori (↥(closedBall (0 : ℂ) 2 \ ball (0 : ℂ) (1 / 4)) × Circle) 2),
      (∀ u v : Circle, ((T.torus 0 (u, v)).1 : ℂ) = 2 * u ∧ (T.torus 0 (u, v)).2 = v) ∧
      ∀ u v : Circle, ((T.torus 1 (u, v)).1 : ℂ) = 1 / 4 * u ∧ (T.torus 1 (u, v)).2 = v := by
  have h2 : (1 / 4 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2 := by norm_num
  have h4 : (1 / 4 : ℝ) ≤ 1 / 4 ∧ (1 / 4 : ℝ) ≤ 2 := by norm_num
  have hr2 : range (annulusTorus 2 h2) = {x | ‖(x.1 : ℂ)‖ = 2} := by
    rw [range_eq_of_coord (r := ((2 : ℝ) : ℂ)) (by norm_num) fun u v => ⟨rfl, rfl⟩]
    norm_num
  have hr4 : range (annulusTorus (1 / 4) h4) = {x | ‖(x.1 : ℂ)‖ = 1 / 4} := by
    rw [range_eq_of_coord (r := ((1 / 4 : ℝ) : ℂ)) (by norm_num) fun u v => ⟨rfl, rfl⟩]
    norm_num
  obtain ⟨cs, T, hT⟩ := exists_boundaryTori_of_isTopologicalManifold
    AnnulusFilling.isTopologicalManifold_annulus_prod_circle
    ![annulusTorus 2 h2, annulusTorus (1 / 4) h4]
    (Fin.forall_fin_two.2 ⟨isEmbedding_annulusTorus 2 h2, isEmbedding_annulusTorus (1 / 4) h4⟩)
    (by
      have hd : Disjoint (range (annulusTorus 2 h2)) (range (annulusTorus (1 / 4) h4)) := by
        rw [hr2, hr4, Set.disjoint_left]
        intro x hx hx'
        rw [mem_ofPred_eq] at hx hx'
        rw [hx] at hx'
        norm_num at hx'
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd
      · exact hd.symm
      · exact absurd rfl hij)
    (by
      rw [AnnulusFilling.boundary_annulus_prod_circle]
      ext x
      simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, hr2,
        hr4, mem_ofPred_eq])
  refine ⟨cs, T, fun u v => ?_, fun u v => ?_⟩
  · rw [hT]
    refine ⟨?_, rfl⟩
    show ((2 : ℝ) : ℂ) * (u : ℂ) = 2 * u
    norm_num
  · rw [hT]
    refine ⟨?_, rfl⟩
    show ((1 / 4 : ℝ) : ℂ) * (u : ℂ) = 1 / 4 * u
    norm_num

/-- For the solid torus `D² × S¹` with its boundary torus marked so that `(u, v)` has disc
coordinate `u` and circle coordinate `v`, the fillings along the curve with coefficients `(a, b)`
are the fillings along the curve `u ↦ (u ^ a, u ^ b)` of the torus `‖z‖ = 1`. -/
theorem isDehnFilling_solidTorus_curve_iff
    [ChartedSpace (EuclideanHalfSpace 3) (closedBall (0 : ℂ) 1 × Circle)]
    (T : BoundaryTori (closedBall (0 : ℂ) 1 × Circle) 1)
    (hT : ∀ u v : Circle, ((T.torus 0 (u, v)).1 : ℂ) = u ∧ (T.torus 0 (u, v)).2 = v) (a b : ℤ)
    {X : Type*} [TopologicalSpace X] :
    IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun i : Fin 1 => range (T.torus i))
        (fun i : Fin 1 => T.curve i a b) X ↔
      IsDehnFilling (closedBall (0 : ℂ) 1 × Circle) (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩,
          u ^ b)) X := by
  have hr : (fun i : Fin 1 => range (T.torus i)) = fun _ => {x | ‖(x.1 : ℂ)‖ = 1} := by
    funext i
    rw [Fin.fin_one_eq_zero i,
      range_eq_of_coord (r := 1) one_ne_zero fun u v => by simpa using hT u v, norm_one]
  have hc : (fun i : Fin 1 => T.curve i a b) = fun _ u =>
      (⟨((u ^ a : Circle) : ℂ), mem_closedBall_zero_iff.2 (u ^ a).norm_coe.le⟩, u ^ b) := by
    funext i u
    rw [Fin.fin_one_eq_zero i]
    exact Prod.ext (Subtype.ext (hT _ _).1) (hT _ _).2
  rw [hr, hc]

end Models

end Manifold3
