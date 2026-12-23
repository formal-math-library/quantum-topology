/-
Straight segments of truncation triangles as chains modulo boundaries on the surface.
-/
import Canon.Lemmas.SpineCalculus.Peripheral.Triangle
import Canon.Lemmas.ThreeDIndex.SideFlux
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Segments modulo boundaries

One-chains of a space are taken modulo the boundaries of two-chains of a subset `S`.  For the
truncation surface the straight segments of each triangle add up as vectors do, segments on glued
sides agree, and so the chain of a boundary among the fluxes is zero.

## Main definitions

* `SpineCalculus.boundariesIn`, `SpineCalculus.chainClass`: chains modulo boundaries in `S`.
* `SpineCalculus.segmentClass`: the class of a straight segment of a truncation triangle.
* `SpineCalculus.spoke`: the segment from the centre of a triangle to the midpoint of a side.

## Main results

* `SpineCalculus.chainClass_peripheralChain`: the chain of fluxes is their sum over the spokes.
* `SpineCalculus.chainClass_peripheralChain_of_mem`: a boundary among the fluxes gives zero.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra AlgebraicTopology
open CategoryTheory Simplicial Opposite Finset Equiv

universe u

namespace SpineCalculus

/-- The boundaries of the singular two-chains carried by `S`, among the one-chains of the
space. -/
def boundariesIn {X : Type u} [TopologicalSpace X] (S : Set X) :
    Submodule ℤ (singularChain X 1) :=
  (singularChainsIn X S 2).map (singularChainBoundary X 2)

/-- The class of a one-chain modulo the boundaries in `S`. -/
def chainClass {X : Type u} [TopologicalSpace X] (S : Set X) :
    singularChain X 1 →ₗ[ℤ] singularChain X 1 ⧸ boundariesIn S :=
  (boundariesIn S).mkQ

/-- Two chains have one class exactly when they differ by a boundary in `S`. -/
theorem chainClass_eq_iff {X : Type u} [TopologicalSpace X] {S : Set X}
    {c d : singularChain X 1} : chainClass S c = chainClass S d ↔
      ∃ z ∈ singularChainsIn X S 2, c - d = singularChainBoundary X 2 z := by
  rw [chainClass, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, boundariesIn,
    Submodule.mem_map]
  exact exists_congr fun z => and_congr_right fun _ => eq_comm

/-- The boundary of a singular two-simplex in `S` relates the classes of its faces. -/
theorem chainClass_faces {X : Type u} [TopologicalSpace X] {S : Set X}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) (h : ∀ z, SingularSimplex.toMap σ z ∈ S) :
    chainClass S (Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) 1) +
        chainClass S (Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ) 1) =
      chainClass S (Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ) 1) := by
  rw [← map_add, chainClass_eq_iff]
  refine ⟨Finsupp.single σ 1, single_mem_singularChainsIn_of_forall_mem σ h 1, ?_⟩
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two.neg_one_pow,
    one_smul, neg_smul]
  abel

/-- The affine map of a simplex into a truncation triangle with given vertices. -/
def affineIn {a : Fin 4} {n : ℕ} (p : Fin (n + 1) → trianglePoints a) :
    C(stdSimplex ℝ (Fin (n + 1)), trianglePoints a) where
  toFun s := ⟨SingularSimplex.affine (fun i => (p i).1) s,
    (convex_trianglePoints a).sum_mem (fun i _ => s.2.1 i) s.2.2 fun i _ => (p i).2⟩
  continuous_toFun := (SingularSimplex.affine _).continuous.subtype_mk _

variable {M : Type u} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The map of one truncation triangle into the space. -/
def triangleMap (t : T.Tet) (a : Fin 4) : C(trianglePoints a, M) :=
  (surfaceMap T).comp ⟨fun x => ⟨(t, a), x⟩,
    continuous_sigmaMk (σ := fun z : T.Tet × Fin 4 => trianglePoints z.2) (i := (t, a))⟩

/-- An affine singular simplex of a truncation triangle. -/
def triangleSimplex (t : T.Tet) (a : Fin 4) {n : ℕ} (p : Fin (n + 1) → trianglePoints a) :
    (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ :=
  SingularSimplex.ofMap ((triangleMap T t a).comp (affineIn p))

/-- The class of the straight segment between two points of a truncation triangle. -/
def segmentClass (t : T.Tet) (a : Fin 4) (x y : trianglePoints a) :
    singularChain M 1 ⧸ boundariesIn T.truncationSurface :=
  chainClass T.truncationSurface (Finsupp.single (triangleSimplex T t a ![x, y]) 1)

/-- The centre of the truncation triangle at `a`. -/
def centreDot (a : Fin 4) : trianglePoints a :=
  ⟨fun d => if d = a then 2 / 3 else 1 / 9, ⟨⟨fun d => by dsimp only; split_ifs <;> norm_num, by
    fin_cases a <;> simp [Fin.sum_univ_four] <;> norm_num⟩, by simp⟩⟩

/-- The midpoint of the side opposite to `b` of the triangle at `a`; the centre for `b = a`. -/
def midDot (a b : Fin 4) : trianglePoints a :=
  ⟨fun d => if d = a then 2 / 3 else if b = a then 1 / 9 else if d = b then 0 else 1 / 6,
    ⟨⟨fun d => by dsimp only; split_ifs <;> norm_num, by
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> norm_num⟩, by simp⟩⟩

/-- The corner at `c` of the triangle at `a`; the centre for `c = a`. -/
def cornerDot (a c : Fin 4) : trianglePoints a :=
  ⟨fun d => if d = a then 2 / 3 else if c = a then 1 / 9 else if d = c then 1 / 3 else 0,
    ⟨⟨fun d => by dsimp only; split_ifs <;> norm_num, by
      fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four] <;> norm_num⟩, by simp⟩⟩

/-- The segment from the centre of the triangle at `a` to the midpoint of its side opposite to
`b`, modulo boundaries. -/
def spoke (t : T.Tet) (a b : Fin 4) : singularChain M 1 ⧸ boundariesIn T.truncationSurface :=
  segmentClass T t a (centreDot a) (midDot a b)

variable {T}

/-- The image of a point of an affine simplex is in the surface. -/
theorem toMap_triangleSimplex_mem (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4) {n : ℕ}
    (p : Fin (n + 1) → trianglePoints a) (z : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.toMap (triangleSimplex T t a p) z ∈ T.truncationSurface := by
  rw [triangleSimplex, SingularSimplex.toMap_ofMap]
  exact surfaceMap_mem _ (hI _ _)

/-- A face of an affine simplex is the affine simplex of the remaining vertices. -/
theorem δ_triangleSimplex (t : T.Tet) (a : Fin 4) {n : ℕ} (p : Fin (n + 2) → trianglePoints a)
    (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of M)).δ i (triangleSimplex T t a p) =
      triangleSimplex T t a (p ∘ i.succAbove) := by
  rw [triangleSimplex, SingularSimplex.δ_ofMap, triangleSimplex]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun z => ?_)
  exact congrArg (triangleMap T t a)
    (Subtype.ext (SingularSimplex.affine_map (fun k => (p k).1) i.succAbove z))

/-- **Segments of one triangle add up.** -/
theorem segmentClass_add (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4)
    (x y z : trianglePoints a) :
    segmentClass T t a x y + segmentClass T t a y z = segmentClass T t a x z := by
  have h := chainClass_faces (triangleSimplex T t a ![x, y, z])
    (toMap_triangleSimplex_mem hI t a _)
  simp only [δ_triangleSimplex] at h
  rw [show ![x, y, z] ∘ (0 : Fin 3).succAbove = ![y, z] by funext i; fin_cases i <;> rfl,
    show ![x, y, z] ∘ (1 : Fin 3).succAbove = ![x, z] by funext i; fin_cases i <;> rfl,
    show ![x, y, z] ∘ (2 : Fin 3).succAbove = ![x, y] by funext i; fin_cases i <;> rfl] at h
  exact (add_comm _ _).trans h

/-- A constant segment has class zero. -/
theorem segmentClass_self (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4)
    (x : trianglePoints a) : segmentClass T t a x x = 0 :=
  left_eq_add.1 (segmentClass_add hI t a x x x).symm

/-- A spoke of the apex is zero. -/
theorem spoke_self (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4) : spoke T t a a = 0 := by
  rw [spoke, show midDot a a = centreDot a from
    Subtype.ext (funext fun d => by simp [midDot, centreDot]), segmentClass_self hI]

/-- Glued points of neighbouring triangles, read across any side. -/
theorem surfaceMap_gluing (t : T.Tet) (b a : Fin 4) (x : trianglePoints a)
    (y : trianglePoints (T.gluingPerm t b a)) (h0 : x.1 b = 0)
    (hy : y.1 = x.1 ∘ (T.gluingPerm t b).symm) :
    surfaceMap T ⟨(t, a), x⟩ =
      surfaceMap T ⟨((T.neighbourSide t b).1, T.gluingPerm t b a), y⟩ := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · have key : ∀ (n : T.Tet) (g : Perm (Fin 4)) (z : trianglePoints (g a)),
        n = (T.side (f, true)).1 → g = T.perm f → z.1 = x.1 ∘ g.symm →
          surfaceMap T ⟨((T.side (f, false)).1, a), x⟩ = surfaceMap T ⟨(n, g a), z⟩ := by
      rintro n g z rfl rfl hz
      exact surfaceMap_glue f a x z h0 hz
    exact key _ _ y (by rw [neighbourSide_side_false]) (T.gluingPerm_side_false f) hy
  · have key : ∀ (n : T.Tet) (c : Fin 4) (z : trianglePoints c) (a' : Fin 4)
        (w : trianglePoints a'), n = (T.side (f, false)).1 → T.perm f c = a' → w.1 = x.1 →
          z.1 = x.1 ∘ T.perm f →
            surfaceMap T ⟨(n, c), z⟩ = surfaceMap T ⟨((T.side (f, true)).1, a'), w⟩ := by
      rintro n c z _ w rfl rfl hw hz
      refine surfaceMap_glue f c z w ?_ ?_
      · rw [hz, Function.comp_apply, T.perm_apex]
        exact h0
      · rw [hz, hw, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    refine (key _ _ y a x (by rw [neighbourSide_side_true]) ?_ rfl ?_).symm
    · rw [T.gluingPerm_side_true, Equiv.apply_symm_apply]
    · rw [hy, T.gluingPerm_side_true, Equiv.symm_symm]

/-- The class of a segment on a side is that of the glued segment. -/
theorem segmentClass_gluing (t : T.Tet) (b a : Fin 4) (x y : trianglePoints a)
    (x' y' : trianglePoints (T.gluingPerm t b a)) (hx0 : x.1 b = 0) (hy0 : y.1 b = 0)
    (hx : x'.1 = x.1 ∘ (T.gluingPerm t b).symm) (hy : y'.1 = y.1 ∘ (T.gluingPerm t b).symm) :
    segmentClass T t a x y =
      segmentClass T (T.neighbourSide t b).1 (T.gluingPerm t b a) x' y' := by
  refine congrArg (fun σ => chainClass _ (Finsupp.single σ 1)) ?_
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun z => ?_)
  refine surfaceMap_gluing t b a (affineIn ![x, y] z) (affineIn ![x', y'] z) ?_ ?_
  · show SingularSimplex.affine (fun i => (![x, y] i).1) z b = 0
    simp [SingularSimplex.affine_apply, Fin.sum_univ_two, hx0, hy0]
  · funext d
    show SingularSimplex.affine (fun i => (![x', y'] i).1) z d =
      SingularSimplex.affine (fun i => (![x, y] i).1) z ((T.gluingPerm t b).symm d)
    simp [SingularSimplex.affine_apply, Fin.sum_univ_two, hx, hy]

/-- A gluing carries midpoints to midpoints. -/
theorem midDot_map (g : Perm (Fin 4)) (a b : Fin 4) :
    (midDot (g a) (g b)).1 = (midDot a b).1 ∘ g.symm := funext fun d => by
  obtain ⟨d, rfl⟩ := g.surjective d
  simp [midDot]

/-- A gluing carries corners to corners. -/
theorem cornerDot_map (g : Perm (Fin 4)) (a c : Fin 4) :
    (cornerDot (g a) (g c)).1 = (cornerDot a c).1 ∘ g.symm := funext fun d => by
  obtain ⟨d, rfl⟩ := g.surjective d
  simp [cornerDot]

/-- The coordinate of a midpoint at the vertex of its side is zero. -/
theorem midDot_apply_apex {a b : Fin 4} (h : b ≠ a) : (midDot a b).1 b = 0 := by simp [midDot, h]

/-- The coordinate of a corner at another vertex is zero. -/
theorem cornerDot_apply_other {a c b : Fin 4} (hc : c ≠ a) (hba : b ≠ a) (hbc : b ≠ c) :
    (cornerDot a c).1 b = 0 := by simp [cornerDot, hc, hba, hbc]

/-- The half of the side opposite to `b` that ends at the corner `c`, modulo boundaries. -/
def halfSide (T : GluedTetrahedra M) (t : T.Tet) (a b c : Fin 4) :
    singularChain M 1 ⧸ boundariesIn T.truncationSurface :=
  segmentClass T t a (midDot a b) (cornerDot a c)

/-- The two readings of half a glued side agree. -/
theorem halfSide_gluing (t : T.Tet) {a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    halfSide T t a b c = halfSide T (T.neighbourSide t b).1 (T.gluingPerm t b a)
      (T.gluingPerm t b b) (T.gluingPerm t b c) :=
  segmentClass_gluing t b a _ _ _ _ (midDot_apply_apex hab.symm)
    (cornerDot_apply_other hac.symm hab.symm hbc) (midDot_map _ a b) (cornerDot_map _ a c)

/-- The segment from the centre of a triangle to its corner at `c`, modulo boundaries. -/
def toCorner (T : GluedTetrahedra M) (t : T.Tet) (a c : Fin 4) :
    singularChain M 1 ⧸ boundariesIn T.truncationSurface :=
  segmentClass T t a (centreDot a) (cornerDot a c)

/-- A spoke is the segment to a corner less half of the side. -/
theorem spoke_eq (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a b c : Fin 4) :
    spoke T t a b = toCorner T t a c - halfSide T t a b c :=
  eq_sub_of_add_eq (segmentClass_add hI t a _ _ _)

/-- **The chain of fluxes** is their sum over the spokes. -/
theorem chainClass_peripheralChain (hI : ∀ t a, T.ideal t a) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    chainClass T.truncationSurface (T.peripheralChain (ContinuousMap.id M) φ) =
      ∑ t, ∑ a, ∑ b, φ t a b • spoke T t a b := by
  rw [peripheralChain, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · subst hab
    rw [map_zero, spoke_self hI, smul_zero]
  · rw [spoke, segmentClass, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    refine congrArg (fun σ => chainClass _ (Finsupp.single σ (φ t a b))) ?_
    refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun z => ?_)
    refine congrArg T.homeo (congrArg (fun p => Quot.mk _ (Sigma.mk t p)) (Subtype.ext ?_))
    funext d
    show centreToSide a b (stdSimplexHomeomorphUnitInterval z) d =
      SingularSimplex.affine (fun i => (![centreDot a, midDot a b] i).1) z d
    have hz : z 0 + z 1 = 1 := stdSimplex.add_eq_one z
    have hs : (stdSimplexHomeomorphUnitInterval z : ℝ) = z 1 := rfl
    rw [SingularSimplex.affine_apply, Fin.sum_univ_two]
    simp only [centreToSide, hs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, centreDot, midDot]
    have hz0 : z 0 = 1 - z 1 := by linarith
    split_ifs <;> simp_all <;> ring

/-- The pair of a tetrahedron and an ordering of its vertices, read across the side opposite to
the second vertex. -/
def acrossSide (T : GluedTetrahedra M) (x : T.Tet × Perm (Fin 4)) : T.Tet × Perm (Fin 4) :=
  ((T.neighbourSide x.1 (x.2 1)).1, T.gluingPerm x.1 (x.2 1) * x.2)

/-- Reading across a side twice gives back the ordering. -/
theorem acrossSide_acrossSide (x : T.Tet × Perm (Fin 4)) :
    acrossSide T (acrossSide T x) = x := by
  obtain ⟨t, π⟩ := x
  simp only [acrossSide, Perm.mul_apply, gluingPerm_apply_self, neighbourSide_neighbourSide,
    gluingPerm_neighbourSide]
  rw [← mul_assoc, ← Perm.inv_def, inv_mul_cancel, one_mul]

/-- **The chain of a boundary among the fluxes is a boundary on the surface.** -/
theorem chainClass_peripheralChain_of_mem (h : T.IsOrientedIdeal)
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralBoundaries) :
    chainClass T.truncationSurface (T.peripheralChain (ContinuousMap.id M) φ) = 0 := by
  classical
  obtain ⟨u, rfl⟩ := hφ
  rw [chainClass_peripheralChain h.1]
  set w := T.vertexWeight u
  let Q : T.Tet × Perm (Fin 4) → singularChain M 1 ⧸ boundariesIn T.truncationSurface := fun x =>
    ((Perm.sign x.2 : ℤ) * w x.1 (x.2 0) (x.2 2)) • toCorner T x.1 (x.2 0) (x.2 2)
  let H : T.Tet × Perm (Fin 4) → singularChain M 1 ⧸ boundariesIn T.truncationSurface := fun x =>
    ((Perm.sign x.2 : ℤ) * w x.1 (x.2 0) (x.2 2)) • halfSide T x.1 (x.2 0) (x.2 1) (x.2 2)
  have hexp : ∀ t, ∑ a, ∑ b, T.sideFlux w t a b • spoke T t a b =
      ∑ π : Perm (Fin 4), (Q (t, π) - H (t, π)) := by
    intro t
    have hside : ∀ a b, T.sideFlux w t a b • spoke T t a b =
        ∑ π : Perm (Fin 4) with π 0 = a ∧ π 1 = b, (Q (t, π) - H (t, π)) := by
      intro a b
      rw [sideFlux, sum_smul, ← filter_filter]
      rw [← sum_filter_add_sum_filter_not ({π | π 0 = a ∧ π 1 = b} : Finset (Perm (Fin 4)))
        (fun π => Perm.sign π = 1)]
      have hodd : ∑ π ∈ ({π | π 0 = a ∧ π 1 = b} : Finset (Perm (Fin 4))) with
          ¬ Perm.sign π = 1, (Q (t, π) - H (t, π)) =
          ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b,
            (Q (t, π * swap 2 3) - H (t, π * swap 2 3)) := by
        refine sum_equiv (Equiv.mulRight (swap (2 : Fin 4) 3)) (fun π => ?_) fun π _ => ?_
        · simp only [mem_filter, mem_univ, true_and, coe_mulRight, Perm.mul_apply, Perm.sign_mul,
            Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide),
            show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide]
          rcases Int.units_eq_one_or (Perm.sign π) with e | e <;> simp [e]
        · simp [coe_mulRight, mul_assoc, Equiv.swap_mul_self]
      rw [hodd, show (({π | π 0 = a ∧ π 1 = b} : Finset (Perm (Fin 4))).filter
          fun π => Perm.sign π = 1) = ({π | Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b} : Finset _) by
        rw [filter_filter]; exact filter_congr fun π _ => by tauto, ← sum_add_distrib]
      rw [filter_filter]
      refine sum_congr (filter_congr fun π _ => by tauto) fun π hπ => ?_
      simp only [mem_filter, mem_univ, true_and] at hπ
      obtain ⟨hs, rfl, rfl⟩ := hπ
      simp only [Q, H, Perm.mul_apply, Perm.sign_mul, hs,
        Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide),
        show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide,
        show swap (2 : Fin 4) 3 2 = 3 by decide]
      rw [sub_smul, ← smul_sub, ← smul_sub, ← spoke_eq h.1, ← spoke_eq h.1]
      simp [sub_eq_add_neg, neg_smul]
    simp only [hside]
    rw [← sum_fiberwise univ (fun π : Perm (Fin 4) => π 0)]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_fiberwise _ (fun π : Perm (Fin 4) => π 1)]
    refine sum_congr rfl fun b _ => ?_
    rw [filter_filter]
  refine (sum_congr rfl fun t _ => hexp t).trans ?_
  rw [← Fintype.sum_prod_type' (fun t π => Q (t, π) - H (t, π)), sum_sub_distrib]
  rw [sum_involution (fun x _ => (x.1, x.2 * swap 1 3)), sum_involution (fun x _ => acrossSide T x),
    sub_zero]
  · rintro ⟨t, π⟩ -
    have hw : w (T.neighbourSide t (π 1)).1 (T.gluingPerm t (π 1) (π 0))
        (T.gluingPerm t (π 1) (π 2)) = w t (π 0) (π 2) := by
      have hac : π 0 ≠ π 2 := π.injective.ne (by decide)
      simp only [w]
      rw [vertexWeight_of_ne _ _ hac, vertexWeight_of_ne _ _ ((Equiv.injective _).ne hac),
        ← vertexAt_gluingPerm t (π 1) (π 0) (π 2) (π.injective.ne (by decide))
          (π.injective.ne (by decide)) hac]
    simp only [H, acrossSide, Perm.mul_apply, Perm.sign_mul, h.sign_gluingPerm, hw,
      ← halfSide_gluing t (π.injective.ne (show (0 : Fin 4) ≠ 1 by decide))
        (π.injective.ne (show (0 : Fin 4) ≠ 2 by decide))
        (π.injective.ne (show (1 : Fin 4) ≠ 2 by decide))]
    simp [neg_smul]
  · rintro ⟨t, π⟩ - - e
    have := congrArg (fun x => Perm.sign x.2) e
    simp [acrossSide, Perm.sign_mul, h.sign_gluingPerm] at this
  · exact fun x _ => mem_univ _
  · exact fun x _ => acrossSide_acrossSide x
  · rintro ⟨t, π⟩ -
    simp only [Q, Perm.mul_apply, Perm.sign_mul,
      Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide),
      show swap (1 : Fin 4) 3 0 = 0 by decide, show swap (1 : Fin 4) 3 2 = 2 by decide]
    simp [neg_smul]
  · rintro ⟨t, π⟩ - - e
    have := congrArg (fun x => Perm.sign x.2) e
    simp [Perm.sign_mul, Perm.sign_swap (show (1 : Fin 4) ≠ 3 by decide)] at this
  · exact fun x _ => mem_univ _
  · exact fun x _ => Prod.ext rfl (by simp [mul_assoc, Equiv.swap_mul_self])

end SpineCalculus

end
