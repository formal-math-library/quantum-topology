/-
Fluxes with no net flux through any face bound in the triangulated space.
-/
import Canon.AlgebraicTopology.SingularChain
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.ThreeDIndex.CuspTriangulation

/-!
# Fluxes that bound in the triangulated space

A cycle of fluxes on the truncation triangles gives the chain of the straight segments from the
centres of the triangles to the midpoints of their sides. If the fluxes through each face of each
tetrahedron, summed over the three triangles that meet it, vanish, then this chain bounds in the
whole space: push every segment to the barycentre of its tetrahedron and the barycentre of its
face.

## Main results

* `TuraevViro.GluedTetrahedra.FluxBounding.exists_boundary_eq`: the two-chain.
-/

noncomputable section

open CategoryTheory Simplicial Opposite Finset AlgebraicTopology

namespace TuraevViro.GluedTetrahedra.FluxBounding

/-- The centre of the triangle at `a`. -/
def centreAt (a c : Fin 4) : ℝ := if c = a then 2 / 3 else 1 / 9

/-- The midpoint of the side opposite to `b` of the triangle at `a`; the centre for `b = a`. -/
def midAt (a b c : Fin 4) : ℝ :=
  if c = a then 2 / 3 else if b = a then 1 / 9 else if c = b then 0 else 1 / 6

/-- The barycentre of the face opposite to `b`. -/
def faceAt (b c : Fin 4) : ℝ := if c = b then 0 else 1 / 3

theorem centreAt_mem (I : Fin 4 → Prop) (a : Fin 4) : centreAt a ∈ truncatedTetrahedron I := by
  refine ⟨⟨fun c => ?_, ?_⟩, fun c _ => ?_⟩
  · unfold centreAt; split_ifs <;> norm_num
  · fin_cases a <;> simp [centreAt, Fin.sum_univ_four] <;> norm_num
  · unfold centreAt; split_ifs <;> norm_num

theorem midAt_mem (I : Fin 4 → Prop) (a b : Fin 4) : midAt a b ∈ truncatedTetrahedron I := by
  refine ⟨⟨fun c => ?_, ?_⟩, fun c _ => ?_⟩
  · unfold midAt; split_ifs <;> norm_num
  · fin_cases a <;> fin_cases b <;> simp [midAt, Fin.sum_univ_four] <;> norm_num
  · unfold midAt; split_ifs <;> norm_num

theorem faceAt_mem (I : Fin 4 → Prop) (b : Fin 4) : faceAt b ∈ truncatedTetrahedron I := by
  refine ⟨⟨fun c => ?_, ?_⟩, fun c _ => ?_⟩
  · unfold faceAt; split_ifs <;> norm_num
  · fin_cases b <;> simp [faceAt, Fin.sum_univ_four] <;> norm_num
  · unfold faceAt; split_ifs <;> norm_num

theorem quarter_mem (I : Fin 4 → Prop) :
    (fun _ => 1 / 4 : Fin 4 → ℝ) ∈ truncatedTetrahedron I :=
  ⟨⟨fun _ => by norm_num, by simp⟩, fun _ _ => by norm_num⟩

universe u

variable {M : Type u} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The affine simplex of the tetrahedron `t` with given vertices, in the triangulated space. -/
def tetSimplex (t : T.Tet) {n : ℕ} (p : Fin (n + 1) → truncatedTetrahedron (T.ideal t)) :
    (TopCat.toSSet.obj (TopCat.of M)) _⦋n⦌ :=
  SingularSimplex.ofMap
    { toFun := fun s => T.homeo (Quot.mk _ ⟨t, ⟨SingularSimplex.affine (fun i => (p i).1) s,
        (EdgeLoops.convex_truncatedTetrahedron _).sum_mem (fun i _ => s.2.1 i) s.2.2
          fun i _ => (p i).2⟩⟩)
      continuous_toFun := T.homeo.continuous.comp (continuous_quot_mk.comp
        (continuous_sigmaMk.comp ((SingularSimplex.affine _).continuous.subtype_mk _))) }

/-- A face of an affine simplex is the affine simplex of the remaining vertices. -/
theorem δ_tetSimplex (t : T.Tet) {n : ℕ} (p : Fin (n + 2) → truncatedTetrahedron (T.ideal t))
    (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of M)).δ i (tetSimplex T t p) =
      tetSimplex T t (p ∘ i.succAbove) := by
  rw [tetSimplex, SingularSimplex.δ_ofMap, tetSimplex]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun z => ?_)
  exact congrArg (fun y => T.homeo (Quot.mk _ ⟨t, y⟩))
    (Subtype.ext (SingularSimplex.affine_map (fun k => (p k).1) i.succAbove z))

/-- The segment from the centre of the triangle at `a` to the midpoint of its side opposite to
`b`. -/
def spokeSimplex (t : T.Tet) (a b : Fin 4) : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌ :=
  tetSimplex T t ![⟨centreAt a, centreAt_mem _ a⟩, ⟨midAt a b, midAt_mem _ a b⟩]

/-- The coordinates along the segment from a centre to the midpoint of a side. -/
theorem affine_spoke_apply (a b : Fin 4) (hab : a ≠ b) (z : stdSimplex ℝ (Fin 2)) (c : Fin 4) :
    SingularSimplex.affine (n := 1) ![centreAt a, midAt a b] z c =
      if c = a then 2 / 3 else if c = b then (1 - z.1 1) / 9 else (2 + z.1 1) / 18 := by
  have h := z.2.2
  rw [Fin.sum_univ_two] at h
  rw [SingularSimplex.affine_apply, Finset.sum_apply]
  simp only [Nat.reduceAdd]
  rw [Fin.sum_univ_two]
  simp only [Pi.smul_apply, smul_eq_mul, centreAt, midAt, Matrix.cons_val_zero,
    Matrix.cons_val_one, if_neg hab.symm]
  rw [show (z 0 : ℝ) = 1 - z.1 1 from eq_sub_of_add_eq h, show (z 1 : ℝ) = z.1 1 from rfl]
  split_ifs <;> ring

/-- The straight segment between two points of a tetrahedron, as a chain. -/
def segChain (t : T.Tet) (x y : truncatedTetrahedron (T.ideal t)) : singularChain M 1 :=
  Finsupp.single (tetSimplex T t ![x, y]) 1

variable {T}

/-- The boundary of an affine triangle. -/
theorem boundary_triangle (t : T.Tet) (x y z : truncatedTetrahedron (T.ideal t)) :
    singularChainBoundary M 2 (Finsupp.single (tetSimplex T t ![x, y, z]) 1) =
      segChain T t y z - segChain T t x z + segChain T t x y := by
  refine (singularChainBoundary_single_succ 1 _ 1).trans ?_
  rw [Fin.sum_univ_three]
  have e : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of M)).δ i (tetSimplex T t ![x, y, z]) =
      tetSimplex T t (![x, y, z] ∘ i.succAbove) := δ_tetSimplex T t _
  rw [e, e, e,
    show ![x, y, z] ∘ (0 : Fin 3).succAbove = ![y, z] by funext i; fin_cases i <;> rfl,
    show ![x, y, z] ∘ (1 : Fin 3).succAbove = ![x, z] by funext i; fin_cases i <;> rfl,
    show ![x, y, z] ∘ (2 : Fin 3).succAbove = ![x, y] by funext i; fin_cases i <;> rfl]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two.neg_one_pow,
    one_smul, neg_smul, segChain]
  abel

/-- The segments from the barycentres of two glued faces to the midpoints of glued sides agree. -/
theorem segChain_glue (f : T.Face) (a : Fin 4) (ha : a ≠ (T.side (f, false)).2) :
    segChain T (T.side (f, false)).1 ⟨faceAt (T.side (f, false)).2, faceAt_mem _ _⟩
        ⟨midAt a (T.side (f, false)).2, midAt_mem _ _ _⟩ =
      segChain T (T.side (f, true)).1 ⟨faceAt (T.side (f, true)).2, faceAt_mem _ _⟩
        ⟨midAt (T.perm f a) (T.side (f, true)).2, midAt_mem _ _ _⟩ := by
  refine congrArg (fun s => Finsupp.single s (1 : ℤ)) ?_
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun z => ?_)
  let J := T.ideal (T.side (f, false)).1
  let J' := T.ideal (T.side (f, true)).1
  refine congrArg T.homeo (Quot.sound ⟨f, rfl, ?_, rfl, ?_⟩)
  · show SingularSimplex.affine (fun i => (![(⟨faceAt (T.side (f, false)).2, faceAt_mem J _⟩ :
        truncatedTetrahedron J), ⟨midAt a (T.side (f, false)).2, midAt_mem J _ _⟩] i).1) z
      (T.side (f, false)).2 = 0
    simp [SingularSimplex.affine_apply, Fin.sum_univ_two, faceAt, midAt, ha.symm]
  · funext c
    obtain ⟨d, rfl⟩ := (T.perm f).surjective c
    show SingularSimplex.affine (fun i => (![(⟨faceAt (T.side (f, true)).2, faceAt_mem J' _⟩ :
        truncatedTetrahedron J'), ⟨midAt (T.perm f a) (T.side (f, true)).2,
          midAt_mem J' _ _⟩] i).1) z (T.perm f d) =
      SingularSimplex.affine (fun i => (![(⟨faceAt (T.side (f, false)).2, faceAt_mem J _⟩ :
        truncatedTetrahedron J), ⟨midAt a (T.side (f, false)).2, midAt_mem J _ _⟩] i).1) z
      ((T.perm f).symm (T.perm f d))
    rw [← T.perm_apex f]
    simp [SingularSimplex.affine_apply, Fin.sum_univ_two, faceAt, midAt,
      (T.perm f).injective.eq_iff]

/-- **Fluxes with no net flux through any face bound** in the triangulated space. -/
theorem exists_boundary_eq {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (hcol : ∀ t b, ∑ a, φ t a b = 0) :
    ∃ z, singularChainBoundary M 2 z =
      ∑ t, ∑ a, ∑ b, φ t a b • Finsupp.single (spokeSimplex T t a b) (1 : ℤ) := by
  obtain ⟨hdiag, hrow, hglue, -⟩ := hφ
  let C : ∀ t : T.Tet, Fin 4 → truncatedTetrahedron (T.ideal t) := fun _ a =>
    ⟨centreAt a, centreAt_mem _ a⟩
  let B : ∀ t : T.Tet, truncatedTetrahedron (T.ideal t) := fun _ => ⟨_, quarter_mem _⟩
  let F : ∀ t : T.Tet, Fin 4 → truncatedTetrahedron (T.ideal t) := fun _ b =>
    ⟨faceAt b, faceAt_mem _ b⟩
  let m : ∀ t : T.Tet, Fin 4 → Fin 4 → truncatedTetrahedron (T.ideal t) := fun _ a b =>
    ⟨midAt a b, midAt_mem _ a b⟩
  refine ⟨-∑ t, ∑ a, ∑ b, φ t a b •
    (Finsupp.single (tetSimplex T t ![C t a, B t, m t a b]) (1 : ℤ) +
      Finsupp.single (tetSimplex T t ![B t, F t b, m t a b]) 1), ?_⟩
  simp only [map_neg, map_sum, map_smul, map_add, boundary_triangle]
  have h1 : ∑ t, ∑ a, ∑ b, φ t a b • segChain T t (C t a) (B t) = 0 :=
    sum_eq_zero fun t _ => sum_eq_zero fun a _ => by rw [← sum_smul, hrow, zero_smul]
  have h2 : ∑ t, ∑ a, ∑ b, φ t a b • segChain T t (B t) (F t b) = 0 :=
    sum_eq_zero fun t _ => by
      rw [sum_comm]
      exact sum_eq_zero fun b _ => by rw [← sum_smul, hcol, zero_smul]
  have h3 : ∑ t, ∑ a, ∑ b, φ t a b • segChain T t (F t b) (m t a b) = 0 := by
    rw [sum_congr rfl fun t _ => sum_comm,
      ← Fintype.sum_prod_type' (f := fun t b => ∑ a, φ t a b • segChain T t (F t b) (m t a b)),
      ← T.side.sum_comp, Fintype.sum_prod_type]
    refine sum_eq_zero fun f _ => ?_
    rw [Fintype.sum_bool, ← Equiv.sum_comp (T.perm f), ← sum_add_distrib]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : a = (T.side (f, false)).2
    · rw [ha, T.perm_apex, hdiag, hdiag, zero_smul, zero_smul, add_zero]
    show φ _ _ _ • segChain T _ _ _ + φ _ _ _ • segChain T _ _ _ = 0
    rw [segChain_glue f a ha, hglue f a ha, neg_smul, neg_add_cancel]
  calc -∑ t, ∑ a, ∑ b, φ t a b • (segChain T t (B t) (m t a b) - segChain T t (C t a) (m t a b) +
          segChain T t (C t a) (B t) +
          (segChain T t (F t b) (m t a b) - segChain T t (B t) (m t a b) +
            segChain T t (B t) (F t b))) =
      ∑ t, ∑ a, ∑ b, φ t a b • segChain T t (C t a) (m t a b) -
        (∑ t, ∑ a, ∑ b, φ t a b • segChain T t (C t a) (B t)) -
        (∑ t, ∑ a, ∑ b, φ t a b • segChain T t (F t b) (m t a b)) -
        ∑ t, ∑ a, ∑ b, φ t a b • segChain T t (B t) (F t b) := by
        simp only [← sum_sub_distrib, ← sum_neg_distrib]
        refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        module
    _ = _ := by rw [h1, h2, h3, sub_zero, sub_zero, sub_zero]; rfl

end TuraevViro.GluedTetrahedra.FluxBounding

end
