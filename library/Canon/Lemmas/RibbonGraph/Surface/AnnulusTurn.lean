/-
A ribbon round the hole of an annulus in the plane is no multiple of the identity.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscUnion.JuxtaposeFunctor
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.Soundness
import Canon.Lemmas.RibbonGraph.Surface.PlaneTurn
import Canon.Lemmas.RibbonGraph.Surface.Traced
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedPivotal

/-!
# The ribbon round the hole of an annulus

In the skein category of an annulus in the plane, take the ribbon that rises from a point and runs
once round the hole. Its colour is a simple object of the pointed category of a bicharacter.
Over the plane this ribbon is a multiple of the identity, by the twist of its colour. Over the
annulus it is no multiple of the identity as soon as its colour has a non-trivial double braiding
with some object: a second ribbon may stand in the hole, and the first ribbon winds about it.

So the skein category of the annulus sees the hole. With the electric charge of the toric code as
colour, the ribbon is the identity over the plane, so the inclusion of the annulus in the plane
does not induce a faithful functor.

## Main statements

* `RibbonGraphB.SkeinCat.homMk_planeTurn_ne_smul_id`: the ribbon round the hole is no multiple of
  the identity.
* `RibbonGraphB.SkeinCat.exists_homMk_ne_smul_id_annulus`: the same for the toric code, where the
  ribbon is the identity over the plane.
* `RibbonGraphB.SkeinCat.not_faithful_inclusion_annulus`: the functor of the inclusion of the
  annulus in the plane is not faithful.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace TensorCat
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

section Traced

variable {C : Type u} [Category.{v} C] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ℝ × ℝ) M]

/-- The strands traced by an isotopy are the vertical ribbons with each level moved to its time. -/
theorem traced.figure_eq_mapSpace {U : Opens M} {σ : ℝ → M → M}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ × M => σ z.1 z.2))
    (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    traced.figure σ X = X.cylinder.mapSpace (levelMap σ traced.time id) := by
  have hΘ := contMDiff_levelMap hσ traced.contDiff_time contDiff_id
  have hv : ∀ p s, spaceMapCLM (levelMap σ traced.time id) (p, s) (0, 0, 1) =
      spaceDeriv (traced.strand σ p) s 1 := fun p s => by
    have h := spaceDeriv_comp_space (x := s) (g := fun s : ℝ => (p, s))
      (hΘ.mdifferentiableAt (by simp)) (mdifferentiableAt_const.prodMk mdifferentiableAt_id) 1
    have h1 : spaceDeriv (fun s : ℝ => (p, s)) s 1 = (0, 0, 1) := by
      unfold spaceDeriv
      rw [mfderiv_const]
      exact Prod.ext rfl (Prod.ext rfl (by simp))
    rw [h1] at h
    exact h.symm
  have hf : ∀ (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) s y w,
      spaceMapCLM (levelMap σ traced.time id) (ξ.proj, s)
        (y * (ξ.snd : ℝ × ℝ).1, y * (ξ.snd : ℝ × ℝ).2, w) =
      y • traced.framing σ ξ s + w • spaceDeriv (traced.strand σ ξ.proj) s 1 := fun ξ s y w => by
    have h := spaceMapCLM_levelMap_horizontal hσ traced.contDiff_time contDiff_id (ξ.proj, s)
      (ξ.snd : ℝ × ℝ).1 (ξ.snd : ℝ × ℝ).2
    rw [← hv, show traced.framing σ ξ s = _ from h.symm, ← map_smul, ← map_smul, ← map_add]
    simp
  refine Prod.ext ?_ (image_empty _).symm
  ext z
  simp only [traced.figure, SurfaceFigure.mapSpace, SurfaceBoundary.cylinder, mem_image,
    mem_ofPred_eq, ← spaceMapCLM_apply]
  have hx : ∀ p s c, spaceMapCLM (levelMap σ traced.time id) (p, s) (0, 0, c) =
      c • spaceDeriv (traced.strand σ p) s 1 := fun p s c => by
    rw [← hv, ← map_smul]
    simp
  constructor
  · rintro ⟨a, ha, s, hs, x, hx', y, hy, w, rfl⟩
    exact ⟨_, ⟨a, ha, s, hs, x, hx', y, hy, w, rfl⟩, by simp only [hx, hf]; rfl⟩
  · rintro ⟨_, ⟨a, ha, s, hs, x, hx', y, hy, w, rfl⟩, rfl⟩
    exact ⟨a, ha, s, hs, x, hx', y, hy, w, by simp only [hx, hf]; rfl⟩

end Traced

section Scalars

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U V W : Opens M}

/-- A diagram that is a multiple of the identity is the same multiple over a larger surface. -/
theorem homMk_inclusion_eq_smul_id (h : V ≤ U) {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {T : SurfaceDiagram V X X} {a : k} (hT : homMk k θ T = a • 𝟙 _) :
    homMk k θ (T.inclusion h) = a • 𝟙 _ := by
  rw [← inclusion_map_homMk, hT]
  exact (inclusion_map_smul k θ h a (𝟙 (obj k θ X))).trans
    (congrArg (a • ·) ((inclusion k θ h).map_id _))

/-- Beside each other, multiples of identities are the multiple by the product. -/
theorem homMk_juxtapose_eq_smul_id [T2Space M] (hV : V ≤ U) (hW : W ≤ U)
    (hVW : Disjoint (V : Set M) W) {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}
    {Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) W C} {T : SurfaceDiagram V X X} {S : SurfaceDiagram W Y Y}
    {a c : k} (hT : homMk k θ T = a • 𝟙 _) (hS : homMk k θ S = c • 𝟙 _) :
    homMk k θ (SurfaceDiagram.juxtapose hV hW hVW T S) = (a * c) • 𝟙 _ := by
  rw [← juxtapose_map_homMk, hT, hS]
  refine (juxtapose_map_smul_left k θ hV hW hVW a (𝟙 (obj k θ X)) (c • 𝟙 (obj k θ Y))).trans ?_
  refine (congrArg (a • ·) (juxtapose_map_smul_right k θ hV hW hVW c (𝟙 (obj k θ X))
    (𝟙 (obj k θ Y)))).trans ((smul_smul a c _).trans ?_)
  exact congrArg ((a * c) • ·) ((juxtapose k θ hV hW hVW).map_id _)

end Scalars

section Pointed

variable {G : Type u} {R : Type w} [AddCommGroup G] [CommRing R] (b : Bicharacter G R)

/-- Over the plane different multiples of an identity are different. -/
theorem smul_id_injective_plane {P : SkeinCat R (Pointed.quadraticTwist b) (⊤ : Opens (ℝ × ℝ))}
    {a c : R} (h : a • 𝟙 P = c • 𝟙 P) : a = c := by
  have hθ := Pointed.isRibbon_quadraticTwist b
  have := isEquivalence_pointCoupon_of_isRibbon R hθ
  have := additive_pointCoupon R hθ
  have := linear_pointCoupon R hθ
  let F := pointCoupon R (Pointed.quadraticTwist b) hθ
  have key : ∀ a : R, F.map (a • 𝟙 (F.objPreimage P)) =
      (F.objObjPreimageIso P).hom ≫ (a • 𝟙 P) ≫ (F.objObjPreimageIso P).inv := fun a => by
    rw [F.map_smul, F.map_id]
    simp
  have h1 := F.map_injective ((key a).trans ((congrArg (fun g => (F.objObjPreimageIso P).hom ≫ g ≫
    (F.objObjPreimageIso P).inv) h).trans (key c).symm))
  simpa using congrArg Pointed.scalar h1

/-- A point of the second coordinate axis, framed by the first coordinate direction. -/
def axisPoint (U : Opens (ℝ × ℝ)) (y : ℝ) (hy : (0, y) ∈ U) (g : G) :
    SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Pointed b) :=
  SurfaceBoundary.single U ⟨(0, y), (1, 0)⟩ hy (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) ⟨g⟩ true

/-- The row with one entry, up. -/
abbrev entry (g : G) : FreeMonoidalCategory (Pointed b × Bool) :=
  .of (⟨g⟩, true)

/-- The full turn of a round surface is, on the points of a row, the multiple of the identity by the
quadratic form. -/
theorem homMk_planeTurn_row {U : Opens (ℝ × ℝ)} (hround : ∀ t, ∀ p ∈ U, planeTurn t p ∈ U) {s : ℝ}
    (hs : 0 < s) (hU : ∀ p : ℝ × ℝ, |p.1| ≤ s → |p.2| ≤ s → p ∈ U)
    (A : FreeMonoidalCategory (Pointed b × Bool)) {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U (Pointed b)}
    (hX : X.pts = (fun a => ((⟨(s * (a.1.1 - 1 / 2), s * (a.1.2 - 1 / 2)), a.2.1⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) '' (RibbonDiagramB.boundary A).pts)
    {g : G} (hg : (RibbonDiagramB.obj A).deg = g) (T : SurfaceDiagram U X X)
    (hT : T.figure = X.cylinder.mapSpace (levelMap planeTurn traced.time id)) :
    homMk R (Pointed.quadraticTwist b) T = (b.quadratic g : R) • 𝟙 _ :=
  homMk_planeTurn_eq_smul_id R _ hround (Pointed.isRibbon_quadraticTwist b) hs hU hX
    (hg ▸ Pointed.eq_scalar_smul_id _) T hT

/-- Over the plane, a ribbon that runs once round the origin is the multiple of the identity by the
quadratic form. -/
theorem homMk_planeTurn_plane {A : Opens (ℝ × ℝ)} {w : G} (hA : A ≤ ⊤)
    (hy : ((0, 3 / 2) : ℝ × ℝ) ∈ A)
    (T : SurfaceDiagram A (axisPoint b A (3 / 2) hy w) (axisPoint b A (3 / 2) hy w))
    (hT : T.figure = (axisPoint b A (3 / 2) hy w).cylinder.mapSpace
      (levelMap planeTurn traced.time id)) :
    homMk R (Pointed.quadraticTwist b) (T.inclusion hA) = (b.quadratic w : R) • 𝟙 _ := by
  refine homMk_planeTurn_row b (U := ⊤) (fun _ _ _ => trivial) (s := 6) (by norm_num)
    (fun _ _ _ => trivial) (FreeMonoidalCategory.unit.tensor (entry b w)) ?_ (zero_add w) _ hT
  show {_} = _
  simp only [RibbonDiagramB.boundary, Boundary.tensor, Boundary.movePt, Boundary.empty, image_empty,
    Block.rHalf, one_div, Block.app_rect, one_mul, zero_add, Block.lin_rect, RibbonDiagramB.point,
    image_singleton, mul_one, mul_zero, union_singleton, insert_empty_eq,
    singleton_eq_singleton_iff, Prod.mk.injEq, and_true]
  refine congrArg (fun p : ℝ × ℝ => (⟨p, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ?_
  norm_num

/-- **The ribbon round the hole.** In the skein category of an annulus, a ribbon that runs once
round the hole is no multiple of the identity, if its colour has a non-trivial double braiding with
some object. -/
theorem homMk_planeTurn_ne_smul_id {A : Opens (ℝ × ℝ)}
    (hA : ∀ p, p ∈ A ↔ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 4) {v w : G}
    (hvw : b.toFun v w * b.toFun w v ≠ 1) (hy : ((0, 3 / 2) : ℝ × ℝ) ∈ A)
    (T : SurfaceDiagram A (axisPoint b A (3 / 2) hy w) (axisPoint b A (3 / 2) hy w))
    (hT : T.figure = (axisPoint b A (3 / 2) hy w).cylinder.mapSpace
      (levelMap planeTurn traced.time id)) (c : R) :
    homMk R (Pointed.quadraticTwist b) T ≠ c • 𝟙 _ := by
  intro h
  have h1 : c = b.quadratic w := smul_id_injective_plane b
    ((homMk_inclusion_eq_smul_id R _ le_top h).symm.trans (homMk_planeTurn_plane b le_top hy T hT))
  -- A second ribbon stands in the hole and is turned too.
  obtain ⟨D, hD⟩ : ∃ D : Opens (ℝ × ℝ), ∀ p, p ∈ D ↔ p.1 ^ 2 + p.2 ^ 2 < 1 :=
    ⟨⟨{p | p.1 ^ 2 + p.2 ^ 2 < 1}, isOpen_lt (by fun_prop) continuous_const⟩, fun _ => Iff.rfl⟩
  have hround : ∀ t, ∀ p ∈ D, planeTurn t p ∈ D := fun t p hp => by
    rw [hD] at hp ⊢
    exact (turnVec_sq_add_sq _ p).trans_lt hp
  have hAD : Disjoint (A : Set (ℝ × ℝ)) D := disjoint_left.2 fun p hp hp' =>
    lt_asymm ((hA p).1 hp).1 ((hD p).1 hp')
  have hy' : ((0, -(3 / 16)) : ℝ × ℝ) ∈ D := (hD _).2 (by norm_num)
  obtain ⟨S, hS, -⟩ := exists_planeTurn_pace R (Pointed.quadraticTwist b) hround
    (axisPoint b D (-(3 / 16)) hy' v) isLevelChange_time
  have h2 : homMk R (Pointed.quadraticTwist b) S = (b.quadratic v : R) • 𝟙 _ := by
    refine homMk_planeTurn_row b hround (s := 1 / 2) (by norm_num) (fun p h1 h2 => ?_)
      (((entry b v).tensor .unit).tensor .unit) ?_ ((add_zero _).trans (add_zero v)) _ hS
    · rw [hD]
      nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]
    · show {_} = _
      simp only [RibbonDiagramB.boundary, Boundary.tensor, Boundary.movePt, Block.lHalf, one_div,
        Block.app_rect, one_mul, zero_add, Block.lin_rect, RibbonDiagramB.point, image_singleton,
        mul_one, mul_zero, Boundary.empty, image_empty, union_empty, singleton_eq_singleton_iff,
        Prod.mk.injEq, and_true]
      refine congrArg (fun p : ℝ × ℝ => (⟨p, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ?_
      norm_num
  -- Over the plane the two ribbons are the twist of a row with two entries.
  have h3 : homMk R (Pointed.quadraticTwist b)
      (SurfaceDiagram.juxtapose le_top le_top hAD T S) = (b.quadratic (v + w) : R) • 𝟙 _ := by
    refine homMk_planeTurn_row b (U := ⊤) (fun _ _ _ => trivial) (s := 6) (by norm_num)
      (fun _ _ _ => trivial)
      ((FreeMonoidalCategory.unit.tensor (.tensor .unit (.tensor .unit (entry b v)))).tensor
        (entry b w)) ?_ (by
          show 0 + (0 + (0 + v)) + w = v + w
          rw [zero_add, zero_add, zero_add]) _ ?_
    · show {_} ∪ {_} = _
      simp only [union_singleton, RibbonDiagramB.boundary, Boundary.tensor, Boundary.movePt,
        Block.lHalf, one_div, Block.app_rect, one_mul, zero_add, Block.lin_rect, Boundary.empty,
        image_empty, Block.rHalf, RibbonDiagramB.point, image_singleton, mul_one, mul_zero,
        insert_empty_eq]
      rw [image_pair, pair_comm]
      have key : ∀ (z z' : ℝ × ℝ) (g : G), z = z' →
          (((⟨z, (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), (⟨g⟩ : Pointed b), true) :
            TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) × Pointed b × Bool) =
          (⟨z', (1, 0)⟩, ⟨g⟩, true) := fun z z' g h => h ▸ rfl
      refine congrArg₂ (fun x y => ({x, y} : Set (TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) ×
        Pointed b × Bool))) (key _ _ w ?_) (key _ _ v ?_)
      · norm_num
      · norm_num
    · rw [SurfaceDiagram.figure_juxtapose, SurfaceBoundary.cylinder_juxtapose, hT, hS,
        SurfaceFigure.mapSpace_sup]
  have h4 : (c * b.quadratic v : R) = b.quadratic (v + w) := smul_id_injective_plane b
    ((homMk_juxtapose_eq_smul_id R _ le_top le_top hAD h h2).symm.trans h3)
  rw [h1] at h4
  refine hvw (mul_left_cancel (a := b.quadratic w * b.quadratic v) ?_)
  rw [mul_one]
  refine Eq.trans ?_ (Units.ext (by simpa using h4.symm))
  simp only [Bicharacter.quadratic, b.map_add_left, b.map_add_right]
  ac_rfl

end Pointed

section Toric

variable (k : Type w) [CommRing k]

/-- In the skein category of an annulus with coefficients in the toric code, the ribbon that an
electric charge traces when the annulus is turned once is no multiple of the identity. Over the
plane it is the identity. -/
theorem exists_homMk_ne_smul_id_annulus (h2 : (2 : k) ≠ 0) {A : Opens (ℝ × ℝ)}
    (hA : ∀ p, p ∈ A ↔ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 4) :
    ∃ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) A (Pointed (Pointed.toricBicharacter k)))
      (T : SurfaceDiagram A X X), T.figure = traced.figure planeTurn X ∧
        (∀ c : k, homMk k (Pointed.quadraticTwist _) T ≠ c • 𝟙 _) ∧
        homMk k (Pointed.quadraticTwist _) (T.inclusion le_top) = 𝟙 _ := by
  have hy : ((0, 3 / 2) : ℝ × ℝ) ∈ A := (hA _).2 (by norm_num)
  obtain ⟨T, hT, -⟩ := exists_planeTurn_pace k (Pointed.quadraticTwist _) (fun t p hp => by
    rw [hA] at hp ⊢
    rwa [show (planeTurn t p).1 ^ 2 + (planeTurn t p).2 ^ 2 = _ from turnVec_sq_add_sq _ p])
    (axisPoint (Pointed.toricBicharacter k) A (3 / 2) hy (1, 0)) isLevelChange_time
  refine ⟨_, T, ?_, homMk_planeTurn_ne_smul_id _ hA (v := (0, 1)) ?_ hy T hT, ?_⟩
  · rw [hT, traced.figure_eq_mapSpace]
    exact (isEmbeddingIsotopy_planeTurn (U := ⊤) fun _ _ _ => trivial).contMDiff
  · intro h
    have h' : ((Pointed.toricSign (0, 1) (1, 0) : ℤ) : k) *
      ((Pointed.toricSign (1, 0) (0, 1) : ℤ) : k) = 1 := congrArg Units.val h
    rw [show Pointed.toricSign (0, 1) (1, 0) = 1 by decide,
      show Pointed.toricSign (1, 0) (0, 1) = -1 by decide] at h'
    push_cast at h'
    exact h2 (by linear_combination -h')
  · refine (homMk_planeTurn_plane _ le_top hy T hT).trans ?_
    have h : ((Pointed.toricBicharacter k).quadratic (1, 0) : k) = 1 := by
      rw [Pointed.toricBicharacter, Bicharacter.ofSign_quadratic,
        show Pointed.toricSign (1, 0) (1, 0) = 1 by decide]
      simp
    rw [h]
    exact one_smul k _

/-- The functor of the inclusion of an annulus in the plane is not faithful: over the annulus there
are different morphisms that are the same over the plane. -/
theorem not_faithful_inclusion_annulus (h2 : (2 : k) ≠ 0) {A : Opens (ℝ × ℝ)}
    (hA : ∀ p, p ∈ A ↔ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 4) :
    ¬ (inclusion k (Pointed.quadraticTwist (Pointed.toricBicharacter k))
      (le_top : A ≤ ⊤)).Faithful := fun _ => by
  obtain ⟨X, T, -, h, h'⟩ := exists_homMk_ne_smul_id_annulus k h2 hA
  let θ := Pointed.quadraticTwist (Pointed.toricBicharacter k)
  refine h 1 (((inclusion k θ le_top).map_injective ?_).trans (one_smul k _).symm)
  exact (inclusion_map_homMk k θ le_top T).trans
    (h'.trans ((inclusion k θ le_top).map_id (obj k θ X)).symm)

end Toric

end SkeinCat

end RibbonGraphB
