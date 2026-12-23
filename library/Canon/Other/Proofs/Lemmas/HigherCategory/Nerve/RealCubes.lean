import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.Factor
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.SmallSimplices
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.UliftNerve

/-!
# Categories covered by cubes

Let `p` be a class of open cubes in `ℝ^ι` which contains every cube inside one of its members and
has a convex non-empty union, and let `J` be a functor from these cubes to a category `E` with
unique maps out of its values. If the cubes with maps to each object have a convex non-empty union
then `E` has a weakly contractible nerve: the tuples of points whose bounding box, enlarged to a
cube, lies inside one of the cubes model the unions, and the objects reached from the cubes around
one tuple form a category with contractible nerve.

## Main results

* `Canon.RealCube.isWeakEquivalence_terminalFrom_nerve_of_cubes`
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite Set
open CartesianMonoidalCategory (fst snd)

namespace Canon

/-- An open cube in `ℝ^ι`, by its centre and half its side. -/
structure RealCube (ι : Type) where
  /-- The centre. -/
  centre : ι → ℝ
  /-- Half the side. -/
  radius : ℝ
  radius_pos : 0 < radius

namespace RealCube

variable {ι : Type} [Fintype ι]

/-- The open cube, as a set. -/
def toSet (X : RealCube ι) : Set (ι → ℝ) := Metric.ball X.centre X.radius

instance : Preorder (RealCube ι) where
  le X Y := dist X.centre Y.centre + X.radius ≤ Y.radius
  le_refl X := by simp
  le_trans X Y Z h h' := by linarith [dist_triangle X.centre Y.centre Z.centre]

theorem le_iff {X Y : RealCube ι} : X ≤ Y ↔ dist X.centre Y.centre + X.radius ≤ Y.radius := Iff.rfl

theorem centre_mem (X : RealCube ι) : X.centre ∈ X.toSet := Metric.mem_ball_self X.radius_pos

/-! ### The cube around a tuple -/

section Tuple

variable {m l : ℕ} (y : Fin (m + 1) → ι → ℝ)

/-- The least value of a coordinate on a tuple. -/
def lower (i : ι) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k ↦ y k i

/-- The greatest value of a coordinate on a tuple. -/
def upper (i : ι) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ y k i

/-- The centre of the bounding box of a tuple. -/
noncomputable def middle (i : ι) : ℝ := (lower y i + upper y i) / 2

/-- The sum of the half sides of the bounding box of a tuple. -/
noncomputable def spread : ℝ := ∑ i, (upper y i - lower y i) / 2

omit [Fintype ι] in
theorem lower_le (k : Fin (m + 1)) (i : ι) : lower y i ≤ y k i :=
  Finset.inf'_le _ (Finset.mem_univ k)

omit [Fintype ι] in
theorem le_upper (k : Fin (m + 1)) (i : ι) : y k i ≤ upper y i :=
  Finset.le_sup' (fun k ↦ y k i) (Finset.mem_univ k)

omit [Fintype ι] in
theorem lower_le_upper (i : ι) : lower y i ≤ upper y i := (lower_le y 0 i).trans (le_upper y 0 i)

theorem spread_nonneg : 0 ≤ spread y :=
  Finset.sum_nonneg fun i _ ↦ by linarith [lower_le_upper y i]

variable {y}

/-- A tuple in the bounding box of another has its cube inside that of the other. -/
theorem dist_middle_add_spread_le {z : Fin (l + 1) → ι → ℝ}
    (h : ∀ k i, lower y i ≤ z k i ∧ z k i ≤ upper y i) :
    dist (middle z) (middle y) + spread z ≤ spread y := by
  have h₁ : ∀ i, lower y i ≤ lower z i := fun i ↦ Finset.le_inf' _ _ fun k _ ↦ (h k i).1
  have h₂ : ∀ i, upper z i ≤ upper y i := fun i ↦ Finset.sup'_le _ _ fun k _ ↦ (h k i).2
  have h₃ : dist (middle z) (middle y) ≤ ∑ i, ((upper y i - lower y i) / 2 -
      (upper z i - lower z i) / 2) := by
    refine (dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ by linarith [h₁ i, h₂ i])).2 fun i ↦ ?_
    refine le_trans ?_ (Finset.single_le_sum (fun j _ ↦ ?_) (Finset.mem_univ i))
    · rw [Real.dist_eq, abs_le, middle, middle]
      constructor <;> linarith [h₁ i, h₂ i]
    · linarith [h₁ j, h₂ j]
  rw [Finset.sum_sub_distrib] at h₃
  change _ ≤ spread y - spread z at h₃
  linarith

/-- The points of a tuple are within the spread of its centre. -/
theorem dist_middle_le (k : Fin (m + 1)) : dist (y k) (middle y) ≤ spread y := by
  have h := dist_middle_add_spread_le (y := y) (z := fun _ : Fin 1 ↦ y k)
    fun _ i ↦ ⟨lower_le y k i, le_upper y k i⟩
  have e : middle (fun _ : Fin 1 ↦ y k) = y k := funext fun i ↦ by
    simp [middle, lower, upper]
  rw [e] at h
  linarith [spread_nonneg (fun _ : Fin 1 ↦ y k)]

/-- A tuple near one point has a small cube around it near that point. -/
theorem dist_middle_add_spread_le_of_near {q : ι → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, dist (y k) q ≤ ε) :
    dist (middle y) q + spread y ≤ ((Fintype.card ι : ℝ) + 1) * ε := by
  have h' : ∀ k i, q i - ε ≤ y k i ∧ y k i ≤ q i + ε := fun k i ↦ by
    have := (dist_le_pi_dist (y k) q i).trans (h k)
    rw [Real.dist_eq, abs_le] at this
    constructor <;> linarith [this.1, this.2]
  have hl : ∀ i, q i - ε ≤ lower y i := fun i ↦ Finset.le_inf' _ _ fun k _ ↦ (h' k i).1
  have hu : ∀ i, upper y i ≤ q i + ε := fun i ↦ Finset.sup'_le _ _ fun k _ ↦ (h' k i).2
  have hd : dist (middle y) q ≤ ε := (dist_pi_le_iff hε).2 fun i ↦ by
    rw [Real.dist_eq, abs_le, middle]
    constructor <;> linarith [hl i, hu i, lower_le_upper y i]
  have hs : spread y ≤ ∑ _i : ι, ε := Finset.sum_le_sum fun i _ ↦ by linarith [hl i, hu i]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  linarith

end Tuple

/-- The tuples whose cube lies inside a given cube. -/
def tuplesIn (X : RealCube ι) : (pointSimplices.{0} (ι → ℝ)).Subcomplex where
  obj _ := {y | dist (middle y.down) X.centre + spread y.down < X.radius}
  map α y hy := by
    have h : dist (middle fun k ↦ y.down (α.unop.toOrderHom k)) (middle y.down) +
        spread (fun k ↦ y.down (α.unop.toOrderHom k)) ≤ spread y.down :=
      dist_middle_add_spread_le fun k i ↦ ⟨lower_le _ _ i, le_upper _ _ i⟩
    change dist (middle fun k ↦ y.down (α.unop.toOrderHom k)) X.centre +
      spread (fun k ↦ y.down (α.unop.toOrderHom k)) < X.radius
    change dist (middle y.down) X.centre + spread y.down < X.radius at hy
    linarith [dist_triangle (middle fun k ↦ y.down (α.unop.toOrderHom k)) (middle y.down) X.centre]

theorem mem_toSet_of_mem_tuplesIn {X : RealCube ι} {L : SimplexCategoryᵒᵖ}
    {y : (pointSimplices.{0} (ι → ℝ)).obj L} (hy : y ∈ (tuplesIn X).obj L)
    (k : Fin (L.unop.len + 1)) : y.down k ∈ X.toSet := by
  change dist (middle y.down) X.centre + spread y.down < X.radius at hy
  exact Metric.mem_ball.2 (by
    linarith [dist_triangle (y.down k) (middle y.down) X.centre, dist_middle_le (y := y.down) k])

/-- Affine pullback of tuples of points of a convex set. -/
noncomputable def convexPullback {V : Type} [AddCommGroup V] [Module ℝ V] {W : Set V}
    (hW : Convex ℝ W) : AffinePullback (pointSimplices.{0} W) where
  pull x σ := ⟨fun k ↦ ⟨∑ i, (x k).1 i • (σ.down i).1,
    hW.sum_mem (fun i _ ↦ (x k).2.1 i) (x k).2.2 fun i _ ↦ (σ.down i).2⟩⟩
  pull_face {m n} α σ := congrArg ULift.up (funext fun k ↦ Subtype.ext (by
    change ∑ i, (stdSimplex.vertex (α.toOrderHom k)).1 i • (σ.down i).1 =
      (σ.down (α.toOrderHom k)).1
    rw [Finset.sum_eq_single (α.toOrderHom k)]
    · simp
    · intro i _ hi
      simp [hi]
    · simp))
  pull_pull y x σ := congrArg ULift.up (funext fun k ↦ Subtype.ext (by
    change ∑ a, (y k).1 a • ∑ i, (x a).1 i • (σ.down i).1 =
      ∑ i, (TopologicalSimplex.affinePoint x (y k)).1 i • (σ.down i).1
    simp only [Finset.smul_sum, smul_smul, TopologicalSimplex.affinePoint_apply, Finset.sum_smul]
    rw [Finset.sum_comm]))

/-- A class of tuples in a convex set which is closed under taking tuples in the bounding box and
contains all small tuples is weakly contractible. -/
theorem isContractible_of_small {W : Set (ι → ℝ)} (hW : Convex ℝ W) (hne : W.Nonempty)
    (A : (pointSimplices.{0} (ι → ℝ)).Subcomplex)
    (hAW : ∀ L, ∀ y ∈ A.obj L, ∀ k, y.down k ∈ W)
    (hbox : ∀ {m l : ℕ} (y : Fin (m + 1) → ι → ℝ) (z : Fin (l + 1) → ι → ℝ),
      (⟨y⟩ : (pointSimplices.{0} (ι → ℝ)) _⦋m⦌) ∈ A.obj _ → (∀ k, z k ∈ W) →
      (∀ k i, lower y i ≤ z k i ∧ z k i ≤ upper y i) →
      (⟨z⟩ : (pointSimplices.{0} (ι → ℝ)) _⦋l⦌) ∈ A.obj _)
    (hsmall : ∀ q ∈ W, ∃ ε > 0, ∀ {m : ℕ} (y : Fin (m + 1) → ι → ℝ), (∀ k, y k ∈ W) →
      (∀ k, dist (y k) q < ε) → (⟨y⟩ : (pointSimplices.{0} (ι → ℝ)) _⦋m⦌) ∈ A.obj _) :
    IsContractibleSSet (A : SSet.{0}) := by
  refine pointSimplices.isContractible_of_preimage (Subtype.val : W → ι → ℝ)
    Subtype.val_injective A (fun L y hy k ↦ ⟨⟨_, hAW L y hy k⟩, rfl⟩) ?_
  have : Nonempty W := hne.to_subtype
  let A' := A.preimage (pointSimplices.map.{0} (Subtype.val : W → ι → ℝ))
  have hι : IsWeakEquivalence A'.ι := by
    refine (convexPullback hW).isWeakEquivalence_of_local (A := A') (fun {m n} x σ hσ ↦ ?_)
      fun n σ ↦ ?_
    · refine hbox _ _ hσ (fun k ↦ Subtype.prop _) fun k i ↦ ?_
      show lower (fun j ↦ (σ.down j).1) i ≤ (∑ j, (x k).1 j • (σ.down j).1) i ∧
        (∑ j, (x k).1 j • (σ.down j).1) i ≤ upper (fun j ↦ (σ.down j).1) i
      rw [Finset.sum_apply]
      exact (convex_Icc (lower (fun j ↦ (σ.down j).1) i) (upper (fun j ↦ (σ.down j).1) i)).sum_mem
        (fun j _ ↦ (x k).2.1 j) (x k).2.2
        fun j _ ↦ mem_Icc.2 ⟨lower_le (fun j ↦ (σ.down j).1) j i, le_upper
            (fun j ↦ (σ.down j).1) j i⟩
    · choose ε hε hsub using hsmall
      let c : TopologicalSimplex n → ι → ℝ := fun z ↦ ∑ i, z.1 i • (σ.down i).1
      have hc : Continuous c := continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_subtype_val).smul continuous_const
      have hcW : ∀ z, c z ∈ W := fun z ↦
        hW.sum_mem (fun i _ ↦ z.2.1 i) z.2.2 fun i _ ↦ (σ.down i).2
      obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric
        (c := fun q : W ↦ c ⁻¹' Metric.ball q.1 (ε q.1 q.2)) (isCompact_univ
            (X := TopologicalSimplex n))
        (fun q ↦ Metric.isOpen_ball.preimage hc)
        fun z _ ↦ mem_iUnion.2 ⟨⟨c z, hcW z⟩, Metric.mem_ball_self (hε _ (hcW z))⟩
      refine ⟨δ, hδ, fun m x hx ↦ ?_⟩
      obtain ⟨q, hq⟩ := hball (x 0) trivial
      exact hsub q.1 q.2 _ (fun k ↦ hcW (x k)) fun k ↦
        Metric.mem_ball.1 (hq (Metric.mem_ball.2 (hx k 0)))
  have h := hι.comp (pointSimplices.isContractible.{0} (X := W))
  rwa [SSet.stdSimplex.isTerminalObj₀.hom_ext (A'.ι ≫ _)
    (SSet.stdSimplex.isTerminalObj₀.from (A' : SSet.{0}))] at h

variable {p : RealCube ι → Prop}

section Cubes

variable {E : Type} [SmallCategory E] (J : {X : RealCube ι // p X} ⥤ E)

/-- The tuples which lie in a cube with a map to an object. -/
def tuplesOver (e : E) : (pointSimplices.{0} (ι → ℝ)).Subcomplex where
  obj L := {y | ∃ X, Nonempty (J.obj X ⟶ e) ∧ y ∈ (tuplesIn X.1).obj L}
  map α _ := fun ⟨X, hX, hy⟩ ↦ ⟨X, hX, (tuplesIn X.1).map α hy⟩

theorem tuplesOver_mono {e e' : E} (f : e ⟶ e') : tuplesOver J e ≤ tuplesOver J e' :=
  fun _ _ ⟨X, ⟨g⟩, hy⟩ ↦ ⟨X, ⟨g ≫ f⟩, hy⟩

variable (hlower : ∀ {X Y : RealCube ι}, X ≤ Y → p Y → p X)
  (hthin : ∀ X e, Subsingleton (J.obj X ⟶ e))

include hlower hthin in
/-- The objects reached from a cube around a given tuple form a category with contractible
nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_around {m : ℕ} (y : Fin (m + 1) → ι → ℝ)
    (h₀ : ∃ X, p X ∧ dist (middle y) X.centre + spread y < X.radius) :
    IsWeakEquivalence (terminal.from (nerve (ObjectProperty.FullSubcategory fun e : E ↦
      (⟨y⟩ : (pointSimplices.{0} (ι → ℝ)) _⦋m⦌) ∈ (tuplesOver J e).obj _))) := by
  let T := ObjectProperty.FullSubcategory fun e : E ↦
    (⟨y⟩ : (pointSimplices.{0} (ι → ℝ)) _⦋m⦌) ∈ (tuplesOver J e).obj _
  -- the cube around the tuple, enlarged by `δ`
  let Q (δ : ℝ) (hδ : 0 < δ) : RealCube ι :=
    ⟨middle y, spread y + δ, by linarith [spread_nonneg y]⟩
  let D := {δ : ℝ // ∃ hδ : 0 < δ, p (Q δ hδ)}
  have Q_le : ∀ {a b : D}, a ≤ b →
      (⟨Q a.1 a.2.1, a.2.2⟩ : {X : RealCube ι // p X}) ≤ ⟨Q b.1 b.2.1, b.2.2⟩ := fun {a b} h ↦ by
    show Q a.1 a.2.1 ≤ Q b.1 b.2.1
    rw [le_iff]
    simp only [Q, dist_self, zero_add]
    exact add_le_add le_rfl h
  let dF : D ⥤ T := ObjectProperty.lift _
    ((show Monotone fun δ : D ↦ (⟨Q δ.1 δ.2.1, δ.2.2⟩ : {X : RealCube ι // p X}) from
      fun _ _ h ↦ Q_le h).functor ⋙ J)
    fun δ ↦ ⟨_, ⟨𝟙 _⟩, by
      show dist (middle y) (middle y) + spread y < spread y + δ.1
      simp [δ.2.1]⟩
  have hd : ∀ (δ : D) (a : T), Subsingleton (dF.obj δ ⟶ a) := fun δ a ↦
    ⟨fun f g ↦ ObjectProperty.hom_ext _ ((hthin _ _).elim f.hom g.hom)⟩
  let Tagged := ObjectProperty.FullSubcategory fun q : T × D ↦ Nonempty (dF.obj q.2 ⟶ q.1)
  let π : Tagged ⥤ T := ObjectProperty.ι _ ⋙ CategoryTheory.Prod.fst T D
  let pr : Tagged ⥤ D := ObjectProperty.ι _ ⋙ CategoryTheory.Prod.snd T D
  have exists_tag : ∀ X : {X : RealCube ι // p X},
      (⟨y⟩ : (pointSimplices.{0} (ι → ℝ)) _⦋m⦌) ∈ (tuplesIn X.1).obj _ →
      ∃ δ : D, (⟨Q δ.1 δ.2.1, δ.2.2⟩ : {X : RealCube ι // p X}) ≤ X := fun X hy ↦ by
    change dist (middle y) X.1.centre + spread y < X.1.radius at hy
    have hδ : 0 < X.1.radius - dist (middle y) X.1.centre - spread y := by linarith
    have hQ : Q _ hδ ≤ X.1 := by rw [le_iff]; simp [Q]
    exact ⟨⟨_, hδ, hlower hQ X.2⟩, hQ⟩
  have hπ : IsWeakEquivalence (nerveMap π) := isWeakEquivalence_nerveMap_of_final _ fun e ↦ by
    obtain ⟨X, ⟨g⟩, hy⟩ := e.property
    obtain ⟨δ₀, hδ₀⟩ := exists_tag X hy
    have tag : ∀ δ : D, δ ≤ δ₀ → Nonempty (dF.obj δ ⟶ e) := fun δ h ↦
      ⟨ObjectProperty.homMk (J.map (homOfLE ((Q_le h).trans hδ₀)) ≫ g)⟩
    let mk (δ : D) (h : δ ≤ δ₀) : StructuredArrow e π :=
      StructuredArrow.mk (Y := (⟨(e, δ), tag δ h⟩ : Tagged)) (𝟙 e)
    have hom : ∀ (δ : D) (h : δ ≤ δ₀) (a : StructuredArrow e π), δ ≤ a.right.obj.2 →
        Nonempty (mk δ h ⟶ a) := fun δ h a hle ↦
      ⟨StructuredArrow.homMk (ObjectProperty.homMk (Prod.mkHom a.hom (homOfLE hle)))
        (Category.id_comp _)⟩
    refine isWeakEquivalence_terminalFrom_nerve_of_subsingleton
      (fun a ↦ mk (min a.right.obj.2 δ₀) (min_le_right _ _)) (mk δ₀ le_rfl) (fun a b ↦ ⟨?_⟩)
      (fun a ↦ hom _ (min_le_right a.right.obj.2 δ₀) a (min_le_left _ _))
      (fun a ↦ hom _ (min_le_right a.right.obj.2 δ₀) (mk δ₀ le_rfl) (min_le_right _ _))
      fun {a b} f ↦ hom _ (min_le_right a.right.obj.2 δ₀)
        (mk (min b.right.obj.2 δ₀) (min_le_right _ _))
        (min_le_min_right _ (leOfHom f.right.hom.2))
    intro f g
    refine StructuredArrow.ext _ _ (ObjectProperty.hom_ext _ (Prod.ext ?_ (Subsingleton.elim _ _)))
    have hf := StructuredArrow.w f
    have hg := StructuredArrow.w g
    exact ((Category.id_comp _).symm.trans (hf.trans hg.symm)).trans (Category.id_comp _)
  obtain ⟨X₀, hX₀, hy₀⟩ := h₀
  obtain ⟨δ₀, -⟩ := exists_tag ⟨X₀, hX₀⟩ hy₀
  have hD : IsWeakEquivalence (terminal.from (nerve D)) :=
    isWeakEquivalence_terminalFrom_nerve_of_subsingleton (fun δ ↦ min δ δ₀) δ₀
      (fun _ _ ↦ inferInstance) (fun δ ↦ ⟨homOfLE (min_le_left _ _)⟩)
      (fun δ ↦ ⟨homOfLE (min_le_right _ _)⟩) fun f ↦ ⟨homOfLE (min_le_min_right _ (leOfHom f))⟩
  exact isWeakEquivalence_terminalFrom_nerve_of_factor π (pr ⋙ dF) hπ pr dF hD
    { app := fun a ↦ a.property.some
      naturality := fun _ b _ ↦ (hd _ (π.obj b)).elim _ _ } (𝟙 _)

include hlower hthin in
/-- A category with a functor from a class of cubes, closed downwards and with convex union, has a
weakly contractible nerve when maps out of cubes are unique and the cubes with maps to each object
have a convex non-empty union. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_cubes (hne : ∃ X, p X)
    (hconv : Convex ℝ {q | ∃ X, p X ∧ q ∈ X.toSet})
    (hreach : ∀ e, ∃ X, Nonempty (J.obj X ⟶ e))
    (hover : ∀ e, Convex ℝ {q | ∃ X, Nonempty (J.obj X ⟶ e) ∧ q ∈ X.1.toSet}) :
    IsWeakEquivalence (terminal.from (nerve E)) := by
  let Z := pointSimplices.{0} (ι → ℝ)
  let T : SSet.{0} := SSet.uliftFunctor.{0, 0}.obj (nerve E)
  let F : T _⦋0⦌ → Z.Subcomplex := fun t ↦ tuplesOver J (t.down.obj 0)
  have hF : ∀ e : T _⦋1⦌, F (T.δ 1 e) ≤ F (T.δ 0 e) :=
    SSet.le_of_edge_nerve (tuplesOver J) fun f ↦ tuplesOver_mono J f
  let A : Z.Subcomplex :=
    { obj := fun L ↦ {y | ∃ X, p X ∧ y ∈ (tuplesIn X).obj L}
      map := fun α _ ⟨X, hX, hy⟩ ↦ ⟨X, hX, (tuplesIn X).map α hy⟩ }
  have hbox : ∀ (X : RealCube ι) {m l : ℕ} (y : Fin (m + 1) → ι → ℝ) (z : Fin (l + 1) → ι → ℝ),
      (⟨y⟩ : Z _⦋m⦌) ∈ (tuplesIn X).obj _ →
      (∀ k i, lower y i ≤ z k i ∧ z k i ≤ upper y i) →
      (⟨z⟩ : Z _⦋l⦌) ∈ (tuplesIn X).obj _ := fun X m l y z hy h ↦ by
    change dist (middle y) X.centre + spread y < X.radius at hy
    change dist (middle z) X.centre + spread z < X.radius
    linarith [dist_triangle (middle z) (middle y) X.centre, dist_middle_add_spread_le h]
  have hsmall : ∀ (X : RealCube ι) (q : ι → ℝ), q ∈ X.toSet → ∃ ε > 0, ∀ {m : ℕ}
      (y : Fin (m + 1) → ι → ℝ), (∀ k, dist (y k) q < ε) →
      (⟨y⟩ : Z _⦋m⦌) ∈ (tuplesIn X).obj _ := fun X q hq ↦ by
    have hs : 0 < X.radius - dist q X.centre := sub_pos.2 (Metric.mem_ball.1 hq)
    have hc : (0 : ℝ) < (Fintype.card ι : ℝ) + 2 := by positivity
    refine ⟨_, div_pos hs hc, fun {m} y hy ↦ ?_⟩
    have h := dist_middle_add_spread_le_of_near (y := y) (div_pos hs hc).le fun k ↦ (hy k).le
    change dist (middle y) X.centre + spread y < X.radius
    have h2 : ((Fintype.card ι : ℝ) + 1) * ((X.radius - dist q X.centre) /
        ((Fintype.card ι : ℝ) + 2)) < X.radius - dist q X.centre := by
      rw [← mul_div_assoc, div_lt_iff₀ hc]; nlinarith
    linarith [dist_triangle (middle y) q X.centre]
  have hAc : IsContractibleSSet (A : SSet.{0}) := by
    obtain ⟨X, hX⟩ := hne
    refine isContractible_of_small hconv ⟨X.centre, X, hX, X.centre_mem⟩ A
      (fun L y ⟨X, hX, hy⟩ k ↦ ⟨X, hX, mem_toSet_of_mem_tuplesIn hy k⟩)
      (fun y z ⟨X, hX, hy⟩ _ h ↦ ⟨X, hX, hbox X y z hy h⟩) fun q ⟨X, hX, hq⟩ ↦ ?_
    obtain ⟨ε, hε, h⟩ := hsmall X q hq
    exact ⟨ε, hε, fun y _ hy ↦ ⟨X, hX, h y hy⟩⟩
  have hL : ∀ t, F t ≤ A := fun t L y ⟨X, _, hy⟩ ↦ ⟨X.1, X.2, hy⟩
  have hFA : IsWeakEquivalence (SSet.mappingSimplex.toUnion F A hL) :=
    SSet.mappingSimplex.isWeakEquivalence_toUnion F A hL fun x hx ↦
      isWeakEquivalence_indexPart_nerve (tuplesOver J) x
        (isWeakEquivalence_terminalFrom_nerve_around J hlower hthin x.down hx)
  let F₁ : T _⦋0⦌ → Z.Subcomplex := fun _ ↦ ⊤
  have hmap : IsWeakEquivalence (SSet.mappingSimplex.map (F' := F) (F := F₁) (g := 𝟙 Z)
      fun _ _ _ _ ↦ trivial) := by
    refine SSet.mappingSimplex.isWeakEquivalence_map _ hF (fun _ ↦ le_rfl) fun t ↦ ?_
    refine isWeakEquivalence_of_isContractibleSSet _ ?_
      (.of_isWeakEquivalence _ (.of_isIso (SSet.Subcomplex.topIso Z).inv)
        pointSimplices.isContractible)
    obtain ⟨X, hX⟩ := hreach (t.down.obj 0)
    refine isContractible_of_small (hover (t.down.obj 0)) ⟨_, X, hX, X.1.centre_mem⟩ _
      (fun L y ⟨X, hX, hy⟩ k ↦ ⟨X, hX, mem_toSet_of_mem_tuplesIn hy k⟩)
      (fun y z ⟨X, hX, hy⟩ _ h ↦ ⟨X, hX, hbox X.1 y z hy h⟩) fun q ⟨X, hX, hq⟩ ↦ ?_
    obtain ⟨ε, hε, h⟩ := hsmall X.1 q hq
    exact ⟨ε, hε, fun y _ hy ↦ ⟨X, hX, h y hy⟩⟩
  have hfst : IsWeakEquivalence ((SSet.mappingSimplex F₁).ι ≫ fst T Z) := by
    have e : SSet.mappingSimplex F₁ = ⊤ := by
      ext L x
      exact ⟨fun _ ↦ trivial, fun _ _ ↦ trivial⟩
    have : IsIso (SSet.mappingSimplex F₁).ι := by
      rw [e]; exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso _).hom)
    refine (IsWeakEquivalence.of_isIso _).comp ?_
    let j := CartesianMonoidalCategory.lift (𝟙 T)
      (SSet.stdSimplex.isTerminalObj₀.from T : T ⟶ (Δ[0] : SSet.{0}))
    have : IsIso (fst T (Δ[0] : SSet.{0})) := ⟨j, by
      ext1
      · simp [j]
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by simp [j]⟩
    have h := ((pointSimplices.isContractible.{0} (X := ι → ℝ)).whiskerLeft T).comp
      (.of_isIso (fst T (Δ[0] : SSet.{0})))
    rwa [CartesianMonoidalCategory.whiskerLeft_fst] at h
  have hM : IsWeakEquivalence (terminal.from (SSet.mappingSimplex F : SSet.{0})) := by
    have h := hFA.comp hAc
    have h' := h.comp (.of_isIso
      (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom)
    rwa [terminalIsTerminal.hom_ext (_ ≫ _)
      (terminal.from (SSet.mappingSimplex F : SSet.{0}))] at h'
  have hT : IsWeakEquivalence (terminal.from T) := (hmap.comp hfst).comp_iff_right.1 (by
    rwa [terminal.comp_from])
  let e : nerve E ⟶ T :=
    { app := fun _ ↦ ↾ULift.up, naturality := fun _ _ _ ↦ rfl }
  have : ∀ m, IsIso (e.app m) := fun m ↦ (isIso_iff_bijective _).2
    ⟨fun a b h ↦ congrArg ULift.down h, fun a ↦ ⟨a.down, rfl⟩⟩
  have := NatIso.isIso_of_isIso_app e
  have := (IsWeakEquivalence.of_isIso e).comp hT
  rwa [terminal.comp_from] at this

end Cubes

end RealCube

end Canon
