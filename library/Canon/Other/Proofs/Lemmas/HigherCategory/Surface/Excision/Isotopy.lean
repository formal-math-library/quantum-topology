import Canon.Other.Proofs.HigherCategory.Surface.Tuple
import Canon.Other.Proofs.Lemmas.HigherCategory.Surface.EmbeddingApply
import Canon.Other.Proofs.Lemmas.Manifold.IsotopyDifferential
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Framing

/-!
# Families of embeddings from isotopies

A smooth isotopy of an open part of a surface which starts at the identity gives, along every
function of the parameter, a family of embeddings of tuples inside that part: the homotopy of
framings runs through the differentials of the earlier stages.

## Main definitions

* `Canon.OpensIsotopy`, `Canon.OpensIsotopy.family`.
-/

open CategoryTheory Module Set TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanQuadrant 2) M]
  [IsManifold surfaceModel ∞ M]

variable (M) in
/-- A smooth isotopy of the open part `S` through open embeddings into the surface, starting at
the inclusion; it is recorded on all of the surface, its values off `S` playing no role. -/
structure OpensIsotopy (S : Opens M) where
  /-- The stages. -/
  toFun : ℝ × M → M
  smooth : ContMDiffOn (𝓘(ℝ).prod surfaceModel) surfaceModel ∞ toFun (univ ×ˢ (S : Set M))
  zero : ∀ x ∈ S, toFun (0, x) = x
  isOpenEmbedding : ∀ t, Topology.IsOpenEmbedding fun x : S ↦ toFun (t, x.1)
  bijective_differential : ∀ t, ∀ x ∈ S,
    Function.Bijective (differential surfaceModel surfaceModel (fun y ↦ toFun (t, y)) x)

namespace OpensIsotopy

variable {S : Opens M} (G : OpensIsotopy M S) {k : SurfaceStructureKind}
  (σ : SurfaceStructure M k) {Y : SegalGamma} {T T' T'' : SurfaceTuple M}
  {f₀ : T.obj.index ⟶ Y} {f : T'.obj.index ⟶ Y} {l : ℕ}

/-- The condition that along `τ` the isotopy carries the parts of `T` into those of `T'`. -/
def Carries (T T' : SurfaceTuple M) (f₀ : T.obj.index ⟶ Y) (f : T'.obj.index ⟶ Y)
    (τ : TopologicalSimplex l → ℝ) : Prop :=
  (T.pushed σ f₀).support ≤ S ∧
    ∀ s j (x : M), x ∈ (T.pushed σ f₀).part j → G.toFun (τ s, x) ∈ (T'.pushed σ f).part j

/-- The matrix of the differential of a stage in the frames of the surface. -/
def matrix {σ : SurfaceFraming M} (G : OpensIsotopy M S) (t : ℝ) (x : M) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  (SurfaceFraming.basis σ (G.toFun (t, x))).toMatrix fun a ↦
    differential surfaceModel surfaceModel (fun y ↦ G.toFun (t, y)) x (SurfaceFraming.vec σ a x)

omit [T2Space M] in
theorem det_matrix_ne_zero {σ : SurfaceFraming M} (G : OpensIsotopy M S) (t : ℝ)
    {x : M} (hx : x ∈ S) : (matrix (σ := σ) G t x).det ≠ 0 := by
  have e : (fun a ↦ differential surfaceModel surfaceModel (fun y ↦ G.toFun (t, y)) x
      (SurfaceFraming.vec σ a x)) = ⇑((SurfaceFraming.basis σ x).map
        (LinearEquiv.ofBijective _ (G.bijective_differential t x hx))) :=
    funext fun a ↦ congrArg (differential surfaceModel surfaceModel (fun y ↦ G.toFun (t, y)) x)
      (SurfaceFraming.basis_apply σ x a).symm
  rw [matrix, e]
  exact ((SurfaceFraming.basis σ _).isUnit_det ((SurfaceFraming.basis σ x).map _)).ne_zero

omit [T2Space M] [IsManifold surfaceModel ∞ M] in
theorem differential_zero (G : OpensIsotopy M S) {x : M} (hx : x ∈ S) :
    differential surfaceModel surfaceModel (fun y ↦ G.toFun (0, y)) x =
      ContinuousLinearMap.id ℝ _ :=
  have e : (fun y ↦ G.toFun (0, y)) =ᶠ[nhds x] id :=
    Filter.eventually_of_mem (S.isOpen.mem_nhds hx) G.zero
  e.mfderiv_eq.trans mfderiv_id

omit [T2Space M] in
theorem matrix_zero {σ : SurfaceFraming M} (G : OpensIsotopy M S) {x : M}
    (hx : x ∈ S) : matrix (σ := σ) G 0 x = 1 := by
  rw [matrix, G.zero x hx, G.differential_zero hx]
  exact (congrArg (SurfaceFraming.basis σ x).toMatrix
    (funext fun a ↦ (SurfaceFraming.basis_apply σ x a).symm :)).trans (Basis.toMatrix_self _)

omit [T2Space M] in
theorem continuous_matrix {σ : SurfaceFraming M} (G : OpensIsotopy M S) :
    Continuous fun q : ℝ × S ↦ matrix (σ := σ) G q.1 q.2.1 := by
  refine continuous_pi fun b ↦ continuous_pi fun a ↦ ?_
  refine Manifold.continuous_frame_repr (SurfaceFraming.basis σ)
    (fun c ↦ by simpa only [SurfaceFraming.basis_apply] using SurfaceFraming.continuous_vec σ c)
    (Manifold.continuous_slice_tangentMap S.isOpen G.smooth continuous_fst
      (v := fun q : ℝ × S ↦ ⟨q.2.1, SurfaceFraming.vec σ a q.2.1⟩)
      ((SurfaceFraming.continuous_vec σ a).comp (continuous_subtype_val.comp continuous_snd))
      fun q ↦ q.2.2) b

theorem continuous_supportVal (σ : SurfaceStructure M k) (T : SurfaceTuple M)
    (f₀ : T.obj.index ⟶ Y) : Continuous fun x : (T.pushed σ f₀).support ↦ (x.1 : M) := by
  exact continuous_subtype_val

theorem contMDiff_supportVal (σ : SurfaceStructure M k) (T : SurfaceTuple M)
    (f₀ : T.obj.index ⟶ Y) :
    ContMDiff surfaceModel surfaceModel ∞ fun x : (T.pushed σ f₀).support ↦ (x.1 : M) := by
  exact contMDiff_subtype_val

variable {G σ} {τ : C(TopologicalSimplex l, ℝ)} (h : G.Carries σ T T' f₀ f τ)
include h

theorem familyFun_mem (p : TopologicalSimplex l × (T.pushed σ f₀).support) :
    G.toFun (τ p.1, p.2.1) ∈ (T'.pushed σ f).support := by
  obtain ⟨j, hj⟩ := Opens.mem_iSup.1 p.2.2
  exact Opens.mem_iSup.2 ⟨j, h.2 p.1 j _ hj⟩

theorem continuous_toFun_comp :
    Continuous fun p : TopologicalSimplex l × (T.pushed σ f₀).support ↦
      G.toFun (τ p.1, p.2.1) :=
  G.smooth.continuousOn.comp_continuous
    ((τ.continuous.comp continuous_fst).prodMk ((continuous_supportVal σ T f₀).comp continuous_snd))
    fun p ↦ ⟨mem_univ _, h.1 p.2.2⟩

/-- The map of the family of an isotopy. -/
def familyFun : C(TopologicalSimplex l × (T.pushed σ f₀).support, (T'.pushed σ f).support) where
  toFun p := ⟨G.toFun (τ p.1, p.2.1), familyFun_mem h p⟩
  continuous_toFun := (continuous_toFun_comp h).subtype_mk _

theorem contMDiff_familyFun (s : TopologicalSimplex l) :
    ContMDiff surfaceModel surfaceModel ∞ fun x ↦ familyFun h (s, x) := by
  refine (ContMDiff.subtypeVal_comp_iff _ _).1 ?_
  exact G.smooth.comp_contMDiff ((contMDiff_const (c := τ s)).prodMk (contMDiff_supportVal σ T f₀))
    fun x ↦ ⟨mem_univ _, h.1 x.2⟩

theorem opensDifferential_familyFun (p : TopologicalSimplex l × (T.pushed σ f₀).support) :
    opensDifferential (fun x ↦ familyFun h (p.1, x)) p.2 =
      differential surfaceModel surfaceModel (fun y ↦ G.toFun (τ p.1, y)) p.2.1 := by
  let g : M → M := fun y ↦ G.toFun (τ p.1, y)
  have hS : (S : Set M) ∈ nhds p.2.1 := S.isOpen.mem_nhds (h.1 p.2.2)
  have hg : MDifferentiableAt surfaceModel surfaceModel g p.2.1 :=
    MDifferentiableAt.comp p.2.1
      ((G.smooth.contMDiffAt ((isOpen_univ.prod S.isOpen).mem_nhds
        ⟨mem_univ _, h.1 p.2.2⟩)).mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have key : ((Subtype.val : (T'.pushed σ f).support → M) ∘ fun x ↦ familyFun h (p.1, x)) =
      g ∘ (Subtype.val : (T.pushed σ f₀).support → M) := rfl
  have h₁ := mfderiv_comp (I := surfaceModel) (I' := surfaceModel) (I'' := surfaceModel) p.2
    (g := (Subtype.val : (T'.pushed σ f).support → M))
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
    ((contMDiff_familyFun h p.1).mdifferentiable (by simp) p.2)
  have h₂ := mfderiv_comp (I := surfaceModel) (I' := surfaceModel) (I'' := surfaceModel) p.2
    (f := (Subtype.val : (T.pushed σ f₀).support → M)) hg
    ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) p.2)
  replace h₁ := h₂.symm.trans h₁
  have hA := mfderiv_subtypeVal_opens (I := surfaceModel) (T.pushed σ f₀).support p.2
  have hB := mfderiv_subtypeVal_opens (I := surfaceModel) (T'.pushed σ f).support
    (familyFun h p)
  rw [hA, hB] at h₁
  exact (h₁.trans (ContinuousLinearMap.id_comp _)).symm.trans (ContinuousLinearMap.comp_id _)

omit h in
theorem continuous_familyMatrix {σ : SurfaceFraming M}
    {τ : C(TopologicalSimplex l, ℝ)} (h : G.Carries (k := .framed) σ T T' f₀ f τ) :
    Continuous fun q : (TopologicalSimplex l ×
      (T.pushed (k := .framed) σ f₀).support) × unitInterval ↦
        matrix (σ := σ) G (q.2.1 * τ q.1.1) q.1.2.1 := by
  have h₁ : Continuous fun q : (TopologicalSimplex l ×
      (T.pushed (k := .framed) σ f₀).support) × unitInterval ↦ (q.2.1 * τ q.1.1 : ℝ) :=
    (continuous_subtype_val.comp continuous_snd).mul
      (τ.continuous.comp (continuous_fst.comp continuous_fst))
  have h₂ : Continuous fun q : (TopologicalSimplex l ×
      (T.pushed (k := .framed) σ f₀).support) × unitInterval ↦ (⟨q.1.2.1, h.1 q.1.2.2⟩ : S) :=
    ((continuous_supportVal (k := .framed) σ T f₀).comp
      (continuous_snd.comp continuous_fst)).subtype_mk _
  have h₃ := Continuous.comp (continuous_matrix (σ := σ) G) (h₁.prodMk h₂)
  simpa only [Function.comp_def] using h₃

omit h in
theorem opensDifferential_frame {σ : SurfaceFraming M}
    {τ : C(TopologicalSimplex l, ℝ)} (h : G.Carries (k := .framed) σ T T' f₀ f τ)
    (p : TopologicalSimplex l × (T.pushed (k := .framed) σ f₀).support) (a : Fin 2) :
    opensDifferential (fun x ↦ familyFun h (p.1, x)) p.2
        (SurfaceFraming.vec σ a p.2.1) =
      ∑ b, matrix (σ := σ) G (1 * τ p.1) p.2.1 b a •
        SurfaceFraming.vec σ b (G.toFun (τ p.1, p.2.1)) := by
  rw [opensDifferential_familyFun h p, one_mul]
  refine Eq.trans ((SurfaceFraming.basis σ (G.toFun (τ p.1, p.2.1))).sum_repr _).symm
    (Finset.sum_congr rfl fun b _ ↦ ?_)
  exact congrArg (_ • ·) (SurfaceFraming.basis_apply σ _ b)

/-- The homotopy of framings, or the preservation of orientations, of the family of an
isotopy. -/
def familyChange : EmbeddingChange k (T.pushed σ f₀) (T'.pushed σ f) l (familyFun h) :=
  match k, σ, h with
  | .framed, σ, h => ⟨⟨_, continuous_familyMatrix h⟩,
      fun q ↦ det_matrix_ne_zero G _ (h.1 q.1.2.2),
      fun p ↦ (congrArg (fun t ↦ matrix (σ := σ) G t p.2.1) (zero_mul (τ p.1))).trans
        (matrix_zero G (h.1 p.2.2)),
      fun p a ↦ opensDifferential_frame h p a⟩
  | .oriented, σ, h => ⟨fun p ↦ by
      rw [opensDifferential_familyFun h p]
      exact Manifold.preservesOrientation_slice σ S.isOpen G.smooth G.zero
        (fun t x hx ↦ G.bijective_differential t x hx) (τ p.1) (h.1 p.2.2)⟩

/-- The family of embeddings of tuples which an isotopy gives along a function of the
parameter. -/
def family : SurfaceEmbeddingFamily (T.pushed σ f₀) (T'.pushed σ f) l where
  toFun := familyFun h
  isOpenEmbedding s :=
    .of_comp _ (T'.pushed σ f).support.isOpen.isOpenEmbedding_subtypeVal
      ((G.isOpenEmbedding (τ s)).comp
        (.of_comp _ S.isOpen.isOpenEmbedding_subtypeVal
          (T.pushed σ f₀).support.isOpen.isOpenEmbedding_subtypeVal :
            Topology.IsOpenEmbedding (Opens.inclusion h.1)))
  smooth := contMDiff_familyFun h
  bijective_differential p := by
    rw [opensDifferential_familyFun h p]
    exact G.bijective_differential _ _ (h.1 p.2.2)
  part_mem s x j hj := h.2 s j x.1 hj
  change := familyChange h

theorem Carries.comp_map {l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    G.Carries σ T T' f₀ f (τ.comp u) :=
  ⟨h.1, fun s ↦ h.2 (u s)⟩

theorem family_comap {l' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l)) :
    (family h).comap u = family (τ := τ.comp u) (h.comp_map u) := by
  cases k with
  | framed => exact SurfaceEmbeddingFamily.ext_framed rfl fun _ ↦ rfl
  | oriented => exact SurfaceEmbeddingFamily.ext_oriented rfl

theorem coe_family_apply (p : TopologicalSimplex l × (T.pushed σ f₀).support) :
    ((family h).toFun p).1 = G.toFun (τ p.1, p.2.1) :=
  rfl

omit h in
theorem homotopy_family_apply {σ : SurfaceFraming M}
    {τ : C(TopologicalSimplex l, ℝ)} (h : G.Carries (k := .framed) σ T T' f₀ f τ)
    (s : TopologicalSimplex l) (x : (T.pushed (k := .framed) σ f₀).support) (t : unitInterval) :
    (family h).homotopy ((s, x), t) = matrix (σ := σ) G (t.1 * τ s) x.1 :=
  rfl

theorem family_eq {τ' : C(TopologicalSimplex l, ℝ)} (h' : G.Carries σ T T' f₀ f τ')
    (e : τ = τ') : family h = family h' := by
  subst e; rfl

/-- Along the zero function the family is the inclusion. -/
theorem family_eq_inclusion (g : T ⟶ T') (hg : f₀ = g.hom.1 ≫ f) (hτ : ∀ s, τ s = 0) :
    family h = SurfaceTuple.inclusion σ g f hg l := by
  have e : (family h).toFun = (SurfaceTuple.inclusion σ g f hg l).toFun :=
    ContinuousMap.ext fun p ↦ Subtype.ext <| (coe_family_apply h p).trans <|
      ((congrArg (fun t ↦ G.toFun (t, p.2.1)) (hτ p.1)).trans (G.zero _ (h.1 p.2.2))).trans
        (SurfaceTuple.coe_inclusion_apply σ g f hg p).symm
  cases k with
  | framed =>
    refine SurfaceEmbeddingFamily.ext_framed e fun q ↦ ?_
    refine (homotopy_family_apply h q.1.1 q.1.2 q.2).trans (Eq.trans ?_
      (SurfaceTuple.homotopy_inclusion_apply σ g f hg q).symm)
    rw [hτ, mul_zero]
    exact matrix_zero G (h.1 q.1.2.2)
  | oriented => exact SurfaceEmbeddingFamily.ext_oriented e

/-- Followed by an inclusion the family is the family into the larger tuple. -/
theorem family_comp_inclusion {f' : T''.obj.index ⟶ Y} (g : T' ⟶ T'') (hg : f = g.hom.1 ≫ f')
    (h' : G.Carries σ T T'' f₀ f' τ) :
    (family h).comp (SurfaceTuple.inclusion σ g f' hg l) = family h' := by
  cases k with
  | framed => exact SurfaceEmbeddingFamily.ext_framed rfl fun _ ↦ one_mul _
  | oriented => exact SurfaceEmbeddingFamily.ext_oriented rfl

/-- Preceded by an inclusion the family is the family on the smaller tuple. -/
theorem inclusion_comp_family {f₁ : T''.obj.index ⟶ Y} (g : T'' ⟶ T) (hg : f₁ = g.hom.1 ≫ f₀)
    (h' : G.Carries σ T'' T' f₁ f τ) :
    (SurfaceTuple.inclusion σ g f₀ hg l).comp (family h) = family h' := by
  have e : ((SurfaceTuple.inclusion σ g f₀ hg l).comp (family h)).toFun = (family h').toFun :=
    ContinuousMap.ext fun p ↦ Subtype.ext <|
      ((congrArg Subtype.val (SurfaceEmbeddingFamily.comp_apply _ _ p)).trans
        ((coe_family_apply h _).trans
          (congrArg (fun x ↦ G.toFun (τ p.1, x))
            (SurfaceTuple.coe_inclusion_apply σ g f₀ hg p)))).trans (coe_family_apply h' p).symm
  cases k with
  | framed =>
    refine SurfaceEmbeddingFamily.ext_framed e fun q ↦ ?_
    exact (SurfaceEmbeddingFamily.homotopy_comp_apply _ _ q).trans
      ((congrArg (_ * ·) (SurfaceTuple.homotopy_inclusion_apply σ g f₀ hg q)).trans
        ((mul_one _).trans ((homotopy_family_apply h q.1.1 _ q.2).trans
          ((congrArg (matrix (σ := σ) G (q.2.1 * τ q.1.1))
            (SurfaceTuple.coe_inclusion_apply σ g f₀ hg q.1)).trans
              (homotopy_family_apply h' q.1.1 q.1.2 q.2).symm))))
  | oriented => exact SurfaceEmbeddingFamily.ext_oriented e

end OpensIsotopy

end Canon
