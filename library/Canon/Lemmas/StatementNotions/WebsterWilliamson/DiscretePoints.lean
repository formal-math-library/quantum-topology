import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Discrete sets of points

## Main definitions

* `WebsterWilliamson.discretePoints k I`: the disjoint union of copies of the spectrum of a field.
  It is separated and smooth. The maps to it are the locally constant functions with values in `I`.
* `WebsterWilliamson.constantGroup k G`: the constant group `G`.
-/

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

noncomputable section

namespace WebsterWilliamson

variable (k : Type) [Field k] (I : Type)

/-- A discrete set of points. -/
def discretePoints : Over (Spec (.of k)) :=
  Over.mk (sigmaSpec (fun _ : I ↦ .of k) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (I → k))))

instance : IsSeparated (discretePoints k I).hom :=
  inferInstanceAs (IsSeparated (sigmaSpec (fun _ : I ↦ .of k) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (I → k)))))

variable {I}

/-- The inclusion of a point. -/
def pointInclusion (i : I) : Spec (.of k) ⟶ (discretePoints k I).left :=
  Sigma.ι (fun _ : I ↦ Spec (.of k)) i

instance (i : I) : IsOpenImmersion (pointInclusion k i) :=
  inferInstanceAs (IsOpenImmersion (Sigma.ι (fun _ : I ↦ Spec (.of k)) i))

@[reassoc (attr := simp)]
theorem pointInclusion_hom (i : I) : pointInclusion k i ≫ (discretePoints k I).hom = 𝟙 _ :=
  (ι_sigmaSpec_assoc _ i _).trans ((Spec.map_comp _ _).symm.trans (Spec.map_id _))

variable (I) in
instance : Smooth (discretePoints k I).hom := by
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have h : (discretePoints k I).hom = Sigma.desc (fun _ : I ↦ 𝟙 (Spec (.of k))) :=
    Sigma.hom_ext _ _ fun i ↦ (pointInclusion_hom k i).trans (by rw [Sigma.ι_desc])
  rw [h]
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) fun _ ↦ inferInstance

variable {k} {T : Over (Spec (.of k))}

/-- The open subset where a locally constant function has a given value. -/
def fibre {X : Scheme.{0}} (φ : LocallyConstant X I) (i : I) : X.Opens :=
  ⟨φ ⁻¹' {i}, φ.isLocallyConstant _⟩

/-- The locally constant function of a map to a discrete set of points. -/
def component (f : T ⟶ discretePoints k I) : LocallyConstant T.left I where
  toFun x := ((sigmaMk fun _ : I ↦ Spec (.of k)).symm (f.left x)).1
  isLocallyConstant := by
    let : TopologicalSpace I := ⊥
    have : DiscreteTopology I := ⟨rfl⟩
    exact (IsLocallyConstant.iff_continuous _).2 (.comp (g := Sigma.fst)
      (continuous_sigma fun _ ↦ continuous_const)
      ((Homeomorph.continuous _).comp f.left.continuous))

theorem component_eq_iff (f : T ⟶ discretePoints k I) (x : T.left) (i : I) :
    component f x = i ↔ f.left x ∈ Set.range (pointInclusion k i) := by
  obtain ⟨⟨j, y⟩, hy⟩ := (sigmaMk fun _ : I ↦ Spec (.of k)).surjective (f.left x)
  have h : component f x = j := by
    change ((sigmaMk fun _ : I ↦ Spec (.of k)).symm (f.left x)).1 = j
    rw [← hy, Homeomorph.symm_apply_apply]
  rw [h, ← hy, sigmaMk_mk]
  constructor
  · rintro rfl
    exact ⟨y, rfl⟩
  · rintro ⟨z, hz⟩
    exact congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).1 hz).symm

theorem fibre_ι_comp (f : T ⟶ discretePoints k I) (i : I) :
    (fibre (component f) i).ι ≫ f.left =
      (fibre (component f) i).ι ≫ T.hom ≫ pointInclusion k i := by
  have h : Set.range ((fibre (component f) i).ι ≫ f.left) ⊆ Set.range (pointInclusion k i) := by
    rintro _ ⟨x, rfl⟩
    exact (component_eq_iff f _ i).1 x.2
  obtain ⟨l, hl⟩ : ∃ l, l ≫ pointInclusion k i = (fibre (component f) i).ι ≫ f.left :=
    ⟨_, IsOpenImmersion.lift_fac _ _ h⟩
  rw [← Over.w f, Category.assoc, ← reassoc_of% hl, pointInclusion_hom_assoc, hl]

/-- The maps to a discrete set of points are the locally constant functions. -/
theorem bijective_component : Function.Bijective (component (T := T) (I := I)) := by
  constructor
  · intro f g h
    refine Over.OverMorphism.ext (Scheme.hom_ext_of_forall _ _ fun x ↦
      ⟨fibre (component f) (component f x), rfl, (fibre_ι_comp f _).trans ?_⟩)
    rw [h]
    exact (fibre_ι_comp g _).symm
  · intro φ
    have hφ : IsOpenCover (fibre φ) :=
      .mk (top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨φ x, rfl⟩)
    let 𝒰 := T.left.openCoverOfIsOpenCover (fibre φ) hφ
    let g (i : 𝒰.I₀) : 𝒰.X i ⟶ (discretePoints k I).left :=
      (fibre φ i).ι ≫ T.hom ≫ pointInclusion k (i : I)
    have hg (i j : 𝒰.I₀) :
        pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
      by_cases h : i = j
      · subst h
        exact pullback.condition_assoc _
      · have : IsEmpty ↑(pullback (𝒰.f i) (𝒰.f j)) := ⟨fun x ↦ h ?_⟩
        · exact isInitialOfIsEmpty.hom_ext _ _
        · have h' (i : I) (y : fibre φ i) : φ ((fibre φ i).ι y) = i := y.2
          exact (h' i _).symm.trans ((congrArg φ
            congr($(pullback.condition (f := 𝒰.f i) (g := 𝒰.f j)) x)).trans (h' j _))
    have h (i : 𝒰.I₀) : 𝒰.f i ≫ 𝒰.glueMorphisms g hg = g i := Scheme.Cover.ι_glueMorphisms 𝒰 g hg i
    refine ⟨Over.homMk (𝒰.glueMorphisms g hg) (𝒰.hom_ext _ _ fun i ↦ ?_),
      LocallyConstant.ext fun x ↦ (component_eq_iff _ x _).2 ⟨T.hom x, ?_⟩⟩
    · rw [reassoc_of% h]
      exact (Category.assoc _ _ _).trans (congrArg ((fibre φ i).ι ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (T.hom ≫ ·) (pointInclusion_hom k _)).trans (Category.comp_id _))))
    · exact congr($(h (φ x)) (⟨x, rfl⟩ : fibre φ (φ x))).symm

variable (k)

/-- A constant group. -/
def constantGroup (G : Type) [Group G] : CommAlgCat.{0} k ⥤ GrpCat.{0} where
  obj A := .of (LocallyConstant (PrimeSpectrum A) G)
  map f := GrpCat.ofHom
    { toFun φ := φ.comap ⟨_, PrimeSpectrum.continuous_comap f.hom.toRingHom⟩
      map_one' := rfl
      map_mul' _ _ := rfl }

/-- A constant group is a discrete set of points. -/
def constantGroupIso (G : Type) [Group G] : constantGroup k G ⋙ forget GrpCat ≅
    (algSpec (.of k)).rightOp ⋙ yoneda.obj (discretePoints k G) :=
  (NatIso.ofComponents (fun A ↦ (Equiv.ofBijective _
    (bijective_component (T := (algSpec (.of k)).obj (op A)))).toIso) fun _ ↦ rfl).symm

end WebsterWilliamson
