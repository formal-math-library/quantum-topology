/-
Restricting a grading to a subcategory and a subgroup, coarsening it along a homomorphism of
groups, and the grading of the trivial coarse component by the kernel.
-/
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradedProjection
import Canon.Lemmas.TensorCat.SubcategoryLift
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Coarser gradings

Let `γ` be a grading of `C` by a finite group `G` and `π : G →* Q` a homomorphism of groups.

* `TensorCat.Grading.restrict γ P H`: the grading by a subgroup `H` of a full monoidal
  subcategory, closed under retracts, whose non-zero homogeneous objects have degrees in `H`.
* `TensorCat.Grading.coarsen γ π`: the grading of `C` by `Q` whose component of degree `q`
  consists of the objects all of whose homogeneous parts have degrees in `π ⁻¹ {q}`. It is
  faithful when `γ` is faithful and `π` is surjective.
* `TensorCat.Grading.kernelGrading γ π`: the grading, by the kernel of `π`, of the component
  of degree `1` of the coarse grading; its homogeneous objects are those of `γ`. It is
  faithful when `γ` is, and its component of degree `1` is that of `γ`
  (`isTensorEquivalent_component_one_kernelGrading`).

So an extension by `G` is an extension by `Q` of an extension by the kernel of `π`.
-/

namespace TensorCat

namespace Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w'' w' w v u

section Restrict

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C]

/-- The grading, by a subgroup `H`, of a full monoidal subcategory that is closed under
retracts and whose non-zero homogeneous objects have their degrees in `H`: an object of the
subcategory has degree `h` when it is homogeneous of degree `h` in the ambient category. The
homogeneous summands of an object of the subcategory are retracts of it, so they belong to
the subcategory, and those that are zero objects are given the degree `1`. -/
def restrict (γ : Grading G C) (P : ObjectProperty C) [P.IsMonoidal]
    [P.IsStableUnderRetracts] (H : Subgroup G)
    (hH : ∀ {g : G} {X : C}, P X → γ.component g X → ¬ IsZero X → g ∈ H) :
    Grading H P.FullSubcategory :=
  haveI := γ.monoidalPreadditive
  ofTensorAdditive
    (component := fun h => fun X => γ.component (h : G) X.obj)
    (tensor_mem := fun hX hY => γ.tensor_mem hX hY)
    (eq_zero_of_ne := fun hne _ _ hX hY f => by
      ext
      exact γ.eq_zero_of_ne (fun h => hne (Subtype.ext h)) hX hY f.hom)
    (exists_decomposition := fun X => by
      classical
      obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X.obj
      have hP : ∀ i, P (Y i) := fun i =>
        P.prop_of_retract ⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩ X.property
      have hpt : P b.pt := P.prop_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ X.property
      let g' : Fin n → H := fun i => if h : g i ∈ H then ⟨g i, h⟩ else 1
      have hg' : ∀ i, γ.component (g' i : G) (Y i) := fun i => by
        by_cases h : g i ∈ H
        · simp only [g', dif_pos h]
          exact hY i
        · simp only [g', dif_neg h]
          refine γ.of_isZero _ ?_
          by_contra h0
          exact h (hH (hP i) (hY i) h0)
      let b' : Bicone fun i => (⟨Y i, hP i⟩ : P.FullSubcategory) :=
        { pt := ⟨b.pt, hpt⟩
          π := fun i => ObjectProperty.homMk (b.π i)
          ι := fun i => ObjectProperty.homMk (b.ι i)
          ι_π := fun i j => by
            ext
            by_cases hij : i = j
            · subst hij
              simp
            · simp [hij, bicone_ι_π_ne b hij] }
      refine ⟨n, g', fun i => ⟨Y i, hP i⟩, b', hg', ⟨isBilimitOfTotal b' ?_⟩,
        ⟨P.isoMk e⟩⟩
      ext
      have hsum : (∑ i, b'.π i ≫ b'.ι i).hom = ∑ i, (b'.π i ≫ b'.ι i).hom :=
        map_sum (InducedCategory.homAddEquiv (F := ObjectProperty.FullSubcategory.obj)) _ _
      rw [hsum]
      exact IsBilimit.total hb)
    (biproduct_mem := fun h _ _ b hb hY =>
      γ.biproduct_mem h (P.ι.mapBicone b) (isBilimitOfPreserves P.ι hb) hY)

@[simp]
theorem restrict_component (γ : Grading G C) (P : ObjectProperty C) [P.IsMonoidal]
    [P.IsStableUnderRetracts] (H : Subgroup G)
    (hH : ∀ {g : G} {X : C}, P X → γ.component g X → ¬ IsZero X → g ∈ H) (h : H)
    (X : P.FullSubcategory) :
    (γ.restrict P H hH).component h X ↔ γ.component (h : G) X.obj :=
  Iff.rfl

/-- The restricted grading is faithful when every degree in the subgroup is the degree of a
non-zero homogeneous object of the subcategory. -/
theorem restrict_isFaithful (γ : Grading G C) (P : ObjectProperty C) [P.IsMonoidal]
    [P.IsStableUnderRetracts] (H : Subgroup G)
    (hH : ∀ {g : G} {X : C}, P X → γ.component g X → ¬ IsZero X → g ∈ H)
    (h : ∀ g ∈ H, ∃ X, P X ∧ γ.component g X ∧ ¬ IsZero X) :
    (γ.restrict P H hH).IsFaithful := by
  intro g
  obtain ⟨X, hP, hX, hX0⟩ := h g g.property
  refine ⟨⟨X, hP⟩, hX, fun h0 => hX0 ?_⟩
  rw [IsZero.iff_id_eq_zero] at h0 ⊢
  exact congrArg (fun f => f.hom) h0

/-- Each component of a grading is closed under retracts. -/
instance isStableUnderRetracts_component (γ : Grading G C) (g : G) :
    (γ.component g).IsStableUnderRetracts where
  of_retract r h := γ.of_retract r.i r.r r.retract h

end Restrict

section Coarsen

variable {G : Type w} [Group G] [Fintype G] [DecidableEq G] {Q : Type w'} [Group Q]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The grading by `Q` obtained from a grading by a finite group `G` and a homomorphism
`π : G →* Q`: an object has degree `q` when its parts of the degrees outside `π ⁻¹ {q}`
vanish. -/
noncomputable def coarsen (γ : Grading G C) (π : G →* Q) : Grading Q C :=
  ofTensorAdditive
    (component := fun q => fun X => ∀ a : G, π a ≠ q → γ.proj a X = 0)
    (tensor_mem := by
      intro q q' X Y hX hY g hg
      have h1 : γ.proj g (X ⊗ Y) =
          ∑ b : G, ∑ a : G, (γ.proj a X ⊗ₘ γ.proj b Y) ≫ γ.proj g (X ⊗ Y) := by
        calc γ.proj g (X ⊗ Y) = (𝟙 X ⊗ₘ 𝟙 Y) ≫ γ.proj g (X ⊗ Y) := by simp
          _ = ((∑ a : G, γ.proj a X) ⊗ₘ (∑ b : G, γ.proj b Y)) ≫
              γ.proj g (X ⊗ Y) := by
            rw [γ.sum_proj, γ.sum_proj]
          _ = _ := by
            simp only [sum_tensor, tensor_sum, Preadditive.sum_comp]
      rw [h1]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
      rw [γ.tensorHom_proj_comp_proj]
      split_ifs with hab
      · by_cases ha : π a = q
        · have hb : π b ≠ q' := by
            rintro rfl
            exact hg (by rw [← hab, map_mul, ha])
          rw [hY b hb, MonoidalPreadditive.tensor_zero]
        · rw [hX a ha, MonoidalPreadditive.zero_tensor]
      · rfl)
    (eq_zero_of_ne := by
      intro q q' hqq' X Y hX hY f
      calc f = (∑ a : G, γ.proj a X) ≫ f := by rw [γ.sum_proj, Category.id_comp]
        _ = ∑ a : G, γ.proj a X ≫ f := Preadditive.sum_comp _ _ _
        _ = 0 := Finset.sum_eq_zero fun a _ => by
          by_cases ha : π a = q
          · rw [γ.proj_naturality, hY a (by rw [ha]; exact hqq'), comp_zero]
          · rw [hX a ha, zero_comp])
    (exists_decomposition := fun X => by
      obtain ⟨n, g, Y, b, hY, hb, e⟩ := γ.exists_decomposition X
      refine ⟨n, fun i => π (g i), Y, b, fun i a ha => ?_, hb, e⟩
      rw [γ.proj_of_mem (hY i), if_neg]
      rintro rfl
      exact ha rfl)
    (biproduct_mem := by
      intro q n Y b hb hY a ha
      calc γ.proj a b.pt = (∑ i, b.π i ≫ b.ι i) ≫ γ.proj a b.pt := by
            rw [IsBilimit.total hb, Category.id_comp]
        _ = ∑ i, b.π i ≫ γ.proj a (Y i) ≫ b.ι i := by
            rw [Preadditive.sum_comp]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Category.assoc, γ.proj_naturality]
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [hY i a ha, zero_comp, comp_zero])

theorem coarsen_component (γ : Grading G C) (π : G →* Q) (q : Q) (X : C) :
    (γ.coarsen π).component q X ↔ ∀ a : G, π a ≠ q → γ.proj a X = 0 :=
  Iff.rfl

/-- A homogeneous object of degree `g` has degree `π g` for the coarse grading. -/
theorem coarsen_component_of_mem (γ : Grading G C) (π : G →* Q) {g : G} {X : C}
    (hX : γ.component g X) : (γ.coarsen π).component (π g) X := by
  intro a ha
  rw [γ.proj_of_mem hX, if_neg]
  rintro rfl
  exact ha rfl

/-- The coarsening of a faithful grading along a surjective homomorphism is faithful. -/
theorem coarsen_isFaithful (γ : Grading G C) (π : G →* Q) (hγ : γ.IsFaithful)
    (hπ : Function.Surjective π) : (γ.coarsen π).IsFaithful := by
  intro q
  obtain ⟨g, rfl⟩ := hπ q
  obtain ⟨X, hX, hX0⟩ := hγ g
  exact ⟨X, γ.coarsen_component_of_mem π hX, hX0⟩

/-- A non-zero object that is homogeneous of degree `g` and lies in the component of degree
`1` of the coarse grading has its degree in the kernel. -/
theorem map_eq_one_of_mem_of_coarsen (γ : Grading G C) (π : G →* Q) {g : G} {X : C}
    (hX : γ.component g X) (hX1 : (γ.coarsen π).component 1 X) (hX0 : ¬ IsZero X) :
    π g = 1 := by
  by_contra hg
  have h := hX1 g hg
  rw [γ.proj_of_mem hX, if_pos rfl] at h
  exact hX0 ((IsZero.iff_id_eq_zero X).2 h)

end Coarsen

section Kernel

variable {G : Type w} [Group G] [Fintype G] [DecidableEq G] {Q : Type w'} [Group Q]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The grading, by the kernel of `π : G →* Q`, of the component of degree `1` of the coarse
grading by `Q`: an object of that component has degree `k` when it is homogeneous of degree
`k` for the grading by `G`. The non-zero homogeneous objects of the component have their
degrees in the kernel. -/
noncomputable def kernelGrading (γ : Grading G C) (π : G →* Q) :
    Grading π.ker ((γ.coarsen π).component 1).FullSubcategory :=
  γ.restrict ((γ.coarsen π).component 1) π.ker fun hP hX hX0 =>
    MonoidHom.mem_ker.2 (γ.map_eq_one_of_mem_of_coarsen π hX hP hX0)

@[simp]
theorem kernelGrading_component (γ : Grading G C) (π : G →* Q) (k : π.ker)
    (X : ((γ.coarsen π).component 1).FullSubcategory) :
    (γ.kernelGrading π).component k X ↔ γ.component (k : G) X.obj :=
  Iff.rfl

/-- The grading by the kernel is faithful when the grading by `G` is. -/
theorem kernelGrading_isFaithful (γ : Grading G C) (π : G →* Q) (hγ : γ.IsFaithful) :
    (γ.kernelGrading π).IsFaithful := by
  refine γ.restrict_isFaithful ((γ.coarsen π).component 1) π.ker
    (fun hP hX hX0 => MonoidHom.mem_ker.2 (γ.map_eq_one_of_mem_of_coarsen π hX hP hX0))
    fun g hg => ?_
  obtain ⟨X, hX, hX0⟩ := hγ g
  have h := γ.coarsen_component_of_mem π hX
  rw [MonoidHom.mem_ker.1 hg] at h
  exact ⟨X, h, hX, hX0⟩

end Kernel

section Linear

variable {k : Type w''} [Field k] {G : Type w} [Group G] [Fintype G] [DecidableEq G]
  {Q : Type w'} [Group Q]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C]

/-- The component of degree `1` of the grading by the kernel is that of the grading by `G`:
the two full subcategories are tensor equivalent. -/
theorem isTensorEquivalent_component_one_kernelGrading (γ : Grading G C) (π : G →* Q) :
    IsTensorEquivalent k (γ.component 1).FullSubcategory
      ((γ.kernelGrading π).component 1).FullSubcategory := by
  have h1 : ∀ X : (γ.component 1).FullSubcategory,
      (γ.coarsen π).component 1 ((γ.component 1).ι.obj X) := fun X => by
    have h := γ.coarsen_component_of_mem π X.property
    rwa [map_one] at h
  let F : (γ.component 1).FullSubcategory ⥤ ((γ.coarsen π).component 1).FullSubcategory :=
    ((γ.coarsen π).component 1).lift (γ.component 1).ι h1
  let _ : F.Monoidal := SubcategoryLift.monoidal _ _ h1
  have : F.Additive := SubcategoryLift.additive _ _ h1
  have : F.Linear k := SubcategoryLift.linear (k := k) _ _ h1
  have : F.Full := inferInstanceAs (((γ.coarsen π).component 1).lift _ h1).Full
  have : F.Faithful := inferInstanceAs (((γ.coarsen π).component 1).lift _ h1).Faithful
  exact SubcategoryLift.isTensorEquivalent ((γ.kernelGrading π).component 1) F
    (fun X => X.property)
    (fun Y hY => ⟨⟨Y.obj, hY⟩, ⟨Iso.refl _⟩⟩)

end Linear

end Grading

end TensorCat
