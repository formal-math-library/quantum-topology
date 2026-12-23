import Canon.Other.Proofs.HigherCategory.Quasicategory.TensorCocomplete
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagramPreservation
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence

/-!
# Colimits in the values of a symmetric monoidal quasicategory

By the Segal maps, maps, equivalences and colimits in the value at `⟨m⟩` are componentwise.

## Main results

* `Canon.SymmetricMonoidalQuasicategory.isColimitCocone_iff_proj`
* `Canon.SymmetricMonoidalQuasicategory.exists_isColimitCocone_of_proj`
* `Canon.SymmetricMonoidalQuasicategory.IsTensorCocomplete.exists_isColimitCocone_level`
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon.SymmetricMonoidalQuasicategory

open SSet

variable (C : SymmetricMonoidalQuasicategory.{u}) {m : ℕ} {K : SSet.{u}}

/-- The maps `⟨m⟩ ⟶ ⟨1⟩` projecting onto the points, applied to the diagram of quasicategories. -/
abbrev projMap (i : Fin m) : C.diagram.obj (SegalGamma.mk m) ⟶ C.underlying :=
  C.diagram.map (SegalGamma.proj m i)

/-- Maps into the value at `⟨m⟩` are equivalent when their components are. -/
theorem areEquivalentMaps_of_proj {a b : K ⟶ C.diagram.obj (SegalGamma.mk m)}
    (h : ∀ i, AreEquivalentMaps (a ≫ C.projMap i) (b ≫ C.projMap i)) :
    AreEquivalentMaps a b :=
  .of_postcomp (C.segal m) (.pi fun i ↦ by simpa using h i)

/-- Families of maps into `C⟨1⟩` give maps into the value at `⟨m⟩`, up to equivalence. -/
theorem exists_proj_equivalent (a : Fin m → (K ⟶ C.underlying)) :
    ∃ a' : K ⟶ C.diagram.obj (SegalGamma.mk m), ∀ i,
      AreEquivalentMaps (a' ≫ C.projMap i) (a i) := by
  obtain ⟨a', h⟩ := (C.segal m).exists_areEquivalentMaps (Pi.lift a)
  exact ⟨a', fun i ↦ by simpa using h.postcomp (Pi.π _ i)⟩

/-- An edge in the value at `⟨m⟩` is an equivalence exactly when its components are. -/
theorem isEquivalenceEdge_iff_proj {x y : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌} (e : Edge x y) :
    IsEquivalenceEdge_o e ↔ ∀ i, IsEquivalenceEdge_o (e.map (C.projMap i)) := by
  have := C.isQuasicategory
  let p := Pi.lift fun i : Fin m ↦ C.projMap i
  refine ⟨fun h i ↦ h.map fun J ↦ J.map _, fun h ↦ ?_⟩
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' e.edge) rfl
    ((IsCategoricalEquivalence_o.isEquivalenceEdge_app_iff (C.segal m) e.edge).1 ?_)
  refine isEquivalenceEdge_of_edge_eq (e := e.map p) rfl (isEquivalenceEdge_pi _ fun i ↦ ?_)
  refine isEquivalenceEdge_of_edge_eq ?_ (h i)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun j ↦ C.projMap j) i) _)
    e.edge).symm

/-- A cocone in the value at `⟨m⟩` is a colimit exactly when its components are. -/
theorem isColimitCocone_iff_proj {F : K ⟶ C.diagram.obj (SegalGamma.mk m)}
    (η : (coconeSpace_o F) _⦋0⦌) :
    IsColimitCocone_o η ↔
      ∀ i, IsColimitCocone_o ((coconeSpace_o.map F (C.projMap i)).app _ η) := by
  have := C.isQuasicategory
  have := quasicategory_pi (P := fun _ : Fin m ↦ C.underlying)
  rw [← isColimitCocone_map_iff (C.segal m) η,
    isColimitCocone_iff_of_bijective (bijective_of_isLimit_fan (productIsProduct _))]
  refine forall_congr' fun i ↦ isColimitCocone_congr (by simp) ?_ ?_
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π (fun j ↦ C.projMap j) i)
      (op ⦋0⦌)) _
  · show (_ ≫ _) ≫ _ = _
    rw [Category.assoc, Pi.lift_π]
    rfl

/-- A cylinder in the value at `⟨m⟩` is a colimit exactly when its components are. -/
theorem isColimitCylinder_iff_proj {k : K ⊗ Δ[1] ⟶ C.diagram.obj (SegalGamma.mk m)}
    {z : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌} (hk : ι₁ ≫ k = const z) :
    IsColimitCylinder k z ↔
      ∀ i, IsColimitCylinder (k ≫ C.projMap i) ((C.projMap i).app _ z) := by
  let H : Homotopy (ι₀ ≫ k) (const z) := Homotopy.ofCylinder k rfl hk
  exact (isColimitCylinder_iff H).trans ((C.isColimitCocone_iff_proj _).trans
    (forall_congr' fun i ↦ (isColimitCylinder_comp_iff H _).symm))

/-- The projections preserve all colimits. -/
theorem preservesColimitOf_proj (d : K ⟶ C.diagram.obj (SegalGamma.mk m)) (i : Fin m) :
    PreservesColimitOf (C.projMap i) d := fun k z _ hc ↦ by
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  exact (C.isColimitCylinder_iff_proj (by rw [← hH]; exact H.h₁)).1 hc i

/-- A map into the value at `⟨m⟩` preserves colimits which its components preserve. -/
theorem preservesColimitOf_of_proj {Y : SSet.{u}} {d : K ⟶ Y}
    {g : Y ⟶ C.diagram.obj (SegalGamma.mk m)}
    (h : ∀ i, PreservesColimitOf (g ≫ C.projMap i) d) : PreservesColimitOf g d := fun k z hk hc ↦ by
  obtain ⟨H, hH, -⟩ := hc.exists_homotopy
  refine (C.isColimitCylinder_iff_proj
    (by rw [← Category.assoc, ← hH, H.h₁, const_comp])).2 fun i ↦ ?_
  have := h i k z hk hc
  rwa [← Category.assoc] at this

/-- A diagram in the value at `⟨m⟩` whose components have colimits has a colimit cylinder. -/
theorem exists_isColimitCylinder_of_proj (F : K ⟶ C.diagram.obj (SegalGamma.mk m))
    (h : ∀ i, ∃ η : (coconeSpace_o (F ≫ C.projMap i)) _⦋0⦌, IsColimitCocone_o η) :
    ∃ k z, ι₀ ≫ k = F ∧ IsColimitCylinder k z := by
  have := C.isQuasicategory
  choose η hη using h
  choose H hH using fun i ↦ coconeSpace_o.exists_ofHomotopy_eq (η i)
  let μ : ∀ i, Homotopy (F ≫ (Pi.lift fun i ↦ C.projMap i) ≫ Pi.π _ i) (ι₀ ≫ (H i).h) := fun i ↦
    Homotopy.ofCylinder (Homotopy.constant (F ≫ C.projMap i)).h
      ((Homotopy.constant (F ≫ C.projMap i)).h₀.trans (by rw [Pi.lift_π]))
      ((Homotopy.constant (F ≫ C.projMap i)).h₁.trans (H i).h₀.symm)
  obtain ⟨k, z, hk₀, hk₁, hk⟩ := exists_cylinder_of_pi (C.segal m) F (fun i ↦ (H i).h)
    (fun i ↦ (η i).apex) (fun i ↦ (H i).h₁) μ
    fun i x ↦ isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (F ≫ C.projMap i)).track x) rfl
      (Homotopy.isInvertible_constant (F ≫ C.projMap i) x)
  refine ⟨k, z, hk₀, IsColimitCylinder.of_pi (C.segal m) hk₁ fun i ↦ ?_⟩
  have h' := hk i (𝟙 _) (by
    rw [Category.comp_id]
    exact (isColimitCylinder_iff (H i)).2 (by rw [hH i]; exact hη i))
  rwa [Category.comp_id] at h'

/-- A diagram in the value at `⟨m⟩` whose components have colimits has a colimit. -/
theorem exists_isColimitCocone_of_proj (F : K ⟶ C.diagram.obj (SegalGamma.mk m))
    (h : ∀ i, ∃ η : (coconeSpace_o (F ≫ C.projMap i)) _⦋0⦌, IsColimitCocone_o η) :
    ∃ η : (coconeSpace_o F) _⦋0⦌, IsColimitCocone_o η := by
  obtain ⟨k, z, rfl, hc⟩ := C.exists_isColimitCylinder_of_proj F h
  obtain ⟨H, -, h⟩ := hc.exists_homotopy
  exact ⟨_, h⟩

end Canon.SymmetricMonoidalQuasicategory

namespace Canon.SymmetricMonoidalQuasicategory.IsTensorCocomplete

open SSet

variable {C : SymmetricMonoidalQuasicategory.{u + 1}}

/-- Small diagrams in every value of a cocomplete symmetric monoidal quasicategory have colimit
cylinders. -/
theorem exists_isColimitCylinder_level (hC : C.IsTensorCocomplete) {m : ℕ} {K : SSet.{u}}
    (F : uliftFunctor.{u + 1}.obj K ⟶ C.diagram.obj (SegalGamma.mk m)) :
    ∃ k z, ι₀ ≫ k = F ∧ IsColimitCylinder k z :=
  C.exists_isColimitCylinder_of_proj F fun _ ↦ hC.hasColimit K _

/-- Small diagrams in every value of a cocomplete symmetric monoidal quasicategory have
colimits. -/
theorem exists_isColimitCocone_level (hC : C.IsTensorCocomplete) {m : ℕ} {K : SSet.{u}}
    (F : uliftFunctor.{u + 1}.obj K ⟶ C.diagram.obj (SegalGamma.mk m)) :
    ∃ η : (coconeSpace_o F) _⦋0⦌, IsColimitCocone_o η :=
  C.exists_isColimitCocone_of_proj F fun _ ↦ hC.hasColimit K _

end Canon.SymmetricMonoidalQuasicategory.IsTensorCocomplete
