import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.OuterDiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus

/-!
# The Segal maps in the parameters

The value of an `E_{m+n}`-monoidal quasicategory at outer indices, and that of a symmetric monoidal
one at a finite pointed set, are at each inner index the product of copies of the value at the unit
parameter, up to categorical equivalence.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

variable {m n : ℕ}

open MultiSimplex in
/-- A parameter whose values are, up to categorical equivalence, products of those of an
`E_n`-monoidal quasicategory is one. -/
theorem exists_enMonoidal_of_segal {J : Type} [SmallCategory J]
    {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {a b : J} {I : Type} [Finite I] (f : I → (a ⟶ b))
    (hF : ∀ j k, SSet.Quasicategory ((F.obj j).obj k))
    (hf : ∀ k, SSet.IsCategoricalEquivalence_o (Pi.lift fun i ↦ (F.map (f i)).app k))
    (E : EnMonoidalQuasicategory.{u} n) (hE : E.diagram = F.obj b) :
    ∃ E' : EnMonoidalQuasicategory.{u} n, E'.diagram = F.obj a := by
  refine ⟨⟨F.obj a, hF a, fun k ↦ ?_⟩, rfl⟩
  have hseg := hE ▸ E.segal k
  have := hF a (op k)
  have := hF a (op (one n))
  have := hF b (op (one n))
  have hBk : SSet.Quasicategory (∏ᶜ fun _ : Cell k ↦ (F.obj b).obj (op (one n))) :=
    SSet.quasicategory_of_bijective (SSet.bijective_of_isLimit_fan (productIsProduct _))
      fun _ ↦ ‹_›
  have : SSet.Quasicategory (∏ᶜ fun _ : I ↦ (F.obj b).obj (op k)) :=
    SSet.quasicategory_of_bijective (SSet.bijective_of_isLimit_fan (productIsProduct _))
      fun _ ↦ hF b _
  have : SSet.Quasicategory (∏ᶜ fun _ : I ↦ ∏ᶜ fun _ : Cell k ↦ (F.obj b).obj (op (one n))) :=
    SSet.quasicategory_of_bijective (SSet.bijective_of_isLimit_fan (productIsProduct _))
      fun _ ↦ hBk
  let r : (∏ᶜ fun _ : I ↦ ∏ᶜ fun _ : Cell k ↦ (F.obj b).obj (op (one n))) ⟶
      ∏ᶜ fun _ : I × Cell k ↦ (F.obj b).obj (op (one n)) :=
    Pi.lift fun x ↦ Pi.π _ x.1 ≫ Pi.π _ x.2
  have : IsIso r := ⟨Pi.lift fun i ↦ Pi.lift fun d ↦ Pi.π _ (i, d),
    Pi.hom_ext _ _ fun i ↦ Pi.hom_ext _ _ fun d ↦ by simp [r], Pi.hom_ext _ _ fun x ↦ by simp [r]⟩
  refine SSet.IsCategoricalEquivalence_o.of_piFlatten (fun _ ↦ hF a _) (Equiv.prodComm _ _)
    (c := fun x ↦ (F.map (f x.1)).app (op k) ≫ (F.obj b).map (cellMap x.2).op)
    (fun _ ↦ hf (op (one n))) (fun d i ↦ (F.map (f i)).naturality _) (Eq.mp (congrArg
        SSet.IsCategoricalEquivalence_o
      (Pi.hom_ext _ _ fun x ↦ ?_)) (((hf (op k)).comp (SSet.IsCategoricalEquivalence_o.piMap
        (fun _ ↦ hF b _) (fun _ ↦ hBk) _ fun _ ↦ hseg)).comp_isIso r))
  simp [r]

open MultiSimplex in
/-- The Segal condition in the outer indices: at every inner index the value at `a` is the product
over the cells of `a` of the values at the unit outer index. -/
theorem EnMonoidalQuasicategory.segal_outerDiagram (C : EnMonoidalQuasicategory.{u} (m + n))
    (a : MultiSimplex m) (k : (MultiSimplex n)ᵒᵖ) :
    SSet.IsCategoricalEquivalence_o (Pi.lift fun c : Cell a ↦
      (C.outerDiagram.map (cellMap c).op).app k) := by
  obtain ⟨D, hD⟩ := C.exists_underlying
  have h1 := hD ▸ D.segal k.unop
  have : SSet.Quasicategory ((C.outerDiagram.obj (op (one m))).obj (op (one n))) :=
    C.isQuasicategory _
  have : SSet.Quasicategory ((C.outerDiagram.obj (op a)).obj k) := C.isQuasicategory _
  refine SSet.IsCategoricalEquivalence_o.of_piFlatten (fun _ ↦ C.isQuasicategory _) (Equiv.refl _)
    (fun _ ↦ h1) (fun c d ↦ ?_) (segal_join C a k.unop (Equiv.refl _))
  refine (C.diagram.map_comp _ _).symm.trans (congrArg C.diagram.map ?_)
  refine ((joinIndex m n).op.map_comp (X := op (a, k.unop)) (Y := op (one m, k.unop))
    (Z := op (one m, one n)) (CategoryTheory.Prod.mkHom (cellMap c) (𝟙 _)).op
    (CategoryTheory.Prod.mkHom (𝟙 _) (cellMap d)).op).symm.trans ?_
  exact congrArg (fun f : (one m, one n) ⟶ (a, k.unop) ↦ ((joinIndex m n).map f).op)
    (Prod.ext (Category.id_comp _) (Category.comp_id _))

/-- Followed by the projection at a point of the second factor, the projection at a point of the
first factor of a smash product is the projection at the pair. -/
theorem SegalGamma.smash_map_proj_comp_proj {N : ℕ} (β : Fin m) (γ : Fin (1 * N)) :
    SegalGamma.smash.map (X := (SegalGamma.mk m, SegalGamma.mk N))
        (Y := (SegalGamma.mk 1, SegalGamma.mk N)) (SegalGamma.proj m β, 𝟙 _) ≫
      SegalGamma.proj (1 * N) γ =
      SegalGamma.proj (m * N) (finProdFinEquiv (β, (finProdFinEquiv.symm γ).2)) := by
  refine SegalGamma.Hom.ext (funext fun x ↦ ?_)
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨z, c⟩, rfl⟩ := finProdFinEquiv.surjective γ
  obtain rfl : z = 0 := Subsingleton.elim _ _
  change (((SegalGamma.proj m β).toFun (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1).bind
    fun i ↦ (some (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2).map fun j ↦
      finProdFinEquiv (i, j)).bind
        (SegalGamma.proj (1 * N) (finProdFinEquiv ((0 : Fin 1), c))).toFun = _
  by_cases ha : a = β <;> simp [SegalGamma.proj, ha]

/-- The Segal condition in the finite pointed sets: at every index the value at `⟨m⟩` of the
diagrams of powers is the product of copies of the value at `⟨1⟩`. -/
theorem SymmetricMonoidalQuasicategory.segal_gridDiagram (S : SymmetricMonoidalQuasicategory.{u})
    (m : ℕ) (k : (MultiSimplex n)ᵒᵖ) :
    SSet.IsCategoricalEquivalence_o (Pi.lift fun β : Fin m ↦
      ((S.gridDiagram n).map (SegalGamma.proj m β)).app k) := by
  let N := ∏ i, (k.unop i).len
  have := S.isQuasicategory (SegalGamma.mk 1)
  have : SSet.Quasicategory (((S.gridDiagram n).obj (SegalGamma.mk m)).obj k) := S.isQuasicategory _
  let e : Fin m × Fin (1 * N) ≃ Fin (m * N) :=
    ((Equiv.refl _).prodCongr (finProdFinEquiv.symm.trans (Equiv.uniqueProd _ _))).trans
      finProdFinEquiv
  refine SSet.IsCategoricalEquivalence_o.of_piFlatten (fun _ ↦ S.isQuasicategory _) e
    (fun _ ↦ S.segal (1 * N)) (fun β γ ↦ ?_) (S.segal (m * N))
  refine (S.diagram.map_comp _ _).symm.trans (congrArg S.diagram.map ?_)
  have h : (SegalGamma.ofSimplices n).map (𝟙 k) = 𝟙 _ := (SegalGamma.ofSimplices n).map_id k
  refine Eq.trans ?_ (SegalGamma.smash_map_proj_comp_proj β γ)
  exact congrArg (fun g ↦ SegalGamma.smash.map (X := (SegalGamma.mk m, SegalGamma.mk N))
    (Y := (SegalGamma.mk 1, SegalGamma.mk N)) (SegalGamma.proj m β, g) ≫ SegalGamma.proj _ γ) h

end Canon
