import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.Supplements.PresentableMorita.Duals.ModulePoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.Partitions
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.Pointing

/-!
# The objects over the words of a module

An object over a word `(1, …, 1, 2)` of a module consists of one over the word `(1, …, 1)` of the
algebra and one over its last letter.

## Main results

* `Supplements.PrLModel.isEquivalence_pi_of_rho`: the objects of a family are the families of
  objects of its members.
* `Supplements.isPartition_modulePart`: the letters of a word of a module.
* `Supplements.isEquivalence_lift_modulePart`: the objects over a word of a module.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DeltaN

noncomputable section

namespace Supplements

/-- **The objects of a family of presentable infinity-categories** are the families of objects of
its members. -/
theorem PrLModel.isEquivalence_pi_of_rho (S : PrLModel) {n : ℕ} {x : S.V _⦋0⦌}
    (hx : S.proj.app _ x = NFin.pt n) {y : Fin n → S.V _⦋0⦌} (a : ∀ i, Edge x (y i))
    (ha : ∀ i, IsCoCartesianEdge S.proj (a i).edge)
    (hr : ∀ i, S.proj.app _ (a i).edge = (NFin.rho n i).edge)
    {F : ∀ i, (fibre S.totalProj x : SSet.{1}) ⟶ fibre S.totalProj (y i)}
    (hF : ∀ i, IsAssociatedFunctor S.totalProj (a i) (F i)) :
    InfinityCat.IsEquivalence (Pi.lift F) := by
  have hp {d} (z : S.V.obj d) : PrLTensor.proj.app _ (S.toPrL.app _ ⟨z⟩) =
      NFin.ofULift.app _ ⟨S.proj.app _ z⟩ :=
    ConcreteCategory.congr_hom (congr_app S.comp_proj _) ⟨z⟩
  obtain ⟨hs, hE⟩ := isSymmetricMonoidal_ulift_of_prLTensor
    S.isSymmetricMonoidal.isCoCartesianFibration S.isEquivalence S.comp_proj
  have hr' := FurtherNotions.LinearPresentable.isSymmetricMonoidal_prLTensor.{0}
  obtain ⟨-, hc, -⟩ := CatTransfer.exists_inverse_preserving hs.isCoCartesianFibration
    hr'.isCoCartesianFibration hE
  have h₀ := PrLTensor.isEquivalence_pi_functor_of_rho (Equiv.refl (Fin n))
    (x := S.toPrL.app _ ⟨x⟩) ((hp x).trans ((congrArg (fun z => NFin.ofULift.app _ ⟨z⟩) hx).trans
      (ComposableArrows.ext₀ rfl))) (fun i => (Ulift.edgeUp (a i)).map S.toPrL)
    (fun i => hc _ ((isCoCartesianEdge_ulift_comp_iff S.proj NFin.uliftIso (a i).edge).2 (ha i)))
    fun i => (hp _).trans ((congrArg (fun z => NFin.ofULift.app _ ⟨z⟩) (hr i)).trans
      (NFin.rho_edge_ulift.{2, 1} n i).symm)
  have hD : S.categories = S.toPrL ≫ FurtherTheory.opValue := rfl
  exact isEquivalence_pi_lift_of_functor S.categories a (isEquivalence_pi_functor_congr
    (by rw [hD]; rfl) (fun i => by rw [hD]; rfl) h₀) hF

/-- Functors that are jointly an equivalence to a product of two. -/
theorem isEquivalence_lift_of_pi {X : SSet.{u}} {Y : Bool → SSet.{u}} {T : ∀ b, X ⟶ Y b}
    (h : InfinityCat.IsEquivalence (Pi.lift T)) :
    InfinityCat.IsEquivalence (lift (T false) (T true)) := by
  let i : ∏ᶜ Y ≅ Y false ⊗ Y true :=
    { hom := lift (Pi.π Y false) (Pi.π Y true)
      inv := Pi.lift fun b => match b with
        | false => fst _ _
        | true => snd _ _
      hom_inv_id := Pi.hom_ext _ _ fun b => by cases b <;> simp
      inv_hom_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp) }
  have e := h.iso_comp_iso (Iso.refl _) i
  rwa [Iso.refl_hom, Category.id_comp, show Pi.lift T ≫ i.hom = lift (T false) (T true) by
    simp [i]] at e

/-- The two parts of a word of a module: the letters of the algebra, and the last letter. -/
abbrev modulePartWord (n : ℕ) (b : Bool) : DeltaN.{1} 1 :=
  DeltaN.of fun _ => match b with
    | false => ⦋n⦌
    | true => ⦋1⦌

/-- The inclusions of the two parts. -/
abbrev modulePart (n : ℕ) (b : Bool) :
    modulePartWord n b ⟶ DeltaN.of fun _ : Fin 1 => ⦋n + 1⦌ :=
  fun _ => match b with
    | false => SimplexCategory.δ (Fin.last _)
    | true => addLast.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n))

/-- The letters of the parts, as letters of the word. -/
def modulePartLetter (n : ℕ) (b : Bool) :
    Fin ((modulePartWord n b).shape 0).len → Fin (n + 1) :=
  match b with
    | false => Fin.castSucc
    | true => fun _ => Fin.last n

/-- Each letter of the word is in one of the parts. -/
theorem existsUnique_modulePartLetter (n : ℕ) (i : Fin (n + 1)) :
    ∃! z : Σ b, Fin ((modulePartWord n b).shape 0).len, i = modulePartLetter n z.1 z.2 := by
  induction i using Fin.lastCases with
  | last =>
    refine ⟨⟨true, (0 : Fin 1)⟩, rfl, fun ⟨b, d⟩ h => ?_⟩
    cases b with
    | false => exact absurd h (Fin.castSucc_lt_last d).ne'
    | true => exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))
  | cast i =>
    refine ⟨⟨false, i⟩, rfl, fun ⟨b, d⟩ h => ?_⟩
    cases b with
    | false => exact Sigma.ext rfl (heq_of_eq (Fin.castSucc_injective _ h).symm)
    | true => exact absurd h (Fin.castSucc_lt_last i).ne

/-- The pointed maps of the inclusions of the parts. -/
theorem cut_map_modulePart (n : ℕ) (b : Bool)
    (c : Cell (DeltaN.of.{1} fun _ : Fin 1 => ⦋n + 1⦌).shape)
    (d : Cell (modulePartWord n b).shape) :
    (DeltaN.cut 1).map (modulePart n b).op
      (cellEquiv (DeltaN.of.{1} fun _ : Fin 1 => ⦋n + 1⦌).shape c) =
        some (cellEquiv (modulePartWord n b).shape d) ↔
      c 0 = modulePartLetter n b (d 0) := by
  refine (cut_map_eq_some_iff (modulePart n b) c d).trans ?_
  rw [Fin.forall_fin_one]
  cases b with
  | false =>
    have h (x : Fin (n + 1)) : ((modulePart n false 0).toOrderHom x : Fin (n + 2)) = x.castSucc :=
      Fin.succAbove_last_apply x
    refine (and_congr (by rw [h]) (by rw [h])).trans ?_
    rw [modulePartLetter, Fin.ext_iff, Fin.le_def, Fin.le_def]
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  | true =>
    obtain h₀ : d 0 = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have h₁ : ((modulePart n true 0).toOrderHom (0 : Fin 2) : Fin (n + 2)) =
        (Fin.last n).castSucc := addLastFun_castSucc (m := 1) (fun _ => Fin.last n) 0
    have h₂ : ((modulePart n true 0).toOrderHom (1 : Fin 2) : Fin (n + 2)) = Fin.last (n + 1) :=
      addLastFun_last (m := 1) fun _ => Fin.last n
    rw [h₀]
    refine (and_congr (c := (Fin.last n).castSucc ≤ (c 0).castSucc)
      (d := (c 0).succ ≤ Fin.last (n + 1)) (iff_of_eq (congrArg (· ≤ _) h₁))
      (iff_of_eq (congrArg (_ ≤ ·) h₂))).trans ?_
    rw [modulePartLetter, Fin.castSucc_le_castSucc_iff, Fin.last_le_iff]
    exact and_iff_left (Fin.le_last _)

/-- **The letters of a word of a module** are those of its two parts. -/
theorem isPartition_modulePart (n : ℕ) :
    IsPartition (m := numCells (DeltaN.of.{1} fun _ : Fin 1 => ⦋n + 1⦌).shape)
      (n := fun b => numCells (modulePartWord n b).shape)
      fun b => (DeltaN.cut 1).map (modulePart n b).op := by
  have hc {I : Fin 1 → SimplexCategory} {c c' : Cell I} (h : c 0 = c' 0) : c = c' :=
    funext fun k => by obtain rfl : k = 0 := Subsingleton.elim _ _; exact h
  refine ⟨fun ⟨b, z⟩ => ?_, fun x => ?_⟩
  · obtain ⟨d, rfl⟩ := (cellEquiv _).surjective z
    refine ⟨cellEquiv _ fun _ => modulePartLetter n b (d 0), (cut_map_modulePart n b _ d).2 rfl,
      fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := (cellEquiv _).surjective x
    exact congrArg _ (hc ((cut_map_modulePart n b c d).1 hx))
  · obtain ⟨c, rfl⟩ := (cellEquiv _).surjective x
    obtain ⟨⟨b, i⟩, h, h'⟩ := existsUnique_modulePartLetter n (c 0)
    refine ⟨⟨b, cellEquiv _ fun k => (Subsingleton.elim 0 k : (0 : Fin 1) = k) ▸ i⟩,
      (cut_map_modulePart n b c _).2 h, fun ⟨b', z⟩ hz => ?_⟩
    obtain ⟨d, rfl⟩ := (cellEquiv _).surjective z
    have := h' ⟨b', d 0⟩ ((cut_map_modulePart n b' c d).1 hz)
    obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1 this
    exact Sigma.ext rfl (heq_of_eq (congrArg (cellEquiv (modulePartWord n b').shape)
      (hc (eq_of_heq h₂))))

/-- The inclusions of the parts are inert. -/
theorem isInert_modulePart (n : ℕ) (b : Bool) : DeltaN.IsInert (modulePart n b) := fun k i => by
  cases b with
  | false =>
    have h (x : Fin (n + 1)) : ((modulePart n false k).toOrderHom x : Fin (n + 2)) = x.castSucc :=
      Fin.succAbove_last_apply x
    exact (congrArg Fin.val (h i)).trans ((Nat.zero_add _).symm.trans
      (congrArg (· + (i : ℕ)) (congrArg Fin.val (h 0)).symm))
  | true =>
    have h₀ : ((modulePart n true k).toOrderHom (0 : Fin 2) : Fin (n + 2)) =
        (Fin.last n).castSucc := addLastFun_castSucc (m := 1) (fun _ => Fin.last n) 0
    have h₁ : ((modulePart n true k).toOrderHom (1 : Fin 2) : Fin (n + 2)) = Fin.last (n + 1) :=
      addLastFun_last (m := 1) fun _ => Fin.last n
    have h (i : Fin 2) : (((modulePart n true k).toOrderHom i : Fin (n + 2)) : ℕ) = n + i := by
      fin_cases i
      · exact congrArg Fin.val h₀
      · exact congrArg Fin.val h₁
    exact (h i).trans (congrArg (· + (i : ℕ)) (h 0).symm)

variable {S : PrLModel} {Φ : NDelta.over.{1} DeltaN.two ⟶ S.V}

/-- The values of an algebra lie over the cut functor. -/
theorem proj_app_mk₁ (hΦ : IsWordAlgebra S.proj Φ) {U U' : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ}
    (φ : U ⟶ U') : S.proj.app _ (Φ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
      (nerve.edgeMk ((DeltaN.cut 1).map ((Over.forget _).op.map φ))).edge := by
  have h : (NDelta.overProj.{1} DeltaN.two ≫ NDelta.cut 1).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      ComposableArrows.mk₁ ((DeltaN.cut 1).map ((Over.forget _).op.map φ)) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [← hΦ.comp_eq] at h
  exact h

/-- **The objects over a word of a module** are those over the word of the algebra, with an object
over the last letter. -/
theorem isEquivalence_lift_modulePart (hΦ : IsWordAlgebra S.proj Φ) (n : ℕ) {x y₀ y₁ : S.V _⦋0⦌}
    {α : Edge x y₀} {β : Edge x y₁}
    (hα : α.edge = Φ.app (op ⦋1⦌) (ComposableArrows.mk₁
      (moduleToAlgebra.{1}.app (HomotopyAction.ordinal n))))
    (hβ : β.edge = Φ.app (op ⦋1⦌) (ComposableArrows.mk₁
      (moduleWords.{1}.map (HomotopyAction.vertexHom n (Fin.last n)))))
    {T₀ : (fibre S.totalProj x : SSet.{1}) ⟶ fibre S.totalProj y₀}
    {T₁ : (fibre S.totalProj x : SSet.{1}) ⟶ fibre S.totalProj y₁}
    (h₀ : IsAssociatedFunctor S.totalProj α T₀) (h₁ : IsAssociatedFunctor S.totalProj β T₁) :
    InfinityCat.IsEquivalence (lift T₀ T₁) := by
  have hq := S.isSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have : Quasicategory S.V := quasicategory_of_innerFibration S.proj
  have hα' := (congrArg (S.proj.app (op ⦋1⦌)) hα).trans (proj_app_mk₁ hΦ _)
  have hβ' := (congrArg (S.proj.app (op ⦋1⦌)) hβ).trans (proj_app_mk₁ hΦ _)
  let y : Bool → S.V _⦋0⦌ := fun b => match b with
    | false => y₀
    | true => y₁
  let e : ∀ b, Edge x (y b) := fun b => match b with
    | false => α
    | true => β
  let T : ∀ b, (fibre S.totalProj x : SSet.{1}) ⟶ fibre S.totalProj (y b) := fun b => match b with
    | false => T₀
    | true => T₁
  refine isEquivalence_lift_of_pi (T := T) ?_
  refine isEquivalence_pi_of_isPartition (q := S.proj) (f := 𝟙 S.V) (w := S.totalProj)
    (isCoCartesianFibration_catElementsProj _)
    (fun hx _ a ha hr _ hF => S.isEquivalence_pi_of_rho hx a ha hr hF) hq (isPartition_modulePart n)
    (x := x) ?_ (y := y) e (fun b => ?_) (fun b => ?_) T fun b => ?_
  · rw [← α.src_eq]
    exact (δ_naturality_apply S.proj 1 α.edge).trans ((congrArg (NFin.δ 1) hα').trans
      (nerve.edgeMk _).src_eq)
  · cases b with
    | false =>
      refine (congrArg (IsCoCartesianEdge S.proj) hα).mpr (hΦ.isCoCartesianEdge _ ?_)
      exact isInert_modulePart n false
    | true =>
      refine (congrArg (IsCoCartesianEdge S.proj) hβ).mpr (hΦ.isCoCartesianEdge _ ?_)
      exact isInert_modulePart n true
  · cases b with
    | false => exact hα'
    | true => exact hβ'
  · cases b with
    | false => exact h₀
    | true => exact h₁

end Supplements

end
