import Canon.Lemmas.StatementNotions.EtaleCohomology.Cartan.Acyclic
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafOfModules
import Canon.Lemmas.WebsterWilliamson.GaloisDescent.Invariants

/-!
# Coinduced Weil sheaves

Let `W` be a Weil sheaf on a quotient stack over a finite field. The functions from the integers to
the sections of `W` form a Weil sheaf, where the Frobenius automorphism also translates the
integers. It contains `W`, and the difference of the Frobenius automorphism and the identity is
surjective on its sections.

## Main definitions

* `WebsterWilliamson.QuotientStack.coinduced W`: the coinduced Weil sheaf.
* `WebsterWilliamson.QuotientStack.toCoinduced W`: the map from `W` to it.
-/

open CategoryTheory Opposite StatementNotions.EtaleCohomology

noncomputable section

/-- A sequence over the integers is given by a value and a bijection for each step. -/
theorem Int.exists_forall_add_one_eq {M : Type*} (a : M) (f : ℤ → Equiv.Perm M) :
    ∃ x : ℤ → M, ∀ i, x (i + 1) = f i (x i) := by
  let u (n : ℕ) : M := Nat.rec a (fun n ↦ f n) n
  let v (n : ℕ) : M := Nat.rec a (fun n ↦ (f (-(n + 1))).symm) n
  refine ⟨fun i ↦ Int.casesOn i u fun n ↦ v (n + 1), ?_⟩
  rintro (n | _ | n)
  · rfl
  · exact ((f (-1)).apply_symm_apply a).symm
  · have h : (-((n + 1 : ℕ) + 1) : ℤ) = .negSucc (n + 1) := (Int.negSucc_eq _).symm
    change v (n + 1) = f (.negSucc (n + 1)) ((f (-((n + 1 : ℕ) + 1))).symm (v (n + 1)))
    rw [h, Equiv.apply_symm_apply]

namespace WebsterWilliamson.QuotientStack

open LisseEtale Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- The presheaf of the functions from the integers to the sections of a presheaf. -/
def coinducedPresheaf (W : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R) : (Chart S F)ᵒᵖ ⥤ ModuleCat.{0} R where
  obj P := .of R (ℤ → W.obj P)
  map f := ModuleCat.ofHom (LinearMap.pi fun i ↦ (W.map f).hom ∘ₗ LinearMap.proj (i + f.unop.power))
  map_id P := ModuleCat.hom_ext (LinearMap.ext fun (x : ℤ → W.obj P) ↦ funext fun i ↦
    (congr($(W.map_id P) (x (i + 0)))).trans (congrArg x (add_zero i)))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun (x : ℤ → W.obj _) ↦ funext fun i ↦
    (congr($(W.map_comp f g) (x _))).trans (congrArg (fun j ↦ W.map g (W.map f (x j)))
      (add_assoc i g.unop.power f.unop.power).symm))

attribute [local instance] hasSheafCompose_forget in
theorem isSheaf_coinducedPresheaf (W : WeilSheaf S F R) :
    Presheaf.IsSheaf (etaleTopology S F) (coinducedPresheaf W.obj) := by
  have hW := (isSheaf_iff_isSheaf_of_type _ _).1
    (GrothendieckTopology.HasSheafCompose.isSheaf (F := forget (ModuleCat.{0} R)) W.obj W.property)
  refine isSheaf_of_isSheaf_forget fun P T hT x hx ↦ ?_
  let x' {Q : Chart S F} (f : Q ⟶ P) (hf : T f) : ℤ → W.obj.obj (op Q) := x f hf
  have key (i : ℤ) := hW T hT (fun Q f hf ↦ x' f hf (i - f.power))
    fun Q₁ Q₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ h ↦ by
      have e₁ : i - (g₁ ≫ f₁).power + g₁.power = i - f₁.power := by
        rw [Chart.power_comp, sub_add_eq_sub_sub_swap, sub_add_cancel]
      have e₂ : i - (g₁ ≫ f₁).power + g₂.power = i - f₂.power := by
        rw [h, Chart.power_comp, sub_add_eq_sub_sub_swap, sub_add_cancel]
      refine (congrArg (fun j ↦ W.obj.map g₁.op (x' f₁ hf₁ j)) e₁).symm.trans
        (Eq.trans ?_ (congrArg (fun j ↦ W.obj.map g₂.op (x' f₂ hf₂ j)) e₂))
      exact congrFun (hx g₁ g₂ hf₁ hf₂ h) (i - (g₁ ≫ f₁).power)
  choose y hy hy' using key
  refine ⟨y, fun Q f hf ↦ funext fun i ↦ (hy (i + f.power) f hf).trans
    (congrArg (x' f hf) (add_sub_cancel_right i f.power)), fun z hz ↦ funext fun i ↦
      hy' i _ fun Q f hf ↦ ?_⟩
  let z' : ℤ → W.obj.obj (op P) := z
  refine (congrArg (fun j ↦ W.obj.map f.op (z' j)) (sub_add_cancel i f.power)).symm.trans ?_
  exact congrFun (hz f hf) (i - f.power)

/-- The Weil sheaf of the functions from the integers to the sections of a Weil sheaf, where the
Frobenius automorphism also translates the integers. -/
def coinduced (W : WeilSheaf S F R) : WeilSheaf S F R :=
  ⟨coinducedPresheaf W.obj, isSheaf_coinducedPresheaf W⟩

/-- A section of a Weil sheaf as a constant function. -/
def toCoinduced (W : WeilSheaf S F R) : W ⟶ coinduced W :=
  ⟨{ app _ := ModuleCat.ofHom (LinearMap.pi fun _ ↦ LinearMap.id)
     naturality _ _ _ := rfl }⟩

theorem toCoinduced_injective (W : WeilSheaf S F R) (P : (Chart S F)ᵒᵖ) :
    Function.Injective ((toCoinduced W).hom.app P) :=
  fun _ _ h ↦ congrFun h 0

/-- The difference of the Frobenius automorphism and the identity is surjective on the sections of a
coinduced Weil sheaf. -/
theorem exists_map_sub_eq (W : WeilSheaf S F R) {P : Chart S F} {φ φ' : P ⟶ P} (h : φ.power = 1)
    (h₁ : φ ≫ φ' = 𝟙 P) (h₂ : φ' ≫ φ = 𝟙 P) (s : (coinduced W).obj.obj (op P)) :
    ∃ x, (coinduced W).obj.map φ.op x - x = s := by
  let s' : ℤ → W.obj.obj (op P) := s
  let e : W.obj.obj (op P) ≃ W.obj.obj (op P) :=
    ⟨W.obj.map φ'.op, W.obj.map φ.op, fun x ↦ by
      rw [← ModuleCat.comp_apply, ← W.obj.map_comp, ← op_comp, h₁, op_id, W.obj.map_id]
      rfl, fun x ↦ by
      rw [← ModuleCat.comp_apply, ← W.obj.map_comp, ← op_comp, h₂, op_id, W.obj.map_id]
      rfl⟩
  obtain ⟨x, hx⟩ := Int.exists_forall_add_one_eq (0 : W.obj.obj (op P))
    fun i ↦ (Equiv.addLeft (s' i)).trans e
  refine ⟨x, funext fun i ↦ sub_eq_iff_eq_add.2 ?_⟩
  refine (congrArg (fun j ↦ W.obj.map φ.op (x (i + j))) h).trans ?_
  exact (congrArg (W.obj.map φ.op) (hx i)).trans (e.symm_apply_apply _)

end WebsterWilliamson.QuotientStack
