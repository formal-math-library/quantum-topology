import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.MainEquivalence.Deformations.CoefficientTraces

/-!
# Traces of sections that raise a filtration

Let `W` be a tensor functor on the representations of an affine group, for instance the objects
associated to a torsor.  For a map of representations `N ⊗ V ⟶ V'` a section of `W N` gives a map
`W V ⟶ W V'`.  If it raises a finite filtration of `V = V'` by subrepresentations, then its
composite with each natural map with coefficients has trace zero.

## Main definitions and results

* `SatakeTheory.MainEquivalence.sectionMap`: the map of a section.
* `SatakeTheory.MainEquivalence.coefficientTrace_sectionMap_eq_zero`: the trace.
-/

noncomputable section

universe u

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

namespace FDComod

variable {k A : Type u} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]

/-- A map with values in a stable subspace factors through it. -/
theorem exists_comp_ofStableι_eq {M N : FDComod k A} {W : Submodule k N}
    (hW : ∀ φ : A →ₗ[k] k, ∀ w ∈ W, act φ N w ∈ W) (f : M ⟶ N)
    (hf : ∀ m, Hom.toLinearMap f m ∈ W) :
    ∃ g : M ⟶ ofStable N W hW, g ≫ ofStableι N W hW = f := by
  let g : M →ₗ[k] W := (Hom.toLinearMap f).codRestrict W hf
  refine ⟨ofHom (N := ofStable N W hW) g (mem_homSubmodule_of_forall_act_comm
    (N := ofStable N W hW) g fun φ => LinearMap.ext fun m => Subtype.ext ?_), hom_ext rfl⟩
  refine (LinearMap.congr_fun (act_comm φ f) m).trans ?_
  exact (LinearMap.congr_fun (act_comm φ (ofStableι N W hW)) (g m)).symm

end FDComod

namespace SatakeTheory.MainEquivalence

section Section

variable {B C : Type*} [Category* B] [MonoidalCategory B] [Category* C] [MonoidalCategory C]
  {W : B ⥤ C} [W.LaxMonoidal] {N : B} (s : 𝟙_ C ⟶ W.obj N)

/-- The map given by a section of an associated object. -/
def sectionMap {V V' : B} (t : N ⊗ V ⟶ V') : W.obj V ⟶ W.obj V' :=
  (λ_ _).inv ≫ s ▷ W.obj V ≫ μ W N V ≫ W.map t

/-- A section after a map. -/
@[reassoc]
theorem map_comp_sectionMap {U V V' : B} (g : U ⟶ V) (t : N ⊗ V ⟶ V') :
    W.map g ≫ sectionMap s t = sectionMap s (N ◁ g ≫ t) := by
  rw [sectionMap, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, μ_natural_right_assoc,
    ← W.map_comp, sectionMap]

/-- A map after a section. -/
@[reassoc]
theorem sectionMap_comp_map {V V' U : B} (t : N ⊗ V ⟶ V') (h : V' ⟶ U) :
    sectionMap s t ≫ W.map h = sectionMap s (t ≫ h) := by
  simp [sectionMap]

end Section

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A] {C : Type*} [Category* C]
  [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C]
  {W : FDComod.{u, u} k A ⥤ C} [W.Monoidal] [W.PreservesZeroMorphisms]

/-- **Sections that raise a finite filtration have trace zero** after natural maps with
coefficients. -/
theorem coefficientTrace_sectionMap_eq_zero {L : C} (x : W ⟶ W ⋙ tensorRight L) {N V : FDComod k A}
    (s : 𝟙_ C ⟶ W.obj N) (t : N ⊗ V ⟶ V) {F : ℕ → Submodule k V}
    (hF : ∀ i (f : A →ₗ[k] k), ∀ v ∈ F i, FDComod.act f V v ∈ F i) (hanti : Antitone F)
    (h₀ : F 0 = ⊤) {n : ℕ} (hn : F n = ⊥)
    (ht : ∀ i (y : N), ∀ v ∈ F i, FDComod.Hom.toLinearMap t (y ⊗ₜ[k] v) ∈ F (i + 1))
    (Y : C) [ExactPairing (W.obj V) Y] :
    coefficientTrace Y (sectionMap s t ≫ x.app V) = 0 := by
  let G (i : ℕ) : FDComod k A := FDComod.ofStable V (F i) (hF i)
  let ι (i : ℕ) : G i ⟶ V := FDComod.ofStableι V (F i) (hF i)
  have hι (i : ℕ) : Mono (ι i) := FDComod.mono_of_injective Subtype.val_injective
  choose j hj using fun i => FDComod.exists_comp_ofStableι_eq (hF i) (ι (i + 1))
    fun v => hanti i.le_succ v.2
  choose a ha using fun i => FDComod.exists_comp_ofStableι_eq (hF (i + 1)) (N ◁ ι i ≫ t)
    fun z => by
      let z' : N ⊗[k] F i := z
      change FDComod.Hom.toLinearMap t ((F i).subtype.lTensor N z') ∈ F (i + 1)
      induction z' using TensorProduct.induction_on with
      | zero => simp
      | add z z' h h' => rw [map_add, map_add]; exact add_mem h h'
      | tmul y v => exact ht i y v v.2
  have haj (i : ℕ) : N ◁ j i ≫ a i = a (i + 1) ≫ j (i + 1) := by
    rw [← cancel_mono (ι (i + 1)), assoc, assoc, ha, hj, ha, ← whiskerLeft_comp_assoc, hj]
  have han : a n = 0 := FDComod.hom_ext (LinearMap.ext fun z => Subtype.ext
    ((Submodule.mem_bot k).1 (hn ▸ hanti n.le_succ (FDComod.Hom.toLinearMap (a n) z).2)))
  have (i : ℕ) : HasRightDual (G i) := (FDComod.nonempty_hasRightDual (G i)).some
  have (i : ℕ) := Functor.Monoidal.mapExactPairing W (G i) (G i)ᘁ
  have h := coefficientTrace_eq_zero_of_filtration (F' := fun i => W.obj (G i)ᘁ)
    (j := fun i => W.map (j i)) (b := fun i => sectionMap s (a i)) (x := fun i => x.app (G i))
    (n := n) (fun i => by rw [map_comp_sectionMap, sectionMap_comp_map, haj])
    (fun i => x.naturality (j i)) (by simp [sectionMap, han])
  have : IsIso (ι 0) := (FDComod.isIso_iff_bijective_toLinearMap _).2
    ⟨Subtype.val_injective, fun v => ⟨⟨v, h₀ ▸ Submodule.mem_top⟩, rfl⟩⟩
  refine (coefficientTrace_eq_of_iso _ Y (W.mapIso (asIso (ι 0))) ?_).symm.trans h
  have hx : x.app (G 0) ≫ W.map (ι 0) ▷ L = W.map (ι 0) ≫ x.app V := (x.naturality (ι 0)).symm
  rw [Functor.mapIso_hom, asIso_hom, assoc, assoc, hx, ← W.map_comp_assoc, hj,
    sectionMap_comp_map_assoc, map_comp_sectionMap_assoc, ha]

end SatakeTheory.MainEquivalence

end
