/-
Functionals on the states of a surface given by the sphere value of a band inside a spine.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutValue
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.EdgeErasure
import Canon.Lemmas.StringNet.ExtendedCylinderUnit
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The functionals of a band

A band shape records what a spine looks like from its band, whatever the cells inside it: the
order of the rim, the signs of its sides, the colours of the discs and their sides.  In a
decomposition with this band, a vertex in the root cells and functionals of the disc vertices,
both for every labelling of the rim, give a functional on the states: the weight of the edges and
vertices inside, times the scalar of the ordinary 2-cells, times the values of the disc vertices.

## Main definitions

* `BandShape`, `BandShape.discObj`, `BandShape.rootObj`: shapes and their words.
* `IsBandIn`: a decomposition has a band of the shape.
* `IsBandIn.bandFunctional`: the functional.

## Main results

* `IsBandIn.bandFunctional_tprod`: its value.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (discHollow discWord_of_eq_none)
open scoped TensorProduct

/-- What a spine looks like from its band. -/
structure BandShape (C : Type u) [Category.{v} C] [MonoidalCategory C] (Rm : Type t)
    (ι : Type*) where
  /-- The order of the rim. -/
  next : Equiv.Perm Rm
  /-- The signs of the reversed sides of the rim. -/
  sign : Rm → Bool
  /-- The colours of the discs. -/
  colour : ι → Center C
  /-- The sides of the discs. -/
  side : ι → List Rm

namespace BandShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Rm : Type t} {ι : Type*} (S : BandShape C Rm ι) (lam : Rm → C)

/-- The word of a disc. -/
abbrev discObj (i : ι) : C :=
  discWord (some (S.colour i)) (listObj (fun b => signed (S.sign b) (lam b)) (S.side i))

/-- The word of a root cell. -/
abbrev rootObj (q : Quotient (Equiv.Perm.SameCycle.setoid S.next)) : C :=
  listObj (fun b => signed (S.sign b) (lam b))
    (List.iterate S.next q.out (Function.minimalPeriod S.next q.out))

end BandShape

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {Rm : Type t} {ι : Type*} {S : BandShape C Rm ι}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : ι → F}

/-- The decomposition has, inside the spine `Γ`, a band of the shape `S`: it consists of the
ordinary 2-cells, and the discs are the other 2-cells. -/
structure IsBandIn (S : BandShape C Rm ι) (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C)) (Γ : Set E)
    (j : Rm → D) (disc : ι → F) : Prop where
  cutRim : IsCutRim M {f | Y f = none} Γ j S.next
  sign_eq : ∀ b, o.1 (M.flip (j b)) = S.sign b
  disc_injective : Function.Injective disc
  colour_eq : ∀ i, Y (disc i) = some (S.colour i)
  exists_disc : ∀ f, Y f ≠ none → ∃ i, disc i = f
  side_eq : ∀ i, (S.side i).map (fun b => M.flip (j b)) = walk M (base.1 (disc i))

/-- The colours of the rim. -/
abbrev rimColour (M : CombinatorialMapB D V E F) (j : Rm → D) (X : E → C) (b : Rm) : C :=
  X (M.edge (M.flip (j b)))

namespace IsBandIn

variable (h : IsBandIn S M o base Y Γ j disc)

include h

omit [Preadditive C] [PivotalCategoryB C] in
theorem discObj_eq (X : E → C) (i : ι) :
    discWord (Y (disc i)) (boundaryWord M o base.1 X (disc i)) =
      S.discObj (rimColour M j X) i :=
  congrArg₂ discWord (h.colour_eq i) (listObj_eq_of_map (P := leg M o X)
    (fun b => by simp only [leg, h.sign_eq]) (h.side_eq i)).symm

variable [Finite Rm]

omit [Preadditive C] [PivotalCategoryB C] in
theorem rootObj_eq (X : E → C) (q : Quotient (Equiv.Perm.SameCycle.setoid S.next)) :
    S.rootObj (rimColour M j X) q = h.cutRim.rootWord o base X q := by
  refine listObj_eq_of_map (ι := Sum.inr) (fun b => ?_) (h.cutRim.map_walk_root q.out).symm
  show signed (S.sign b) _ = signed (o.1 (M.flip (j b))) _
  rw [h.sign_eq]
  rfl

end IsBandIn

open Classical in
/-- The vertices on the band are linear in the vertex of each 2-cell. -/
theorem IsCutRim.cutScalar_update_add {A : Set F} {ν : Equiv.Perm Rm} [Finite Rm]
    (h : IsCutRim M A Γ j ν) (hs : h.IsCutSphere k C o base) (X : E → C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q)
    {f : F} (hf : f ∈ A) (x y : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    h.cutScalar o base hs X (Function.update χ f (x + y)) g =
      h.cutScalar o base hs X (Function.update χ f x) g +
        h.cutScalar o base hs X (Function.update χ f y) g := by
  refine (congrArg (sphereValue hs) (extendedMk_add (Y := fun _ => none) (Sum.inl ⟨f, hf⟩)
    (ψ₁ := h.cutVertices o base X (Function.update χ f x) g)
    (ψ₂ := h.cutVertices o base X (Function.update χ f y) g) ?_ ?_)).trans (map_add _ _ _)
  · rintro (⟨f', hf'⟩ | q) hne
    · have hne' : f' ≠ f := fun e => hne (congrArg Sum.inl (Subtype.ext e))
      simp only [IsCutRim.cutVertices, Function.update_of_ne hne']
      exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · simp only [IsCutRim.cutVertices, Function.update_self]
    exact Preadditive.add_comp _ _ _ x y _

open Classical in
/-- The vertices on the band are homogeneous in the vertex of each 2-cell. -/
theorem IsCutRim.cutScalar_update_smul {A : Set F} {ν : Equiv.Perm Rm} [Finite Rm]
    (h : IsCutRim M A Γ j ν) (hs : h.IsCutSphere k C o base) (X : E → C)
    (χ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q)
    {f : F} (hf : f ∈ A) (c : k) (x : 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    h.cutScalar o base hs X (Function.update χ f (c • x)) g =
      c * h.cutScalar o base hs X (Function.update χ f x) g := by
  refine (congrArg (sphereValue hs) (extendedMk_smul (Y := fun _ => none) (Sum.inl ⟨f, hf⟩) c
    (ψ₁ := h.cutVertices o base X (Function.update χ f x) g) ?_ ?_)).trans (map_smul _ _ _)
  · rintro (⟨f', hf'⟩ | q) hne
    · have hne' : f' ≠ f := fun e => hne (congrArg Sum.inl (Subtype.ext e))
      simp only [IsCutRim.cutVertices, Function.update_of_ne hne']
      rfl
    · rfl
  · simp only [IsCutRim.cutVertices, Function.update_self]
    exact Linear.smul_comp _ _ _ c x _

open Classical in
/-- The scalar sees only the vertices of the cells of the band. -/
theorem IsCutRim.cutScalar_congr {A : Set F} {ν : Equiv.Perm Rm} [Finite Rm]
    (h : IsCutRim M A Γ j ν) (hs : h.IsCutSphere k C o base) (X : E → C)
    {χ χ' : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f} (g : ∀ q, 𝟙_ C ⟶ h.rootWord o base X q)
    (hχ : ∀ f ∈ A, χ f = χ' f) :
    h.cutScalar o base hs X χ g = h.cutScalar o base hs X χ' g := by
  refine congrArg (sphereValue hs) (congrArg _ (funext ?_))
  rintro (⟨f, hf⟩ | q)
  · simp only [IsCutRim.cutVertices, hχ f hf]
  · rfl

open Classical in
omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Finite D] [RigidCategory C]
  [PivotalCategoryB C] in
/-- Changing the vertex of an ordinary 2-cell changes the hollow vertices there. -/
theorem discHollow_update {W : F → C} (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (W f)) {f : F}
    (hf : Y f = none) (z : 𝟙_ C ⟶ discWord (Y f) (W f)) :
    discHollow Y (Function.update ψ f z) =
      Function.update (discHollow Y ψ) f (z ≫ eqToHom (discWord_of_eq_none hf _)) := by
  funext f'
  rcases eq_or_ne f' f with rfl | hne
  · simp only [discHollow, dif_pos hf, Function.update_self]
  · simp only [discHollow, Function.update_of_ne hne]

namespace IsBandIn

variable (h : IsBandIn S M o base Y Γ j disc)

open Classical in
omit [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive C] [RigidCategory C]
  [PivotalCategoryB C] in
include h in
/-- An ordinary 2-cell is no disc. -/
theorem update_disc {α : F → Sort*} (ψ : ∀ f, α f) {f : F} (hf : Y f = none) (z : α f) (i : ι) :
    Function.update ψ f z (disc i) = ψ (disc i) :=
  Function.update_of_ne (fun e => by simp [← e, h.colour_eq i] at hf) _ _

variable [Finite Rm] (hs : h.cutRim.IsCutSphere k C o base)

open Classical in
/-- The scalar does not see the vertex of a disc. -/
theorem cutScalar_update_disc (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f))
    (g : ∀ q, 𝟙_ C ⟶ h.cutRim.rootWord o base X q) (i : ι)
    (z : 𝟙_ C ⟶ discWord (Y (disc i)) (boundaryWord M o base.1 X (disc i))) :
    h.cutRim.cutScalar o base hs X (discHollow Y (Function.update ψ (disc i) z)) g =
      h.cutRim.cutScalar o base hs X (discHollow Y ψ) g :=
  h.cutRim.cutScalar_congr hs _ _ fun f' hf' => by
    have hne : f' ≠ disc i := fun e => by simp [e, h.colour_eq i] at hf'
    simp only [discHollow, Function.update_of_ne hne]

open Classical in
omit [Finite Rm] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The product over the discs is multilinear in their vertices. -/
theorem prod_update_disc [Fintype ι] (X : E → C)
    (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 X f)) (i : ι)
    (z : 𝟙_ C ⟶ discWord (Y (disc i)) (boundaryWord M o base.1 X (disc i))) :
    (∏ i', θ (rimColour M j X) i'
        (Function.update ψ (disc i) z (disc i') ≫ eqToHom (h.discObj_eq X i'))) =
      θ (rimColour M j X) i (z ≫ eqToHom (h.discObj_eq X i)) *
        ∏ i' ∈ Finset.univ.erase i, θ (rimColour M j X) i'
          (ψ (disc i') ≫ eqToHom (h.discObj_eq X i')) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  refine congrArg _ (Finset.prod_congr rfl fun i' hi' => ?_)
  rw [Function.update_of_ne (h.disc_injective.ne (Finset.ne_of_mem_erase hi'))]

variable (Γ j) in
/-- The weight of the edges off the spine and of the vertices off the rim. -/
def bandWeight (M : CombinatorialMapB D V E F) (r : SimpleClass C → k) (w : k)
    (l : E → SimpleClass C) : k :=
  (∏ᶠ e ∈ Γᶜ, r (l e)) * w ^ Nat.card {x : V // ∀ b, M.vert (j b) ≠ x}

variable [Fintype ι]
  (g : ∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) (θ : ∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k)

open Classical in
/-- The scalar of a labelling, as a multilinear map of the vertices of the 2-cells. -/
def bandTerm (l : E → SimpleClass C) :
    MultilinearMap k
      (fun f => 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) k where
  toFun ψ := h.cutRim.cutScalar o base hs (fun e => (l e).out) (discHollow Y ψ)
      (fun q => g (rimColour M j fun e => (l e).out) q ≫ eqToHom (h.rootObj_eq _ q)) *
    ∏ i, θ (rimColour M j fun e => (l e).out) i (ψ (disc i) ≫ eqToHom (h.discObj_eq _ i))
  map_update_add' {d} ψ f x y := by
    obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    by_cases hf : Y f = none
    · simp only [discHollow_update _ hf, Preadditive.add_comp, h.update_disc ψ hf]
      rw [h.cutRim.cutScalar_update_add hs _ _ _ (show f ∈ {f | Y f = none} from hf), add_mul]
    · obtain ⟨i, rfl⟩ := h.exists_disc f hf
      simp only [h.cutScalar_update_disc hs, h.prod_update_disc, Preadditive.add_comp, map_add,
        add_mul, mul_add]
  map_update_smul' {d} ψ f c x := by
    obtain rfl : d = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
    by_cases hf : Y f = none
    · simp only [discHollow_update _ hf, Linear.smul_comp, h.update_disc ψ hf, smul_eq_mul]
      rw [h.cutRim.cutScalar_update_smul hs _ _ _ (show f ∈ {f | Y f = none} from hf), mul_assoc]
    · obtain ⟨i, rfl⟩ := h.exists_disc f hf
      simp only [h.cutScalar_update_disc hs, h.prod_update_disc, Linear.smul_comp, map_smul,
        smul_eq_mul]
      ring

variable (r : SimpleClass C → k) (w : k)

open Classical in
/-- **The functional of a band.** -/
def bandFunctional : extendedStateSpace k C M o base Y →ₗ[k] k :=
  DirectSum.toModule k (E → SimpleClass C) k fun l =>
    bandWeight Γ j M r w l • PiTensorProduct.lift (h.bandTerm hs g θ l)

/-- **Its value on the vertices of a labelling.** -/
theorem bandFunctional_tprod (l : E → SimpleClass C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base.1 (fun e => (l e).out) f)) :
    h.bandFunctional hs g θ r w (discLabelIncl k M o base Y l (PiTensorProduct.tprod k ψ)) =
      bandWeight Γ j M r w l *
        (h.cutRim.cutScalar o base hs (fun e => (l e).out) (discHollow Y ψ)
            (fun q => g (rimColour M j fun e => (l e).out) q ≫ eqToHom (h.rootObj_eq _ q)) *
          ∏ i, θ (rimColour M j fun e => (l e).out) i
            (ψ (disc i) ≫ eqToHom (h.discObj_eq _ i))) := by
  classical
  refine (DirectSum.toModule_lof k l _).trans ?_
  exact congrArg (bandWeight Γ j M r w l * ·) (PiTensorProduct.lift.tprod ψ)

end IsBandIn

end ShortProofs.TuraevViroExtended
