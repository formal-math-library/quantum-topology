/-
Gluing two discs along a circle: the algebra of the colours in the Drinfeld centre.
-/
import Canon.Lemmas.Center.InductionDimension
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.CircleVertex
import Canon.Lemmas.TensorCat.MultiplicityDecomposition
import Canon.Lemmas.TensorCat.SimpleDual

/-!
# Two vertex colours along a circle

Two discs of an extended surface coloured by an object of the centre and by its dual are replaced
by an edge, coloured by a simple object `κ` of the category, that runs along the tube between
their marked points. This file is the algebra of that replacement.

* `TuraevViro.Excision.crossCup_eq_transpose`: the vertex colour on the tube
  (`ShortProofs.TuraevViroExtended.circleVertex`) as the transpose of a morphism out of the
  induction to the centre.
* `TuraevViro.Excision.circleGlue`, `TuraevViro.Excision.bijective_circleGlue`: summed over the
  simple objects of the centre this is a linear bijection onto the families of vertex colours
  indexed by the simple classes of the category, whenever the dimension of the category is not
  zero, in any characteristic.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal TensorCat CenterInduction
open CategoryTheory.Semisimple ShortProofs.TuraevViroExtended
open scoped TensorProduct DirectSum

universe w v u v' u'

noncomputable section

namespace TuraevViro.Excision

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The inverse half-braiding at `κ` from the half-braiding at a left dual of `κ`. -/
theorem halfBraiding_inv_eq {T : C} (b : HalfBraiding T) (Z κ : C) [ExactPairing Z κ] :
    (b.β κ).inv = 𝟙 _ ⊗≫ κ ◁ T ◁ η_ Z κ ⊗≫ κ ◁ (b.β Z).hom ▷ κ ⊗≫ ε_ Z κ ▷ (T ⊗ κ) ⊗≫
      𝟙 (T ⊗ κ) := by
  have h := (b.naturality (η_ Z κ)).symm
  rw [b.monoidal, HalfBraiding.β_unit_hom] at h
  have h1 : 𝟙 T ⊗≫ T ◁ η_ Z κ ⊗≫ (b.β Z).hom ▷ κ ⊗≫ 𝟙 (Z ⊗ T ⊗ κ) =
      𝟙 T ⊗≫ η_ Z κ ▷ T ⊗≫ Z ◁ (b.β κ).inv ⊗≫ 𝟙 (Z ⊗ T ⊗ κ) := by
    calc
      _ = 𝟙 _ ⊗≫ (T ◁ η_ Z κ ≫ (α_ T Z κ).inv ≫ (b.β Z).hom ▷ κ ≫ (α_ Z T κ).hom ≫
            Z ◁ (b.β κ).hom ≫ (α_ Z κ T).inv) ⊗≫ Z ◁ (b.β κ).inv ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ T ◁ η_ Z κ ⊗≫ (b.β Z).hom ▷ κ ⊗≫
              Z ◁ ((b.β κ).hom ≫ (b.β κ).inv) ⊗≫ 𝟙 _ := by
            rw [Iso.hom_inv_id]; monoidal
          _ = _ := by monoidal
      _ = _ := by
        rw [show T ◁ η_ Z κ ≫ (α_ T Z κ).inv ≫ (b.β Z).hom ▷ κ ≫ (α_ Z T κ).hom ≫
            Z ◁ (b.β κ).hom ≫ (α_ Z κ T).inv =
              ((ρ_ T).hom ≫ (λ_ T).inv) ≫ η_ Z κ ▷ T by simpa [Category.assoc] using h.symm]
        monoidal
  calc
    _ = 𝟙 _ ⊗≫ (κ ◁ η_ Z κ ⊗≫ ε_ Z κ ▷ κ) ▷ T ⊗≫ (b.β κ).inv := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ κ ◁ η_ Z κ ▷ T ⊗≫
          (ε_ Z κ ▷ (κ ⊗ T) ≫ 𝟙_ C ◁ (b.β κ).inv) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ κ ◁ η_ Z κ ▷ T ⊗≫
          ((κ ⊗ Z) ◁ (b.β κ).inv ≫ ε_ Z κ ▷ (T ⊗ κ)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ κ ◁ (𝟙 T ⊗≫ η_ Z κ ▷ T ⊗≫ Z ◁ (b.β κ).inv ⊗≫ 𝟙 (Z ⊗ T ⊗ κ)) ⊗≫
          ε_ Z κ ▷ (T ⊗ κ) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← h1]; monoidal

/-- The vertex colour on the tube is the transpose of the component of the morphism out of the
induction: the form in which it is inverted. -/
theorem crossCup_eq_transpose (y : Center C) {A B V : C} (Φ : V ⟶ y.1) (R : y.1 ⟶ A)
    (Z κ κ' : C) [ExactPairing V B] [ExactPairing Z κ] [ExactPairing κ κ'] :
    crossCup (y.2.β κ).inv R (η_ κ κ') (η_ V B ≫ Φ ▷ B) =
      η_ (κ ⊗ (V ⊗ Z)) ((κ ⊗ B) ⊗ κ') ≫ (adjComp y.2 Φ Z κ ≫ R) ▷ ((κ ⊗ B) ⊗ κ') ≫
        A ◁ (α_ κ B κ').hom := by
  unfold crossCup adjComp
  rw [halfBraiding_inv_eq y.2 Z κ, ExactPairing.tensor_coevaluation,
    ExactPairing.tensor_coevaluation]
  calc
    _ = η_ κ κ' ⊗≫ κ ◁ η_ V B ▷ κ' ⊗≫ κ ◁ (Φ ▷ 𝟙_ C ≫ y.1 ◁ η_ Z κ) ▷ (B ⊗ κ') ⊗≫
          κ ◁ (y.2.β Z).hom ▷ (κ ⊗ B ⊗ κ') ⊗≫ ε_ Z κ ▷ (y.1 ⊗ κ ⊗ B ⊗ κ') ⊗≫
          R ▷ (κ ⊗ B ⊗ κ') ⊗≫ 𝟙 _ := by
      monoidal
    _ = η_ κ κ' ⊗≫ κ ◁ η_ V B ▷ κ' ⊗≫ κ ◁ (V ◁ η_ Z κ ≫ Φ ▷ (Z ⊗ κ)) ▷ (B ⊗ κ') ⊗≫
          κ ◁ (y.2.β Z).hom ▷ (κ ⊗ B ⊗ κ') ⊗≫ ε_ Z κ ▷ (y.1 ⊗ κ ⊗ B ⊗ κ') ⊗≫
          R ▷ (κ ⊗ B ⊗ κ') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by monoidal

end Vertex

section Decompose

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq (SimpleClass C)]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] (F : C ⥤ D) [F.Additive]
  [F.Linear k]

/-- Morphisms out of the image of an object decompose through the simple objects: a linear map
on `⨁ Hom(Y, X_l) ⊗ Hom(F X_l, W)` with `a ⊗ b ↦ F a ≫ b` is bijective. -/
theorem bijective_of_apply_lof_tmul_map_out (Y : C) (W : D)
    (R : (⨁ l : SimpleClass C, (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) →ₗ[k] (F.obj Y ⟶ W))
    (hR : ∀ l a b, R (DirectSum.lof k (SimpleClass C)
      (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) l (a ⊗ₜ[k] b)) = F.map a ≫ b) :
    Function.Bijective R := by
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  obtain ⟨E⟩ := nonempty_decomposition_out k Y
  let S : (F.obj Y ⟶ W) →ₗ[k] ⨁ l : SimpleClass C, (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W) :=
    ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
        (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) (E.idx t) ∘ₗ
      TensorProduct.mk k (Y ⟶ (E.idx t).out) (F.obj (E.idx t).out ⟶ W) (E.π t) ∘ₗ
        Linear.leftComp k W (F.map (E.ι t))
  have hS : ∀ h : F.obj Y ⟶ W, S h = ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
      (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) (E.idx t)
        (E.π t ⊗ₜ[k] (F.map (E.ι t) ≫ h)) := fun h => by
    simp only [S, LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
      Linear.leftComp_apply]
  have hRS : ∀ h : F.obj Y ⟶ W, R (S h) = h := fun h => by
    rw [hS, map_sum]
    simp only [hR, ← Category.assoc, ← F.map_comp]
    rw [← Preadditive.sum_comp, ← F.map_sum, E.total, F.map_id, Category.id_comp]
  have move : ∀ (l m : SimpleClass C) (a : Y ⟶ m.out) (u : m.out ⟶ l.out) (b : F.obj l.out ⟶ W),
      DirectSum.lof k (SimpleClass C) (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) m
          (a ⊗ₜ[k] (F.map u ≫ b)) =
        DirectSum.lof k (SimpleClass C) (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) l
          ((a ≫ u) ⊗ₜ[k] b) := by
    intro l m a u b
    by_cases h : m = l
    · subst h
      obtain ⟨c, rfl⟩ := exists_eq_smul_id_of_surjective_algebraMap
        (IsLocallyFinite.bijective_algebraMap_end k m.out).2 u
      rw [F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
        Category.comp_id, TensorProduct.smul_tmul]
    · have hu : u = 0 := (SimpleClass.homOrthogonal_out h).elim u 0
      rw [hu, F.map_zero, comp_zero, zero_comp, TensorProduct.zero_tmul,
        TensorProduct.tmul_zero, map_zero, map_zero]
  have hSR : S ∘ₗ R = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun l => TensorProduct.ext' fun a b => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hR, hS, LinearMap.comp_apply,
      LinearMap.id_apply]
    calc ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
          (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) (E.idx t)
            (E.π t ⊗ₜ[k] (F.map (E.ι t) ≫ F.map a ≫ b))
        = ∑ t : Fin E.n, DirectSum.lof k (SimpleClass C)
          (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) l
            ((E.π t ≫ E.ι t ≫ a) ⊗ₜ[k] b) :=
          Finset.sum_congr rfl fun t _ => by
            rw [← F.map_comp_assoc, move]
      _ = DirectSum.lof k (SimpleClass C)
          (fun l => (Y ⟶ l.out) ⊗[k] (F.obj l.out ⟶ W)) l (a ⊗ₜ[k] b) := by
          rw [← map_sum, ← TensorProduct.sum_tmul]
          simp only [← Category.assoc]
          rw [← Preadditive.sum_comp, E.total, Category.id_comp]
  exact ⟨(fun x y hxy => by
    have h2 := congrArg S hxy
    rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, hSR] at h2), fun h => ⟨S h, hRS h⟩⟩

end Decompose

section Transpose

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Transposition along a pairing of `P` with `P'`, as a linear equivalence. -/
def transpose (P P' A : C) [ExactPairing P P'] : (P ⟶ A) ≃ₗ[k] (𝟙_ C ⟶ A ⊗ P') where
  toFun g := η_ P P' ≫ g ▷ P'
  invFun f := (λ_ P).inv ≫ f ▷ P ≫ (α_ A P' P).hom ≫ A ◁ ε_ P P' ≫ (ρ_ A).hom
  map_add' g g' := by rw [MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
  map_smul' c g := by
    rw [MonoidalLinear.smul_whiskerRight, Linear.comp_smul, RingHom.id_apply]
  left_inv g := by
    calc
      _ = 𝟙 _ ⊗≫ η_ P P' ▷ P ⊗≫ (g ▷ (P' ⊗ P) ≫ A ◁ ε_ P P') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ η_ P P' ▷ P ⊗≫ (P ◁ ε_ P P' ≫ g ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = 𝟙 _ ⊗≫ (η_ P P' ▷ P ⊗≫ P ◁ ε_ P P') ⊗≫ g := by monoidal
      _ = g := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  right_inv f := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ P P' ≫ f ▷ (P ⊗ P')) ⊗≫ A ◁ ε_ P P' ▷ P' ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ (A ⊗ P') ◁ η_ P P') ⊗≫ A ◁ ε_ P P' ▷ P' ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
      _ = f ⊗≫ A ◁ (P' ◁ η_ P P' ⊗≫ ε_ P P' ▷ P') ⊗≫ 𝟙 _ := by monoidal
      _ = f := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- Transposition, evaluated. -/
theorem transpose_apply (P P' A : C) [ExactPairing P P'] (g : P ⟶ A) :
    transpose k P P' A g = η_ P P' ≫ g ▷ P' :=
  rfl

end Transpose

section Family

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [IsFusion k C]

/-- The left duals of the chosen simple objects form a split semisimple family. -/
theorem isSplitSemisimple_leftDual_out :
    CenterInduction.IsSplitSemisimple k fun a : SimpleClass C => (ᘁa.out : C) := by
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have h := isSplitSemisimple_out k (inferInstance : IsFusion k C)
  have hs : ∀ a : SimpleClass C, Simple (ᘁa.out : C) := fun a =>
    IsMultitensor.simple_of_exactPairing_right k (ᘁa.out : C) a.out
  let σ : SimpleClass C → SimpleClass C := fun a => @SimpleClass.mk _ _ _ (ᘁa.out : C) (hs a)
  let e : ∀ a, (σ a).out ≅ (ᘁa.out : C) := fun a =>
    (@SimpleClass.nonempty_out_mk_iso _ _ _ (ᘁa.out : C) (hs a)).some
  have hσ : Function.Injective σ := by
    intro a b hab
    by_contra hne
    let f : (ᘁa.out : C) ⟶ (ᘁb.out : C) :=
      (e a).inv ≫ eqToHom (congrArg SimpleClass.out hab) ≫ (e b).hom
    let g : (ᘁb.out : C) ⟶ (ᘁa.out : C) :=
      (e b).inv ≫ eqToHom (congrArg SimpleClass.out hab.symm) ≫ (e a).hom
    have hfg : f ≫ g = 𝟙 _ := by simp [f, g]
    have := congrArg (Pivotal.rightMate (ᘁa.out : C) a.out (ᘁa.out : C) a.out) hfg
    rw [CenterInduction.rightMate_comp (Y' := b.out), CenterInduction.rightMate_id,
      (h.orth hne).elim (Pivotal.rightMate (ᘁb.out : C) b.out (ᘁa.out : C) a.out g) 0,
      zero_comp] at this
    exact id_nonzero a.out this.symm
  let τ := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ)
  refine ⟨fun {a b} hab => ⟨fun f g => ?_⟩, fun a f => ?_, fun Z => ?_⟩
  · rw [← cancel_epi (e a).hom, ← cancel_mono (e b).inv]
    exact (h.orth (fun h' => hab (hσ h'))).elim _ _
  · obtain ⟨c, hc⟩ := h.scalar (σ a) ((e a).hom ≫ f ≫ (e a).inv)
    refine ⟨c, ?_⟩
    rw [← cancel_epi (e a).hom, ← cancel_mono (e a).inv, Category.assoc, hc]
    simp
  · obtain ⟨E⟩ := h.decomp Z
    let q : ∀ j, (ᘁ(τ.symm (E.idx j)).out : C) ≅ (E.idx j).out := fun j =>
      (e (τ.symm (E.idx j))).symm ≪≫
        eqToIso (congrArg SimpleClass.out (τ.apply_symm_apply (E.idx j)))
    exact ⟨{ n := E.n
             idx := fun j => τ.symm (E.idx j)
             ι := fun j => (q j).hom ≫ E.ι j
             π := fun j => E.π j ≫ (q j).inv
             ι_π := fun j => by simp [reassoc_of% (E.ι_π j)]
             ι_π_ne := fun j j' hj => by simp [reassoc_of% (E.ι_π_ne j j' hj)]
             total := by simpa using E.total }⟩

end Family

section Glue

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable [RigidCategory C]

/-- The vertex colour on the tube, bilinear in its two arguments. -/
def circleVertexBilinear (y : Center C) (A B P : C) :
    (y.1 ⟶ A) →ₗ[k] (𝟙_ C ⟶ y.1 ⊗ B) →ₗ[k] (𝟙_ C ⟶ A ⊗ (P ⊗ (B ⊗ (Pᘁ : C)))) :=
  LinearMap.mk₂ k (fun R v => circleVertex y R v P)
    (fun _ _ _ => by simp [circleVertex, crossCup])
    (fun _ _ _ => by simp [circleVertex, crossCup])
    (fun _ _ _ => by simp [circleVertex, crossCup])
    (fun _ _ _ => by simp [circleVertex, crossCup])

/-- The bilinear vertex colour, evaluated. -/
theorem circleVertexBilinear_apply (y : Center C) (A B P : C) (R : y.1 ⟶ A)
    (v : 𝟙_ C ⟶ y.1 ⊗ B) :
    circleVertexBilinear k y A B P R v = circleVertex y R v P :=
  rfl

open Classical in
/-- The gluing of two discs along a circle: the sum over the simple objects `z` of the centre
sends `R ⊗ v` to the vertex colours on the tube, one for every simple class of the category. -/
def circleGlue (A B : C) :
    (⨁ z : SimpleClass (DrinfeldCenter C),
        ((z.out : Center C).1 ⟶ A) ⊗[k] (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B)) →ₗ[k]
      ((κ : SimpleClass C) → (𝟙_ C ⟶ A ⊗ (κ.out ⊗ (B ⊗ κ.outᘁ)))) :=
  DirectSum.toModule k (SimpleClass (DrinfeldCenter C)) _ fun z =>
    LinearMap.pi fun κ =>
      TensorProduct.lift (circleVertexBilinear k (z.out : Center C) A B κ.out)

open Classical in
/-- The gluing on the summand of a simple object of the centre. -/
theorem circleGlue_lof_tmul (A B : C) (z : SimpleClass (DrinfeldCenter C))
    (R : (z.out : Center C).1 ⟶ A) (v : 𝟙_ C ⟶ (z.out : Center C).1 ⊗ B) (κ : SimpleClass C) :
    circleGlue k A B (DirectSum.lof k (SimpleClass (DrinfeldCenter C))
        (fun z => ((z.out : Center C).1 ⟶ A) ⊗[k] (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B))
        z (R ⊗ₜ[k] v)) κ = circleVertex (z.out : Center C) R v κ.out := by
  simp [circleGlue]
  rfl

variable [IsAlgClosed k] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

open Classical in
/-- **Gluing two discs along a circle.** If the dimension of a spherical fusion category over an
algebraically closed field is not zero, in any characteristic, every family of vertex colours on
the tube is in a unique way a sum, over the simple objects of the centre, of glued pairs. -/
theorem bijective_circleGlue
    (hdim : (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) ≠ 0) (A B : C) :
    Function.Bijective (circleGlue k A B) := by
  have hZ : IsFusion k (DrinfeldCenter C) :=
    DrinfeldCenter.isFusion_of_isFusion k (inferInstance : IsFusion k C) <| by
      rwa [PivotalCategoryB.categoryDim]
  have : IsLocallyFinite k (DrinfeldCenter C) := hZ.toIsLocallyFinite
  have : IsSemisimple (DrinfeldCenter C) := hZ.toIsSemisimple
  have : (DrinfeldCenter.forget C).Additive := ⟨fun {X Y} {f g} => rfl⟩
  have : (DrinfeldCenter.forget C).Linear k := ⟨fun {X Y} f r => rfl⟩
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨ab, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have h := isSplitSemisimple_leftDual_out k (C := C)
  let X : SimpleClass C → C := fun κ => (ᘁκ.out : C)
  let X' : SimpleClass C → C := fun κ => κ.out
  let I : DrinfeldCenter C := induction X' (ᘁB : C) h
  -- the two factors of a summand, read as morphisms out of the induction and out of the colour
  let α : ∀ z : SimpleClass (DrinfeldCenter C),
      (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B) ≃ₗ[k] (I ⟶ z.out) := fun z =>
    let T : Center C := z.out
    (transpose k (ᘁB : C) B T.1).symm.trans (inductionHomLinearEquiv X' h T).symm
  let Q := DFinsupp.mapRange.linearEquiv fun z : SimpleClass (DrinfeldCenter C) =>
    (TensorProduct.comm k ((z.out : Center C).1 ⟶ A) _).trans
      (TensorProduct.congr (α z) (LinearEquiv.refl k ((z.out : Center C).1 ⟶ A)))
  let R : (⨁ z : SimpleClass (DrinfeldCenter C),
        (I ⟶ z.out) ⊗[k] ((DrinfeldCenter.forget C).obj z.out ⟶ A)) →ₗ[k]
      ((DrinfeldCenter.forget C).obj I ⟶ A) :=
    DirectSum.toModule k (SimpleClass (DrinfeldCenter C)) _ fun z => TensorProduct.lift
      (LinearMap.mk₂ k (fun (a : I ⟶ z.out) (b : (DrinfeldCenter.forget C).obj z.out ⟶ A) =>
          (DrinfeldCenter.forget C).map a ≫ b)
        (fun _ _ _ => by rw [Functor.map_add, Preadditive.add_comp])
        (fun _ _ _ => by rw [Functor.map_smul, Linear.smul_comp])
        (fun _ _ _ => Preadditive.comp_add ..) (fun _ _ _ => Linear.comp_smul ..))
  have hR : ∀ z a b, R (DirectSum.lof k (SimpleClass (DrinfeldCenter C))
      (fun z => (I ⟶ z.out) ⊗[k] ((DrinfeldCenter.forget C).obj z.out ⟶ A)) z (a ⊗ₜ[k] b)) =
        (DrinfeldCenter.forget C).map a ≫ b := fun z a b => by simp [R]
  let S : (indObj X X' (ᘁB : C) ⟶ A) →ₗ[k]
      ((κ : SimpleClass C) → (𝟙_ C ⟶ A ⊗ (κ.out ⊗ (B ⊗ κ.outᘁ)))) :=
    LinearMap.pi fun κ =>
      Linear.rightComp k (𝟙_ C) (A ◁ (α_ κ.out B κ.outᘁ).hom) ∘ₗ
        (transpose k (κ.out ⊗ ((ᘁB : C) ⊗ (ᘁκ.out : C))) ((κ.out ⊗ B) ⊗ κ.outᘁ) A).toLinearMap ∘ₗ
          Linear.leftComp k A (inj X X' (ᘁB : C) κ)
  have hS : Function.Bijective S := by
    have hκ : ∀ κ : SimpleClass C, Function.Bijective
        fun g : (κ.out ⊗ ((ᘁB : C) ⊗ (ᘁκ.out : C))) ⟶ A =>
          transpose k _ ((κ.out ⊗ B) ⊗ κ.outᘁ) A g ≫ A ◁ (α_ κ.out B κ.outᘁ).hom := fun κ =>
      ((transpose k _ ((κ.out ⊗ B) ⊗ κ.outᘁ) A).toEquiv.trans
        ((whiskerLeftIso A (α_ κ.out B κ.outᘁ)).homToEquiv (Z := 𝟙_ C))).bijective
    refine ⟨fun g g' hg => biproduct.hom_ext' _ _ fun κ => (hκ κ).1 (congrFun hg κ), fun f => ?_⟩
    choose g hg using fun κ => (hκ κ).2 (f κ)
    refine ⟨biproduct.desc g, funext fun κ => ?_⟩
    simpa [S, inj] using hg κ
  have key : circleGlue k A B = S ∘ₗ R ∘ₗ Q.toLinearMap := by
    refine DirectSum.linearMap_ext k fun z => TensorProduct.ext' fun a b => funext fun κ => ?_
    have hQ : Q (DirectSum.lof k (SimpleClass (DrinfeldCenter C))
        (fun z => ((z.out : Center C).1 ⟶ A) ⊗[k] (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B))
        z (a ⊗ₜ[k] b)) = DirectSum.lof k (SimpleClass (DrinfeldCenter C))
        (fun z => (I ⟶ z.out) ⊗[k] ((DrinfeldCenter.forget C).obj z.out ⟶ A)) z
        (α z b ⊗ₜ[k] a) := by
      change Q (DFinsupp.single z (a ⊗ₜ[k] b)) = DFinsupp.single z _
      rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
      rfl
    refine (circleGlue_lof_tmul k A B z a b κ).trans ?_
    change _ = S (R (Q (DirectSum.lof k (SimpleClass (DrinfeldCenter C))
        (fun z => ((z.out : Center C).1 ⟶ A) ⊗[k] (𝟙_ C ⟶ (z.out : Center C).1 ⊗ B))
        z (a ⊗ₜ[k] b)))) κ
    rw [hQ]
    refine Eq.trans ?_ (congrArg (fun g => S g κ) (hR z (α z b) a)).symm
    obtain ⟨Φ, rfl⟩ := (transpose k (ᘁB : C) B (z.out : Center C).1).surjective b
    rw [transpose_apply]
    change crossCup ((z.out : Center C).2.β κ.out).inv a (η_ κ.out κ.outᘁ) _ = _
    rw [crossCup_eq_transpose (z.out : Center C) Φ a (ᘁκ.out : C)]
    have hα : α z (η_ (ᘁB : C) B ≫ Φ ▷ B) = inductionDesc X' h (z.out : Center C) Φ := by
      rw [← transpose_apply k]
      let T : Center C := z.out
      exact congrArg (inductionHomLinearEquiv X' h T).symm
        ((transpose k (ᘁB : C) B T.1).symm_apply_apply Φ)
    rw [hα]
    have hf : inj X X' (ᘁB : C) κ ≫ adjHom X' (ᘁB : C) (z.out : Center C).2 Φ =
        adjComp (z.out : Center C).2 Φ (ᘁκ.out : C) κ.out := by
      rw [← iota_family X' (ᘁB : C) h κ]
      exact iota_adjHom X' h (z.out : Center C).2 Φ (X κ) (X' κ)
    change _ = (η_ _ _ ≫ (inj X X' (ᘁB : C) κ ≫
      adjHom X' (ᘁB : C) (z.out : Center C).2 Φ ≫ a) ▷ _) ≫ _
    rw [reassoc_of% hf, Category.assoc]
  rw [key]
  exact hS.comp ((bijective_of_apply_lof_tmul_map_out (DrinfeldCenter.forget C) I A R hR).comp
    Q.bijective)

end Glue

end TuraevViro.Excision
