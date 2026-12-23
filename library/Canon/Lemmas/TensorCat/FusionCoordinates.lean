/-
Coordinates of the morphisms from a simple object into a tensor product, in bases of the fusion
spaces of a semisimple monoidal category.
-/
import Canon.Lemmas.TensorCat.SixJSymbol
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinates in bases of the fusion spaces

Let `C` be a semisimple locally finite monoidal category over an algebraically closed field `k`,
with a simple object `V_i` chosen in each isomorphism class `i`, and let `β` be a choice of a
basis of each fusion space `H^c_{a,b} = Hom(V_c, V_a ⊗ V_b)`.  Every morphism from `V_p` to
`V_a ⊗ Y` is in a unique way a sum of composites `V_p ⟶ V_a ⊗ V_h ⟶ V_a ⊗ Y` of basis vectors
`C'` of `H^p_{a,h}` with morphisms `u : V_h ⟶ Y`, so that there are coordinate maps which read
off the morphism `u` that stands behind a given basis vector.

* `TensorCat.conj_comp_whiskerRight_comp_associator_hom`, `TensorCat.conj_comp_whiskerLeft`:
  the two kinds of composites when the objects are replaced by isomorphic ones and the
  morphisms are carried along the isomorphisms.
* `TensorCat.exists_coord_comp_whiskerLeft`: the coordinate map of a basis vector `C'` of
  `H^p_{a,h}`, from `Hom(V_p, V_a ⊗ Y)` to `Hom(V_h, Y)`.
* `TensorCat.exists_coord_comp_whiskerLeft_basis`: the scalar coordinate of a pair `(C', D)` of
  basis vectors of `H^{i₄}_{i₁,m}` and `H^m_{i₂,i₃}`, on `Hom(V_{i₄}, V_{i₁} ⊗ (V_{i₂} ⊗ V_{i₃}))`.
-/

namespace TensorCat

universe w v u

open CategoryTheory MonoidalCategory TensorProduct DirectSum

section Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V₁ V₂ V₃ V₄ V₅ X₁ X₂ X₃ X₄ X₅ : C}
  (e₁ : V₁ ≅ X₁) (e₂ : V₂ ≅ X₂) (e₃ : V₃ ≅ X₃) (e₄ : V₄ ≅ X₄) (e₅ : V₅ ≅ X₅)

/-- The composite `V₄ ⟶ V₅ ⊗ V₃ ⟶ (V₁ ⊗ V₂) ⊗ V₃ ⟶ V₁ ⊗ (V₂ ⊗ V₃)` of two morphisms and the
associator, carried along isomorphisms `e_i : V_i ≅ X_i` of the five objects: the composite of
the carried morphisms and the associator of the objects `X_i` is the carried composite. -/
theorem conj_comp_whiskerRight_comp_associator_hom (a : V₄ ⟶ V₅ ⊗ V₃) (b : V₅ ⟶ V₁ ⊗ V₂) :
    (e₄.inv ≫ a ≫ (e₅.hom ⊗ₘ e₃.hom)) ≫ (e₅.inv ≫ b ≫ (e₁.hom ⊗ₘ e₂.hom)) ▷ X₃ ≫
        (α_ X₁ X₂ X₃).hom =
      e₄.inv ≫ (a ≫ b ▷ V₃ ≫ (α_ V₁ V₂ V₃).hom) ≫ (e₁.hom ⊗ₘ (e₂.hom ⊗ₘ e₃.hom)) := by
  have h := conj_whiskerRight_comp_associator_hom e₁.symm e₂.symm e₃.symm e₅.symm b
  simp only [Iso.symm_hom, Iso.symm_inv] at h
  simp only [Category.assoc]
  rw [h]

/-- The composite `V₄ ⟶ V₁ ⊗ V₅ ⟶ V₁ ⊗ (V₂ ⊗ V₃)` of two morphisms, carried along isomorphisms
`e_i : V_i ≅ X_i` of the five objects: the composite of the carried morphisms is the carried
composite. -/
theorem conj_comp_whiskerLeft (c : V₄ ⟶ V₁ ⊗ V₅) (d : V₅ ⟶ V₂ ⊗ V₃) :
    (e₄.inv ≫ c ≫ (e₁.hom ⊗ₘ e₅.hom)) ≫ X₁ ◁ (e₅.inv ≫ d ≫ (e₂.hom ⊗ₘ e₃.hom)) =
      e₄.inv ≫ (c ≫ V₁ ◁ d) ≫ (e₁.hom ⊗ₘ (e₂.hom ⊗ₘ e₃.hom)) := by
  have h := conj_whiskerLeft e₁.symm e₂.symm e₃.symm e₅.symm d
  simp only [Iso.symm_hom, Iso.symm_inv] at h
  simp only [Category.assoc]
  rw [h]

end Transport

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq (SimpleClass C)]
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
  (β : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (fusionSpace k C a b c))

/-- The coordinate map of a basis vector `C'` of `H^p_{a,h}`: a linear map from the morphisms
`V_p ⟶ V_a ⊗ Y` to the morphisms `V_h ⟶ Y` that sends a composite `C'' ≫ (V_a ◁ u)` of a basis
vector `C''` of `H^p_{a,h}` with `u : V_h ⟶ Y` to `u` if `C'' = C'` and to `0` otherwise, and
that vanishes on the composites through the simple objects of the other classes. -/
theorem exists_coord_comp_whiskerLeft (a p h : SimpleClass C) (Y : C) [DecidableEq (ι a h p)]
    (C' : ι a h p) :
    ∃ φ : (p.out ⟶ a.out ⊗ Y) →ₗ[k] (h.out ⟶ Y),
      (∀ (C'' : ι a h p) (u : h.out ⟶ Y),
        φ ((β a h p C'' : p.out ⟶ a.out ⊗ h.out) ≫ a.out ◁ u) = if C'' = C' then u else 0) ∧
      ∀ h' : SimpleClass C, h' ≠ h → ∀ (C'' : ι a h' p) (u : h'.out ⟶ Y),
        φ ((β a h' p C'' : p.out ⟶ a.out ⊗ h'.out) ≫ a.out ◁ u) = 0 := by
  let R : (⨁ l : SimpleClass C, fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) →ₗ[k]
      (p.out ⟶ a.out ⊗ Y) :=
    DirectSum.toModule k (SimpleClass C) _ fun l =>
      TensorProduct.lift (LinearMap.mk₂ k
        (fun (x : p.out ⟶ a.out ⊗ l.out) (b : l.out ⟶ Y) => x ≫ a.out ◁ b)
        (fun x x' b => Preadditive.add_comp _ _ _ x x' (a.out ◁ b))
        (fun c x b => Linear.smul_comp _ _ _ c x (a.out ◁ b))
        (fun x b b' => (congrArg (x ≫ ·) (MonoidalPreadditive.whiskerLeft_add b b')).trans
          (Preadditive.comp_add _ _ _ x (a.out ◁ b) (a.out ◁ b')))
        (fun c x b => (congrArg (x ≫ ·) (MonoidalLinear.whiskerLeft_smul a.out c b)).trans
          (Linear.comp_smul _ _ _ x c (a.out ◁ b))))
  have hR : ∀ (l : SimpleClass C) (x : p.out ⟶ a.out ⊗ l.out) (b : l.out ⟶ Y),
      R (DirectSum.lof k (SimpleClass C) (fun l => fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) l
        (x ⊗ₜ[k] b)) = x ≫ a.out ◁ b := fun l x b => by
    rw [DirectSum.toModule_lof]
    rfl
  have hbij : Function.Bijective R :=
    bijective_of_apply_lof_tmul_comp_whiskerLeft p.out a.out Y R hR
  let E := LinearEquiv.ofBijective R hbij
  have hE : ∀ (l : SimpleClass C) (x : p.out ⟶ a.out ⊗ l.out) (b : l.out ⟶ Y),
      E.symm (x ≫ a.out ◁ b) = DirectSum.lof k (SimpleClass C)
        (fun l => fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) l (x ⊗ₜ[k] b) := fun l x b => by
    rw [← hR l x b]
    exact E.symm_apply_apply _
  let ψ : fusionSpace k C a h p ⊗[k] (h.out ⟶ Y) →ₗ[k] (h.out ⟶ Y) :=
    (TensorProduct.lid k (h.out ⟶ Y)).toLinearMap ∘ₗ
      LinearMap.rTensor (h.out ⟶ Y) ((β a h p).coord C')
  have hφ : ∀ (l : SimpleClass C) (x : p.out ⟶ a.out ⊗ l.out) (b : l.out ⟶ Y),
      (ψ ∘ₗ DirectSum.component k (SimpleClass C)
        (fun l => fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) h ∘ₗ E.symm.toLinearMap)
          (x ≫ a.out ◁ b) =
        ψ (DirectSum.component k (SimpleClass C)
          (fun l => fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) h
            (DirectSum.lof k (SimpleClass C)
              (fun l => fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) l (x ⊗ₜ[k] b))) :=
    fun l x b => congrArg (fun y => ψ (DirectSum.component k (SimpleClass C)
      (fun l => fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) h y)) (hE l x b)
  refine ⟨ψ ∘ₗ DirectSum.component k (SimpleClass C)
    (fun l => fusionSpace k C a l p ⊗[k] (l.out ⟶ Y)) h ∘ₗ E.symm.toLinearMap, fun C'' u => ?_,
    fun h' hh' C'' u => ?_⟩
  · refine (hφ h (β a h p C'') u).trans ?_
    rw [DirectSum.component.lof_self]
    show (TensorProduct.lid k (h.out ⟶ Y))
      (LinearMap.rTensor (h.out ⟶ Y) ((β a h p).coord C') (β a h p C'' ⊗ₜ[k] u)) = _
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  · refine (hφ h' (β a h' p C'') u).trans ?_
    rw [DirectSum.component.of, dif_neg hh', map_zero]

/-- The scalar coordinate of a pair `(C', D)` of basis vectors of `H^{i₄}_{i₁,m}` and
`H^m_{i₂,i₃}`: a linear form on the morphisms `V_{i₄} ⟶ V_{i₁} ⊗ (V_{i₂} ⊗ V_{i₃})` that is `1`
on the composite `C' ≫ (V_{i₁} ◁ D)`, `0` on the composites of the other pairs of basis vectors
of these two spaces, and `0` on the composites through the simple objects of the other
classes. -/
theorem exists_coord_comp_whiskerLeft_basis (i₁ i₂ i₃ i₄ m : SimpleClass C)
    [DecidableEq (ι i₁ m i₄)] [DecidableEq (ι i₂ i₃ m)] (C' : ι i₁ m i₄) (D : ι i₂ i₃ m) :
    ∃ φ : (i₄.out ⟶ i₁.out ⊗ (i₂.out ⊗ i₃.out)) →ₗ[k] k,
      (∀ (C'' : ι i₁ m i₄) (D'' : ι i₂ i₃ m),
        φ ((β i₁ m i₄ C'' : i₄.out ⟶ i₁.out ⊗ m.out) ≫
          i₁.out ◁ (β i₂ i₃ m D'' : m.out ⟶ i₂.out ⊗ i₃.out)) =
            if C'' = C' ∧ D'' = D then 1 else 0) ∧
      ∀ m' : SimpleClass C, m' ≠ m → ∀ (C'' : ι i₁ m' i₄) (D'' : ι i₂ i₃ m'),
        φ ((β i₁ m' i₄ C'' : i₄.out ⟶ i₁.out ⊗ m'.out) ≫
          i₁.out ◁ (β i₂ i₃ m' D'' : m'.out ⟶ i₂.out ⊗ i₃.out)) = 0 := by
  obtain ⟨φ, h1, h2⟩ := exists_coord_comp_whiskerLeft k β i₁ i₄ m (i₂.out ⊗ i₃.out) C'
  refine ⟨(β i₂ i₃ m).coord D ∘ₗ φ, fun C'' D'' => ?_, fun m' hm' C'' D'' => ?_⟩
  · by_cases hC : C'' = C'
    · refine (congrArg ((β i₂ i₃ m).coord D)
        ((h1 C'' (β i₂ i₃ m D'')).trans (if_pos hC))).trans ?_
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hD : D'' = D <;> simp [hC, hD]
    · refine (congrArg ((β i₂ i₃ m).coord D)
        ((h1 C'' (β i₂ i₃ m D'')).trans (if_neg hC))).trans ?_
      exact (map_zero ((β i₂ i₃ m).coord D)).trans (if_neg fun h => hC h.1).symm
  · exact (congrArg ((β i₂ i₃ m).coord D) (h2 m' hm' C'' (β i₂ i₃ m' D''))).trans (map_zero _)

end TensorCat
