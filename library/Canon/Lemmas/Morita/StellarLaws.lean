/-
The laws behind the identity and composite 1-morphisms of stellar algebras.
-/
import Canon.Lemmas.Morita.TransferCoherence

/-!
# Laws for 1-morphisms and 2-morphisms of stellar algebras

Let `s`, `t`, `u`, `v` be Morita contexts between algebras `A`, `B`, `C`, `D` and their
opposite algebras, with morphisms `σ : s ⟶ s̄`, `τ : t ⟶ t̄`, `υ : u ⟶ ū`. A morphism
`φ : f_*s ⟶ t` *respects* `σ` and `τ` when `τ ∘ φ = φ̄ ∘ f_*σ`, where `f_*σ` is the composite of
the transfer of `σ` and the canonical isomorphism `f_*(s̄) ≅ (f_*s)‾`.

This file proves that the canonical isomorphism `(1_A)_*s ≅ s` respects `σ`, that the composite
`(f ∘ g)_*s ≅ g_*(f_*s) ⟶ g_*t ⟶ u` of two morphisms which respect the given morphisms does so
again, and that whiskerings, associativity and unit isomorphisms of Morita contexts are
compatible with these composites.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

variable {k : Type u} [CommRing k] {A B C D : Alg2.{u} k}

/-- The canonical isomorphism `(1_A)_*s ≅ s` respects every morphism `σ : s ⟶ s̄`. -/
theorem transferRefl_comp_conj {s : Context A A.op} (σ : s ⟶ s.conj) :
    (transferRefl s).hom ≫ σ =
      (transferMap (refl A) σ ≫ (transferConj (refl A) s).hom) ≫
        conjMap (transferRefl s).hom := by
  rw [Category.assoc, ← transferRefl_conj, transferRefl_naturality]

/-- If `φ : f_*s ⟶ t` and `ψ : g_*t ⟶ u` respect the morphisms to the conjugate contexts, then
so does the composite `(f ∘ g)_*s ≅ g_*(f_*s) ⟶ g_*t ⟶ u`. -/
theorem transferComp_comp_conj {s : Context A A.op} {t : Context B B.op} {u : Context C C.op}
    (σ : s ⟶ s.conj) (τ : t ⟶ t.conj) (υ : u ⟶ u.conj) (f : Context A B) (g : Context B C)
    (φ : transfer f s ⟶ t) (ψ : transfer g t ⟶ u)
    (hφ : φ ≫ τ = (transferMap f σ ≫ (transferConj f s).hom) ≫ conjMap φ)
    (hψ : ψ ≫ υ = (transferMap g τ ≫ (transferConj g t).hom) ≫ conjMap ψ) :
    ((transferComp f g s).hom ≫ transferMap g φ ≫ ψ) ≫ υ =
      (transferMap (f.comp g) σ ≫ (transferConj (f.comp g) s).hom) ≫
        conjMap ((transferComp f g s).hom ≫ transferMap g φ ≫ ψ) := by
  rw [Category.assoc, Category.assoc, hψ, conjMap_comp, conjMap_comp, Category.assoc,
    ← Category.assoc (transferMap g φ), ← transferMap_comp, hφ, transferMap_comp,
    transferMap_comp, Category.assoc, Category.assoc, transferConj_naturality_assoc,
    ← transferComp_naturality_assoc, transferComp_conj_assoc, Category.assoc]

/-- A morphism `β : g ⟶ g'` of Morita contexts with `ψ' ∘ β_* = ψ` gives
`(ψ' ∘ g'_*φ) ∘ (1 ∘ β)_* = ψ ∘ g_*φ` on the composites with `φ : f_*s ⟶ t`. -/
theorem transferMapLeft_compMap_id_left {s : Context A A.op} {t : Context B B.op}
    {u : Context C C.op} (f : Context A B) {g g' : Context B C} (β : g ⟶ g')
    (φ : transfer f s ⟶ t) {ψ : transfer g t ⟶ u} {ψ' : transfer g' t ⟶ u}
    (hβ : transferMapLeft β t ≫ ψ' = ψ) :
    transferMapLeft (compMap (𝟙 f) β) s ≫ (transferComp f g' s).hom ≫ transferMap g' φ ≫ ψ' =
      (transferComp f g s).hom ≫ transferMap g φ ≫ ψ := by
  rw [transferComp_naturality_left_assoc, transferMapLeft_id, transferMap_id, Category.id_comp,
    transferMapLeft_comp_transferMap_assoc, hβ]

/-- A morphism `α : f ⟶ f'` of Morita contexts with `φ' ∘ α_* = φ` gives
`(ψ ∘ g_*φ') ∘ (α ∘ 1)_* = ψ ∘ g_*φ` on the composites with `ψ : g_*t ⟶ u`. -/
theorem transferMapLeft_compMap_id_right {s : Context A A.op} {t : Context B B.op}
    {u : Context C C.op} {f f' : Context A B} (α : f ⟶ f') (g : Context B C)
    {φ : transfer f s ⟶ t} {φ' : transfer f' s ⟶ t} (hα : transferMapLeft α s ≫ φ' = φ)
    (ψ : transfer g t ⟶ u) :
    transferMapLeft (compMap α (𝟙 g)) s ≫ (transferComp f' g s).hom ≫ transferMap g φ' ≫ ψ =
      (transferComp f g s).hom ≫ transferMap g φ ≫ ψ := by
  rw [transferComp_naturality_left_assoc, transferMapLeft_id, Category.id_comp,
    ← Category.assoc (transferMap g (transferMapLeft α s)), ← transferMap_comp, hα]

/-- The associativity isomorphism of Morita contexts is compatible with the two ways of
composing three morphisms `φ : f_*s ⟶ t`, `ψ : g_*t ⟶ u` and `χ : h_*u ⟶ v`. -/
theorem transferMapLeft_assoc {s : Context A A.op} {t : Context B B.op} {u : Context C C.op}
    {v : Context D D.op} (f : Context A B) (g : Context B C) (h : Context C D)
    (φ : transfer f s ⟶ t) (ψ : transfer g t ⟶ u) (χ : transfer h u ⟶ v) :
    transferMapLeft (assoc f g h).hom s ≫ (transferComp f (g.comp h) s).hom ≫
        transferMap (g.comp h) φ ≫ (transferComp g h t).hom ≫ transferMap h ψ ≫ χ =
      (transferComp (f.comp g) h s).hom ≫
        transferMap h ((transferComp f g s).hom ≫ transferMap g φ ≫ ψ) ≫ χ := by
  rw [transferComp_naturality_assoc, transferComp_assoc_assoc, transferMap_comp,
    transferMap_comp, Category.assoc, Category.assoc]

/-- The left unit isomorphism of Morita contexts is compatible with the composite of the
canonical isomorphism `(1_A)_*s ≅ s` and a morphism `φ : f_*s ⟶ t`. -/
theorem transferMapLeft_leftUnitor {s : Context A A.op} {t : Context B B.op} (f : Context A B)
    (φ : transfer f s ⟶ t) :
    transferMapLeft (leftUnitor f).hom s ≫ φ =
      (transferComp (refl A) f s).hom ≫ transferMap f (transferRefl s).hom ≫ φ := by
  rw [transferComp_refl_left, Category.assoc]

/-- The right unit isomorphism of Morita contexts is compatible with the composite of a
morphism `φ : f_*s ⟶ t` and the canonical isomorphism `(1_B)_*t ≅ t`. -/
theorem transferMapLeft_rightUnitor {s : Context A A.op} {t : Context B B.op} (f : Context A B)
    (φ : transfer f s ⟶ t) :
    transferMapLeft (rightUnitor f).hom s ≫ φ =
      (transferComp f (refl B) s).hom ≫ transferMap (refl B) φ ≫ (transferRefl t).hom := by
  rw [transferComp_refl_right, Category.assoc, transferRefl_naturality]

/-- If `φ' ∘ α_* = φ` for an isomorphism `α : f ≅ f'` of Morita contexts, then
`φ ∘ (α⁻¹)_* = φ'`. -/
theorem transferMapLeft_inv_comp {s : Context A A.op} {t : Context B B.op} {f f' : Context A B}
    (α : f ≅ f') {φ : transfer f s ⟶ t} {φ' : transfer f' s ⟶ t}
    (h : transferMapLeft α.hom s ≫ φ' = φ) : transferMapLeft α.inv s ≫ φ = φ' := by
  rw [← h, ← Category.assoc, ← transferMapLeft_comp, Iso.inv_hom_id, transferMapLeft_id,
    Category.id_comp]

end Context

end Morita
