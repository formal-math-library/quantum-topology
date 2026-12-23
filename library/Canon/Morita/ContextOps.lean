/-
Inverse and composite of Morita contexts.
-/
import Canon.Lemmas.Morita.Context
import Canon.Lemmas.Morita.Ext

/-!
# Operations on Morita contexts

* `Morita.Context.ofPairing`: a Morita context from two isomorphisms `ε : N ⊗_B M ≅ A` and
  `θ : M ⊗_A N ≅ B` (the pairings `(n, m)` and `[m, n]`) with `m · (n, m') = [m, n] · m'` and
  `(n, m) · n' = n · [m, n']`; its `η` is the inverse of `θ`.
* `Morita.Context.symm`: the inverse Morita context, between `B` and `A`.
* `Morita.Context.comp`: the composite of a Morita context between `A` and `B` and one between
  `B` and `C`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

/-- The morphism of Morita contexts given by maps `f : M ⟶ M'` and `g : N ⟶ N'` of bimodules
that preserve the two pairings: `η'⁻¹ (f m ⊗ g n) = η⁻¹ (m ⊗ n)` and
`ε' (g n ⊗ f m) = ε (n ⊗ m)`. -/
def homMk {c c' : Context A B} (f : c.M ⟶ c'.M) (g : c.N ⟶ c'.N)
    (h₁ : f ▷ c.N ≫ c'.M ◁ g ≫ c'.unit.inv = c.unit.inv)
    (h₂ : g ▷ c.M ≫ c'.N ◁ f ≫ c'.counit.hom = c.counit.hom) : c ⟶ c' where
  f := f
  g := g
  unit_comp := by
    rw [← cancel_mono c'.unit.inv, Category.assoc, Category.assoc, h₁, Iso.hom_inv_id,
      Iso.hom_inv_id]
  comp_counit := h₂

@[simp]
theorem homMk_f {c c' : Context A B} (f : c.M ⟶ c'.M) (g : c.N ⟶ c'.N)
    (h₁ : f ▷ c.N ≫ c'.M ◁ g ≫ c'.unit.inv = c.unit.inv)
    (h₂ : g ▷ c.M ≫ c'.N ◁ f ≫ c'.counit.hom = c.counit.hom) : Hom.f (homMk f g h₁ h₂) = f :=
  rfl

@[simp]
theorem homMk_g {c c' : Context A B} (f : c.M ⟶ c'.M) (g : c.N ⟶ c'.N)
    (h₁ : f ▷ c.N ≫ c'.M ◁ g ≫ c'.unit.inv = c.unit.inv)
    (h₂ : g ▷ c.M ≫ c'.N ◁ f ≫ c'.counit.hom = c.counit.hom) : Hom.g (homMk f g h₁ h₂) = g :=
  rfl

/-- The isomorphism of Morita contexts given by isomorphisms `f : M ≅ M'` and `g : N ≅ N'` of
bimodules that preserve the two pairings. -/
def isoMk {c c' : Context A B} (f : c.M ≅ c'.M) (g : c.N ≅ c'.N)
    (h₁ : f.hom ▷ c.N ≫ c'.M ◁ g.hom ≫ c'.unit.inv = c.unit.inv)
    (h₂ : g.hom ▷ c.M ≫ c'.N ◁ f.hom ≫ c'.counit.hom = c.counit.hom) : c ≅ c' where
  hom := homMk f.hom g.hom h₁ h₂
  inv := homMk f.inv g.inv
    (by
      rw [← h₁, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc,
        whiskerLeft_inv_hom_assoc])
    (by
      rw [← h₂, ← whisker_exchange_assoc, inv_hom_whiskerRight_assoc,
        whiskerLeft_inv_hom_assoc])
  hom_inv_id := Hom.ext (by simp) (by simp)
  inv_hom_id := Hom.ext (by simp) (by simp)

/-- The Morita context with bimodules `M`, `N`, counit `ε : N ⊗_B M ≅ A` and unit the inverse
of `θ : M ⊗_A N ≅ B`, the triangle conditions being stated for `θ`:
`m · ε (n ⊗ m') = θ (m ⊗ n) · m'` and `ε (n ⊗ m) · n' = n · θ (m ⊗ n')`, as equalities of maps
of bimodules. -/
def ofPairing (M : B ⟶ A) (N : A ⟶ B) (ε : N ≫ M ≅ 𝟙 A) (θ : M ≫ N ≅ 𝟙 B)
    (h₁ : (α_ M N M).hom ≫ M ◁ ε.hom ≫ (ρ_ M).hom = θ.hom ▷ M ≫ (λ_ M).hom)
    (h₂ : (α_ N M N).inv ≫ ε.hom ▷ N ≫ (λ_ N).hom = N ◁ θ.hom ≫ (ρ_ N).hom) : Context A B where
  M := M
  N := N
  counit := ε
  unit := θ.symm
  left_triangle := by
    rw [← cancel_epi (θ.hom ▷ M), ← comp_whiskerRight_assoc]
    simp only [Iso.symm_hom, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    exact h₁
  right_triangle := by
    rw [← cancel_epi (N ◁ θ.hom), ← whiskerLeft_comp_assoc]
    simp only [Iso.symm_hom, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
    exact h₂

/-- The inverse of a Morita context `(M, N, ε, η)` between `A` and `B`: the Morita context
`(N, M, η⁻¹, ε⁻¹)` between `B` and `A`. -/
def symm (c : Context A B) : Context B A :=
  ofPairing c.N c.M c.unit.symm c.counit
    (Alg2.hom₂_ext₃ fun n m n' => by simpa using (c.lsmul_counit n m n').symm)
    (Alg2.hom₂_ext₃' fun m n m' => by simpa using (c.rsmul_counit m n m').symm)

/-- The counit `(N ⊗ N') ⊗ (M' ⊗ M) ≅ A` of the composite of two Morita contexts:
`(n ⊗ n') ⊗ (m' ⊗ m) ↦ ε (n ⊗ ε' (n' ⊗ m') · m)`. -/
def compCounit (c : Context A B) (d : Context B C) : (c.N ≫ d.N) ≫ d.M ≫ c.M ≅ 𝟙 A :=
  α_ c.N d.N (d.M ≫ c.M) ≪≫
    whiskerLeftIso c.N ((α_ d.N d.M c.M).symm ≪≫ whiskerRightIso d.counit c.M ≪≫ λ_ c.M) ≪≫
    c.counit

/-- The inverse `(M' ⊗ M) ⊗ (N ⊗ N') ≅ C` of the unit of the composite of two Morita contexts:
`(m' ⊗ m) ⊗ (n ⊗ n') ↦ η'⁻¹ (m' ⊗ η⁻¹ (m ⊗ n) · n')`. -/
def compUnitInv (c : Context A B) (d : Context B C) : (d.M ≫ c.M) ≫ c.N ≫ d.N ≅ 𝟙 C :=
  α_ d.M c.M (c.N ≫ d.N) ≪≫
    whiskerLeftIso d.M ((α_ c.M c.N d.N).symm ≪≫ whiskerRightIso c.unit.symm d.N ≪≫ λ_ d.N) ≪≫
    d.unit.symm

@[simp]
theorem compCounit_hom_tmul (c : Context A B) (d : Context B C) (n : c.N.carrier)
    (n' : d.N.carrier) (m' : d.M.carrier) (m : c.M.carrier) :
    (compCounit c d).hom (tmul (c.N ≫ d.N).str (d.M ≫ c.M).str (tmul c.N.str d.N.str n n')
        (tmul d.M.str c.M.str m' m)) =
      c.counit.hom (tmul c.N.str c.M.str n
        (c.M.str.lsmul (d.counit.hom (tmul d.N.str d.M.str n' m')) m)) := by
  simp [compCounit]

@[simp]
theorem compUnitInv_hom_tmul (c : Context A B) (d : Context B C) (m' : d.M.carrier)
    (m : c.M.carrier) (n : c.N.carrier) (n' : d.N.carrier) :
    (compUnitInv c d).hom (tmul (d.M ≫ c.M).str (c.N ≫ d.N).str (tmul d.M.str c.M.str m' m)
        (tmul c.N.str d.N.str n n')) =
      d.unit.inv (tmul d.M.str d.N.str m'
        (d.N.str.lsmul (c.unit.inv (tmul c.M.str c.N.str m n)) n')) := by
  simp [compUnitInv]

/-- The composite of a Morita context `(M, N, ε, η)` between `A` and `B` and a Morita context
`(M', N', ε', η')` between `B` and `C`: the Morita context between `A` and `C` with bimodules
`M' ⊗_B M` and `N ⊗_B N'`, whose counit is `(n ⊗ n') ⊗ (m' ⊗ m) ↦ ε (n ⊗ ε' (n' ⊗ m') · m)` and
whose unit is inverse to `(m' ⊗ m) ⊗ (n ⊗ n') ↦ η'⁻¹ (m' ⊗ η⁻¹ (m ⊗ n) · n')`. -/
def comp (c : Context A B) (d : Context B C) : Context A C :=
  ofPairing (d.M ≫ c.M) (c.N ≫ d.N) (compCounit c d) (compUnitInv c d)
    (Alg2.hom₂_ext₂₂₂ fun m₁' m₁ n n' m₂' m₂ => by
      simp
      rw [c.rsmul_counit, ← d.rsmul_counit, tmul_rsmul]
      simp)
    (Alg2.hom₂_ext₂₂₂' fun n₁ n₁' m' m n₂ n₂' => by
      simp
      rw [← d.lsmul_counit, c.lsmul_counit, tmul_rsmul]
      simp)

end Context

end Morita
