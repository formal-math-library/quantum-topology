import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.FusionTower.Dagger
import Canon.Lemmas.TensorCat.FusionTower.Whisker

/-!
# The trace of the limit category of a tower

Let `A` be an object of a C*-fusion category `C`, with Frobenius–Perron dimension `δ`, and let
`W_n` be its tower. On the endomorphisms of level `n` of an object `z` of the limit category,
the morphisms `W_n ⊗ z ⟶ W_n ⊗ z`, take `δ⁻ⁿ` times the Frobenius–Perron trace. These
functionals are compatible with the amplifications, because the trace of `𝟙_A ⊗ x` is `δ` times
the trace of `x`, and so they define a trace on the endomorphisms of `z` in the limit category.

## Main definitions

* `TensorCat.towerTrace A z n`: the functional of level `n`.
* `TensorCat.TowerLimit.tr z`: the trace on the endomorphisms of `z` in the limit category. It is
  not normalised: its value at the identity is the Frobenius–Perron dimension of `z`.

## Main results

* `TensorCat.TowerLimit.tr_comp_comm`: the trace is tracial across objects.
* `TensorCat.TowerLimit.eq_zero_of_tr_comp_dagger`: it is faithful.
* `TensorCat.TowerLimit.tr_whiskerRight`: tensoring with the identity of `z` on the right
  multiplies the trace by the Frobenius–Perron dimension of `z`.
-/

universe v u

open CategoryTheory MonoidalCategory ComplexConjugate

open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

attribute [local instance] DaggerCategory.starRingEnd DaggerCategory.starModuleEnd

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] {A : C}

/-- The trace of level `n` on the endomorphisms of `z` in the tower of `A`: the Frobenius–Perron
trace of `W_n ⊗ z` divided by the `n`-th power of the Frobenius–Perron dimension of `A`. -/
noncomputable def towerTrace (A : C) (z : C) (n : ℕ) : TowerHom A n z z →ₗ[ℂ] ℂ :=
  ((FPdim A : ℂ)⁻¹) ^ n • fpTrace (towerObj A n ⊗ z)

/-- The functional of level `n` is `δ⁻ⁿ` times the Frobenius–Perron trace. -/
theorem towerTrace_apply (z : C) (n : ℕ) (x : TowerHom A n z z) :
    towerTrace A z n x = ((FPdim A : ℂ)⁻¹) ^ n * fpTrace (towerObj A n ⊗ z) x :=
  rfl

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C] [DaggerCategory C]
  [IsCStarFusion C]

/-- The traces of the levels are compatible with amplification. -/
theorem towerTrace_towerAmp (hA : FPdim A ≠ 0) (z : C) (n : ℕ) (x : TowerHom A n z z) :
    towerTrace A z (n + 1) (towerAmp A n z z x) = towerTrace A z n x := by
  have hA' : (FPdim A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA
  have h1 : fpTrace (towerObj A (n + 1) ⊗ z) (towerAmp A n z z x) =
      fpTrace (A ⊗ (towerObj A n ⊗ z)) (A ◁ x) :=
    fpTrace_conj (α_ A (towerObj A n) z).symm (A ◁ x)
  rw [towerTrace_apply, towerTrace_apply, h1, fpTrace_whiskerLeft, pow_succ]
  field_simp

/-- The functionals of the levels are compatible with the iterated amplifications. -/
theorem towerTrace_towerAmpLE (hA : FPdim A ≠ 0) (z : C) {m n : ℕ} (h : m ≤ n)
    (x : TowerHom A m z z) :
    towerTrace A z n (towerAmpLE A z z h x) = towerTrace A z m x := by
  induction h with
  | refl => rw [towerAmpLE_refl]
  | step h ih => rw [towerAmpLE_succ A z z h, towerTrace_towerAmp hA, ih]

namespace TowerLimit

/-- The trace of the limit category as a function, for `FPdim A ≠ 0`. -/
private noncomputable def trFun (hA : FPdim A ≠ 0) (z : TowerLimit A) (f : z ⟶ z) : ℂ :=
  DirectLimit.lift (fun _ _ h => towerAmpLE A z.obj z.obj h)
    (fun n x => towerTrace A z.obj n x)
    (fun _ _ h x => (towerTrace_towerAmpLE hA z.obj h x).symm) f

/-- The value of `trFun` on the class of a morphism `x` of level `n` is `towerTrace A z.obj n x`. -/
private theorem trFun_homMk (hA : FPdim A ≠ 0) (z : TowerLimit A) (n : ℕ)
    (x : TowerHom A n z.obj z.obj) : trFun hA z (homMk n x) = towerTrace A z.obj n x :=
  rfl

/-- The trace of the endomorphisms of an object `z` of the limit category: on the morphisms of
level `n` it is the Frobenius–Perron trace of `W_n ⊗ z` divided by the `n`-th power of the
Frobenius–Perron dimension of `A`. It is not normalised: its value at the identity is the
Frobenius–Perron dimension of `z`. When the Frobenius–Perron dimension of `A` is zero the
trace is defined to be zero. -/
noncomputable def tr (z : TowerLimit A) : End z →ₗ[ℂ] ℂ :=
  if hA : FPdim A = 0 then 0 else
    { toFun := trFun hA z
      map_add' := fun f g => by
        obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ (show z ⟶ z from f) (show z ⟶ z from g)
        exact ((congrArg (trFun hA z) (homMk_add n x y).symm).trans (trFun_homMk hA z n _)).trans
          ((map_add (towerTrace A z.obj n) x y).trans
            (congrArg₂ (· + ·) (trFun_homMk hA z n x).symm (trFun_homMk hA z n y).symm))
      map_smul' := fun r f => by
        obtain ⟨n, x, rfl⟩ := exists_homMk (show z ⟶ z from f)
        exact ((congrArg (trFun hA z) (homMk_smul n r x).symm).trans (trFun_homMk hA z n _)).trans
          ((map_smul (towerTrace A z.obj n) r x).trans
            (congrArg (r • ·) (trFun_homMk hA z n x).symm)) }

/-- The trace of the class of a morphism of level `n`. -/
theorem tr_homMk (hA : FPdim A ≠ 0) {z : TowerLimit A} (n : ℕ)
    (x : TowerHom A n z.obj z.obj) :
    tr z (homMk n x) = ((FPdim A : ℂ)⁻¹) ^ n * fpTrace (towerObj A n ⊗ z.obj) x := by
  rw [tr, dif_neg hA]
  exact trFun_homMk hA z n x

/-- The trace is tracial across the objects of the limit category. -/
theorem tr_comp_comm (hA : FPdim A ≠ 0) {p q : TowerLimit A} (f : p ⟶ q) (g : q ⟶ p) :
    tr p (f ≫ g) = tr q (g ≫ f) := by
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_homMk₂ f g
  rw [homMk_comp_homMk, homMk_comp_homMk, tr_homMk hA, tr_homMk hA, fpTrace_comp_comm]

/-- The trace of the image of an endomorphism of `C` is its Frobenius–Perron trace. -/
theorem tr_ofHom (hA : FPdim A ≠ 0) {c : C} (g : c ⟶ c) : tr ⟨c⟩ (ofHom A g) = fpTrace c g := by
  have h : fpTrace c ((λ_ c).inv ≫ (𝟙_ C ◁ g) ≫ (λ_ c).hom) = fpTrace (𝟙_ C ⊗ c) (𝟙_ C ◁ g) :=
    fpTrace_conj (λ_ c) (𝟙_ C ◁ g)
  have h' : (λ_ c).inv ≫ (𝟙_ C ◁ g) ≫ (λ_ c).hom = g := by
    simp
  rw [h'] at h
  rw [ofHom, tr_homMk hA, pow_zero, one_mul]
  exact h.symm

/-- The trace of the identity of `z` is the Frobenius–Perron dimension of `z`. -/
theorem tr_id (hA : FPdim A ≠ 0) (z : TowerLimit A) : tr z (𝟙 z) = FPdim z.obj := by
  have h := tr_ofHom (A := A) hA (𝟙 z.obj)
  rw [ofHom_id, fpTrace_id] at h
  exact h

/-- On the endomorphisms of the unit object the trace is normalised. -/
theorem tr_one (hA : FPdim A ≠ 0) : tr (⟨𝟙_ C⟩ : TowerLimit A) 1 = 1 := by
  have h := tr_id hA (⟨𝟙_ C⟩ : TowerLimit A)
  rw [show FPdim (𝟙_ C) = 1 from FrobeniusPerron.FPdim_unit ℂ, Complex.ofReal_one] at h
  exact h

/-- The trace is faithful. -/
theorem eq_zero_of_tr_comp_dagger (hA : 0 < FPdim A) {p q : TowerLimit A} (f : p ⟶ q)
    (h : tr p (f ≫ dagger f) = 0) : f = 0 := by
  obtain ⟨n, x, rfl⟩ := exists_homMk f
  rw [dagger_homMk, homMk_comp_homMk, tr_homMk hA.ne'] at h
  have hA' : ((FPdim A : ℂ)⁻¹) ^ n ≠ 0 :=
    pow_ne_zero n (inv_ne_zero (Complex.ofReal_ne_zero.2 hA.ne'))
  rw [(fpTrace_comp_dagger_eq_zero_iff x).1 ((mul_eq_zero.1 h).resolve_left hA'), homMk_zero]

/-- Tensoring an endomorphism with the identity of `z` on the right multiplies its trace by the
Frobenius–Perron dimension of `z`. -/
theorem tr_whiskerRight (hA : FPdim A ≠ 0) {p : TowerLimit A} (x : p ⟶ p) (z : C) :
    tr ⟨p.obj ⊗ z⟩ (whiskerRight x z) = FPdim z * tr p x := by
  obtain ⟨n, x, rfl⟩ := exists_homMk x
  have h : fpTrace (towerObj A n ⊗ (p.obj ⊗ z))
      ((α_ (towerObj A n) p.obj z).inv ≫ x ▷ z ≫ (α_ (towerObj A n) p.obj z).hom) =
      fpTrace ((towerObj A n ⊗ p.obj) ⊗ z) (x ▷ z) :=
    fpTrace_conj (α_ (towerObj A n) p.obj z) (x ▷ z)
  rw [whiskerRight_homMk, tr_homMk hA, tr_homMk hA, h, fpTrace_whiskerRight]
  ring

end TowerLimit

end TensorCat
