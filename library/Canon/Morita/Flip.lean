/-
The flip of a bimodule and of a Morita context to the opposite algebras.
-/
import Canon.Morita.Conjugate

/-!
# The flip of a bimodule and of a Morita context

Let `A`, `B` be algebras over a commutative ring `k`, with opposite algebras `Aᵒᵖ`, `Bᵒᵖ`.

## Main definitions

* `Morita.Bimodule.flip`: the flip of an `(A, B)`-bimodule, a `(Bᵒᵖ, Aᵒᵖ)`-bimodule on the same
  `k`-module.
* `Morita.Alg2.flip`, `Morita.Alg2.flipMap`: the flip of a 1-cell `A ⟶ B` of the Morita
  bicategory, a 1-cell `Bᵒᵖ ⟶ Aᵒᵖ`, and of a map of bimodules, which is the same map.
* `Morita.Context.flip`: the flip of a Morita context between `A` and `B`, a Morita context
  between `Bᵒᵖ` and `Aᵒᵖ`.
* `Morita.Context.flipMap`: the flip of a morphism of Morita contexts.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Bimodule

variable {k : Type u} [CommRing k] {A B C : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring C] [Algebra k C] {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y]

/-- The flip of an `(A, B)`-bimodule `X`: the `(Bᵒᵖ, Aᵒᵖ)`-bimodule on the same `k`-module in
which `b : Bᵒᵖ` acts on the left as the element `b` of `B` acted on the right, and `a : Aᵒᵖ`
acts on the right as the element `a` of `A` acted on the left. -/
def flip (s : Bimodule k A B X) : Bimodule k Bᵐᵒᵖ Aᵐᵒᵖ X where
  lsmul := s.rsmul
  rsmul := s.lsmul.comp (AlgEquiv.opOp k A).symm.toAlgHom
  lsmul_rsmul b a x := (s.lsmul_rsmul a.unop.unop b x).symm

@[simp]
theorem flip_lsmul_apply (s : Bimodule k A B X) (b : Bᵐᵒᵖ) (x : X) :
    s.flip.lsmul b x = s.rsmul b x :=
  rfl

@[simp]
theorem flip_rsmul_apply (s : Bimodule k A B X) (a : Aᵐᵒᵖᵐᵒᵖ) (x : X) :
    s.flip.rsmul a x = s.lsmul a.unop.unop x :=
  rfl

/-- The isomorphism `Y̲ ⊗_{Bᵒᵖ} X̲ ≃ X ⊗_B Y`, `y ⊗ x ↦ x ⊗ y`, for an `(A, B)`-bimodule `X` and
a `(B, C)`-bimodule `Y` with flips `X̲` and `Y̲`. -/
def Tensor.flipSwap (s : Bimodule k A B X) (t : Bimodule k B C Y) :
    Tensor t.flip s.flip ≃ₗ[k] Tensor s t :=
  LinearEquiv.ofLinearMap
    (Tensor.lift (tmul s t).flip fun b y x => (tmul_rsmul (unop b) x y).symm)
    (Tensor.lift (tmul t.flip s.flip).flip fun b x y =>
      (tmul_rsmul (s := t.flip) (t := s.flip) (op b) y x).symm)
    (by ext x y; rfl) (by ext y x; rfl)

@[simp]
theorem Tensor.flipSwap_tmul (s : Bimodule k A B X) (t : Bimodule k B C Y) (y : Y) (x : X) :
    Tensor.flipSwap s t (tmul t.flip s.flip y x) = tmul s t x y :=
  rfl

end Bimodule

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

/-- The flip `M̲ : Bᵒᵖ ⟶ Aᵒᵖ` of an `(A, B)`-bimodule `M`: the same `k`-module, with
`b · m · a` the element `a · m · b` of `M`. -/
def flip (M : A ⟶ B) : B.op ⟶ A.op :=
  { carrier := M.carrier
    addCommGroup := M.addCommGroup
    module := M.module
    str := Bimodule.flip M.str }

@[simp]
theorem flip_lsmul_apply (M : A ⟶ B) (b : B.op) (x : (flip M).carrier) :
    (flip M).str.lsmul b x = M.str.rsmul (MulOpposite.op ((opEquiv B).symm b)) x :=
  rfl

@[simp]
theorem flip_rsmul_apply (M : A ⟶ B) (a : A.op.carrierᵐᵒᵖ) (x : (flip M).carrier) :
    (flip M).str.rsmul a x = M.str.lsmul ((opEquiv A).symm a.unop) x :=
  rfl

/-- The flip of a map `f : M ⟶ M'` of `(A, B)`-bimodules: the same map, from `M̲` to `M̲'`. -/
def flipMap {M M' : A ⟶ B} (f : M ⟶ M') : flip M ⟶ flip M' :=
  BimoduleCat.Hom.mk' (BimoduleCat.Hom.toLinearMap f : M.carrier →ₗ[k] M'.carrier)
    ⟨fun b x => map_rsmul f (MulOpposite.op ((opEquiv B).symm b)) x,
      fun a x => map_lsmul f ((opEquiv A).symm a.unop) x⟩

@[simp]
theorem flipMap_apply {M M' : A ⟶ B} (f : M ⟶ M') (x : (flip M).carrier) :
    flipMap f x = f x :=
  rfl

/-- The isomorphism `N̲ ⊗_{Bᵒᵖ} M̲ ≃ M ⊗_B N`, `n ⊗ m ↦ m ⊗ n`. -/
def flipSwap (M : A ⟶ B) (N : B ⟶ C) : (flip N ≫ flip M).carrier ≃ₗ[k] (M ≫ N).carrier :=
  Tensor.flipSwap (A := A.carrier) (B := B.carrier) (C := C.carrier) M.str N.str

@[simp]
theorem flipSwap_tmul (M : A ⟶ B) (N : B ⟶ C) (n : (flip N).carrier) (m : (flip M).carrier) :
    flipSwap M N (tmul (flip N).str (flip M).str n m) = tmul M.str N.str m n :=
  rfl

end Alg2

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The `k`-linear equivalence `N̲ ⊗_{Aᵒᵖ} M̲ ≃ Bᵒᵖ`, `n ⊗ m ↦ η⁻¹ (m ⊗ n)`, of a Morita context
`(M, N, ε, η)` between `A` and `B`; an element of `B` is read in `Bᵒᵖ`. -/
def flipCounitEquiv (f : Context A B) :
    (Alg2.flip f.N ≫ Alg2.flip f.M).carrier ≃ₗ[k] (𝟙 B.op : B.op ⟶ B.op).carrier :=
  (Alg2.flipSwap f.M f.N).trans ((Alg2.isoLinearEquiv f.unit.symm).trans (Alg2.opEquiv B))

/-- The `k`-linear equivalence `M̲ ⊗_{Bᵒᵖ} N̲ ≃ Aᵒᵖ`, `m ⊗ n ↦ ε (n ⊗ m)`, of a Morita context
`(M, N, ε, η)` between `A` and `B`; an element of `A` is read in `Aᵒᵖ`. -/
def flipUnitInvEquiv (f : Context A B) :
    (Alg2.flip f.M ≫ Alg2.flip f.N).carrier ≃ₗ[k] (𝟙 A.op : A.op ⟶ A.op).carrier :=
  (Alg2.flipSwap f.N f.M).trans ((Alg2.isoLinearEquiv f.counit).trans (Alg2.opEquiv A))

theorem flipCounitEquiv_tmul (f : Context A B) (n : f.N.carrier) (m : f.M.carrier) :
    flipCounitEquiv f (tmul (Alg2.flip f.N).str (Alg2.flip f.M).str n m) =
      Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str m n)) :=
  rfl

theorem flipUnitInvEquiv_tmul (f : Context A B) (m : f.M.carrier) (n : f.N.carrier) :
    flipUnitInvEquiv f (tmul (Alg2.flip f.M).str (Alg2.flip f.N).str m n) =
      Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n m)) :=
  rfl

/-- The map `n ⊗ m ↦ η⁻¹ (m ⊗ n)` is a map of `(Bᵒᵖ, Bᵒᵖ)`-bimodules. -/
theorem flipCounitEquiv_isHom (f : Context A B) :
    IsHom (Alg2.flip f.N ≫ Alg2.flip f.M).str (𝟙 B.op : B.op ⟶ B.op).str
      (flipCounitEquiv f).toLinearMap :=
  Tensor.isHom_of_tmul
    (fun b (n : f.N.carrier) (m : f.M.carrier) => by
      show Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str m
          (f.N.str.rsmul (op ((Alg2.opEquiv B).symm b)) n))) =
        b * Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str m n))
      rw [Alg2.map_tmul_rsmul, Alg2.id_rsmul_apply]
      rfl)
    fun c (n : f.N.carrier) (m : f.M.carrier) => by
      show Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str
          (f.M.str.lsmul ((Alg2.opEquiv B).symm c.unop) m) n)) =
        Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str m n)) * c.unop
      rw [Alg2.map_lsmul_tmul, Alg2.id_lsmul_apply]
      rfl

/-- The map `m ⊗ n ↦ ε (n ⊗ m)` is a map of `(Aᵒᵖ, Aᵒᵖ)`-bimodules. -/
theorem flipUnitInvEquiv_isHom (f : Context A B) :
    IsHom (Alg2.flip f.M ≫ Alg2.flip f.N).str (𝟙 A.op : A.op ⟶ A.op).str
      (flipUnitInvEquiv f).toLinearMap :=
  Tensor.isHom_of_tmul
    (fun a (m : f.M.carrier) (n : f.N.carrier) => by
      show Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n
          (f.M.str.rsmul (op ((Alg2.opEquiv A).symm a)) m))) =
        a * Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n m))
      rw [Alg2.map_tmul_rsmul, Alg2.id_rsmul_apply]
      rfl)
    fun c (m : f.M.carrier) (n : f.N.carrier) => by
      show Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str
          (f.N.str.lsmul ((Alg2.opEquiv A).symm c.unop) n) m)) =
        Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n m)) * c.unop
      rw [Alg2.map_lsmul_tmul, Alg2.id_lsmul_apply]
      rfl

/-- The counit `N̲ ⊗_{Aᵒᵖ} M̲ ≅ Bᵒᵖ` of the flip of a Morita context `(M, N, ε, η)` between `A`
and `B`: `n ⊗ m ↦ η⁻¹ (m ⊗ n)`, an element of `B` read in `Bᵒᵖ`. -/
def flipCounit (f : Context A B) : Alg2.flip f.N ≫ Alg2.flip f.M ≅ 𝟙 B.op :=
  BimoduleCat.isoMk (flipCounitEquiv f) (flipCounitEquiv_isHom f)

/-- The inverse `M̲ ⊗_{Bᵒᵖ} N̲ ≅ Aᵒᵖ` of the unit of the flip of a Morita context
`(M, N, ε, η)` between `A` and `B`: `m ⊗ n ↦ ε (n ⊗ m)`, an element of `A` read in `Aᵒᵖ`. -/
def flipUnitInv (f : Context A B) : Alg2.flip f.M ≫ Alg2.flip f.N ≅ 𝟙 A.op :=
  BimoduleCat.isoMk (flipUnitInvEquiv f) (flipUnitInvEquiv_isHom f)

@[simp]
theorem flipCounit_hom_tmul (f : Context A B) (n : (Alg2.flip f.N).carrier)
    (m : (Alg2.flip f.M).carrier) :
    (flipCounit f).hom (tmul (Alg2.flip f.N).str (Alg2.flip f.M).str n m) =
      Alg2.opEquiv B (f.unit.inv (tmul f.M.str f.N.str m n)) :=
  rfl

@[simp]
theorem flipUnitInv_hom_tmul (f : Context A B) (m : (Alg2.flip f.M).carrier)
    (n : (Alg2.flip f.N).carrier) :
    (flipUnitInv f).hom (tmul (Alg2.flip f.M).str (Alg2.flip f.N).str m n) =
      Alg2.opEquiv A (f.counit.hom (tmul f.N.str f.M.str n m)) :=
  rfl

theorem flip_left_triangle (f : Context A B) :
    (α_ (Alg2.flip f.M) (Alg2.flip f.N) (Alg2.flip f.M)).hom ≫
        Alg2.flip f.M ◁ (flipCounit f).hom ≫ (ρ_ (Alg2.flip f.M)).hom =
      (flipUnitInv f).hom ▷ Alg2.flip f.M ≫ (λ_ (Alg2.flip f.M)).hom :=
  Alg2.hom₂_ext₃ fun m n m' => (f.rsmul_counit m' n m).symm

theorem flip_right_triangle (f : Context A B) :
    (α_ (Alg2.flip f.N) (Alg2.flip f.M) (Alg2.flip f.N)).inv ≫
        (flipCounit f).hom ▷ Alg2.flip f.N ≫ (λ_ (Alg2.flip f.N)).hom =
      Alg2.flip f.N ◁ (flipUnitInv f).hom ≫ (ρ_ (Alg2.flip f.N)).hom :=
  Alg2.hom₂_ext₃' fun n m n' => (f.lsmul_counit n' m n).symm

/-- The *flip* `f̲` of a Morita context `f = (M, N, ε, η)` between `A` and `B`: the Morita
context between `Bᵒᵖ` and `Aᵒᵖ` whose bimodules are the flips `M̲`, an
`(Aᵒᵖ, Bᵒᵖ)`-bimodule, and `N̲`, a `(Bᵒᵖ, Aᵒᵖ)`-bimodule, whose counit `N̲ ⊗_{Aᵒᵖ} M̲ ≅ Bᵒᵖ` is
`n ⊗ m ↦ η⁻¹ (m ⊗ n)` and whose unit is inverse to `M̲ ⊗_{Bᵒᵖ} N̲ ≅ Aᵒᵖ`, `m ⊗ n ↦ ε (n ⊗ m)`;
here an element of `B` is read as an element of `Bᵒᵖ`, and likewise for `A`.

Convention: a Morita context is written `(M, N, ε, η)` with `ε : N ⊗_B M ≅ A` and `η : B ≅ M ⊗_A N`; the source's unit is `ε⁻¹` and its counit is `η⁻¹`.

See more: schommer-pries-thesis-2d-extended-tqft p.265
See more: schommer-pries-thesis-2d-extended-tqft p.265 -/
def flip (f : Context A B) : Context B.op A.op :=
  ofPairing (Alg2.flip f.M) (Alg2.flip f.N) (flipCounit f) (flipUnitInv f)
    (flip_left_triangle f) (flip_right_triangle f)

theorem flipMap_unit_inv {f f' : Context A B} (p : f ⟶ f') :
    Alg2.flipMap p.f ▷ f.flip.N ≫ f'.flip.M ◁ Alg2.flipMap p.g ≫ f'.flip.unit.inv =
      f.flip.unit.inv :=
  Alg2.hom₂_ext₂ fun (m : f.M.carrier) (n : f.N.carrier) => by
    show flipUnitInvEquiv f' (tmul (Alg2.flip f'.M).str (Alg2.flip f'.N).str (p.f m) (p.g n)) =
      flipUnitInvEquiv f (tmul (Alg2.flip f.M).str (Alg2.flip f.N).str m n)
    rw [flipUnitInvEquiv_tmul, flipUnitInvEquiv_tmul, p.counit_apply n m]

theorem flipMap_counit {f f' : Context A B} (p : f ⟶ f') :
    Alg2.flipMap p.g ▷ f.flip.M ≫ f'.flip.N ◁ Alg2.flipMap p.f ≫ f'.flip.counit.hom =
      f.flip.counit.hom :=
  Alg2.hom₂_ext₂ fun (n : f.N.carrier) (m : f.M.carrier) => by
    show flipCounitEquiv f' (tmul (Alg2.flip f'.N).str (Alg2.flip f'.M).str (p.g n) (p.f m)) =
      flipCounitEquiv f (tmul (Alg2.flip f.N).str (Alg2.flip f.M).str n m)
    rw [flipCounitEquiv_tmul, flipCounitEquiv_tmul, p.unit_inv_apply m n]

/-- The flip `p̲ : f̲ ⟶ f̲'` of a morphism `p = (f, g)` of Morita contexts between `A` and `B`:
the same two maps, as maps between the flipped bimodules. -/
def flipMap {f f' : Context A B} (p : f ⟶ f') : f.flip ⟶ f'.flip :=
  homMk (c := f.flip) (c' := f'.flip) (Alg2.flipMap p.f) (Alg2.flipMap p.g)
    (flipMap_unit_inv p) (flipMap_counit p)

@[simp]
theorem flipMap_f {f f' : Context A B} (p : f ⟶ f') : Hom.f (flipMap p) = Alg2.flipMap p.f :=
  rfl

@[simp]
theorem flipMap_g {f f' : Context A B} (p : f ⟶ f') : Hom.g (flipMap p) = Alg2.flipMap p.g :=
  rfl

/-- The flip of an identity morphism is an identity morphism. -/
@[simp]
theorem flipMap_id (f : Context A B) : flipMap (𝟙 f) = 𝟙 f.flip :=
  Hom.ext (Alg2.hom₂_ext_apply fun _ => rfl) (Alg2.hom₂_ext_apply fun _ => rfl)

/-- The flip of a composite is the composite of the flips. -/
@[simp]
theorem flipMap_comp {f f' f'' : Context A B} (p : f ⟶ f') (q : f' ⟶ f'') :
    flipMap (p ≫ q) = flipMap p ≫ flipMap q :=
  Hom.ext (Alg2.hom₂_ext_apply fun _ => rfl) (Alg2.hom₂_ext_apply fun _ => rfl)

end Context

end Morita
