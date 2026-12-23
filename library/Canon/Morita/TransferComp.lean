/-
The transfer of a Morita context along an identity and along a composite.
-/
import Canon.Lemmas.Morita.ExtNested
import Canon.Morita.ContextCoherence
import Canon.Morita.Transfer

/-!
# Transfer along identities and composites

The transfer `f_*s` of a Morita context `s` between `A` and `Aᵒᵖ` along a Morita context `f`
between `A` and `B` is compatible with the identity contexts and with the composition of Morita
contexts, up to canonical isomorphisms.

## Main definitions

* `Morita.Alg2.flipComp M N : flip N ≫ flip M ≅ flip (M ≫ N)`, `n ⊗ m ↦ m ⊗ n`, and
  `Morita.Alg2.flipId A : flip (𝟙 A) ≅ 𝟙 Aᵒᵖ`.
* `Morita.Context.transferRefl s : (1_A)_*s ≅ s`.
* `Morita.Context.transferComp f g s : (f ∘ g)_*s ≅ g_*(f_*s)`.
-/

universe u

open CategoryTheory Bicategory MulOpposite

namespace Morita

namespace Alg2

open Bimodule

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

/-- The isomorphism `N̲ ⊗ M̲ ≅ (M ⊗ N)̲` of `(Cᵒᵖ, Aᵒᵖ)`-bimodules, `n ⊗ m ↦ m ⊗ n`, for an
`(A, B)`-bimodule `M` and a `(B, C)`-bimodule `N`. -/
def flipComp (M : A ⟶ B) (N : B ⟶ C) : flip N ≫ flip M ≅ flip (M ≫ N) :=
  BimoduleCat.isoMk (M := flip N ≫ flip M) (N := flip (M ≫ N)) (flipSwap M N)
    (Tensor.isHom_of_tmul (fun _ _ _ => rfl) fun _ _ _ => rfl)

@[simp]
theorem flipComp_hom_tmul (M : A ⟶ B) (N : B ⟶ C) (n : N.carrier) (m : M.carrier) :
    (flipComp M N).hom (tmul (flip N).str (flip M).str n m) = tmul M.str N.str m n :=
  rfl

@[simp]
theorem flipComp_inv_tmul (M : A ⟶ B) (N : B ⟶ C) (m : M.carrier) (n : N.carrier) :
    (flipComp M N).inv (tmul M.str N.str m n) = tmul (flip N).str (flip M).str n m :=
  rfl

/-- The isomorphism `A̲ ≅ Aᵒᵖ` of `(Aᵒᵖ, Aᵒᵖ)`-bimodules from the flip of the identity bimodule
of `A` to the identity bimodule of `Aᵒᵖ`, an element of `A` being read in `Aᵒᵖ`. -/
def flipId (A : Alg2.{u} k) : flip (𝟙 A) ≅ 𝟙 A.op :=
  BimoduleCat.isoMk (M := flip (𝟙 A)) (N := 𝟙 A.op) (opEquiv A) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

@[simp]
theorem flipId_hom_apply (A : Alg2.{u} k) (a : A.carrier) : (flipId A).hom a = opEquiv A a :=
  rfl

end Alg2

namespace Context

open Bimodule

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k}

/-- The map `a₁ ⊗ (m ⊗ a₂) ↦ a₁ · m · a₂` of `(Aᵒᵖ, A)`-bimodules underlying
`transferRefl`. -/
def transferReflM (s : Context A A.op) : (transfer (refl A) s).M ≅ s.M :=
  whiskerRightIso (Alg2.flipId A) (s.M ≫ 𝟙 A) ≪≫ λ_ (s.M ≫ 𝟙 A) ≪≫ ρ_ s.M

/-- The map `(a₁ ⊗ n) ⊗ a₂ ↦ a₁ · n · a₂` of `(A, Aᵒᵖ)`-bimodules underlying
`transferRefl`. -/
def transferReflN (s : Context A A.op) : (transfer (refl A) s).N ≅ s.N :=
  whiskerLeftIso (𝟙 A ≫ s.N) (Alg2.flipId A) ≪≫ ρ_ (𝟙 A ≫ s.N) ≪≫ λ_ s.N

@[simp]
theorem transferReflM_hom_tmul (s : Context A A.op) (a₁ : A.carrier) (m : s.M.carrier)
    (a₂ : A.carrier) :
    (transferReflM s).hom (tmul (Alg2.flip (𝟙 A)).str (s.M ≫ 𝟙 A).str a₁
        (tmul s.M.str (𝟙 A : A ⟶ A).str m a₂)) =
      s.M.str.rsmul (op a₂) (s.M.str.lsmul (Alg2.opEquiv A a₁) m) :=
  rfl

@[simp]
theorem transferReflN_hom_tmul (s : Context A A.op) (a₁ : A.carrier) (n : s.N.carrier)
    (a₂ : A.carrier) :
    (transferReflN s).hom (tmul (𝟙 A ≫ s.N).str (Alg2.flip (𝟙 A)).str
        (tmul (𝟙 A : A ⟶ A).str s.N.str a₁ n) a₂) =
      s.N.str.lsmul a₁ (s.N.str.rsmul (op (Alg2.opEquiv A a₂)) n) :=
  rfl

theorem transferRefl_unit_inv (s : Context A A.op) :
    (transferReflM s).hom ▷ (transfer (refl A) s).N ≫ s.M ◁ (transferReflN s).hom ≫ s.unit.inv =
      (transfer (refl A) s).unit.inv := by
  refine Alg2.hom₂_ext₃₃ fun (a₁ : A.carrier) (m : s.M.carrier) (a₂ : A.carrier)
    (a₁' : A.carrier) (n : s.N.carrier) (a₂' : A.carrier) => ?_
  show s.unit.inv (tmul s.M.str s.N.str
      (s.M.str.rsmul (op a₂) (s.M.str.lsmul (Alg2.opEquiv A a₁) m))
      (s.N.str.lsmul a₁' (s.N.str.rsmul (op (Alg2.opEquiv A a₂')) n))) =
    (𝟙 A.op : A.op ⟶ A.op).str.lsmul (Alg2.opEquiv A a₁)
      ((𝟙 A.op : A.op ⟶ A.op).str.rsmul (op (Alg2.opEquiv A a₂'))
        (s.unit.inv (tmul s.M.str s.N.str m (s.N.str.lsmul (a₂ * a₁') n))))
  rw [← s.M.str.lsmul_rsmul, Alg2.map_lsmul_tmul, s.N.str.lsmul_rsmul, Alg2.map_tmul_rsmul,
    tmul_rsmul, map_mul]
  rfl

theorem transferRefl_counit (s : Context A A.op) :
    (transferReflN s).hom ▷ (transfer (refl A) s).M ≫ s.N ◁ (transferReflM s).hom ≫
        s.counit.hom =
      (transfer (refl A) s).counit.hom := by
  refine Alg2.hom₂_ext₃₃' fun (a₁' : A.carrier) (n : s.N.carrier) (a₂' : A.carrier)
    (a₁ : A.carrier) (m : s.M.carrier) (a₂ : A.carrier) => ?_
  show s.counit.hom (tmul s.N.str s.M.str
      (s.N.str.lsmul a₁' (s.N.str.rsmul (op (Alg2.opEquiv A a₂')) n))
      (s.M.str.rsmul (op a₂) (s.M.str.lsmul (Alg2.opEquiv A a₁) m))) =
    (𝟙 A : A ⟶ A).str.lsmul a₁' ((𝟙 A : A ⟶ A).str.rsmul (op a₂)
      (s.counit.hom (tmul s.N.str s.M.str n
        (s.M.str.lsmul (Alg2.opEquiv A a₂' * Alg2.opEquiv A a₁) m))))
  rw [Alg2.map_lsmul_tmul, Alg2.map_tmul_rsmul, tmul_rsmul, map_mul]
  rfl

/-- The isomorphism `(1_A)_*s ≅ s` of Morita contexts between `A` and `Aᵒᵖ` from the transfer
of `s` along the identity Morita context of `A`: on the bimodules,
`a₁ ⊗ (m ⊗ a₂) ↦ a₁ · m · a₂` and `(a₁ ⊗ n) ⊗ a₂ ↦ a₁ · n · a₂`. -/
def transferRefl (s : Context A A.op) : transfer (refl A) s ≅ s :=
  isoMk (c := transfer (refl A) s) (c' := s) (transferReflM s) (transferReflN s)
    (transferRefl_unit_inv s) (transferRefl_counit s)

@[simp]
theorem transferRefl_hom_f (s : Context A A.op) :
    (transferRefl s).hom.f = (transferReflM s).hom :=
  rfl

@[simp]
theorem transferRefl_hom_g (s : Context A A.op) :
    (transferRefl s).hom.g = (transferReflN s).hom :=
  rfl

/-- The map `(n₁ ⊗ n₁') ⊗ (m ⊗ (n₂ ⊗ n₂')) ↦ n₁' ⊗ ((n₁ ⊗ (m ⊗ n₂)) ⊗ n₂')` of
`(Cᵒᵖ, C)`-bimodules underlying `transferComp`. -/
def transferCompM (f : Context A B) (g : Context B C) (s : Context A A.op) :
    (transfer (f.comp g) s).M ≅ (transfer g (transfer f s)).M :=
  whiskerRightIso (Alg2.flipComp f.N g.N).symm (s.M ≫ f.N ≫ g.N) ≪≫
    α_ (Alg2.flip g.N) (Alg2.flip f.N) (s.M ≫ f.N ≫ g.N) ≪≫
    whiskerLeftIso (Alg2.flip g.N)
      (whiskerLeftIso (Alg2.flip f.N) (α_ s.M f.N g.N).symm ≪≫
        (α_ (Alg2.flip f.N) (s.M ≫ f.N) g.N).symm)

/-- The map `((m₁' ⊗ m₁) ⊗ n) ⊗ (m₂' ⊗ m₂) ↦ (m₁' ⊗ ((m₁ ⊗ n) ⊗ m₂)) ⊗ m₂'` of
`(C, Cᵒᵖ)`-bimodules underlying `transferComp`. -/
def transferCompN (f : Context A B) (g : Context B C) (s : Context A A.op) :
    (transfer (f.comp g) s).N ≅ (transfer g (transfer f s)).N :=
  whiskerLeftIso ((g.M ≫ f.M) ≫ s.N) (Alg2.flipComp g.M f.M).symm ≪≫
    (α_ ((g.M ≫ f.M) ≫ s.N) (Alg2.flip f.M) (Alg2.flip g.M)).symm ≪≫
    whiskerRightIso
      (whiskerRightIso (α_ g.M f.M s.N) (Alg2.flip f.M) ≪≫ α_ g.M (f.M ≫ s.N) (Alg2.flip f.M))
      (Alg2.flip g.M)

@[simp]
theorem transferCompM_hom_tmul (f : Context A B) (g : Context B C) (s : Context A A.op)
    (n₁ : f.N.carrier) (n₁' : g.N.carrier) (m : s.M.carrier) (n₂ : f.N.carrier)
    (n₂' : g.N.carrier) :
    (transferCompM f g s).hom
        (tmul (Alg2.flip (f.N ≫ g.N)).str (s.M ≫ f.N ≫ g.N).str (tmul f.N.str g.N.str n₁ n₁')
          (tmul s.M.str (f.N ≫ g.N).str m (tmul f.N.str g.N.str n₂ n₂'))) =
      tmul (Alg2.flip g.N).str ((transfer f s).M ≫ g.N).str n₁'
        (tmul (transfer f s).M.str g.N.str
          (tmul (Alg2.flip f.N).str (s.M ≫ f.N).str n₁ (tmul s.M.str f.N.str m n₂)) n₂') :=
  rfl

@[simp]
theorem transferCompN_hom_tmul (f : Context A B) (g : Context B C) (s : Context A A.op)
    (m₁' : g.M.carrier) (m₁ : f.M.carrier) (n : s.N.carrier) (m₂' : g.M.carrier)
    (m₂ : f.M.carrier) :
    (transferCompN f g s).hom
        (tmul ((g.M ≫ f.M) ≫ s.N).str (Alg2.flip (g.M ≫ f.M)).str
          (tmul (g.M ≫ f.M).str s.N.str (tmul g.M.str f.M.str m₁' m₁) n)
          (tmul g.M.str f.M.str m₂' m₂)) =
      tmul (g.M ≫ (transfer f s).N).str (Alg2.flip g.M).str
        (tmul g.M.str (transfer f s).N.str m₁'
          (tmul (f.M ≫ s.N).str (Alg2.flip f.M).str (tmul f.M.str s.N.str m₁ n) m₂)) m₂' :=
  rfl

set_option maxRecDepth 8000 in
theorem transferComp_unit_inv (f : Context A B) (g : Context B C) (s : Context A A.op) :
    (transferCompM f g s).hom ▷ (transfer (f.comp g) s).N ≫
        (transfer g (transfer f s)).M ◁ (transferCompN f g s).hom ≫
          (transfer g (transfer f s)).unit.inv =
      (transfer (f.comp g) s).unit.inv := by
  refine Alg2.hom₂_ext_flip₂₃₃₂ fun (n₁ : f.N.carrier) (n₁' : g.N.carrier) (m : s.M.carrier)
    (n₂ : f.N.carrier) (n₂' : g.N.carrier) (m₁' : g.M.carrier) (m₁ : f.M.carrier)
    (n : s.N.carrier) (m₂' : g.M.carrier) (m₂ : f.M.carrier) => ?_
  exact congrArg (fun z => Alg2.opEquiv C (g.unit.inv z))
    (tmul_rsmul (s := g.M.str) (t := g.N.str)
      (f.unit.inv (tmul f.M.str f.N.str
        (f.M.str.rsmul (op ((Alg2.opEquiv A).symm (s.unit.inv (tmul s.M.str s.N.str m
          (s.N.str.lsmul (f.counit.hom (tmul f.N.str f.M.str n₂
            (f.M.str.lsmul (g.counit.hom (tmul g.N.str g.M.str n₂' m₁')) m₁))) n))))) m₂) n₁))
      m₂' n₁')

set_option maxRecDepth 8000 in
theorem transferComp_counit (f : Context A B) (g : Context B C) (s : Context A A.op) :
    (transferCompN f g s).hom ▷ (transfer (f.comp g) s).M ≫
        (transfer g (transfer f s)).N ◁ (transferCompM f g s).hom ≫
          (transfer g (transfer f s)).counit.hom =
      (transfer (f.comp g) s).counit.hom := by
  refine Alg2.hom₂_ext_flip₃₂₂₃ fun (m₁' : g.M.carrier) (m₁ : f.M.carrier) (n : s.N.carrier)
    (m₂' : g.M.carrier) (m₂ : f.M.carrier) (n₁ : f.N.carrier) (n₁' : g.N.carrier)
    (m : s.M.carrier) (n₂ : f.N.carrier) (n₂' : g.N.carrier) => ?_
  exact congrArg (fun z => g.unit.inv (tmul g.M.str g.N.str m₁' (g.N.str.lsmul
      (f.unit.inv (tmul f.M.str f.N.str m₁ (f.N.str.lsmul (s.counit.hom (tmul s.N.str s.M.str n
        (s.M.str.lsmul (Alg2.opEquiv A (f.counit.hom z)) m))) n₂))) n₂')))
    (tmul_rsmul (s := f.N.str) (t := f.M.str) (g.counit.hom (tmul g.N.str g.M.str n₁' m₂')) n₁ m₂)

/-- The isomorphism `(f ∘ g)_*s ≅ g_*(f_*s)` of Morita contexts between `C` and `Cᵒᵖ` from the
transfer of `s` along a composite of Morita contexts to its successive transfers: on the
bimodules, `(n₁ ⊗ n₁') ⊗ (m ⊗ (n₂ ⊗ n₂')) ↦ n₁' ⊗ ((n₁ ⊗ (m ⊗ n₂)) ⊗ n₂')` and
`((m₁' ⊗ m₁) ⊗ n) ⊗ (m₂' ⊗ m₂) ↦ (m₁' ⊗ ((m₁ ⊗ n) ⊗ m₂)) ⊗ m₂'`. -/
def transferComp (f : Context A B) (g : Context B C) (s : Context A A.op) :
    transfer (f.comp g) s ≅ transfer g (transfer f s) :=
  isoMk (c := transfer (f.comp g) s) (c' := transfer g (transfer f s)) (transferCompM f g s)
    (transferCompN f g s) (transferComp_unit_inv f g s) (transferComp_counit f g s)

@[simp]
theorem transferComp_hom_f (f : Context A B) (g : Context B C) (s : Context A A.op) :
    (transferComp f g s).hom.f = (transferCompM f g s).hom :=
  rfl

@[simp]
theorem transferComp_hom_g (f : Context A B) (g : Context B C) (s : Context A A.op) :
    (transferComp f g s).hom.g = (transferCompN f g s).hom :=
  rfl

end Context

end Morita
