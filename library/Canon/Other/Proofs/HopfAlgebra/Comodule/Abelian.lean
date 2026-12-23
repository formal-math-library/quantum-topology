import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.RingTheory.Flat.Basic
import Canon.Other.Proofs.HopfAlgebra.Comodule

/-!
# Comodules form an abelian category

Kernels, cokernels and finite products of finite-dimensional comodules over a coalgebra are those
of the underlying vector spaces, and the category is abelian.
-/

noncomputable section

open CategoryTheory Limits TensorProduct

namespace Canon

universe v u

variable {k : Type u} [Field k] {H : Type v} [AddCommGroup H] [Module k H] [Coalgebra k H]

namespace FDComodule

section Transfer

variable {A B : Type u} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]

theorem coassoc_natural {c : A →ₗ[k] A ⊗[k] H} {c' : B →ₗ[k] B ⊗[k] H} {f : A →ₗ[k] B}
    (h : f.rTensor H ∘ₗ c = c' ∘ₗ f) :
    f.rTensor (H ⊗[k] H) ∘ₗ (TensorProduct.assoc k A H H).toLinearMap ∘ₗ c.rTensor H ∘ₗ c =
      ((TensorProduct.assoc k B H H).toLinearMap ∘ₗ c'.rTensor H ∘ₗ c') ∘ₗ f := by
  have e : f.rTensor (H ⊗[k] H) ∘ₗ (TensorProduct.assoc k A H H).toLinearMap =
      (TensorProduct.assoc k B H H).toLinearMap ∘ₗ (f.rTensor H).rTensor H :=
    TensorProduct.ext_threefold fun _ _ _ => rfl
  rw [← LinearMap.comp_assoc, e, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (c.rTensor H),
    ← LinearMap.rTensor_comp, h, LinearMap.rTensor_comp, LinearMap.comp_assoc, h]
  simp only [LinearMap.comp_assoc]

theorem comul_natural {c : A →ₗ[k] A ⊗[k] H} {c' : B →ₗ[k] B ⊗[k] H} {f : A →ₗ[k] B}
    (h : f.rTensor H ∘ₗ c = c' ∘ₗ f) :
    f.rTensor (H ⊗[k] H) ∘ₗ (Coalgebra.comul (R := k) (A := H)).lTensor A ∘ₗ c =
      ((Coalgebra.comul (R := k) (A := H)).lTensor B ∘ₗ c') ∘ₗ f := by
  rw [← LinearMap.comp_assoc, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_assoc, h, LinearMap.comp_assoc]

theorem counit_natural {c : A →ₗ[k] A ⊗[k] H} {c' : B →ₗ[k] B ⊗[k] H} {f : A →ₗ[k] B}
    (h : f.rTensor H ∘ₗ c = c' ∘ₗ f) :
    f ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor A ∘ₗ c =
      ((TensorProduct.rid k B).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor B ∘ₗ c') ∘ₗ f := by
  have e : f ∘ₗ (TensorProduct.rid k A).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor A =
      (TensorProduct.rid k B).toLinearMap ∘ₗ
        (Coalgebra.counit (R := k) (A := H)).lTensor B ∘ₗ f.rTensor H :=
    TensorProduct.ext' fun a x => by simp
  simp only [← LinearMap.comp_assoc] at e ⊢
  rw [e]
  simp only [LinearMap.comp_assoc, h]

variable [Module.Finite k A]

/-- The comodule on a subspace, given by an injective map into a comodule which commutes with
the coactions. -/
def ofInjective (V : FDComodule k H) (f : A →ₗ[k] V) (hf : Function.Injective f)
    (c : A →ₗ[k] A ⊗[k] H) (h : f.rTensor H ∘ₗ c = V.coact ∘ₗ f) : FDComodule k H where
  carrier := FGModuleCat.of k A
  coact := c
  coassoc := by
    refine (LinearMap.cancel_left (Module.Flat.rTensor_preserves_injective_linearMap
      (M := H ⊗[k] H) f hf)).mp ?_
    exact (coassoc_natural h).trans ((congrArg (· ∘ₗ f) V.coassoc).trans (comul_natural h).symm)
  counit := by
    refine (LinearMap.cancel_left hf).mp ?_
    exact (counit_natural h).trans (congrArg (· ∘ₗ f) V.counit)

/-- The comodule on a quotient space, given by a surjective map out of a comodule which commutes
with the coactions. -/
def ofSurjective (V : FDComodule k H) (f : V →ₗ[k] A) (hf : Function.Surjective f)
    (c : A →ₗ[k] A ⊗[k] H) (h : f.rTensor H ∘ₗ V.coact = c ∘ₗ f) : FDComodule k H where
  carrier := FGModuleCat.of k A
  coact := c
  coassoc := (LinearMap.cancel_right hf).mp <|
    (coassoc_natural h).symm.trans
      ((congrArg (f.rTensor (H ⊗[k] H) ∘ₗ ·) V.coassoc).trans (comul_natural h))
  counit := (LinearMap.cancel_right hf).mp <|
    (counit_natural h).symm.trans (congrArg (f ∘ₗ ·) V.counit)

end Transfer

section Kernel

variable {V W : FDComodule k H} (f : V ⟶ W)

/-- The coaction preserves the kernel of a map of comodules. -/
theorem coact_mem_range (x : LinearMap.ker f.hom) :
    V.coact x ∈ LinearMap.range ((LinearMap.ker f.hom).subtype.rTensor H) := by
  have hx : f.hom.rTensor H (V.coact x) = 0 := by
    rw [← comm_apply, LinearMap.mem_ker.mp x.2, map_zero]
  exact LinearMap.exact_iff.mp
    (Module.Flat.rTensor_exact H (LinearMap.exact_subtype_ker_map f.hom)) ▸ LinearMap.mem_ker.mpr hx

theorem subtype_rTensor_injective :
    Function.Injective ((LinearMap.ker f.hom).subtype.rTensor H) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.coe_injective

/-- The coaction of the kernel. -/
def kerCoact : LinearMap.ker f.hom →ₗ[k] LinearMap.ker f.hom ⊗[k] H :=
  (LinearEquiv.ofInjective _ (subtype_rTensor_injective f)).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict _ (V.coact ∘ₗ (LinearMap.ker f.hom).subtype) (coact_mem_range f)

theorem kerCoact_spec : (LinearMap.ker f.hom).subtype.rTensor H ∘ₗ kerCoact f =
    V.coact ∘ₗ (LinearMap.ker f.hom).subtype :=
  LinearMap.ext fun x => congrArg Subtype.val
    ((LinearEquiv.ofInjective _ (subtype_rTensor_injective f)).apply_symm_apply
      ⟨V.coact x, coact_mem_range f x⟩)

/-- The kernel of a map of comodules. -/
def kerObj : FDComodule k H :=
  ofInjective V (LinearMap.ker f.hom).subtype Subtype.coe_injective (kerCoact f) (kerCoact_spec f)

/-- The inclusion of the kernel. -/
def kerι : kerObj f ⟶ V :=
  ⟨(LinearMap.ker f.hom).subtype, (kerCoact_spec f).symm⟩

theorem kerι_comp : kerι f ≫ f = 0 :=
  hom_ext fun x => LinearMap.mem_ker.mp x.2

/-- The inclusion of the kernel has the universal property. -/
def kerIsLimit : IsLimit (KernelFork.ofι (kerι f) (kerι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun {U} g hg => ⟨LinearMap.codRestrict _ g.hom fun x => LinearMap.mem_ker.mpr
        (LinearMap.congr_fun (congrArg Hom.hom hg) x), LinearMap.ext fun x => by
      apply subtype_rTensor_injective f
      refine (LinearMap.congr_fun (kerCoact_spec f) _).trans ?_
      refine (comm_apply g x).trans ?_
      exact LinearMap.congr_fun
        (LinearMap.rTensor_comp H (LinearMap.ker f.hom).subtype (LinearMap.codRestrict _ g.hom _))
        (U.coact x)⟩)
    (fun {U} g hg => hom_ext fun x => rfl)
    (fun {U} g hg m hm => hom_ext fun x => Subtype.ext
      (LinearMap.congr_fun (congrArg Hom.hom hm) x))

instance : HasKernels (FDComodule k H) :=
  ⟨fun f => HasLimit.mk ⟨_, kerIsLimit f⟩⟩

/-- The coaction of the cokernel. -/
def cokerCoact : (W ⧸ LinearMap.range f.hom) →ₗ[k] (W ⧸ LinearMap.range f.hom) ⊗[k] H :=
  Submodule.liftQ _ ((LinearMap.range f.hom).mkQ.rTensor H ∘ₗ W.coact) (by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, comm_apply, ← LinearMap.rTensor_comp_apply,
      LinearMap.range_mkQ_comp, LinearMap.rTensor_zero, LinearMap.zero_apply])

theorem cokerCoact_spec : (LinearMap.range f.hom).mkQ.rTensor H ∘ₗ W.coact =
    cokerCoact f ∘ₗ (LinearMap.range f.hom).mkQ :=
  (Submodule.liftQ_mkQ _ _ _).symm

/-- The cokernel of a map of comodules. -/
def cokerObj : FDComodule k H :=
  ofSurjective W (LinearMap.range f.hom).mkQ (Submodule.mkQ_surjective _) (cokerCoact f)
    (cokerCoact_spec f)

/-- The projection to the cokernel. -/
def cokerπ : W ⟶ cokerObj f :=
  ⟨(LinearMap.range f.hom).mkQ, (cokerCoact_spec f).symm⟩

theorem comp_cokerπ : f ≫ cokerπ f = 0 :=
  Hom.ext (LinearMap.range_mkQ_comp f.hom)

/-- The projection to the cokernel has the universal property. -/
def cokerIsColimit : IsColimit (CokernelCofork.ofπ (cokerπ f) (comp_cokerπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {U} g hg => ⟨Submodule.liftQ _ g.hom (by
        rintro _ ⟨x, rfl⟩
        exact LinearMap.congr_fun (congrArg Hom.hom hg) x), by
      refine (LinearMap.cancel_right (Submodule.mkQ_surjective (LinearMap.range f.hom))).mp ?_
      refine LinearMap.ext fun y => ?_
      exact (LinearMap.congr_fun g.comm y).trans
        ((congrFun (congrArg DFunLike.coe (congrArg (LinearMap.rTensor H)
          (Submodule.liftQ_mkQ (LinearMap.range f.hom) g.hom _).symm)) (W.coact y)).trans
          ((LinearMap.rTensor_comp_apply H _ (LinearMap.range f.hom).mkQ (W.coact y)).trans
            (congrArg ((Submodule.liftQ (LinearMap.range f.hom) g.hom _).rTensor H)
              (LinearMap.congr_fun (cokerCoact_spec f) y))))⟩)
    (fun {U} g hg => hom_ext fun x => rfl)
    (fun {U} g hg m hm => hom_ext fun x => Submodule.Quotient.induction_on _ x fun y =>
      LinearMap.congr_fun (congrArg Hom.hom hm) y)

instance : HasCokernels (FDComodule k H) :=
  ⟨fun f => HasColimit.mk ⟨_, cokerIsColimit f⟩⟩

theorem injective_of_mono [Mono f] : Function.Injective f.hom := by
  have h : kerι f = 0 := (cancel_mono f).mp ((kerι_comp f).trans zero_comp.symm)
  exact (injective_iff_map_eq_zero f.hom).mpr fun x hx =>
    LinearMap.congr_fun (congrArg Hom.hom h) ⟨x, LinearMap.mem_ker.mpr hx⟩

theorem surjective_of_epi [Epi f] : Function.Surjective f.hom := by
  have h : cokerπ f = 0 := (cancel_epi f).mp ((comp_cokerπ f).trans comp_zero.symm)
  rw [← LinearMap.range_eq_top, eq_top_iff]
  exact fun x _ => (Submodule.Quotient.mk_eq_zero _).mp
    (LinearMap.congr_fun (congrArg Hom.hom h) x)

/-- A monomorphism is the kernel of its cokernel. -/
def monoIsKernel [Mono f] :
    IsLimit (KernelFork.ofι f (comp_cokerπ f)) :=
  have hf := injective_of_mono f
  have hr {U : FDComodule k H} {g : U ⟶ W} (hg : g ≫ cokerπ f = 0) (x : U) :
      g.hom x ∈ LinearMap.range f.hom :=
    (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun (congrArg Hom.hom hg) x)
  let l {U : FDComodule k H} (g : U ⟶ W) (hg : g ≫ cokerπ f = 0) : U →ₗ[k] V :=
    (LinearEquiv.ofInjective f.hom hf).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ g.hom (hr hg)
  have hl {U : FDComodule k H} (g : U ⟶ W) (hg : g ≫ cokerπ f = 0) : f.hom ∘ₗ l g hg = g.hom :=
    LinearMap.ext fun x => congrArg Subtype.val
      ((LinearEquiv.ofInjective f.hom hf).apply_symm_apply ⟨g.hom x, hr hg x⟩)
  KernelFork.IsLimit.ofι _ _
    (fun {U} g hg => ⟨l (U := U) g hg, by
      refine (LinearMap.cancel_left (Module.Flat.rTensor_preserves_injective_linearMap
        (M := H) f.hom hf)).mp ?_
      rw [← LinearMap.comp_assoc, ← f.comm, LinearMap.comp_assoc, hl g hg, g.comm,
        ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hl g hg]⟩)
    (fun {U} g hg => Hom.ext (hl g hg))
    (fun {U} g hg m hm => hom_ext fun x => hf ((LinearMap.congr_fun (congrArg Hom.hom hm) x).trans
      (LinearMap.congr_fun (hl g hg) x).symm))

/-- An epimorphism is the cokernel of its kernel. -/
def epiIsCokernel [Epi f] :
    IsColimit (CokernelCofork.ofπ f (kerι_comp f)) :=
  have hf := surjective_of_epi f
  let e := f.hom.quotKerEquivOfSurjective hf
  have hk {U : FDComodule k H} {g : V ⟶ U} (hg : kerι f ≫ g = 0) :
      LinearMap.ker f.hom ≤ LinearMap.ker g.hom :=
    fun x hx => LinearMap.congr_fun (congrArg Hom.hom hg) ⟨x, hx⟩
  let l {U : FDComodule k H} (g : V ⟶ U) (hg : kerι f ≫ g = 0) : W →ₗ[k] U :=
    Submodule.liftQ _ g.hom (hk hg) ∘ₗ e.symm.toLinearMap
  have hl {U : FDComodule k H} (g : V ⟶ U) (hg : kerι f ≫ g = 0) : l g hg ∘ₗ f.hom = g.hom :=
    LinearMap.ext fun x =>
      congrArg (Submodule.liftQ _ g.hom (hk hg)) (e.symm_apply_apply (Submodule.Quotient.mk x))
  CokernelCofork.IsColimit.ofπ _ _
    (fun {U} g hg => ⟨l (U := U) g hg, by
      refine (LinearMap.cancel_right hf).mp ?_
      rw [LinearMap.comp_assoc, hl g hg, g.comm, LinearMap.comp_assoc, f.comm,
        ← LinearMap.comp_assoc, ← LinearMap.rTensor_comp, hl g hg]⟩)
    (fun {U} g hg => Hom.ext (hl g hg))
    (fun {U} g hg m hm => hom_ext fun x => by
      obtain ⟨y, rfl⟩ := hf x
      exact (LinearMap.congr_fun (congrArg Hom.hom hm) y).trans
        (LinearMap.congr_fun (hl g hg) y).symm)

instance : IsNormalMonoCategory (FDComodule k H) :=
  ⟨fun f _ => ⟨⟨_, _, comp_cokerπ f, monoIsKernel f⟩⟩⟩

instance : IsNormalEpiCategory (FDComodule k H) :=
  ⟨fun f _ => ⟨⟨_, _, kerι_comp f, epiIsCokernel f⟩⟩⟩

end Kernel

section Products

variable (V W : FDComodule k H)

/-- The coaction of a product of two comodules. -/
def prodCoact : V × W →ₗ[k] (V × W) ⊗[k] H :=
  LinearMap.coprod ((LinearMap.inl k V W).rTensor H ∘ₗ V.coact)
    ((LinearMap.inr k V W).rTensor H ∘ₗ W.coact)

theorem prodCoact_inl : (LinearMap.inl k V W).rTensor H ∘ₗ V.coact =
    prodCoact V W ∘ₗ LinearMap.inl k V W :=
  (LinearMap.coprod_inl _ _).symm

theorem prodCoact_inr : (LinearMap.inr k V W).rTensor H ∘ₗ W.coact =
    prodCoact V W ∘ₗ LinearMap.inr k V W :=
  (LinearMap.coprod_inr _ _).symm

/-- The product of two comodules. -/
def prodObj : FDComodule k H where
  carrier := FGModuleCat.of k (V × W)
  coact := prodCoact V W
  coassoc := LinearMap.prod_ext
    ((coassoc_natural (prodCoact_inl V W)).symm.trans
      ((congrArg (_ ∘ₗ ·) V.coassoc).trans (comul_natural (prodCoact_inl V W))))
    ((coassoc_natural (prodCoact_inr V W)).symm.trans
      ((congrArg (_ ∘ₗ ·) W.coassoc).trans (comul_natural (prodCoact_inr V W))))
  counit := LinearMap.prod_ext
    ((counit_natural (prodCoact_inl V W)).symm.trans
      (congrArg (LinearMap.inl k V W ∘ₗ ·) V.counit))
    ((counit_natural (prodCoact_inr V W)).symm.trans
      (congrArg (LinearMap.inr k V W ∘ₗ ·) W.counit))

theorem prodCoact_fst : V.coact ∘ₗ LinearMap.fst k V W =
    (LinearMap.fst k V W).rTensor H ∘ₗ prodCoact V W := by
  refine LinearMap.prod_ext ?_ ?_ <;> rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
  · rw [← prodCoact_inl, ← LinearMap.comp_assoc _ _ ((LinearMap.fst k V W).rTensor H),
      ← LinearMap.rTensor_comp, LinearMap.fst_comp_inl, LinearMap.rTensor_id]
    rfl
  · rw [← prodCoact_inr, ← LinearMap.comp_assoc _ _ ((LinearMap.fst k V W).rTensor H),
      ← LinearMap.rTensor_comp, LinearMap.fst_comp_inr]
    simp

theorem prodCoact_snd : W.coact ∘ₗ LinearMap.snd k V W =
    (LinearMap.snd k V W).rTensor H ∘ₗ prodCoact V W := by
  refine LinearMap.prod_ext ?_ ?_ <;> rw [LinearMap.comp_assoc, LinearMap.comp_assoc]
  · rw [← prodCoact_inl, ← LinearMap.comp_assoc _ _ ((LinearMap.snd k V W).rTensor H),
      ← LinearMap.rTensor_comp, LinearMap.snd_comp_inl]
    simp
  · rw [← prodCoact_inr, ← LinearMap.comp_assoc _ _ ((LinearMap.snd k V W).rTensor H),
      ← LinearMap.rTensor_comp, LinearMap.snd_comp_inr, LinearMap.rTensor_id]
    rfl

/-- The product cone of two comodules. -/
def prodFan : BinaryFan V W :=
  BinaryFan.mk (P := prodObj V W) ⟨LinearMap.fst k V W, prodCoact_fst V W⟩
    ⟨LinearMap.snd k V W, prodCoact_snd V W⟩

/-- The product of two comodules has the universal property. -/
def prodIsLimit : IsLimit (prodFan V W) :=
  BinaryFan.IsLimit.mk _
    (fun {T} (f : T ⟶ V) (g : T ⟶ W) => (⟨LinearMap.prod f.hom g.hom, LinearMap.ext fun x => by
      change (LinearMap.inl k V W).rTensor H (V.coact (f.hom x)) +
          (LinearMap.inr k V W).rTensor H (W.coact (g.hom x)) =
        (LinearMap.prod f.hom g.hom).rTensor H (T.coact x)
      rw [comm_apply, comm_apply]
      rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
        ← LinearMap.add_apply, ← LinearMap.rTensor_add]
      refine congrArg (fun l : T →ₗ[k] V × W => l.rTensor H (T.coact x)) ?_
      ext y <;> simp⟩ : T ⟶ prodObj V W))
    (fun f g => hom_ext fun x => rfl)
    (fun f g => hom_ext fun x => rfl)
    (fun f g m h₁ h₂ => hom_ext fun x => Prod.ext
      (LinearMap.congr_fun (congrArg Hom.hom h₁) x) (LinearMap.congr_fun (congrArg Hom.hom h₂) x))

/-- The zero comodule. -/
def zeroObj : FDComodule k H where
  carrier := FGModuleCat.of k PUnit.{u + 1}
  coact := 0
  coassoc := Subsingleton.elim _ _
  counit := Subsingleton.elim _ _

instance : HasTerminal (FDComodule k H) :=
  haveI : ∀ U : FDComodule k H, Unique (U ⟶ zeroObj) := fun U =>
    { default := 0, uniq := fun f => hom_ext fun x => Subsingleton.elim (α := PUnit.{u + 1}) _ _ }
  hasTerminal_of_unique zeroObj

instance : HasBinaryProducts (FDComodule k H) :=
  haveI : ∀ {V W : FDComodule k H}, HasLimit (pair V W) :=
    HasLimit.mk ⟨_, prodIsLimit _ _⟩
  hasBinaryProducts_of_hasLimit_pair _

instance : HasFiniteProducts (FDComodule k H) :=
  hasFiniteProducts_of_has_binary_and_terminal

end Products

/-- Finite-dimensional comodules form an abelian category. -/
instance : Abelian (FDComodule k H) where

end FDComodule

end Canon
