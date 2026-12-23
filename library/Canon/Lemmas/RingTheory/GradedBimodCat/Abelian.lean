import Canon.Lemmas.RingTheory.GradedBimodCat.Basic
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The category of graded bimodules is abelian

Kernels and cokernels of morphisms of graded bimodules are the graded sub-bimodule of the
elements sent to zero and the graded quotient bimodule by the image; the direct sum of two graded
bimodules is the product of the groups with the product of the pieces. A monomorphism is an
injective map and the kernel of the projection onto the quotient by its image; an epimorphism is
a surjective map and the cokernel of the inclusion of its kernel.
-/

open CategoryTheory CategoryTheory.Limits MulOpposite

namespace GradedBimodCat

universe u

variable {R : Type u} [CommRing R] {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-! ### Kernels and cokernels -/

section Kernel

variable {M N : GradedBimodCat 𝒜} (f : M ⟶ N)

/-- The kernel of a morphism of graded bimodules: the graded sub-bimodule of the elements that
it sends to zero. -/
def kernel : GradedBimodCat 𝒜 :=
  M.sub f.1.ker
    (fun r x hx => by rw [AddMonoidHom.mem_ker] at hx ⊢; rw [f.2.1, hx, smul_zero])
    (fun r x hx => by rw [AddMonoidHom.mem_ker] at hx ⊢; rw [f.2.2.1, hx, smul_zero])
    (fun i x hx => by rw [AddMonoidHom.mem_ker] at hx ⊢; rw [map_proj, hx, map_zero])

/-- The inclusion of the kernel. -/
def kernelι : kernel f ⟶ M :=
  M.subι _ _ _ _

/-- The inclusion of the kernel is injective. -/
theorem kernelι_injective : Function.Injective (kernelι f).1 :=
  Subtype.val_injective

/-- The image of the inclusion of the kernel consists of the elements sent to zero. -/
theorem range_kernelι (x : M.carrier) : x ∈ (kernelι f).1.range ↔ f.1 x = 0 :=
  ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- The inclusion of the kernel followed by the morphism is zero. -/
theorem kernelι_comp : kernelι f ≫ f = 0 :=
  hom_ext fun x => x.2

/-- The kernel is a kernel in the category of graded bimodules. -/
def kernelIsLimit : IsLimit (KernelFork.ofι (kernelι f) (kernelι_comp f)) :=
  KernelFork.IsLimit.ofι _ _
    (fun g hg => M.subLift _ _ _ _ g fun x => congrArg (fun k : _ ⟶ N => k.1 x) hg)
    (fun _ _ => rfl)
    (fun _ _ _ hm => hom_ext fun x => Subtype.ext (congrArg (fun k : _ ⟶ M => k.1 x) hm))

/-- The cokernel of a morphism of graded bimodules: the graded quotient bimodule by its image. -/
def cokernel : GradedBimodCat 𝒜 :=
  N.quot f.1.range
    (fun r x hx => by obtain ⟨y, rfl⟩ := hx; exact ⟨r • y, f.2.1 r y⟩)
    (fun r x hx => by obtain ⟨y, rfl⟩ := hx; exact ⟨op r • y, f.2.2.1 r y⟩)
    (fun i x hx => by obtain ⟨y, rfl⟩ := hx; exact ⟨M.proj i y, map_proj f i y⟩)

/-- The projection onto the cokernel. -/
def cokernelπ : N ⟶ cokernel f :=
  N.quotπ _ _ _ _

/-- The projection onto the cokernel is surjective. -/
theorem cokernelπ_surjective : Function.Surjective (cokernelπ f).1 :=
  QuotientAddGroup.mk'_surjective _

/-- The projection onto the cokernel vanishes exactly on the image of the morphism. -/
theorem cokernelπ_eq_zero_iff (y : N.carrier) : (cokernelπ f).1 y = 0 ↔ y ∈ f.1.range :=
  QuotientAddGroup.eq_zero_iff y

/-- The morphism followed by the projection onto its cokernel is zero. -/
theorem comp_cokernelπ : f ≫ cokernelπ f = 0 :=
  hom_ext fun x => (cokernelπ_eq_zero_iff f _).2 ⟨x, rfl⟩

/-- The cokernel is a cokernel in the category of graded bimodules. -/
def cokernelIsColimit : IsColimit (CokernelCofork.ofπ (cokernelπ f) (comp_cokernelπ f)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => N.quotDesc _ _ _ _ g fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      exact congrArg (fun k : M ⟶ _ => k.1 y) hg)
    (fun _ _ => rfl)
    (fun _ _ _ hm => hom_ext fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H x => exact congrArg (fun k : N ⟶ _ => k.1 x) hm)

/-- A monomorphism of graded bimodules is injective. -/
theorem injective_of_mono [Mono f] : Function.Injective f.1 := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : kernelι f = 0 := (cancel_mono f).1 ((kernelι_comp f).trans zero_comp.symm)
  exact congrArg (fun k : kernel f ⟶ M => k.1 ⟨x, hx⟩) h

/-- An epimorphism of graded bimodules is surjective. -/
theorem surjective_of_epi [Epi f] : Function.Surjective f.1 := by
  intro y
  have h : cokernelπ f = 0 := (cancel_epi f).1 ((comp_cokernelπ f).trans comp_zero.symm)
  exact (cokernelπ_eq_zero_iff f y).1 (congrArg (fun k : N ⟶ cokernel f => k.1 y) h)

/-- An injective morphism of graded bimodules is a monomorphism. -/
theorem mono_of_injective (hf : Function.Injective f.1) : Mono f :=
  ⟨fun _ _ hgh => hom_ext fun x => hf (congrArg (fun k : _ ⟶ N => k.1 x) hgh)⟩

/-- A surjective morphism of graded bimodules is an epimorphism. -/
theorem epi_of_surjective (hf : Function.Surjective f.1) : Epi f :=
  ⟨fun _ _ hgh => hom_ext fun y => by
    obtain ⟨x, rfl⟩ := hf y
    exact congrArg (fun k : M ⟶ _ => k.1 x) hgh⟩

/-- A morphism with values in the image of an injective morphism factors through it. -/
noncomputable def liftOfInjective (hf : Function.Injective f.1) {W : GradedBimodCat 𝒜}
    (g : W ⟶ N) (hg : ∀ x, g.1 x ∈ f.1.range) : W ⟶ M :=
  have key : ∀ x, f.1 (((AddMonoidHom.ofInjective hf).symm.toAddMonoidHom.comp
      (g.1.codRestrict f.1.range hg)) x) = g.1 x := fun x =>
    AddMonoidHom.apply_ofInjective_symm hf _
  ⟨(AddMonoidHom.ofInjective hf).symm.toAddMonoidHom.comp (g.1.codRestrict f.1.range hg),
    fun r x => hf (by rw [key, g.2.1, f.2.1, key]),
    fun r x => hf (by rw [key, g.2.2.1, f.2.2.1, key]),
    fun j x hx => mem_piece_of_map_mem f hf (by rw [key]; exact g.2.2.2 j x hx)⟩

/-- The factorisation through an injective morphism followed by it is the morphism. -/
theorem liftOfInjective_comp (hf : Function.Injective f.1) {W : GradedBimodCat 𝒜}
    (g : W ⟶ N) (hg : ∀ x, g.1 x ∈ f.1.range) : liftOfInjective f hf g hg ≫ f = g :=
  hom_ext fun _ => AddMonoidHom.apply_ofInjective_symm hf _

/-- A monomorphism of graded bimodules is the kernel of the projection onto its cokernel. -/
@[instance_reducible]
noncomputable def normalMono [Mono f] : NormalMono f where
  Z := cokernel f
  g := cokernelπ f
  w := comp_cokernelπ f
  isLimit := KernelFork.IsLimit.ofι _ _
    (fun g hg => liftOfInjective f (injective_of_mono f) g fun x =>
      (cokernelπ_eq_zero_iff f _).1 (congrArg (fun k : _ ⟶ cokernel f => k.1 x) hg))
    (fun g _ => liftOfInjective_comp f _ g _)
    (fun g _ _ hm => (cancel_mono f).1 (hm.trans (liftOfInjective_comp f _ g _).symm))

/-- A morphism that vanishes on the kernel of a surjective morphism factors through it. -/
noncomputable def descOfSurjective (hf : Function.Surjective f.1) {Z : GradedBimodCat 𝒜}
    (g : M ⟶ Z) (hg : ∀ x, f.1 x = 0 → g.1 x = 0) : N ⟶ Z :=
  have key : ∀ x, g.1 (Function.surjInv hf (f.1 x)) = g.1 x := fun x =>
    sub_eq_zero.1 (by
      rw [← map_sub]
      exact hg _ (by rw [map_sub, Function.surjInv_eq hf, sub_self]))
  ⟨{  toFun := fun y => g.1 (Function.surjInv hf y)
      map_zero' := by
        have h := key 0
        rwa [map_zero, map_zero] at h
      map_add' := fun y y' => by
        obtain ⟨x, rfl⟩ := hf y
        obtain ⟨x', rfl⟩ := hf y'
        rw [← map_add, key, key, key, map_add] },
    fun r y => by
      obtain ⟨x, rfl⟩ := hf y
      change g.1 (Function.surjInv hf (r • f.1 x)) = r • g.1 (Function.surjInv hf (f.1 x))
      rw [← f.2.1, key, key, g.2.1],
    fun r y => by
      obtain ⟨x, rfl⟩ := hf y
      change g.1 (Function.surjInv hf (op r • f.1 x)) = op r • g.1 (Function.surjInv hf (f.1 x))
      rw [← f.2.2.1, key, key, g.2.2.1],
    fun j y hy => by
      obtain ⟨x, rfl⟩ := hf y
      change g.1 (Function.surjInv hf (f.1 x)) ∈ Z.piece j
      rw [← N.proj_of_mem hy, ← map_proj, key]
      exact g.2.2.2 j _ (M.proj_mem j x)⟩

/-- A surjective morphism followed by the factorisation through it is the morphism. -/
theorem comp_descOfSurjective (hf : Function.Surjective f.1) {Z : GradedBimodCat 𝒜}
    (g : M ⟶ Z) (hg : ∀ x, f.1 x = 0 → g.1 x = 0) : f ≫ descOfSurjective f hf g hg = g :=
  hom_ext fun x => sub_eq_zero.1 (by
    change g.1 (Function.surjInv hf (f.1 x)) - g.1 x = 0
    rw [← map_sub]
    exact hg _ (by rw [map_sub, Function.surjInv_eq hf, sub_self]))

/-- An epimorphism of graded bimodules is the cokernel of the inclusion of its kernel. -/
@[instance_reducible]
noncomputable def normalEpi [Epi f] : NormalEpi f where
  W := kernel f
  g := kernelι f
  w := kernelι_comp f
  isColimit := CokernelCofork.IsColimit.ofπ _ _
    (fun g hg => descOfSurjective f (surjective_of_epi f) g fun x hx =>
      congrArg (fun k : kernel f ⟶ _ => k.1 ⟨x, hx⟩) hg)
    (fun g _ => comp_descOfSurjective f _ g _)
    (fun g _ _ hm => (cancel_epi f).1 (hm.trans (comp_descOfSurjective f _ g _).symm))

end Kernel

/-! ### Direct sums -/

section Prod

variable (M N : GradedBimodCat 𝒜)

/-- The direct sum of two graded bimodules: the product of the two groups, with the two actions
on each factor, whose piece of degree `d` is the product of the pieces of degree `d`. -/
def prod : GradedBimodCat 𝒜 where
  carrier := M.carrier × N.carrier
  piece := fun d => (M.piece d).prod (N.piece d)
  isGrading := by
    refine ⟨GradedBimod.isInternal_of_proj _ (fun i => (M.proj i).prodMap (N.proj i))
      (fun i x => ⟨M.proj_mem i x.1, N.proj_mem i x.2⟩)
      (fun i x hx => Prod.ext (M.proj_of_mem hx.1) (N.proj_of_mem hx.2))
      (fun i j hij x hx => Prod.ext (M.proj_of_mem_ne hij hx.1) (N.proj_of_mem_ne hij hx.2))
      (fun x => ?_), fun hr hm => ⟨M.isGrading.2.1 hr hm.1, N.isGrading.2.1 hr hm.2⟩,
      fun hr hm => ⟨M.isGrading.2.2 hr hm.1, N.isGrading.2.2 hr hm.2⟩⟩
    classical
    obtain ⟨s, hs⟩ := M.exists_sum_proj x.1
    obtain ⟨t, ht⟩ := N.exists_sum_proj x.2
    refine ⟨s ∪ t, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_sum]
      exact hs _ Finset.subset_union_left
    · rw [Prod.snd_sum]
      exact ht _ Finset.subset_union_right

/-- The projection of the direct sum onto the first summand. -/
def prodFst : M.prod N ⟶ M :=
  ⟨AddMonoidHom.fst _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ hx => hx.1⟩

/-- The projection of the direct sum onto the second summand. -/
def prodSnd : M.prod N ⟶ N :=
  ⟨AddMonoidHom.snd _ _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ hx => hx.2⟩

/-- The inclusion of the first summand in the direct sum. -/
def prodInl : M ⟶ M.prod N :=
  ⟨AddMonoidHom.inl _ _, fun r _ => Prod.ext rfl (smul_zero r).symm,
    fun r _ => Prod.ext rfl (smul_zero (op r)).symm, fun _ _ hx => ⟨hx, zero_mem _⟩⟩

/-- The inclusion of the second summand in the direct sum. -/
def prodInr : N ⟶ M.prod N :=
  ⟨AddMonoidHom.inr _ _, fun r _ => Prod.ext (smul_zero r).symm rfl,
    fun r _ => Prod.ext (smul_zero (op r)).symm rfl, fun _ _ hx => ⟨zero_mem _, hx⟩⟩

/-- The direct sum of two graded bimodules with its injections and projections. -/
def prodBicone : BinaryBicone M N where
  pt := M.prod N
  fst := prodFst M N
  snd := prodSnd M N
  inl := prodInl M N
  inr := prodInr M N
  inl_fst := rfl
  inl_snd := rfl
  inr_fst := rfl
  inr_snd := rfl

/-- The two projections of the direct sum followed by the inclusions add up to the identity. -/
theorem prodBicone_total :
    prodFst M N ≫ prodInl M N + prodSnd M N ≫ prodInr M N = 𝟙 (M.prod N) :=
  hom_ext fun (x : M.carrier × N.carrier) => Prod.ext (add_zero x.1) (zero_add x.2)

end Prod

instance : HasBinaryBiproducts (GradedBimodCat 𝒜) :=
  ⟨fun M N => HasBinaryBiproduct.mk
    ⟨prodBicone M N, isBinaryBilimitOfTotal _ (prodBicone_total M N)⟩⟩

/-- The category of graded bimodules over a graded commutative ring is abelian, with the sum of
morphisms of `Canon/RingTheory/RouquierComplex.lean`. -/
noncomputable instance abelian : Abelian (GradedBimodCat 𝒜) where
  has_finite_products := hasFiniteProducts_of_has_binary_and_terminal
  has_kernels := ⟨fun f => ⟨⟨⟨_, kernelIsLimit f⟩⟩⟩⟩
  has_cokernels := ⟨fun f => ⟨⟨⟨_, cokernelIsColimit f⟩⟩⟩⟩
  normalMonoOfMono f _ := ⟨normalMono f⟩
  normalEpiOfEpi f _ := ⟨normalEpi f⟩

end GradedBimodCat
