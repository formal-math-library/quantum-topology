import Canon.Subfactor.BimodCat
import Canon.Lemmas.Subfactor.BimoduleClasses
import Canon.Lemmas.Subfactor.EvenPartSemisimple
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Bimodules spanned by twisted central vectors

A vector `x` of a bimodule over an algebra `A` is twisted central for an automorphism `σ` of `A`
when `x a = σ(a) x` for all `a`. Over a simple ring such a vector spans a simple bimodule or is
zero, so that the bimodules spanned by vectors twisted central for the automorphisms of a
submonoid `S` are semisimple. They form a class that contains the regular bimodule and is closed
under tensor products, finite products and direct summands, and each of their simple
sub-bimodules is isomorphic to a twisted bimodule `A_σ` with `σ` in `S`: the algebra `A` with the
right action twisted by `σ`.

## Main results

* `Subfactor.IsTwistedCentral.isSimpleModule_span`: a nonzero twisted central vector spans a
  simple bimodule.
* `Subfactor.twistedSpanned_isMonoidal` and the closure properties after it.
* `Subfactor.IsTwistedSpanned.exists_mem_of_isSimpleModule`,
  `Subfactor.nonempty_iso_of_isTwistedCentral`: the simple sub-bimodules.
* `Subfactor.nonempty_iso_bimodTensor_algBimod`: the tensor square of `A_σ` when `σ ∘ σ` is
  inner.
* `Subfactor.nonempty_iso_biprod`: a module in which every element is `f x + g y` for unique `x`
  and `y` is the direct sum of the sources of `f` and `g`.
* `Subfactor.sq_mem_of_normalizing_unit`: for a simple subalgebra `N` with trivial centraliser
  and `M = N + N u` with `u` a normalising unit outside `N`, the square of `u` lies in `N`.
-/

namespace Subfactor

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra

universe w u

section TwistedCentral

variable {k : Type w} [CommRing k] {A : Type u} [Ring A] [Algebra k A]

/-- A vector `x` of a bimodule over `A` is twisted central for an automorphism `σ` of `A` when
`x a = σ(a) x` for every `a` in `A`. -/
def IsTwistedCentral (σ : A ≃ₐ[k] A) {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (x : X) : Prop :=
  ∀ a : A, ((1 : A) ⊗ₜ[k] op a) • x = (σ a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x

theorem IsTwistedCentral.map {σ : A ≃ₐ[k] A} {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {x : X}
    (hx : IsTwistedCentral σ x) (f : X →ₗ[A ⊗[k] Aᵐᵒᵖ] Y) : IsTwistedCentral σ (f x) := fun a => by
  rw [← map_smul, hx a, map_smul]

theorem IsTwistedCentral.smul_left {σ : A ≃ₐ[k] A} {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {x : X}
    (hx : IsTwistedCentral σ x) (a : A) :
    (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = ((1 : A) ⊗ₜ[k] op (σ.symm a)) • x := by
  rw [hx, AlgEquiv.apply_symm_apply]

/-- The action of the enveloping algebra on a twisted central vector is a left action:
`(a ⊗ b) x = (a σ(b)) x`. -/
theorem IsTwistedCentral.tmul_smul {σ : A ≃ₐ[k] A} {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {x : X}
    (hx : IsTwistedCentral σ x) (a b : A) :
    (a ⊗ₜ[k] op b) • x = ((a * σ b) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x := by
  have h : (a ⊗ₜ[k] op b : A ⊗[k] Aᵐᵒᵖ) = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] op b) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [h, mul_smul, hx b, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem IsTwistedCentral.exists_smul_eq {σ : A ≃ₐ[k] A} {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {x : X}
    (hx : IsTwistedCentral σ x) (r : A ⊗[k] Aᵐᵒᵖ) :
    ∃ a : A, r • x = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x := by
  induction r using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, ?_⟩
    rw [TensorProduct.zero_tmul]
  | tmul a b => exact ⟨a * σ b.unop, hx.tmul_smul a b.unop⟩
  | add r s hr hs =>
    obtain ⟨a, ha⟩ := hr
    obtain ⟨b, hb⟩ := hs
    exact ⟨a + b, by rw [add_smul, ha, hb, TensorProduct.add_tmul, add_smul]⟩

/-- Over a simple ring, a submodule that contains a nonzero left multiple of a twisted central
vector contains the vector. -/
theorem IsTwistedCentral.mem_of_smul_mem [IsSimpleRing A] {σ : A ≃ₐ[k] A}
    {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {x : X} (hx : IsTwistedCentral σ x)
    (T : Submodule (A ⊗[k] Aᵐᵒᵖ) X) {a : A} (ha : a ≠ 0)
    (haT : (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T) : x ∈ T := by
  let J : TwoSidedIdeal A := TwoSidedIdeal.mk' {b : A | (b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T}
    (by
      show ((0 : A) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T
      rw [TensorProduct.zero_tmul, zero_smul (A ⊗[k] Aᵐᵒᵖ) x]
      exact T.zero_mem)
    (by
      intro b c hb hc
      show ((b + c) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T
      rw [TensorProduct.add_tmul, add_smul]
      exact T.add_mem hb hc)
    (by
      intro b hb
      show ((-b) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T
      rw [TensorProduct.neg_tmul, neg_smul]
      exact T.neg_mem hb)
    (by
      intro c b hb
      show ((c * b) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T
      have h : ((c * b) ⊗ₜ[k] (1 : Aᵐᵒᵖ) : A ⊗[k] Aᵐᵒᵖ) =
          (c ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * (b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [h, mul_smul]
      exact T.smul_mem _ hb)
    (by
      intro b c hb
      show ((b * c) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T
      have h : ((b * c) ⊗ₜ[k] (1 : Aᵐᵒᵖ) : A ⊗[k] Aᵐᵒᵖ) =
          (b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * (c ⊗ₜ[k] (1 : Aᵐᵒᵖ)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have h' : ((b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] op (σ.symm c)) : A ⊗[k] Aᵐᵒᵖ) =
          ((1 : A) ⊗ₜ[k] op (σ.symm c)) * (b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, mul_one, one_mul]
      rw [h, mul_smul, hx.smul_left c, ← mul_smul, h', mul_smul]
      exact T.smul_mem _ hb)
  have haJ : a ∈ J := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 haT
  have hJ : J = ⊤ := by
    rcases eq_bot_or_eq_top J with h | h
    · rw [h] at haJ
      exact absurd ((TwoSidedIdeal.mem_bot A).1 haJ) ha
    · exact h
  have h1 : (1 : A) ∈ J := hJ ▸ trivial
  have h2 : (1 : A) ∈ {b : A | (b ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T} :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 h1
  change ((1 : A) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x ∈ T at h2
  rwa [← Algebra.TensorProduct.one_def, one_smul] at h2

/-- Over a simple ring, a nonzero twisted central vector spans a simple bimodule. -/
theorem IsTwistedCentral.isSimpleModule_span [IsSimpleRing A] {σ : A ≃ₐ[k] A}
    {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {x : X} (hx : IsTwistedCentral σ x) (hx0 : x ≠ 0) :
    IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) (Submodule.span (A ⊗[k] Aᵐᵒᵖ) {x}) := by
  rw [isSimpleModule_iff_isAtom]
  refine ⟨fun h => hx0 ((Submodule.span_singleton_eq_bot).1 h), fun T hT => ?_⟩
  by_contra hne
  obtain ⟨y, hyT, hy0⟩ := (Submodule.ne_bot_iff T).1 hne
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 (hT.le hyT)
  obtain ⟨a, ha⟩ := hx.exists_smul_eq r
  rw [ha] at hyT hy0
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hy0 (by rw [TensorProduct.zero_tmul, zero_smul (A ⊗[k] Aᵐᵒᵖ) x])
  have hxT : x ∈ T := hx.mem_of_smul_mem T ha0 hyT
  exact hT.not_ge ((Submodule.span_singleton_le_iff_mem x T).2 hxT)


/-- A bimodule over `A` is spanned by twisted central vectors for a set `S` of automorphisms of
`A` when the vectors that are twisted central for some automorphism in `S` span it. -/
def IsTwistedSpanned (S : Submonoid (A ≃ₐ[k] A)) (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) : Prop :=
  Submodule.span (A ⊗[k] Aᵐᵒᵖ) {x : X | ∃ σ ∈ S, IsTwistedCentral σ x} = ⊤

/-- The class of bimodules spanned by twisted central vectors for `S`. -/
def twistedSpanned (k : Type w) [CommRing k] {A : Type u} [Ring A] [Algebra k A]
    (S : Submonoid (A ≃ₐ[k] A)) : ObjectProperty (BimodCatB k A) :=
  fun X => IsTwistedSpanned S X

variable {S : Submonoid (A ≃ₐ[k] A)}

/-- Over a simple ring, a bimodule spanned by twisted central vectors is semisimple. -/
theorem IsTwistedSpanned.isSemisimpleModule [IsSimpleRing A] {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (h : IsTwistedSpanned S X) : IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) X := by
  refine IsSemisimpleModule.of_sSup_simples_eq_top (eq_top_iff.2 ?_)
  rw [← h]
  refine Submodule.span_le.2 ?_
  rintro x ⟨σ, -, hx⟩
  by_cases hx0 : x = 0
  · rw [hx0]
    exact Submodule.zero_mem _
  · exact (le_sSup (hx.isSimpleModule_span hx0) :
      Submodule.span (A ⊗[k] Aᵐᵒᵖ) {x} ≤ _) (Submodule.mem_span_singleton_self x)

/-- Over a simple ring, every simple sub-bimodule of a bimodule spanned by twisted central
vectors contains a nonzero twisted central vector. -/
theorem IsTwistedSpanned.exists_mem_of_isSimpleModule [IsSimpleRing A]
    {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (h : IsTwistedSpanned S X)
    (T : Submodule (A ⊗[k] Aᵐᵒᵖ) X) (hT : IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) T) :
    ∃ σ ∈ S, ∃ t ∈ T, t ≠ 0 ∧ IsTwistedCentral σ t := by
  have hss := h.isSemisimpleModule
  obtain ⟨C, hC⟩ := exists_isCompl T
  by_contra hcon
  have hzero : ∀ x ∈ {x : X | ∃ σ ∈ S, IsTwistedCentral σ x}, T.projectionOnto C hC x = 0 := by
    rintro x ⟨σ, hσ, hx⟩
    by_contra hne
    exact hcon ⟨σ, hσ, (T.projectionOnto C hC x : X), (T.projectionOnto C hC x).2,
      fun h0 => hne (Subtype.ext h0), hx.map (T.subtype.comp (T.projectionOnto C hC))⟩
  have hall : ∀ x : X, T.projectionOnto C hC x = 0 := by
    intro x
    have hx : x ∈ Submodule.span (A ⊗[k] Aᵐᵒᵖ) {x : X | ∃ σ ∈ S, IsTwistedCentral σ x} := by
      rw [h]
      trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact hzero x hx
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, hx, smul_zero]
  have hnt := IsSimpleModule.nontrivial (A ⊗[k] Aᵐᵒᵖ) T
  obtain ⟨t, ht⟩ := exists_ne (0 : T)
  exact ht ((Submodule.projectionOnto_apply_left hC t).symm.trans (hall t))

theorem isTwistedSpanned_of_surjective {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (f : X ⟶ Y)
    (hf : Function.Surjective f) (hX : IsTwistedSpanned S X) : IsTwistedSpanned S Y := by
  have key : ∀ x ∈ Submodule.span (A ⊗[k] Aᵐᵒᵖ) {x : X | ∃ σ ∈ S, IsTwistedCentral σ x},
      f x ∈ Submodule.span (A ⊗[k] Aᵐᵒᵖ) {y : Y | ∃ σ ∈ S, IsTwistedCentral σ y} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, hσ, hx⟩ := hx
      exact Submodule.subset_span ⟨σ, hσ, hx.map f.hom⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨x, rfl⟩ := hf y
  exact key x (by rw [hX]; trivial)

/-- Over a simple ring, a sub-bimodule of a bimodule spanned by twisted central vectors is
spanned by twisted central vectors. -/
theorem isTwistedSpanned_of_injective [IsSimpleRing A] {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (f : X ⟶ Y) (hf : Function.Injective f) (hY : IsTwistedSpanned S Y) :
    IsTwistedSpanned S X := by
  have hss := hY.isSemisimpleModule
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property f.hom hf LinearMap.id
  exact isTwistedSpanned_of_surjective (ModuleCat.ofHom g)
    (fun x => ⟨f x, LinearMap.congr_fun hg x⟩) hY


/-- The unit of `A` is a central vector of the regular bimodule. -/
theorem isTwistedCentral_one_regularBimod :
    IsTwistedCentral (1 : A ≃ₐ[k] A) (regularBimod.equiv k A 1) := fun a => by
  rw [regularBimod.smul_equiv, regularBimod.smul_equiv]
  simp

theorem isTwistedSpanned_regularBimod : IsTwistedSpanned S (regularBimod k A) := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := (regularBimod.equiv k A).surjective x
  have h : regularBimod.equiv k A a =
      (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • regularBimod.equiv k A 1 := by
    rw [regularBimod.smul_equiv, mul_one, MulOpposite.unop_one, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨1, S.one_mem, isTwistedCentral_one_regularBimod⟩)

/-- The class of a pure tensor of twisted central vectors is twisted central for the composite
automorphism. -/
theorem IsTwistedCentral.tmul {σ τ : A ≃ₐ[k] A} {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} {x : X}
    {y : Y} (hx : IsTwistedCentral σ x) (hy : IsTwistedCentral τ y) :
    IsTwistedCentral (σ * τ) (bimodTensor.tmul (A := A) (B := A) (C := A) x y) := fun a => by
  rw [bimodTensor.smul_tmul, ← Algebra.TensorProduct.one_def, one_smul, hy a,
    ← bimodTensor.tmul_balanced, hx (τ a), bimodTensor.left_smul_tmul]
  rfl

theorem isTwistedSpanned_bimodTensor {X Y : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (hX : IsTwistedSpanned S X) (hY : IsTwistedSpanned S Y) :
    IsTwistedSpanned S (bimodTensor (A := A) (B := A) (C := A) X Y) := by
  have key₁ : ∀ (σ : A ≃ₐ[k] A), σ ∈ S → ∀ x : X, IsTwistedCentral σ x →
      ∀ y ∈ Submodule.span (A ⊗[k] Aᵐᵒᵖ) {y : Y | ∃ τ ∈ S, IsTwistedCentral τ y},
      bimodTensor.tmul (A := A) (B := A) (C := A) x y ∈ Submodule.span (A ⊗[k] Aᵐᵒᵖ)
        {t : bimodTensor (A := A) (B := A) (C := A) X Y | ∃ ρ ∈ S, IsTwistedCentral ρ t} := by
    intro σ hσ x hx y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨τ, hτ, hy⟩ := hy
      exact Submodule.subset_span ⟨σ * τ, S.mul_mem hσ hτ, hx.tmul hy⟩
    | zero => rw [bimodTensor.tmul_zero]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [bimodTensor.tmul_add]; exact Submodule.add_mem _ hy hy'
    | smul r y _ hy =>
      induction r using TensorProduct.induction_on with
      | zero => rw [zero_smul (A ⊗[k] Aᵐᵒᵖ) y, bimodTensor.tmul_zero]; exact Submodule.zero_mem _
      | tmul c d =>
        have h1 : (c ⊗ₜ[k] d : A ⊗[k] Aᵐᵒᵖ) = (c ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] d) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h2 : bimodTensor.tmul (A := A) (B := A) (C := A) x ((c ⊗ₜ[k] d) • y) =
            (σ c ⊗ₜ[k] d) • bimodTensor.tmul (A := A) (B := A) (C := A) x y := by
          rw [h1, mul_smul, ← bimodTensor.tmul_balanced, hx c, bimodTensor.smul_tmul]
        rw [h2]
        exact Submodule.smul_mem _ _ hy
      | add r r' hr hr' =>
        rw [add_smul, bimodTensor.tmul_add]
        exact Submodule.add_mem _ hr hr'
  have key₂ : ∀ x ∈ Submodule.span (A ⊗[k] Aᵐᵒᵖ) {x : X | ∃ σ ∈ S, IsTwistedCentral σ x},
      ∀ y : Y, bimodTensor.tmul (A := A) (B := A) (C := A) x y ∈ Submodule.span (A ⊗[k] Aᵐᵒᵖ)
        {t : bimodTensor (A := A) (B := A) (C := A) X Y | ∃ ρ ∈ S, IsTwistedCentral ρ t} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨σ, hσ, hx⟩ := hx
      exact fun y => key₁ σ hσ x hx y (by rw [hY]; trivial)
    | zero => exact fun y => by rw [bimodTensor.zero_tmul]; exact Submodule.zero_mem _
    | add x x' _ _ hx hx' =>
      exact fun y => by rw [bimodTensor.add_tmul]; exact Submodule.add_mem _ (hx y) (hx' y)
    | smul r x _ hx =>
      induction r using TensorProduct.induction_on with
      | zero =>
        exact fun y => by
          rw [zero_smul (A ⊗[k] Aᵐᵒᵖ) x, bimodTensor.zero_tmul]; exact Submodule.zero_mem _
      | tmul c d =>
        intro y
        have h1 : (c ⊗ₜ[k] d : A ⊗[k] Aᵐᵒᵖ) = (c ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] d) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        have h2 : bimodTensor.tmul (A := A) (B := A) (C := A) ((c ⊗ₜ[k] d) • x) y =
            (c ⊗ₜ[k] (1 : Aᵐᵒᵖ)) •
              bimodTensor.tmul (A := A) (B := A) (C := A) x ((d.unop ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • y) := by
          rw [h1, mul_smul, ← bimodTensor.left_smul_tmul, ← bimodTensor.tmul_balanced,
            MulOpposite.op_unop]
        rw [h2]
        exact Submodule.smul_mem _ _ (hx _)
      | add r r' hr hr' =>
        exact fun y => by
          rw [add_smul, bimodTensor.add_tmul]; exact Submodule.add_mem _ (hr y) (hr' y)
  refine eq_top_iff.2 fun t _ => ?_
  induction t using bimodTensor.induction with
  | h x y => exact key₂ x (by rw [hX]; trivial) y
  | hadd s t hs ht => exact Submodule.add_mem _ (hs trivial) (ht trivial)


/-- Over a simple ring, a bimodule with a jointly injective finite family of maps into bimodules
spanned by twisted central vectors is spanned by twisted central vectors. -/
theorem isTwistedSpanned_of_jointly_injective [IsSimpleRing A] {J : Type} [Finite J]
    (X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) (Y : J → ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)) (f : ∀ j, X ⟶ Y j)
    (hf : ∀ x y : X, (∀ j, f j x = f j y) → x = y) (hY : ∀ j, IsTwistedSpanned S (Y j)) :
    IsTwistedSpanned S X := by
  have hssY : ∀ j, IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) (Y j) := fun j => (hY j).isSemisimpleModule
  have hss : IsSemisimpleModule (A ⊗[k] Aᵐᵒᵖ) X :=
    IsSemisimpleModule.of_injective (LinearMap.pi fun j => (f j).hom)
      (fun x y hxy => hf x y fun j => congrFun hxy j)
  refine eq_top_iff.2 ?_
  rw [← IsSemisimpleModule.sSup_simples_eq_top (A ⊗[k] Aᵐᵒᵖ) X]
  refine sSup_le fun T hT => ?_
  have hT' : IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) T := hT
  have hnt := IsSimpleModule.nontrivial (A ⊗[k] Aᵐᵒᵖ) T
  obtain ⟨t₀, ht₀⟩ := exists_ne (0 : T)
  have hj : ∃ j, (f j).hom.comp T.subtype ≠ 0 := by
    by_contra hall
    refine ht₀ (Subtype.ext (hf _ _ fun j => ?_))
    have h0 : (f j).hom.comp T.subtype = 0 := not_not.1 fun h => hall ⟨j, h⟩
    have := LinearMap.congr_fun h0 t₀
    simpa using this
  obtain ⟨j, hj⟩ := hj
  have hinj : Function.Injective ((f j).hom.comp T.subtype) :=
    (LinearMap.injective_or_eq_zero _).resolve_right hj
  have hrange : IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) (LinearMap.range ((f j).hom.comp T.subtype)) :=
    IsSimpleModule.congr (LinearEquiv.ofInjective _ hinj).symm
  obtain ⟨σ, hσ, y, hy, hy0, hyc⟩ := (hY j).exists_mem_of_isSimpleModule _ hrange
  obtain ⟨t, rfl⟩ := hy
  have htc : IsTwistedCentral σ (t : X) := fun a => by
    have e := hyc a
    have e' : (f j).hom.comp T.subtype (((1 : A) ⊗ₜ[k] op a) • t) =
        (f j).hom.comp T.subtype ((σ a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • t) := by
      rw [map_smul, map_smul]
      exact e
    exact congrArg Subtype.val (hinj e')
  have ht0 : (t : X) ≠ 0 := fun h => hy0 (by
    have : t = 0 := Subtype.ext h
    rw [this, map_zero])
  have hspan : Submodule.span (A ⊗[k] Aᵐᵒᵖ) {(t : X)} = T := by
    have hle : Submodule.span (A ⊗[k] Aᵐᵒᵖ) {(t : X)} ≤ T :=
      (Submodule.span_singleton_le_iff_mem _ _).2 t.2
    rcases (isSimpleModule_iff_isAtom.1 hT').le_iff.1 hle with h | h
    · exact absurd (Submodule.span_singleton_eq_bot.1 h) ht0
    · exact h
  rw [← hspan]
  exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨σ, hσ, htc⟩)

variable (k) in
theorem twistedSpanned_isMonoidal (S : Submonoid (A ≃ₐ[k] A)) :
    (twistedSpanned k S).IsMonoidal where
  prop_unit := isTwistedSpanned_regularBimod
  prop_tensor _ _ hX hY := isTwistedSpanned_bimodTensor hX hY

variable (k) in
theorem twistedSpanned_isStableUnderRetracts [IsSimpleRing A] (S : Submonoid (A ≃ₐ[k] A)) :
    (twistedSpanned k S).IsStableUnderRetracts where
  of_retract r hY :=
    isTwistedSpanned_of_injective r.i
      ((ModuleCat.mono_iff_injective r.i).1 (inferInstanceAs (Mono r.i))) hY

variable (k) in
theorem twistedSpanned_isClosedUnderFiniteProducts [IsSimpleRing A]
    (S : Submonoid (A ≃ₐ[k] A)) : (twistedSpanned k S).IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_jointly_injective (R := A ⊗[k] Aᵐᵒᵖ) (twistedSpanned k S)
    (fun _ _ X Y f hf hY => isTwistedSpanned_of_jointly_injective X Y f hf hY)


/-! ### Twisted bimodules -/

/-- In the bimodule `A_σ`, which is `A` with the right action twisted by `σ`, the unit of `A` is
twisted central for `σ`. -/
theorem isTwistedCentral_algBimod_one (σ : A ≃ₐ[k] A) :
    IsTwistedCentral σ (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) 1) := fun a => by
  rw [algBimod.smul_equiv, algBimod.smul_equiv]
  simp

theorem span_algBimod_one (σ : A ≃ₐ[k] A) :
    Submodule.span (A ⊗[k] Aᵐᵒᵖ) {algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) 1} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨r, rfl⟩ := (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).surjective x
  have h : algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) r =
      (r ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) 1 := by
    rw [algBimod.smul_equiv]
    simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Over a simple ring, the twisted bimodule `A_σ` is simple. -/
theorem isSimpleModule_algBimod [IsSimpleRing A] (σ : A ≃ₐ[k] A) :
    IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) (algBimod (AlgHom.id k A) (σ : A →ₐ[k] A)) := by
  have h0 : algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) 1 ≠ 0 := fun h =>
    one_ne_zero ((algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).injective
      (h.trans (map_zero _).symm))
  have h1 := (isTwistedCentral_algBimod_one σ).isSimpleModule_span h0
  rw [span_algBimod_one] at h1
  exact IsSimpleModule.congr Submodule.topEquiv.symm

/-- For a vector `x` that is twisted central for `σ`, the map of bimodules `A_σ ⟶ X`,
`r ↦ r x`. -/
noncomputable def twistedHom (σ : A ≃ₐ[k] A) {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (x : X)
    (hx : IsTwistedCentral σ x) : algBimod (AlgHom.id k A) (σ : A →ₐ[k] A) ⟶ X :=
  bimodTensor.homOfPure
    (AddMonoidHom.mk' (fun r =>
        ((algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).symm r ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x)
      (fun r r' => by rw [map_add, TensorProduct.add_tmul, add_smul]))
    (fun a b r => by
      simp only [AddMonoidHom.mk'_apply]
      rw [algBimod.equiv_symm_smul, AlgHom.id_apply]
      have h1 : (a ⊗ₜ[k] b : A ⊗[k] Aᵐᵒᵖ) = (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] op b.unop) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, MulOpposite.op_unop]
      have h2 : (((1 : A) ⊗ₜ[k] op b.unop) *
          ((algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).symm r ⊗ₜ[k] (1 : Aᵐᵒᵖ)) :
            A ⊗[k] Aᵐᵒᵖ) =
          ((algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).symm r ⊗ₜ[k] (1 : Aᵐᵒᵖ)) *
            ((1 : A) ⊗ₜ[k] op b.unop) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, mul_one, one_mul]
      rw [h1, mul_smul, ← mul_smul ((1 : A) ⊗ₜ[k] op b.unop), h2, mul_smul, hx b.unop,
        ← mul_smul, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
      rfl)

theorem twistedHom_apply (σ : A ≃ₐ[k] A) {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (x : X)
    (hx : IsTwistedCentral σ x) (r : A) :
    (twistedHom σ x hx).hom (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) r) =
      (r ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x := by
  show ((algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).symm
    (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) r) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • x = _
  rw [AddEquiv.symm_apply_apply]

theorem twistedHom_one (σ : A ≃ₐ[k] A) {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (x : X)
    (hx : IsTwistedCentral σ x) :
    (twistedHom σ x hx).hom (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A) 1) = x := by
  rw [twistedHom_apply, ← Algebra.TensorProduct.one_def, one_smul]

/-- Over a simple ring, a simple bimodule with a nonzero vector that is twisted central for `σ`
is isomorphic to the twisted bimodule `A_σ`. -/
theorem nonempty_iso_of_isTwistedCentral [IsSimpleRing A] (σ : A ≃ₐ[k] A)
    {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)} (hX : IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) X) (x : X)
    (hx : IsTwistedCentral σ x) (hx0 : x ≠ 0) :
    Nonempty (algBimod (AlgHom.id k A) (σ : A →ₐ[k] A) ≅ X) := by
  have hS := isSimpleModule_algBimod (k := k) σ
  have hne : (twistedHom σ x hx).hom ≠ 0 := fun h => hx0 (by
    rw [← twistedHom_one σ x hx, h]
    rfl)
  have hbij := LinearMap.bijective_of_ne_zero hne
  exact ⟨(LinearEquiv.ofBijective _ hbij).toModuleIso⟩


/-- Over a simple ring, the bimodule twisted by the identity is isomorphic to the regular
bimodule. -/
theorem nonempty_iso_algBimod_one [IsSimpleRing A] :
    Nonempty (algBimod (AlgHom.id k A) ((1 : A ≃ₐ[k] A) : A →ₐ[k] A) ≅ regularBimod k A) := by
  have h0 : regularBimod.equiv k A 1 ≠ 0 := fun h =>
    one_ne_zero ((regularBimod.equiv k A).injective (h.trans (map_zero _).symm))
  have hs : IsSimpleModule (A ⊗[k] Aᵐᵒᵖ) (regularBimod k A) := by
    have h1 := (isTwistedCentral_one_regularBimod (k := k) (A := A)).isSimpleModule_span h0
    have h2 : Submodule.span (A ⊗[k] Aᵐᵒᵖ) {regularBimod.equiv k A 1} = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨a, rfl⟩ := (regularBimod.equiv k A).surjective x
      have h : regularBimod.equiv k A a =
          (a ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • regularBimod.equiv k A 1 := by
        rw [regularBimod.smul_equiv, mul_one, MulOpposite.unop_one, mul_one]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    rw [h2] at h1
    exact IsSimpleModule.congr Submodule.topEquiv.symm
  exact nonempty_iso_of_isTwistedCentral 1 hs _ isTwistedCentral_one_regularBimod h0

/-- If `σ ∘ σ` is conjugation by a unit `c` of `A`, then a submodule with a nonzero vector that
is twisted central for a power of `σ` has a nonzero vector that is central or twisted central
for `σ`. -/
theorem exists_isTwistedCentral_of_pow (σ : A ≃ₐ[k] A) (c : Aˣ)
    (hc : ∀ a, σ (σ a) = c * a * ↑c⁻¹) {X : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)}
    (T : Submodule (A ⊗[k] Aᵐᵒᵖ) X) (n : ℕ) :
    ∀ t ∈ T, t ≠ 0 → IsTwistedCentral (σ ^ n) t →
      ∃ t' ∈ T, t' ≠ 0 ∧ (IsTwistedCentral 1 t' ∨ IsTwistedCentral σ t') := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun t ht ht0 htc => ⟨t, ht, ht0, Or.inl (by rwa [pow_zero] at htc)⟩
  | one => exact fun t ht ht0 htc => ⟨t, ht, ht0, Or.inr (by rwa [pow_one] at htc)⟩
  | more n ih _ =>
    intro t ht ht0 htc
    have hunit : ((↑c : A) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • ((↑c⁻¹ : A) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • t = t := by
      rw [← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, mul_one,
        ← Algebra.TensorProduct.one_def, one_smul]
    refine ih (((↑c⁻¹ : A) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) • t) (T.smul_mem _ ht) (fun h0 => ht0 ?_) ?_
    · rw [← hunit, h0, smul_zero]
    · intro a
      have h1 : (σ ^ (n + 2)) a = ↑c * (σ ^ n) a * ↑c⁻¹ := by
        rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc]
      have h2 : (((1 : A) ⊗ₜ[k] op a) * ((↑c⁻¹ : A) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) : A ⊗[k] Aᵐᵒᵖ) =
          ((↑c⁻¹ : A) ⊗ₜ[k] (1 : Aᵐᵒᵖ)) * ((1 : A) ⊗ₜ[k] op a) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
          one_mul, mul_one, one_mul]
      rw [← mul_smul, h2, mul_smul, htc a, h1, ← mul_smul, ← mul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]

/-- If `σ ∘ σ` is conjugation by a unit of the simple ring `A`, then the tensor square of the
twisted bimodule `A_σ` is isomorphic to the regular bimodule. -/
theorem nonempty_iso_bimodTensor_algBimod [IsSimpleRing A] (σ : A ≃ₐ[k] A) (c : Aˣ)
    (hc : ∀ a, σ (σ a) = c * a * ↑c⁻¹) :
    Nonempty (bimodTensor (A := A) (B := A) (C := A)
      (algBimod (AlgHom.id k A) (σ : A →ₐ[k] A)) (algBimod (AlgHom.id k A) (σ : A →ₐ[k] A)) ≅
        regularBimod k A) := by
  have e1 := algBimod.twistIso (k := k) (σ : A →ₐ[k] A) (σ : A →ₐ[k] A)
  have hcomp : (σ : A →ₐ[k] A).comp (σ : A →ₐ[k] A) = ((σ * σ : A ≃ₐ[k] A) : A →ₐ[k] A) := rfl
  rw [hcomp] at e1
  have hx : IsTwistedCentral (1 : A ≃ₐ[k] A)
      (algBimod.equiv (AlgHom.id k A) ((σ * σ : A ≃ₐ[k] A) : A →ₐ[k] A) (↑c⁻¹ : A)) := fun a => by
    rw [algBimod.smul_equiv, algBimod.smul_equiv]
    simp only [AlgHom.id_apply, map_one, one_mul, mul_one, MulOpposite.unop_op,
      MulOpposite.unop_one, AlgEquiv.one_apply]
    show algBimod.equiv (AlgHom.id k A) ((σ * σ : A ≃ₐ[k] A) : A →ₐ[k] A) (↑c⁻¹ * σ (σ a)) = _
    rw [hc, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  have hx0 : algBimod.equiv (AlgHom.id k A) ((σ * σ : A ≃ₐ[k] A) : A →ₐ[k] A) (↑c⁻¹ : A) ≠ 0 :=
    fun h => c⁻¹.ne_zero ((algBimod.equiv (AlgHom.id k A) _).injective (h.trans (map_zero _).symm))
  obtain ⟨e2⟩ := nonempty_iso_of_isTwistedCentral 1 (isSimpleModule_algBimod (k := k) (σ * σ)) _
    hx hx0
  obtain ⟨e3⟩ := nonempty_iso_algBimod_one (k := k) (A := A)
  exact ⟨e1 ≪≫ e2.symm ≪≫ e3⟩

/-- An isomorphism from the regular bimodule to the twisted bimodule `A_σ` gives a nonzero
element `r` of `A` with `a r = r σ(a)` for all `a`. -/
theorem exists_mul_eq_mul_of_iso (σ : A ≃ₐ[k] A) [Nontrivial A]
    (e : regularBimod k A ≅ algBimod (AlgHom.id k A) (σ : A →ₐ[k] A)) :
    ∃ r : A, r ≠ 0 ∧ ∀ a : A, a * r = r * σ a := by
  obtain ⟨r, hr⟩ := (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).surjective
    (e.hom.hom (regularBimod.equiv k A 1))
  refine ⟨r, fun h0 => ?_, fun a => ?_⟩
  · have h1 : e.hom.hom (regularBimod.equiv k A 1) = 0 := by rw [← hr, h0, map_zero]
    have h2 : regularBimod.equiv k A (1 : A) = 0 := by
      have := congrArg e.inv.hom h1
      rwa [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, e.hom_inv_id,
        ModuleCat.hom_id, LinearMap.id_apply] at this
    exact one_ne_zero ((regularBimod.equiv k A).injective (h2.trans (map_zero _).symm))
  · have h1 := (isTwistedCentral_one_regularBimod (k := k) (A := A)).map e.hom.hom a
    rw [← hr, algBimod.smul_equiv, algBimod.smul_equiv] at h1
    have h2 := (algBimod.equiv (AlgHom.id k A) (σ : A →ₐ[k] A)).injective h1
    simp only [AlgHom.id_apply, map_one, one_mul, mul_one, MulOpposite.unop_op,
      MulOpposite.unop_one, AlgEquiv.one_apply] at h2
    exact h2.symm

end TwistedCentral

section DirectSum

open CategoryTheory.Limits

/-- A module `Z` with linear maps `f : X ⟶ Z` and `g : Y ⟶ Z` such that every element of `Z` is
`f x + g y` for unique `x` and `y` is the direct sum of `X` and `Y`. -/
theorem nonempty_iso_biprod {R : Type w} [Ring R] {X Y Z : ModuleCat.{u} R} (f : X ⟶ Z)
    (g : Y ⟶ Z) (hinj : ∀ (x : X) (y : Y), f.hom x + g.hom y = 0 → x = 0 ∧ y = 0)
    (hsurj : ∀ z : Z, ∃ (x : X) (y : Y), f.hom x + g.hom y = z) : Nonempty (Z ≅ X ⊞ Y) := by
  have hd : ∀ w, (biprod.desc f g).hom w =
      f.hom ((biprod.fst : X ⊞ Y ⟶ X).hom w) + g.hom ((biprod.snd : X ⊞ Y ⟶ Y).hom w) :=
    fun w => by
      have h : biprod.desc f g = biprod.fst ≫ f + biprod.snd ≫ g := biprod.desc_eq
      rw [h]
      rfl
  have hbij : Function.Bijective (biprod.desc f g).hom := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun z => ?_⟩
    · rw [hd] at hw
      obtain ⟨h1, h2⟩ := hinj _ _ hw
      have ht : (biprod.inl : X ⟶ X ⊞ Y).hom ((biprod.fst : X ⊞ Y ⟶ X).hom w) +
          (biprod.inr : Y ⟶ X ⊞ Y).hom ((biprod.snd : X ⊞ Y ⟶ Y).hom w) = w :=
        congrArg (fun φ : X ⊞ Y ⟶ X ⊞ Y => φ.hom w) (biprod.total (X := X) (Y := Y))
      rw [← ht, h1, h2, map_zero, map_zero, add_zero]
    · obtain ⟨x, y, rfl⟩ := hsurj z
      refine ⟨(biprod.inl : X ⟶ X ⊞ Y).hom x + (biprod.inr : Y ⟶ X ⊞ Y).hom y, ?_⟩
      have h1 : (biprod.desc f g).hom ((biprod.inl : X ⟶ X ⊞ Y).hom x) = f.hom x :=
        congrArg (fun φ : X ⟶ Z => φ.hom x) (biprod.inl_desc f g)
      have h2 : (biprod.desc f g).hom ((biprod.inr : Y ⟶ X ⊞ Y).hom y) = g.hom y :=
        congrArg (fun φ : Y ⟶ Z => φ.hom y) (biprod.inr_desc f g)
      rw [map_add, h1, h2]
  have : IsIso (biprod.desc f g) := (ConcreteCategory.isIso_iff_bijective _).2 hbij
  exact ⟨(asIso (biprod.desc f g)).symm⟩

end DirectSum

section Conjugation

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M]

/-- Conjugation by a unit `u` of `M` that normalises the subalgebra `N`, as an automorphism of
the algebra `N`: `a ↦ u a u⁻¹`. -/
def conjAlgEquiv (N : Subalgebra k M) (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N)
    (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N) : N ≃ₐ[k] N where
  toFun a := ⟨↑u * a * ↑u⁻¹, hu a a.2⟩
  invFun a := ⟨↑u⁻¹ * a * ↑u, hu' a a.2⟩
  left_inv a := Subtype.ext (by simp [mul_assoc])
  right_inv a := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
  map_add' a b := Subtype.ext (by simp [mul_add, add_mul])
  commutes' r := Subtype.ext (by
    show (↑u : M) * algebraMap k M r * ↑u⁻¹ = algebraMap k M r
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one])

@[simp] theorem conjAlgEquiv_apply (N : Subalgebra k M) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N) (a : N) :
    (conjAlgEquiv N u hu hu' a : M) = ↑u * a * ↑u⁻¹ := rfl

end Conjugation

section Square

variable {k : Type w} [Field k] {M : Type u} [Ring M] [Algebra k M]

/-- Let `N` be a simple ring and `u` a unit of `M` outside `N` with `u⁻¹ N u ⊆ N`. If
`a + b u = 0` with `a` and `b` in `N`, then `b = 0`. -/
theorem eq_zero_of_add_mul_unit (N : Subalgebra k M) [IsSimpleRing N] (u : Mˣ)
    (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N) (hnot : (↑u : M) ∉ N) {a b : M} (ha : a ∈ N)
    (hb : b ∈ N) (h : a + b * ↑u = 0) : b = 0 := by
  let J : TwoSidedIdeal N := TwoSidedIdeal.mk' {b : N | (b : M) * ↑u ∈ N}
    (by
      show ((0 : N) : M) * ↑u ∈ N
      rw [Subalgebra.coe_zero, zero_mul]
      exact N.zero_mem)
    (by
      intro x y hx hy
      show ((x + y : N) : M) * ↑u ∈ N
      rw [Subalgebra.coe_add, add_mul]
      exact N.add_mem hx hy)
    (by
      intro x hx
      show ((-x : N) : M) * ↑u ∈ N
      rw [Subalgebra.coe_neg, neg_mul]
      exact N.neg_mem hx)
    (by
      intro x y hy
      show ((x * y : N) : M) * ↑u ∈ N
      rw [Subalgebra.coe_mul, mul_assoc]
      exact N.mul_mem x.2 hy)
    (by
      intro x y hx
      show ((x * y : N) : M) * ↑u ∈ N
      have e : ((x * y : N) : M) * ↑u = (x : M) * ↑u * ((↑u⁻¹ : M) * y * ↑u) := by
        rw [Subalgebra.coe_mul]
        simp only [mul_assoc, Units.mul_inv_cancel_left]
      rw [e]
      exact N.mul_mem hx (hu' y y.2))
  have hbJ : (⟨b, hb⟩ : N) ∈ J := by
    refine (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ?_
    show b * ↑u ∈ N
    have : b * ↑u = -a := eq_neg_of_add_eq_zero_right h
    rw [this]
    exact N.neg_mem ha
  rcases eq_bot_or_eq_top J with hJ | hJ
  · rw [hJ] at hbJ
    exact congrArg Subtype.val ((TwoSidedIdeal.mem_bot N).1 hbJ)
  · have h1 : (1 : N) ∈ J := hJ ▸ trivial
    have h2 : (1 : N) ∈ {b : N | (b : M) * ↑u ∈ N} := (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 h1
    change ((1 : N) : M) * ↑u ∈ N at h2
    rw [Subalgebra.coe_one, one_mul] at h2
    exact absurd h2 hnot


/-- Let `N` be a simple ring with centraliser `k` in `M`, and `u` a unit of `M` outside `N` that
normalises `N`, with `M = N + N u`. Then `u * u` and its inverse lie in `N`. -/
theorem sq_mem_of_normalizing_unit (N : Subalgebra k M) [IsSimpleRing N] (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : k, m = c • (1 : M)) :
    (↑u : M) * ↑u ∈ N ∧ (↑u⁻¹ : M) * ↑u⁻¹ ∈ N := by
  obtain ⟨a, ha, b, hb, hab⟩ := hdec (↑u * ↑u)
  -- the automorphism `τ n = u u n u⁻¹ u⁻¹` and its inverse
  have hτ : ∀ n ∈ N, (↑u : M) * (↑u * n * ↑u⁻¹) * ↑u⁻¹ ∈ N := fun n hn => hu _ (hu n hn)
  have hτ' : ∀ n ∈ N, (↑u⁻¹ : M) * (↑u⁻¹ * n * ↑u) * ↑u ∈ N := fun n hn => hu' _ (hu' n hn)
  have hcomm : ∀ n : M, (↑u : M) * ↑u * n = ↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹ * (↑u * ↑u) := fun n => by
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have key : ∀ n ∈ N, a * n = ↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹ * a := by
    intro n hn
    have h1 : (a * n - ↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹ * a) +
        (b * (↑u * n * ↑u⁻¹) - ↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹ * b) * ↑u = 0 := by
      have e := hcomm n
      rw [hab] at e
      have e2 : b * ↑u * n = b * (↑u * n * ↑u⁻¹) * ↑u := by
        simp only [mul_assoc, Units.inv_mul, mul_one]
      rw [add_mul, mul_add, e2] at e
      rw [sub_mul, ← sub_eq_zero.2 e]
      simp only [mul_assoc]
      abel
    have hb0 := eq_zero_of_add_mul_unit N u hu' hnot
      (N.sub_mem (N.mul_mem ha hn) (N.mul_mem (hτ n hn) ha))
      (N.sub_mem (N.mul_mem hb (hu n hn)) (N.mul_mem (hτ n hn) hb)) h1
    rw [hb0, zero_mul, add_zero] at h1
    exact sub_eq_zero.1 h1
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_add] at hab
    exact hnot ((Units.mul_left_inj u).1 hab ▸ hb)
  -- `a` has a left inverse in `N`
  let I : TwoSidedIdeal N := TwoSidedIdeal.mk' {x : N | ∃ y : N, (x : M) = y * a}
    ⟨0, by rw [Subalgebra.coe_zero, zero_mul]⟩
    (by
      rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
      exact ⟨y + y', by rw [Subalgebra.coe_add, Subalgebra.coe_add, add_mul, hy, hy']⟩)
    (by
      rintro x ⟨y, hy⟩
      exact ⟨-y, by rw [Subalgebra.coe_neg, Subalgebra.coe_neg, neg_mul, hy]⟩)
    (by
      rintro x' x ⟨y, hy⟩
      exact ⟨x' * y, by rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc, hy]⟩)
    (by
      rintro x n ⟨y, hy⟩
      exact ⟨y * ⟨_, hτ n n.2⟩, by
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hy, mul_assoc, key n n.2, ← mul_assoc]⟩)
  have haI : (⟨a, ha⟩ : N) ∈ I :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨1, by rw [Subalgebra.coe_one, one_mul]⟩
  have hI : I = ⊤ := by
    rcases eq_bot_or_eq_top I with h | h
    · rw [h] at haI
      exact absurd (congrArg Subtype.val ((TwoSidedIdeal.mem_bot N).1 haI)) ha0
    · exact h
  have h1I : (1 : N) ∈ I := hI ▸ trivial
  have h2I : (1 : N) ∈ {x : N | ∃ y : N, (x : M) = y * a} :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 h1I
  obtain ⟨y, hy⟩ := h2I
  rw [Subalgebra.coe_one] at hy
  -- `a` has a right inverse in `N`
  have key' : ∀ n ∈ N, n * a = a * (↑u⁻¹ * (↑u⁻¹ * n * ↑u) * ↑u) := by
    intro n hn
    rw [key _ (hτ' n hn)]
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  let I' : TwoSidedIdeal N := TwoSidedIdeal.mk' {x : N | ∃ y : N, (x : M) = a * y}
    ⟨0, by rw [Subalgebra.coe_zero, mul_zero]⟩
    (by
      rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
      exact ⟨y + y', by rw [Subalgebra.coe_add, Subalgebra.coe_add, mul_add, hy, hy']⟩)
    (by
      rintro x ⟨y, hy⟩
      exact ⟨-y, by rw [Subalgebra.coe_neg, Subalgebra.coe_neg, mul_neg, hy]⟩)
    (by
      rintro n x ⟨y, hy⟩
      exact ⟨⟨_, hτ' n n.2⟩ * y, by
        rw [Subalgebra.coe_mul, Subalgebra.coe_mul, hy, ← mul_assoc, key' n n.2, mul_assoc]⟩)
    (by
      rintro x x' ⟨y, hy⟩
      exact ⟨y * x', by rw [Subalgebra.coe_mul, Subalgebra.coe_mul, ← mul_assoc, hy]⟩)
  have haI' : (⟨a, ha⟩ : N) ∈ I' :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).2 ⟨1, by rw [Subalgebra.coe_one, mul_one]⟩
  have hI' : I' = ⊤ := by
    rcases eq_bot_or_eq_top I' with h | h
    · rw [h] at haI'
      exact absurd (congrArg Subtype.val ((TwoSidedIdeal.mem_bot N).1 haI')) ha0
    · exact h
  have h1I' : (1 : N) ∈ I' := hI' ▸ trivial
  have h2I' : (1 : N) ∈ {x : N | ∃ y : N, (x : M) = a * y} :=
    (TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _).1 h1I'
  obtain ⟨y', hy'⟩ := h2I'
  rw [Subalgebra.coe_one] at hy'
  have hyy' : (y : M) = y' := by
    calc (y : M) = y * (a * y') := by rw [← hy', mul_one]
      _ = (y * a) * y' := by rw [mul_assoc]
      _ = y' := by rw [← hy, one_mul]
  rw [← hyy'] at hy'
  -- `y * (u * u)` commutes with `N`
  have hz : ∀ n ∈ N, (y : M) * (↑u * ↑u) * n = n * ((y : M) * (↑u * ↑u)) := by
    intro n hn
    have h1 : (n : M) * y = y * (↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹) := by
      calc (n : M) * y = (y * a) * n * y := by rw [← hy, one_mul]
        _ = y * (a * n) * y := by simp only [mul_assoc]
        _ = y * (↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹ * a) * y := by rw [key n hn]
        _ = y * (↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹) * (a * y) := by simp only [mul_assoc]
        _ = y * (↑u * (↑u * n * ↑u⁻¹) * ↑u⁻¹) := by rw [← hy', mul_one]
    rw [mul_assoc, hcomm n, ← mul_assoc, ← mul_assoc, ← h1]
    simp only [mul_assoc]
  obtain ⟨c, hc⟩ := hcent _ hz
  have huu : (↑u : M) * ↑u = c • a := by
    calc (↑u : M) * ↑u = (a * y) * (↑u * ↑u) := by rw [← hy', one_mul]
      _ = a * (y * (↑u * ↑u)) := by rw [mul_assoc]
      _ = c • a := by rw [hc, mul_smul_comm, mul_one]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at huu
    have h0 : (↑u : M) = 0 := by
      have := congrArg (fun t => (↑u⁻¹ : M) * t) huu
      simpa using this
    exact hnot (h0 ▸ N.zero_mem)
  refine ⟨huu ▸ N.smul_mem ha c, ?_⟩
  have hinv : (↑u⁻¹ : M) * ↑u⁻¹ = c⁻¹ • (y : M) := by
    have h1 : (↑u : M) * ↑u * (c⁻¹ • (y : M)) = 1 := by
      rw [huu, smul_mul_smul_comm, mul_inv_cancel₀ hc0, one_smul, ← hy']
    calc (↑u⁻¹ : M) * ↑u⁻¹ = ↑u⁻¹ * ↑u⁻¹ * ((↑u : M) * ↑u * (c⁻¹ • (y : M))) := by
          rw [h1, mul_one]
      _ = c⁻¹ • (y : M) := by
          simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [hinv]
  exact N.smul_mem y.2 c⁻¹

end Square

end Subfactor
