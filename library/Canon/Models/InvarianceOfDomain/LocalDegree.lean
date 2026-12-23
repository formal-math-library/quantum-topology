import Canon.Models.InvarianceOfDomain.Header

noncomputable section

open Set Topology LocalHomologyPairs LocalHomologyTransport

namespace InvarianceOfDomain

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]

open Classical in
/-- The extension of `f : U → F` to all of `E` by `0` off `U`. -/
def extendZero {U : Set E} (f : C(U, F)) (y : E) : F :=
  if h : y ∈ U then f ⟨y, h⟩ else 0

/-- `extendZero f` agrees with `f` on `U`. -/
theorem extendZero_apply {U : Set E} (f : C(U, F)) (y : U) : extendZero f y = f y := by
  rw [extendZero, dif_pos y.2]

/-- `extendZero f` is continuous on `U`. -/
theorem continuousOn_extendZero {U : Set E} (f : C(U, F)) : ContinuousOn (extendZero f) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : U.domRestrict (extendZero f) = f := funext (extendZero_apply f)
  rw [h]
  exact f.continuous

/-- `extendZero f` is injective on `U` when `f` is injective. -/
theorem injOn_extendZero {U : Set E} (f : C(U, F)) (hf : Function.Injective f) :
    InjOn (extendZero f) U := by
  intro a ha b hb hab
  rw [extendZero_apply f ⟨a, ha⟩, extendZero_apply f ⟨b, hb⟩] at hab
  exact congrArg Subtype.val (hf hab)

/-- By invariance of domain (Hatcher, Theorem 2B.3), a continuous injective map from an open
subset of `E` to `F`, both of dimension `n`, is an open map. -/
theorem isOpenMap_of_injective_of_invarianceOfDomainIn [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {n : ℕ}
    (hI : InvarianceOfDomainIn n) (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    {U : Set E} (hU : IsOpen U) (f : C(U, F)) (hf : Function.Injective f) : IsOpenMap f := by
  intro W hW
  have himg : extendZero f '' (Subtype.val '' W) = f '' W := by
    rw [image_image]
    exact image_congr fun y _ => extendZero_apply f y
  rw [← himg]
  have hWU : Subtype.val '' W ⊆ U := Subtype.coe_image_subset U W
  exact hI E F hE hF _ _ (hU.isOpenMap_subtype_val W hW)
    ((continuousOn_extendZero f).mono hWU) ((injOn_extendZero f hf).mono hWU)

/-- **An embedding is bijective on local homology** (Hatcher §2.2, p. 136; a consequence of
Theorem 2B.3; the integer `±1` is not stated): for `U ⊆ E` open and `f : U → F` continuous and
injective, `dim E = dim F = n`, the map
`H_i(U, U ∖ x; ℤ) → H_i(F, F ∖ f x; ℤ)` is bijective in every degree `i`. -/
theorem localDegree_of_invarianceOfDomainIn (n : ℕ) (hI : InvarianceOfDomainIn n) :
    LocalDegree n := by
  intro E F _ _ _ _ _ _ hE hF U f hU hf x i
  have ho := isOpenMap_of_injective_of_invarianceOfDomainIn hI hE hF hU f hf
  have hemb : IsOpenEmbedding f := .of_continuous_injective_isOpenMap f.continuous hf ho
  set h : U ≃ₜ range f := hemb.isEmbedding.toHomeomorph
  have hK : closure {f x} ⊆ range f := by
    rw [closure_singleton]
    exact singleton_subset_iff.2 (mem_range_self x)
  have hK' : Subtype.val ⁻¹' {f x} = ({h x} : Set (range f)) := by
    ext y
    constructor
    · intro hy
      exact Subtype.ext hy
    · rintro rfl
      rfl
  have h1 := bijective_lhMap_val ℤ ho.isOpen_range hK hK' (fun _ hy => hK' ▸ hy) i
  have h2 := (homeoEquiv ℤ h (image_singleton (f := h) (a := x)) i).bijective
  have heq : lhMap ℤ f (K := {x}) (L := {f x}) (fun _ hy => hf hy) i =
      lhMap ℤ (valMap (range f)) (fun _ hy => hK' ▸ hy) i ∘
        homeoEquiv ℤ h (image_singleton (f := h) (a := x)) i :=
    funext fun a =>
      (lhMap_lhMap ℤ (h : C(U, range f)) (valMap (range f)) f (fun _ => rfl) _ _ _ i a).symm
  rw [heq]
  exact h1.comp h2

end InvarianceOfDomain
