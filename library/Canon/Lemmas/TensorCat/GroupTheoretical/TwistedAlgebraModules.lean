/-
Free modules over a twisted group algebra of a subgroup inside Vec_G^ω.
-/
import Canon.Lemmas.TensorCat.GroupTheoretical.FreeModule
import Canon.Lemmas.TensorCat.GroupTheoretical.StabilizerCochain

/-!
# Free modules over a twisted group algebra

Let `A` be an algebra of `Vec_G^ω` with one basis vector in each degree of a subgroup `L`,
multiplied by a function `ψ` (`IsTwistedGroupAlgebra`). In the right module category of left
`A`-modules the free modules on the one-dimensional objects `δ_g` are simple, `δ_x` fixes
the one on `δ_g` exactly when `g x g⁻¹ ∈ L`, and its cochain on `g⁻¹ L g` is `conjCochain`.

* `TensorCat.RightAction.IsTwistedGroupAlgebra.simple_free`: the free modules on `δ_g` are
  simple.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.exists_iso_free_of_simple`: every simple
  module is one of them.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.nonempty_action_iso_iff`: their stabilisers.
* `TensorCat.RightAction.IsTwistedGroupAlgebra.isStableCochain_free`: their cochains.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction
open scoped MonObj

namespace TensorCat

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The morphism out of a line that picks the basis vector `j` of the same degree. -/
def pick (X N : VecG k ω) [Unique X.ι] (j : N.ι) (h : X.deg default = N.deg j) : X ⟶ N :=
  ofMat (fun _ q => if q = j then 1 else 0) fun i q hne => by
    refine if_neg fun hq => hne ?_
    rw [hq, Subsingleton.elim i default, h]

/-- The matrix of a picking morphism is the unit vector at the picked basis vector. -/
theorem mat_pick {X N : VecG k ω} [Unique X.ι] (j : N.ι) (h : X.deg default = N.deg j)
    (i : X.ι) (q : N.ι) : mat (pick X N j h) i q = if q = j then 1 else 0 := rfl

/-- The tensor product of two lines is a line. -/
instance uniqueTensor {X Y : VecG k ω} [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι :=
  { default := ((default : X.ι), (default : Y.ι))
    uniq := fun _ => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }

/-- The entries of a composite with a picking morphism. -/
theorem mat_pick_comp {X N W : VecG k ω} [Unique X.ι] (j : N.ι) (h : X.deg default = N.deg j)
    (f : N ⟶ W) (i : X.ι) (w : W.ι) : mat (pick X N j h ≫ f) i w = mat f j w := by
  rw [mat_comp_apply, Finset.sum_eq_single j]
  · rw [mat_pick, if_pos rfl, one_mul]
  · intro q _ hq
    rw [mat_pick, if_neg hq, zero_mul]
  · simp

/-- A picking morphism is not zero. -/
theorem pick_ne_zero {X N : VecG k ω} [Unique X.ι] (j : N.ι) (h : X.deg default = N.deg j) :
    pick X N j h ≠ 0 := fun h0 => by
  have h1 := congrArg (fun f => mat f default j) h0
  simp only [mat_pick, mat_zero_apply] at h1
  exact one_ne_zero h1

/-- Into an object with distinct degrees a morphism out of a line is a multiple of a picking
morphism. -/
theorem eq_smul_pick {X N : VecG k ω} [Unique X.ι] (hN : Function.Injective N.deg) (j : N.ι)
    (h : X.deg default = N.deg j) (f : X ⟶ N) : f = mat f default j • pick X N j h := by
  apply hom_ext
  intro i q
  rw [mat_smul_apply, mat_pick, Subsingleton.elim i default]
  split_ifs with hq
  · rw [hq, mul_one]
  · rw [mul_zero]
    exact mat_eq_zero f fun hd => hq (hN (hd.symm.trans h))

end VecG

namespace RightAction

open VecG FreeLeftModule

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- `A` has, through `e`, one basis vector in each degree of `L`, multiplied by `ψ`. -/
structure IsTwistedGroupAlgebra (A : VecG k ω) [MonObj A] (L : Subgroup G) (ψ : L → L → kˣ)
    (e : L ≃ A.ι) : Prop where
  /-- The basis vector of `a` has degree `a`. -/
  deg_eq : ∀ a : L, A.deg (e a) = a
  /-- The product of the basis vectors of `a` and `b`. -/
  mat_mul : ∀ a b : L,
    mat (μ : A ⊗ A ⟶ A) ((e a, e b) : A.ι × A.ι) (e (a * b)) = ψ a b

namespace IsTwistedGroupAlgebra

variable {A : VecG k ω} [MonObj A] {L : Subgroup G} {ψ : L → L → kˣ} {e : L ≃ A.ι}

/-- A twisted group algebra has at most one basis vector in each degree. -/
theorem deg_injective (hA : IsTwistedGroupAlgebra A L ψ e) : Function.Injective A.deg := by
  intro p q h
  obtain ⟨a, rfl⟩ := e.surjective p
  obtain ⟨b, rfl⟩ := e.surjective q
  rw [hA.deg_eq, hA.deg_eq] at h
  rw [Subtype.ext h]

/-- Its product with a line has at most one basis vector in each degree. -/
theorem tensor_deg_injective (hA : IsTwistedGroupAlgebra A L ψ e) (Y : VecG k ω) [Unique Y.ι] :
    Function.Injective (A ⊗ Y).deg := by
  rintro ⟨p, i⟩ ⟨q, j⟩ h
  rw [tensor_deg, tensor_deg, Subsingleton.elim i j] at h
  have h' := hA.deg_injective (mul_right_cancel h)
  exact Prod.ext h' (Subsingleton.elim _ _)

/-- The multiplication of basis vectors. -/
theorem mat_mul_apply (hA : IsTwistedGroupAlgebra A L ψ e) (a b : L) (p : A.ι) :
    mat (μ : A ⊗ A ⟶ A) ((e a, e b) : A.ι × A.ι) p =
      if p = e (a * b) then (ψ a b : k) else 0 := by
  split_ifs with h
  · rw [h, hA.mat_mul]
  · refine mat_eq_zero _ fun hd => h (hA.deg_injective ?_)
    rw [hA.deg_eq, ← hd, tensor_deg, hA.deg_eq, hA.deg_eq]
    rfl

variable (A) in
/-- Composition of generators of free modules on lines. -/
def genComp {X Y Z : VecG k ω} (f : X ⟶ A ⊗ Y) (g : Y ⟶ A ⊗ Z) : X ⟶ A ⊗ Z :=
  f ≫ A ◁ g ≫ (α_ A A Z).inv ≫ μ ▷ Z

/-- The map of free modules given on the generators by a morphism of `Vec_G^ω`. -/
def freeMap {X Y : VecG k ω} (f : X ⟶ A ⊗ Y) : free A X ⟶ free A Y :=
  lift (N := free A Y) f

/-- Maps of free modules compose as their generators do. -/
theorem freeMap_comp {X Y Z : VecG k ω} (f : X ⟶ A ⊗ Y) (g : Y ⟶ A ⊗ Z) :
    freeMap f ≫ freeMap g = freeMap (genComp A f g) :=
  lift_comp _ _

/-- The map of free modules respects scalar multiples of the generators' images. -/
theorem freeMap_smul {X Y : VecG k ω} (r : k) (f : X ⟶ A ⊗ Y) :
    freeMap (r • f) = r • freeMap f :=
  lift_smul (N := free A Y) r f

/-- The zero morphism on generators gives the zero map of free modules. -/
theorem freeMap_zero {X Y : VecG k ω} : freeMap (0 : X ⟶ A ⊗ Y) = 0 :=
  lift_zero

/-- The generators' image of a map of free modules, as a morphism of `Vec_G^ω`. -/
def freeGen {X Y : VecG k ω} (f : free A X ⟶ free A Y) : X ⟶ A ⊗ Y := gen (N := free A Y) f

/-- A map of free modules is determined by its generators' images. -/
theorem freeMap_freeGen {X Y : VecG k ω} (f : free A X ⟶ free A Y) : freeMap (freeGen f) = f :=
  lift_gen (N := free A Y) f

/-- The generators' images of the map given on the generators are the given ones. -/
theorem freeGen_freeMap {X Y : VecG k ω} (f : X ⟶ A ⊗ Y) : freeGen (freeMap f) = f :=
  gen_lift (N := free A Y) f

/-- The unit on generators gives the identity of the free module. -/
theorem freeMap_unitGen (X : VecG k ω) : freeMap (unitGen A X) = 𝟙 (free A X) :=
  lift_unitGen X

/-- Precomposing with the free map of a morphism precomposes on the generators. -/
theorem actionHomRight_freeMap {X X' Y : VecG k ω} (h : X ⟶ X') (f : X' ⟶ A ⊗ Y) :
    Mod.regular A ⊴ᵣ h ≫ freeMap f = freeMap (h ≫ f) :=
  actionHomRight_lift (N := free A Y) h f

/-- The right action sends a map of free modules to the map given by whiskering its generators. -/
theorem actionAssoc_freeMap {X Y Z : VecG k ω} (f : X ⟶ A ⊗ Y) :
    (αᵣ (Mod.regular A) X Z).hom ≫ freeMap f ⊵ᵣ Z ≫ (αᵣ (Mod.regular A) Y Z).inv =
      freeMap (f ▷ Z ≫ (α_ A Y Z).hom) :=
  actionAssoc_lift_actionAssoc_inv (B := A) f

/-- A non-zero morphism on generators gives a non-zero map of free modules. -/
theorem freeMap_ne_zero {X Y : VecG k ω} {f : X ⟶ A ⊗ Y} (hf : f ≠ 0) : freeMap f ≠ 0 :=
  fun h => hf (by rw [← freeGen_freeMap f, h, ← freeMap_zero, freeGen_freeMap])

/-- The composite of generators that pick the basis vectors of `a` and `b`. -/
theorem genComp_pick (hA : IsTwistedGroupAlgebra A L ψ e) {X Y Z : VecG k ω} [Unique X.ι]
    [Unique Y.ι] [Unique Z.ι] (a b c : L) (hab : a * b = c) (hX : X.deg default = a * Y.deg default)
    (hY : Y.deg default = b * Z.deg default) :
    genComp A (pick X (A ⊗ Y) ((e a, default) : A.ι × Y.ι) (by rw [tensor_deg, hA.deg_eq, hX]))
        (pick Y (A ⊗ Z) ((e b, default) : A.ι × Z.ι) (by rw [tensor_deg, hA.deg_eq, hY])) =
      ((((ω.1 (a : G) (b : G) (Z.deg default))⁻¹ * ψ a b : kˣ)) : k) •
        pick X (A ⊗ Z) ((e c, default) : A.ι × Z.ι)
          (by rw [tensor_deg, hA.deg_eq, hX, hY, ← hab, Subgroup.coe_mul, mul_assoc]) := by
  subst hab
  apply hom_ext
  rintro i ⟨p, l⟩
  obtain rfl := Subsingleton.elim l default
  rw [genComp, mat_pick_comp, mat_comp_apply]
  erw [Finset.sum_eq_single ((e a, (e b, default)) : A.ι × A.ι × Z.ι)]
  · rw [mat_whiskerLeft, if_pos rfl, mat_pick, if_pos rfl, one_mul, mat_associator_inv_comp,
      mat_smul_apply, mat_pick, mat_whiskerRight, if_pos rfl, hA.mat_mul_apply, hA.deg_eq,
      hA.deg_eq]
    by_cases hp : p = e (a * b)
    · subst hp
      rw [if_pos rfl, if_pos rfl, Units.val_mul, mul_one]
    · rw [if_neg hp, if_neg (fun h => hp (congrArg Prod.fst h)), mul_zero, mul_zero]
  · rintro ⟨q₁, q₂⟩ - hq
    rw [mat_whiskerLeft]
    split_ifs with h1
    · rw [mat_pick, if_neg (fun h2 => hq (Prod.ext h1.symm h2)), zero_mul]
    · rw [zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A morphism of a line into the free module on a line is zero, or picks the element of `L`
that the degrees determine. -/
theorem eq_zero_or_exists_pick (hA : IsTwistedGroupAlgebra A L ψ e) {X Y : VecG k ω}
    [Unique X.ι] [Unique Y.ι] (f : X ⟶ A ⊗ Y) :
    f = 0 ∨ ∃ (a : L) (h : X.deg default = a * Y.deg default) (r : k), r ≠ 0 ∧
      f = r • pick X (A ⊗ Y) ((e a, default) : A.ι × Y.ι)
        (by rw [tensor_deg, hA.deg_eq, h]) := by
  by_cases hf : f = 0
  · exact Or.inl hf
  refine Or.inr ?_
  obtain ⟨q, hq⟩ : ∃ q : (A ⊗ Y).ι, mat f default q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hf (hom_ext fun i q => by rw [Subsingleton.elim i default, h, mat_zero_apply])
  obtain ⟨p, l⟩ := q
  obtain rfl := Subsingleton.elim l default
  obtain ⟨a, rfl⟩ := e.surjective p
  have hd := deg_eq_of_mat_ne_zero f hq
  rw [tensor_deg, hA.deg_eq] at hd
  exact ⟨a, hd, _, hq, eq_smul_pick (hA.tensor_deg_injective Y) _ _ f⟩

/-- The generator of a free module on a line is a non-zero multiple of the basis vector of
the unit of `L`. -/
theorem exists_unitGen_eq (hA : IsTwistedGroupAlgebra A L ψ e) (X : VecG k ω) [Unique X.ι] :
    ∃ r : k, r ≠ 0 ∧ unitGen A X = r • pick X (A ⊗ X) ((e 1, default) : A.ι × X.ι)
      (by rw [tensor_deg, hA.deg_eq, Subgroup.coe_one, one_mul]) := by
  rcases hA.eq_zero_or_exists_pick (unitGen A X) with h | ⟨a, ha, r, hr, h⟩
  · exfalso
    have h2 : (𝟙 (free A X) : free A X ⟶ free A X) = 0 := by
      rw [← freeMap_unitGen, h, freeMap_zero]
    have h3 := congrArg (fun f => mat f.hom ((e 1, default) : A.ι × X.ι) (e 1, default)) h2
    change mat (𝟙 (A ⊗ X)) _ _ = mat (0 : A ⊗ X ⟶ A ⊗ X) _ _ at h3
    rw [mat_id_apply_self, mat_zero_apply] at h3
    exact one_ne_zero h3
  · obtain rfl : a = 1 := Subtype.ext (by simpa using ha)
    exact ⟨r, hr, h⟩

/-- A non-zero map between free modules on lines is an isomorphism. -/
theorem isIso_of_ne_zero (hA : IsTwistedGroupAlgebra A L ψ e) {X Y : VecG k ω} [Unique X.ι]
    [Unique Y.ι] {f : free A X ⟶ free A Y} (hf : f ≠ 0) : IsIso f := by
  rcases hA.eq_zero_or_exists_pick (freeGen f) with h | ⟨a, ha, r, hr, h⟩
  · exact absurd (by rw [← freeMap_freeGen f, h, freeMap_zero]) hf
  have ha' : Y.deg default = ((a⁻¹ : L) : G) * X.deg default := by
    rw [ha, Subgroup.coe_inv, inv_mul_cancel_left]
  have hfg : ∀ (Z W : VecG k ω) [Unique Z.ι] [Unique W.ι] (c d : L)
      (hc : Z.deg default = c * W.deg default) (hd : W.deg default = d * Z.deg default)
      (hcd : c * d = 1), ∃ s : k, s ≠ 0 ∧
      freeMap (pick Z (A ⊗ W) ((e c, default) : A.ι × W.ι)
          (by rw [tensor_deg, hA.deg_eq, hc])) ≫
        freeMap (pick W (A ⊗ Z) ((e d, default) : A.ι × Z.ι)
          (by rw [tensor_deg, hA.deg_eq, hd])) = s • 𝟙 (free A Z) := by
    intro Z W _ _ c d hc hd hcd
    obtain ⟨t, ht, htu⟩ := hA.exists_unitGen_eq Z
    refine ⟨((((ω.1 (c : G) (d : G) (Z.deg default))⁻¹ * ψ c d : kˣ)) : k) * t⁻¹,
      mul_ne_zero (Units.ne_zero _) (inv_ne_zero ht), ?_⟩
    rw [freeMap_comp, hA.genComp_pick c d 1 hcd hc hd]
    conv_rhs => rw [← freeMap_unitGen, htu, freeMap_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ ht, mul_one]
    rw [freeMap_smul]
  obtain ⟨s₁, hs₁, e₁⟩ := hfg X Y a a⁻¹ ha ha' (mul_inv_cancel a)
  obtain ⟨s₂, hs₂, e₂⟩ := hfg Y X a⁻¹ a ha' ha (inv_mul_cancel a)
  refine ⟨(r⁻¹ * s₁⁻¹) • freeMap
    (pick Y (A ⊗ X) ((e a⁻¹, default) : A.ι × X.ι) (by rw [tensor_deg, hA.deg_eq, ha'])), ?_, ?_⟩
  · rw [← freeMap_freeGen f, h, freeMap_smul, Linear.smul_comp, Linear.comp_smul,
      smul_smul, e₁, smul_smul]
    rw [show r * (r⁻¹ * s₁⁻¹) * s₁ = 1 by field_simp, one_smul]
  · have hs : s₁ = s₂ := by
      have h5 := congrArg (fun g => g ≫ freeMap
        (pick X (A ⊗ Y) ((e a, default) : A.ι × Y.ι) (by rw [tensor_deg, hA.deg_eq, ha]))) e₁
      simp only [Category.assoc, e₂, Linear.comp_smul, Category.comp_id, Linear.smul_comp,
        Category.id_comp] at h5
      have h6 := congrArg freeGen h5
      rw [← freeMap_smul, ← freeMap_smul, freeGen_freeMap, freeGen_freeMap] at h6
      have h7 := congrArg (fun g => mat g default ((e a, default) : A.ι × Y.ι)) h6
      simpa [mat_smul_apply, mat_pick] using h7.symm
    rw [← freeMap_freeGen f, h, freeMap_smul, Linear.smul_comp, Linear.comp_smul,
      smul_smul, e₂, smul_smul, ← hs]
    rw [show r⁻¹ * s₁⁻¹ * r * s₁ = 1 by field_simp, one_smul]

/-- A non-zero map into the free module on a line splits. -/
theorem exists_iso_comp_of_ne_zero (hA : IsTwistedGroupAlgebra A L ψ e) {g : G}
    {Z : Mod (VecG k ω) A} {h : Z ⟶ free A (single k ω g)} (hh : h ≠ 0) :
    ∃ (d : G) (s : free A (single k ω d) ⟶ Z), IsIso (s ≫ h) := by
  have hh' : h.hom ≠ 0 := fun h0 => hh (Mod.hom_ext _ _ h0)
  obtain ⟨z, q, hzq⟩ : ∃ (z : Z.X.ι) (q : (A ⊗ single k ω g).ι), mat h.hom z q ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hh' (hom_ext fun i j => by rw [mat_zero_apply]; exact hne i j)
  refine ⟨Z.X.deg z, lift (pick (single k ω (Z.X.deg z)) Z.X z rfl), ?_⟩
  have : Unique (single k ω (Z.X.deg z)).ι := inferInstanceAs (Unique PUnit)
  apply hA.isIso_of_ne_zero
  intro h0
  rw [lift_comp] at h0
  have h1 := congrArg gen h0
  rw [gen_lift] at h1
  have h2 := congrArg (fun f => mat f PUnit.unit q) h1
  apply hzq
  rw [← mat_pick_comp (X := single k ω (Z.X.deg z)) z rfl h.hom PUnit.unit q]
  refine h2.trans ?_
  change mat (unitGen A (single k ω (Z.X.deg z)) ≫ (0 : A ⊗ _ ⟶ A ⊗ _)) _ q = 0
  rw [comp_zero, mat_zero_apply]

/-- The free module on a line has non-zero identity. -/
theorem id_free_ne_zero (hA : IsTwistedGroupAlgebra A L ψ e) (X : VecG k ω) [Unique X.ι] :
    (𝟙 (free A X) : free A X ⟶ free A X) ≠ 0 := fun h => by
  have h3 := congrArg (fun f => mat f.hom ((e 1, default) : A.ι × X.ι) (e 1, default)) h
  change mat (𝟙 (A ⊗ X)) _ _ = mat (0 : A ⊗ X ⟶ A ⊗ X) _ _ at h3
  rw [mat_id_apply_self, mat_zero_apply] at h3
  exact one_ne_zero h3

/-- The free module on `δ_g` is simple. -/
theorem simple_free (hA : IsTwistedGroupAlgebra A L ψ e) (g : G) :
    Simple (free A (single k ω g)) := by
  refine ⟨fun {Z} f _ => ⟨fun hf h0 => ?_, fun hf => ?_⟩⟩
  · subst h0
    apply hA.id_free_ne_zero (single k ω g)
    rw [← IsIso.inv_hom_id (0 : Z ⟶ free A (single k ω g)), comp_zero]
  · obtain ⟨d, s, hs⟩ := hA.exists_iso_comp_of_ne_zero hf
    refine ⟨inv (s ≫ f) ≫ s, ?_, by rw [Category.assoc, IsIso.inv_hom_id]⟩
    rw [← cancel_mono f, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.id_comp]

/-- A non-zero map out of the free module on `δ_g` is a monomorphism. -/
theorem mono_of_ne_zero (hA : IsTwistedGroupAlgebra A L ψ e) {g : G} {N : Mod (VecG k ω) A}
    {f : free A (single k ω g) ⟶ N} (hf : f ≠ 0) : Mono f := by
  refine Preadditive.mono_of_cancel_zero _ fun {Z} h hfh => ?_
  by_contra hh
  obtain ⟨d, s, hs⟩ := hA.exists_iso_comp_of_ne_zero hh
  apply hf
  rw [← cancel_epi (s ≫ h), Category.assoc, hfh, comp_zero, comp_zero]

omit [MonObj A] in
/-- An object with a non-zero endomorphism has a basis vector. -/
theorem nonempty_ι_of_id_ne_zero {N : VecG k ω} (h : 𝟙 N ≠ 0) : Nonempty N.ι := by
  by_contra hne
  exact h (hom_ext fun i => absurd ⟨i⟩ hne)

/-- Every simple module is free on some `δ_g`. -/
theorem exists_iso_free_of_simple (hA : IsTwistedGroupAlgebra A L ψ e) {N : Mod (VecG k ω) A}
    [Simple N] : ∃ g : G, Nonempty (free A (single k ω g) ≅ N) := by
  obtain ⟨z⟩ := nonempty_ι_of_id_ne_zero (N := N.X) fun h => id_nonzero N (Mod.hom_ext _ _ h)
  refine ⟨N.X.deg z, ?_⟩
  let f : free A (single k ω (N.X.deg z)) ⟶ N := lift (pick (single k ω (N.X.deg z)) N.X z rfl)
  have hf : f ≠ 0 := fun h0 => by
    have h1 := congrArg gen h0
    rw [gen_lift] at h1
    refine pick_ne_zero z rfl (h1.trans ?_)
    change unitGen A _ ≫ (0 : A ⊗ _ ⟶ N.X) = 0
    rw [comp_zero]
  have := hA.mono_of_ne_zero hf
  have := isIso_of_mono_of_nonzero hf
  exact ⟨asIso f⟩

/-- The endomorphisms of the free module on a line are the scalars. -/
theorem exists_eq_smul_id (hA : IsTwistedGroupAlgebra A L ψ e) (X : VecG k ω) [Unique X.ι]
    (f : free A X ⟶ free A X) : ∃ r : k, f = r • 𝟙 (free A X) := by
  obtain ⟨t, ht, htu⟩ := hA.exists_unitGen_eq X
  rcases hA.eq_zero_or_exists_pick (freeGen f) with h | ⟨a, ha, r, _, h⟩
  · exact ⟨0, by rw [zero_smul, ← freeMap_freeGen f, h, freeMap_zero]⟩
  obtain rfl : a = 1 := Subtype.ext (by simpa using ha)
  refine ⟨r * t⁻¹, ?_⟩
  rw [← freeMap_freeGen f, h, ← freeMap_unitGen X, htu, freeMap_smul, freeMap_smul, smul_smul,
    mul_assoc, inv_mul_cancel₀ ht, mul_one]

/-- `δ_x` fixes the free module on `δ_g` exactly when `g x g⁻¹ ∈ L`. -/
theorem nonempty_action_iso_iff (hA : IsTwistedGroupAlgebra A L ψ e) (g x : G) :
    Nonempty (free A (single k ω g) ⊙ᵣ single k ω x ≅ free A (single k ω g)) ↔
      g * x * g⁻¹ ∈ L := by
  constructor
  · rintro ⟨i⟩
    let f := (αᵣ (Mod.regular A) (single k ω g) (single k ω x)).hom ≫ i.hom
    have hf : f ≠ 0 := fun h0 => by
      apply hA.id_free_ne_zero (single k ω g)
      have h1 : i.hom = 0 := (cancel_epi _).mp (h0.trans comp_zero.symm)
      rw [← i.inv_hom_id, h1, comp_zero]
    rcases hA.eq_zero_or_exists_pick (freeGen f) with h | ⟨a, ha, _, _, _⟩
    · exact absurd (by rw [← freeMap_freeGen f, h, freeMap_zero]) hf
    · change g * x = a * g at ha
      rw [ha, mul_inv_cancel_right]
      exact a.2
  · intro h
    let a : L := ⟨g * x * g⁻¹, h⟩
    let f : free A (single k ω g ⊗ single k ω x) ⟶ free A (single k ω g) :=
      freeMap (pick (single k ω g ⊗ single k ω x) (A ⊗ single k ω g)
        ((e a, default) : A.ι × PUnit)
        (by change g * x = A.deg (e a) * g; rw [hA.deg_eq]
            exact (inv_mul_cancel_right (g * x) g).symm))
    have hf : f ≠ 0 := freeMap_ne_zero (pick_ne_zero _ _)
    have := hA.isIso_of_ne_zero hf
    exact ⟨(αᵣ (Mod.regular A) (single k ω g) (single k ω x)).symm ≪≫ asIso f⟩

/-- The element `g x g⁻¹` of `L`, for `x` in `g⁻¹ L g`. -/
def conjElem (L : Subgroup G) (g : G) (x : L.comap (MulAut.conj g : G →* G)) : L :=
  ⟨g * x * g⁻¹, x.2⟩

omit [MonObj A] in
/-- Conjugation into `L` is multiplicative. -/
theorem conjElem_mul (g : G) (x y : L.comap (MulAut.conj g : G →* G)) :
    conjElem L g (x * y) = conjElem L g x * conjElem L g y :=
  Subtype.ext (map_mul (MulAut.conj g) (x : G) (y : G))

/-- The cochain `ψ` transported to `g⁻¹ L g` with the correction by `ω`. -/
def conjCochain (ω : groupCohomology.mulCocycles₃ G kˣ) (ψ : L → L → kˣ) (g : G)
    (x y : L.comap (MulAut.conj g : G →* G)) : kˣ :=
  ω.1 (conjElem L g x : G) g y * ψ (conjElem L g x) (conjElem L g y) *
    (ω.1 g x y * ω.1 (conjElem L g x : G) (conjElem L g y : G) g)⁻¹

/-- The generator that exhibits `δ_x` as fixing the free module on `δ_g`. -/
def fixGen (hA : IsTwistedGroupAlgebra A L ψ e) (g : G)
    (x : L.comap (MulAut.conj g : G →* G)) :
    single k ω g ⊗ single k ω (x : G) ⟶ A ⊗ single k ω g :=
  pick _ _ ((e (conjElem L g x), default) : A.ι × PUnit) (by
    change g * (x : G) = A.deg (e (conjElem L g x)) * g
    rw [hA.deg_eq]
    exact (inv_mul_cancel_right (g * (x : G)) g).symm)

/-- The composite of two fixing generators, on the basis. -/
theorem fixGen_comp (hA : IsTwistedGroupAlgebra A L ψ e) (g : G)
    (x y : L.comap (MulAut.conj g : G →* G)) :
    (α_ (single k ω g) (single k ω (x : G)) (single k ω (y : G))).inv ≫
        hA.fixGen g x ▷ single k ω (y : G) ≫
        (α_ A (single k ω g) (single k ω (y : G))).hom ≫
        A ◁ hA.fixGen g y ≫ (α_ A A (single k ω g)).inv ≫ μ ▷ single k ω g =
      (conjCochain ω ψ g x y : k) •
        (single k ω g ◁ (subgroupTensorIso x y).hom ≫ hA.fixGen g (x * y)) := by
  apply hom_ext
  rintro ⟨i, j, l⟩ ⟨p, q⟩
  obtain rfl := Subsingleton.elim i PUnit.unit
  obtain rfl := Subsingleton.elim j PUnit.unit
  obtain rfl := Subsingleton.elim l PUnit.unit
  obtain rfl := Subsingleton.elim q PUnit.unit
  rw [mat_associator_inv_comp, mat_comp_apply, mat_smul_apply, mat_comp_apply]
  erw [Finset.sum_eq_single (((e (conjElem L g x), default), PUnit.unit) :
    (A.ι × PUnit) × PUnit)]
  rotate_left
  · rintro ⟨q₁, q₂⟩ - hq
    rw [mat_whiskerRight]
    split_ifs with h1
    · rw [fixGen, mat_pick, if_neg (fun h2 => hq (Prod.ext h2 h1.symm)), zero_mul]
    · rw [zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  erw [Finset.sum_eq_single ((PUnit.unit, PUnit.unit) : PUnit × PUnit)]
  rotate_left
  · intro b _ hb
    exact absurd (Subsingleton.elim b _) hb
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [mat_whiskerRight, if_pos rfl, mat_whiskerLeft, if_pos rfl, fixGen, mat_pick, if_pos rfl,
    one_mul, mat_associator_hom_comp, mat_comp_apply]
  erw [Finset.sum_eq_single ((e (conjElem L g x), (e (conjElem L g y), default)) :
    A.ι × A.ι × PUnit)]
  rotate_left
  · rintro ⟨q₁, q₂⟩ - hq
    rw [mat_whiskerLeft]
    split_ifs with h1
    · rw [fixGen, mat_pick, if_neg (fun h2 => hq (Prod.ext h1.symm h2)), zero_mul]
    · rw [zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  rw [mat_whiskerLeft, if_pos rfl, fixGen, mat_pick, if_pos rfl, mat_associator_inv_comp,
    mat_whiskerRight, if_pos rfl, hA.mat_mul_apply, fixGen, mat_pick, hA.deg_eq, hA.deg_eq,
    conjElem_mul, conjCochain]
  rw [show mat (subgroupTensorIso (ω := ω) x y).hom (PUnit.unit, PUnit.unit) PUnit.unit =
    (1 : k) by
      change (if (PUnit.unit : PUnit.{1}) = PUnit.unit then ((1 : kˣ) : k) else 0) = 1
      rw [if_pos (Subsingleton.elim _ _), Units.val_one]]
  by_cases hp : p = e (conjElem L g x * conjElem L g y)
  · subst hp
    rw [if_pos rfl, if_pos rfl]
    push_cast
    ring
  · rw [if_neg hp, if_neg (fun h => hp (congrArg Prod.fst h))]
    ring

/-- The free module on `δ_g` has on `g⁻¹ L g` the cochain `conjCochain`. -/
theorem isStableCochain_free (hA : IsTwistedGroupAlgebra A L ψ e) (g : G) :
    IsStableCochain (ω := ω) (free A (single k ω g)) (L.comap (MulAut.conj g : G →* G))
      (conjCochain ω ψ g) := by
  have hiso : ∀ x : L.comap (MulAut.conj g : G →* G),
      IsIso (freeMap (hA.fixGen g x)) := fun x => by
    apply hA.isIso_of_ne_zero
    exact freeMap_ne_zero (pick_ne_zero _ _)
  refine ⟨fun x => (αᵣ (Mod.regular A) (single k ω g) (single k ω (x : G))).symm ≪≫
    (@asIso _ _ _ _ _ (hiso x)), fun x y => ?_⟩
  rw [← cancel_epi (αᵣ (Mod.regular A) (single k ω g)
    (single k ω (x : G) ⊗ single k ω (y : G))).hom]
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, stableComp]
  have hc := MonoidalRightAction.actionHom_associator (single k ω g) (single k ω (x : G))
    (single k ω (y : G)) (Mod.regular A)
  have hc' : (αᵣ (Mod.regular A) (single k ω g)
        (single k ω (x : G) ⊗ single k ω (y : G))).hom ≫
      (αᵣ (free A (single k ω g)) (single k ω (x : G)) (single k ω (y : G))).hom =
      Mod.regular A ⊴ᵣ (α_ (single k ω g) (single k ω (x : G)) (single k ω (y : G))).inv ≫
        (αᵣ (Mod.regular A) (single k ω g ⊗ single k ω (x : G)) (single k ω (y : G))).hom ≫
        (αᵣ (Mod.regular A) (single k ω g) (single k ω (x : G))).hom ⊵ᵣ single k ω (y : G) := by
    rw [← hc, ← actionHomRight_comp_assoc, Iso.inv_hom_id, actionHomRight_id, Category.id_comp]
  rw [reassoc_of% hc', ← comp_actionHomLeft_assoc, Iso.hom_inv_id_assoc,
    reassoc_of% (actionAssoc_freeMap (Z := single k ω (y : G)) (hA.fixGen g x)), freeMap_comp,
    actionHomRight_freeMap, Linear.comp_smul]
  have hr : (αᵣ (Mod.regular A) (single k ω g) (single k ω (x : G) ⊗ single k ω (y : G))).hom ≫
      free A (single k ω g) ⊴ᵣ (subgroupTensorIso x y).hom ≫
        (αᵣ (Mod.regular A) (single k ω g) (single k ω ((x * y : L.comap _) : G))).inv =
      Mod.regular A ⊴ᵣ (single k ω g ◁ (subgroupTensorIso x y).hom) := by
    rw [action_actionHomRight, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id]
    exact Category.comp_id _
  rw [reassoc_of% hr, actionHomRight_freeMap, ← freeMap_smul]
  congr 1
  rw [← hA.fixGen_comp g x y]
  simp only [genComp, Category.assoc]

end IsTwistedGroupAlgebra

end RightAction

end TensorCat
