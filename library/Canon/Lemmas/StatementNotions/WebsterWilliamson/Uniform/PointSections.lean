import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BaseSections
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.PointSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SystemLimits
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.AdicMaps
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The cohomology of `ℓ`-adic sheaves on the point

On the point, the global sections of a quotient of a Weil system lift, if the transition maps of the
kernel are surjective. So a constructible `ℓ`-adic sheaf has no cohomology in degree one.

## Main results

* `WebsterWilliamson.Weil.surjective_pushforward_map`: global sections lift.
* `WebsterWilliamson.Weil.subsingleton_adicPushforward_one`: the cohomology in degree one.
-/

open CategoryTheory Limits Opposite DerivedCategory

noncomputable section

namespace WebsterWilliamson

/-- Sequences of elements are compatible with all transition maps, if they are with those between
neighbours. -/
theorem map_eq_of_succ {R : Type*} [Ring R] {H : ℕᵒᵖ ⥤ ModuleCat R} {x : ∀ m : ℕ, H.obj (op m)}
    (hx : ∀ m : ℕ, H.map (homOfLE m.le_succ).op (x (m + 1)) = x m) {m n : ℕ} (h : m ≤ n) :
    H.map (homOfLE h).op (x n) = x m := by
  induction n, h using Nat.le_induction with
  | base => exact congr($(H.map_id _) _)
  | succ n h ih =>
    rw [← ih, ← hx n]
    exact congr($(H.map_comp (homOfLE n.le_succ).op (homOfLE h).op) _)

/-- Let the transition maps of the kernel of a surjective map of projective systems be surjective.
Then compatible sequences of elements lift. -/
theorem exists_compatible_lift {A B C : ℕ → Type*} [∀ m, AddCommGroup (A m)]
    [∀ m, AddCommGroup (B m)] [∀ m, AddCommGroup (C m)] {f : ∀ m, A m →+ B m} {g : ∀ m, B m →+ C m}
    (hf : ∀ m, Function.Exact (f m) (g m)) (hg : ∀ m, Function.Surjective (g m))
    {a : ∀ m, A (m + 1) →+ A m} {b : ∀ m, B (m + 1) →+ B m} {c : ∀ m, C (m + 1) →+ C m}
    (ha : ∀ m, Function.Surjective (a m)) (hab : ∀ m x, f m (a m x) = b m (f (m + 1) x))
    (hbc : ∀ m x, g m (b m x) = c m (g (m + 1) x)) {z : ∀ m, C m}
    (hz : ∀ m, c m (z (m + 1)) = z m) :
    ∃ y : ∀ m, B m, (∀ m, b m (y (m + 1)) = y m) ∧ ∀ m, g m (y m) = z m := by
  let L (m : ℕ) := {y : B m // g m y = z m}
  have key (m : ℕ) (y : L m) : ∃ y' : L (m + 1), b m y'.1 = y.1 := by
    obtain ⟨y', hy'⟩ := hg (m + 1) (z (m + 1))
    obtain ⟨x, hx⟩ := (hf m (b m y' - y.1)).1 (by rw [map_sub, hbc, hy', hz, y.2, sub_self])
    obtain ⟨x, rfl⟩ := ha m x
    exact ⟨⟨y' - f (m + 1) x, by rw [map_sub, hy', (hf _).apply_apply_eq_zero, sub_zero]⟩, by
      rw [map_sub, ← hab, hx, sub_sub_cancel]⟩
  choose s hs using key
  let y (m : ℕ) : L m := Nat.rec ⟨_, (hg 0 _).choose_spec⟩ s m
  exact ⟨fun m ↦ (y m).1, fun m ↦ hs m (y m), fun m ↦ (y m).2⟩

section

variable {R V W M M' N : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M'] [AddCommGroup N]
  [Module R N] {φ : Module.End R V} {ψ : Module.End R W} {θ : N → N} (h : ∃ (δ : V →ₗ[R] M)
    (ε : M →ₗ[R] W), Function.Exact φ δ ∧ Function.Exact δ ε ∧ Function.Exact ε ψ)

include h

/-- If the first module in an exact sequence vanishes, the next one maps injectively to a kernel. -/
theorem exists_injective_of_exact (hV : Subsingleton V) (i : Nonempty (M' ≃ₗ[R] M))
    (e : ∃ e : W ≃ₗ[R] N, ∀ x, e (ψ x) = θ (e x)) :
    ∃ ε : M' →ₗ[R] N, Function.Injective ε ∧ ∀ x, x ∈ Set.range ε ↔ θ x = 0 := by
  obtain ⟨δ, ε, -, h, h'⟩ := h
  obtain ⟨e, he⟩ := e
  obtain ⟨i⟩ := i
  have hε : Function.Injective ε := (injective_iff_map_eq_zero ε).2 fun x hx ↦ by
    obtain ⟨y, rfl⟩ := (h x).1 hx
    exact (congrArg δ (Subsingleton.elim y 0)).trans (map_zero δ)
  refine ⟨e.toLinearMap ∘ₗ ε ∘ₗ i.toLinearMap, e.injective.comp (hε.comp i.injective), fun x ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [← he, e.map_eq_zero_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ (h' x).2 ⟨i y, e.injective hy⟩, fun hx ↦ ((h' x).1 hx).imp' i.symm fun y hy ↦
    congrArg e ((congrArg ε (i.apply_symm_apply y)).trans hy)⟩

/-- If the last module in an exact sequence vanishes, the one before it is a cokernel. -/
theorem exists_surjective_of_exact (hW : Subsingleton W)
    (e : ∃ e : V ≃ₗ[R] N, ∀ x, e (φ x) = θ (e x)) :
    ∃ δ : N →ₗ[R] M, Function.Surjective δ ∧ ∀ x, δ x = 0 ↔ ∃ y, θ y = x := by
  obtain ⟨δ, ε, h, h', -⟩ := h
  obtain ⟨e, he⟩ := e
  refine ⟨δ ∘ₗ e.symm.toLinearMap, fun x ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (h' x).1 (Subsingleton.elim _ _)
    exact ⟨e y, congrArg δ (e.symm_apply_apply y)⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    refine (congrArg (δ · = 0) (e.symm_apply_apply x)).to_iff.trans ((h x).trans ⟨?_, ?_⟩)
    · rintro ⟨y, rfl⟩
      exact ⟨e y, (he y).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := e.surjective y
      exact ⟨y, e.injective ((he y).trans hy)⟩

end

namespace Weil

open QuotientStack LisseEtale

/-- Over an algebraically closed field, the sections over the base of an epimorphism of sheaves are
surjective. -/
theorem surjective_app_base {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
    [Algebra.IsSeparable k F] [IsAlgClosed F] {R : Type} [CommRing R]
    {K K' : Sheaf (lisseEtaleTopology (basePoint k) F) (ModuleCat.{0} R)} (g : K ⟶ K') [Epi g] :
    Function.Surjective (g.hom.app (op (base k F))) := fun s ↦ by
  have : Sheaf.IsLocallySurjective g := (Sheaf.isLocallySurjective_iff_epi' _ g).2 inferInstance
  obtain ⟨q, f, ⟨t, ht⟩, hf, Q, -⟩ :=
    Presheaf.imageSieve_mem (lisseEtaleTopology (basePoint k) F) g.hom s (⊥ : PrimeSpectrum F)
  obtain rfl := eq_toBase f
  obtain ⟨f, -, hf, -⟩ := exists_section hf Q
  exact ⟨K.obj.map f.op t, (NatTrans.naturality_apply g.hom f.op t).trans
    ((congrArg (K'.obj.map f.op) ht).trans
      ((congr($(K'.obj.map_comp (toBase q).op f.op) s)).symm.trans
        ((congrArg (fun f ↦ K'.obj.map f.op s) hf).trans congr($(K'.obj.map_id _) s))))⟩

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F]
  {R : Type} [CommRing R]

/-- On the point, the global sections of the quotient of a Weil system lift, if the transition maps
of the kernel are surjective. -/
theorem surjective_pushforward_map {X : ShortComplex (WeilSystem (basePoint k) F R)}
    (hX : X.ShortExact) (h : ∀ m : ℕ, Epi (X.X₁.obj.a.map (homOfLE m.le_succ).op)) :
    Function.Surjective ((pushforward (basePoint k) F R).map X.g) := fun c ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let G (m : ℕ) : WeilSystem (basePoint k) F R ⥤ ModuleCat.{0} R :=
    forgetSystem _ F R ⋙ (evaluation _ _).obj (op m) ⋙ sheafToPresheaf _ _ ⋙
      (evaluation _ _).obj (op (base k F))
  let τ (V : WeilSystem (basePoint k) F R) (m : ℕ) : (G (m + 1)).obj V ⟶ (G m).obj V :=
    (V.obj.a.map (homOfLE m.le_succ).op).hom.app (op (base k F))
  have hg (m : ℕ) : Function.Surjective ((G m).map X.g) := by
    have := hX.epi_g
    have : Epi ((forgetSystem _ F R).map X.g) := inferInstance
    have : Epi (((forgetSystem _ F R).map X.g).app (op m)) := (NatTrans.epi_iff_epi_app _).1 this _
    exact (surjective_app_base (((forgetSystem _ F R).map X.g).app (op m)) :)
  have hf (m : ℕ) : Function.Exact ((G m).map X.f) ((G m).map X.g) := by
    have h₁ : PreservesFiniteLimits (G m) := inferInstance
    have h₂ : (G m).Additive := Functor.additive_of_preserves_binary_products _
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      (hX.exact.map_of_mono_of_preservesKernel (G m) hX.mono_f inferInstance)
  have h' (m : ℕ) : Function.Surjective (τ X.X₁ m) :=
    have := h m
    surjective_app_base _
  have hτ {V W : WeilSystem (basePoint k) F R} (f : V ⟶ W) (m : ℕ) (x : (G (m + 1)).obj V) :
      (G m).map f (τ V m x) = τ W m ((G (m + 1)).map f x) :=
    congr(($(f.hom.f.naturality (homOfLE m.le_succ).op)).hom.app (op (base k F)) x)
  let c' : globalSections X.X₃.obj.a := c
  obtain ⟨y, hy, hy'⟩ := exists_compatible_lift (f := fun m ↦ ((G m).map X.f).hom.toAddMonoidHom)
    (g := fun m ↦ ((G m).map X.g).hom.toAddMonoidHom) hf hg
      (a := fun m ↦ (τ _ m).hom.toAddMonoidHom) (b := fun m ↦ (τ _ m).hom.toAddMonoidHom)
        (c := fun m ↦ (τ _ m).hom.toAddMonoidHom) h' (fun m x ↦ hτ X.f m x)
          (fun m x ↦ hτ X.g m x) (z := fun m ↦ c'.1 (op m) (op (base k F)))
            fun m ↦ c'.2.2 (homOfLE m.le_succ).op _
  let s : globalSections X.X₂.obj.a :=
    ⟨fun m p ↦ (X.X₂.obj.a.obj m).obj.map (toBase p.unop).op (y m.unop), fun m p q f ↦
      map_toBase f.unop (y m.unop), fun m n f p ↦
        congr($((X.X₂.obj.a.map f).hom.naturality (toBase p.unop).op) (y m.unop)).trans
          (congrArg ((X.X₂.obj.a.obj n).obj.map (toBase p.unop).op) (map_eq_of_succ
            (H := X.X₂.obj.a ⋙ sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (base k F))) hy
              (leOfHom f.unop)))⟩
  refine ⟨s, Subtype.ext (funext₂ fun m p ↦ ?_)⟩
  exact congr($((X.g.hom.f.app m).hom.naturality (toBase p.unop).op) (y m.unop)).trans
    ((congrArg ((X.X₃.obj.a.obj m).obj.map (toBase p.unop).op) (hy' m.unop)).trans
      (c'.2.1 m (toBase p.unop).op))

variable {V : WeilSystem (basePoint k) F R}
  (hV : ∀ m : ℕ, Epi (V.obj.a.map (homOfLE m.le_succ).op))

include hV

open Abelian in
theorem ext_regularSystem_eq_zero [HasExt.{1} (WeilSystem (basePoint k) F R)]
    (x : Ext (regularSystem _ F R) V 1) : x = 0 := by
  let X := ShortComplex.mk (Injective.ι V) (cokernel.π _) (cokernel.condition _)
  have hX : X.ShortExact := { exact := ShortComplex.exact_cokernel _ }
  have : Injective X.X₂ := inferInstanceAs (Injective (Injective.under V))
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hX x (Ext.eq_zero_of_injective _) rfl
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  obtain ⟨s, hs⟩ := surjective_pushforward_map hX hV
    ((pushforward _ F R).map f (regularSection _ F R 0))
  obtain ⟨g, rfl⟩ := (bijective_map_regularSection _).2 s
  obtain rfl : g ≫ X.g = f := (bijective_map_regularSection _).1 hs
  rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hX.comp_extClass, Ext.comp_zero]

/-- On the point, an `ℓ`-adic sheaf with surjective transition maps has no cohomology in degree
one. -/
theorem subsingleton_adicPushforward_one : Subsingleton ((adicPushforward (basePoint k) F R 1).obj
    ((AdicComplex.of _ F R).obj ((Plus.singleFunctor _ 0).obj V))) := by
  obtain ⟨e, -⟩ := exists_adicPushforward_equiv
    ((AdicComplex.of _ F R).obj ((Plus.singleFunctor _ 0).obj V)) 1
  obtain ⟨e', -⟩ := exists_map_shift_equiv (R := R) (AdicComplex.of _ F R) (j := 1)
    (bijective_map_regularSystem (((Plus.singleFunctor _ 0).obj V)⟦(1 : ℤ)⟧))
  obtain ⟨e'', -⟩ := exists_map_shift_equiv (R := R) Plus.ι
    (P := (Plus.singleFunctor _ 0).obj (regularSystem _ F R)) (L := (Plus.singleFunctor _ 0).obj V)
      (j := 1) ⟨Plus.ι.map_injective, Plus.ι.map_surjective⟩
  have := HasExt.standard (WeilSystem (basePoint k) F R)
  have := subsingleton_of_forall_eq _ (ext_regularSystem_eq_zero hV)
  have e₀ : Abelian.Ext (regularSystem (basePoint k) F R) V 1 ≃ _ := Abelian.Ext.homEquiv
  exact (e₀.trans (e''.symm.trans (e'.trans e)).toEquiv).symm.subsingleton

end Weil

end WebsterWilliamson
