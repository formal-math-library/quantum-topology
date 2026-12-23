import Canon.Lemmas.CategoryTheory.Sites.ComposeEssImage
import Canon.Lemmas.CategoryTheory.StableSystem.Thickenings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.CartesianSheaf
import Canon.Lemmas.WebsterWilliamson.Resolution.Charts
import Canon.Lemmas.WebsterWilliamson.Resolution.Coefficients

/-!
# Classes of sheaves that a power of a number kills

On the lisse-étale site of a quotient stack, let the functions be acyclic for the sheaves of modules
over `ZMod ℓ` that are compatible with inverse images. Then they are acyclic for all sheaves of
modules over a commutative ring that are compatible with inverse images and that a power of `ℓ`
kills: the sheaves for which the functions are acyclic are closed under extensions, and a sheaf that
`ℓ` kills is a sheaf of modules over a quotient ring that is an algebra over `ZMod ℓ`.

## Main results

* `WebsterWilliamson.prop_of_pow_smul_eq_zero`: dévissage for the objects of a class that a power of
  a number kills.
* `WebsterWilliamson.Resolution.isClosedUnderExtensions_isAcyclicBelow`
* `WebsterWilliamson.Resolution.isAcyclicBelow_functions_of_pow_smul`
-/

universe w w' v v' u u'

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace CategoryTheory

/-- The sheaves of modules that `a` kills are sheaves of modules over `R ⧸ a`. -/
theorem Sheaf.essImage_restrictScalars {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Type v} [CommRing R] {a : R} {V : Sheaf J (ModuleCat.{v} R)} (hV : a • 𝟙 V = 0) :
    (Sheaf.restrictScalars J (Ideal.Quotient.mk (Ideal.span {a}))).essImage V := by
  have := StableSystemCat.full_restrictScalars.{v} (f := Ideal.Quotient.mk (Ideal.span {a}))
    Ideal.Quotient.mk_surjective
  refine Sheaf.essImage_sheafCompose _ (fun P ↦ Presheaf.isSheaf_of_isSheaf_comp _ _ _) fun U ↦
    StableSystemCat.exists_restrictScalars_iso _ ((Ideal.span_singleton_le_iff_mem _).2
      (Module.mem_annihilator.2 fun x ↦ ?_))
  exact congr(($hV).hom.app U x)

end CategoryTheory

namespace WebsterWilliamson

/-- Let the class `Q` contain the kernels and cokernels of the maps between its objects. A property
that is closed under extensions holds for the objects in `Q` that a power of `c` kills, if it holds
for those that `c` kills. -/
theorem prop_of_pow_smul_eq_zero {A : Type*} [Category* A] [Abelian A] {P Q : ObjectProperty A}
    [P.IsClosedUnderExtensions] [IsClosedUnderExact Q] [Q.ContainsZero] {c m : ℕ}
    (h : ∀ {L}, Q L → c • 𝟙 L = 0 → P L) {L : A} (hL : Q L) (hL' : c ^ m • 𝟙 L = 0) : P L := by
  induction m generalizing L with
  | zero => exact h hL (by rw [← one_smul ℕ (𝟙 L), ← pow_zero c, hL', smul_zero])
  | succ m ih =>
    let f : L ⟶ L := c • 𝟙 L
    have hf : Q (cokernel f) := prop_of_epi (ShortComplex.exact_cokernel f) inferInstance hL hL
    refine P.prop_X₂_of_shortExact (S := .mk (kernel.ι (cokernel.π f)) (cokernel.π f)
      (kernel.condition _)) { exact := ShortComplex.exact_kernel _ } (ih (prop_image f hL hL) ?_)
        (h hf ?_)
    · have hf : Abelian.factorThruImage f ≫ kernel.ι (cokernel.π f) = f := Abelian.image.fac f
      refine (cancel_epi (Abelian.factorThruImage f)).1
        ((cancel_mono (kernel.ι (cokernel.π f))).1 ?_)
      rw [Preadditive.comp_nsmul, Category.comp_id, Preadditive.nsmul_comp, hf, comp_zero,
        zero_comp, ← hL', pow_succ, mul_smul]
    · refine (cancel_epi (cokernel.π f)).1 ?_
      rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero, ← cokernel.condition f,
        Preadditive.nsmul_comp, Category.id_comp]

namespace Resolution

section Extensions

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A] [Abelian A] [HasExt.{w} A]
  {T : (C ⥤ Type v) ⥤ A} {𝒵 : ObjectProperty (C ⥤ Type v)} {M : ℕ∞} {V W : A} {F : C ⥤ Type v}

theorem postcomp_pullClass {X Y : C ⥤ Type v} (f : X ⟶ Y) (g : V ⟶ W) {m : ℕ}
    (x : Ext (T.obj Y) V m) : (Ext.mk₀ g).postcomp _ (add_zero m) (pullClass T f x) =
      pullClass T f ((Ext.mk₀ g).postcomp _ (add_zero m) x) :=
  Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add m)

/-- A functor that is acyclic for an object is acyclic for isomorphic objects. -/
theorem IsAcyclicBelow.of_iso (h : IsAcyclicBelow T V 𝒵 M F) (e : V ≅ W) :
    IsAcyclicBelow T W 𝒵 M F := fun Z hZ m hm x ↦ by
  obtain ⟨y, hy⟩ := h Z hZ m hm ((Ext.mk₀ e.inv).postcomp _ (add_zero m) x)
  refine ⟨(Ext.mk₀ e.hom).postcomp _ (add_zero m) y, ?_⟩
  rw [← postcomp_pullClass, hy]
  exact (Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero m)).trans (by simp)

variable (T 𝒵 M) in
/-- The objects for which a functor is acyclic are closed under extensions, if the functor has an
element that is compatible with all maps. -/
theorem isClosedUnderExtensions_isAcyclicBelow {p : ∀ q, F.obj q}
    (hp : ∀ {q r} (f : q ⟶ r), F.map f (p q) = p r) :
    ObjectProperty.IsClosedUnderExtensions fun V ↦ IsAcyclicBelow T V 𝒵 M F where
  prop_X₂_of_shortExact {S} hS h₁ h₃ Z hZ m hm x := by
    let s : Z ⟶ FunctorToTypes.prod Z F := FunctorToTypes.prod.lift (𝟙 Z) (constMap p hp Z)
    have hs : s ≫ FunctorToTypes.prod.fst = 𝟙 Z := FunctorToTypes.prod.lift_fst ..
    obtain ⟨y₃, hy₃⟩ := h₃ Z hZ m hm ((Ext.mk₀ S.g).postcomp _ (add_zero m) x)
    have h : (Ext.mk₀ S.g).postcomp _ (add_zero m)
        (x - pullClass T FunctorToTypes.prod.fst (pullClass T s x)) = 0 := by
      rw [map_sub, postcomp_pullClass, postcomp_pullClass, ← hy₃, pullClass_pullClass s, hs,
        pullClass_id, sub_self]
    obtain ⟨x₁, hx₁⟩ := Ext.covariant_sequence_exact₂ _ hS _ h
    obtain ⟨y₁, rfl⟩ := h₁ Z hZ m hm x₁
    refine ⟨(Ext.mk₀ S.f).postcomp _ (add_zero m) y₁ + pullClass T s x, ?_⟩
    rw [map_add, ← postcomp_pullClass]
    exact (congrArg (· + _) hx₁).trans (sub_add_cancel _ _)

end Extensions

/-- A homomorphism from the ring of polynomials is a homomorphism from the coefficients and an
element. -/
theorem existsUnique_comp_algebraMap_eq {A D : Type*} [CommRing A] [CommRing D] (f : A →+* D)
    (x : D) : ∃! ψ : Polynomial A →+* D, ψ.comp (algebraMap A (Polynomial A)) = f ∧ ψ .X = x :=
  ⟨Polynomial.eval₂RingHom f x, ⟨RingHom.ext fun _ ↦ Polynomial.eval₂_C _ _,
    Polynomial.eval₂_X _ _⟩, fun _ ⟨h, h'⟩ ↦ Polynomial.ringHom_ext
      (fun a ↦ congr($h a).trans (Polynomial.eval₂_C _ _).symm)
      (h'.trans (Polynomial.eval₂_X _ _).symm)⟩

open QuotientStack LisseEtale

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

variable (S F) in
/-- The products of representable presheaves with the functions are representable. -/
theorem exists_yoneda_iso_prod_functions {Z : (LisseEtale S F)ᵒᵖ ⥤ Type} :
    (∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) → ∃ p : LisseEtale S F,
      Nonempty (yoneda.obj p ≅ FunctorToTypes.prod Z (functions S F ⋙ forget _)) :=
  fun ⟨p, ⟨e⟩⟩ ↦
    have : Algebra.Smooth p.ring (Polynomial p.ring) := {}
    ⟨_, (exists_yoneda_iso_prod e (B := Polynomial p.ring) (G := forget _) Polynomial.X
      existsUnique_comp_algebraMap_eq).nonempty⟩

variable {R : Type} [CommRing R] [HasExt.{w} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R))]
  {ℓ m : ℕ} [HasExt.{w'} (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ZMod ℓ)))]

/-- Let the functions be acyclic for the sheaves of modules over `ZMod ℓ` that are compatible with
inverse images. Then they are acyclic for all sheaves of modules that are compatible with inverse
images and that a power of `ℓ` kills. -/
theorem isAcyclicBelow_functions_of_pow_smul
    (h : ∀ {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (ZMod ℓ))}, IsCartesian S F _ V →
      IsAcyclicBelow (freeSheaf _ (ZMod ℓ)) V
        (fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) ⊤ (functions S F ⋙ forget _))
    {V : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)} (hV : IsCartesian S F R V)
    (hV' : ℓ ^ m • 𝟙 V = 0) : IsAcyclicBelow (freeSheaf _ R) V
      (fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) ⊤ (functions S F ⋙ forget _) := by
  have := isClosedUnderExtensions_isAcyclicBelow (freeSheaf (lisseEtaleTopology S F) R)
    (fun Z ↦ ∃ p : LisseEtale S F, Nonempty (yoneda.obj p ≅ Z)) ⊤ (F := functions S F ⋙ forget _)
    (p := fun q ↦ (0 : (functions S F).obj q)) (fun f ↦ map_zero ((functions S F).map f).hom)
  refine prop_of_pow_smul_eq_zero (P := fun V ↦ IsAcyclicBelow (freeSheaf _ R) V _ _ _)
    (fun {L} hL hL' ↦ ?_) hV hV'
  let I := Ideal.span {(ℓ : R)}
  have := HasExt.standard (Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (R ⧸ I)))
  obtain ⟨W, ⟨e⟩⟩ := Sheaf.essImage_restrictScalars ((Nat.cast_smul_eq_nsmul R ℓ _).trans hL')
  have hW : IsCartesian S F R ((Sheaf.restrictScalars _ (Ideal.Quotient.mk I)).obj W) :=
    (IsCartesian S F R).prop_of_iso e.symm hL
  have hℓ : (ℓ : R ⧸ I) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  refine IsAcyclicBelow.of_iso ?_ e
  exact (isAcyclicBelow_restrictScalars_iff _ (exists_yoneda_iso_prod_functions S F) W).2
    ((isAcyclicBelow_restrictScalars_iff (ZMod.castHom (ringChar.dvd hℓ) (R ⧸ I))
      (exists_yoneda_iso_prod_functions S F) W).1 (h hW))

end Resolution

end WebsterWilliamson
