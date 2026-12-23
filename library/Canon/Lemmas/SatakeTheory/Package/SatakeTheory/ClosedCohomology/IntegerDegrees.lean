import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.NaturalDuality
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedClasses

/-!
# Extensions in integer degrees as maps in the derived category

## Main definitions

* `SatakeTheory.extOfHom`: the extension given by a map to a shift.

## Main results

* `SatakeTheory.exists_endPairing`: endomorphisms of positive degree pair with extensions.
* `SatakeTheory.endPairing_intComp`: the pairing with a composite.
-/

universe w' w u v t

open CategoryTheory Abelian DerivedCategory LanglandsStatement SatakePackage.LanglandsStatement

noncomputable section

namespace SatakePackage

/-- Composition of shifted maps with a map on the right. -/
theorem CategoryTheory.ShiftedHom.comp_postcomp {C : Type*} [Category C] {M : Type*} [AddMonoid M]
    [HasShift C M] {X Y Z Z' : C} {a b c : M} (x : ShiftedHom X Y a) (β : ShiftedHom Y Z b)
    (h : b + a = c) (f : Z ⟶ Z') :
    x.comp (β ≫ f⟦b⟧' : ShiftedHom Y Z' b) h = x.comp β h ≫ f⟦c⟧' := by
  rw [← ShiftedHom.comp_mk₀ β 0 rfl, ← ShiftedHom.comp_mk₀ (x.comp β h) 0 rfl,
    ShiftedHom.comp_assoc _ _ _ h (zero_add b) (by rw [zero_add, h])]

end SatakePackage

namespace SatakePackage.SatakeTheory

variable {k : Type t} [CommRing k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] [HasDerivedCategory.{w'} C]

variable (k) in
/-- The extension in an integer degree given by a map to a shift in the derived category. -/
def extOfHom (A B : C) (i : ℤ) :
    ((singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj B)⟦i⟧) →ₗ[k] IntExt A B i where
  toFun φ m := Ext.homEquiv.symm (m.2.symm ▸ φ)
  map_add' φ ψ := funext fun ⟨m, hm⟩ => by
    subst hm
    exact (Ext.homLinearEquiv (R := k) (X := A) (Y := B) (n := m)).symm.map_add φ ψ
  map_smul' c φ := funext fun ⟨m, hm⟩ => by
    subst hm
    exact (Ext.homLinearEquiv (R := k) (X := A) (Y := B) (n := m)).symm.map_smul c φ

/-- Extensions in an integer degree are maps in the derived category. -/
theorem bijective_extOfHom (A B : C) (i : ℤ) : Function.Bijective (extOfHom k A B i) := by
  by_cases h : 0 ≤ i
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine ⟨fun φ ψ h => Ext.homEquiv.symm.injective (congrFun h ⟨m, rfl⟩), fun x =>
      ⟨(x ⟨m, rfl⟩).hom, funext fun ⟨m', hm'⟩ => ?_⟩⟩
    obtain rfl : m' = m := by omega
    exact Ext.homEquiv.symm_apply_apply _
  · have h1 := subsingleton_hom_shift_of_neg A B (not_le.1 h)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun φ => ⟨0, funext fun m => by
      have := m.2; omega⟩⟩

/-- Composition with a map on the left. -/
theorem extOfHom_precomp {A A' B : C} (f : A' ⟶ A) (i : ℤ)
    (φ : (singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj B)⟦i⟧) :
    extOfHom k A' B i ((singleFunctor C 0).map f ≫ φ) =
      IntExt.precomp (k := k) f B i (extOfHom k A B i φ) := funext fun ⟨m, hm⟩ => by
  subst hm
  refine Ext.homEquiv.injective ((Ext.homEquiv.apply_symm_apply _).trans ?_)
  change _ = ((Ext.mk₀ f).comp (Ext.homEquiv.symm φ) (zero_add m)).hom
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.mk₀_comp]
  exact congrArg _ (Ext.homEquiv.apply_symm_apply φ).symm

/-- Composition with a map on the right. -/
theorem extOfHom_postcomp {A B B' : C} (f : B ⟶ B') (i : ℤ)
    (φ : (singleFunctor C 0).obj A ⟶ ((singleFunctor C 0).obj B)⟦i⟧) :
    extOfHom k A B' i (φ ≫ ((singleFunctor C 0).map f)⟦i⟧' ) =
      IntExt.postcomp (k := k) A f i (extOfHom k A B i φ) := funext fun ⟨m, hm⟩ => by
  subst hm
  refine Ext.homEquiv.injective ((Ext.homEquiv.apply_symm_apply _).trans ?_)
  change _ = ((Ext.homEquiv.symm φ).comp (Ext.mk₀ f) (add_zero m)).hom
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  exact congrArg (· ≫ _) (Ext.homEquiv.apply_symm_apply φ).symm

/-- Composition in integer degrees. -/
theorem extOfHom_comp {A B D : C} {p q r : ℤ} (h : p + q = r)
    (φ : ShiftedHom ((singleFunctor C 0).obj A) ((singleFunctor C 0).obj B) p)
    (ψ : ShiftedHom ((singleFunctor C 0).obj B) ((singleFunctor C 0).obj D) q) :
    extOfHom k A D r (φ.comp ψ ((add_comm q p).trans h)) =
      intComp (k := k) A B D p q r h (extOfHom k A B p φ) (extOfHom k B D q ψ) :=
  funext fun ⟨m, hm⟩ => by
  subst hm
  by_cases h' : 0 ≤ p ∧ 0 ≤ q
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le h'.1
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le h'.2
    simp only [intComp, LinearMap.mk₂_apply, dif_pos h']
    refine Ext.homEquiv.injective ((Ext.homEquiv.apply_symm_apply _).trans ?_)
    change _ = ((Ext.homEquiv.symm φ).comp (Ext.homEquiv.symm ψ) (by exact_mod_cast h)).hom
    rw [Ext.comp_hom]
    exact (congrArg₂ (fun a b => ShiftedHom.comp a b _) (Ext.homEquiv.apply_symm_apply φ)
      (Ext.homEquiv.apply_symm_apply ψ)).symm
  · simp only [intComp, LinearMap.mk₂_apply, dif_neg h']
    refine Ext.homEquiv.injective ((Ext.homEquiv.apply_symm_apply _).trans ?_)
    refine Eq.trans ?_ (Ext.zero_hom ..).symm
    rcases not_and_or.1 h' with hp | hq
    · have := subsingleton_hom_shift_of_neg A B (not_le.1 hp)
      exact (congrArg (fun a => ShiftedHom.comp a ψ _) (Subsingleton.elim φ 0)).trans
        (ShiftedHom.zero_comp _ _ _ _)
    · have := subsingleton_hom_shift_of_neg B D (not_le.1 hq)
      exact (congrArg (fun a => ShiftedHom.comp φ a _) (Subsingleton.elim ψ 0)).trans
        (ShiftedHom.comp_zero _ _ _)

/-- Composition to a natural degree. -/
theorem comp_extOfHom {O B : C} {p q : ℤ} {N : ℕ} (h : p + q = N)
    (φ : ShiftedHom ((singleFunctor C 0).obj O) ((singleFunctor C 0).obj B) p)
    (ψ : ShiftedHom ((singleFunctor C 0).obj B) ((singleFunctor C 0).obj O) q) :
    IntExt.comp (k := k) O B p q N h (extOfHom k O B p φ) (extOfHom k B O q ψ) =
      Ext.homEquiv.symm (φ.comp ψ ((add_comm q p).trans h)) := by
  have h₁ := congrFun (extOfHom_comp (k := k) h φ ψ) ⟨N, rfl⟩
  refine Eq.trans ?_ h₁.symm
  simp only [IntExt.comp, intComp, LinearMap.mk₂_apply]

section Pairing

variable {k : Type t} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [HasExt.{w} C] [HasDerivedCategory.{w'} C] {K : DerivedCategory C} {O A : C}

/-- Endomorphisms of positive degree of a complex `K` pair with the extensions that factor through
`K`. -/
theorem exists_endPairing (κ : (singleFunctor C 0).obj A ⟶ K) (p : (singleFunctor C 0).obj O ⟶ K)
    {a j : ℤ} {N : ℕ} (h : j + a = N)
    (hκ : Function.Bijective fun β : K ⟶ ((singleFunctor C 0).obj O)⟦j⟧ => κ ≫ β) :
    ∃ Ψ : ShiftedHom K K a →ₗ[k] IntExt A O j →ₗ[k] Ext O O N,
      (∀ (x : ShiftedHom K K a) (β : ShiftedHom K ((singleFunctor C 0).obj O) j),
        Ψ x (extOfHom k A O j (κ ≫ β)) = Ext.homEquiv.symm (p ≫ x.comp β h)) ∧
      ∀ x (f : O ⟶ O) b,
        Ψ x (IntExt.postcomp (k := k) _ f _ b) = (Ψ x b).comp (Ext.mk₀ f) (add_zero _) := by
  let E : (K ⟶ ((singleFunctor C 0).obj O)⟦j⟧) ≃ₗ[k] IntExt A O j :=
    LinearEquiv.ofBijective ((extOfHom k A O j).comp (Linear.leftComp k _ κ))
      ((bijective_extOfHom (k := k) A O j).comp hκ)
  have hE : ∀ β, E β = extOfHom k A O j (κ ≫ β) := fun _ => rfl
  let B : ShiftedHom K K a →ₗ[k] (K ⟶ ((singleFunctor C 0).obj O)⟦j⟧) →ₗ[k] Ext O O N :=
    LinearMap.mk₂ k (fun x β => Ext.homEquiv.symm (p ≫ ShiftedHom.comp x β h))
      (fun x y β => by
        rw [ShiftedHom.add_comp, Preadditive.comp_add]
        exact (Ext.homLinearEquiv (R := k)).symm.map_add _ _)
      (fun c x β => by
        rw [ShiftedHom.smul_comp, Linear.comp_smul]
        exact (Ext.homLinearEquiv (R := k)).symm.map_smul _ _)
      (fun x β β' => by
        rw [ShiftedHom.comp_add, Preadditive.comp_add]
        exact (Ext.homLinearEquiv (R := k)).symm.map_add _ _)
      (fun c x β => by
        rw [ShiftedHom.comp_smul, Linear.comp_smul]
        exact (Ext.homLinearEquiv (R := k)).symm.map_smul _ _)
  refine ⟨B.compl₂ E.symm.toLinearMap, fun x β => ?_, fun x f b => ?_⟩
  · change B x (E.symm (extOfHom k A O j (κ ≫ β))) = _
    rw [← hE, LinearEquiv.symm_apply_apply]
    rfl
  · obtain ⟨β, rfl⟩ := E.surjective b
    change B x (E.symm (IntExt.postcomp (k := k) _ f _ (E β))) = (B x (E.symm (E β))).comp _ _
    rw [hE, ← extOfHom_postcomp, Category.assoc, ← hE, ← hE, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]
    refine Ext.homEquiv.injective ?_
    change Ext.homEquiv (Ext.homEquiv.symm _) = ((Ext.homEquiv.symm _).comp _ _).hom
    rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, CategoryTheory.ShiftedHom.comp_postcomp]
    refine (Equiv.apply_symm_apply _ _).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ _) (Ext.homEquiv.apply_symm_apply _).symm

/-- The cup product with an endomorphism of `K` of positive degree, for classes that factor
through `K`. -/
theorem endPairing_intComp {κ : (singleFunctor C 0).obj A ⟶ K} {p : (singleFunctor C 0).obj O ⟶ K}
    {a i j q s : ℤ} {N : ℕ} (h : j + a = N) {x : ShiftedHom K K a}
    {Ψ : IntExt A O j →ₗ[k] Ext O O N}
    (hΨ : ∀ β : ShiftedHom K ((singleFunctor C 0).obj O) j,
      Ψ (extOfHom k A O j (κ ≫ β)) = Ext.homEquiv.symm (p ≫ x.comp β h))
    {M B : C} (r : M ⟶ B) (g : ShiftedHom K ((singleFunctor C 0).obj M) i) (hs : i + a = s)
    (hj : i + q = j) (b : IntExt B O q) :
    Ψ (intComp (k := k) A B O i q j hj
        (extOfHom k A B i (κ ≫ g ≫ ((singleFunctor C 0).map r)⟦i⟧' )) b) =
      IntExt.comp (k := k) O M s q N (by omega) (extOfHom k O M s (p ≫ x.comp g hs))
        (IntExt.precomp (k := k) r O q b) := by
  obtain ⟨ψ, rfl⟩ := (bijective_extOfHom (k := k) B O q).2 b
  rw [← extOfHom_precomp, comp_extOfHom, ← extOfHom_comp]
  have h₁ : ShiftedHom.comp (κ ≫ g ≫ ((singleFunctor C 0).map r)⟦i⟧' ) ψ
      ((add_comm q i).trans hj) = κ ≫ g.comp ((singleFunctor C 0).map r ≫ ψ)
        ((add_comm q i).trans hj) := by
    simp [ShiftedHom.comp]
  rw [h₁, hΨ, ← ShiftedHom.comp_assoc x g _ hs _ (by omega)]
  exact congrArg Ext.homEquiv.symm (Category.assoc _ _ _).symm

end Pairing

end SatakePackage.SatakeTheory

end
