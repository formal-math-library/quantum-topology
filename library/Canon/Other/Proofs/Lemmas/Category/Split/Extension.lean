import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Extending from a splitting family

A natural transformation is determined by, and can be prescribed on, objects through which every
identity decomposes; a linear functor out of a category split by a family can be prescribed
arbitrarily on the family; and additive functors out of semisimple abelian categories are exact.
-/

open CategoryTheory Limits

namespace Canon

universe v v' v'' u u' u''

section NatTrans

variable {E : Type u} [Category.{v} E] {A : Type u'} [Category.{v'} A] [Preadditive A]
  {H H' : E ⥤ A} {J : Type u''} {w : J → E}

/-- Natural transformations that agree on a family through which the identities decompose are
equal. -/
theorem natTrans_ext_of_decomposition
    (dec : ∀ X : E, ∃ (K : Type) (_ : Fintype K) (idx : K → J) (p : ∀ a, X ⟶ w (idx a))
      (q : ∀ a, w (idx a) ⟶ X), ∑ a, H.map (p a) ≫ H.map (q a) = 𝟙 (H.obj X))
    {η η' : H ⟶ H'} (h : ∀ x, η.app (w x) = η'.app (w x)) : η = η' := by
  ext X
  obtain ⟨K, _, idx, p, q, htot⟩ := dec X
  rw [← Category.id_comp (η.app X), ← Category.id_comp (η'.app X), ← htot, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Category.assoc, Category.assoc, η.naturality, η'.naturality, h]

/-- A natural transformation may be prescribed on a family through which the identities
decompose, provided that it is natural there. -/
theorem exists_natTrans_of_decomposition
    (dec : ∀ X : E, ∃ (K : Type) (_ : Fintype K) (idx : K → J) (p : ∀ a, X ⟶ w (idx a))
      (q : ∀ a, w (idx a) ⟶ X), ∑ a, H.map (p a) ≫ H.map (q a) = 𝟙 (H.obj X) ∧
        ∑ a, H'.map (p a) ≫ H'.map (q a) = 𝟙 (H'.obj X))
    (e : ∀ x, H.obj (w x) ⟶ H'.obj (w x))
    (nat : ∀ x y (f : w x ⟶ w y), H.map f ≫ e y = e x ≫ H'.map f) :
    ∃ η : H ⟶ H', ∀ x, η.app (w x) = e x := by
  choose K hK idx p q htot using dec
  let φ : ∀ X, H.obj X ⟶ H'.obj X := fun X =>
    ∑ a, H.map (p X a) ≫ e (idx X a) ≫ H'.map (q X a)
  refine ⟨{ app := φ, naturality := fun X Y f => ?_ }, fun x => ?_⟩
  · calc H.map f ≫ φ Y
        = ∑ a, H.map (p X a) ≫ ∑ b, H.map (q X a ≫ f ≫ p Y b) ≫ e (idx Y b) ≫ H'.map (q Y b) := by
          conv_lhs => rw [← Category.id_comp (H.map f), ← (htot X).1, Preadditive.sum_comp,
            Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [φ, Preadditive.comp_sum, Functor.map_comp, Category.assoc]
      _ = ∑ a, H.map (p X a) ≫ e (idx X a) ≫ H'.map (q X a) ≫ H'.map f ≫
            ∑ b, H'.map (p Y b) ≫ H'.map (q Y b) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [reassoc_of% (nat _ _ (q X a ≫ f ≫ p Y b))]
          simp only [Functor.map_comp, Category.assoc]
      _ = φ X ≫ H'.map f := by
          simp only [(htot Y).2, φ, Preadditive.sum_comp, Category.assoc, Category.comp_id]
  · change φ (w x) = e x
    calc φ (w x) = ∑ a, H.map (p (w x) a) ≫ H.map (q (w x) a) ≫ e x :=
          Finset.sum_congr rfl fun a _ => by rw [nat]
      _ = e x := by
          simp only [← Category.assoc, ← Preadditive.sum_comp, (htot (w x)).1, Category.id_comp]

/-- An isomorphism of functors may be prescribed on a family through which the identities
decompose, provided that it is natural there. -/
theorem nonempty_iso_of_decomposition
    (dec : ∀ X : E, ∃ (K : Type) (_ : Fintype K) (idx : K → J) (p : ∀ a, X ⟶ w (idx a))
      (q : ∀ a, w (idx a) ⟶ X), ∑ a, H.map (p a) ≫ H.map (q a) = 𝟙 (H.obj X) ∧
        ∑ a, H'.map (p a) ≫ H'.map (q a) = 𝟙 (H'.obj X))
    (e : ∀ x, H.obj (w x) ≅ H'.obj (w x))
    (nat : ∀ x y (f : w x ⟶ w y), H.map f ≫ (e y).hom = (e x).hom ≫ H'.map f) :
    Nonempty (H ≅ H') := by
  obtain ⟨η, hη⟩ := exists_natTrans_of_decomposition dec (fun x => (e x).hom) nat
  obtain ⟨θ, hθ⟩ := exists_natTrans_of_decomposition (H := H') (H' := H)
    (fun X => let ⟨K, hK, i, p, q, h₁, h₂⟩ := dec X; ⟨K, hK, i, p, q, h₂, h₁⟩) (fun x => (e x).inv)
    fun x y f => by rw [Iso.comp_inv_eq, Category.assoc, nat, Iso.inv_hom_id_assoc]
  exact ⟨⟨η, θ, natTrans_ext_of_decomposition
      (fun X => let ⟨K, hK, i, p, q, h₁,
        _⟩ := dec X; ⟨K, hK, i, p, q, h₁⟩) fun x => by simp [hη, hθ],
    natTrans_ext_of_decomposition
      (fun X => let ⟨K, hK, i, p, q, _,
        h₂⟩ := dec X; ⟨K, hK, i, p, q, h₂⟩) fun x => by simp [hη, hθ]⟩⟩

end NatTrans

section Functor

variable {k : Type*} [Field k] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [Linear k A] [HasFiniteBiproducts A]
  {J : Type u''} {u : J → P}

/-- A linear functor out of a category split by a family may be prescribed on the family. -/
theorem IsSplittingFamily.exists_functor (h : IsSplittingFamily k u) (v : J → A) :
    ∃ G : P ⥤ A, G.Additive ∧ G.Linear k ∧ ∀ x, Nonempty (G.obj (u x) ≅ v x) := by
  classical
  choose sc hsc using fun x (f : u x ⟶ u x) => h.exists_smul x f
  have inj : ∀ x {a b : k}, a • 𝟙 (u x) = b • 𝟙 (u x) → a = b := fun x a b hab =>
    smul_left_injective k (h.id_ne_zero x) hab
  have scAdd : ∀ x f g, sc x (f + g) = sc x f + sc x g := fun x f g =>
    inj x (by rw [← hsc, add_smul, ← hsc, ← hsc])
  have scSmul : ∀ x (c : k) f, sc x (c • f) = c * sc x f := fun x c f =>
    inj x (by rw [← hsc, mul_smul, ← hsc])
  have scComp : ∀ x f g, sc x (f ≫ g) = sc x f * sc x g := fun x f g =>
    inj x (by
      rw [← hsc]
      conv_lhs => rw [hsc x f, hsc x g]
      rw [Linear.smul_comp, Category.id_comp, smul_smul])
  let T : ∀ x y, (u x ⟶ u y) →ₗ[k] (v x ⟶ v y) := fun x y =>
    if e : x = y then
      { toFun := fun f => sc x (f ≫ eqToHom (congrArg u e.symm)) • eqToHom (congrArg v e)
        map_add' := fun f g => by rw [Preadditive.add_comp, scAdd, add_smul]
        map_smul' := fun c f => by rw [Linear.smul_comp, scSmul, mul_smul]; rfl }
    else 0
  have Tself : ∀ x f, T x x f = sc x f • 𝟙 (v x) := fun x f => by simp [T]
  have Tne : ∀ x y, x ≠ y → ∀ f, T x y f = 0 := fun x y hxy f => by simp [T, hxy]
  have Tid : ∀ x, T x x (𝟙 (u x)) = 𝟙 (v x) := fun x => by
    rw [Tself, inj x ((hsc x (𝟙 _)).symm.trans (one_smul k _).symm), one_smul]
  have Tcomp : ∀ x y z f g, T x z (f ≫ g) = T x y f ≫ T y z g := fun x y z f g => by
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz
        rw [Tself, Tself, Tself, scComp, Linear.smul_comp, Category.id_comp, smul_smul]
      · rw [Tne x z hxz, Tne x z hxz, comp_zero]
    · rw [h.eq_zero x y hxy f, zero_comp, map_zero, map_zero, zero_comp]
  choose n idx b hb hpt using h.exists_fin_bicone
  let π : ∀ X a, X ⟶ u (idx X a) := fun X a => eqToHom (hpt X).symm ≫ (b X).π a
  let ι : ∀ X a, u (idx X a) ⟶ X := fun X a => (b X).ι a ≫ eqToHom (hpt X)
  have total : ∀ X, ∑ a, π X a ≫ ι X a = 𝟙 X := fun X => by
    calc ∑ a, π X a ≫ ι X a
        = eqToHom (hpt X).symm ≫ (∑ a, (b X).π a ≫ (b X).ι a) ≫ eqToHom (hpt X) := by
          simp [π, ι, Preadditive.comp_sum, Preadditive.sum_comp]
      _ = 𝟙 X := by rw [IsBilimit.total (hb X).some]; simp
  have orth : ∀ X a a', a ≠ a' → ι X a ≫ π X a' = 0 := fun X a a' ne => by
    simp [π, ι, bicone_ι_π_ne_assoc (b X) ne, bicone_ι_π_ne (b X) ne]
  have self : ∀ X a, ι X a ≫ π X a = 𝟙 _ := fun X a => by simp [π, ι]
  let Gmap : ∀ {X Y : P}, (X ⟶ Y) → ((⨁ fun a => v (idx X a)) ⟶ ⨁ fun a => v (idx Y a)) :=
    fun {X Y} f => biproduct.matrix fun a a' => T _ _ (ι X a ≫ f ≫ π Y a')
  let G : P ⥤ A :=
    { obj := fun X => ⨁ fun a => v (idx X a)
      map := Gmap
      map_id := fun X => biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun a' => by
        simp only [Gmap, Category.id_comp, Category.assoc, biproduct.matrix_π, biproduct.ι_desc,
          Category.comp_id]
        by_cases ha : a = a'
        · subst ha
          rw [self, Tid, biproduct.ι_π_self]
        · rw [orth X a a' ha, map_zero, biproduct.ι_π_ne _ ha]
      map_comp := fun {X Y Z} f g => biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _
        fun a'' => by
        simp only [Gmap, Category.assoc, biproduct.matrix_π, biproduct.ι_desc,
          biproduct.ι_matrix_assoc, biproduct.lift_desc]
        calc T _ _ (ι X a ≫ f ≫ g ≫ π Z a'')
            = T _ _ (∑ a', (ι X a ≫ f ≫ π Y a') ≫ (ι Y a' ≫ g ≫ π Z a'')) := by
              congr 1
              conv_lhs => rw [← Category.id_comp g, ← total Y]
              simp [Preadditive.comp_sum, Preadditive.sum_comp]
          _ = _ := by simp only [map_sum, ← Tcomp] }
  have mapAdd : ∀ {X Y : P} (f g : X ⟶ Y), G.map (f + g) = G.map f + G.map g := fun f g =>
    biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun a' => by simp [G, Gmap]
  have mapSmul : ∀ {X Y : P} (f : X ⟶ Y) (c : k), G.map (c • f) = c • G.map f := fun f c =>
    biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun a' => by simp [G, Gmap]
  refine ⟨G, ⟨fun {X Y f g} => mapAdd f g⟩, ⟨fun f c => mapSmul f c⟩, fun x => ⟨?_⟩⟩
  exact
    { hom := biproduct.desc fun a => T _ x (ι (u x) a)
      inv := biproduct.lift fun a => T x _ (π (u x) a)
      hom_inv_id := biproduct.hom_ext' _ _ fun a => biproduct.hom_ext _ _ fun a' => by
        simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, ← Tcomp]
        erw [Category.id_comp]
        by_cases ha : a = a'
        · subst ha
          rw [self, Tid, biproduct.ι_π_self]
        · rw [orth _ a a' ha, map_zero, biproduct.ι_π_ne _ ha]
      inv_hom_id := by
        simp only [biproduct.lift_desc, ← Tcomp, ← map_sum, total, Tid] }

end Functor

section Exact

variable {P : Type u} [Category.{v} P] [Abelian P] [IsSemisimpleCategory P]
  {A : Type u'} [Category.{v'} A] [Abelian A]

/-- An additive functor out of a semisimple abelian category is right exact. -/
theorem preservesFiniteColimits_of_isSemisimpleCategory (F : P ⥤ A) [F.Additive] :
    PreservesFiniteColimits F :=
  (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).2 fun S hS =>
    have := injective_of_isSemisimpleCategory S.X₁
    let s := hS.splittingOfInjective
    ⟨(s.map F).exact, (s.map F).epi_g⟩

end Exact

end Canon
