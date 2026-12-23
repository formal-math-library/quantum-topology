import Canon.Lemmas.SatakeTheory.Tori.Characters.Couniversal
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Natural families of couniversal arrows

Natural families of couniversal arrows compose, and for a family with values in the identity functor
the functor of sources is a right adjoint.

## Main results

* `SatakeTheory.Tori.bijective_map_comp_of_iso`, `SatakeTheory.Tori.exists_natTrans_couniversal_comp`:
  composites;
* `SatakeTheory.Tori.nonempty_adjunction_of_couniversal`: adjunctions;
* `SatakeTheory.Tori.exists_natTrans_couniversal_square`: families are kept by squares.
-/

open CategoryTheory

namespace SatakeTheory.Tori

variable {𝓜 C D E : Type*} [Category* 𝓜] [Category* C] [Category* D] [Category* E]

/-- **Couniversal arrows compose.** -/
theorem bijective_map_comp_of_iso {P : C ⥤ D} {S : D ⥤ E} {R : C ⥤ E} (κ : P ⋙ S ≅ R) {A : C}
    {V : D} {y : E} (a : P.obj A ⟶ V) (ha : ∀ N, Function.Bijective fun f : N ⟶ A => P.map f ≫ a)
    (v : S.obj V ⟶ y) (hv : ∀ N, Function.Bijective fun f : N ⟶ V => S.map f ≫ v) (N : C) :
    Function.Bijective fun f : N ⟶ A => R.map f ≫ κ.inv.app A ≫ S.map a ≫ v := by
  refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
    ((κ.app N).homFromEquiv.bijective.comp ((hv _).comp (ha N)))
  have hn := κ.inv.naturality f
  simp only [Functor.comp_map] at hn
  simp [reassoc_of% hn]

/-- **Natural families of couniversal arrows compose.** -/
theorem exists_natTrans_couniversal_comp {P : C ⥤ D} {S : D ⥤ E} {R : C ⥤ E} (κ : P ⋙ S ≅ R)
    {A : 𝓜 ⥤ C} {F : 𝓜 ⥤ D} {Q : 𝓜 ⥤ E} (a : A ⋙ P ⟶ F)
    (ha : ∀ M N, Function.Bijective fun f : N ⟶ A.obj M => P.map f ≫ a.app M) (v : F ⋙ S ⟶ Q)
    (hv : ∀ M N, Function.Bijective fun f : N ⟶ F.obj M => S.map f ≫ v.app M) :
    ∃ e : A ⋙ R ⟶ Q, ∀ M N, Function.Bijective fun f : N ⟶ A.obj M => R.map f ≫ e.app M :=
  ⟨Functor.whiskerLeft A κ.inv ≫ (Functor.associator _ _ _).inv ≫ Functor.whiskerRight a S ≫ v,
    fun M N => by simpa using bijective_map_comp_of_iso κ (a.app M) (ha M) (v.app M) (hv M) N⟩

/-- The functor of targets may be replaced by an equal one. -/
theorem exists_natTrans_couniversal_of_eq {R : C ⥤ E} {A : 𝓜 ⥤ C} {Q Q' : 𝓜 ⥤ E} (hQ : Q = Q')
    (e : A ⋙ R ⟶ Q) (he : ∀ M N, Function.Bijective fun f : N ⟶ A.obj M => R.map f ≫ e.app M) :
    ∃ e : A ⋙ R ⟶ Q', ∀ M N, Function.Bijective fun f : N ⟶ A.obj M => R.map f ≫ e.app M := by
  subst hQ
  exact ⟨e, he⟩

/-- **The sources of a natural family of couniversal arrows** to the objects of a category form a
right adjoint. -/
theorem nonempty_adjunction_of_couniversal {L : C ⥤ 𝓜} {Γ : 𝓜 ⥤ C} (ε : Γ ⋙ L ⟶ 𝟭 𝓜)
    (h : ∀ M N, Function.Bijective fun f : N ⟶ Γ.obj M => L.map f ≫ ε.app M) :
    Nonempty (L ⊣ Γ) :=
  ⟨.mkOfHomEquiv
    { homEquiv N M := (Equiv.ofBijective _ (h M N)).symm
      homEquiv_naturality_left_symm f g := by simp
      homEquiv_naturality_right {N M M'} f g := by
        refine (h M' N).1 ?_
        have hn := ε.naturality g
        simp only [Functor.comp_map, Functor.id_map] at hn
        have h₁ := (Equiv.ofBijective _ (h M' N)).apply_symm_apply (f ≫ g)
        have h₂ := (Equiv.ofBijective _ (h M N)).apply_symm_apply f
        simp only [Equiv.ofBijective_apply] at h₁ h₂
        simp [h₁, hn, reassoc_of% h₂] }⟩

/-- **Natural families of couniversal arrows of a functor followed by an equivalence are kept** by a
square that keeps those of the functor. -/
theorem exists_natTrans_couniversal_square {C' D' : Type*} [Category* C'] [Category* D'] {P : C ⥤ D}
    {K : D ⥤ D} [K.IsEquivalence] {P' : C' ⥤ D'} {K' : D' ⥤ D'} [K'.IsEquivalence] {s : C ⥤ C'}
    {t : D ⥤ D'} (e₀ : P ⋙ t = s ⋙ P') (κ : K ⋙ t ≅ t ⋙ K')
    (h : ∀ {M : C} {y : D} (η : P.obj M ⟶ y),
      (∀ Z, Function.Bijective fun φ : Z ⟶ M => P.map φ ≫ η) →
        ∀ Z, Function.Bijective fun φ : Z ⟶ s.obj M =>
          P'.map φ ≫ eqToHom (Functor.congr_obj e₀ M).symm ≫ t.map η)
    {A : 𝓜 ⥤ C} {Q : 𝓜 ⥤ D} (e : A ⋙ P ⋙ K ⟶ Q)
    (he : ∀ M N, Function.Bijective fun φ : N ⟶ A.obj M => (P ⋙ K).map φ ≫ e.app M) :
    ∃ e' : (A ⋙ s) ⋙ P' ⋙ K' ⟶ Q ⋙ t, ∀ M N, Function.Bijective
      fun φ : N ⟶ (A ⋙ s).obj M => (P' ⋙ K').map φ ≫ e'.app M := by
  refine ⟨Functor.whiskerLeft A (Functor.whiskerRight (eqToHom e₀.symm) K' ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft P κ.inv) ≫ Functor.whiskerRight e t,
      fun M N => ?_⟩
  have key := couniversal_of_equivalence e₀ κ (M := A.obj M) (V := Q.obj M)
    (fun V' _ η hη => h η hη) (he M) N
  simpa using key

end SatakeTheory.Tori
