import Canon.Lemmas.CategoryTheory.Monoidal.UniversalCounit

/-!
# Couniversal arrows over a point

Let `Ψ V ⟶ F` be a couniversal arrow, for example a counit.  A square of functors that carries it to
a couniversal arrow gives a comparison of the image of `V` with a right adjoint.  If the square has
sections, any other isomorphism that fills it gives a comparison that is invertible after the
section: on the section two such isomorphisms differ by an automorphism of `Ψ`.

## Main results

* `SatakeTheory.CoarseFunctor.isIso_map_homEquiv`: the comparison over the section.
* `SatakeTheory.CoarseFunctor.exists_couniversalSquare`: squares that keep couniversal arrows, on
  equivalent categories.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

section Sections

variable {V T H H' D : Type*} [Category* V] [Category* T] [Category* H] [Category* H'] [Category* D]
  {P : V ⥤ T} {x : T ⥤ V} {Ψ : V ⥤ H} {κ : T ⥤ D} {a : H ⥤ D} {b : D ⥤ H'} {ι : H ⥤ H'}
  [ι.Full] [ι.Faithful]

/-- Natural isomorphisms and fully faithful functors keep couniversal arrows. -/
theorem bijective_natIso_comp (g : Ψ ⋙ ι ≅ Ψ ⋙ ι) {E : V} {F : H} {θ : Ψ.obj E ⟶ F}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ E => Ψ.map φ ≫ θ) (Z : V) :
    Function.Bijective fun φ : Z ⟶ E => ι.map (Ψ.map φ) ≫ g.hom.app E ≫ ι.map θ := by
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((g.app Z).symm.homFromEquiv.bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful ι).map_bijective _ _).comp (hθ Z)))
  simpa using (g.hom.naturality_assoc φ (ι.map θ)).symm

/-- **Couniversal arrows over a point**: let `i` and `α` fill a square that has sections `b` and
`x`, and let `i` carry the couniversal arrow `θ` to a couniversal arrow.  Then the comparison of the
image of `θ` under `α` with a right adjoint is invertible after `x`. -/
theorem isIso_map_homEquiv (e : P ⋙ x ≅ 𝟭 V) (ε : a ⋙ b ≅ ι) (ρ : κ ⋙ b ≅ x ⋙ Ψ ⋙ ι)
    {i : P ⋙ κ ≅ Ψ ⋙ a} {E : V} {F : H} {θ : Ψ.obj E ⟶ F}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ E => Ψ.map φ ≫ θ)
    (hi : ∀ Z, Function.Bijective fun φ : Z ⟶ P.obj E => κ.map φ ≫ i.hom.app E ≫ a.map θ)
    (α : P ⋙ κ ≅ Ψ ⋙ a) {R : D ⥤ T} (adj : κ ⊣ R) :
    IsIso (x.map (adj.homEquiv (P.obj E) (a.obj F) (α.hom.app E ≫ a.map θ))) := by
  let g (j : P ⋙ κ ≅ Ψ ⋙ a) : Ψ ⋙ ι ≅ Ψ ⋙ ι :=
    (Ψ ⋙ ι).leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.symm (Ψ ⋙ ι) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P ρ.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j b ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ ε
  have hg (j : P ⋙ κ ≅ Ψ ⋙ a) : (g j).hom.app E ≫ ι.map θ = ι.map (Ψ.map (e.inv.app E)) ≫
      ρ.inv.app (P.obj E) ≫ b.map (j.hom.app E ≫ a.map θ) ≫ ε.hom.app F := by
    have hε : b.map (a.map θ) ≫ ε.hom.app F = ε.hom.app (Ψ.obj E) ≫ ι.map θ := ε.hom.naturality θ
    simp [g, hε]
  obtain ⟨m, hm⟩ := (hi (P.obj E)).2 (α.hom.app E ≫ a.map θ)
  dsimp only at hm
  let m' : E ⟶ E := e.inv.app E ≫ x.map m ≫ e.hom.app E
  have key : ι.map (Ψ.map m') ≫ (g i).hom.app E ≫ ι.map θ = (g α).hom.app E ≫ ι.map θ := by
    have hρ : ρ.inv.app (P.obj E) ≫ b.map (κ.map m) =
        ι.map (Ψ.map (x.map m)) ≫ ρ.inv.app (P.obj E) := (ρ.inv.naturality m).symm
    have h₁ : ι.map (Ψ.map m') ≫ ι.map (Ψ.map (e.inv.app E)) =
        ι.map (Ψ.map (e.inv.app E)) ≫ ι.map (Ψ.map (x.map m)) := by
      simp [m', ← Functor.map_comp]
    rw [hg, hg, ← hm, reassoc_of% h₁, b.map_comp (κ.map m), Category.assoc, reassoc_of% hρ]
  have : IsIso m' := by
    refine isIso_of_yoneda_map_bijective _ fun Z => ?_
    refine (Function.Bijective.of_comp_iff' (bijective_natIso_comp (g i) hθ Z) _).1 ?_
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp (bijective_natIso_comp (g α) hθ Z)
    simp [← key]
  have h : x.map m = e.hom.app E ≫ m' ≫ e.inv.app E := by simp [m']
  have h₁ : IsIso (x.map m) := h ▸ inferInstance
  have h₂ : IsIso (adj.homEquiv (P.obj E) (a.obj F) (i.hom.app E ≫ a.map θ)) :=
    (adj.isIso_homEquiv_iff_bijective _).2 hi
  rw [← hm, adj.homEquiv_naturality_left, x.map_comp]
  infer_instance

end Sections

section Transfer

variable {V H V' H' : Type*} [Category* V] [Category* H] [Category* V'] [Category* H']
  {Ψ : V ⥤ H} {Ψ' : V' ⥤ H'} {J : V ⥤ V'} {K : H ⥤ H'}

/-- **Couniversal arrows correspond** under an equivalence of sources and a fully faithful functor
of targets. -/
theorem bijective_iff_of_square [J.IsEquivalence] [K.Full] [K.Faithful] (s : Ψ ⋙ K ≅ J ⋙ Ψ')
    {E : V} {F : H} (θ : Ψ.obj E ⟶ F) :
    (∀ U, Function.Bijective fun φ : U ⟶ E => Ψ.map φ ≫ θ) ↔
      ∀ U, Function.Bijective fun φ : U ⟶ J.obj E => Ψ'.map φ ≫ s.inv.app E ≫ K.map θ := by
  have h (U : V) : (Function.Bijective fun φ : U ⟶ E => Ψ.map φ ≫ θ) ↔
      Function.Bijective fun φ : J.obj U ⟶ J.obj E => Ψ'.map φ ≫ s.inv.app E ≫ K.map θ := by
    rw [← Function.Bijective.of_comp_iff _
        ((Functor.FullyFaithful.ofFullyFaithful J).map_bijective _ _),
      ← Function.Bijective.of_comp_iff' ((s.app U).homFromEquiv.bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful K).map_bijective _ _))]
    refine iff_of_eq (congrArg Function.Bijective (funext fun φ => ?_))
    have := s.inv.naturality_assoc φ (K.map θ)
    simp_all
  refine ⟨fun hθ U => ?_, fun hθ U => (h U).2 (hθ _)⟩
  let e := J.objObjPreimageIso U
  refine (Function.Bijective.of_comp_iff'
    ((Ψ'.mapIso e).symm.homFromEquiv (Z := K.obj F)).bijective _).1
      ((congrArg Function.Bijective (funext fun φ => ?_)).mp (((h (J.objPreimage U)).1 (hθ _)).comp
        (e.symm.homFromEquiv (Z := J.obj E)).bijective))
  simp

variable {T D T' D' : Type*} [Category* T] [Category* D] [Category* T'] [Category* D'] {P : V ⥤ T}
  {κ : T ⥤ D} {a : H ⥤ D} {P' : V' ⥤ T'} {κ' : T' ⥤ D'} {a' : H' ⥤ D'} {L : T ⥤ T'} {M : D ⥤ D'}

/-- **Squares that keep couniversal arrows** give such squares on equivalent categories and on full
subcategories of the targets. -/
theorem exists_couniversalSquare [J.IsEquivalence] [L.IsEquivalence] [K.Full] [K.Faithful] [M.Full]
    [M.Faithful] (sP : P ⋙ L ≅ J ⋙ P') (sκ : κ ⋙ M ≅ L ⋙ κ') (s : Ψ ⋙ K ≅ J ⋙ Ψ')
    (sa : a ⋙ M ≅ K ⋙ a') {i' : P' ⋙ κ' ≅ Ψ' ⋙ a'}
    (h' : ∀ {E F} {θ : Ψ'.obj E ⟶ F}, (∀ U, Function.Bijective fun φ : U ⟶ E => Ψ'.map φ ≫ θ) →
      ∀ U, Function.Bijective fun φ : U ⟶ P'.obj E => κ'.map φ ≫ i'.hom.app E ≫ a'.map θ) :
    ∃ i : P ⋙ κ ≅ Ψ ⋙ a, ∀ {E F} {θ : Ψ.obj E ⟶ F},
      (∀ U, Function.Bijective fun φ : U ⟶ E => Ψ.map φ ≫ θ) →
      ∀ U, Function.Bijective fun φ : U ⟶ P.obj E => κ.map φ ≫ i.hom.app E ≫ a.map θ := by
  let t : (P ⋙ κ) ⋙ M ≅ (Ψ ⋙ a) ⋙ M := Functor.isoWhiskerLeft P sκ ≪≫
    Functor.isoWhiskerRight sP κ' ≪≫ Functor.isoWhiskerLeft J i' ≪≫
    Functor.isoWhiskerRight s.symm a' ≪≫ Functor.isoWhiskerLeft Ψ sa.symm
  let i : P ⋙ κ ≅ Ψ ⋙ a := NatIso.ofComponents (fun X => M.preimageIso (t.app X)) fun f =>
    M.map_injective (by simpa using t.hom.naturality f)
  refine ⟨i, fun {E F θ} hθ => (bijective_iff_of_square sκ _).2 fun U => ?_⟩
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (((sa.app F).symm.homToEquiv (Z := κ'.obj U)).bijective.comp
      ((h' ((bijective_iff_of_square s θ).1 hθ) U).comp
        ((sP.app E).homToEquiv (Z := U)).bijective))
  have h₃ : a'.map (K.map θ) ≫ sa.inv.app F = sa.inv.app (Ψ.obj E) ≫ M.map (a.map θ) :=
    sa.inv.naturality θ
  simp [i, t, h₃]

end Transfer

end SatakeTheory.CoarseFunctor
