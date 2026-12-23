import Canon.Lemmas.LanglandsSpectral.SL.CouniversalArrows

/-!
# Universal counits

Let `F` and `Q` be functors with one target.  An object `M` of the source of `Q` has a universal
counit if there is an arrow `F V ⟶ Q M` that is universal to `Q` and through which the arrows from
values of `F` to `Q M` factor uniquely.  If `F` has a right adjoint, this says that `Q` followed by
it is bijective on the maps out of `M`.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Perrone, Notes on Category Theory, arXiv:1912.10642, Section 4.2.

## Main definitions and results

* `SatakeTheory.HasUniversalCounit F Q M`: the condition.
* `SatakeTheory.hasUniversalCounit_iff`: maps out of `M`.
* `SatakeTheory.HasUniversalCounit.of_equivalence`: transfer along equivalences.
-/

namespace SatakeTheory

open CategoryTheory Opposite LanglandsSpectral

variable {A C D A' C' D' : Type*} [Category* A] [Category* C] [Category* D] [Category* A']
  [Category* C'] [Category* D'] {F : C ⥤ D} {Q : A ⥤ D} {M : A}

variable (F Q M) in
/-- An arrow `F V ⟶ Q M` that is universal to `Q` and through which the arrows from values of `F`
factor uniquely exists. -/
def HasUniversalCounit : Prop :=
  ∃ (V : C) (θ : F.obj V ⟶ Q.obj M),
    (∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ θ) ∧ Q.IsUniversalArrowTo θ

/-- An arrow `F V ⟶ Q M` through which the arrows out of values of `F` factor uniquely is universal
to `Q` exactly when `Q` followed by the right adjoint of `F` is bijective on the maps out of `M`. -/
theorem isUniversalArrowTo_iff_bijective_map {G : D ⥤ C} (adj : F ⊣ G) {V : C}
    {θ : F.obj V ⟶ Q.obj M} (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ θ) :
    Q.IsUniversalArrowTo θ ↔ ∀ N, Function.Bijective ((Q ⋙ G).map : (M ⟶ N) → _) := by
  have := (isUniversalArrowTo_op_iff adj θ).1 ((isUniversalArrowTo_op_iff_bijective θ).2 hθ)
  let e := asIso (adj.homEquiv V (Q.obj M) θ)
  refine forall_congr' fun N => ?_
  rw [← (adj.homEquiv V (Q.obj N)).comp_bijective, ← e.symm.homFromEquiv.comp_bijective]
  exact iff_of_eq (congrArg Function.Bijective (funext fun φ => adj.homEquiv_naturality_right θ _))

/-- **Universal counits of an object are bijections on the maps out of it.** -/
theorem hasUniversalCounit_iff {G : D ⥤ C} (adj : F ⊣ G) :
    HasUniversalCounit F Q M ↔ ∀ N, Function.Bijective ((Q ⋙ G).map : (M ⟶ N) → _) := by
  refine ⟨fun ⟨V, θ, h, hu⟩ => (isUniversalArrowTo_iff_bijective_map adj h).1 hu, fun h => ?_⟩
  have hc := (isUniversalArrowTo_op_iff_bijective (F := F) (M := G.obj (Q.obj M))
    (adj.counit.app (Q.obj M))).1 (adj.op.isUniversalArrowTo_unit (op (Q.obj M)))
  exact ⟨_, _, hc, (isUniversalArrowTo_iff_bijective_map (Q := Q) (M := M) adj hc).2 h⟩

/-- Unique factorisation through an arrow does not depend on an isomorphism of its target. -/
theorem bijective_map_comp_iso {V : C} {B B' : D} {θ : F.obj V ⟶ B}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ θ) (i : B ⟶ B') [IsIso i] (Z : C) :
    Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ θ ≫ i :=
  (congrArg Function.Bijective (funext fun _ => Category.assoc _ _ _)).mp
    ((asIso i).homToEquiv.bijective.comp (hθ Z))

/-- Unique factorisation through the value of an arrow does not depend on an isomorphism of the
target of the arrow. -/
theorem bijective_map_comp_map {T : A ⥤ A'} {T' : A' ⥤ D} {V : C} {M N : A}
    {x : F.obj V ⟶ T'.obj (T.obj M)} {η : M ⟶ N}
    (h : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ x ≫ (T ⋙ T').map η) {R : A'}
    (ε : T.obj N ⟶ R) [IsIso ε] (Z : C) :
    Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ x ≫ T'.map (T.map η ≫ ε) := by
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (bijective_map_comp_iso h (T'.map ε) Z)
  simp

/-- Universal counits do not depend on an isomorphism of the object. -/
theorem HasUniversalCounit.of_iso {M' : A} (h : HasUniversalCounit F Q M) (i : M ≅ M') :
    HasUniversalCounit F Q M' :=
  have ⟨V, θ, hθ, hu⟩ := h
  ⟨V, θ ≫ Q.map i.hom, bijective_map_comp_iso hθ _,
    (Functor.IsUniversalArrowTo.postcomp_iff i.hom θ).2 hu⟩

/-- Along equivalences of both categories unique factorisation is kept and reflected. -/
theorem bijective_map_comp_equivalence_iff {F' : C' ⥤ D'} {UC : C ⥤ C'} {UD : D ⥤ D'}
    [UC.IsEquivalence] [UD.IsEquivalence] (e : F ⋙ UD ≅ UC ⋙ F') {V : C} {B : D}
    (θ : F.obj V ⟶ B) :
    (∀ Z, Function.Bijective fun φ : Z ⟶ UC.obj V => F'.map φ ≫ e.inv.app V ≫ UD.map θ) ↔
      ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ θ := by
  rw [← isUniversalArrowTo_op_iff_bijective, ← isUniversalArrowTo_op_iff_bijective]
  exact Functor.IsUniversalArrowTo.map_equivalence_iff (G := F.op) (K := UD.op) (U := UC.op)
    (G' := F'.op) (NatIso.op e.symm) (N := op V) θ.op

/-- Unique factorisation through the value of an arrow transfers along equivalences. -/
theorem exists_bijective_map_comp {F' : C' ⥤ D'} {T : A ⥤ D} {T' : A' ⥤ D'} {UA : A ⥤ A'}
    {UC : C ⥤ C'} {UD : D ⥤ D'} [UC.IsEquivalence] [UD.IsEquivalence] (e : F ⋙ UD ≅ UC ⋙ F')
    (ν : T ⋙ UD ≅ UA ⋙ T') {V : C} {M N : A} {θ : M ⟶ N} (i : F.obj V ≅ T.obj M)
    (h : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ≫ i.hom ≫ T.map θ) {N' : A'}
    (κ : UA.obj N ≅ N') :
    ∃ j : F'.obj (UC.obj V) ≅ T'.obj (UA.obj M), ∀ Z, Function.Bijective fun φ : Z ⟶ UC.obj V =>
      F'.map φ ≫ j.hom ≫ T'.map (UA.map θ ≫ κ.hom) := by
  refine ⟨e.symm.app V ≪≫ UD.mapIso i ≪≫ ν.app M, fun Z => ?_⟩
  have hn := ν.hom.naturality θ
  dsimp at hn
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp (bijective_map_comp_iso
    ((bijective_map_comp_equivalence_iff e _).2 h) (ν.hom.app N ≫ T'.map κ.hom) Z)
  simp [reassoc_of% hn]

/-- **Universal counits transfer along equivalences** of the three categories. -/
theorem HasUniversalCounit.of_equivalence {F' : C' ⥤ D'} {Q' : A' ⥤ D'} {UA : A ⥤ A'} {UC : C ⥤ C'}
    {UD : D ⥤ D'} [UA.IsEquivalence] [UC.IsEquivalence] [UD.IsEquivalence]
    (eF : F ⋙ UD ≅ UC ⋙ F') (eQ : Q ⋙ UD ≅ UA ⋙ Q') (h : HasUniversalCounit F' Q' (UA.obj M)) :
    HasUniversalCounit F Q M := by
  obtain ⟨V', θ', hθ, hu⟩ := h
  let V := UC.objPreimage V'
  let i : UC.obj V ≅ V' := UC.objObjPreimageIso V'
  obtain ⟨θ, hm⟩ := UD.map_surjective (eF.hom.app V ≫ F'.map i.hom ≫ θ' ≫ eQ.inv.app M)
  refine ⟨V, θ, (bijective_map_comp_equivalence_iff eF θ).1 fun Z => ?_, ?_⟩
  · have h' := (bijective_map_comp_iso hθ (eQ.inv.app M) Z).comp i.homToEquiv.bijective
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp h'
    simp [hm]
  · refine (Functor.IsUniversalArrowTo.map_equivalence_iff eQ θ).1 ?_
    have h' := (Functor.IsUniversalArrowTo.precomp_iff (eF.hom.app V ≫ F'.map i.hom) θ').2 hu
    rw [hm]
    simpa using h'

end SatakeTheory
