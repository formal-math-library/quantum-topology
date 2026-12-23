import Canon.Lemmas.MainEquivalence.Local.AttachedArrows
import Canon.Lemmas.MainEquivalence.Local.DiagonalObjects
import Canon.Lemmas.SatakeTheory.Existence.Duals.StrataClasses

/-!
# Shifted values on the diagonal of two labels

The Gysin map of a value of a functor of one label goes to the object on the diagonal of two labels
with the second shift of this value.  The join of a value after such an object is again one.  So, if
all maps from an object to such targets go through one arrow, those from the join of a value after
the object go through the join of the value after the arrow.

## Main definition and results

* `SatakeTheory.MainEquivalence.IsGysinValue`: the targets.
* `SatakeTheory.MainEquivalence.IsGysinValue.attach`: joining a value after one of them.
* `SatakeTheory.MainEquivalence.IsGysinValue.surjective_comp_attach`: maps to them.
-/

universe w v₁ u₁ v₂ u₂ v u

open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad SatakeTheory.OneLabelFunctor
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory.MainEquivalence

variable {𝒯 : FactorisationOperad.{w} → Type u} [∀ X, Category.{v} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {F : OneLabelFunctor C P} {hP : HasTuples P} {h : HasColourStrata T}
  {M : h.stratification.Realisation P}

/-- The restriction of the join of a value after an object is the value of an exact functor at the
restriction of the object, and this functor joins the value after all objects. -/
theorem exists_isExactFunctor_restrict (hs : F.KeepsTriangles hP M)
    {c d : FactorisationColour.{w}} {hc : c.isHecke = true} (hd : d.isHecke = true)
    {N L : 𝒯 (single c)} {V : C} {j : c.Label}
    {m : F.add hP ((M.incl _).obj N) V ⟶ (M.incl _).obj L}
    (hm : P.IsStronglyCocartesian (attachStep hc j (Equiv.swap 0 1)) m) (r : single c ⟶ single d) :
    ∃ (l : d.Label) (G : 𝒯 (single d) ⥤ 𝒯 (single d)), IsExactFunctor G ∧
      Nonempty ((T r).obj L ≅ G.obj ((T r).obj N)) ∧
      ∀ A, ∃ m : F.add hP ((M.incl _).obj A) V ⟶ (M.incl _).obj (G.obj A),
        P.IsStronglyCocartesian (attachStep hd l (Equiv.swap 0 1)) m := by
  obtain ⟨l, L', m', ρ', -, hm', hρ', -⟩ := exists_restrict hd (M.isStronglyCocartesian r N) hm
  obtain ⟨G, hG, hn⟩ := hs hd V l
  obtain ⟨e, he⟩ := exists_iso_attach M (i := (M.incl _).mapIso (Iso.refl ((T r).obj N)))
    (M.isHomLift _) hm' (hn _).choose_spec
  obtain ⟨i, -⟩ := M.exists_iso_of_isStronglyCocartesian _ (M.isStronglyCocartesian r L)
    (ρ' ≫ e.hom) (isStronglyCocartesian_comp hρ' (.of_isIso P (𝟙 (single d)) e.hom)
      (Category.comp_id r).symm)
  exact ⟨l, G, hG, ⟨i⟩, hn⟩

variable (F M) in
/-- An object over two labels is supported on the diagonal, and its value there is the second shift
of the value of `F` at `V`: the target of the Gysin map. -/
def IsGysinValue (V : C) (N : 𝒯 (single twoLabels)) : Prop :=
  IsDiagonal T N ∧ ∃ (A : 𝒯 (steps 1)) (i : F.toFunctor.obj V ≅ (M.incl _).obj A),
    P.IsHomLift (𝟙 (steps 1)) i.hom ∧ Nonempty ((T (mergeLabels 1)).obj N ≅ A⟦(2 : ℤ)⟧)

/-- **Joining a value** after the target of a Gysin map gives the target for the tensor product. -/
theorem IsGysinValue.attach (hs : F.KeepsTriangles hP M) {W V : C} {N L : 𝒯 (single twoLabels)}
    (hN : IsGysinValue F M W N) {j : twoLabels.{w}.Label}
    {m : F.add hP ((M.incl _).obj N) V ⟶ (M.incl _).obj L}
    (hm : P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) m) :
    IsGysinValue F M (W ⊗ V) L := by
  obtain ⟨hN, A, i, hi, ⟨e⟩⟩ := hN
  refine ⟨fun {U r R D} hr hD => ?_, ?_⟩
  · obtain ⟨b, hb, hb', -⟩ := hr.exists_label
    obtain ⟨d, rfl⟩ := exists_eq_single hb'
    obtain ⟨l, G, hG, ⟨e⟩, -⟩ := exists_isExactFunctor_restrict hs
      (hr.isHecke_eq (0 : Fin 1) b hb) hm r
    exact (hG.isZero (hN hr hD)).of_iso e
  · obtain ⟨l, G, hG, ⟨e'⟩, hG'⟩ := exists_isExactFunctor_restrict (d := oneLabel) hs rfl hm
      (mergeLabels 1)
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 l
    obtain ⟨i', hi'⟩ := exists_iso_attach M hi (F.isStronglyCocartesian_mulAdded hP W V)
      (hG' A).choose_spec
    obtain ⟨s₁⟩ := hG.nonempty_shiftIso A
    obtain ⟨s₂⟩ := hG.nonempty_shiftIso (A⟦(1 : ℤ)⟧)
    let a (A : 𝒯 (single oneLabel)) : A⟦(2 : ℤ)⟧ ≅ A⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ :=
      (shiftFunctorAdd' _ (1 : ℤ) 1 2 rfl).app A
    exact ⟨G.obj A, i', hi', ⟨e' ≪≫ G.mapIso (e ≪≫ a A) ≪≫ s₂ ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso s₁ ≪≫ (a _).symm⟩⟩

/-- **Maps to the targets of Gysin maps**: if all maps from an object to them go through an arrow,
those from the join of a value after it go through the join of the value after the arrow. -/
theorem IsGysinValue.surjective_comp_attach [RightRigidCategory C] (hF : F.KeepsUnits hP)
    (hs : F.KeepsTriangles hP M) {E E₁ J J₁ : 𝒯 (single twoLabels)} {t : E ⟶ E₁}
    (ht : ∀ (W : C) N, IsGysinValue F M W N → Function.Surjective fun g : E₁ ⟶ N => t ≫ g) {V : C}
    {j : twoLabels.{w}.Label} {i : F.add hP ((M.incl _).obj E) V ⟶ (M.incl _).obj J}
    (hi : P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i)
    {i₁ : F.add hP ((M.incl _).obj E₁) V ⟶ (M.incl _).obj J₁}
    (hi₁ : P.IsStronglyCocartesian (attachStep (c := twoLabels) rfl j (Equiv.swap 0 1)) i₁)
    {t' : J ⟶ J₁} (e : F.addMap hP ((M.incl _).map t) (𝟙 V) ≫ i₁ = i ≫ (M.incl _).map t') {W : C}
    {N : 𝒯 (single twoLabels)} (hN : IsGysinValue F M W N) :
    Function.Surjective fun g : J₁ ⟶ N => t' ≫ g := fun f => by
  let 𝒵 : ObjectProperty (P.Fiber (single twoLabels)) := fun x => ∃ (W : C)
    (N : 𝒯 (single twoLabels)) (i : x.1 ≅ (M.incl _).obj N),
      P.IsHomLift (𝟙 (single twoLabels)) i.hom ∧ IsGysinValue F M W N
  let ι (A : 𝒯 (single twoLabels)) : P.Fiber (single twoLabels) := ⟨(M.incl _).obj A, M.obj_incl A⟩
  let ι' {A B : 𝒯 (single twoLabels)} (f : A ⟶ B) : ι A ⟶ ι B := ⟨(M.incl _).map f, M.isHomLift f⟩
  obtain ⟨g, hg⟩ := MainEquivalence.surjective_comp_attach hF (𝒵 := 𝒵) (τ := ι' t) (τ' := ι' t')
    (fun {x y V j i} hi ⟨W, N, i₀, hi₀, hN⟩ => by
      obtain ⟨L, m, hm⟩ := exists_attach M rfl N V j
      obtain ⟨e, he⟩ := exists_iso_attach M hi₀ hi hm
      exact ⟨W ⊗ V, L, e, he, hN.attach hs hm⟩)
    (fun x ⟨W, N, i₀, hi₀, hN⟩ f => by
      obtain ⟨φ, hφ, -⟩ :=
        M.existsUnique_map (f.1 ≫ i₀.hom) (isHomLift_comp f.2 hi₀ (Category.id_comp _).symm)
      obtain ⟨g, rfl⟩ := ht W N hN φ
      refine ⟨⟨(M.incl _).map g ≫ i₀.inv,
        isHomLift_comp (M.isHomLift g) inferInstance (Category.id_comp _).symm⟩, Subtype.ext ?_⟩
      change (M.incl _).map t ≫ (M.incl _).map g ≫ i₀.inv = f.1
      rw [← Functor.map_comp_assoc, hφ, Category.assoc, i₀.hom_inv_id, Category.comp_id])
    hi hi₁ e (ι N) ⟨W, N, (M.incl _).mapIso (Iso.refl N), M.isHomLift _, hN⟩ (ι' f)
  obtain ⟨g', hg', -⟩ := M.existsUnique_map g.1 g.2
  refine ⟨g', (M.existsUnique_map _ (M.isHomLift f)).unique ?_ rfl⟩
  exact ((M.incl _).map_comp _ _).trans ((congrArg _ hg').trans (congrArg Subtype.val hg))

end SatakeTheory.MainEquivalence
