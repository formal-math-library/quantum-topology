import Canon.Bridge.Proofs.DerivedGeometry.IndProper.ProjectiveLineAdjointable
import Canon.Lemmas.LanglandsStatement.Proofs.TuplesAdjointable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.SchemeCover
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ExteriorWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ShiftAgreement
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.SquareClasses
import Canon.Lemmas.SatakeTheory.Tori.Mates.MonoidalWords
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Crystals keep couniversal arrows to pullbacks

Let the modules of a family be sheaves on a product of a prestack `W` with the tuples of points of a
curve, on which crystals on the tuples act by exterior products.  Let the value of the unit colour
be the pullback of a compact sheaf on `W`.  Then the words of crystals keep the couniversal arrows
from values of colours to all pullbacks of sheaves on `W`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.KeepsCouniversal.of_word_iso`: isomorphic words.
* `SatakeTheory.nonempty_wordAction_wordValues_iso`: the action on values of words.
* `SatakeTheory.CoarseFunctor.keepsCouniversal_of_exteriorProducts`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement
  LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick SegalAction
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory

section

open Functor Category

variable {𝒟 𝒜 𝒳 𝒩 𝒢 𝒢' : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩]
  [Category* 𝒢] [Category* 𝒢'] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟}
  {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {F : LinearHom q r r'} {hr : IsTensored q r o T}
  {hr' : IsTensored q r' o T} {t : 𝒢 ⥤ (r ⋙ q).Fiber o} {W W' : Word q o T}
  {n : (r' ⋙ q).Fiber o}

/-- Keeping couniversal arrows depends on the isomorphism classes of the word and of the test
objects. -/
theorem KeepsCouniversal.of_word_iso (h : KeepsCouniversal F hr hr' t W n) (i : W ≅ W')
    {t' : 𝒢' ⥤ (r ⋙ q).Fiber o} (ht : ∀ G, ∃ G', Nonempty (t'.obj G ≅ t.obj G')) :
    KeepsCouniversal F hr hr' t' W' n := by
  intro U e he G
  obtain ⟨G', ⟨g⟩⟩ := ht G
  have key := ((((wordValues hr' (𝟭 _) n).mapIso i).homToEquiv.bijective.comp
    (h he G')).comp ((wordValues hr (𝟭 _) U).mapIso i).symm.homToEquiv.bijective).comp
      g.homFromEquiv.bijective
  refine (Function.Bijective.of_comp_iff' (F.fibreFunctor.mapIso g).homFromEquiv.bijective _).1
    ((congrArg Function.Bijective (funext fun d => ?_)).mp key)
  have h₁ := map_word_comp_actHom F hr hr' i.hom e
  dsimp at h₁ ⊢
  have h₂ : valueMap hr i.inv (𝟙 U) ≫ valueMap hr i.hom (𝟙 U) = 𝟙 _ :=
    ((wordValues hr (𝟭 _) U).mapIso i).inv_hom_id
  rw [assoc, ← h₁, ← Functor.map_comp_assoc, assoc, h₂, comp_id, Iso.homFromEquiv_apply,
    Iso.homFromEquiv_apply, Functor.map_comp, assoc, Functor.mapIso_inv]

end

section

open Functor

variable {𝒟 𝒜 𝒳 𝒢 M : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒢] [Category* M]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} {hr : IsTensored q r o T}
  [MonoidalCategory 𝒢] [MonoidalCategory M] [BraidedCategory M] {w : 𝒢 ⥤ Word q o T} {κ : 𝒢 ⥤ M}
  [κ.Monoidal] {Φ : (r ⋙ q).Fiber o ⥤ M} [Φ.Full] [Φ.Faithful]
  (β : wordAction hr w (𝟭 _) ⋙ Φ ≅ CategoryTheory.Prod.swap _ _ ⋙ Φ.prod κ ⋙ tensor M)
  {x : (r ⋙ q).Fiber o}

include β

/-- Words that act by tensor products act so on their values on the unit. -/
theorem nonempty_wordAction_wordValues_iso (u : Φ.obj x ≅ 𝟙_ M) :
    Nonempty (wordAction hr w (wordValues hr w x) ≅ tensor 𝒢 ⋙ wordValues hr w x) := by
  obtain ⟨i⟩ := nonempty_wordValues_iso β u
  let j : wordAction hr w (wordValues hr w x) ⋙ Φ ≅ (tensor 𝒢 ⋙ wordValues hr w x) ⋙ Φ :=
    isoWhiskerLeft ((𝟭 𝒢).prod (wordValues hr w x)) β ≪≫
      NatIso.ofComponents (fun G => (i.app G.2 ⊗ᵢ Iso.refl _) ≪≫ β_ _ _ ≪≫
        Functor.Monoidal.μIso κ G.1 G.2 ≪≫ (i.app (G.1 ⊗ G.2)).symm) (fun {G G'} t => by
          have h₁ := i.hom.naturality t.2
          have h₂ := i.inv.naturality (t.1 ⊗ₘ t.2)
          dsimp at h₁ h₂ ⊢
          have h₃ : (Φ.map (valueMap hr (w.map t.2) (𝟙 x)) ⊗ₘ κ.map t.1) ≫
              (i.hom.app G'.2 ⊗ₘ 𝟙 _) = (i.hom.app G.2 ⊗ₘ 𝟙 _) ≫ (κ.map t.2 ⊗ₘ κ.map t.1) := by
            rw [tensorHom_comp_tensorHom, h₁, tensorHom_comp_tensorHom, Category.comp_id,
              Category.id_comp]
          have h₄ := Functor.LaxMonoidal.μ_natural κ t.1 t.2
          simp only [tensorIso_hom, Iso.app_hom, Iso.refl_hom, Category.assoc,
            Functor.Monoidal.μIso_hom, ← h₂]
          rw [reassoc_of% h₃, BraidedCategory.braiding_naturality_assoc, reassoc_of% h₄])
  exact ⟨fullyFaithfulCancelRight Φ j⟩

end

end SatakeTheory

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours

section

open Functor Category

variable {C C' D E : Type*} [Category* C] [Category* C'] [Category* D] [Category* E]

/-- The counit of an adjunction, read in larger categories, is couniversal. -/
theorem bijective_map_comp_counit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {I : D ⥤ E} [I.Full]
    [I.Faithful] {U : C ⥤ C'} [U.IsEquivalence] {G : C' ⥤ E} (i : L ⋙ I ≅ U ⋙ G) (B : D) (V : C') :
    Function.Bijective fun φ : V ⟶ U.obj (R.obj B) =>
      G.map φ ≫ i.inv.app (R.obj B) ≫ I.map (adj.counit.app B) := by
  let g : U.obj (U.objPreimage V) ≅ V := U.objObjPreimageIso V
  let f := (FullyFaithful.ofFullyFaithful U).homEquiv (X := U.objPreimage V) (Y := R.obj B)
  have key := ((((FullyFaithful.ofFullyFaithful I).homEquiv.bijective.comp
    (adj.homEquiv _ B).symm.bijective).comp f.symm.bijective).comp g.symm.homFromEquiv.bijective)
  refine (Function.Bijective.of_comp_iff' (G.mapIso g.symm ≪≫ (i.app _).symm).homFromEquiv.bijective
    _).1 ((congrArg Function.Bijective (funext fun φ => ?_)).mp key)
  obtain ⟨ψ, hψ⟩ := f.surjective (g.hom ≫ φ)
  have hψ' : U.map ψ = g.hom ≫ φ := hψ
  have h₁ : i.hom.app _ ≫ G.map (U.map ψ) = I.map (L.map ψ) ≫ i.hom.app _ :=
    (i.hom.naturality ψ).symm
  have h₂ : (g.symm.homFromEquiv φ) = f ψ := hψ.symm
  simp only [Function.comp_apply, h₂, Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  change I.map (L.map ψ ≫ adj.counit.app B) = (i.hom.app _ ≫ G.map g.hom) ≫ G.map φ ≫ _
  rw [assoc, ← G.map_comp_assoc, ← hψ', reassoc_of% h₁, I.map_comp, Iso.hom_inv_id_app_assoc]

end

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [IsProper X.hom] {ι : Type u} [Finite ι] [Nonempty ι] {W Z : Prestack k}
  {w : Z ⟶ W} {p : Z ⟶ tuplesDeRham X ι}
  -- words of crystals, which act on colours and on modules
  {𝒟 𝒜 𝒳 𝒩 : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩]
  {a : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {R : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}
  (F : LinearHom a r r') (hr : IsTensored a r o R) (hr' : IsTensored a r' o R)
  {u₀ : hoFunctor.obj (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⥤ Word a o R} {x : (r ⋙ a).Fiber o}

/-- **Words of crystals that act by exterior products keep couniversal arrows** to pullbacks. -/
theorem keepsCouniversal_of_exteriorProducts (hZ : IsIso (prod.lift w p))
    -- the colours
    {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    {κ : ColoursQCoh hm (tuplesDeRham X ι) ⥤ D} [κ.Monoidal] [κ.Full] [κ.Faithful]
    (hκ : ∀ {V V' : D} {e : V ⟶ V'}, IsColocal κ e → ∀ N, IsColocal κ (e ▷ κ.obj N))
    {Φ : (r ⋙ a).Fiber o ⥤ D} [Φ.IsEquivalence] (e₀ : Φ.obj x ≅ 𝟙_ D)
    (β : wordAction hr u₀ (𝟭 _) ⋙ Φ ≅
      CategoryTheory.Prod.swap _ _ ⋙ Φ.prod (hoToColours hm (tuplesDeRham X ι) ⋙ κ) ⋙ tensor D)
    -- the modules
    {A N : SSet.{u + 1}} {ιA : A ⟶ (QCoh W : SSet.{u + 1})} {ιN : N ⟶ (QCoh Z : SSet.{u + 1})}
    [(hoFunctor.map ιA).toFunctor.Full] [(hoFunctor.map ιA).toFunctor.Faithful]
    [(hoFunctor.map ιN).toFunctor.Full] [(hoFunctor.map ιN).toFunctor.Faithful]
    {J : A ⟶ N} (hJ : J ≫ ιN = ιA ≫ underlyingPullback w)
    {M : hoFunctor.obj N ⥤ (r' ⋙ a).Fiber o} [M.IsEquivalence]
    {m : (QCoh Z : SSet.{u + 1}) ⊗ (QCoh Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (hm' : (qcohMonoidal hm Z).IsTensorProduct m)
    {b : (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) ⊗ A ⟶ N}
    (hb : b ≫ ιN = lift (fst _ _ ≫ underlyingPullback p) (snd _ _ ≫ J ≫ ιN) ≫ m)
    (γ : hoPair _ _ ⋙ (hoFunctor.map b).toFunctor ⋙ M ≅
      wordAction hr' u₀ ((hoFunctor.map J).toFunctor ⋙ M))
    -- the compact object
    {y : hoFunctor.obj A} (hy : factorsFiniteSums.{u} (ColoursQCoh hm W)
      ((hoToColours hm W).obj ((hoFunctor.map ιA).toFunctor.obj y)))
    (j : F.fibreFunctor.obj x ≅ M.obj ((hoFunctor.map J).toFunctor.obj y))
    {Ψ : hoFunctor.obj (QCoh (point k) : SSet.{u + 1}) ⥤ hoFunctor.obj A} [Ψ.IsLeftAdjoint]
    (hΨ : Ψ ⋙ (hoFunctor.map ιA).toFunctor ⋙ hoToColours hm W ≅
      hoToColours hm (point k) ⋙ pullbackColourMap hm (toPoint W) ⋙
        tensorRight ((hoToColours hm W).obj ((hoFunctor.map ιA).toFunctor.obj y)))
    (V : hoFunctor.obj (QCoh (tuplesDeRham X ι) : SSet.{u + 1})) (B : hoFunctor.obj A) :
    KeepsCouniversal F hr hr' (wordValues hr u₀ x) (u₀.obj V)
      (M.obj ((hoFunctor.map J).toFunctor.obj B)) := by
  have hU (Y : Prestack k) : (hoToColours hm Y).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hm Y)
  let U := hoToColours hm (tuplesDeRham X ι)
  let v : ColoursQCoh hm (tuplesDeRham X ι) ⥤ Word a o R := U.inv ⋙ u₀
  -- the colours
  obtain ⟨β₁⟩ := nonempty_comp_wordAction_iso β U.inv
  let β₂ : wordAction hr v (𝟭 _) ⋙ Φ ≅ CategoryTheory.Prod.swap _ _ ⋙ Φ.prod κ ⋙ tensor D :=
    β₁ ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (NatIso.prod (Iso.refl Φ)
      (Functor.isoWhiskerRight U.asEquivalence.counitIso κ)) (tensor D))
  obtain ⟨_, _⟩ := fullyFaithful_wordValues β₂ e₀ (.ofFullyFaithful κ)
  obtain ⟨α⟩ := nonempty_wordAction_wordValues_iso β₂ e₀
  -- the modules
  let I := (hoFunctor.map ιA).toFunctor ⋙ hoToColours hm W
  let J' := (hoFunctor.map J).toFunctor ⋙ M
  let Ψ' := M.inv ⋙ (hoFunctor.map ιN).toFunctor ⋙ hoToColours hm Z
  let eM : M ⋙ Ψ' ≅ (hoFunctor.map ιN).toFunctor ⋙ hoToColours hm Z :=
    Functor.isoWhiskerRight M.asEquivalence.unitIso.symm
      ((hoFunctor.map ιN).toFunctor ⋙ hoToColours hm Z)
  let δ : (hoFunctor.map (J ≫ ιN)).toFunctor ⋙ hoToColours hm Z ≅ I ⋙ pullbackColourMap hm w :=
    eqToIso (by rw [hJ, hoFunctor.map_comp]; rfl) ≪≫
      Functor.isoWhiskerLeft (hoFunctor.map ιA).toFunctor (Tori.hoToColoursSquare hm w)
  let γ' : J' ⋙ Ψ' ≅ I ⋙ pullbackColourMap hm w :=
    Functor.isoWhiskerLeft (hoFunctor.map J).toFunctor eM ≪≫
      eqToIso (by rw [hoFunctor.map_comp]; rfl) ≪≫ δ
  obtain ⟨t⟩ := nonempty_hoPair_tensor_iso hm' (underlyingPullback p) (J ≫ ιN)
  have hb' : (hoFunctor.map b).toFunctor ⋙ (hoFunctor.map ιN).toFunctor =
      Truncated.mapHomotopyCategory ((truncation 2).map
        (lift (fst _ _ ≫ underlyingPullback p) (snd _ _ ≫ J ≫ ιN) ≫ m)) := by
    rw [← hb]
    exact (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp b ιN)).symm
  let π : U.inv ⋙ hoPullback p ⋙ hoToColours hm Z ≅ pullbackColourMap hm p :=
    Functor.isoWhiskerLeft U.inv (Tori.hoToColoursSquare hm p) ≪≫
      Functor.isoWhiskerRight U.asEquivalence.counitIso (pullbackColourMap hm p)
  let β' : wordAction hr' v J' ⋙ Ψ' ≅
      (pullbackColourMap hm p).prod (I ⋙ pullbackColourMap hm w) ⋙ tensor _ :=
    Functor.isoWhiskerLeft (U.inv.prod (𝟭 (hoFunctor.obj A))) (Functor.isoWhiskerRight γ.symm Ψ' ≪≫
      Functor.isoWhiskerLeft (hoPair _ _ ⋙ (hoFunctor.map b).toFunctor) eM ≪≫
      Functor.isoWhiskerLeft (hoPair _ _) (Functor.isoWhiskerRight (eqToIso hb')
        (hoToColours hm Z)) ≪≫ t.symm) ≪≫
      Functor.isoWhiskerRight (NatIso.prod π δ) (tensor _)
  -- the coefficient
  let adj := Adjunction.ofIsLeftAdjoint Ψ
  let G := pullbackColourMap hm (toPoint W) ⋙ tensorRight (I.obj y)
  let hΨ' : Ψ ⋙ I ≅ hoToColours hm (point k) ⋙ G := hΨ
  have hcol (N) {V V' : (r ⋙ a).Fiber o} {g : V ⟶ V'} (hg : IsColocal (wordValues hr v x) g) :
      IsColocal (wordValues hr v x) (valueMap hr (𝟙 (v.obj N)) g) :=
    (isColocal_wordValues_iff β₂ e₀).2 ((isColocal_map_valueMap_iff β₂).2
      (hκ ((isColocal_wordValues_iff β₂ e₀).1 hg) N))
  have hI (c : ColoursQCoh hm (point k)) : ∃ y' : hoFunctor.obj A,
      Nonempty (I.obj y' ≅ G.obj c) := by
    let i := hΨ'.app ((hoToColours hm (point k)).objPreimage c)
    let i' := G.mapIso ((hoToColours hm (point k)).objObjPreimageIso c)
    exact ⟨_, ⟨i ≪≫ i'⟩⟩
  have hθ := bijective_map_comp_counit adj hΨ' B
  obtain ⟨Y, q, hq⟩ := exists_isPerfectCover_tuplesDeRham X ι
  have key := keepsCouniversal_of_exterior F hr hr' v hq
    (isUniversallyLeftAdjointable_toPoint_tuplesDeRham X isUniversallyLeftAdjointable_projectiveLine
      ι) hZ (fun _ => isIso_of_agrees_on_shifts X ι) hcol α β' γ' hy j hI hθ (U.obj V)
  exact key.of_word_iso (u₀.mapIso (U.asEquivalence.unitIso.symm.app V)) fun G =>
    ⟨U.obj G, ⟨(wordValues hr u₀ x).mapIso (U.asEquivalence.unitIso.app G)⟩⟩

end SatakeTheory.CoarseFunctor
