/-
Every functor over the representations comes from a functor of braided G-crossed categories.
-/
import Canon.Lemmas.TensorCat.Gauging.Correspondence.ConjugateHom
import Canon.Lemmas.TensorCat.Gauging.Correspondence.ModuleMapHom
import Canon.Lemmas.TensorCat.Gauging.FreeNaturalMap
import Canon.Lemmas.TensorCat.Gauging.Recovery.InducedFreePoint
import Canon.Lemmas.TensorCat.Gauging.FreeNaturalMonoidal
import Canon.TensorCat.Gauging.EquivariantFunctor
import Canon.Lemmas.TensorCat.Gauging.DeEquivFusion

/-!
# Essential surjectivity on 1-morphisms

A braided tensor functor between the equivariantizations of braided `G`-crossed fusion categories
that respects the embedded representations is, compatibly with these, the equivariantization of
a functor of braided `G`-crossed categories: through the recovery of each category from its
equivariantization it is pushing modules forward.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace TensorCat

namespace Equivariant

variable {G : Type w} [Group G] {C : Type*} [Category C] [MonoidalCategory C]
  {M : Type*} [Category M] [MonoidalCategory M] {C' : Type*} [Category C'] [MonoidalCategory C']
  {M' : Type*} [Category M'] [MonoidalCategory M']
  {a : GroupAction G C} {b : GroupAction G M} {a' : GroupAction G C'} {b' : GroupAction G M'}
  {Φ : C ⥤ M} {eΦ : ∀ g : G, a.F g ⋙ Φ ≅ Φ ⋙ b.F g}
  {K : M ⥤ M'} {eK : ∀ g : G, b.F g ⋙ K ≅ K ⋙ b'.F g}
  {E : C' ≌ M'} {eE : ∀ g : G, a'.F g ⋙ E.functor ≅ E.functor ⋙ b'.F g}
  (hΦ : CompatibleWithγ Φ eΦ) (hK : CompatibleWithγ K eK) (hE : CompatibleWithγ E.functor eE)
  {W : Equivariant a ⥤ Equivariant b} {W' : Equivariant a' ⥤ Equivariant b'}
  {H : Equivariant a ⥤ Equivariant a'}
  (i : mapFunctor hΦ ≅ W) (i' : mapFunctor hE ≅ W') (j : H ⋙ W' ≅ W ⋙ mapFunctor hK)
  [Φ.Monoidal] [K.Monoidal] [E.functor.Monoidal] [E.inverse.Monoidal] [E.IsMonoidal]

/-- The isomorphism with `H` of the equivariantization of a conjugate carries a point to a point,
when it does so in the middle categories. -/
theorem conjugateIso_point {X : Equivariant a} {Y : Equivariant a'} (t : H.obj X ⟶ Y)
    (v : 𝟙_ C ⟶ X.obj) (v' : 𝟙_ C' ⟶ Y.obj)
    (h : ε K ≫ K.map (ε Φ ≫ Φ.map v ≫ (i.hom.app X).1) ≫ (j.inv.app X).1 ≫ (W'.map t).1 =
      ε E.functor ≫ E.functor.map v' ≫ (i'.hom.app Y).1) :
    ε ((Φ ⋙ K) ⋙ E.inverse) ≫ ((Φ ⋙ K) ⋙ E.inverse).map v ≫
      ((conjugateIso hΦ hK hE i i' j).hom.app X ≫ t).1 = v' := by
  have hn : E.functor.map t.1 ≫ (i'.hom.app Y).1 = (i'.hom.app (H.obj X)).1 ≫ (W'.map t).1 :=
    congrArg Subtype.val (i'.hom.naturality t)
  have hi : (i'.inv.app (H.obj X)).1 ≫ (i'.hom.app (H.obj X)).1 = 𝟙 _ :=
    congrArg Subtype.val (i'.inv_hom_id_app (H.obj X))
  have key : ∀ {A B B₁ B₂ Z : M'} {p : A ⟶ B} {l : B ⟶ B₁} {k : B₁ ⟶ B} {g : B ⟶ Z}
      {f : B₁ ⟶ B₂} {q : B₂ ⟶ Z} {q' : Z ⟶ B₂} {r : A ⟶ B₂},
      q ≫ q' = 𝟙 B₂ → f ≫ q = k ≫ g → l ≫ k = 𝟙 B → p ≫ g = r ≫ q → p ≫ l ≫ f = r :=
    fun {A B B₁ B₂ Z p l k g f q q' r} hq hf hl hp => by
      have e : (p ≫ l ≫ f) ≫ q = r ≫ q := by
        rw [Category.assoc, Category.assoc, hf, reassoc_of% hl, hp]
      simpa [hq] using congrArg (· ≫ q') e
  have hc : ε K ≫ K.map (ε Φ ≫ Φ.map v ≫ (i.hom.app X).1) ≫ (j.inv.app X).1 ≫
      (i'.inv.app (H.obj X)).1 ≫ E.functor.map t.1 = ε E.functor ≫ E.functor.map v' := by
    refine (congrArg (ε K ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans
        (key (congrArg Subtype.val (i'.hom_inv_id_app Y) :) hn hi ?_))
    exact ((Category.assoc _ _ _).trans (congrArg (ε K ≫ ·) (Category.assoc _ _ _))).trans
      (h.trans (Category.assoc _ _ _).symm)
  have hu := NatTrans.IsMonoidal.unit (τ := E.unit)
  rw [Functor.LaxMonoidal.id_ε, Category.id_comp, Functor.LaxMonoidal.comp_ε] at hu
  have hd : E.inverse.map (E.functor.map t.1) ≫ E.unitInv.app Y.obj =
      E.unitInv.app (H.obj X).obj ≫ t.1 := E.unitInv.naturality t.1
  have e : ((conjugateIso hΦ hK hE i i' j).hom.app X).1 =
      E.inverse.map (K.map (i.hom.app X).1 ≫ (j.inv.app X).1 ≫ (i'.inv.app (H.obj X)).1) ≫
        E.unitInv.app (H.obj X).obj := by
    change 𝟙 _ ≫ E.inverse.map (𝟙 _ ≫ K.map (i.hom.app X).1 ≫ (j.inv.app X).1 ≫
      (i'.inv.app (H.obj X)).1) ≫ 𝟙 _ ≫ (𝟙 _ ≫ E.unitInv.app (H.obj X).obj ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp only [Category.id_comp]
    exact congrArg (_ ≫ ·) ((Category.comp_id _).trans (Category.comp_id _))
  have plain : ∀ {P Q R : M'} {S T : C'} (e₀ : 𝟙_ C' ⟶ E.inverse.obj (𝟙_ M')) (p : 𝟙_ M' ⟶ P)
      (q : P ⟶ Q) (f : Q ⟶ R) (u : E.inverse.obj Q ⟶ S) (s : S ⟶ T) (u' : E.inverse.obj R ⟶ T),
      E.inverse.map f ≫ u' = u ≫ s →
        e₀ ≫ E.inverse.map p ≫ (E.inverse.map q ≫ u) ≫ s =
          e₀ ≫ E.inverse.map (p ≫ q ≫ f) ≫ u' := by
    intro P Q R S T e₀ p q f u s u' hs
    simp [hs]
  have plain' : ∀ {P Q R : M} {S T U V : M'} (e₀ : S ⟶ K.obj P) (p : P ⟶ Q) (x : Q ⟶ R)
      (q : K.obj R ⟶ T) (r : T ⟶ U) (f : U ⟶ V),
      (e₀ ≫ K.map p) ≫ (K.map x ≫ q ≫ r) ≫ f = e₀ ≫ K.map (p ≫ x) ≫ q ≫ r ≫ f := by
    intro P Q R S T U V e₀ p x q r f
    simp
  calc
    _ = ε E.inverse ≫ E.inverse.map (ε K ≫ K.map (ε Φ ≫ Φ.map v)) ≫
        ((conjugateIso hΦ hK hE i i' j).hom.app X).1 ≫ t.1 := by
      simp only [Functor.LaxMonoidal.comp_ε, Functor.comp_map, Equivariant.comp_val,
        Functor.map_comp, Category.assoc]
      rfl
    _ = ε E.inverse ≫ E.inverse.map (ε K ≫ K.map (ε Φ ≫ Φ.map v)) ≫
        (E.inverse.map (K.map (i.hom.app X).1 ≫ (j.inv.app X).1 ≫
          (i'.inv.app (H.obj X)).1) ≫ E.unitInv.app (H.obj X).obj) ≫ t.1 :=
      congrArg (fun q => ε E.inverse ≫ _ ≫ q ≫ t.1) e
    _ = ε E.inverse ≫ E.inverse.map (ε E.functor ≫ E.functor.map v') ≫ E.unitInv.app Y.obj := by
      refine (plain _ _ _ (E.functor.map t.1) _ _ _ hd).trans
        (congrArg (fun q => ε E.inverse ≫ E.inverse.map q ≫ _) (Eq.trans ?_ hc))
      exact (plain' _ _ _ _ _ _).trans
        (congrArg (fun q => ε K ≫ K.map q ≫ _) (Category.assoc _ _ _))
    _ = v' := by
      rw [Functor.map_comp, Category.assoc, ← reassoc_of% hu]
      erw [E.unitInv.naturality v']
      simp

end Equivariant

namespace Gauging

/-- A monoidal isomorphism of functors from one category carries the image of a point of a
tensor product to its image. -/
theorem image_point_transport {R : Type*} [Category R] [MonoidalCategory R] {D : Type*}
    [Category D] [MonoidalCategory D] {D' : Type*} [Category D'] [MonoidalCategory D']
    {ι : R ⥤ D} [ι.Monoidal] {ι' : R ⥤ D'} [ι'.Monoidal] {H : D ⥤ D'} [H.Monoidal]
    (θ : ι ⋙ H ≅ ι') [NatTrans.IsMonoidal θ.hom] {A V : R} (c : 𝟙_ R ⟶ A ⊗ V) :
    ε H ≫ H.map (ε ι ≫ ι.map c ≫ δ ι A V) ≫ δ H (ι.obj A) (ι.obj V) ≫
        θ.hom.app A ▷ H.obj (ι.obj V) ≫ ι'.obj A ◁ θ.hom.app V =
      ε ι' ≫ ι'.map c ≫ δ ι' A V := by
  have hn := θ.hom.naturality c
  have hu := NatTrans.IsMonoidal.unit (τ := θ.hom)
  have ht : δ (ι ⋙ H) A V ≫ (θ.hom.app A ⊗ₘ θ.hom.app V) = θ.hom.app (A ⊗ V) ≫ δ ι' A V := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ (ι ⋙ H) A V), Functor.Monoidal.μ_δ_assoc,
      NatTrans.IsMonoidal.tensor_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_ε,
    Functor.OplaxMonoidal.comp_δ, Category.assoc] at hn hu ht
  rw [← MonoidalCategory.tensorHom_def]
  simp only [Functor.map_comp, Category.assoc]
  rw [ht, reassoc_of% hn, reassoc_of% hu]

attribute [local instance] CentralFunctor.tensorCategory CentralFunctor.tensorProjection

/-- A point carried through a functor, after a unit comparison. -/
theorem point_comp_map {D : Type*} [Category D] [MonoidalCategory D] {D' : Type*} [Category D']
    [MonoidalCategory D'] {H : D ⥤ D'} [H.Monoidal] {P Q : D} {U' Z Z' Z'' : D'} {u' : 𝟙_ D' ⟶ U'}
    {e : U' ⟶ H.obj P} {u : 𝟙_ D ⟶ P} (he : u' ≫ e = ε H ≫ H.map u) {z : P ⟶ Q} {w : 𝟙_ D ⟶ Q}
    (hz : u ≫ z = w) {j : H.obj Q ⟶ Z} {t : Z ⟶ Z'} {a : H.obj Q ⟶ Z''} {b : Z'' ⟶ Z}
    (hj : j = a ≫ b) :
    u' ≫ e ≫ H.map z ≫ j ≫ t = ε H ≫ H.map w ≫ a ≫ b ≫ t := by
  rw [reassoc_of% he, ← hz, Functor.map_comp, hj]
  simp

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {G : Type w} [Group G] [Finite G]

/-- A braided tensor functor over the representations between equivariantizations is the
equivariantization of a functor of braided `G`-crossed categories. -/
theorem exists_hom_iso_equivariantFunctor {X X' : BraidedGCrossedFusion.{w, w, w, u} k G}
    [BraidedCategory (Equivariant X.crossed.action)]
    [BraidedCategory (Equivariant X'.crossed.action)]
    (hb : X.crossed.IsEquivariantBraiding ‹_›) (hb' : X'.crossed.IsEquivariantBraiding ‹_›)
    {ι : Rep.FinDim k G ⥤ Equivariant X.crossed.action} [ι.Braided] [ι.Full]
    (hι : IsTensorFunctor k ι)
    {ι' : Rep.FinDim k G ⥤ Equivariant X'.crossed.action} [ι'.Braided] [ι'.Full]
    (hι' : IsTensorFunctor k ι')
    {vec : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ X.carrier ⟶ (ι.obj V).obj)}
    (hv : Equivariant.IsRepEmbeddingVia ι vec)
    {vec' : ∀ V : Rep.FinDim k G, V.obj.V →ₗ[k] (𝟙_ X'.carrier ⟶ (ι'.obj V).obj)}
    (hv' : Equivariant.IsRepEmbeddingVia ι' vec')
    (H : Equivariant X.crossed.action ⥤ Equivariant X'.crossed.action) [H.Braided]
    (hH : IsTensorFunctor k H) (θ : ι ⋙ H ≅ ι') [NatTrans.IsMonoidal θ.hom] :
    ∃ (F : X ⟶ X') (α : F.equivariantFunctor ≅ H), NatTrans.IsMonoidal α.hom ∧
      ∀ V x, ε F.functor ≫ F.functor.map (vec V x) ≫
        (α.hom.app (ι.obj V) ≫ θ.hom.app V).1 = vec' V x := by
  classical
  let := Fintype.ofFinite G
  have hD := Equivariant.isFusion k X.crossed.action
  have hD' := Equivariant.isFusion k X'.crossed.action
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Equivariant X.crossed.action)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Equivariant X'.crossed.action)
  have : MonoidalLinear k (Equivariant X.crossed.action) := IsMultitensor.monoidalLinear
  have : MonoidalLinear k (Equivariant X'.crossed.action) := IsMultitensor.monoidalLinear
  have hI : IsIdempotentComplete (Equivariant X.crossed.action) := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := Equivariant X.crossed.action)
    exact Idempotents.isIdempotentComplete_of_abelian _
  have hI' : IsIdempotentComplete (Equivariant X'.crossed.action) := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := Equivariant X'.crossed.action)
    exact Idempotents.isIdempotentComplete_of_abelian _
  -- the two de-equivariantizations
  obtain ⟨S₁, hS₁⟩ := exists_isModuleCrossed_ofBraided ι hι
  obtain ⟨S₁', hS₁'⟩ := exists_isModuleCrossed_ofBraided ι' hι'
  have hMf := isFusion_deEquiv ι hι
  have hMf' := isFusion_deEquiv ι' hι'
  obtain ⟨grading, action, braiding, map_add, map_smul, map_component, nl, nr, hf, hr, ba⟩ := S₁
  have hact := hS₁.action_eq
  dsimp only at hact
  subst hact
  obtain ⟨grading', action', braiding', map_add', map_smul', map_component', nl', nr', hf', hr',
    ba'⟩ := S₁'
  have hact' := hS₁'.action_eq
  dsimp only at hact'
  subst hact'
  let S₂ : BraidedGCrossed k G
      (Mod (Equivariant X.crossed.action) (centralFunctorOfBraided ι).regularAlgebra.X) :=
    ⟨grading, (centralFunctorOfBraided ι).deEquivAction, braiding, map_add, map_smul,
      map_component, nl, nr, hf, hr, ba⟩
  let S₂' : BraidedGCrossed k G
      (Mod (Equivariant X'.crossed.action) (centralFunctorOfBraided ι').regularAlgebra.X) :=
    ⟨grading', (centralFunctorOfBraided ι').deEquivAction, braiding', map_add', map_smul',
      map_component', nl', nr', hf', hr', ba'⟩
  -- pushing modules forward
  let θ₀ : ((centralFunctorOfBraided ι).toFunctor ⋙
      Center.forget (Equivariant X.crossed.action)) ⋙ H ≅
      (centralFunctorOfBraided ι').toFunctor ⋙ Center.forget (Equivariant X'.crossed.action) :=
    NatIso.ofComponents (fun V => θ.app V) fun f => θ.hom.naturality f
  have hθ₀ : NatTrans.IsMonoidal θ₀.hom :=
    { unit := by
        have h := NatTrans.IsMonoidal.unit (τ := θ.hom)
        change (ε H ≫ H.map (𝟙 _ ≫ 𝟙 _ ≫ ε ι)) ≫ θ.hom.app _ = 𝟙 _ ≫ 𝟙 _ ≫ ε ι'
        rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
        exact h
      tensor := fun V W => by
        have h := NatTrans.IsMonoidal.tensor (τ := θ.hom) V W
        change (Functor.LaxMonoidal.μ H _ _ ≫ H.map (𝟙 _ ≫ 𝟙 _ ≫ Functor.LaxMonoidal.μ ι V W)) ≫
            θ.hom.app _ =
          (θ.hom.app V ⊗ₘ θ.hom.app W) ≫ 𝟙 _ ≫ 𝟙 _ ≫ Functor.LaxMonoidal.μ ι' V W
        rw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp]
        exact h }
  let P := AlgebraMap.ofIso θ₀
  let := deEquivMapMonoidal P
  have hbr : ∀ (g : G) (M : Mod (Equivariant X.crossed.action)
      (centralFunctorOfBraided ι).regularAlgebra.X) (hM : grading.component g M) N,
      proj (centralFunctorOfBraided ι) M N ≫ (braiding g M hM N).hom.hom =
        (β_ M.X N.X).hom ≫ tproj (centralFunctorOfBraided ι) g N M := fun g M hM N => by
    have h := hS₁.braiding_eq g M hM N
    simp only [eqToHom_refl, id_whiskerRight] at h
    exact (congrArg (fun t => proj (centralFunctorOfBraided ι) M N ≫ Mod.Hom.hom t)
      (Category.comp_id _).symm).trans h
  have hbr' : ∀ (g : G) (M : Mod (Equivariant X'.crossed.action)
      (centralFunctorOfBraided ι').regularAlgebra.X) (hM : grading'.component g M) N,
      proj (centralFunctorOfBraided ι') M N ≫ (braiding' g M hM N).hom.hom =
        (β_ M.X N.X).hom ≫ tproj (centralFunctorOfBraided ι') g N M := fun g M hM N => by
    have h := hS₁'.braiding_eq g M hM N
    simp only [eqToHom_refl, id_whiskerRight] at h
    exact (congrArg (fun t => proj (centralFunctorOfBraided ι') M N ≫ Mod.Hom.hom t)
      (Category.comp_id _).symm).trans h
  let K : BraidedGCrossed.Hom S₂ S₂' :=
    BraidedGCrossed.Hom.mk P.mapMod (isTensorFunctor_deEquivMap P hH)
      (fun g M hM => (hS₁'.component_iff g _).2
        (isTwisted_mapMod P g ((hS₁.component_iff g M).1 hM)))
      P.mapActionIso (isMonoidal_deEquivMapActionIso P)
      P.compatibleWithγ_mapTranslationIso
      (fun g M hM N => deEquivMap_braiding P g ((hS₁.component_iff g M).1 hM)
        (hbr g M hM N) (hbr' g _ _ (P.mapMod.obj N)))
  -- the two categories as induced modules
  have := IsLocallyFinite.hasFiniteBiproducts k X.carrier
  have := IsLocallyFinite.hasFiniteBiproducts k X'.carrier
  have hIC : IsIdempotentComplete X.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := X.carrier)
    exact Idempotents.isIdempotentComplete_of_abelian _
  have hIC' : IsIdempotentComplete X'.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := X'.carrier)
    exact Idempotents.isIdempotentComplete_of_abelian _
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := X.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := X'.carrier)
  have : MonoidalLinear k X.carrier := IsMultitensor.monoidalLinear
  have : MonoidalLinear k X'.carrier := IsMultitensor.monoidalLinear
  have := isCommMonObj_ofBraided ι
  have := isCommMonObj_ofBraided ι'
  let := (centralFunctorOfBraided ι).translationMonoidal
  let := (centralFunctorOfBraided ι').translationMonoidal
  obtain ⟨h, hs, -⟩ := (centralFunctorOfBraided ι).tensorCategory_spec
  obtain ⟨h', hs', -⟩ := (centralFunctorOfBraided ι').tensorCategory_spec
  have hβ := centralFunctorOfBraided_regularBraiding ι
  have hβ' := centralFunctorOfBraided_regularBraiding ι'
  obtain ⟨PC, hflip, M, hμ, hε, hm, hi, hstar⟩ := exists_indFreeEquivariantIso hb hv
  obtain ⟨PC', hflip', M', hμ', hε', hm', hi', hstar'⟩ := exists_indFreeEquivariantIso hb' hv'
  let := M.toMonoidal
  let := M'.toMonoidal
  have hIE : PC.indModuleFunctor.IsEquivalence := { }
  have hIE' : PC'.indModuleFunctor.IsEquivalence := { }
  let Φ : BraidedGCrossed.Hom X.crossed S₂ :=
    BraidedGCrossed.Hom.mk PC.indModuleFunctor
      (IsTensorFunctor.of_isEquivalence PC.indModuleFunctor)
      (fun g Z hZ => (hS₁.component_iff g _).2 ((isTwisted_regularRightAction_iff hβ _ _).2
        (RegularPoints.indModule_monodromy (P := PC) hb hZ)))
      PC.indTranslationIso hm (fun g g' Z => PC.indTranslationIso_comp g g' Z)
      (fun g Z hZ Y => PC.map_braiding hμ hb h hZ Y _ (hbr g _ _ (PC.indModule Y)))
  let E : BraidedGCrossed.Hom X'.crossed S₂' :=
    BraidedGCrossed.Hom.mk PC'.indModuleFunctor
      (IsTensorFunctor.of_isEquivalence PC'.indModuleFunctor)
      (fun g Z hZ => (hS₁'.component_iff g _).2 ((isTwisted_regularRightAction_iff hβ' _ _).2
        (RegularPoints.indModule_monodromy (P := PC') hb' hZ)))
      PC'.indTranslationIso hm' (fun g g' Z => PC'.indTranslationIso_comp g g' Z)
      (fun g Z hZ Y => PC'.map_braiding hμ' hb' h' hZ Y _ (hbr' g _ _ (PC'.indModule Y)))
  have : E.functor.IsEquivalence := hIE'
  let := freeEquivariantMonoidal (centralFunctorOfBraided ι) hβ
  let := freeEquivariantMonoidal (centralFunctorOfBraided ι') hβ'
  let := PC.indMapMonoidal hm
  let := PC'.indMapMonoidal hm'
  let i := PC.indFreeEquivariantIso
  let i' := PC'.indFreeEquivariantIso
  let j := P.freeEquivariantMapIso
  have : ∀ g, NatTrans.IsMonoidal (P.mapActionIso g).hom := isMonoidal_deEquivMapActionIso P
  have hj : NatTrans.IsMonoidal j.hom :=
    P.freeEquivariantMapIso_isMonoidal hβ hβ' (P.ε_mapMod hβ hβ' h h')
      (P.proj_μ_mapMod hβ hβ' h h')
  let α : (BraidedGCrossed.Hom.conjugate Φ K E).equivariantFunctor ≅ H :=
    Equivariant.conjugateIso (E := E.functor.asEquivalence) Φ.η_γ K.η_γ E.η_γ i i' j
  let : E.functor.asEquivalence.functor.Monoidal := E.monoidal
  let : E.functor.asEquivalence.inverse.Monoidal := E.functor.asEquivalence.inverseMonoidal
  have : E.functor.asEquivalence.IsMonoidal :=
    TensorCat.isMonoidal_inverseMonoidal E.functor.asEquivalence
  refine ⟨BraidedGCrossed.Hom.conjugate Φ K E, α, ?_, fun V x => ?_⟩
  · have : ∀ g, NatTrans.IsMonoidal (Φ.η g).hom := Φ.η_monoidal
    have : ∀ g, NatTrans.IsMonoidal (K.η g).hom := K.η_monoidal
    have : ∀ g, NatTrans.IsMonoidal (E.η g).hom := E.η_monoidal
    have : ∀ g, @NatTrans.IsMonoidal _ _ _ _ _ _
        (X'.crossed.action.F g ⋙ E.functor.asEquivalence.functor)
        (E.functor.asEquivalence.functor ⋙ S₂'.action.F g) (E.η g).hom _ _ := E.η_monoidal
    let : (Equivariant.mapFunctor (F := E.functor.asEquivalence.functor) (e := E.η)
        E.η_γ).Monoidal := Equivariant.mapFunctorMonoidal (F := E.functor.asEquivalence.functor)
          (e := E.η) E.η_γ
    have : @NatTrans.IsMonoidal _ _ _ _ _ _
        (Equivariant.mapFunctor (F := E.functor.asEquivalence.functor) (e := E.η) E.η_γ)
        (freeEquivariant (centralFunctorOfBraided ι')) i'.hom _ _ := hi'
    exact Equivariant.isMonoidal_conjugateIso (E := E.functor.asEquivalence) Φ.η_γ K.η_γ E.η_γ
      i i' j
  refine Equivariant.conjugateIso_point (E := E.functor.asEquivalence) Φ.η_γ K.η_γ E.η_γ i i' j
    (X := ι.obj V) (θ.hom.app V) (vec V x) (vec' V x) ?_
  refine RegularPoints.unit_hom_ext h' ?_
  -- the comparison of the regular algebras under the free modules
  have hji : (j.inv.app (ι.obj V)).1.hom =
      δ H (centralFunctorOfBraided ι).regularAlgebra.X (ι.obj V) ≫
        P.φ.inv ▷ H.obj (ι.obj V) := by
    have e1 : (P.freeMapIso.hom.app (ι.obj V)).hom ≫ (P.freeMapIso.inv.app (ι.obj V)).hom =
        𝟙 _ := congrArg Mod.Hom.hom (P.freeMapIso.hom_inv_id_app (ι.obj V))
    exact (cancel_epi (P.freeCompare (ι.obj V)).hom).1
      (e1.trans (P.freeCompare (ι.obj V)).hom_inv_id.symm)
  exact (point_comp_map (P.ε_mapMod hβ hβ' h h') (hstar V x) hji).trans
    ((image_point_transport θ (invariantPoint V x)).trans (hstar' V x).symm)

end Gauging

end TensorCat
