/-
A half-braided object reached by an adjunction with split counit comes from a lift.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentreBicategory
import Canon.Lemmas.TopologicalTheories.Fusion.SplittingUnique
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorBiequivalence

/-!
# Objects from monads

An object that receives an adjunction with split counit from the image of `a` under a
pseudofunctor is equivalent to an image, as soon as its monad is an image, separable monads split
in the source and idempotent 2-morphisms split in the target.  For the lift of a
central homomorphism: a half-braided object is equivalent to a lift as soon as it receives such an
adjunction from a lift, in the bicategory of half-braided objects.

## Main results

* `FarTopology.Fusion.CentralHomomorphism.exists_equivalence_of_splitCounit`, and
  `exists_equivalence_of_splitCounit_of_essImage` when only the monad is known to be a lift.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

/-- An object that receives an adjunction with split counit from an image is equivalent to an
image, when the monad of the adjunction is an image and 2-morphisms lift uniquely. -/
theorem exists_equivalence_of_splitCounit_of_essImage {N : Type u₁} [Bicategory.{w₁, v₁} N]
    {D : Type u} [Bicategory.{w, v} D] (F : N ⥤ᵖ D) {a : N} [(F.mapFunctor a a).Full]
    [(F.mapFunctor a a).Faithful] (hsplit : SeparableMonadsSplit N)
    (hD : ∀ c c' : D, IsIdempotentComplete (c ⟶ c')) {d : D}
    {l : F.obj a ⟶ d} {l' : d ⟶ F.obj a} (adj : Bicategory.Adjunction l l')
    {s : 𝟙 d ⟶ l' ≫ l} (hs : s ≫ adj.counit = 𝟙 (𝟙 d))
    (hmonad : (F.mapFunctor a a).essImage (l ≫ l')) :
    ∃ b : N, Nonempty (Bicategory.Equivalence (F.obj b) d) := by
  obtain ⟨p, ⟨e⟩⟩ := hmonad
  change F.map p ≅ l ≫ l' at e
  obtain ⟨h1, h2⟩ := adjunctionMul_section adj s
  let sec₀ := l ◁ ((λ_ l').inv ≫ s ▷ l' ≫ (α_ l' l l').hom) ≫ (α_ l l' (l ≫ l')).inv
  let mon₀ : MonObj (C := EndMonoidal (F.obj a)) (l ≫ l') :=
    { one := adj.unit
      mul := adjunctionMul adj
      one_mul := adjunctionMul_one' adj
      mul_one := adjunctionMul_one adj
      mul_assoc := adjunctionMul_assoc adj }
  let _ : MonObj (F.map p) := MonObj.ofIso (C := EndMonoidal (F.obj a)) e.symm
  have hμ : adjunctionMul adj ≫ e.inv =
      e.inv ▷ (l ≫ l') ≫ F.map p ◁ e.inv ≫ monadMul (F.map p) := by
    change _ = _ ≫ _ ≫ (MonoidalCategoryStruct.tensorHom (C := EndMonoidal (F.obj a)) e.hom e.hom ≫
      adjunctionMul adj ≫ e.inv)
    rw [show MonoidalCategoryStruct.tensorHom (C := EndMonoidal (F.obj a)) e.hom e.hom =
      e.hom ▷ F.map p ≫ (l ≫ l') ◁ e.hom from MonoidalCategory.tensorHom_def _ _]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, inv_hom_whiskerRight_assoc, whiskerLeft_inv_hom_assoc]
  have hsec : sec₀ ≫ adjunctionMul adj = 𝟙 (l ≫ l') := by
    calc _ = 𝟙 _ ⊗≫ l ◁ (s ≫ adj.counit) ▷ l' ⊗≫ 𝟙 _ := by
          simp only [sec₀, adjunctionMul]; bicategory
      _ = _ := by rw [hs]; bicategory
  obtain ⟨_, hp, hmul⟩ := Reduction.exists_monad_preimage F p
    (isSeparableMonad_of_iso e.symm (adjunctionMul adj) sec₀ hμ h2 h1 hsec)
  obtain ⟨b, m, m', S, hS⟩ := hsplit a p hp
  obtain ⟨t, ht⟩ := hS.exists_splitEpi
  have h₁ : SplitsThrough p (monadMul p) b :=
    ⟨m, m', S.adj, ⟨t, ht⟩, S.ψ, (Category.assoc _ _ _).trans (by simpa using S.mul_ψ)⟩
  have h₂ : SplitsThrough (F.map p) (mapMul F (monadMul p)) d := by
    refine SplitsThrough.of_iso (m := adjunctionMul adj) e.symm ?_
      ⟨l, l', adj, ⟨s, hs⟩, Iso.refl _, by simp⟩
    rw [hmul]
    exact hμ
  have := hD (F.obj b) d
  have := hD d (F.obj b)
  exact ⟨b, SplitsThrough.nonempty_equivalence_of_idempotentComplete (h₁.map F) h₂⟩

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M}
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- A half-braided object that receives, in the bicategory of half-braided objects, an adjunction
with split counit from a lift is equivalent to a lift, when the monad is a lift. -/
theorem CentralHomomorphism.exists_equivalence_of_splitCounit_of_essImage
    (K : CentralHomomorphism Br C)
    {b₀ : Z} [(K.lift b₀ b₀).Full] [(K.lift b₀ b₀).Faithful] (hsplit : SeparableMonadsSplit Z)
    (hM : ∀ x y : M, IsIdempotentComplete (x ⟶ y)) {X : HalfBraided C}
    {l : (CentralHomomorphism.toHalfBraided K).obj b₀ ⟶ X}
    {r : X ⟶ (CentralHomomorphism.toHalfBraided K).obj b₀}
    (adj : Bicategory.Adjunction l r) {s : 𝟙 X ⟶ r ≫ l} (hs : s ≫ adj.counit = 𝟙 (𝟙 X))
    (hmonad : (K.lift b₀ b₀).essImage (l ≫ r)) :
    ∃ (b : Z) (f : TwoHalfBraiding.Hom (K.halfBraiding b) X.braiding)
      (e : Bicategory.Equivalence (K.obj b) X.obj), e.hom = f.hom := by
  have : ((CentralHomomorphism.toHalfBraided K).mapFunctor b₀ b₀).Full := ‹(K.lift b₀ b₀).Full›
  have : ((CentralHomomorphism.toHalfBraided K).mapFunctor b₀ b₀).Faithful := ‹(K.lift b₀
      b₀).Faithful›
  obtain ⟨b, ⟨E⟩⟩ := FarTopology.Fusion.exists_equivalence_of_splitCounit_of_essImage
    (CentralHomomorphism.toHalfBraided K)
    hsplit
    (fun c c' => @HalfBraided.isIdempotentComplete _ _ _ c c' (hM _ _)) adj hs hmonad
  let η := ((HalfBraided.forget C).mapId _).symm ≪≫ (HalfBraided.forget C).map₂Iso E.unit ≪≫
    (HalfBraided.forget C).mapComp E.hom E.inv
  let ε := ((HalfBraided.forget C).mapComp E.inv E.hom).symm ≪≫
    (HalfBraided.forget C).map₂Iso E.counit ≪≫ (HalfBraided.forget C).mapId _
  exact ⟨b, E.hom, Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩

/-- A half-braided object that receives, in the bicategory of half-braided objects, an adjunction
with split counit from a lift is equivalent to a lift. -/
theorem CentralHomomorphism.exists_equivalence_of_splitCounit (K : CentralHomomorphism Br C)
    {b₀ : Z} (hK : (K.lift b₀ b₀).IsEquivalence) (hsplit : SeparableMonadsSplit Z)
    (hM : ∀ x y : M, IsIdempotentComplete (x ⟶ y)) {X : HalfBraided C}
    {l : (CentralHomomorphism.toHalfBraided K).obj b₀ ⟶ X}
    {r : X ⟶ (CentralHomomorphism.toHalfBraided K).obj b₀}
    (adj : Bicategory.Adjunction l r) {s : 𝟙 X ⟶ r ≫ l} (hs : s ≫ adj.counit = 𝟙 (𝟙 X)) :
    ∃ (b : Z) (f : TwoHalfBraiding.Hom (K.halfBraiding b) X.braiding)
      (e : Bicategory.Equivalence (K.obj b) X.obj), e.hom = f.hom :=
  have := hK
  CentralHomomorphism.exists_equivalence_of_splitCounit_of_essImage K hsplit hM adj hs
    (Functor.EssSurj.mem_essImage (F := K.lift b₀ b₀) (l ≫ r))

end FarTopology.Fusion

end
