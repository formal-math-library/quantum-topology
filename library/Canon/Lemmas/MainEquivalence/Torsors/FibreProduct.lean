import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Properties
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor

/-!
# Fibre products of torsors

Let `H` be the fibre product of two groups over a third one, and let two torsors of these groups map
to one torsor of the third.  The fibre product of the torsors is a torsor of `H`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.of_map_along`: properties of maps of torsors along homomorphisms.
* `AlgebraicGeometry.SchemeTorsor.exists_fibreProduct`: the fibre product.
* `AlgebraicGeometry.SchemeTorsor.isPullback_of_along`: torsors of `H` are fibre products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {H G₁ G₂ G : Over B} [GrpObj H] [GrpObj G₁] [GrpObj G₂] [GrpObj G]
  {π₁ : G₁ ⟶ G} {π₂ : G₂ ⟶ G} {Y : Over B} {P₁ : SchemeTorsor G₁ Y} {P₂ : SchemeTorsor G₂ Y}
  {Q : SchemeTorsor G Y}

/-- A map of torsors along a homomorphism has the properties of the homomorphism that descend. -/
theorem of_map_along (W : MorphismProperty Scheme.{u}) [W.IsStableUnderBaseChange]
    [W.DescendsAlong (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u})]
    {b : P₂.tot ⟶ Q.tot} (hb : b ≫ Q.proj = P₂.proj)
    (ha : P₂.act ≫ b = lift (fst P₂.tot G₂ ≫ b) (snd P₂.tot G₂ ≫ π₂) ≫ Q.act) (hπ : W π₂.left) :
    W b.left := by
  have h₁ : IsPullback (lift (fst P₂.tot G ≫ b) (snd P₂.tot G) ≫ Q.act) (fst P₂.tot G) Q.proj
      P₂.proj := by
    rw [← hb]
    exact (isPullback_map_fst b G).paste_horiz Q.isPullback
  have h₂ : IsPullback P₂.act (lift (fst P₂.tot G₂) (snd P₂.tot G₂ ≫ π₂)) b
      (lift (fst P₂.tot G ≫ b) (snd P₂.tot G) ≫ Q.act) :=
    IsPullback.of_bot (by rw [lift_fst, hb]; exact P₂.isPullback)
      (by rw [ha, comp_lift_assoc, lift_fst_assoc, lift_snd]) h₁
  have h₃ : IsPullback (snd P₂.tot G₂) (lift (fst P₂.tot G₂) (snd P₂.tot G₂ ≫ π₂)) π₂
      (snd P₂.tot G) :=
    ⟨⟨(lift_snd _ _).symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.snd ≫ fst _ _) s.fst)
      (fun s => lift_snd _ _)
      (fun s => CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [s.condition]))
      (fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ (by simp [← h₂]) (by simp [← h₁]))⟩⟩
  refine MorphismProperty.of_isPullback_of_descendsAlong (P := W)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (h₂.map (Over.forget B)).flip ⟨⟨?_, ?_⟩, ?_⟩
    (MorphismProperty.of_isPullback (h₃.map (Over.forget B)) hπ)
  · exact MorphismProperty.of_isPullback (h₁.map (Over.forget B)).flip P₂.surjective
  · exact MorphismProperty.of_isPullback (h₁.map (Over.forget B)).flip P₂.flat
  · exact MorphismProperty.of_isPullback (h₁.map (Over.forget B)).flip
      P₂.locallyOfFinitePresentation

variable {p₁ : H ⟶ G₁} {p₂ : H ⟶ G₂} [IsMonHom p₁] [IsMonHom p₂] (hH : IsPullback p₁ p₂ π₁ π₂)
  {a : P₁.tot ⟶ Q.tot} {b : P₂.tot ⟶ Q.tot}
  (ha : P₁.act ≫ a = lift (fst P₁.tot G₁ ≫ a) (snd P₁.tot G₁ ≫ π₁) ≫ Q.act)
  (hb : P₂.act ≫ b = lift (fst P₂.tot G₂ ≫ b) (snd P₂.tot G₂ ≫ π₂) ≫ Q.act)

/-- The action on pairs of points with the same image. -/
def fibreProductAction : GrpObj.RightAction H (Limits.pullback a b) :=
  .ofPoints (Limits.pullback.lift
      (lift (fst _ _ ≫ pullback.fst _ _) (snd _ _ ≫ p₁) ≫ P₁.act)
      (lift (fst _ _ ≫ pullback.snd _ _) (snd _ _ ≫ p₂) ≫ P₂.act)
      (by simp [ha, hb, pullback.condition, hH.w]))
    (fun x => by
      apply Limits.pullback.hom_ext <;>
        simp [pullback.lift_fst, pullback.lift_snd, MonObj.one_comp,
          P₁.action.act_one_point, P₂.action.act_one_point])
    (fun x g h => by
      apply Limits.pullback.hom_ext <;>
        simp [pullback.lift_fst, pullback.lift_snd, MonObj.mul_comp,
          P₁.action.act_mul, P₂.action.act_mul])

theorem fibreProductAction_fst :
    (fibreProductAction hH ha hb).act ≫ pullback.fst a b =
      lift (fst _ _ ≫ pullback.fst _ _) (snd _ _ ≫ p₁) ≫ P₁.act :=
  pullback.lift_fst _ _ _

theorem fibreProductAction_snd :
    (fibreProductAction hH ha hb).act ≫ pullback.snd a b =
      lift (fst _ _ ≫ pullback.snd _ _) (snd _ _ ≫ p₂) ≫ P₂.act :=
  pullback.lift_snd _ _ _

/-- Two pairs of points over one point of the base differ by a unique point of the group. -/
theorem existsUnique_fibreProductAction (ha' : a ≫ Q.proj = P₁.proj) (hb' : b ≫ Q.proj = P₂.proj)
    {T : Over B} (x y : T ⟶ Limits.pullback a b)
    (h : x ≫ pullback.fst a b ≫ P₁.proj = y ≫ pullback.fst a b ≫ P₁.proj) :
    ∃! g : T ⟶ H, lift x g ≫ (fibreProductAction hH ha hb).act = y := by
  obtain ⟨g, hg, hg'⟩ := P₁.existsUnique_translation (x ≫ pullback.fst a b) (y ≫ pullback.fst a b)
    (by simpa using h)
  obtain ⟨g', hg₁, hg₁'⟩ := P₂.existsUnique_translation (x ≫ pullback.snd a b)
    (y ≫ pullback.snd a b) (by
      rw [← hb', Category.assoc, Category.assoc, ← pullback.condition_assoc, ha', h])
  have e : g ≫ π₁ = g' ≫ π₂ := by
    refine (Q.existsUnique_translation (x ≫ pullback.fst a b ≫ a) (y ≫ pullback.fst a b ≫ a)
      (by simpa [ha'] using h)).unique ?_ ?_
    · have := hg =≫ a
      rw [Category.assoc, ha, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
        Category.assoc] at this
      exact this
    · have := hg₁ =≫ b
      rw [Category.assoc, hb, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc,
        Category.assoc, ← pullback.condition] at this
      exact this
  refine ⟨hH.lift g g' e, ?_, fun l hl => ?_⟩
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, fibreProductAction_fst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        hH.lift_fst, hg]
    · rw [Category.assoc, fibreProductAction_snd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc,
        hH.lift_snd, hg₁]
  · apply hH.hom_ext
    · rw [hH.lift_fst]
      refine hg' _ ?_
      have := hl =≫ pullback.fst a b
      rwa [Category.assoc, fibreProductAction_fst, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc] at this
    · rw [hH.lift_snd]
      refine hg₁' _ ?_
      have := hl =≫ pullback.snd a b
      rwa [Category.assoc, fibreProductAction_snd, comp_lift_assoc, lift_fst_assoc,
        lift_snd_assoc] at this

include hH ha hb in
set_option backward.isDefEq.respectTransparency.types false in
/-- **Fibre products of torsors** are torsors of the fibre product of the groups. -/
theorem exists_fibreProduct [Flat π₂.left] [Surjective π₂.left]
    [LocallyOfFinitePresentation π₂.left] (ha' : a ≫ Q.proj = P₁.proj)
    (hb' : b ≫ Q.proj = P₂.proj) :
    ∃ (Z : SchemeTorsor H Y) (p : Z.tot ⟶ P₁.tot) (q : Z.tot ⟶ P₂.tot),
      IsPullback p q a b ∧ p ≫ P₁.proj = Z.proj ∧
        Z.act ≫ p = lift (fst _ _ ≫ p) (snd _ _ ≫ p₁) ≫ P₁.act ∧
          Z.act ≫ q = lift (fst _ _ ≫ q) (snd _ _ ≫ p₂) ≫ P₂.act := by
  have hs {W : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
      [W.IsStableUnderComposition]
      [W.DescendsAlong (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u})]
      (h : W π₂.left) (h' : W P₁.proj.left) : W (pullback.fst a b ≫ P₁.proj).left :=
    W.comp_mem _ _ (MorphismProperty.of_isPullback
      ((IsPullback.of_hasPullback a b).flip.map (Over.forget B)) (of_map_along W hb' hb h)) h'
  have hw : (fibreProductAction hH ha hb).act ≫ pullback.fst a b ≫ P₁.proj =
      fst _ _ ≫ pullback.fst a b ≫ P₁.proj := by
    rw [← Category.assoc, fibreProductAction_fst, Category.assoc, P₁.act_proj, lift_fst_assoc,
      Category.assoc]
  choose g hg hg' using fun {T : Over B} =>
    existsUnique_fibreProductAction hH ha hb ha' hb' (T := T)
  refine ⟨{ tot := Limits.pullback a b
            proj := pullback.fst a b ≫ P₁.proj
            action := fibreProductAction hH ha hb
            act_proj := hw
            isPullback := ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _
              (fun s => lift s.snd (g s.snd s.fst s.condition.symm)) (fun s => hg _ _ _)
              (fun s => lift_fst _ _) (fun s m h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _
                (by rw [h₂, lift_fst])
                (by rw [lift_snd]
                    exact hg' _ _ _ _ (by
                      change lift _ _ ≫ _ = _
                      rw [← h₂, ← comp_lift, lift_fst_snd, Category.comp_id, h₁])))⟩⟩
            flat := hs ‹_› P₁.flat
            surjective := hs ‹_› P₁.surjective
            locallyOfFinitePresentation := hs ‹_› P₁.locallyOfFinitePresentation },
    pullback.fst a b, pullback.snd a b, IsPullback.of_hasPullback a b, rfl,
    fibreProductAction_fst hH ha hb, fibreProductAction_snd hH ha hb⟩

include hH ha hb in
/-- **A torsor of the fibre product** of two groups is the fibre product of its images. -/
theorem isPullback_of_along [Flat π₂.left] [Surjective π₂.left]
    [LocallyOfFinitePresentation π₂.left] (ha' : a ≫ Q.proj = P₁.proj)
    (hb' : b ≫ Q.proj = P₂.proj) {E : SchemeTorsor H Y} {t₁ : E.tot ⟶ P₁.tot}
    {t₂ : E.tot ⟶ P₂.tot} (w : t₁ ≫ a = t₂ ≫ b) (h : t₁ ≫ P₁.proj = E.proj)
    (h₁ : E.act ≫ t₁ = lift (fst _ _ ≫ t₁) (snd _ _ ≫ p₁) ≫ P₁.act)
    (h₂ : E.act ≫ t₂ = lift (fst _ _ ≫ t₂) (snd _ _ ≫ p₂) ≫ P₂.act) : IsPullback t₁ t₂ a b := by
  obtain ⟨Z, p, q, hZ, hp, hpa, hqa⟩ := exists_fibreProduct hH ha hb ha' hb'
  let φ : E ⟶ Z :=
    { hom := hZ.lift t₁ t₂ w
      hom_proj := by rw [← hp, hZ.lift_fst_assoc, h]
      act_hom := by apply hZ.hom_ext <;> simp [h₁, h₂, hpa, hqa] }
  have := isIso_hom φ
  exact hZ.of_iso (asIso φ.hom).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [φ])
    (by simp [φ]) (by simp) (by simp)

end AlgebraicGeometry.SchemeTorsor

end
