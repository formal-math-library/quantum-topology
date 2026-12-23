import Canon.AlgebraicGeometry.FunctorOfPoints.RationalPoint
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Algebra.GroupWithZero.Idempotent

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace NT.Witnesses.AlgebraicGeometry.FunctorOfPoints.RationalPoint

/-- The base `Spec ℚ`. -/
noncomputable abbrev baseQ : Scheme := Spec (.of ℚ)

/-- `Spec ℚ` as a `Spec ℚ`-scheme (the terminal object of `Over (Spec ℚ)`). -/
noncomputable abbrev ptQ : Over baseQ := Over.mk (𝟙 _)

/-- `Spec (ℚ × ℚ)`, two rational points, as a `Spec ℚ`-scheme. -/
noncomputable abbrev twoPtsQ : Over baseQ :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))

/-- The constant presheaf with value `Bool` on `Spec ℚ`-schemes. -/
noncomputable abbrev boolPresheaf : (Over baseQ)ᵒᵖ ⥤ Type := (Functor.const _).obj Bool

/-- The projection `ℚ × ℚ → ℚ` onto the component named by `b`. -/
def proj (b : Bool) : ℚ × ℚ →+* ℚ := cond b (RingHom.snd ℚ ℚ) (RingHom.fst ℚ ℚ)

/-- The rational point `Spec ℚ ⟶ Spec (ℚ × ℚ)` named by `b`. -/
noncomputable def sectionPt (b : Bool) : ptQ ⟶ twoPtsQ :=
  Over.homMk (Spec.map (CommRingCat.ofHom (proj b))) (by
    dsimp
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (proj b).comp (algebraMap ℚ (ℚ × ℚ)) = RingHom.id ℚ := Subsingleton.elim _ _
    rw [this, CommRingCat.ofHom_id, Spec.map_id])

/-- The structure morphism of a `Spec ℚ`-scheme, as a morphism to the terminal object. -/
noncomputable def toPt (T : Over baseQ) : T ⟶ ptQ := Over.homMk T.hom (by simp)

lemma toPt_unique (T : Over baseQ) (g : T ⟶ ptQ) : g = toPt T :=
  Over.OverMorphism.ext (by simpa [toPt] using Over.w g)

/-- `ι`, sending `b` to the `b`-th component of `Spec (ℚ × ℚ)`. -/
noncomputable def iotaTwo : boolPresheaf ⟶ yoneda.obj twoPtsQ where
  app T := TypeCat.ofHom fun b => toPt T.unop ≫ sectionPt b
  naturality T T' f := by
    ext b
    change toPt T'.unop ≫ sectionPt b = f.unop ≫ toPt T.unop ≫ sectionPt b
    rw [← Category.assoc, toPt_unique _ (f.unop ≫ toPt T.unop)]

@[reassoc]
lemma inl_coprodSpec : coprod.inl ≫ coprodSpec ℚ ℚ = (sectionPt false).left := by
  simp [sectionPt, proj]

@[reassoc]
lemma inr_coprodSpec : coprod.inr ≫ coprodSpec ℚ ℚ = (sectionPt true).left := by
  simp [sectionPt, proj]

/-- The morphism `Spec (ℚ × ℚ) ⟶ M'` given by two `Spec ℚ`-points of `M'`. -/
noncomputable def descTwo {M' : Over baseQ} (x : Bool → (ptQ ⟶ M')) : twoPtsQ ⟶ M' :=
  Over.homMk (inv (coprodSpec ℚ ℚ) ≫ coprod.desc (x false).left (x true).left) (by
    rw [← cancel_epi (coprodSpec ℚ ℚ), Category.assoc, IsIso.hom_inv_id_assoc]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, Over.w (x false), inl_coprodSpec_assoc, Over.w (sectionPt false)]
    · rw [coprod.inr_desc_assoc, Over.w (x true), inr_coprodSpec_assoc, Over.w (sectionPt true)])

lemma descTwo_left {M' : Over baseQ} (x : Bool → (ptQ ⟶ M')) :
    (descTwo x).left = inv (coprodSpec ℚ ℚ) ≫ coprod.desc (x false).left (x true).left :=
  rfl

lemma sectionPt_descTwo {M' : Over baseQ} (x : Bool → (ptQ ⟶ M')) (b : Bool) :
    sectionPt b ≫ descTwo x = x b := by
  apply Over.OverMorphism.ext
  cases b
  · rw [Over.comp_left, ← inl_coprodSpec, descTwo_left, Category.assoc,
      IsIso.hom_inv_id_assoc, coprod.inl_desc]
  · rw [Over.comp_left, ← inr_coprodSpec, descTwo_left, Category.assoc,
      IsIso.hom_inv_id_assoc, coprod.inr_desc]

lemma eq_descTwo {M' : Over baseQ} (x : Bool → (ptQ ⟶ M')) (g : twoPtsQ ⟶ M')
    (hg : ∀ b, sectionPt b ≫ g = x b) : g = descTwo x := by
  apply Over.OverMorphism.ext
  rw [← cancel_epi (coprodSpec ℚ ℚ)]
  apply coprod.hom_ext
  · rw [← Category.assoc, ← Category.assoc, inl_coprodSpec, ← Over.comp_left,
      ← Over.comp_left, hg, sectionPt_descTwo]
  · rw [← Category.assoc, ← Category.assoc, inr_coprodSpec, ← Over.comp_left,
      ← Over.comp_left, hg, sectionPt_descTwo]

lemma iotaTwo_app (T : (Over baseQ)ᵒᵖ) (b : Bool) :
    iotaTwo.app T b = toPt T.unop ≫ sectionPt b :=
  rfl

/-- A ring map `ℚ × ℚ → k` is determined by the idempotent `f (1, 0)`. -/
lemma apply_prod {k : Type} [Field k] (f : ℚ × ℚ →+* k) (a c : ℚ) :
    f (a, c) = a * f (1, 0) + c * (1 - f (1, 0)) := by
  have hq : ∀ q : ℚ, f (algebraMap ℚ (ℚ × ℚ) q) = q := fun q =>
    eq_ratCast (f.comp (algebraMap ℚ (ℚ × ℚ))) q
  have h1 : ((a, c) : ℚ × ℚ) = algebraMap ℚ (ℚ × ℚ) a * (1, 0) +
      algebraMap ℚ (ℚ × ℚ) c * (1 - (1, 0)) := by
    ext <;> simp
  rw [h1, map_add, map_mul, map_mul, map_sub, map_one, hq, hq]

/-- A coarse moduli space that is not fine. Over `Spec ℚ`, the constant presheaf `T ↦ {0, 1}` has
the coarse moduli space `Spec (ℚ × ℚ) ≅ Spec ℚ ⊔ Spec ℚ`, with `ι` sending the two points to the
two components. Condition (i) is the universal property of the coproduct `Spec ℚ ⊔ Spec ℚ`;
condition (ii) holds because a field has only the idempotents `0` and `1`. See
`not_isIso_iotaTwo` for non-fineness. -/
theorem isCoarseModuliSpace_twoPoints :
    IsCoarseModuliSpace boolPresheaf twoPtsQ iotaTwo where
  existsUnique_factor M' φ := by
    have key : ∀ (T : Over baseQ) (b : Bool),
        φ.app (op T) b = toPt T ≫ φ.app (op ptQ) b := fun T b => by
      simpa using NatTrans.naturality_apply φ (toPt T).op b
    refine ⟨descTwo fun b => φ.app (op ptQ) b, ?_, fun g hg => eq_descTwo _ g fun b => ?_⟩
    · ext T b
      change (toPt T.unop ≫ sectionPt b) ≫ descTwo _ = φ.app (op T.unop) b
      rw [Category.assoc, sectionPt_descTwo, key T.unop]
    · have h := congr_arg (fun f => f b) (NatTrans.congr_app hg (op ptQ))
      change (toPt ptQ ≫ sectionPt b) ≫ g = φ.app (op ptQ) b at h
      rwa [← toPt_unique ptQ (𝟙 _), Category.id_comp] at h
  bijective_app k _ _ s := by
    constructor
    · intro b b' h
      have h' := congr_arg Over.Hom.left h
      simp only [iotaTwo_app, Over.comp_left] at h'
      change s ≫ Spec.map _ = s ≫ Spec.map _ at h'
      rw [← Spec.map_preimage s, ← Spec.map_comp, ← Spec.map_comp] at h'
      have h'' := congr_arg (fun f => f.hom (1, 0)) (Spec.map_injective h')
      cases b <;> cases b' <;> simp_all [proj]
    · intro h
      set f := Spec.preimage h.left
      have idem : IsIdempotentElem (f.hom (1, 0)) := by
        rw [IsIdempotentElem, ← map_mul]
        simp
      have hs : ∀ q : ℚ, (Spec.preimage s).hom q = q := fun q => eq_ratCast _ q
      rcases IsIdempotentElem.iff_eq_zero_or_one.1 idem with he | he
      · refine ⟨true, Over.OverMorphism.ext ?_⟩
        simp only [iotaTwo_app, Over.comp_left]
        change s ≫ Spec.map _ = h.left
        rw [show s ≫ Spec.map (CommRingCat.ofHom (proj true)) =
            Spec.map (CommRingCat.ofHom (proj true) ≫ Spec.preimage s) by
          rw [Spec.map_comp, Spec.map_preimage], ← Spec.map_preimage h.left]
        congr 1
        ext ⟨a, c⟩
        change (Spec.preimage s).hom (proj true (a, c)) = f.hom (a, c)
        rw [apply_prod f.hom, he, hs]
        simp [proj]
      · refine ⟨false, Over.OverMorphism.ext ?_⟩
        simp only [iotaTwo_app, Over.comp_left]
        change s ≫ Spec.map _ = h.left
        rw [show s ≫ Spec.map (CommRingCat.ofHom (proj false)) =
            Spec.map (CommRingCat.ofHom (proj false) ≫ Spec.preimage s) by
          rw [Spec.map_comp, Spec.map_preimage], ← Spec.map_preimage h.left]
        congr 1
        ext ⟨a, c⟩
        change (Spec.preimage s).hom (proj false (a, c)) = f.hom (a, c)
        rw [apply_prod f.hom, he, hs]
        simp [proj]

/-- The model is not fine: `ι` is not an isomorphism, since on `Spec (ℚ × ℚ)` itself the presheaf
has two points while `h_M` has four (among them the identity and the swap). -/
theorem not_isIso_iotaTwo : ¬ IsIso iotaTwo := by
  intro hiso
  have hb := (isIso_iff_bijective (iotaTwo.app (op twoPtsQ))).1 inferInstance
  obtain ⟨b, hb'⟩ := hb.2 (𝟙 twoPtsQ)
  have h' := congr_arg (fun g => (sectionPt (!b) ≫ g).left) hb'
  simp only [iotaTwo_app, ← Category.assoc] at h'
  rw [toPt_unique ptQ (sectionPt (!b) ≫ toPt twoPtsQ), ← toPt_unique ptQ (𝟙 _),
    Category.id_comp] at h'
  change Spec.map _ = Spec.map _ at h'
  have h'' := congr_arg (fun f => f.hom (1, 0)) (Spec.map_injective h')
  cases b <;> simp [proj] at h''

end NT.Witnesses.AlgebraicGeometry.FunctorOfPoints.RationalPoint
