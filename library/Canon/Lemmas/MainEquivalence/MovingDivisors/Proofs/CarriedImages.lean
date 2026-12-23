import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ExponentialCharacter
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.AtlasCrystals
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.AffineImages

/-!
# Images of sheaves on a part with a free atlas

Let a locally closed part of a prestack `P` over an affine base have a free atlas.  The direct
images of the sheaves that are carried by this part are their integrals over the atlas.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_image_iso_of_isFreeAtlas`
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack differentialOperators)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable sheafPullback)
open InfinityCat.Operators (underlyingToColoursIso)
open LanglandsTheory.Kashiwara (CutOut avoiding mem_avoiding_iff)
open SatakeTheory.CoarseFunctor.Joint
open BunUnipotent (IsFreeExtension)
open MainEquivalence (IsFreeAtlas)

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] {P Q : ClassicalPrestack k} {S : CommAlgCat.{u} k} {z : Q.obj}

/-- The structure over the base of the algebra of a point. -/
theorem affineMap_pointsTo_comp (H : Q.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) :
    affineMap ((pointsTo z).comp H) = fromBase H z := by
  rw [affineMap, pointsTo_comp_eq]
  exact (Category.comp_id _).trans (Category.comp_id
    (ClassicalPrestack.valueAt H z : S ⟶ Q.p.obj z))

variable {Φ : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- Maps of points over identities of algebras. -/
theorem isHomLift_eqToHom_map {a b : Q.obj} {f : a ⟶ b} (h : Q.p.obj b = Q.p.obj a)
    (hf : Q.p.map f = eqToHom h.symm) : P.p.IsHomLift (eqToHom (Φ.w_obj a)) (Φ.map f) :=
  IsHomLift.of_fac' P.p _ _ rfl ((Φ.w_obj _).trans h) (by
    refine (Functor.congr_hom Φ.w f).trans ?_
    rw [hf]
    simp)

/-- Two maps from a point to another one give isomorphic points. -/
theorem isSamePoint_pointsTo {c : Q.obj} (i j : z ⟶ c) :
    IsSamePoint ((pointsTo z).comp Φ) (Q.p.map i) (Q.p.map j) := by
  obtain ⟨χ, ⟨hχ, -⟩, -⟩ := MainEquivalence.existsUnique_hom_pointLift i
  obtain ⟨χ', ⟨hχ', -⟩, -⟩ := MainEquivalence.existsUnique_hom_pointLift j
  have : IsIso (Q.p.map χ') := hχ' ▸ inferInstance
  have := Q.isStronglyCocartesian χ'
  have : IsIso χ' := Functor.IsStronglyCocartesian.isIso_of_base_isIso Q.p (Q.p.map χ') χ'
  let m := χ ≫ inv χ'
  exact ⟨Φ.map m, isHomLift_map Φ (isHomLift_id_of_map_eq m (obj_pointLift z _)
    (obj_pointLift z _) (by rw [Functor.map_comp, Functor.map_inv, hχ, IsIso.comp_inv_eq, hχ',
      eqToHom_trans]))⟩

/-- Maps to a point over a reduced algebra are determined by the maps of algebras. -/
theorem hom_ext_of_isReduced [P.p.Faithful]
    (hff : ∀ a b, IsReduced (Q.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _)) {a b : Q.obj}
    (hb : IsReduced (Q.p.obj b)) {f g : a ⟶ b} (h : Q.p.map f = Q.p.map g) : f = g := by
  refine (hff a b hb).1 (P.p.map_injective ?_)
  have e (f : a ⟶ b) : P.p.map (Φ.map f) = _ := Functor.congr_hom Φ.w f
  rw [e f, e g, h]

variable [P.p.Faithful]
  (hff : ∀ a b, IsReduced (Q.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))
  {c : BinaryCofan z z} (hc : IsColimit c) {R : CommAlgCat.{u} k} {f g : Q.p.obj z ⟶ R}
  (hR : IsReduced R)

include hff hc hR

/-- Maps of algebras out of the coproduct of two copies of a point are pairs of maps. -/
theorem existsUnique_of_cofan {w : Q.obj} (hw : Q.p.obj w = R) {u v : z ⟶ w}
    (hu : Q.p.map u = f ≫ eqToHom hw.symm) (hv : Q.p.map v = g ≫ eqToHom hw.symm) :
    ∃! h : Q.p.obj c.pt ⟶ R, Q.p.map c.inl ≫ h = f ∧ Q.p.map c.inr ≫ h = g := by
  subst hw
  rw [eqToHom_refl, Category.comp_id] at hu hv
  obtain ⟨d, h₁, h₂⟩ : ∃ d : c.pt ⟶ w, c.inl ≫ d = u ∧ c.inr ≫ d = v :=
    ⟨hc.desc (BinaryCofan.mk u v), hc.fac _ ⟨WalkingPair.left⟩, hc.fac _ ⟨WalkingPair.right⟩⟩
  refine ⟨Q.p.map d, ⟨(Q.p.map_comp _ _).symm.trans ((congrArg Q.p.map h₁).trans hu),
    (Q.p.map_comp _ _).symm.trans ((congrArg Q.p.map h₂).trans hv)⟩, fun h ⟨hf, hg⟩ => ?_⟩
  obtain ⟨χ, ⟨hχ, hχ'⟩, -⟩ := ClassicalPrestack.existsUnique_factor Q c.inl u h (hf.trans hu.symm)
  have h₃ : Q.p.map (c.inr ≫ χ) = Q.p.map v :=
    (Q.p.map_comp _ _).trans ((congrArg (Q.p.map c.inr ≫ ·) hχ).trans (hg.trans hv.symm))
  have h₄ : χ = d := BinaryCofan.IsColimit.hom_ext hc (hχ'.trans h₁.symm)
    ((hom_ext_of_isReduced hff hR h₃).trans h₂.symm)
  exact hχ.symm.trans (congrArg Q.p.map h₄)

/-- Maps of algebras out of the coproduct of two copies of a point are isomorphic points. -/
theorem existsUnique_of_isSamePoint (h : IsSamePoint ((pointsTo z).comp Φ) g f) :
    ∃! h : Q.p.obj c.pt ⟶ R, Q.p.map c.inl ≫ h = f ∧ Q.p.map c.inr ≫ h = g := by
  obtain ⟨m, hm⟩ := h
  let w := pointLift z ⟨R, f⟩
  have hw : Q.p.obj w = R := obj_pointLift z ⟨R, f⟩
  obtain ⟨m', rfl⟩ := (hff (pointLift z ⟨R, g⟩) w (hw.symm ▸ hR)).2 m
  have hm' : Q.p.IsHomLift (𝟙 R) m' := (Φ.isHomLift_iff _ _).1 hm
  refine existsUnique_of_cofan hff hc hR hw (u := pointLiftHom z ⟨R, f⟩)
    (v := pointLiftHom z ⟨R, g⟩ ≫ m') (map_pointLiftHom z _) ?_
  refine (Q.p.map_comp _ _).trans ((congrArg₂ (· ≫ ·) (map_pointLiftHom z ⟨R, g⟩)
    (IsHomLift.fac' Q.p (𝟙 R) m')).trans ?_)
  simp

end Points

section Sheaves

variable {k : Type u} [Field k] [CharZero k] {P Q : ClassicalPrestack k} {S₁ O₁ S₂ O₂ : Set P.obj}
  (h₁ : CutOut P S₁ O₁) (h₂ : CutOut P S₂ O₂) {Φ : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (hΦ : CoversLocus Φ (S₁ ∩ O₂))

include h₁ h₂ hΦ

omit [CharZero k] in
/-- Points under the values of a cover of a locally closed part lie in this part. -/
theorem mem_inter_of_hom {e : Q.obj} {c : P.obj} (f : Φ.obj e ⟶ c) (hc : IsReduced (P.p.obj c)) :
    c ∈ S₁ ∩ O₂ := by
  obtain ⟨e', -, θ, hθ, -⟩ := CutOut.exists_hom_map_lift Φ f
  have h : P.p.obj (Φ.obj e') = P.p.obj c := IsHomLift.domain_eq P.p (𝟙 (P.p.obj c)) θ
  have hr : IsReduced (P.p.obj (Φ.obj e')) := h.symm ▸ hc
  obtain ⟨h₃, h₄⟩ := hΦ.mem e' ((Φ.w_obj e').symm.symm ▸ hr)
  exact ⟨h₁.mem_of_hom θ hr hc h₃, h₂.mem_open_of_hom θ hr hc h₄⟩

/-- Sheaves that vanish off the atlas vanish off the part. -/
theorem zeroColours_of_vanishesOff {Z : ClassicalPrestack k}
    (F : Z.toBasedCategory ⥤ᵇ Q.toBasedCategory) {M : sheafColours P.deRham}
    (hM : vanishesOff (F.comp Φ) M) : (zeroColours O₁ ⊓ zeroColours S₂) M := by
  have hV {a b : P.obj} (f : a ⟶ b) : (∃ y, Nonempty ((F.comp Φ).obj y ⟶ a)) →
    ∃ y, Nonempty ((F.comp Φ).obj y ⟶ b) := fun ⟨y, ⟨g⟩⟩ => ⟨y, ⟨g ≫ f⟩⟩
  refine ⟨zeroColours_of_isReduced (fun a ha hred => (mem_avoiding_iff hV).2
    fun c f hc hn ⟨y, ⟨g⟩⟩ => ?_) hM, zeroColours_of_isReduced (fun a ha hred =>
      (mem_avoiding_iff hV).2 fun c f hc hn ⟨y, ⟨g⟩⟩ => ?_) hM⟩
  · exact (h₁.mem_open_iff hred).1 ha c f hc hn (mem_inter_of_hom h₁ h₂ hΦ g hc).1
  · exact (h₂.mem_open_iff hc).1 (mem_inter_of_hom h₁ h₂ hΦ g hc).2 c (𝟙 c) hc hn
      (h₂.mem_of_hom f hred hc ha)

variable (hff : ∀ a b, IsReduced (Q.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))

include hff

/-- **Maps between sheaves on a part with a free atlas** are seen on the atlas. -/
theorem bijective_pullback_atlas {z : Q.obj} (hz : IsFreeAtlas Q.p z) {M N : sheafColours P.deRham}
    (hM : zeroColours O₁ M) (hN : zeroColours S₂ N) : Function.Bijective
      ((colourPullback (deRhamMap ((pointsTo z).comp Φ))).map : (M ⟶ N) → _) := by
  have : (toSheafColours P.deRham).IsEquivalence := isEquivalence_toSheafColours _
  have : (toSheafColours Q.deRham).IsEquivalence := isEquivalence_toSheafColours _
  obtain ⟨M', hM', ⟨e⟩⟩ := hM
  obtain ⟨N', hN', ⟨e'⟩⟩ := hN
  have h₃ : Function.Bijective ((colourPullback (deRhamMap Φ)).map : (M ⟶ N) → _) :=
    bijective_map_of_square (F := toSheafColours P.deRham) (F' := toSheafColours Q.deRham)
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap Φ)))
      (bijective_hoPullback_map_inter h₁ h₂ hΦ hff hM' hN') e.symm e'.symm
  have : (sheafPullback (deRhamMap (pointsTo z))).Full := hz.full_and_faithful_pullbackCrystals.1
  have : (sheafPullback (deRhamMap (pointsTo z))).Faithful :=
    hz.full_and_faithful_pullbackCrystals.2
  have := full_colourPullback (deRhamMap (pointsTo z))
  have := faithful_colourPullback (deRhamMap (pointsTo z))
  let p := colourPullback (deRhamMap (pointsTo z))
  rw [colourPullback_deRhamMap_comp]
  exact Function.Bijective.comp (g := p.map) ⟨p.map_injective, p.map_surjective⟩ h₃

end Sheaves

section Coefficients

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {P Q : ClassicalPrestack k} {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
  {q : P.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {Φ : Q.toBasedCategory ⥤ᵇ P.toBasedCategory} {z : Q.obj} [Algebra.Smooth k (P.p.obj (Φ.obj z))]
  [Algebra.Smooth k (Q.p.obj z)]

/-- Integrals over an atlas, read at the universal point of its algebra. -/
theorem nonempty_atlas_coefficient_iso :
    Nonempty (colourPullback (deRhamMap ((pointsTo z).comp Φ)) ⋙
        colourComplex (basePoint (Q.p.obj z)) ⋙
          directImage (affineMap (((pointsTo z).comp Φ).comp q)).hom ≅
      colourCoefficient (Φ.obj z) (fromBase q (Φ.obj z)) 0) := by
  let b := basePoint (Q.p.obj z)
  let φ : P.p.obj (Φ.obj z) ⟶ Q.p.obj z := eqToHom (Φ.w_obj z)
  have hφ : P.p.IsHomLift φ (Φ.map (pointLiftHom z b)) := isHomLift_eqToHom_map
    (obj_pointLift z b) ((map_pointLiftHom z b).trans (Category.id_comp _))
  obtain ⟨i⟩ := nonempty_colourPullback_colourCoefficient_iso ((pointsTo z).comp Φ) (x := b)
    (y := Φ.obj z) (φ := φ) (Φ.map (pointLiftHom z b)) (hφ := hφ)
    (ConcreteCategory.bijective_of_isIso φ) (f := fromBase q (Φ.obj z))
    ((affineMap_pointsTo_comp (Φ.comp q)).trans (fromBase_comp Φ q z)).symm (map_zero φ.hom)
  obtain ⟨t⟩ := nonempty_exponentialTwist_zero k (Q.p.obj z)
  exact ⟨Functor.isoWhiskerLeft (colourPullback (deRhamMap ((pointsTo z).comp Φ)) ⋙ colourComplex b)
    (Functor.isoWhiskerRight t.symm (directImage _)) ≪≫ i⟩

end Coefficients

section Images

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
  {P Q : ClassicalPrestack k} {q : P.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {S₁ O₁ S₂ O₂ : Set P.obj} (h₁ : CutOut P S₁ O₁) (h₂ : CutOut P S₂ O₂)
  {Φ : Q.toBasedCategory ⥤ᵇ P.toBasedCategory} (hΦ : CoversLocus Φ (S₁ ∩ O₂))
  (hff : ∀ a b, IsReduced (Q.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))

include h₁ h₂ hΦ hff in
/-- **Images of sheaves on a part with a free atlas**: the image of a sheaf that is carried
by a locally closed part is its integral over a free atlas of the part. -/
theorem nonempty_image_iso_of_isFreeAtlas [P.p.Faithful]
    (hP : ∀ {W : ClassicalPrestack k} (u v : W.toBasedCategory ⥤ᵇ P.toBasedCategory),
      CutOut W {w | ∃ f : u.obj w ⟶ v.obj w, P.p.IsHomLift (𝟙 (W.p.obj w)) f}
        (avoiding W {w | ∃ f : u.obj w ⟶ v.obj w, P.p.IsHomLift (𝟙 (W.p.obj w)) f}))
    (hq : IsUniversallyLeftAdjointable (deRhamMap q))
    {R : sheafColours P.deRham ⥤ sheafColours (affineBase S).deRham}
    (adj : R ⊣ colourPullback (deRhamMap q)) {z : Q.obj} (hz : IsFreeAtlas Q.p z)
    [Algebra.Smooth k (P.p.obj (Φ.obj z))] {n : ℕ} {x : Fin n → P.p.obj (Φ.obj z)}
    (hx : IsFreeExtension (fromBase q (Φ.obj z)) x) {c : BinaryCofan z z} (hc : IsColimit c) {r : ℕ}
    {y : Fin r → Q.p.obj c.pt} (hy : IsFreeExtension (Q.p.map c.inl) y) :
    Nonempty ((zeroColours O₁ ⊓ zeroColours S₂).ι ⋙ R ⋙ colourComplex (basePoint S) ≅
      (zeroColours O₁ ⊓ zeroColours S₂).ι ⋙ colourCoefficient (Φ.obj z) (fromBase q (Φ.obj z)) 0 ⋙
        shiftFunctor _ (2 * (n : ℤ) - 2 * r)) := by
  have : Algebra.Smooth k (Q.p.obj z) := Φ.w_obj z ▸ ‹Algebra.Smooth k (P.p.obj (Φ.obj z))›
  have h₃ : fromBase q (Φ.obj z) ≫ eqToHom (Φ.w_obj z) =
      affineMap (((pointsTo z).comp Φ).comp q) :=
    ((affineMap_pointsTo_comp (Φ.comp q)).trans (fromBase_comp Φ q z)).symm
  have hx' := hx.of_iso (.refl S) (eqToIso (Φ.w_obj z))
    (j' := affineMap (((pointsTo z).comp Φ).comp q)) ((Category.id_comp _).trans h₃.symm)
  have hab (m : z ⟶ c.pt) : affineMap (((pointsTo z).comp Φ).comp q) ≫ Q.p.map m =
      fromBase (Φ.comp q) c.pt :=
    (congrArg (· ≫ _) (affineMap_pointsTo_comp (Φ.comp q))).trans (fromBase_comp_map _ m)
  obtain ⟨i⟩ := nonempty_image_iso_of_affine hx' hy ((hab _).trans (hab _).symm)
    (isSamePoint_pointsTo _ _) (fun hR h => existsUnique_of_isSamePoint hff hc hR h) hP hq adj
    (A := zeroColours O₁ ⊓ zeroColours S₂)
    (fun M hM => ⟨zeroColours_colourShift h₁.mem_open_of_hom hM.1 _,
      zeroColours_colourShift h₂.mem_of_hom hM.2 _⟩)
    (fun M hM => zeroColours_of_vanishesOff h₁ h₂ hΦ _ hM)
    (fun hM hN => bijective_pullback_atlas h₁ h₂ hΦ hff hz hM.1 hN.2)
  obtain ⟨j⟩ := nonempty_atlas_coefficient_iso (q := q) (Φ := Φ) (z := z)
  exact ⟨i ≪≫ Functor.isoWhiskerLeft (zeroColours O₁ ⊓ zeroColours S₂).ι
    (Functor.isoWhiskerRight j (shiftFunctor _ (2 * (n : ℤ) - 2 * r)))⟩

end Images

end SatakeTheory.MainEquivalence

end
