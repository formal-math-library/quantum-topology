import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ListAssoc
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.MotionShadow
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Unit

/-!
# Fusion is associative and unital up to the motions of small discs

At round discs in the half plane straightening three discs and growing a half change nothing, so
the associator and the unitors of the labels compare the two fusions, respectively fusion with an
empty half and the disc. Naturality in isotopies extends this to all families of discs.

## Main results

* `Canon.GluingPattern.patternFuse_assoc`: three discs in one.
* `Canon.GluingPattern.patternFuse_unit_left`, `Canon.GluingPattern.patternFuse_unit_right`: an
  empty half.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u vE uE uM

namespace DiscValue

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{vE} E] {M : Type uM}
  [TopologicalSpace M] {o : SurfaceOrientation M} {V : DiscValue A E o} {r s : ℕ}

/-- A motion acts as an identification when the functor of values does so along its path. -/
theorem transportMotion_eq_eqToHom (m : DiscMotion s r) {e : DiscEmbeddings o r}
    {x y : DiscEmbeddings o s} (hx : (m.config 0).precomp e = x) (hy : (m.config 1).precomp e = y)
    {h : (V s).obj ⟨x⟩ = (V s).obj ⟨y⟩}
    (hm : (V s).map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk (m.path e hx hy)) = eqToHom h)
    (X : Fin s → A) : ∃ q, (V.transportMotion m e hx hy X).hom = eqToHom q :=
  ⟨_, (congrArg (fun φ => φ.app X) hm).trans (eqToHom_app h X)⟩

end DiscValue

namespace GluingPattern

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A]
  {am : Mon A} {n r : ℕ} {P : GluingPattern n} {J : Fin n → (freeModule am ≅ freeModule am)}
  (hJ : P.JumpsExchange J) (hone : ∀ p, (J p).hom.app (𝟙_ A) = 𝟙 _)

/-- Fusion at round discs in the half plane identifies the split list. -/
theorem fuseAt_patternFuse_hom (hf : P.IsFusionNatural hJ)
    {e : DiscEmbeddings P.orientation (r + 1)} {b : Fin (r + 1) → ℝ}
    (hb : P.IsHalfPlaneRound e b) (X : Fin (r + 2) → A) :
    (DiscValue.fuseAt (V := P.patternDiscValue hJ) (P.patternFuse hf) e X).hom =
      (freeModule am).map (eqToHom (congrArg (tensorList X) (keyList_pair hb)) ≫
        (DiscTuple.mergeListIso A (keyList (P.key (P.shadow (r + 1) e)))).hom.app X) := by
  show ((P.patternFuse hf r).hom.app ⟨e⟩).app X = _
  rw [patternFuse_app_halfPlane hf hb]
  exact ListedMove.blockValueIso_app _ (keyList_pair hb) X

/-- Exchanging the halves exchanges them in the list. -/
theorem keyList_key_shadow_swapFirst {e : DiscEmbeddings P.orientation (r + 1)}
    {b : Fin (r + 1) → ℝ} (hb : P.IsHalfPlaneRound e b) :
    keyList (P.key (P.shadow (r + 2) ((DiscConfiguration.relabel (swapFirst r)).precomp
        ((DiscConfiguration.pair r).precomp e)))) =
      ((keyList (P.key (P.shadow (r + 1) e))).flatMap (DiscTuple.mergeBlocks r)).map
        (swapFirst r) := by
  rw [keyList_shadow_swapFirst, keyList_pair hb]

/-- Forgetting the first disc identifies the list without it. -/
theorem unitAt_patternUnit_hom (e : DiscEmbeddings P.orientation (r + 1)) (X : Fin r → A) :
    (DiscValue.unitAt (P.patternUnit hJ hone) e X).hom =
      (freeModule am).map (eqToHom (congrArg (tensorList X) (keyList_key_shadow_drop e)) ≫
        (DiscTuple.addUnitListIso A (keyList (P.key (P.shadow (r + 1) e)))).hom.app X) :=
  (ListedMove.IsShortBlockMap.unique (isShortDiscMap_patternUnit hJ hone e X)
    (ListedMove.isShortBlockMap_blockValueIso (DiscTuple.addUnitBlockIso A)
      DiscTuple.isShortProduct_addUnitBlockIso (keyList_key_shadow_drop e) X)
    fun _ => rfl).trans (ListedMove.blockValueIso_app _ _ X)

omit [BalancedBraided A] [BraidedCategory A] in
/-- An equation of products of labels, between free modules on them. -/
theorem map_assoc_eq {s₀ t₁ t₂ t₃ s₁ s₂ s₃ : A} {u : s₀ ⟶ t₁} {v : t₁ ⟶ t₂} {w : t₂ ⟶ t₃}
    {u' : s₁ ⟶ s₂} {v' : s₃ ⟶ t₃} {h₁ : s₀ = s₁} {h₂ : s₂ = s₃}
    (h : u ≫ v ≫ w = eqToHom h₁ ≫ u' ≫ eqToHom h₂ ≫ v')
    (q : (freeModule am).obj s₀ = (freeModule am).obj s₁)
    (q' : (freeModule am).obj s₂ = (freeModule am).obj s₃) :
    (freeModule am).map (𝟙 _ ≫ u) ≫ (freeModule am).map (𝟙 _ ≫ v) ≫ (freeModule am).map w =
      eqToHom q ≫ (freeModule am).map (𝟙 _ ≫ u') ≫ eqToHom q' ≫
        (freeModule am).map (𝟙 _ ≫ v') := by
  subst h₁ h₂
  simp only [eqToHom_refl, Category.id_comp] at h ⊢
  rw [← Functor.map_comp, ← Functor.map_comp, h, Functor.map_comp]

omit [BalancedBraided A] [BraidedCategory A] in
/-- The associativity of lists of blocks, between values. -/
theorem map_mergeListIso_assoc (a b c : A) (T : Fin r → A) {L : List (Fin (r + 1))}
    {L' L₁ : List (Fin (r + 2))} {L₀ L₂ : List (Fin (r + 3))}
    (h' : L' = L.flatMap (DiscTuple.mergeBlocks r))
    (h₀ : L₀ = L'.flatMap (DiscTuple.mergeBlocks (r + 1)))
    (h₁ : L₁ = (L.flatMap (DiscTuple.mergeBlocks r)).map (swapFirst r))
    (h₂ : L₂ = L₁.flatMap (DiscTuple.mergeBlocks (r + 1)))
    (q : (freeModule am).obj (tensorList (Fin.cons a (Fin.cons b (Fin.cons c T))) L₀) =
      (freeModule am).obj (tensorList (Fin.cons b (Fin.cons c (Fin.cons a T))) L₂))
    (q' : (freeModule am).obj (tensorList (Fin.cons (b ⊗ c) (Fin.cons a T)) L₁) =
      (freeModule am).obj (tensorList (Fin.cons a (Fin.cons (b ⊗ c) T)) L')) :
    (freeModule am).map (eqToHom (congrArg (tensorList _) h₀) ≫
          (DiscTuple.mergeListIso A L').hom.app (Fin.cons a (Fin.cons b (Fin.cons c T)))) ≫
        (freeModule am).map (eqToHom (congrArg (tensorList _) h') ≫
          (DiscTuple.mergeListIso A L).hom.app (Fin.cons (a ⊗ b) (Fin.cons c T))) ≫
        (freeModule am).map (tensorListMap (fun i => (DiscTuple.consIso (α_ a b c) T).hom i) L) =
      eqToHom q ≫ (freeModule am).map (eqToHom (congrArg (tensorList _) h₂) ≫
          (DiscTuple.mergeListIso A L₁).hom.app (Fin.cons b (Fin.cons c (Fin.cons a T)))) ≫
        eqToHom q' ≫ (freeModule am).map (eqToHom (congrArg (tensorList _) h') ≫
          (DiscTuple.mergeListIso A L).hom.app (Fin.cons a (Fin.cons (b ⊗ c) T))) := by
  subst h₀ h' h₂ h₁
  exact map_assoc_eq (DiscTuple.mergeListIso_assoc a b c T L (DiscTuple.tensorList_three a b c T L)
    (DiscTuple.tensorList_map_eq (swapFirst r) (DiscTuple.cons_swapFirst_apply a b c T) _)) q q'

omit [BalancedBraided A] [BraidedCategory A] in
/-- An empty left half, between values. -/
theorem map_addUnit_mergeListIso_left (a : A) (T : Fin r → A) {L L₀ : List (Fin (r + 1))}
    {L' : List (Fin (r + 2))} (h' : L' = L.flatMap (DiscTuple.mergeBlocks r))
    (h₀ : L₀ = L'.flatMap (DiscTuple.addUnitBlocks (r + 1))) :
    ∃ q, (freeModule am).map (eqToHom (congrArg (tensorList _) h₀) ≫
          (DiscTuple.addUnitListIso A L').hom.app (Fin.cons a T)) ≫
        (freeModule am).map (eqToHom (congrArg (tensorList _) h') ≫
          (DiscTuple.mergeListIso A L).hom.app (Fin.cons (𝟙_ A) (Fin.cons a T))) ≫
        (freeModule am).map (tensorListMap (fun i => (DiscTuple.consIso (λ_ a) T).hom i) L) =
      eqToHom q := by
  subst h₀ h'
  have key {s t₁ t₂ t₃ : A} {u : s ⟶ t₁} {v : t₁ ⟶ t₂} {w : t₂ ⟶ t₃} {h : s = t₃}
      (h₁ : u ≫ v ≫ w = eqToHom h) :
      (freeModule am).map (𝟙 _ ≫ u) ≫ (freeModule am).map (𝟙 _ ≫ v) ≫ (freeModule am).map w =
        eqToHom (congrArg (freeModule am).obj h) := by
    subst h
    rw [Category.id_comp, Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, h₁,
      eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id]
  exact ⟨_, key (DiscTuple.addUnit_mergeListIso_left a T L
    (congrArg (tensorList _) (DiscTuple.flatMap_addUnitBlocks_mergeBlocks L)))⟩

omit [BalancedBraided A] [BraidedCategory A] in
/-- An empty right half, between values. -/
theorem map_addUnit_mergeListIso_right (a : A) (T : Fin r → A) {L L₀ : List (Fin (r + 1))}
    {L' L₁ : List (Fin (r + 2))} (h' : L' = L.flatMap (DiscTuple.mergeBlocks r))
    (h₁ : L₁ = (L.flatMap (DiscTuple.mergeBlocks r)).map (swapFirst r))
    (h₀ : L₀ = L₁.flatMap (DiscTuple.addUnitBlocks (r + 1)))
    (q₂ : (freeModule am).obj (tensorList (Fin.cons (𝟙_ A) (Fin.cons a T)) L₁) =
      (freeModule am).obj (tensorList (Fin.cons a (Fin.cons (𝟙_ A) T)) L')) :
    ∃ q, (freeModule am).map (eqToHom (congrArg (tensorList _) h₀) ≫
          (DiscTuple.addUnitListIso A L₁).hom.app (Fin.cons a T)) ≫ eqToHom q₂ ≫
        (freeModule am).map (eqToHom (congrArg (tensorList _) h') ≫
          (DiscTuple.mergeListIso A L).hom.app (Fin.cons a (Fin.cons (𝟙_ A) T))) ≫
        (freeModule am).map (tensorListMap (fun i => (DiscTuple.consIso (ρ_ a) T).hom i) L) =
      eqToHom q := by
  subst h₀ h' h₁
  have key {s t₁ t₁' t₂ t₃ : A} {u : s ⟶ t₁} {v : t₁' ⟶ t₂} {w : t₂ ⟶ t₃} {h : s = t₃}
      {h' : t₁ = t₁'} (h₁ : u ≫ eqToHom h' ≫ v ≫ w = eqToHom h)
      (q : (freeModule am).obj t₁ = (freeModule am).obj t₁') :
      (freeModule am).map (𝟙 _ ≫ u) ≫ eqToHom q ≫ (freeModule am).map (𝟙 _ ≫ v) ≫
          (freeModule am).map w =
        eqToHom (congrArg (freeModule am).obj h) := by
    subst h h'
    simp only [eqToHom_refl, Category.id_comp] at h₁ ⊢
    rw [← Functor.map_comp, ← Functor.map_comp, h₁, CategoryTheory.Functor.map_id]
  exact ⟨_, key (DiscTuple.addUnit_mergeListIso_right a T L
    (congrArg (tensorList _) (DiscTuple.flatMap_addUnitBlocks_swapFirst L))
    (DiscTuple.tensorList_map_eq (swapFirst r) (DiscTuple.cons_unit_swapFirst_apply a T) _)) q₂⟩

variable [∀ r, PathConnectedSpace (DiscEmbeddings P.orientation r)]

/-- Fusions of three discs in one differ by straightening them and the associator. -/
theorem patternFuse_assoc (hf : P.IsFusionNatural hJ) (e : DiscEmbeddings P.orientation (r + 1))
    (a b c : A) (T : Fin r → A) :
    DiscValue.fuseAt (P.patternFuse hf) _ (Fin.cons a (Fin.cons b (Fin.cons c T))) ≪≫
        DiscValue.fuseAt (P.patternFuse hf) e (Fin.cons (a ⊗ b) (Fin.cons c T)) ≪≫
        (P.patternDiscValue hJ).mapIso e (DiscTuple.consIso (α_ a b c) T) =
      (P.patternDiscValue hJ).transportMotion (DiscMotion.assoc r) e (DiscMotion.assoc_zero e)
          (DiscMotion.assoc_one e) _ ≪≫
        (P.patternDiscValue hJ).cast rfl
          (X' := Fin.cons b (Fin.cons c (Fin.cons a T)) ∘ rotateThree r)
            (DiscTuple.cons_rotateThree _ _ _ _) ≪≫
        DiscValue.relabelAt (P.patternRelabel hJ (rotateThree r)) _ _ ≪≫
        DiscValue.fuseAt (P.patternFuse hf) _ _ ≪≫
        (P.patternDiscValue hJ).cast rfl (X' := Fin.cons a (Fin.cons (b ⊗ c) T) ∘ swapFirst r)
          (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (P.patternRelabel hJ (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (P.patternFuse hf) e (Fin.cons a (Fin.cons (b ⊗ c) T)) := by
  let p₁ := (DiscConfiguration.pair r).precomp (o := P.orientation)
  let p₂ := (DiscConfiguration.pair (r + 1)).precomp (o := P.orientation)
  let sF := (DiscConfiguration.relabel (swapFirst r)).precomp (o := P.orientation)
  let rot := (DiscConfiguration.relabel (rotateThree r)).precomp (o := P.orientation)
  refine P.eq_of_isHalfPlaneRound (f := p₂.comp p₁) (g := ContinuousMap.id _)
    (((DiscValue.isIsotopyNatural_fuseAt (P.patternFuse hf)
        (Fin.cons a (Fin.cons b (Fin.cons c T)))).comp p₁).trans
      ((DiscValue.isIsotopyNatural_fuseAt (P.patternFuse hf)
          (Fin.cons (a ⊗ b) (Fin.cons c T))).trans
        (DiscValue.isIsotopyNatural_mapIso (ContinuousMap.id _)
          (DiscTuple.consIso (α_ a b c) T))))
    ((DiscValue.isIsotopyNatural_transportMotion (DiscMotion.assoc r) (p₂.comp p₁)
        (rot.comp (p₂.comp (sF.comp p₁))) DiscMotion.assoc_zero DiscMotion.assoc_one _).trans
      ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
          (DiscTuple.cons_rotateThree a b c T)).trans
        (((DiscValue.isIsotopyNatural_relabelAt (P.patternRelabel hJ (rotateThree r))
            (Fin.cons b (Fin.cons c (Fin.cons a T)))).comp (p₂.comp (sF.comp p₁))).trans
          (((DiscValue.isIsotopyNatural_fuseAt (P.patternFuse hf)
              (Fin.cons b (Fin.cons c (Fin.cons a T)))).comp (sF.comp p₁)).trans
            ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
                (DiscTuple.cons_swapFirst (b ⊗ c) a T)).trans
              (((DiscValue.isIsotopyNatural_relabelAt (P.patternRelabel hJ (swapFirst r))
                  (Fin.cons a (Fin.cons (b ⊗ c) T))).comp p₁).trans
                (DiscValue.isIsotopyNatural_fuseAt (P.patternFuse hf)
                  (Fin.cons a (Fin.cons (b ⊗ c) T)))))))))
    (fun e w hw => ?_) e
  have key : ∀ {Z₀ Z₁ Z₂ Z₃ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : (actionMonad am A).Algebra} {i₁ : Z₀ ≅ Z₁}
      {i₂ : Z₁ ≅ Z₂} {i₃ : Z₂ ≅ Z₃} {t : Z₀ ≅ Y₁} {c₁ : Y₁ = Y₂} {r₁ : Y₂ ≅ Y₃} {f₁ : Y₃ ≅ Y₄}
      {c₂ : Y₄ = Y₅} {r₂ : Y₅ ≅ Y₆} {f₂ : Y₆ ≅ Z₃} {u v w u' v'}, i₁.hom = u → i₂.hom = v →
      i₃.hom = w → (∃ q, t.hom = eqToHom q) → (∃ q, r₁ = eqToIso q) → f₁.hom = u' →
      (∃ q, r₂ = eqToIso q) → f₂.hom = v' →
      (∀ q q', u ≫ v ≫ w = eqToHom q ≫ u' ≫ eqToHom q' ≫ v') →
      i₁ ≪≫ i₂ ≪≫ i₃ = t ≪≫ eqToIso c₁ ≪≫ r₁ ≪≫ f₁ ≪≫ eqToIso c₂ ≪≫ r₂ ≪≫ f₂ := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ t c₁ _ _ c₂ _ _ _ _ _ _ _ h₁ h₂ h₃ ht hr₁ h₄ hr₂ h₅ h
    obtain ⟨q₁, ht⟩ := ht
    obtain ⟨q₂, rfl⟩ := hr₁
    obtain ⟨q₃, rfl⟩ := hr₂
    ext1
    simp only [Iso.trans_hom, ht, eqToIso.hom, eqToHom_trans_assoc, h₁, h₂, h₃, h₄, h₅]
    exact h _ _
  exact key (fuseAt_patternFuse_hom hJ hf hw.pair _) (fuseAt_patternFuse_hom hJ hf hw _) rfl
    (DiscValue.transportMotion_eq_eqToHom (V := P.patternDiscValue hJ) (DiscMotion.assoc r)
      (DiscMotion.assoc_zero e) (DiscMotion.assoc_one e)
      (hw.patternValue_map_assoc hJ (DiscMotion.assoc_zero e) (DiscMotion.assoc_one e)) _)
    (relabelAt_patternRelabel hJ _ _ _)
    (fuseAt_patternFuse_hom hJ hf (hw.pair.relabel (swapFirst r)) _)
    (relabelAt_patternRelabel hJ _ _ _) (fuseAt_patternFuse_hom hJ hf hw _)
    fun q q' => map_mergeListIso_assoc a b c T (keyList_pair hw) (keyList_pair hw.pair)
      (keyList_key_shadow_swapFirst hw) (keyList_pair (hw.pair.relabel (swapFirst r))) q q'

include hone in
/-- Fusion with an empty left half is growing the right one, up to the left unitor. -/
theorem patternFuse_unit_left (hf : P.IsFusionNatural hJ)
    (e : DiscEmbeddings P.orientation (r + 1)) (a : A) (T : Fin r → A) :
    DiscValue.unitAt (P.patternUnit hJ hone) _ (Fin.cons a T) ≪≫
        DiscValue.fuseAt (P.patternFuse hf) e (Fin.cons (𝟙_ A) (Fin.cons a T)) ≪≫
        (P.patternDiscValue hJ).mapIso e (DiscTuple.consIso (λ_ a) T) =
      (P.patternDiscValue hJ).transportMotion (DiscMotion.grow r 1 norm_one) e
        (DiscMotion.grow_one_zero e) (DiscMotion.grow_one 1 norm_one e) _ := by
  let p₁ := (DiscConfiguration.pair r).precomp (o := P.orientation)
  let d₁ := (DiscConfiguration.drop (r + 1)).precomp (o := P.orientation)
  refine P.eq_of_isHalfPlaneRound (f := d₁.comp p₁) (g := ContinuousMap.id _)
    (((DiscValue.isIsotopyNatural_unitAt (P.patternUnit hJ hone) (Fin.cons a T)).comp p₁).trans
      ((DiscValue.isIsotopyNatural_fuseAt (P.patternFuse hf)
          (Fin.cons (𝟙_ A) (Fin.cons a T))).trans
        (DiscValue.isIsotopyNatural_mapIso (ContinuousMap.id _) (DiscTuple.consIso (λ_ a) T))))
    (DiscValue.isIsotopyNatural_transportMotion (DiscMotion.grow r 1 norm_one) (d₁.comp p₁)
      (ContinuousMap.id _) DiscMotion.grow_one_zero (DiscMotion.grow_one 1 norm_one) _)
    (fun e w hw => ?_) e
  have key : ∀ {Z₀ Z₁ Z₂ Z₃ : (actionMonad am A).Algebra} {i₁ : Z₀ ≅ Z₁} {i₂ : Z₁ ≅ Z₂}
      {i₃ : Z₂ ≅ Z₃} {t : Z₀ ≅ Z₃} {u v w}, i₁.hom = u → i₂.hom = v → i₃.hom = w →
      (∃ q, t.hom = eqToHom q) → (∃ q, u ≫ v ≫ w = eqToHom q) → i₁ ≪≫ i₂ ≪≫ i₃ = t :=
    fun h₁ h₂ h₃ ⟨_, ht⟩ ⟨_, h⟩ => Iso.ext (by rw [Iso.trans_hom, Iso.trans_hom, h₁, h₂, h₃, h, ht])
  exact key (unitAt_patternUnit_hom hJ hone ((DiscConfiguration.pair r).precomp e) _)
    (fuseAt_patternFuse_hom hJ hf hw _) rfl
    (DiscValue.transportMotion_eq_eqToHom (V := P.patternDiscValue hJ)
      (DiscMotion.grow r 1 norm_one) (DiscMotion.grow_one_zero e)
      (DiscMotion.grow_one 1 norm_one e)
      (hw.patternValue_map_grow hJ 1 norm_one (DiscMotion.grow_one_zero e)
        (DiscMotion.grow_one 1 norm_one e)) _)
    (map_addUnit_mergeListIso_left a T (keyList_pair hw) (keyList_key_shadow_drop _))

include hone in
/-- Fusion with an empty right half is growing the left one, up to the right unitor. -/
theorem patternFuse_unit_right (hf : P.IsFusionNatural hJ)
    (e : DiscEmbeddings P.orientation (r + 1)) (a : A) (T : Fin r → A) :
    DiscValue.unitAt (P.patternUnit hJ hone) _ (Fin.cons a T) ≪≫
        (P.patternDiscValue hJ).cast rfl
          (X' := Fin.cons a (Fin.cons (𝟙_ A) T) ∘ swapFirst r) (DiscTuple.cons_swapFirst _ _ _) ≪≫
        DiscValue.relabelAt (P.patternRelabel hJ (swapFirst r)) _ _ ≪≫
        DiscValue.fuseAt (P.patternFuse hf) e (Fin.cons a (Fin.cons (𝟙_ A) T)) ≪≫
        (P.patternDiscValue hJ).mapIso e (DiscTuple.consIso (ρ_ a) T) =
      (P.patternDiscValue hJ).transportMotion (DiscMotion.grow r (-1) (by simp)) e
        (DiscMotion.grow_neg_one_zero e) (DiscMotion.grow_one (-1) (by simp) e) _ := by
  have hn : ‖(-1 : ℂ)‖ = 1 := by simp
  let p₁ := (DiscConfiguration.pair r).precomp (o := P.orientation)
  let sF := (DiscConfiguration.relabel (swapFirst r)).precomp (o := P.orientation)
  let d₁ := (DiscConfiguration.drop (r + 1)).precomp (o := P.orientation)
  refine P.eq_of_isHalfPlaneRound (f := d₁.comp (sF.comp p₁)) (g := ContinuousMap.id _)
    (((DiscValue.isIsotopyNatural_unitAt (P.patternUnit hJ hone) (Fin.cons a T)).comp
        (sF.comp p₁)).trans
      ((DiscValue.isIsotopyNatural_cast (fun _ => rfl)
          (DiscTuple.cons_swapFirst (𝟙_ A) a T)).trans
        (((DiscValue.isIsotopyNatural_relabelAt (P.patternRelabel hJ (swapFirst r))
            (Fin.cons a (Fin.cons (𝟙_ A) T))).comp p₁).trans
          ((DiscValue.isIsotopyNatural_fuseAt (P.patternFuse hf)
              (Fin.cons a (Fin.cons (𝟙_ A) T))).trans
            (DiscValue.isIsotopyNatural_mapIso (ContinuousMap.id _)
              (DiscTuple.consIso (ρ_ a) T))))))
    (DiscValue.isIsotopyNatural_transportMotion (DiscMotion.grow r (-1) hn)
      (d₁.comp (sF.comp p₁)) (ContinuousMap.id _) DiscMotion.grow_neg_one_zero
      (DiscMotion.grow_one (-1) hn) _)
    (fun e w hw => ?_) e
  have key : ∀ {Z₀ Z₁ Z₁' Z₂ Z₃ Z₄ : (actionMonad am A).Algebra} {i₁ : Z₀ ≅ Z₁} {c : Z₁ = Z₁'}
      {r₁ : Z₁' ≅ Z₂} {i₂ : Z₂ ≅ Z₃} {i₃ : Z₃ ≅ Z₄} {t : Z₀ ≅ Z₄} {u v w}, i₁.hom = u →
      (∃ q, r₁ = eqToIso q) → i₂.hom = v → i₃.hom = w → (∃ q, t.hom = eqToHom q) →
      (∀ q₂, ∃ q, u ≫ eqToHom q₂ ≫ v ≫ w = eqToHom q) →
      i₁ ≪≫ eqToIso c ≪≫ r₁ ≪≫ i₂ ≪≫ i₃ = t := by
    intro _ _ _ _ _ _ _ c _ _ _ _ _ _ _ h₁ hr h₂ h₃ ht h
    obtain ⟨q₁, rfl⟩ := hr
    obtain ⟨q, ht⟩ := ht
    obtain ⟨q', h⟩ := h (c.trans q₁)
    ext1
    simp only [Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc, h₁, h₂, h₃, ht]
    exact h
  exact key (unitAt_patternUnit_hom hJ hone ((DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.pair r).precomp e)) _)
    (relabelAt_patternRelabel hJ _ _ _) (fuseAt_patternFuse_hom hJ hf hw _) rfl
    (DiscValue.transportMotion_eq_eqToHom (V := P.patternDiscValue hJ)
      (DiscMotion.grow r (-1) hn) (DiscMotion.grow_neg_one_zero e)
      (DiscMotion.grow_one (-1) hn e)
      (hw.patternValue_map_grow hJ (-1) hn (DiscMotion.grow_neg_one_zero e)
        (DiscMotion.grow_one (-1) hn e)) _)
    fun q₂ => map_addUnit_mergeListIso_right a T (keyList_pair hw)
      (keyList_key_shadow_swapFirst hw) (keyList_key_shadow_drop _) q₂

end GluingPattern

end Canon

end
