import Canon.Lemmas.SatakeTheory.Existence.Exchange.CommonJoin
import Canon.Lemmas.SatakeTheory.Existence.StepTuples

/-!
# Comparing monoidal functors to the objects over one label

Let `F` be a monoidal functor to the objects over one label that is fully faithful onto the arrows
over one label.  A second such functor `G` whose values are values of `F` factors through `F` up
to isomorphism, by a functor with a natural and associative tensorator.  If both are commutative
over two labels and the joins of two values of `G` are rigid there, it respects the braidings.

## Main definitions and results

* `SatakeTheory.OneLabelFunctor.exists_factorisation`: the functor through which `G` factors.
* `SatakeTheory.OneLabelFunctor.IsTensorator`: its tensorator, with `exists_isTensorator`,
  `IsTensorator.natural`, `IsTensorator.assoc` and `IsTensorator.braiding`.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Functor MonoidalCategory InfinityCat LanglandsStatement FactorisationOperad
open LanglandsTheory.UnitAssociative (steps stepsMap joinFirst joinLast surjective_joinFirst
  surjective_joinLast)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {𝒳 : Type u₃} [Category.{v₃} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {F : OneLabelFunctor C P} {G : OneLabelFunctor D P}

instance {V W : C} (f : V ⟶ W) : P.IsHomLift (𝟙 (steps 1)) (F.toFunctor.map f) :=
  F.isHomLift_map f

instance (V W : C) : P.IsStronglyCocartesian (firstSteps 1) (F.fst V W) :=
  F.isStronglyCocartesian_fst V W

instance (V W : C) : P.IsStronglyCocartesian (lastSteps 1) (F.snd V W) :=
  F.isStronglyCocartesian_snd V W

instance (V W : C) : P.IsStronglyCocartesian (convolveSteps 1) (F.mul V W) :=
  F.isStronglyCocartesian_mul V W

/-- A fully faithful functor is injective on arrows. -/
theorem IsFullyFaithful.map_injective (hF : F.IsFullyFaithful) {V W : C} {f g : V ⟶ W}
    (h : F.toFunctor.map f = F.toFunctor.map g) : f = g :=
  (hF (F.toFunctor.map g) inferInstance).unique h rfl

/-- A fully faithful functor reflects isomorphisms over one label. -/
theorem IsFullyFaithful.exists_iso (hF : F.IsFullyFaithful) {V W : C}
    (x : F.toFunctor.obj V ≅ F.toFunctor.obj W) [P.IsHomLift (𝟙 (steps 1)) x.hom] :
    ∃ e : V ≅ W, F.toFunctor.map e.hom = x.hom := by
  obtain ⟨f, hf, -⟩ := hF x.hom inferInstance
  obtain ⟨g, hg, -⟩ := hF x.inv inferInstance
  exact ⟨⟨f, g, hF.map_injective (by simp [hf, hg]), hF.map_injective (by simp [hf, hg])⟩, hf⟩

/-- **A functor with values among those of a fully faithful one factors through it.** -/
theorem exists_factorisation (hF : F.IsFullyFaithful) (h : ∀ V : D, ∃ (V' : C)
    (θ : F.toFunctor.obj V' ≅ G.toFunctor.obj V), P.IsHomLift (𝟙 (steps 1)) θ.hom) :
    ∃ (T : D ⥤ C) (θ : T ⋙ F.toFunctor ≅ G.toFunctor),
      ∀ V, P.IsHomLift (𝟙 (steps 1)) (θ.hom.app V) := by
  choose T θ hθ using h
  choose t ht _ using fun {V W : D} (f : V ⟶ W) =>
    hF ((θ V).hom ≫ G.toFunctor.map f ≫ (θ W).inv) inferInstance
  exact ⟨{ obj := T
           map := t
           map_id := fun V => hF.map_injective (by simp [ht])
           map_comp := fun f g => hF.map_injective (by simp [ht]) },
    NatIso.ofComponents θ fun f => by simp [ht], hθ⟩

variable (hP : HasTuples P) {T : D ⥤ C} (θ : T ⋙ F.toFunctor ≅ G.toFunctor)
  [∀ V, P.IsHomLift (𝟙 (steps 1)) (θ.hom.app V)]

omit [∀ V, P.IsHomLift (𝟙 (steps 1)) (θ.hom.app V)] in
/-- The comparison is natural. -/
@[reassoc]
theorem map_comp_app {V W : D} (f : V ⟶ W) :
    F.toFunctor.map (T.map f) ≫ θ.hom.app W = θ.hom.app V ≫ G.toFunctor.map f :=
  θ.hom.naturality f

variable (F G) in
/-- The pair of two arrows over one label. -/
theorem exists_pairMap (hP : HasTuples P) {V W : C} {V' W' : D}
    (x : F.toFunctor.obj V ⟶ G.toFunctor.obj V') (y : F.toFunctor.obj W ⟶ G.toFunctor.obj W')
    [P.IsHomLift (𝟙 (steps 1)) x] [P.IsHomLift (𝟙 (steps 1)) y] :
    ∃ h : F.pair V W ⟶ G.pair V' W', P.IsHomLift (𝟙 (steps 2)) h ∧
      h ≫ G.fst V' W' = F.fst V W ≫ x ∧ h ≫ G.snd V' W' = F.snd V W ≫ y :=
  (hP.hasStepTuples.existsUnique_pair (G.fst V' W') (G.snd V' W') (𝟙 (steps 2)) (F.fst V W ≫ x)
    (F.snd V W ≫ y)).exists

/-- The pair of two isomorphisms, followed by a universal arrow, is universal. -/
theorem isStronglyCocartesian_pairMap_comp (hP : HasTuples P) {V W : C} {V' W' : D}
    {x : F.toFunctor.obj V ⟶ G.toFunctor.obj V'} {y : F.toFunctor.obj W ⟶ G.toFunctor.obj W'}
    [P.IsHomLift (𝟙 (steps 1)) x] [P.IsHomLift (𝟙 (steps 1)) y] [IsIso x] [IsIso y]
    {h : F.pair V W ⟶ G.pair V' W'} [P.IsHomLift (𝟙 (steps 2)) h]
    (h₁ : h ≫ G.fst V' W' = F.fst V W ≫ x) (h₂ : h ≫ G.snd V' W' = F.snd V W ≫ y)
    {S : FactorisationOperad.{w}} (f : steps 2 ⟶ S) {Z : 𝒳} (φ : G.pair V' W' ⟶ Z)
    [P.IsStronglyCocartesian f φ] : P.IsStronglyCocartesian f (h ≫ φ) := by
  have : P.IsStronglyCocartesian (𝟙 _ ≫ firstSteps 1) (h ≫ G.fst V' W') := by
    rw [h₁, Category.id_comp, ← Category.comp_id (firstSteps 1)]
    infer_instance
  have : P.IsStronglyCocartesian (𝟙 _ ≫ lastSteps 1) (h ≫ G.snd V' W') := by
    rw [h₂, Category.id_comp, ← Category.comp_id (lastSteps 1)]
    infer_instance
  have := hP.hasStepTuples.isStronglyCocartesian_pair (G.fst V' W') (G.snd V' W') (𝟙 (steps 2)) h
  rw [← Category.id_comp f]
  infer_instance

variable (F) in
/-- The two brackets of three values. -/
theorem exists_brackets (hP : HasTuples P) (U V W : C) :
    ∃ (Z : 𝒳) (a : Z ⟶ F.pair U V) (b : Z ⟶ F.pair V W) (l : Z ⟶ F.pair (U ⊗ V) W)
      (r : Z ⟶ F.pair U (V ⊗ W)), P.IsHomLift (firstSteps 2) a ∧ P.IsHomLift (lastSteps 2) b ∧
      P.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst) l ∧
      P.IsHomLift (stepsMap joinLast surjective_joinLast) r ∧
      a ≫ F.snd U V = b ≫ F.fst V W ∧ l ≫ F.fst (U ⊗ V) W = a ≫ F.mul U V ∧
      l ≫ F.snd (U ⊗ V) W = b ≫ F.snd V W ∧ r ≫ F.fst U (V ⊗ W) = a ≫ F.fst U V ∧
      r ≫ F.snd U (V ⊗ W) = b ≫ F.mul V W := by
  obtain ⟨Z, a, b, ha, hb, hab⟩ := hP.hasStepTuples.exists_triple (F.fst U V) (F.snd U V) (F.fst V W) (F.snd V W)
  have h₁ : P.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ firstSteps 1)
      (a ≫ F.mul U V) := joinFirst_firstSteps ▸ inferInstance
  have h₂ : P.IsStronglyCocartesian (stepsMap joinFirst surjective_joinFirst ≫ lastSteps 1)
      (b ≫ F.snd V W) := joinFirst_lastSteps ▸ inferInstance
  have h₃ : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ firstSteps 1)
      (a ≫ F.fst U V) := joinLast_firstSteps ▸ inferInstance
  have h₄ : P.IsHomLift (stepsMap joinLast surjective_joinLast ≫ lastSteps 1)
      (b ≫ F.mul V W) := joinLast_lastSteps ▸ inferInstance
  obtain ⟨l, ⟨hl, l₁, l₂⟩, -⟩ := hP.hasStepTuples.existsUnique_pair (F.fst (U ⊗ V) W) (F.snd (U ⊗ V) W)
    (stepsMap joinFirst surjective_joinFirst) (a ≫ F.mul U V) (b ≫ F.snd V W)
  obtain ⟨r, ⟨hr, r₁, r₂⟩, -⟩ := hP.hasStepTuples.existsUnique_pair (F.fst U (V ⊗ W)) (F.snd U (V ⊗ W))
    (stepsMap joinLast surjective_joinLast) (a ≫ F.fst U V) (b ≫ F.mul V W)
  rw [← l₁] at h₁
  rw [← l₂] at h₂
  exact ⟨Z, a, b, l, r, inferInstance, inferInstance, hP.hasStepTuples.isStronglyCocartesian_pair
    (F.fst (U ⊗ V) W) (F.snd (U ⊗ V) W) _ l, hr, hab, l₁, l₂, r₁, r₂⟩

/-- Isomorphisms between the tensor product of two images and the image of the tensor product that
are compatible with convolution. -/
def IsTensorator (m : ∀ V W : D, T.obj V ⊗ T.obj W ≅ T.obj (V ⊗ W)) : Prop :=
  ∀ (V W : D) (h : F.pair (T.obj V) (T.obj W) ⟶ G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
    h ≫ G.fst V W = F.fst (T.obj V) (T.obj W) ≫ θ.hom.app V →
    h ≫ G.snd V W = F.snd (T.obj V) (T.obj W) ≫ θ.hom.app W →
    h ≫ G.mul V W =
      F.mul (T.obj V) (T.obj W) ≫ F.toFunctor.map (m V W).hom ≫ θ.hom.app (V ⊗ W)

include hP

/-- The functor through which another one factors has a tensorator. -/
theorem exists_isTensorator (hF : F.IsFullyFaithful) :
    ∃ m : ∀ V W : D, T.obj V ⊗ T.obj W ≅ T.obj (V ⊗ W), IsTensorator θ m := by
  suffices H : ∀ V W : D, ∃ m : T.obj V ⊗ T.obj W ≅ T.obj (V ⊗ W),
      ∀ (h : F.pair (T.obj V) (T.obj W) ⟶ G.pair V W) [P.IsHomLift (𝟙 (steps 2)) h],
      h ≫ G.fst V W = F.fst (T.obj V) (T.obj W) ≫ θ.hom.app V →
      h ≫ G.snd V W = F.snd (T.obj V) (T.obj W) ≫ θ.hom.app W →
      h ≫ G.mul V W =
        F.mul (T.obj V) (T.obj W) ≫ F.toFunctor.map m.hom ≫ θ.hom.app (V ⊗ W) by
    choose m hm using H
    exact ⟨m, hm⟩
  intro V W
  obtain ⟨h, hh, h₁, h₂⟩ := F.exists_pairMap G hP (θ.hom.app V) (θ.hom.app W)
  have := isStronglyCocartesian_pairMap_comp hP h₁ h₂ (convolveSteps 1) (G.mul V W)
  let x := IsCocartesian.codomainUniqueUpToIso P (convolveSteps 1) (F.mul (T.obj V) (T.obj W))
    (h ≫ G.mul V W)
  have hx : P.IsHomLift (𝟙 (steps 1)) x.hom :=
    IsCocartesian.map_isHomLift P (convolveSteps 1) (F.mul (T.obj V) (T.obj W)) (h ≫ G.mul V W)
  have : P.IsHomLift (𝟙 (steps 1)) (θ.app (V ⊗ W)).hom :=
    inferInstanceAs (P.IsHomLift (𝟙 (steps 1)) (θ.hom.app (V ⊗ W)))
  have : P.IsHomLift (𝟙 (steps 1)) (x ≪≫ (θ.app (V ⊗ W)).symm).hom := by
    rw [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  obtain ⟨m, hm⟩ := hF.exists_iso (x ≪≫ (θ.app (V ⊗ W)).symm)
  refine ⟨m, fun h' _ h₁' h₂' => ?_⟩
  obtain rfl : h' = h := pair_ext hP (h₁'.trans h₁.symm) (h₂'.trans h₂.symm)
  rw [hm]
  simp [x, IsCocartesian.codomainUniqueUpToIso]

variable {θ} {m : ∀ V W : D, T.obj V ⊗ T.obj W ≅ T.obj (V ⊗ W)} (hm : IsTensorator θ m)
  (hF : F.IsFullyFaithful)

include hm hF

/-- **Tensorators are natural.** -/
theorem IsTensorator.natural {V V' W W' : D} (f : V ⟶ V') (g : W ⟶ W') :
    (T.map f ⊗ₘ T.map g) ≫ (m V' W').hom = (m V W).hom ≫ T.map (f ⊗ₘ g) := by
  obtain ⟨h, _, h₁, h₂⟩ := F.exists_pairMap G hP (θ.hom.app V) (θ.hom.app W)
  obtain ⟨h', _, h₁', h₂'⟩ := F.exists_pairMap G hP (θ.hom.app V') (θ.hom.app W')
  obtain ⟨a, _, a₁, a₂⟩ := F.exists_pairMap F hP (F.toFunctor.map (T.map f))
    (F.toFunctor.map (T.map g))
  obtain ⟨b, _, b₁, b₂⟩ := G.exists_pairMap G hP (G.toFunctor.map f) (G.toFunctor.map g)
  have hab : a ≫ h' = h ≫ b := pair_ext hP
    (by simp [h₁', b₁, reassoc_of% a₁, reassoc_of% h₁, map_comp_app])
    (by simp [h₂', b₂, reassoc_of% a₂, reassoc_of% h₂, map_comp_app])
  refine hF.map_injective ((cancel_mono (θ.hom.app (V' ⊗ W'))).1 ?_)
  refine IsStronglyCocartesian.ext P (convolveSteps 1) (F.mul (T.obj V) (T.obj W)) (𝟙 (steps 1)) ?_
  calc _ = a ≫ h' ≫ G.mul V' W' := by
        rw [hm V' W' h' h₁' h₂', reassoc_of% F.mul_natural _ _ a a₁ a₂, F.toFunctor.map_comp,
          Category.assoc]
    _ = _ := by
        rw [reassoc_of% hab, G.mul_natural f g b b₁ b₂, reassoc_of% hm V W h h₁ h₂]
        simp [map_comp_app]

/-- **Tensorators are associative.** -/
theorem IsTensorator.assoc (U V W : D) :
    (m U V).hom ▷ T.obj W ≫ (m (U ⊗ V) W).hom ≫ T.map (α_ U V W).hom =
      (α_ (T.obj U) (T.obj V) (T.obj W)).hom ≫ T.obj U ◁ (m V W).hom ≫ (m U (V ⊗ W)).hom := by
  obtain ⟨Z, a, b, l, r, _, _, _, _, hab, l₁, l₂, r₁, r₂⟩ :=
    F.exists_brackets hP (T.obj U) (T.obj V) (T.obj W)
  have hF₁ := F.mul_assoc a b l r hab l₁ l₂ r₁ r₂
  obtain ⟨x, _, x₁, x₂⟩ := F.exists_pairMap G hP (θ.hom.app U) (θ.hom.app V)
  obtain ⟨y, _, y₁, y₂⟩ := F.exists_pairMap G hP (θ.hom.app V) (θ.hom.app W)
  obtain ⟨z, _, z₁, z₂⟩ := F.exists_pairMap G hP (θ.hom.app (U ⊗ V)) (θ.hom.app W)
  obtain ⟨t, _, t₁, t₂⟩ := F.exists_pairMap G hP (θ.hom.app U) (θ.hom.app (V ⊗ W))
  obtain ⟨c, _, c₁, c₂⟩ := F.exists_pairMap F hP (F.toFunctor.map (m U V).hom)
    (F.toFunctor.map (𝟙 (T.obj W)))
  obtain ⟨d, _, d₁, d₂⟩ := F.exists_pairMap F hP (F.toFunctor.map (𝟙 (T.obj U)))
    (F.toFunctor.map (m V W).hom)
  have hG₁ := G.mul_assoc (a ≫ x) (b ≫ y) (l ≫ c ≫ z) (r ≫ d ≫ t)
    (by simp [x₂, y₁, reassoc_of% hab])
    (by simp [z₁, reassoc_of% c₁, reassoc_of% l₁, hm U V x x₁ x₂])
    (by simp [z₂, reassoc_of% c₂, reassoc_of% l₂, y₂])
    (by simp [t₁, reassoc_of% d₁, reassoc_of% r₁, x₁])
    (by simp [t₂, reassoc_of% d₂, reassoc_of% r₂, hm V W y y₁ y₂])
  refine hF.map_injective ((cancel_mono (θ.hom.app (U ⊗ V ⊗ W))).1 ?_)
  refine IsStronglyCocartesian.ext P (stepsMap joinFirst surjective_joinFirst ≫ convolveSteps 1)
    (l ≫ F.mul (T.obj U ⊗ T.obj V) (T.obj W)) (𝟙 (steps 1)) ?_
  have hc := F.mul_natural _ _ c c₁ c₂
  have hd := F.mul_natural _ _ d d₁ d₂
  have hz := hm _ _ z z₁ z₂
  have ht := hm _ _ t t₁ t₂
  simp only [Category.assoc, reassoc_of% hz, ht, reassoc_of% hc, reassoc_of% hd, ← map_comp_app]
    at hG₁
  rw [← reassoc_of% hF₁] at hG₁
  simpa using hG₁

/-- **Tensorators respect the braidings.** -/
theorem IsTensorator.braiding [BraidedCategory C] [BraidedCategory D] (hFe : F.IsExchanged)
    (hGe : G.IsExchanged) (hG : G.IsRigid) (V W : D) :
    (m V W).hom ≫ T.map (β_ V W).hom = (β_ (T.obj V) (T.obj W)).hom ≫ (m W V).hom := by
  obtain ⟨s, _, s₁, s₂⟩ := exists_swap (F := F) hP (T.obj V) (T.obj W)
  obtain ⟨t, _, t₁, t₂⟩ := exists_swap (F := G) hP V W
  obtain ⟨J, J', a, a', ρ, δ, _, _, _, _, haρ, haδ, haδ'⟩ := hFe _ _ s s₁ s₂
  obtain ⟨K, K', b, b', σ, ε, _, _, _, _, hbσ, hbε, hbε'⟩ := hGe _ _ t t₁ t₂
  obtain ⟨x, _, x₁, x₂⟩ := F.exists_pairMap G hP (θ.hom.app V) (θ.hom.app W)
  obtain ⟨y, _, y₁, y₂⟩ := F.exists_pairMap G hP (θ.hom.app W) (θ.hom.app V)
  have hst : s ≫ y = x ≫ t := pair_ext hP
    (by simp [y₁, reassoc_of% s₁, t₁, x₂]) (by simp [y₂, reassoc_of% s₂, t₂, x₁])
  have := isStronglyCocartesian_pairMap_comp hP x₁ x₂ (joinSteps 1 (Equiv.refl _)) b
  let j := IsCocartesian.codomainUniqueUpToIso P (joinSteps 1 (Equiv.refl _)) a (x ≫ b)
  have hj : P.IsHomLift (𝟙 (single (FactorisationColour.whole 1 true))) j.hom :=
    IsCocartesian.map_isHomLift P (joinSteps 1 (Equiv.refl _)) a (x ≫ b)
  have haj : a ≫ j.hom = x ≫ b := IsCocartesian.fac P (joinSteps 1 (Equiv.refl _)) a (x ≫ b)
  obtain ⟨j', ⟨hj', haj'⟩, -⟩ := IsCocartesian.universal_property (p := P)
    (f := joinSteps 1 (Equiv.swap 0 1)) (φ := a') (x ≫ b')
  obtain ⟨k, ⟨hk, hρk⟩, -⟩ := IsCocartesian.universal_property (p := P)
    (f := separateLabels 1) (φ := ρ) (j.hom ≫ σ)
  obtain ⟨k', ⟨hk', hρk'⟩, -⟩ := IsCocartesian.universal_property (p := P)
    (f := separateLabels 1) (φ := ρ) (j' ≫ σ)
  obtain rfl : k = k' := by
    refine IsStronglyCocartesian.ext P (joinSteps 1 (Equiv.refl _) ≫ separateLabels 1) (a ≫ ρ)
      (𝟙 _) ?_
    rw [Category.assoc, hρk, reassoc_of% haj, hbσ, ← reassoc_of% haj', ← hρk', ← Category.assoc,
      haρ]
  obtain rfl : j' = j.hom := by
    have := (hG (o := Equiv.refl _) (o' := Equiv.refl _) b b σ inferInstance inferInstance
      inferInstance σ inferInstance).unique (y₁ := j.inv ≫ j') (y₂ := 𝟙 K)
      ⟨inferInstance, by rw [Category.assoc, ← hρk', hρk, Iso.inv_hom_id_assoc]⟩
      ⟨IsHomLift.id (IsHomLift.codomain_eq P (joinSteps 1 (Equiv.refl _)) b), Category.id_comp σ⟩
    rwa [Iso.inv_comp_eq, Category.comp_id] at this
  have hjε : j.hom ≫ ε = δ ≫ F.toFunctor.map (m V W).hom ≫ θ.hom.app (V ⊗ W) := by
    refine IsStronglyCocartesian.ext P (joinSteps 1 (Equiv.refl _)) a (mergeLabels 1) ?_
    rw [reassoc_of% haj, hbε, hm V W x x₁ x₂, reassoc_of% haδ]
  refine hF.map_injective ((cancel_mono (θ.hom.app (W ⊗ V))).1 ?_)
  refine IsStronglyCocartesian.ext P (joinSteps 1 (Equiv.swap 0 1) ≫ mergeLabels 1) (a' ≫ δ)
    (𝟙 (steps 1)) ?_
  calc _ = a' ≫ j.hom ≫ ε ≫ G.toFunctor.map (β_ V W).hom := by
        rw [reassoc_of% hjε, ← map_comp_app]
        simp
    _ = s ≫ F.mul (T.obj W) (T.obj V) ≫ F.toFunctor.map (m W V).hom ≫ θ.hom.app (W ⊗ V) := by
        rw [reassoc_of% haj', hbε', ← reassoc_of% hst, hm W V y y₁ y₂]
    _ = _ := by
        rw [← reassoc_of% haδ']
        simp

end SatakeTheory.OneLabelFunctor
