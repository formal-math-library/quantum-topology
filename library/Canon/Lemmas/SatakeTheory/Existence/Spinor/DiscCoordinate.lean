import Canon.Lemmas.SatakeTheory.Existence.Spinor.CurveCoordinate
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction

/-!
# Coordinates of the curve on discs

On the disc around one moving point of a curve, in an affine open with a coordinate, the coordinate
less its value at the point generates the ideal of the graph.

## Main results

* `SatakeTheory.curveValue_sub_mem`: functions less their values vanish on the graph.
* `SatakeTheory.graphsFunctionsIdeal_eq_span_coordinate`: the generator.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands ClassicalLanglands.CurveBridge LanglandsStatement LanglandsSpectral
open LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory

/-- A function generates the kernel of a retraction modulo its square, when derivations are
determined by their value at the function. -/
theorem le_span_sup_sq {k A B F R : Type u} [CommRing k] [CommRing A] [CommRing B] [CommRing F]
    [CommRing R] {κ : k →+* A} {κ' : k →+* R} {α : A →+* B} {β : R →+* B} {σ : B →+* F}
    {π : F →+* R} (hk : α.comp κ = β.comp κ')
    (hext : ∀ (Q : Type u) [CommRing Q] (φ ψ : B →+* Q),
      φ.comp α = ψ.comp α → φ.comp β = ψ.comp β → φ = ψ)
    (hπ : ∀ r, π (σ (β r)) = r) (hσ : ∀ s, ∃ b, s - σ b ∈ RingHom.ker π ^ 2) {t : A}
    (ht : ∀ (Q : Type u) [AddCommGroup Q] [Module A Q] (d : A →+ Q),
      (∀ a b, d (a * b) = a • d b + b • d a) → (∀ c, d (κ c) = 0) → d t = 0 → ∀ a, d a = 0) :
    RingHom.ker π ≤ Ideal.span {σ (α t) - σ (β (π (σ (α t))))} ⊔ RingHom.ker π ^ 2 := by
  set N := Ideal.span {σ (α t) - σ (β (π (σ (α t))))} ⊔ RingHom.ker π ^ 2
  let mk := Ideal.Quotient.mk N
  have hI : ∀ b, σ b - σ (β (π (σ b))) ∈ RingHom.ker π := fun b => by
    rw [RingHom.mem_ker, map_sub, hπ, sub_self]
  have key : mk.comp σ = (mk.comp (σ.comp β)).comp (π.comp σ) := by
    refine hext _ _ _ (RingHom.ext fun a => sub_eq_zero.1 ?_) (RingHom.ext fun r => ?_)
    · let _ : Module A (F ⧸ N) := Module.compHom _ (mk.comp (σ.comp α))
      let d : A →+ F ⧸ N := (mk.comp (σ.comp α)).toAddMonoidHom -
        ((mk.comp (σ.comp β)).comp (π.comp (σ.comp α))).toAddMonoidHom
      have hd : ∀ a, d a = mk (σ (α a) - σ (β (π (σ (α a))))) := fun a => (map_sub mk _ _).symm
      refine ht (F ⧸ N) d (fun a b => ?_) (fun c => ?_) ?_ a
      · have h0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right
          (pow_two (RingHom.ker π) ▸ Ideal.mul_mem_mul (hI (α a)) (hI (α b))) : _ ∈ N)
        change d (a * b) = mk (σ (α a)) * d b + mk (σ (α b)) * d a
        rw [hd, hd, hd, ← map_mul, ← map_mul, ← map_add, ← sub_eq_zero, ← map_sub, ← neg_eq_zero,
          ← map_neg, ← h0]
        congr 1
        simp only [map_mul]
        ring
      · rw [hd, show α (κ c) = β (κ' c) from RingHom.congr_fun hk c, hπ, sub_self, map_zero]
      · rw [hd]
        exact Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
    · simp [hπ]
  intro s hs
  obtain ⟨b, hb⟩ := hσ s
  have h1 : π (σ b) = 0 := by
    have := Ideal.pow_le_self two_ne_zero hb
    rwa [RingHom.mem_ker, map_sub, RingHom.mem_ker.1 hs, zero_sub, neg_eq_zero] at this
  have h2 : mk (σ b) = 0 := by
    have := RingHom.congr_fun key b
    simpa [h1] using this
  rw [← sub_add_cancel s (σ b)]
  exact add_mem (Ideal.mem_sup_right hb) (Ideal.Quotient.eq_zero_iff_mem.1 h2)

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : PuncturedDiscData X}
  {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}

/-- The disc over the product, as a map of rings. -/
abbrev productToDisc (i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom)
    {W : (pullback X.hom (testScheme D.algebra).hom).Opens} (hW : ⊤ ≤ i ⁻¹ᵁ W) :
    Γ(pullback X.hom (testScheme D.algebra).hom, W) →+* (functionsFunctor.obj D : Type u) :=
  (toPuncturedAt D.tuple D.puncturedLabels).hom.comp
    (i.appLE W ⊤ hW ≫ (Scheme.ΓSpecIso (discRing D.tuple)).hom).hom

/-- Functions on the curve. -/
theorem productToDisc_fst (hi : IsDiscInclusion D.tuple i)
    (e : discCurvePoint D = (PuncturedDiscData.toDisc hi ≫ discTupleOverι i) ≫ fst X _)
    {V : X.left.Opens} (hV : ⊤ ≤ (discCurvePoint D).left ⁻¹ᵁ V)
    (hW : ⊤ ≤ i ⁻¹ᵁ (pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V)) (a : Γ(X.left, V)) :
    productToDisc i hW ((pullback.fst X.hom (testScheme D.algebra).hom).app V a) =
      curveValue (discCurvePoint D) hV a := by
  have h₁ : (discCurvePoint D).left = Spec.map (toPuncturedAt D.tuple D.puncturedLabels) ≫ i ≫
      pullback.fst X.hom (testScheme D.algebra).hom := by
    rw [e, Over.comp_left, Over.comp_left, toDisc_left_eq, Category.assoc]
    rfl
  have h₂ : (discCurvePoint D).left.appLE V ⊤ hV =
      (pullback.fst X.hom (testScheme D.algebra).hom).app V ≫ i.appLE _ ⊤ hW ≫
        (Spec.map (toPuncturedAt D.tuple D.puncturedLabels)).appTop := by
    simp only [h₁, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
      Category.assoc]
    rfl
  have h₃ := Scheme.ΓSpecIso_naturality (toPuncturedAt D.tuple D.puncturedLabels)
  refine Eq.trans ?_ (congrArg (fun ψ => (Scheme.ΓSpecIso _).hom.hom (ψ.hom a)) h₂).symm
  exact (congrArg (fun ψ => ψ.hom ((i.appLE _ ⊤ hW).hom
    ((pullback.fst X.hom (testScheme D.algebra).hom).app V a))) h₃).symm

omit [IsAlgClosed k] in
/-- Functions of the parameters. -/
theorem productToDisc_snd (hi : IsDiscInclusion D.tuple i)
    {W : (pullback X.hom (testScheme D.algebra).hom).Opens} (hW : ⊤ ≤ i ⁻¹ᵁ W) (r : D.algebra) :
    productToDisc i hW ((pullback.snd X.hom (testScheme D.algebra).hom).appLE ⊤ W (by simp)
      ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv r)) = D.baseHom r := by
  rw [baseHom_eq hi]
  refine congrArg (toPuncturedAt D.tuple D.puncturedLabels).hom ?_
  have h₁ : (pullback.snd X.hom (testScheme D.algebra).hom).appLE ⊤ W (by simp) ≫ i.appLE W ⊤ hW =
      (Spec.map (CommRingCat.ofHom (discParamMap (R := D.algebra) i))).appTop := by
    simp only [SpecMap_discParamMap, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE,
      Scheme.Hom.appLE_comp_appLE]
    rfl
  have h₂ := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (discParamMap (R := D.algebra) i))
  refine (congrArg (fun ψ => (Scheme.ΓSpecIso (discRing D.tuple)).hom.hom
    (ψ.hom ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv r))) h₁).trans ?_
  refine (congrArg (fun ψ => ψ.hom ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv r))
    h₂).trans ?_
  refine congrArg (discParamMap (R := D.algebra) i) ?_
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv_hom_id r

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Maps from the functions on an open of the product are determined by the two factors. -/
theorem ringHom_ext_product {S : Over (Spec (CommRingCat.of k))} [IsAffine S.left]
    {V : X.left.Opens} (hV : IsAffineOpen V) {Q : Type u} [CommRing Q]
    {φ ψ : Γ(pullback X.hom S.hom, pullback.fst X.hom S.hom ⁻¹ᵁ V) →+* Q}
    (h₁ : ∀ a, φ ((pullback.fst X.hom S.hom).app V a) = ψ ((pullback.fst X.hom S.hom).app V a))
    (h₂ : ∀ r, φ ((pullback.snd X.hom S.hom).appLE ⊤ _ (by simp) r) =
      ψ ((pullback.snd X.hom S.hom).appLE ⊤ _ (by simp) r)) : φ = ψ := by
  have hUY : pullback.fst X.hom S.hom ⁻¹ᵁ V =
      pullback.fst X.hom S.hom ⁻¹ᵁ V ⊓ pullback.snd X.hom S.hom ⁻¹ᵁ ⊤ := by simp
  have H := (isIso_pushoutSection_iff (IsPullback.of_hasPullback X.hom S.hom) (US := ⊤) (UT := ⊤)
    (UX := V) le_top le_top hUY).1 (isIso_pushoutSection_of_isAffineOpen _ _ _ _
      (isAffineOpen_top _) (isAffineOpen_top _) hV)
  have h : CommRingCat.ofHom φ = CommRingCat.ofHom ψ := by
    refine H.hom_ext (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
      (CommRingCat.hom_ext (RingHom.ext fun r => h₂ r))
    have := h₁ a
    rw [Scheme.Hom.app_eq_appLE] at this
    exact this
  exact congrArg CommRingCat.Hom.hom h

/-- The functions of the curve have their values at the point on the graph. -/
theorem curveValue_sub_mem (hone : D.points.card = 1) {q : testScheme D.algebra ⟶ X}
    (hq : q ∈ D.points) {V : X.left.Opens} (hVa : IsAffineOpen V) (h : ⊤ ≤ q.left ⁻¹ᵁ V)
    (h' : ⊤ ≤ (discCurvePoint D).left ⁻¹ᵁ V) (a : Γ(X.left, V)) :
    curveValue (discCurvePoint D) h' a - D.baseHom (curveValue q h a) ∈ graphsFunctionsIdeal D := by
  obtain ⟨i, hi, e⟩ := exists_discCurvePoint_eq D
  have hs : Subsingleton {p // p ∈ D.points} :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_coe, hone])
  have hsupp := support_graphsIdeal_subset (D := D) (V := V) fun p hp => by
    obtain rfl : p = q := congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : {p // p ∈ D.points})
      ⟨q, hq⟩)
    exact h
  have hW := hi.top_le_preimage _ hsupp
  have : IsAffineHom (pullback.fst X.hom (testScheme D.algebra).hom) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  let W : (pullback X.hom (testScheme D.algebra).hom).affineOpens :=
    ⟨pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V, hVa.preimage _⟩
  rw [← productToDisc_fst hi e h' hW a, ← productToDisc_snd hi hW, ← map_sub]
  refine Ideal.mem_map_of_mem _ ?_
  refine (hi.comap_discKer W hsupp hW 0).ge ?_
  have := isClosedImmersion_graph q
  rw [zero_add, pow_one, graphsIdeal, Fintype.prod_subsingleton _ ⟨q, hq⟩, Scheme.Hom.ker_apply,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  set γ : (testScheme D.algebra).left ⟶ pullback X.hom (testScheme D.algebra).hom :=
    pullback.lift q.left (𝟙 _) (by simp)
  have h₁ : (pullback.fst X.hom (testScheme D.algebra).hom).app V ≫
      γ.app (pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V) =
      q.left.appLE V ⊤ h ≫ (pullback.snd X.hom (testScheme D.algebra).hom).appLE ⊤ _ (by simp) ≫
        γ.app (pullback.fst X.hom (testScheme D.algebra).hom ⁻¹ᵁ V) := by
    simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, γ, pullback.lift_fst,
      pullback.lift_snd, Category.id_comp]
  have h₂ : (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv (curveValue q h a) =
    q.left.appLE V ⊤ h a := ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _
  rw [h₂]
  exact ConcreteCategory.congr_hom h₁ a

/-- **A coordinate of the curve less its value at the point generates the ideal of the graph.** -/
theorem graphsFunctionsIdeal_eq_span_coordinate (hD : D.punctured = ∅) (hone : D.points.card = 1)
    {q : testScheme D.algebra ⟶ X} (hq : q ∈ D.points) {V : X.left.Opens} (hVa : IsAffineOpen V)
    (h : ⊤ ≤ q.left ⁻¹ᵁ V) (h' : ⊤ ≤ (discCurvePoint D).left ⁻¹ᵁ V) {t : Γ(X.left, V)}
    (ht : IsCoordinate X.hom t) :
    graphsFunctionsIdeal D =
      Ideal.span {curveValue (discCurvePoint D) h' t - D.baseHom (curveValue q h t)} := by
  obtain ⟨i, hi, e⟩ := exists_discCurvePoint_eq D
  have hs : Subsingleton {p // p ∈ D.points} :=
    Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_coe, hone])
  have hsupp := support_graphsIdeal_subset (D := D) (V := V) fun p hp => by
    obtain rfl : p = q := congrArg Subtype.val (Subsingleton.elim (⟨p, hp⟩ : {p // p ∈ D.points})
      ⟨q, hq⟩)
    exact h
  have hW := hi.top_le_preimage _ hsupp
  obtain ⟨π, hπ, -⟩ := exists_retraction_disc hD hone
  have hker : RingHom.ker π.toRingHom = graphsFunctionsIdeal D := Ideal.ext fun s => hπ s
  have hval : ∀ a, π (curveValue (discCurvePoint D) h' a) = curveValue q h a := fun a => by
    have := (hπ _).2 (curveValue_sub_mem hone hq hVa h h' a)
    rw [map_sub, sub_eq_zero] at this
    exact this.trans (π.commutes _)
  have hmem := curveValue_sub_mem hone hq hVa h h' t
  refine eq_span_singleton_of_le_sup_sq hmem ?_ (graphsFunctionsIdeal_le_jacobson hD) ?_
  · exact (fg_discKer_zero D.tuple).map _
  have key := le_span_sup_sq (κ := constants X.hom V) (κ' := algebraMap k D.algebra)
    (α := ((pullback.fst X.hom (testScheme D.algebra).hom).app V).hom)
    (β := ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv ≫
      (pullback.snd X.hom (testScheme D.algebra).hom).appLE ⊤ _ (by simp)).hom)
    (σ := productToDisc i hW) (π := π.toRingHom) (t := t) ?_ ?_ ?_ ?_ ?_
  · rw [hker] at key
    have e₁ := productToDisc_fst hi e h' hW t
    have e₂ : π.toRingHom (curveValue (discCurvePoint D) h' t) = curveValue q h t := hval t
    have e₃ := productToDisc_snd hi hW (curveValue q h t)
    rw [e₁, e₂] at key
    exact e₃ ▸ key
  · have h₁ := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k D.algebra))
    have h₂ : (X.hom.appTop ≫ X.left.presheaf.map (homOfLE le_top).op) ≫
        (pullback.fst X.hom (testScheme D.algebra).hom).app V =
          (testScheme D.algebra).hom.appTop ≫
            (pullback.snd X.hom (testScheme D.algebra).hom).appLE ⊤ _ (by simp) := by
      simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE,
        Scheme.Hom.appLE_map, pullback.condition]
      exact (Scheme.Hom.appLE_comp_appLE ..).symm
    refine RingHom.ext fun c => ?_
    refine (ConcreteCategory.congr_hom h₂ ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)).trans ?_
    exact congrArg ((pullback.snd X.hom (testScheme D.algebra).hom).appLE ⊤ _ (by simp))
      (ConcreteCategory.congr_hom h₁ c).symm
  · intro Q _ φ ψ h₁ h₂
    refine ringHom_ext_product hVa (RingHom.congr_fun h₁) fun r => ?_
    have := RingHom.congr_fun h₂ ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).hom r)
    have hr : (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv
        ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).hom r) = r :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id _
    simp only [RingHom.comp_apply, CommRingCat.hom_comp] at this
    rwa [hr] at this
  · intro r
    exact (congrArg π.toRingHom (productToDisc_snd hi hW r)).trans (π.commutes r)
  · intro s
    have : IsAffineHom (pullback.fst X.hom (testScheme D.algebra).hom) :=
      MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
    obtain ⟨r, rfl⟩ := (bijective_toPuncturedAt hD).2 s
    obtain ⟨b, hb⟩ := hi.exists_sub_mem ⟨_, hVa.preimage _⟩ hsupp hW 1 r
    refine ⟨b, ?_⟩
    rw [discKer_eq_pow, one_add_one_eq_two] at hb
    have := Ideal.mem_map_of_mem (toPuncturedAt D.tuple D.puncturedLabels).hom hb
    rw [Ideal.map_pow, map_sub] at this
    rw [hker]
    exact this
  · exact fun Q _ _ d hd hk h0 => ht.eq_zero hd hk h0

end SatakeTheory
