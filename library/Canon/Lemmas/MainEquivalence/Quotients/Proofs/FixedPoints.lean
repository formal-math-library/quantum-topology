import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Lemmas.MainEquivalence.DegreeParts.KeptInvariants
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient
import Canon.Lemmas.SatakeTheory.Existence.Values.Purity.SupportedGenerators

/-!
# Universal invariant arrows at a fixed point

Let a scheme be finite over another one with a finite group acting, and let a geometric point be the
only one above its image.  If the group acts trivially on the fibre of a sheaf at this point, the
universal invariant arrow from the sheaf to a crystal on the quotient is an isomorphism there.

## Main results

* `SatakeTheory.MainEquivalence.isIso_schemeInverse_map_of_isFinite`: direct images at such a point.
* `SatakeTheory.MainEquivalence.isIso_colourPullback_map_of_fixed`: universal invariant arrows.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry Opposite LanglandsTheory LanglandsSpectral
open DerivedGeometry.Prestack (schemeDeRham sheafPullback)

namespace SatakeTheory.MainEquivalence

section Abstract

/-- A universal arrow to a value of an equivalence is an isomorphism. -/
private theorem isIso_of_universal {A B : Type*} [Category* A] [Category* B] {G : A ⥤ B}
    [G.IsEquivalence] {M : B} {N : A} {η : M ⟶ G.obj N} (h : G.IsUniversalArrowTo η) :
    IsIso η := by
  let i := G.objObjPreimageIso M
  obtain ⟨φ, hφ⟩ := (h _).2 i.inv
  replace hφ : η ≫ G.map φ = i.inv := hφ
  refine ⟨G.map φ ≫ i.hom, by rw [reassoc_of% hφ, i.inv_hom_id], ?_⟩
  obtain ⟨ψ, hψ⟩ := G.map_surjective ((G.map φ ≫ i.hom) ≫ η)
  rw [← hψ, (h _).1 (a₁ := ψ) (a₂ := 𝟙 N) ?_, G.map_id]
  simp only [hψ, G.map_id, Category.comp_id]
  rw [Category.assoc, reassoc_of% hφ, i.inv_hom_id_assoc]

/-- If equal functors are the components of an equivalence to a product, they are fully faithful. -/
private theorem full_and_faithful_of_pi' {C D I : Type*} [Category* C] [Category* D] {F : I → C ⥤ D}
    {F₀ : C ⥤ D} (h : ∀ i, F i = F₀) (i₀ : I) (hF : (Functor.pi' F).IsEquivalence) :
    F₀.Full ∧ F₀.Faithful := by
  obtain rfl : F = fun _ => F₀ := funext h
  refine ⟨⟨fun {X Y} g => ?_⟩, ⟨fun {X Y} f f' hf => (Functor.pi' fun _ : I => F₀).map_injective
    (funext fun _ => hf)⟩⟩
  obtain ⟨f, hf⟩ := (Functor.pi' fun _ : I => F₀).map_surjective (X := X) (Y := Y) fun _ => g
  exact ⟨f, congrFun hf i₀⟩

/-- Isomorphisms along functors that compose. -/
private theorem isIso_map_comp {A B C : Type*} [Category* A] [Category* B] [Category* C] {F : A ⥤ B}
    {G : B ⥤ C} {J : A ⥤ C} (h : F ⋙ G = J) {X Y : A} (f : X ⟶ Y) (hf : IsIso (G.map (F.map f))) :
    IsIso (J.map f) := by
  subst h
  exact hf

/-- Universal arrows to a composite with a fully faithful functor. -/
private theorem universal_of_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ B} {θ : B ⥤ C} [θ.Full] [θ.Faithful] {R : A ⥤ C} (h : F ⋙ θ = R) {M : B} {N : A}
    {η : M ⟶ F.obj N} (hη : F.IsUniversalArrowTo η) {c : C} (i : c ≅ θ.obj M) :
    R.IsUniversalArrowTo (i.hom ≫ restrictArrow θ h η) := by
  subst h
  refine (Functor.IsUniversalArrowTo.precomp_iff i.hom _).2 fun W => ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    (Function.Bijective.comp ⟨θ.map_injective, θ.map_surjective⟩ (hη W))
  simp [restrictArrow]

/-- Universal arrows at a section of a map. -/
private theorem isIso_map_of_universal {A B : Type*} [Category* A] [Category* B] {G : A ⥤ B}
    {t : B ⥤ A} (ht : t.Full ∧ t.Faithful) (h : G ⋙ t = 𝟭 A) {M : B} {N : A} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) : IsIso (t.map η) := by
  have := ht.1
  have := ht.2
  have : t.EssSurj := ⟨fun X => ⟨G.obj X, ⟨eqToIso (Functor.congr_obj h X)⟩⟩⟩
  have : t.IsEquivalence := {}
  have : (G ⋙ t).IsEquivalence := h ▸ inferInstanceAs (𝟭 A).IsEquivalence
  have : G.IsEquivalence := Functor.isEquivalence_of_comp_right G t
  have := isIso_of_universal hη
  infer_instance

variable {A A₁ B C C₁ H : Type*} [Category* A] [Category* A₁] [Category* B] [Category* C]
  [Category* C₁] [Group H] [Finite H] {P : A ⥤ B} {θ : B ⥤ C} [θ.IsEquivalence] {R : A ⥤ C}
  (hR : P ⋙ θ = R) {X : B ⥤ A₁} {R₁ : A₁ ⥤ C₁} [R₁.IsEquivalence] {t : C ⥤ C₁}
  (ht : X ⋙ R₁ = θ ⋙ t) {F : A ⥤ A₁} (hF : P ⋙ X = F)

include hR ht hF in
/-- A universal invariant arrow becomes an isomorphism if universal arrows do and the action becomes
trivial. -/
private theorem isIso_map_of_invariant [Preadditive A] [IsIdempotentComplete A]
    [Limits.HasColimitsOfShape (Discrete Unit) A] [Preadditive A₁] [F.Additive]
    [Limits.PreservesColimitsOfShape (Discrete Unit) F]
    (hA : ∀ n : ℕ, n ≠ 0 → ∀ X : A, IsIso (n • 𝟙 X))
    (hP : ∀ M : B, ∃ (G : A) (u : M ⟶ P.obj G), P.IsUniversalArrowTo u ∧ IsIso (X.map u)) {c : C}
    {a : ArrowAction R c H} (ha : ∀ σ {Y} (x : c ⟶ R.obj Y), t.map (a.act σ x) = t.map x) {N : A}
    {κ : c ⟶ R.obj N} (hκ : IsUniversalInvariant (fun _ : Unit => a) fun _ => κ) :
    IsIso (t.map κ) := by
  subst hR hF
  have w : (P ⋙ θ) ⋙ t = (P ⋙ X) ⋙ R₁ := by rw [Functor.assoc, ← ht, Functor.assoc]
  obtain ⟨G, u, hu, _⟩ := hP (θ.objPreimage c)
  have hv := universal_of_comp rfl hu (θ.objObjPreimageIso c).symm
  have hi : IsIso ((θ ⋙ t).map u) := ht ▸ inferInstanceAs (IsIso (R₁.map (X.map u)))
  generalize hv' : (θ.objObjPreimageIso c).symm.hom ≫ restrictArrow θ rfl u = v at hv
  have : IsIso (t.map v) := by
    have : IsIso (t.map (θ.map u)) := hi
    rw [← hv', restrictArrow]
    simp only [Functor.map_comp]
    infer_instance
  let a₁ : ArrowAction R₁ (t.obj c) H := ⟨fun _ _ x => x, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hu₁ : R₁.IsUniversalArrowTo (squareArrow w v) := fun Y => by
    have : IsIso (squareArrow w v) := by
      unfold squareArrow
      infer_instance
    exact ((asIso (squareArrow w v)).symm.homFromEquiv.bijective).comp
      ⟨R₁.map_injective, R₁.map_surjective⟩
  have h := hκ.map hv hA (P ⋙ X) (a₁ := a₁) (fun x => squareArrow w x)
    (fun x φ => squareArrow_comp w x φ) (fun σ x => by
      change squareArrow w x = squareArrow w (a.act σ x)
      rw [squareArrow, squareArrow, ha]) hu₁
  have h₁ : R₁.IsUniversalArrowTo (squareArrow w κ) := fun Y => by
    refine ⟨fun φ ψ hφ => ?_, fun x => ?_⟩
    · exact (h.2 (fun _ => squareArrow w κ ≫ R₁.map φ) fun _ _ => rfl).unique (fun _ => rfl)
        fun _ => hφ.symm
    · obtain ⟨φ, hφ, -⟩ := h.2 (fun _ => x) fun _ _ => rfl
      exact ⟨φ, hφ ()⟩
  have h₂ := isIso_of_universal h₁
  rw [squareArrow] at h₂
  exact (isIso_comp_right_iff _ _).1 h₂

/-- An action that is trivial after a functor. -/
private theorem map_act_eq {A C C₁ : Type*} [Category* A] [Category* C] [Category* C₁] {P : C ⥤ C}
    {t : C ⥤ C₁} (h : P ⋙ t = t) {c : C} {i : c ≅ P.obj c} (hi : ∃ e, t.map i.hom = eqToHom e)
    {s : A ⥤ C} (hs : s ⋙ P = s) {Y : A} (x : c ⟶ s.obj Y) :
    t.map (i.hom ≫ restrictArrow P hs x) = t.map x := by
  obtain ⟨_, hi⟩ := hi
  have h₁ := Functor.congr_hom h x
  simp only [Functor.comp_obj, Functor.comp_map] at h₁
  simp only [restrictArrow, Functor.map_comp, hi, h₁, eqToHom_map]
  simp

end Abstract

variable {k : Type u} [Field k] [CharZero k] {T S : Over (Spec (CommRingCat.of k))} {p : T ⟶ S}
  [IsFinite p.left] (hS : IsSeparatedFiniteType S) {K : Type u} [Field K] [IsAlgClosed K]
  [Algebra k K] {x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ T}
  (hx : ∀ x', x' ≫ p = x ≫ p → x' = x)

include hS hx

/-- **Direct images along a finite map** at a point with one preimage. -/
theorem isIso_schemeInverse_map_of_isFinite {M : SchemeCrystals T} {N : SchemeCrystals S}
    {u : M ⟶ (schemeInverse p).obj N} (hu : (schemeInverse p).IsUniversalArrowTo u) :
    IsIso ((schemeInverse x).map u) := by
  obtain ⟨Z, c, b, sq, _⟩ := exists_isPullback_of_isFinite p (x ≫ p)
  obtain ⟨n, y, hy, hy', he⟩ := exists_isEquivalence_pi'_schemeInverse b
  let t := sq.lift x (𝟙 _) (Category.id_comp _).symm
  have htc : t ≫ c = x := sq.lift_fst _ _ _
  have htb : t ≫ b = 𝟙 _ := sq.lift_snd _ _ _
  have h (i) : y i = t := sq.hom_ext ((hx _ (by
    rw [Category.assoc, sq.w, reassoc_of% hy])).trans htc.symm) ((hy i).trans htb.symm)
  obtain ⟨i₀, -⟩ := hy' t htb
  have h₁ := isIso_map_of_universal (full_and_faithful_of_pi' (F₀ := schemeInverse t)
    (fun i => by rw [h]) i₀ he) ((schemeInverse_of_comp htb).trans (schemeInverse_id _))
    (isUniversalArrowTo_schemeInverse hS sq hu
      ((schemeInverse_of_comp sq.w).trans (schemeInverse_of_comp rfl).symm))
  rw [restrictArrow, Functor.map_comp] at h₁
  exact isIso_map_comp (schemeInverse_of_comp htc) u ((isIso_comp_right_iff _ _).1 h₁)

/-- **Universal invariant arrows** from a sheaf with an action of a finite group to a crystal on the
quotient are isomorphisms at a point that is the only one over its image, if the action is trivial
there. -/
theorem isIso_colourPullback_map_of_fixed {W : Type*} [Group W] [Finite W] {a : W → (T ⟶ T)}
    (hap : ∀ w, a w ≫ p = p) {hs : ∀ v w, (schemeDeRham k).map (a v) ≫ (schemeDeRham k).map (a w) =
      (schemeDeRham k).map (a (v * w))}
    {M : ActedSheaf (s := fun w => (schemeDeRham k).map (a w)) hs}
    (hM : ∀ w, ∃ h, (colourPullback ((schemeDeRham k).map x)).map (M.move w).hom = eqToHom h)
    {N : SchemeCrystals S}
    {e : M.obj ⟶ (toSheafColours _ ⋙ colourPullback ((schemeDeRham k).map p)).obj N}
    (he : IsUniversalInvariant (fun _ : Unit => quotientArrows hap M) fun _ => e) :
    IsIso ((colourPullback ((schemeDeRham k).map x)).map e) := by
  have : IsIdempotentComplete (SchemeCrystals S) :=
    InfinityCat.isIdempotentComplete_of_stable.{u, u + 1} (Prestack.isStableCategory_qcoh _)
      (Prestack.isCocomplete_qcoh _)
  have : Limits.HasColimitsOfShape (Discrete Unit) (SchemeCrystals S) := inferInstance
  let θ : SchemeCrystals T ⥤ sheafColours ((schemeDeRham k).obj T) := toSheafColours _
  have : θ.IsEquivalence := isEquivalence_toSheafColours ((schemeDeRham k).obj T)
  let θ₁ : SchemeCrystals ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))) ⥤
    sheafColours ((schemeDeRham k).obj _) := toSheafColours _
  have : θ₁.IsEquivalence := isEquivalence_toSheafColours ((schemeDeRham k).obj _)
  have (J : Type u) : Limits.PreservesColimitsOfShape (Discrete J) (schemeInverse (x ≫ p)) :=
    Prestack.preservesCoproducts_hoFunctor_underlyingPullback _ J
  have : Limits.PreservesColimitsOfShape (Discrete Unit) (schemeInverse (x ≫ p)) :=
    Limits.preservesColimitsOfShape_of_equiv (Discrete.equivalence Equiv.ulift.{u}) _
  have : (schemeInverse (x ≫ p)).Additive := additive_of_preservesCoproducts.{u}
  have hxa (w) : x ≫ a w = x := hx _ (by rw [Category.assoc, hap])
  have hxa' (w) : (schemeDeRham k).map x ≫ (schemeDeRham k).map (a w) = (schemeDeRham k).map x :=
    ((schemeDeRham k).map_comp _ _).symm.trans (congrArg _ (hxa w))
  exact isIso_map_of_invariant (A := SchemeCrystals S) (A₁ := SchemeCrystals _) (θ := θ) (R₁ := θ₁)
    (P := schemeInverse p) (X := schemeInverse x) (F := schemeInverse (x ≫ p))
    (sheafPullback_comp_toSheafColours ((schemeDeRham k).map p))
    (sheafPullback_comp_toSheafColours ((schemeDeRham k).map x)) (schemeInverse_of_comp rfl)
    (fun n hn M => @isIso_nsmul_id k _ _ _ (_) n hn M) (fun M => by
      obtain ⟨G, u, hu⟩ := exists_universalArrow_schemeDeRham_of_isProper p hS M
      exact ⟨G, u, hu, isIso_schemeInverse_map_of_isFinite hS hx hu⟩)
    (fun w {Y} y => map_act_eq (colourPullback_of_comp (hxa' w)) (hM w) _ y) he

end SatakeTheory.MainEquivalence
