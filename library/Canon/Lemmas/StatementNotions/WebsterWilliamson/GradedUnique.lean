import Canon.Lemmas.StatementNotions.WebsterWilliamson.Postnikov
import Canon.StatementNotions.WebsterWilliamson.GradedComplex

/-!
# Uniqueness of the complex of graded pieces

A complex of graded pieces of an object of a triangulated category is determined by the object, up
to isomorphism, if there are no maps from its terms to the terms in smaller positions in a range of
degrees. Weight filtrations of perverse sheaves are an example.

## Main results

* `WebsterWilliamson.IsGradedComplex.nonempty_iso`
-/

open CategoryTheory Limits Pretriangulated StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {F : C}

/-- A finite decreasing filtration of an object `F` with given graded pieces `G p`. -/
structure Steps (F : C) (G : ℤ → C) where
  /-- The steps. -/
  T : ℤ → C
  /-- The map from a step to the next larger one. -/
  i (p : ℤ) : T (p + 1) ⟶ T p
  /-- The map from a step to its graded piece. -/
  g (p : ℤ) : T p ⟶ G p
  /-- The boundary map. -/
  δ (p : ℤ) : G p ⟶ (T (p + 1))⟦(1 : ℤ)⟧
  distinguished (p : ℤ) : Triangle.mk (i p) (g p) (δ p) ∈ distTriang C
  /-- The map from a step to `F`. -/
  ι (p : ℤ) : T p ⟶ F
  i_ι (p : ℤ) : i p ≫ ι p = ι (p + 1)
  exists_isIso : ∃ a, ∀ p ≤ a, IsIso (ι p)
  exists_isZero : ∃ b, ∀ p ≥ b, IsZero (T p)

theorem IsGradedComplex.exists_steps {K : CochainComplex C ℤ} (h : IsGradedComplex F K) :
    ∃ S : Steps F fun p ↦ (K.X p)⟦-p⟧, ∀ p, S.δ p ≫ (shiftFunctor C 1).map (S.g (p + 1)) =
      (shiftFunctor C (-p)).map (K.d p (p + 1)) ≫
        (shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.app (K.X (p + 1)) := by
  obtain ⟨T, i, g, δ, hT, hd, a, b, ha, hb, ⟨e⟩⟩ := h
  have hi (p : ℤ) (hp : p < a) : IsIso (i p) :=
    (Triangle.isZero₃_iff_isIso₁ _ (hT p)).1 ((shiftFunctor C (-p)).map_isZero (ha p hp))
  obtain ⟨x, hx⟩ := exists_descending (X := fun p ↦ {f : T p ⟶ F // p ≤ a → IsIso f})
    (R := fun p f f' ↦ p < a → i p ≫ f.1 = f'.1) a
    (fun p hp ↦ if h : p = a then ⟨eqToHom (congrArg T h) ≫ e.hom, fun _ ↦ inferInstance⟩ else
      ⟨0, fun h' ↦ (h (le_antisymm h' hp)).elim⟩) (fun p hp h ↦ (h.not_ge hp).elim) fun p f ↦ by
      obtain hp | rfl | hp := lt_trichotomy p a
      · have := hi p hp
        have := f.2 hp
        exact ⟨⟨inv (i p) ≫ f.1, fun _ ↦ inferInstance⟩, fun _ ↦ by simp⟩
      · exact ⟨⟨e.hom, fun _ ↦ inferInstance⟩, fun h ↦ (lt_irrefl _ h).elim⟩
      · exact ⟨⟨0, fun h ↦ (h.not_gt hp).elim⟩, fun h ↦ (lt_asymm h hp).elim⟩
  obtain ⟨y, hy⟩ := exists_ascending (X := fun p ↦ {f : T p ⟶ F // p ≤ a → IsIso f})
    (R := fun p f f' ↦ i p ≫ f.1 = f'.1) a (fun p _ ↦ x p) (fun p hp ↦ hx p hp) fun p f ↦
      ⟨⟨i p ≫ f.1, fun hp ↦ by
        have := hi p hp
        have := f.2 (by lia)
        infer_instance⟩, rfl⟩
  exact ⟨⟨T, i, g, δ, hT, fun p ↦ (y p).1, hy, ⟨a, fun p hp ↦ (y p).2 hp⟩, b, hb⟩, hd⟩

namespace Steps

variable {G G' : ℤ → C} (S : Steps F G) (S' : Steps F G') {X : C}

/-- A map to a step is determined by the map to the filtered object if there are no maps of degree
`-1` to the graded pieces above. -/
theorem injective_comp_ι {p : ℤ} (h : ∀ q < p, ∀ f : X ⟶ (G q)⟦(-1 : ℤ)⟧, f = 0) :
    Function.Injective fun f : X ⟶ S.T p ↦ f ≫ S.ι p := by
  obtain ⟨a, ha⟩ := S.exists_isIso
  have base {p : ℤ} (hp : p ≤ a) : Function.Injective fun f : X ⟶ S.T p ↦ f ≫ S.ι p := by
    have := ha p hp
    exact fun f g h ↦ (cancel_mono _).1 h
  obtain hp | hp := le_total p a
  · exact base hp
  induction p, hp using Int.leInduction with
  | base => exact base le_rfl
  | succ p hp ih =>
    simp_rw [← S.i_ι, ← Category.assoc]
    refine (ih fun q hq ↦ h q (by lia)).comp fun f g hfg ↦ sub_eq_zero.1 ?_
    obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ (S.distinguished p))
      (f - g) ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 hfg))
    exact hg'.trans ((congrArg (· ≫ _) (h _ (by lia) g')).trans zero_comp)

/-- Every map to the filtered object comes from a map to a step if there are no maps to the graded
pieces above. -/
theorem surjective_comp_ι {p : ℤ} (h : ∀ q < p, ∀ f : X ⟶ G q, f = 0) :
    Function.Surjective fun f : X ⟶ S.T p ↦ f ≫ S.ι p := by
  obtain ⟨a, ha⟩ := S.exists_isIso
  have base {p : ℤ} (hp : p ≤ a) : Function.Surjective fun f : X ⟶ S.T p ↦ f ≫ S.ι p := by
    have := ha p hp
    exact fun f ↦ ⟨f ≫ inv (S.ι p), by simp⟩
  obtain hp | hp := le_total p a
  · exact base hp
  induction p, hp using Int.leInduction with
  | base => exact base le_rfl
  | succ p hp ih =>
    simp_rw [← S.i_ι, ← Category.assoc]
    refine (ih fun q hq ↦ h q (by lia)).comp fun f ↦ ?_
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (S.distinguished p) f (h _ (by lia) _)
    exact ⟨g, hg.symm⟩

/-- There are no maps from a step to an object if there are none from the graded pieces below. -/
theorem eq_zero_of_forall {p : ℤ} (h : ∀ q ≥ p, ∀ f : G q ⟶ X, f = 0) :
    ∀ f : S.T p ⟶ X, f = 0 := by
  obtain ⟨b, hb⟩ := S.exists_isZero
  obtain hp | hp := le_total b p
  · exact fun _ ↦ (hb p hp).eq_of_src _ _
  induction p, hp using Int.leInductionDown with
  | base => exact fun _ ↦ (hb b le_rfl).eq_of_src _ _
  | pred p hp ih =>
    obtain ⟨p, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
    rw [add_sub_cancel_right] at h ⊢
    intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (S.distinguished p) f
      (ih (fun q hq ↦ h q (by lia)) _)
    exact hg.trans ((congrArg (S.g p ≫ ·) (h _ le_rfl g)).trans comp_zero)

/-- There are no maps of degree `l` from the graded pieces `G p` to those of `G'` of a smaller
index. -/
def IsOrthogonal (l : ℤ) (G G' : ℤ → C) : Prop :=
  ∀ p q, q < p → ∀ f : G p ⟶ (G' q)⟦l⟧, f = 0

variable {S S'}

theorem IsOrthogonal.injective_comp_ι (h : IsOrthogonal (-1) G G') (S : Steps F G)
    (S' : Steps F G') {p p' : ℤ} (hp : p' ≤ p) :
    Function.Injective fun f : S.T p ⟶ S'.T p' ↦ f ≫ S'.ι p' :=
  S'.injective_comp_ι fun _ _ ↦ S.eq_zero_of_forall fun _ _ ↦ h _ _ (by lia)

theorem IsOrthogonal.surjective_comp_ι (h : IsOrthogonal 0 G G') (S : Steps F G) (S' : Steps F G')
    (p : ℤ) : Function.Surjective fun f : S.T p ⟶ S'.T p ↦ f ≫ S'.ι p :=
  S'.surjective_comp_ι fun _ _ ↦ S.eq_zero_of_forall fun _ _ f ↦
    (cancel_mono ((shiftFunctorZero C ℤ).inv.app _)).1 ((h _ _ (by lia) _).trans zero_comp.symm)

/-- Two filtrations of an object are isomorphic if the graded pieces of one are orthogonal to those
of the other, and there are no maps of degree `-1` between the pieces of each of them. -/
theorem exists_iso (h : ∀ l, l = 0 ∨ l = -1 → IsOrthogonal l G G' ∧ IsOrthogonal l G' G)
    (hG : IsOrthogonal (-1) G G) (hG' : IsOrthogonal (-1) G' G') (S : Steps F G) (S' : Steps F G') :
    ∃ (e : ∀ p, S.T p ≅ S'.T p) (u : ∀ p, G p ≅ G' p), ∀ p, S.g p ≫ (u p).hom = (e p).hom ≫ S'.g p ∧
      S.δ p ≫ (e (p + 1)).hom⟦(1 : ℤ)⟧' = (u p).hom ≫ S'.δ p := by
  choose f hf using fun p ↦ (h 0 (.inl rfl)).1.surjective_comp_ι S S' p (S.ι p)
  choose f' hf' using fun p ↦ (h 0 (.inl rfl)).2.surjective_comp_ι S' S p (S'.ι p)
  dsimp at hf hf'
  let e (p : ℤ) : S.T p ≅ S'.T p := ⟨f p, f' p, hG.injective_comp_ι S S le_rfl (by simp [hf, hf']),
    hG'.injective_comp_ι S' S' le_rfl (by simp [hf, hf'])⟩
  have he (p : ℤ) : S.i p ≫ f p = f (p + 1) ≫ S'.i p :=
    (h _ (.inr rfl)).1.injective_comp_ι S S' (p := p + 1) (by lia) (by simp [hf, S.i_ι, S'.i_ι])
  let u (p : ℤ) := isoTriangleOfIso₁₂ _ _ (S.distinguished p) (S'.distinguished p) (e (p + 1)) (e p)
    (he p)
  exact ⟨e, fun p ↦ Triangle.π₃.mapIso (u p), fun p ↦ ⟨(u p).hom.comm₂, (u p).hom.comm₃⟩⟩

end Steps

/-- The graded pieces of a filtration that belong to the terms of a complex. -/
abbrev pieces (K : CochainComplex C ℤ) (p : ℤ) : C := (K.X p)⟦-p⟧

/-- **Uniqueness of the complex of graded pieces.** -/
theorem IsGradedComplex.nonempty_iso {K K' : CochainComplex C ℤ} (hK : IsGradedComplex F K)
    (hK' : IsGradedComplex F K') (h : ∀ l, l = 0 ∨ l = -1 →
      Steps.IsOrthogonal l (pieces K) (pieces K') ∧ Steps.IsOrthogonal l (pieces K') (pieces K))
    (h₁ : Steps.IsOrthogonal (-1) (pieces K) (pieces K))
    (h₂ : Steps.IsOrthogonal (-1) (pieces K') (pieces K')) : Nonempty (K ≅ K') := by
  obtain ⟨S, hS⟩ := hK.exists_steps
  obtain ⟨S', hS'⟩ := hK'.exists_steps
  obtain ⟨e, u, hu⟩ := Steps.exists_iso h h₁ h₂ S S'
  let v (p : ℤ) : K.X p ≅ K'.X p := (shiftFunctor C (-p)).preimageIso (u p)
  have hv (p : ℤ) : (shiftFunctor C (-p)).map (v p).hom = (u p).hom := by simp [v]
  refine ⟨HomologicalComplex.Hom.isoOfComponents v ?_⟩
  rintro p _ rfl
  have h₃ := (shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.naturality (v (p + 1)).hom
  dsimp at h₃
  rw [← (shiftFunctor C (-p)).map_injective.eq_iff, Functor.map_comp, Functor.map_comp, hv,
    ← cancel_mono ((shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)).hom.app _), Category.assoc,
    Category.assoc, ← hS', h₃, ← reassoc_of% (hS p), hv, ← Functor.map_comp, (hu _).1,
    reassoc_of% (hu p).2.symm, Functor.map_comp]

end WebsterWilliamson
