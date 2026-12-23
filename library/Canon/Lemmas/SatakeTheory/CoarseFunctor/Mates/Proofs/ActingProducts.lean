import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.ExteriorValues
import Canon.Lemmas.SatakeTheory.Tori.Mates.ActingCopowers
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.GeneratedModules

/-!
# Words that act by tensor products

A monoidal category `C` of words acts on its own values at an object `x` by tensor products.  Let a
linear functor `F` send `x` to a member of a family of modules on which the words act by exterior
products in a second monoidal category `E`.  If one arrow out of an exterior product is couniversal,
and stays so after tensoring with `C`, then the words keep couniversal arrows from images to its
target.

See more: Lurie, *Higher algebra*, Section 7.3.2.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.actingIso`, `SatakeTheory.CoarseFunctor.valuesIso`,
  `SatakeTheory.CoarseFunctor.constantsIso`: the images of values.
* `SatakeTheory.CoarseFunctor.keepsCouniversal_of_productArrow`: one couniversal arrow is enough.
* `SatakeTheory.CoarseFunctor.keepsCouniversal_of_bijective_tensorArrow`: exterior products.
-/

open CategoryTheory Category Functor MonoidalCategory SegalAction

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {𝒟 𝒜 𝒳 𝒩 C P K : Type*} [Category* 𝒟] [Category* 𝒜] [Category* 𝒳] [Category* 𝒩]
  [Category* C] [MonoidalCategory C] [Category* P] [Category* K] {a : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜}
  {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {R : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop} (F : LinearHom a r r')
  (hr : IsTensored a r o R) (hr' : IsTensored a r' o R) {v : C ⥤ Word a o R}
  {x : (r ⋙ a).Fiber o} (α : wordAction hr v (wordValues hr v x) ≅ tensor C ⋙ wordValues hr v x)
  {p : P ⥤ C} {T : P ⥤ K} {J : K ⥤ (r' ⋙ a).Fiber o}
  (ε : p ⋙ wordValues hr v x ⋙ F.fibreFunctor ≅ T ⋙ J)

/-- Words that act on values as products act on their images. -/
def actingIso : (𝟭 C).prod p ⋙ tensor C ⋙ wordValues hr v x ⋙ F.fibreFunctor ≅
    (𝟭 C).prod T ⋙ wordAction hr' v J :=
  NatIso.ofComponents (fun y => F.fibreFunctor.mapIso (α.symm.app (y.1, p.obj y.2)) ≪≫
    @asIso _ _ _ _ (F.comp hr hr' (v.obj y.1) _) (F.isIso_comp hr hr' _ _) ≪≫
      (act hr' (v.obj y.1)).mapIso (ε.app y.2)) fun {y z} f => by
    have h₁ := α.inv.naturality (Prod.mkHom f.1 (p.map f.2))
    have h₂ := ε.hom.naturality f.2
    have h₃ := F.map_valueMap_comp hr hr' (v.map f.1) ((wordValues hr v x).map (p.map f.2))
    change F.fibreFunctor.map ((wordValues hr v x).map (f.1 ⊗ₘ p.map f.2)) ≫
        F.fibreFunctor.map (α.inv.app (z.1, p.obj z.2)) ≫ F.comp hr hr' _ _ ≫
          valueMap hr' (𝟙 _) (ε.hom.app z.2) =
      (F.fibreFunctor.map (α.inv.app (y.1, p.obj y.2)) ≫ F.comp hr hr' _ _ ≫
        valueMap hr' (𝟙 _) (ε.hom.app y.2)) ≫ valueMap hr' (v.map f.1) (J.map (T.map f.2))
    rw [← Functor.map_comp_assoc]
    refine (congrArg (fun d => F.fibreFunctor.map d ≫ _) h₁).trans ?_
    rw [Functor.map_comp, assoc, assoc, assoc]
    refine congrArg (_ ≫ ·) (((reassoc_of% h₃) _).trans ?_)
    rw [valueMap_comp, valueMap_comp, comp_id, id_comp]
    exact congrArg (fun d => _ ≫ valueMap hr' _ d) h₂

/-- The arrow out of a product is the action of a word on an arrow out of a value. -/
theorem productArrow_actingIso {c : P} {A : K} (e : T.obj c ⟶ A) (N : C) :
    productArrow (actingIso F hr hr' α ε) e N = F.fibreFunctor.map (α.inv.app (N, p.obj c)) ≫
      actHom F hr hr' (v.obj N) (ε.hom.app c ≫ J.map e) := by
  change (F.fibreFunctor.map (α.inv.app (N, p.obj c)) ≫ F.comp hr hr' _ _ ≫
    valueMap hr' (𝟙 _) (ε.hom.app c)) ≫ valueMap hr' (v.map (𝟙 N)) (J.map e) = _
  rw [v.map_id, assoc, assoc, ← valueMap_map_comp]
  rfl

variable {F hr hr' α ε}

/-- **Words keep couniversal arrows** to an object if they do so for one arrow out of a value. -/
theorem keepsCouniversal_of_productArrow [(wordValues hr v x).Full] [(wordValues hr v x).Faithful]
    {c : P} {A : K} {e : T.obj c ⟶ A}
    (he : ∀ G, Function.Bijective fun g : G ⟶ p.obj c =>
      F.fibreFunctor.map ((wordValues hr v x).map g) ≫ ε.hom.app c ≫ J.map e) {N : C}
    (hN : ∀ {V V' : (r ⋙ a).Fiber o} {g : V ⟶ V'}, IsColocal (wordValues hr v x) g →
      IsColocal (wordValues hr v x) (valueMap hr (𝟙 (v.obj N)) g))
    (h : ∀ G, Function.Bijective fun g : G ⟶ N ⊗ p.obj c =>
      F.fibreFunctor.map ((wordValues hr v x).map g) ≫ productArrow (actingIso F hr hr' α ε) e N) :
    KeepsCouniversal F hr hr' (wordValues hr v x) (v.obj N) (J.obj A) := by
  intro U e' he' G
  obtain ⟨g, hg⟩ := (he' _).2 (ε.hom.app c ≫ J.map e)
  let t := FullyFaithful.ofFullyFaithful (wordValues hr v x)
  have hgc : IsColocal (wordValues hr v x) g := fun b => by
    refine (Function.Bijective.of_comp_iff' (he' _) _).1 ((Function.Bijective.of_comp_iff _
      t.homEquiv.bijective).1 ((congrArg Function.Bijective (funext fun d => ?_)).mp (he b)))
    exact (congrArg (_ ≫ ·) hg.symm).trans ((assoc _ _ _).symm.trans
      (congrArg (· ≫ e') (F.fibreFunctor.map_comp _ _).symm))
  refine (Function.Bijective.of_comp_iff _ (hN hgc G)).1 ((Function.Bijective.of_comp_iff _
    (t.homEquiv.trans (α.app (N, p.obj c)).symm.homToEquiv).bijective).1
      ((congrArg Function.Bijective (funext fun d => ?_)).mp (h G)))
  have h₁ := (map_valueMap_comp_actHom F hr hr' (v.obj N) g e').trans
    (congrArg (actHom F hr hr' _) hg)
  rw [productArrow_actingIso, ← h₁, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  rfl

variable {E : Type*} [Category* E] [MonoidalCategory E] {G : C ⥤ E} [G.Monoidal]
  {Ψ : (r' ⋙ a).Fiber o ⥤ E} [Ψ.Full] [Ψ.Faithful] {H : K ⥤ E}
  (β : wordAction hr' v J ⋙ Ψ ≅ G.prod H ⋙ tensor E) {y : K}
  (j : F.fibreFunctor.obj x ≅ J.obj y)

/-- The images of values of words are exterior products. -/
def valuesIso : (wordValues hr v x ⋙ F.fibreFunctor) ⋙ Ψ ≅ G ⋙ tensorRight (H.obj y) :=
  NatIso.ofComponents (fun N => Ψ.mapIso (@asIso _ _ _ _ (F.comp hr hr' (v.obj N) x)
    (F.isIso_comp hr hr' _ _) ≪≫ (act hr' (v.obj N)).mapIso j) ≪≫ β.app (N, y)) fun {N N'} f => by
    have h := β.hom.naturality (Prod.mkHom f (𝟙 y))
    have hy : (G.prod H ⋙ tensor E).map (Prod.mkHom f (𝟙 y)) = G.map f ▷ H.obj y := by simp
    have hJ : (wordAction hr' v J).map (Prod.mkHom f (𝟙 y)) =
        valueMap hr' (v.map f) (𝟙 (J.obj y)) := congrArg (valueMap hr' _) (J.map_id y)
    rw [hy, Functor.comp_map, hJ] at h
    change Ψ.map (F.fibreFunctor.map (valueMap hr (v.map f) (𝟙 x))) ≫
      Ψ.map (actHom F hr hr' (v.obj N') j.hom) ≫ β.hom.app (N', y) =
        (Ψ.map (actHom F hr hr' (v.obj N) j.hom) ≫ β.hom.app (N, y)) ≫ G.map f ▷ H.obj y
    rw [← Functor.map_comp_assoc, map_word_comp_actHom, Functor.map_comp_assoc, h, assoc]

variable (p) in
/-- Constant words act on the value as constant objects on the image. -/
def constantsIso (γ : J ⋙ Ψ ≅ H) (i : p ⋙ G ⋙ tensorRight (H.obj y) ≅ T ⋙ H) :
    p ⋙ wordValues hr v x ⋙ F.fibreFunctor ≅ T ⋙ J :=
  ((FullyFaithful.ofFullyFaithful Ψ).whiskeringRight P).preimageIso
    (isoWhiskerLeft p (valuesIso β j) ≪≫ i ≪≫ isoWhiskerLeft T γ.symm)

include β j in
/-- **Words that act by exterior products keep couniversal arrows**, in a monoidal category. -/
theorem keepsCouniversal_of_bijective_tensorArrow [(wordValues hr v x).Full]
    [(wordValues hr v x).Faithful]
    (α : wordAction hr v (wordValues hr v x) ≅ tensor C ⋙ wordValues hr v x)
    (γ : J ⋙ Ψ ≅ H) (i : p ⋙ G ⋙ tensorRight (H.obj y) ≅ T ⋙ H) {c : P} {A : K} {e : T.obj c ⟶ A}
    (he : ∀ U, Function.Bijective fun φ : U ⟶ p.obj c =>
      G.map φ ▷ H.obj y ≫ i.hom.app c ≫ H.map e)
    (he' : ∀ N U, Function.Bijective fun φ : U ⟶ N ⊗ p.obj c =>
      G.map φ ▷ H.obj y ≫ tensorArrow G N (i.hom.app c ≫ H.map e))
    {𝒮 : P → Prop} (h𝒮 : ∀ S, 𝒮 S → (tensorRight (p.obj S)).IsEquivalence)
    (h : ∀ z : tensorRight (p.obj c) ⟶ tensorRight (p.obj c), (∀ S, 𝒮 S →
      ∃ b : tensorRight (p.obj c) ≅ tensorRight (p.obj c), ∀ (t : S ⟶ c) N,
        N ◁ p.map t ≫ z.app N = N ◁ p.map t ≫ b.hom.app N) → IsIso z) {N : C}
    (hN : ∀ {V V' : (r ⋙ a).Fiber o} {g : V ⟶ V'}, IsColocal (wordValues hr v x) g →
      IsColocal (wordValues hr v x) (valueMap hr (𝟙 (v.obj N)) g)) :
    KeepsCouniversal F hr hr' (wordValues hr v x) (v.obj N) (J.obj A) := by
  let l := valuesIso (hr := hr) β j
  refine keepsCouniversal_of_productArrow (α := α) (ε := constantsIso p β j γ i) (e := e)
    (fun U => ?_) hN fun U => bijective_productArrow _
      (fun N => bijective_productArrow_exteriorIso β l i (he' N)) h𝒮 h N U
  refine (Function.Bijective.of_comp_iff' (FullyFaithful.ofFullyFaithful Ψ).homEquiv.bijective
    _).1 ((congrArg Function.Bijective (funext fun φ => ?_)).mp
      (((l.app U).homCongr (γ.app A)).symm.bijective.comp (he U)))
  have h₁ := l.hom.naturality φ
  have h₂ := γ.inv.naturality e
  have h₃ : Ψ.map ((constantsIso p β j γ i).hom.app c) =
    l.hom.app (p.obj c) ≫ i.hom.app c ≫ γ.inv.app (T.obj c) := Ψ.map_preimage _
  change l.hom.app U ≫ (G.map φ ▷ H.obj y ≫ i.hom.app c ≫ H.map e) ≫ γ.inv.app A =
    Ψ.map (F.fibreFunctor.map ((wordValues hr v x).map φ) ≫
      (constantsIso p β j γ i).hom.app c ≫ J.map e)
  rw [Functor.map_comp, Functor.map_comp, h₃, assoc, assoc, assoc, assoc]
  exact ((reassoc_of% h₁) _).symm.trans
    (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h₂)))

end SatakeTheory.CoarseFunctor
