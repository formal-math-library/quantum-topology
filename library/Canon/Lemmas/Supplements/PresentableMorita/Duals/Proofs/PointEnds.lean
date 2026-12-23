import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointFibration
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RestrictionIsofibrations
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# Points of algebras with given points of two parts

A family of lifted algebras is built from composite algebras, from a part of the family and from the
restrictions to two parts of the shape.

## Main results

* `Supplements.IsMonoidalFibration.exists_lifted_inner`: inner horns can be filled.
* `Supplements.IsMonoidalFibration.exists_lifted_edge`: coCartesian maps with given source.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat
open MonoidalClosed (curry uncurry curry_natural_left curry_natural_right uncurry_natural_left
  uncurry_natural_right uncurry_curry curry_uncurry curry_injective)

noncomputable section

namespace Supplements

/-- Families over an inner horn extend along an inner fibration, with given values on a part. -/
theorem exists_inner_extension {K U X S : SSet.{u}} (i : U ⟶ K) [Mono i] {w : X ⟶ S}
    [SSet.InnerFibration w] {n : ℕ} {j : Fin (n + 3)} (h₀ : 0 < j) (hn : j < Fin.last (n + 2))
    (G₁ : K ⊗ (Λ[n + 2, j] : SSet.{u}) ⟶ X) (G₂ : U ⊗ Δ[n + 2] ⟶ X) (g : K ⊗ Δ[n + 2] ⟶ S)
    (h₁ : G₁ ≫ w = K ◁ Λ[n + 2, j].ι ≫ g) (h₂ : G₂ ≫ w = i ▷ _ ≫ g)
    (h : i ▷ _ ≫ G₁ = U ◁ Λ[n + 2, j].ι ≫ G₂) :
    ∃ F : K ⊗ Δ[n + 2] ⟶ X, K ◁ Λ[n + 2, j].ι ≫ F = G₁ ∧ i ▷ _ ≫ F = G₂ ∧ F ≫ w = g := by
  let pb := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i w
  have hl : SSet.InnerFibration pb.π := SSet.innerFibration_pullbackObjObjπ pb
  have hpre : ∀ {T Y : SSet.{u}} (F : K ⊗ T ⟶ Y),
      curry F ≫ (MonoidalClosed.pre i).app Y = curry (i ▷ T ≫ F) := fun F => by
    rw [← MonoidalClosed.curry_pre_app]
  let b := pb.isPullback.lift (curry G₂) (curry g) (by
    refine (curry_natural_right _ _).symm.trans (Eq.trans ?_ (hpre g).symm)
    rw [h₂])
  have sq : CommSq (curry G₁) Λ[n + 2, j].ι pb.π b := ⟨by
    apply pb.isPullback.hom_ext
    · refine ((Category.assoc _ _ _).trans (congrArg (curry G₁ ≫ ·) pb.π_fst)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (Λ[n + 2, j].ι ≫ ·) (pb.isPullback.lift_fst _ _ _))).symm)
      exact (hpre G₁).trans ((congrArg curry h).trans (curry_natural_left _ _))
    · refine ((Category.assoc _ _ _).trans (congrArg (curry G₁ ≫ ·) pb.π_snd)).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans
          (congrArg (Λ[n + 2, j].ι ≫ ·) (pb.isPullback.lift_snd _ _ _))).symm)
      exact (curry_natural_right _ _).symm.trans ((congrArg curry h₁).trans
        (curry_natural_left _ _))⟩
  obtain ⟨hlift⟩ := hl.mem _ (SSet.horn_ι_mem_innerHornInclusions h₀ hn)
  obtain ⟨⟨l⟩⟩ := hlift sq
  let L : Δ[n + 2] ⟶ (ihom K).obj X := l.l
  have hL : Λ[n + 2, j].ι ≫ L = curry G₁ := l.fac_left
  have hL₁ : L ≫ (MonoidalClosed.pre i).app X = curry G₂ :=
    (congrArg (l.l ≫ ·) pb.π_fst).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pb.fst) l.fac_right).trans (pb.isPullback.lift_fst _ _ _)))
  have hL₂ : L ≫ (ihom K).map w = curry g :=
    (congrArg (l.l ≫ ·) pb.π_snd).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pb.snd) l.fac_right).trans (pb.isPullback.lift_snd _ _ _)))
  refine ⟨uncurry L, ?_, ?_, ?_⟩
  · exact (uncurry_natural_left _ _).symm.trans ((congrArg uncurry hL).trans (uncurry_curry _))
  · refine curry_injective ((hpre _).symm.trans ?_)
    exact (congrArg (· ≫ _) (curry_uncurry L)).trans hL₁
  · exact (uncurry_natural_right _ _).symm.trans ((congrArg uncurry hL₂).trans (uncurry_curry _))

section Glue

variable {P₁ P₂ K X B : SSet.{u}} (i₁ : P₁ ⟶ K) (i₂ : P₂ ⟶ K) [Mono i₁] [Mono i₂]

/-- The union of two parts. -/
abbrev unionPart : K.Subcomplex :=
  SSet.Subcomplex.range i₁ ⊔ SSet.Subcomplex.range i₂

/-- Families over two parts that agree where the parts meet give one over their union. -/
theorem exists_glue_parts (F₁ : P₁ ⊗ B ⟶ X) (F₂ : P₂ ⊗ B ⟶ X)
    (h : ∀ (d : SimplexCategoryᵒᵖ) (x : P₁.obj d) (y : P₂.obj d) (b : B.obj d),
      i₁.app d x = i₂.app d y → F₁.app d (x, b) = F₂.app d (y, b)) :
    ∃ G : (unionPart i₁ i₂ : SSet.{u}) ⊗ B ⟶ X,
      FieldTheoryResults.DefectTriple.intoUnion₁ i₁ i₂ ▷ B ≫ G = F₁ ∧
        FieldTheoryResults.DefectTriple.intoUnion₂ i₁ i₂ ▷ B ≫ G = F₂ := by
  let U := unionPart i₁ i₂
  let P' := (SSet.Subcomplex.range i₁).preimage (fst (U : SSet.{u}) B ≫ U.ι)
  let Q' := (SSet.Subcomplex.range i₂).preimage (fst (U : SSet.{u}) B ≫ U.ι)
  obtain ⟨p', hp'⟩ := FieldTheoryResults.DefectTriple.exists_fac_mono i₁ (P'.ι ≫ fst _ _ ≫ U.ι) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)
  obtain ⟨q', hq'⟩ := FieldTheoryResults.DefectTriple.exists_fac_mono i₂ (Q'.ι ≫ fst _ _ ≫ U.ι) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)
  obtain ⟨G, hGP, hGQ⟩ := exists_desc_sup P' Q' (lift p' (P'.ι ≫ snd _ _) ≫ F₁)
    (lift q' (Q'.ι ≫ snd _ _) ≫ F₂) (fun d x hP hQ => h d _ _ _
      ((congrArg (fun φ : (P' : SSet.{u}) ⟶ K => φ.app d ⟨x, hP⟩) hp').trans
        (congrArg (fun φ : (Q' : SSet.{u}) ⟶ K => φ.app d ⟨x, hQ⟩) hq').symm))
  let G' : (U : SSet.{u}) ⊗ B ⟶ X := SSet.Subcomplex.lift (𝟙 _) (fun d x _ => x.1.2) ≫ G
  refine ⟨G', ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ => ?_
    have hP : ((⟨i₁.app d x, Or.inl ⟨x, rfl⟩⟩, b) : ((U : SSet.{u}) ⊗ B).obj d) ∈ P'.obj d :=
      ⟨x, rfl⟩
    refine (hGP d _ hP).trans (congrArg (fun z => F₁.app d (z, b)) ?_)
    exact (mono_iff_injective (i₁.app d)).1 inferInstance
      (congrArg (fun φ : (P' : SSet.{u}) ⟶ K => φ.app d ⟨_, hP⟩) hp')
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, b⟩ => ?_
    have hQ : ((⟨i₂.app d x, Or.inr ⟨x, rfl⟩⟩, b) : ((U : SSet.{u}) ⊗ B).obj d) ∈ Q'.obj d :=
      ⟨x, rfl⟩
    refine (hGQ d _ hQ).trans (congrArg (fun z => F₂.app d (z, b)) ?_)
    exact (mono_iff_injective (i₂.app d)).1 inferInstance
      (congrArg (fun φ : (Q' : SSet.{u}) ⟶ K => φ.app d ⟨_, hQ⟩) hq')

omit [Mono i₁] [Mono i₂] in
/-- Families over the union of two parts are equal if they are so over both parts. -/
theorem unionPart_hom_ext {f g : (unionPart i₁ i₂ : SSet.{u}) ⊗ B ⟶ X}
    (h₁ : FieldTheoryResults.DefectTriple.intoUnion₁ i₁ i₂ ▷ B ≫ f =
      FieldTheoryResults.DefectTriple.intoUnion₁ i₁ i₂ ▷ B ≫ g)
    (h₂ : FieldTheoryResults.DefectTriple.intoUnion₂ i₁ i₂ ▷ B ≫ f =
      FieldTheoryResults.DefectTriple.intoUnion₂ i₁ i₂ ▷ B ≫ g) : f = g := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨k, hk⟩, t⟩ => ?_
  rcases id hk with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact congrArg (fun φ : P₁ ⊗ B ⟶ X => φ.app d (x, t)) h₁
  · exact congrArg (fun φ : P₂ ⊗ B ⟶ X => φ.app d (x, t)) h₂

end Glue

namespace IsMonoidalFibration

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)
  (hn : 1 ≤ n) (k : SegalGamma) {J I₁ I₂ : Fin n → SimplexCategory} (g₁ : I₁ ⟶ J) (g₂ : I₂ ⟶ J)

/-- The places over a part of a shape. -/
abbrev partMap {I : Fin n → SimplexCategory} (g : I ⟶ J) :
    gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I ⟶ gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} J :=
  gammaUnder.{u}.obj (op k) ◁ shapeMap g

/-- Restriction of lifted algebras. -/
abbrev restrLifted {I : Fin n → SimplexCategory} (g : I ⟶ J) : h.lifted k J ⟶ h.lifted k I :=
  restrAlg (h.predStable_isLifted hn k) g

/-- Restriction of composite algebras. -/
abbrev restrComposite {I : Fin n → SimplexCategory} (g : I ⟶ J) :
    composite q k J ⟶ composite q k I :=
  restrAlg ((exists_predStable_deltaPower h.base hn h.good).1 k) g

/-- A lifted family with given restrictions from its values. -/
theorem exists_lifted_of_values {A B : SSet.{u}} {i : A ⟶ B} {a : A ⟶ h.lifted k J}
    {b : B ⟶ composite q k J} {c₁ : B ⟶ h.lifted k I₁} {c₂ : B ⟶ h.lifted k I₂}
    (F : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} J) ⊗ B ⟶ W) (hF : F ≫ w = algFamily b)
    (he : ∀ e (x : B _⦋0⦌), IsCoCartesianEdge w (F.app _ (e, B.σ 0 x)))
    (ha : _ ◁ i ≫ F = algFamily a) (hc₁ : partMap k g₁ ▷ B ≫ F = algFamily c₁)
    (hc₂ : partMap k g₂ ▷ B ≫ F = algFamily c₂) :
    ∃ l : B ⟶ h.lifted k J, algFamily l = F ∧ i ≫ l = a ∧ l ≫ h.forgetAlg k J = b ∧
      l ≫ h.restrLifted hn k g₁ = c₁ ∧ l ≫ h.restrLifted hn k g₂ = c₂ := by
  obtain ⟨l, hl, hlb⟩ := h.exists_hom_lifted k J b F hF he
  refine ⟨l, hl, ?_, hlb, ?_, ?_⟩
  · refine predAlg_hom_ext ?_
    rw [algFamily_comp, hl, ha]
  · refine predAlg_hom_ext ?_
    rw [algFamily_comp_restrAlg, hl, ← hc₁]
  · refine predAlg_hom_ext ?_
    rw [algFamily_comp_restrAlg, hl, ← hc₂]

variable {k}

/-- The places over a part of a shape are told apart in the shape. -/
theorem mono_partMap {I : Fin n → SimplexCategory} {g : I ⟶ J} (hg : ∀ i, Mono (g i)) :
    Mono (partMap.{u} k g) := by
  have := Checks.MoritaMapping.mono_overMap.{u} g hg
  refine (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  exact Prod.ext e₁ ((mono_iff_injective ((Checks.MoritaMapping.overMap.{u} g).app d)).1
    inferInstance e₂)

section Extension

variable (hg₁ : ∀ i, Mono (g₁ i)) (hg₂ : ∀ i, Mono (g₂ i)) {B : SSet.{u}} {A : B.Subcomplex}
  {a : (A : SSet.{u}) ⟶ h.lifted k J} {b : B ⟶ composite q k J} {c₁ : B ⟶ h.lifted k I₁}
  {c₂ : B ⟶ h.lifted k I₂} (hb₁ : c₁ ≫ h.forgetAlg k I₁ = b ≫ h.restrComposite hn k g₁)
  (hb₂ : c₂ ≫ h.forgetAlg k I₂ = b ≫ h.restrComposite hn k g₂)
  (ha₁ : a ≫ h.restrLifted hn k g₁ = A.ι ≫ c₁) (ha₂ : a ≫ h.restrLifted hn k g₂ = A.ι ≫ c₂)
  (hov : ∀ (d : SimplexCategoryᵒᵖ) (x : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I₁).obj d)
    (y : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I₂).obj d) (t : B.obj d),
    (partMap k g₁).app d x = (partMap k g₂).app d y →
      (algFamily c₁).app d (x, t) = (algFamily c₂).app d (y, t))

include hg₁ hg₂ hb₁ hb₂ ha₁ ha₂ hov

/-- The values that are given over two parts of a shape. -/
theorem exists_values_parts :
    ∃ G : (unionPart (partMap k g₁) (partMap k g₂) : SSet.{u}) ⊗ B ⟶ W,
      FieldTheoryResults.DefectTriple.intoUnion₁ (partMap k g₁) (partMap k g₂) ▷ B ≫ G = algFamily c₁ ∧
      FieldTheoryResults.DefectTriple.intoUnion₂ (partMap k g₁) (partMap k g₂) ▷ B ≫ G = algFamily c₂ ∧
      G ≫ w = (unionPart (partMap k g₁) (partMap k g₂)).ι ▷ B ≫ algFamily b ∧
      (unionPart (partMap k g₁) (partMap k g₂)).ι ▷ _ ≫ algFamily a = _ ◁ A.ι ≫ G := by
  have := mono_partMap.{u} (k := k) hg₁
  have := mono_partMap.{u} (k := k) hg₂
  obtain ⟨G, hG₁, hG₂⟩ := exists_glue_parts (partMap k g₁) (partMap k g₂) (algFamily c₁)
    (algFamily c₂) hov
  refine ⟨G, hG₁, hG₂, unionPart_hom_ext _ _ ?_ ?_, unionPart_hom_ext _ _ ?_ ?_⟩
  · rw [reassoc_of% hG₁, ← algFamily_comp_forgetAlg, hb₁, algFamily_comp_restrAlg]
    rfl
  · rw [reassoc_of% hG₂, ← algFamily_comp_forgetAlg, hb₂, algFamily_comp_restrAlg]
    rfl
  · refine (algFamily_comp_restrAlg (h.predStable_isLifted hn k) g₁ a).symm.trans ?_
    rw [ha₁, algFamily_comp, ← hG₁]
    rfl
  · refine (algFamily_comp_restrAlg (h.predStable_isLifted hn k) g₂ a).symm.trans ?_
    rw [ha₂, algFamily_comp, ← hG₂]
    rfl

end Extension

/-- The value of a family at a fixed place. -/
theorem algFamily_σ {I : Fin n → SimplexCategory} {B : SSet.{u}} (c : B ⟶ h.lifted k I)
    (v : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋0⦌) (t : B _⦋1⦌) :
    (algFamily c).app (op ⦋1⦌) ((gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I).σ 0 v, t) =
      (pointAt v).app _ (c.app _ t) := by
  have e : algFamily c = _ ◁ c ≫ algFamily (𝟙 (h.lifted k I)) := by
    rw [← algFamily_comp, Category.comp_id]
  rw [e]
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (algFamily (𝟙 (h.lifted k I))).app (op ⦋1⦌)
    ((gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I).map r.op v, c.app _ t)) (Subsingleton.elim _ _)

/-- Families of coCartesian maps of lifted algebras have coCartesian values. -/
theorem isCoCartesianEdge_algFamily_of_forgetAlg {I : Fin n → SimplexCategory} {B : SSet.{u}}
    {c : B ⟶ h.lifted k I} (hc : ∀ t, IsCoCartesianEdge (h.forgetAlg k I) (c.app (op ⦋1⦌) t))
    (e : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I) _⦋1⦌) (t : B _⦋1⦌) :
    IsCoCartesianEdge w ((algFamily c).app _ (e, t)) := by
  refine isCoCartesianEdge_of_sides h.fibration (algFamily c) e t ?_
    (h.isCoCartesianEdge_algFamily k I c e _)
  rw [algFamily_σ]
  exact h.isCoCartesianEdge_forgetAlg_iff.1 (hc t) _

section Inner

variable (hg₁ : ∀ i, Mono (g₁ i)) (hg₂ : ∀ i, Mono (g₂ i)) {m : ℕ} {j : Fin (m + 3)} (h₀ : 0 < j)
  (hj : j < Fin.last (m + 2)) {a : (Λ[m + 2, j] : SSet.{u}) ⟶ h.lifted k J}
  {b : Δ[m + 2] ⟶ composite q k J} {c₁ : Δ[m + 2] ⟶ h.lifted k I₁} {c₂ : Δ[m + 2] ⟶ h.lifted k I₂}
  (hab : a ≫ h.forgetAlg k J = Λ[m + 2, j].ι ≫ b)
  (hb₁ : c₁ ≫ h.forgetAlg k I₁ = b ≫ h.restrComposite hn k g₁)
  (hb₂ : c₂ ≫ h.forgetAlg k I₂ = b ≫ h.restrComposite hn k g₂)
  (ha₁ : a ≫ h.restrLifted hn k g₁ = Λ[m + 2, j].ι ≫ c₁)
  (ha₂ : a ≫ h.restrLifted hn k g₂ = Λ[m + 2, j].ι ≫ c₂)
  (hov : ∀ (d : SimplexCategoryᵒᵖ) (x : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I₁).obj d)
    (y : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I₂).obj d) (t : (Δ[m + 2] : SSet.{u}).obj d),
    (partMap k g₁).app d x = (partMap k g₂).app d y →
      (algFamily c₁).app d (x, t) = (algFamily c₂).app d (y, t))

include hg₁ hg₂ hab hb₁ hb₂ ha₁ ha₂ hov h₀ hj

/-- Inner horns of lifted algebras can be filled over given algebras, with given parts. -/
theorem exists_lifted_inner : ∃ l : Δ[m + 2] ⟶ h.lifted k J, Λ[m + 2, j].ι ≫ l = a ∧
    l ≫ h.forgetAlg k J = b ∧ l ≫ h.restrLifted hn k g₁ = c₁ ∧ l ≫ h.restrLifted hn k g₂ = c₂ := by
  have := h.fibration.1
  obtain ⟨G, hG₁, hG₂, hGw, hGa⟩ := h.exists_values_parts hn g₁ g₂ hg₁ hg₂ hb₁ hb₂ ha₁ ha₂ hov
  obtain ⟨F, hFa, hFG, hFw⟩ := exists_inner_extension (unionPart (partMap k g₁) (partMap k g₂)).ι
    h₀ hj (algFamily a) G (algFamily b)
    (by rw [← algFamily_comp_forgetAlg, hab, algFamily_comp]) hGw hGa
  obtain ⟨l, -, hl⟩ := h.exists_lifted_of_values hn k g₁ g₂ F hFw (fun e x => by
    have hx : x ∈ (Λ[m + 2, j] : (Δ[m + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [SSet.horn_obj_zero]
      trivial
    have he := h.isCoCartesianEdge_algFamily k J a e ⟨x, hx⟩
    rwa [← hFa] at he) hFa (by rw [← hG₁, ← hFG]; rfl) (by rw [← hG₂, ← hFG]; rfl)
  exact ⟨l, hl⟩

end Inner

section Edge

variable (hg₁ : ∀ i, Mono (g₁ i)) (hg₂ : ∀ i, Mono (g₂ i)) {x : (h.lifted k J) _⦋0⦌}
  {b : Δ[1] ⟶ composite q k J} {c₁ : Δ[1] ⟶ h.lifted k I₁} {c₂ : Δ[1] ⟶ h.lifted k I₂}
  (hb : (h.forgetAlg k J).app _ x = b.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))
  (hb₁ : c₁ ≫ h.forgetAlg k I₁ = b ≫ h.restrComposite hn k g₁)
  (hb₂ : c₂ ≫ h.forgetAlg k I₂ = b ≫ h.restrComposite hn k g₂)
  (ha₁ : (h.restrLifted hn k g₁).app _ x = c₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))
  (ha₂ : (h.restrLifted hn k g₂).app _ x = c₂.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))
  (hM₁ : ∀ t, IsCoCartesianEdge (h.forgetAlg k I₁) (c₁.app (op ⦋1⦌) t))
  (hM₂ : ∀ t, IsCoCartesianEdge (h.forgetAlg k I₂) (c₂.app (op ⦋1⦌) t))
  (hov : ∀ (d : SimplexCategoryᵒᵖ) (x : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I₁).obj d)
    (y : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I₂).obj d) (t : (Δ[1] : SSet.{u}).obj d),
    (partMap k g₁).app d x = (partMap k g₂).app d y →
      (algFamily c₁).app d (x, t) = (algFamily c₂).app d (y, t))

/-- A map is constant on a vertex. -/
theorem _root_.Supplements.ofSimplex_ι_comp {B X : SSet.{u}} (v : B _⦋0⦌) (f : B ⟶ X) :
    (SSet.Subcomplex.ofSimplex v).ι ≫ f = SSet.const (f.app _ v) := by
  refine Eq.trans ?_ (SSet.const_comp v f)
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨t, ht⟩ => congrArg (f.app d) ?_
  obtain ⟨r, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
  exact congrArg (fun s : d.unop ⟶ ⦋0⦌ => B.map s.op v) (Subsingleton.elim _ _)

include hg₁ hg₂ hb hb₁ hb₂ ha₁ ha₂ hM₁ hM₂ hov

/-- **CoCartesian maps of lifted algebras** exist over given maps of algebras, with given
coCartesian parts. -/
theorem exists_lifted_edge : ∃ l : Δ[1] ⟶ h.lifted k J,
    l.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = x ∧ l ≫ h.forgetAlg k J = b ∧
      l ≫ h.restrLifted hn k g₁ = c₁ ∧ l ≫ h.restrLifted hn k g₂ = c₂ ∧
        ∀ t, IsCoCartesianEdge (h.forgetAlg k J) (l.app (op ⦋1⦌) t) := by
  have : SSet.Quasicategory V := h.quasicategory_base
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let A := SSet.Subcomplex.ofSimplex v₀
  let a : (A : SSet.{u}) ⟶ h.lifted k J := SSet.const x
  let U := unionPart (partMap k g₁) (partMap k g₂)
  have hab : a ≫ h.forgetAlg k J = A.ι ≫ b := by
    rw [ofSimplex_ι_comp, ← hb, SSet.const_comp]
  obtain ⟨G, hG₁, hG₂, hGw, hGa⟩ := h.exists_values_parts hn g₁ g₂ hg₁ hg₂ hb₁ hb₂ (a := a)
    (by rw [ofSimplex_ι_comp, ← ha₁, SSet.const_comp])
    (by rw [ofSimplex_ι_comp, ← ha₂, SSet.const_comp]) hov
  let po := SSet.Subcomplex.unionProd.isPushout U A
  let f := po.desc (algFamily a) G hGa
  have hfa : SSet.Subcomplex.unionProd.ι₁ U A ≫ f = algFamily a := po.inl_desc _ _ _
  have hfG : SSet.Subcomplex.unionProd.ι₂ U A ≫ f = G := po.inr_desc _ _ _
  have hfw : f ≫ w = (U.unionProd A).ι ≫ algFamily b := by
    refine po.hom_ext ?_ ?_
    · rw [reassoc_of% hfa, ← algFamily_comp_forgetAlg, hab, algFamily_comp]
      rfl
    · rw [reassoc_of% hfG, hGw]
      rfl
  have ha : ∀ t, IsCoCartesianEdge (h.forgetAlg k J) (a.app (op ⦋1⦌) t) := fun t =>
    h.isCoCartesianEdge_forgetAlg_iff.2 fun v => by
      refine (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => IsCoCartesianEdge w ((pointAt v).app _
        ((h.lifted k J).map r.op x))) (Subsingleton.elim _ _)).mp
          (isCoCartesianEdge_app_σ h.fibration.1 (pointAt v) x)
  obtain ⟨F, hF, hFw, hFM⟩ := exists_transport_from_vertex_zero h.fibration 1 U Set.univ
    (algFamily b) f hfw (by
      rintro ⟨⟨z, t⟩, hz⟩ -
      rcases (SSet.Subcomplex.mem_unionProd_iff U A (z, t)).1 hz with ht | hzU
      · exact (congrArg (IsCoCartesianEdge w) (congrArg (fun φ => φ.app (op ⦋1⦌)
          (z, ⟨t, ht⟩)) hfa)).mpr
            (h.isCoCartesianEdge_algFamily_of_forgetAlg ha z ⟨t, ht⟩)
      · refine (congrArg (IsCoCartesianEdge w) (congrArg (fun φ => φ.app (op ⦋1⦌)
          (⟨z, hzU⟩, t)) hfG)).mpr ?_
        rcases id hzU with ⟨z, rfl⟩ | ⟨z, rfl⟩
        · exact (congrArg (IsCoCartesianEdge w) (congrArg (fun φ => φ.app (op ⦋1⦌) (z, t)) hG₁)).mpr
              (h.isCoCartesianEdge_algFamily_of_forgetAlg hM₁ z t)
        · exact (congrArg (IsCoCartesianEdge w) (congrArg (fun φ => φ.app (op ⦋1⦌) (z, t)) hG₂)).mpr
              (h.isCoCartesianEdge_algFamily_of_forgetAlg hM₂ z t))
  have hFa : _ ◁ A.ι ≫ F = algFamily a :=
    (congrArg (SSet.Subcomplex.unionProd.ι₁ U A ≫ ·) hF).trans hfa
  have hFG : U.ι ▷ _ ≫ F = G := (congrArg (SSet.Subcomplex.unionProd.ι₂ U A ≫ ·) hF).trans hfG
  obtain ⟨l, hl, hla, hlb, hl₁, hl₂⟩ := h.exists_lifted_of_values hn k g₁ g₂ F hFw
    (fun e x => hFM _ (Or.inl ⟨trivial, x, rfl⟩)) hFa (by rw [← hG₁, ← hFG]; rfl)
      (by rw [← hG₂, ← hFG]; rfl)
  refine ⟨l, ?_, hlb, hl₁, hl₂, fun t => h.isCoCartesianEdge_forgetAlg_iff.2 fun v => ?_⟩
  · exact (congrArg (fun φ => φ.app (op ⦋0⦌)
      ⟨v₀, SSet.Subcomplex.mem_ofSimplex_obj v₀⟩) hla).trans (SSet.const_app_vertex _ _)
  · rw [← algFamily_σ, hl]
    exact hFM _ (Or.inr ⟨trivial, v, rfl⟩)

end Edge

end IsMonoidalFibration

end Supplements

end
