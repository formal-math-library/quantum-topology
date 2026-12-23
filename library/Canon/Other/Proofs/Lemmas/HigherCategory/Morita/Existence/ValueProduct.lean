import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.EquivalenceInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterValue
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ProductInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts

/-!
# Values of a space of composite algebras at products

If a parameter is, levelwise up to categorical equivalence, a product of others, and composite
algebras at these parameters stay composite along the maps of parameters, then the space of
composite algebras at it is the product of theirs up to weak equivalence.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- Transport along the identities of the indices is pushing forward. -/
theorem NerveSection.transport_id_id {G G' : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {v : MultiSimplex (n + 1)} {q : SimplexCategory} (s : NerveSection (moritaProjection v q) G)
    (φ : G ⟶ G') : s.transport φ (𝟙 v) (𝟙 q) = s.push φ :=
  NerveSection.transport_id (s.push φ)

/-- Composite algebras at a parameter stay composite along the maps of parameters. -/
def HasStableFamilies (F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) (j : J) : Prop :=
  ∀ {v : MultiSimplex (n + 1)} {q : SimplexCategory}
    (s : NerveSection (moritaProjection v q) (F.obj j)),
      IsMoritaFamily ((Functor.const (Discrete PUnit.{1})).obj (F.obj j)) (j := ⟨⟨⟩⟩) s →
        IsMoritaFamily F s

/-- A parameter which is levelwise a product of others has the product of their spaces of composite
algebras, up to weak equivalence. -/
theorem isWeakEquivalence_moritaSpace_lift
    {a b : J} {I : Type} [Finite I] (f : I → (a ⟶ b))
    (hF : ∀ j k, SSet.Quasicategory ((F.obj j).obj k))
    (hf : ∀ k, SSet.IsCategoricalEquivalence_o (Pi.lift fun i ↦ (F.map (f i)).app k))
    (ha : HasStableFamilies F a) (hb : HasStableFamilies F b) (v : (MultiSimplex (n + 1))ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i ↦ (moritaSpace F).map
      (Prod.mkHom (f i) (𝟙 v) : (a, v) ⟶ (b, v))) := by
  let P : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} := ∏ᶜ fun _ : I ↦ F.obj b
  let π (i : I) : P ⟶ F.obj b := Pi.π (fun _ : I ↦ F.obj b) i
  let φ : F.obj a ⟶ P := Pi.lift fun i ↦ F.map (f i)
  have hπ : ∀ k m, Function.Bijective fun (x : (P.obj k).obj m) i ↦ ((π i).app k).app m x :=
    fun k ↦ SSet.bijective_of_isLimit_fan
      (isLimitFanMkObjOfIsLimit ((evaluation _ SSet.{u}).obj k) _ _ (productIsProduct _))
  have hP : ∀ k, SSet.Quasicategory (P.obj k) :=
    fun k ↦ SSet.quasicategory_of_bijective (hπ k) fun _ ↦ hF b k
  have hφ : ∀ k, SSet.HasHomotopyLifts (φ.app k) := fun k ↦ by
    have := hF a k
    have := hP k
    refine SSet.IsCategoricalEquivalence_o.hasHomotopyLifts ?_
    let e : P.obj k ⟶ ∏ᶜ fun _ : I ↦ (F.obj b).obj k := Pi.lift fun i ↦ (π i).app k
    obtain ⟨g, hg⟩ := SSet.exists_hom_of_bijective (hπ k)
      fun i ↦ Pi.π (fun _ : I ↦ (F.obj b).obj k) i
    have : IsIso e := ⟨g, SSet.hom_ext_of_bijective (hπ k) fun i ↦ by
      rw [Category.assoc, hg i]
      simp [e], Pi.hom_ext _ _ fun i ↦ by simpa [e] using hg i⟩
    have he : φ.app k ≫ e = Pi.lift fun i ↦ (F.map (f i)).app k := Pi.hom_ext _ _ fun i ↦ by
      simp [e, ← NatTrans.comp_app, φ, π]
    have := (hf k).comp_isIso (inv e)
    rwa [← he, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
  let c (G : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) :
      Discrete PUnit.{1} ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u} := (Functor.const _).obj G
  let β (i : I) : c P ⟶ c (F.obj b) := (Functor.const (Discrete PUnit.{1})).map (π i)
  have hβ : ∀ j k m, Function.Bijective fun (x : (((c P).obj j).obj k).obj m) i ↦
      (((β i).app j).app k).app m x := fun _ ↦ hπ
  let pt (j : (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}) : SSet.{u} := (moritaSpace (c j)).obj (⟨⟨⟩⟩, v)
  let toConst : (moritaSpace F).obj (a, v) ⟶ pt (F.obj a) :=
    { app := fun q ↦ ↾fun s ↦ ⟨s.1, s.2.toConst⟩
      naturality := fun q q' g ↦ ConcreteCategory.hom_ext _ _ fun s ↦ Subtype.ext
        (congrArg (fun ψ ↦ s.1.transport ψ (𝟙 _) g.unop) (F.map_id a)) }
  have hconst : IsIso toConst := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact fun q ↦ ⟨↾fun s ↦ ⟨s.1, ha s.1 s.2⟩, rfl, rfl⟩
  let piece (i : I) : pt P ⟶ (moritaSpace F).obj (b, v) :=
    { app := fun q ↦ ↾fun t ↦
        ⟨t.1.push (π i), hb _ ((isMoritaFamily_iff_of_bijective β hβ t.1).1 t.2 i)⟩
      naturality := fun q q' g ↦ ConcreteCategory.hom_ext _ _ fun t ↦ Subtype.ext (by
        show (t.1.transport (𝟙 _) (𝟙 _) g.unop).push (π i) =
          (t.1.push (π i)).transport (F.map (𝟙 b)) (𝟙 _) g.unop
        rw [F.map_id]
        rfl) }
  let split : pt P ⟶ ∏ᶜ fun _ : I ↦ (moritaSpace F).obj (b, v) := Pi.lift piece
  have hsplit : IsIso split := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro q
    rw [isIso_iff_bijective]
    have hbij := SSet.bijective_of_isLimit_fan (productIsProduct fun _ : I ↦
      (moritaSpace F).obj (b, v)) q
    have hval : ∀ t i, (Pi.π (fun _ : I ↦ (moritaSpace F).obj (b, v)) i).app q (split.app q t) =
        ⟨t.1.push (π i), hb _ ((isMoritaFamily_iff_of_bijective β hβ t.1).1 t.2 i)⟩ := fun t i ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π piece i) q) t
    have hs := NerveSection.bijective_push (p := moritaProjection v.unop q.unop) π hπ
    refine ⟨fun t t' e ↦ Subtype.ext (hs.1 (funext fun i ↦ congrArg Subtype.val
      ((hval t i).symm.trans ((congrArg _ e).trans (hval t' i))))), fun x ↦ ?_⟩
    obtain ⟨s, hs'⟩ := hs.2 fun i ↦ ((Pi.π (fun _ : I ↦ (moritaSpace F).obj (b, v)) i).app q x).1
    have hs'' : ∀ i, s.push (π i) = _ := congrFun hs'
    refine ⟨⟨s, (isMoritaFamily_iff_of_bijective β hβ s).2 fun i ↦
      (hs'' i).symm ▸ ((Pi.π (fun _ : I ↦ (moritaSpace F).obj (b, v)) i).app q x).2.toConst⟩,
      hbij.1 (funext fun i ↦ (hval _ i).trans (Subtype.ext (hs'' i)))⟩
  have hw := (IsWeakEquivalence.of_isIso toConst).comp
    ((isWeakEquivalence_moritaSpaceMap_of_hasHomotopyLifts φ hP hφ (⟨⟨⟩⟩, v)).comp
      (IsWeakEquivalence.of_isIso split))
  refine Eq.mp (congrArg IsWeakEquivalence (Pi.hom_ext _ _ fun i ↦ ?_)) hw
  refine NatTrans.ext (funext fun q ↦ ConcreteCategory.hom_ext _ _ fun s ↦ ?_)
  simp only [split, piece, Category.assoc, Pi.lift_π]
  refine Subtype.ext ?_
  show (s.1.push φ).push (π i) = s.1.transport (F.map (f i)) (𝟙 _) (𝟙 _)
  rw [NerveSection.transport_id_id, ← NerveSection.push_comp]
  simp [φ, π]

end Canon
