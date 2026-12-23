import Canon.InfinityCat.MultilinearTransformation
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.DiscreteValuedFunctors
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Presentable.FullInclusionAdjoint
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionMap
import Canon.Lemmas.LanglandsTheory.Family.AdjointPush
import Canon.Lemmas.LanglandsTheory.Hecke.UniversalMerge
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TransportFamilies

/-!
# Universal arrows in full subcategories and out of tuples

An arrow that is universal for a functor between full subcategories stays universal for the functor
between the large categories when its source has a universal arrow there to an object of the
subcategory.  In monoidal homotopy categories a universal arrow out of a tensor product, after the
coCartesian arrow from the tuple, is universal over every map of pointed sets that hits every
point.  So tensor products followed by the units of a left adjoint on full subcategories are
universal.

## Main results

* `SatakeTheory.isUniversalArrowTo_map_of_fullyFaithful`
* `SatakeTheory.isUniversalOver_of_isUniversalArrowTo`
* `SatakeTheory.exists_isUniversalOver_of_subcomplexes`
-/

universe w u u' v v'

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsSpectral

namespace SatakeTheory

section Full

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {i : C ⥤ C'} {j : D ⥤ D'} {G : D ⥤ C} {G' : D' ⥤ C'} [i.Faithful] [i.Full]
  [j.Full] [j.Faithful]

/-- **Universal arrows of full subcategories** stay universal in the large categories when there is
a universal arrow there to an object of the subcategory. -/
theorem isUniversalArrowTo_map_of_fullyFaithful (e : G ⋙ i ≅ j ⋙ G') {M : C} {N N₀ : D}
    {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) {η₀ : i.obj M ⟶ G'.obj (j.obj N₀)}
    (h₀ : G'.IsUniversalArrowTo η₀) : G'.IsUniversalArrowTo (i.map η ≫ e.hom.app N) := by
  obtain ⟨a, ha⟩ := (h₀ (j.obj N)).2 (i.map η ≫ e.hom.app N)
  obtain ⟨a, rfl⟩ := j.map_surjective a
  obtain ⟨η₀', hη₀'⟩ := i.map_surjective (η₀ ≫ e.inv.app N₀)
  obtain ⟨b, hb⟩ := (hη N₀).2 η₀'
  dsimp only at ha hb
  have hb' : i.map η ≫ e.hom.app N ≫ G'.map (j.map b) = η₀ := by
    have h := e.hom.naturality b
    dsimp at h
    rw [← h, ← Category.assoc, ← i.map_comp, hb, hη₀', Category.assoc, ← NatTrans.comp_app,
      e.inv_hom_id]
    exact Category.comp_id _
  have hab : a ≫ b = 𝟙 N₀ := j.map_injective ((h₀ _).1 (by
    dsimp only
    rw [j.map_comp, G'.map_comp, ← Category.assoc, ha, Category.assoc, hb']
    simp))
  have hba : b ≫ a = 𝟙 N := (hη _).1 (by
    dsimp only
    rw [G.map_comp, ← Category.assoc, hb, G.map_id, Category.comp_id]
    refine i.map_injective ((cancel_mono (e.hom.app N)).1 ?_)
    have h := e.hom.naturality a
    dsimp at h
    rw [i.map_comp, Category.assoc, h, hη₀', Category.assoc, ← Category.assoc (e.inv.app N₀),
      ← NatTrans.comp_app, e.inv_hom_id, NatTrans.id_app, Category.id_comp, ha])
  have : IsIso (j.map a) := ⟨j.map b, by rw [← j.map_comp, hab, j.map_id],
    by rw [← j.map_comp, hba, j.map_id]⟩
  rw [← ha]
  exact (Functor.IsUniversalArrowTo.postcomp_iff _ _).2 h₀

end Full

section Restricted

open SSet Simplicial Opposite

variable {C D : SSet.QCat.{w}} {P : Set (C.obj _⦋0⦌)} {Q : Set (D.obj _⦋0⦌)} {F : C ⟶ D}
  {G : D ⟶ C} (adj : InfinityCat.Adjunction F G) (hF : ∀ x ∈ P, F.hom.app _ x ∈ Q)
  (hG : ∀ y ∈ Q, G.hom.app _ y ∈ P) {l : fullQCat C P ⟶ fullQCat D Q}

include adj hF in
/-- **Units on full subcategories**: a unit of a left adjoint on full subcategories, followed by an
isomorphism, is universal in the large categories when the left adjoint there keeps the
subcategories. -/
theorem isUniversalArrowTo_of_restricted (adj' : InfinityCat.Adjunction l (fullQCatMap G hG))
    {M : (fullQCat C P).obj _⦋0⦌} {N : (fullQCat D Q).obj _⦋0⦌}
    (γ : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (fullQCat D Q).obj)
      (l.hom.app _ M) ⟶ Truncated.HomotopyCategory.mk N) [IsIso γ]
    (e : SSet.Edge M ((fullQCatMap G hG).hom.app _ N))
    (he : Truncated.HomotopyCategory.homMk e.toTruncated =
      adj'.homotopyCategoryAdjunction.unit.app (Truncated.HomotopyCategory.mk M) ≫
        (HoCat.functor (fullQCatMap G hG)).map γ) :
    (HoCat.functor G).IsUniversalArrowTo (M := Truncated.HomotopyCategory.mk M.1)
      (N := Truncated.HomotopyCategory.mk N.1)
      (Truncated.HomotopyCategory.homMk
        (e.map (InfinityCat.fullSubcomplex C.obj P).ι).toTruncated) := by
  obtain ⟨hi⟩ := fullyFaithful_functor_fullQCatι (C := C) (P := P)
  obtain ⟨hj⟩ := fullyFaithful_functor_fullQCatι (C := D) (P := Q)
  have := hi.full
  have := hi.faithful
  have := hj.full
  have := hj.faithful
  have sq : HoCat.functor (fullQCatMap G hG) ⋙ HoCat.functor (fullQCatι C P) =
      HoCat.functor (fullQCatι D Q) ⋙ HoCat.functor G :=
    (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun f =>
      Truncated.mapHomotopyCategory ((truncation 2).map f)) (fullQCatMap_ι G hG)).trans
        (mapHomotopyCategory_comp _ _))
  have hη : (HoCat.functor (fullQCatMap G hG)).IsUniversalArrowTo
      (M := Truncated.HomotopyCategory.mk M) (N := Truncated.HomotopyCategory.mk N)
      (Truncated.HomotopyCategory.homMk e.toTruncated) :=
    (congrArg (fun t => Functor.IsUniversalArrowTo (HoCat.functor (fullQCatMap G hG))
      (M := Truncated.HomotopyCategory.mk M) (N := Truncated.HomotopyCategory.mk N) t) he).mpr
      ((Functor.IsUniversalArrowTo.postcomp_iff γ _).2
        (adj'.homotopyCategoryAdjunction.isUniversalArrowTo_unit _))
  have h₀ := adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit
    (Truncated.HomotopyCategory.mk M.1)
  let N₀ : (fullQCat D Q).obj _⦋0⦌ := ⟨F.hom.app _ M.1, (vertex_mem_fullSubcomplex_iff _).2
    (hF _ ((vertex_mem_fullSubcomplex_iff _).1 M.2))⟩
  have key := isUniversalArrowTo_map_of_fullyFaithful (eqToIso sq)
    (M := Truncated.HomotopyCategory.mk M) (N₀ := Truncated.HomotopyCategory.mk N₀) hη h₀
  have h₁ : (eqToIso sq).hom.app (Truncated.HomotopyCategory.mk N) =
      𝟙 (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.obj) (G.hom.app _ N.1)) := by
    rw [eqToIso.hom, eqToHom_app]
    exact eqToHom_refl _ _
  exact (congrArg (fun t => (HoCat.functor G).IsUniversalArrowTo
    (M := Truncated.HomotopyCategory.mk M.1) (N := Truncated.HomotopyCategory.mk N.1) t)
    ((congrArg ((HoCat.functor (fullQCatι C P)).map
      (Truncated.HomotopyCategory.homMk e.toTruncated) ≫ ·) h₁).trans
        (Category.comp_id _))).mp key

include adj hF in
open MonoidalCategory CartesianMonoidalCategory in
/-- **Families of units on full subcategories**: the family of units of a left adjoint on full
subcategories, followed by a natural equivalence, is universal at every object in the large
categories. -/
theorem exists_isUniversalArrowTo_of_restricted
    (adj' : InfinityCat.Adjunction l (fullQCatMap G hG)) {W : SSet.{w}}
    (K : W ⟶ (fullQCat C P).obj) (H : W ⟶ (fullQCat D Q).obj)
    (γ : W ⊗ Δ[1] ⟶ (fullQCat D Q).obj) (hγ₀ : ι₀ ≫ γ = K ≫ l.hom) (hγ₁ : ι₁ ≫ γ = H)
    (hγ : IsInvertibleTransformation γ) (η : W ⊗ Δ[1] ⟶ (fullQCat C P).obj)
    (hη : IsCompositeTransformation ((K ▷ Δ[1]) ≫ adj'.unit) (γ ≫ (fullQCatMap G hG).hom) η)
    (v : W _⦋0⦌) :
    ∃ e : SSet.Edge (K.app _ v).1 (G.hom.app _ (H.app _ v).1),
      e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ η ≫
        (InfinityCat.fullSubcomplex C.obj P).ι) ∧
      (HoCat.functor G).IsUniversalArrowTo (M := Truncated.HomotopyCategory.mk (K.app _ v).1)
        (N := Truncated.HomotopyCategory.mk (H.app _ v).1)
        (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  have := (fullQCat D Q).property
  have := (fullQCat C P).property
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := hη
  obtain ⟨c₀, c₁, c₂⟩ := prism_side_corners σ
  rw [σ₁, σ₂] at c₀
  rw [σ₂, σ₀] at c₁
  rw [σ₁, σ₀] at c₂
  have a₀ : ι₀ ≫ (K ▷ Δ[1]) ≫ adj'.unit = K := by
    rw [ι₀_comp_assoc, adj'.ι₀_unit]
    exact Category.comp_id K
  have b₁ : ι₁ ≫ γ ≫ (fullQCatMap G hG).hom = H ≫ (fullQCatMap G hG).hom := by
    rw [← Category.assoc, hγ₁]
  have b₀ : ι₀ ≫ γ ≫ (fullQCatMap G hG).hom = (K ≫ l.hom) ≫ (fullQCatMap G hG).hom := by
    rw [← Category.assoc, hγ₀]
  have hη' := (TwoCells.nonempty_compStruct_iff _ _ _).1
    (MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := c₁.trans b₀) (b₀ := b₀)
      (b₁ := b₁) (c₀ := c₀.trans a₀) (c₁ := c₂.trans b₁) σ₂ σ₀ σ₁ v)
  let γ' : Truncated.HomotopyCategory.mk (V := (truncation 2).obj (fullQCat D Q).obj)
      (l.hom.app _ (K.app _ v)) ⟶ Truncated.HomotopyCategory.mk (H.app _ v) :=
    Truncated.HomotopyCategory.homMk (MapEdge.component γ hγ₀ hγ₁ v).toTruncated
  have : IsIso γ' := (MapEdge.isInvertibleTransformation_iff γ hγ₀ hγ₁).1 hγ v
  refine ⟨_, ?_, isUniversalArrowTo_of_restricted adj hF hG adj' (M := K.app _ v) (N := H.app _ v)
    γ' (MapEdge.component η (c₀.trans a₀) (c₂.trans b₁) v) (hη'.symm.trans
      (congrArg₂ (· ≫ ·) (congrArg (fun d => Truncated.HomotopyCategory.homMk d)
        (Truncated.Edge.ext (HoCat.component_whiskerRight adj'.unit K v))) rfl))⟩
  rfl

end Restricted

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
  {E' : Type u'} [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
  (hQ : IsOperatorCategory Q) (R : OperatorMap Q P)

/-- **Universal arrows out of tuples**: a universal arrow out of a tuple followed by a universal
arrow for the functor on objects over one point is universal over every map that hits every
point. -/
theorem isUniversalOver_of_isUniversalArrowTo {a : FinPtd.{w}} {φ : a ⟶ FinPtd.of.{w} 1} {x : E}
    {X : Colour P} {t : x ⟶ X.1} (ht : IsUniversalArrow P t) (hφ : P.IsHomLift φ t) {Y : Colour Q}
    {Θ : X ⟶ R.colour Y} (hΘ : (colourFunctor hQ hP R).IsUniversalArrowTo (N := Y) Θ)
    ⦃m : FinPtd.{w}⦄ (ψ : FinPtd.of.{w} 1 ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver P Q R.functor φ ψ (t ≫ Θ.1) := by
  have := Θ.2
  rw [← Category.comp_id φ]
  refine LanglandsTheory.Hecke.isUniversalOver_comp_of_isUniversalArrow R.over_eq ht hφ
    (φ := 𝟙 (FinPtd.of.{w} 1)) Θ.2 ?_
  obtain ⟨m⟩ := m
  intro W g hg
  have hW : P.obj (R.functor.obj W) = FinPtd.of m := IsHomLift.codomain_eq P (𝟙 _ ≫ ψ) g
  have hW' : Q.obj W = FinPtd.of m := (R.obj_eq W).symm.trans hW
  match m with
  | 0 =>
    obtain ⟨f, hf⟩ := LanglandsTheory.exists_isHomLift_of_obj_eq_zero hQ hW' Y.2 ψ
    exact ⟨f, ⟨hf, LanglandsTheory.hom_ext_of_obj_eq_zero hP hW _ _⟩,
      fun f' _ => LanglandsTheory.hom_ext_of_obj_eq_zero hQ hW' _ _⟩
  | 1 =>
    obtain rfl : ψ = 𝟙 _ := funext fun (j : Fin 1) => by
      obtain ⟨j', hj'⟩ := hψ 0
      obtain rfl : j' = j := Subsingleton.elim (α := Fin 1) _ _
      exact hj'.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    let W' : Colour Q := ⟨W, hW'⟩
    rw [Category.comp_id] at hg
    obtain ⟨f, hf⟩ := (hΘ W').2 ⟨g, hg⟩
    exact ⟨f.1, ⟨f.2, congrArg Subtype.val hf⟩, fun f' hf' =>
      congrArg Subtype.val ((hΘ W').1 (a₁ := ⟨f', hf'.1⟩) (a₂ := f)
        (Subtype.ext (hf'.2.trans (congrArg Subtype.val hf).symm)))⟩
  | n + 2 =>
    obtain ⟨j, hj⟩ := hψ 0
    obtain ⟨j', hj'⟩ := hψ 1
    obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    exact absurd (Option.some_injective _ (hj.symm.trans hj')) (by simp)

section SymmetricMonoidal

open SSet Simplicial SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{w}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f)

/-- **Universal arrows of symmetric monoidal functors**: a coCartesian edge from a tuple to an
object followed by a universal arrow of the functor of underlying infinity-categories. -/
theorem isUniversalOver_of_underlying {a : FinPtd.{w}} {φ : a ⟶ FinPtd.of.{w} 1}
    {x : D.total _⦋0⦌} {M : (underlyingQCat D).obj _⦋0⦌} {N : (underlyingQCat C).obj _⦋0⦌}
    (t : SSet.Edge x M.1) (ht : IsCoCartesianEdge D.proj t.edge)
    (hφ : (homotopyIndex D.proj).IsHomLift φ (edgeClass D t))
    (e : SSet.Edge M ((underlyingFunctor hf).hom.app _ N))
    (he : (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo
      (M := Truncated.HomotopyCategory.mk M) (N := Truncated.HomotopyCategory.mk N)
      (Truncated.HomotopyCategory.homMk e.toTruncated))
    ⦃m : FinPtd.{w}⦄ (ψ : FinPtd.of.{w} 1 ⟶ m) (hψ : ∀ i, ∃ j, ψ j = some i) :
    IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
      (Truncated.mapHomotopyCategory ((truncation 2).map f)) φ ψ
      (y := Truncated.HomotopyCategory.mk N.1)
      (edgeClass D t ≫ edgeClass D (e.map (underlying D.proj).ι)) := by
  have h := (Functor.IsUniversalArrowTo.map_equivalence_iff (underlyingToColoursIso hf).symm _).2 he
  have key := isUniversalOver_of_isUniversalArrowTo (isOperatorCategory_homotopyIndex D)
    (isOperatorCategory_homotopyIndex C) (ofSymMon hf) (isUniversalArrow_edgeClass D ht) hφ h ψ hψ
  exact (congrArg (fun g => IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
    (Truncated.mapHomotopyCategory ((truncation 2).map f)) φ ψ
    (y := Truncated.HomotopyCategory.mk N.1) (edgeClass D t ≫ g)) (Category.comp_id _)).mp key

open MonoidalCategory CartesianMonoidalCategory in
/-- **Tensor products followed by units on full subcategories are universal** at every object. -/
theorem exists_isUniversalOver_of_restricted {L : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction L (underlyingFunctor hf))
    {P : Set ((underlyingQCat D).obj _⦋0⦌)} {Q : Set ((underlyingQCat C).obj _⦋0⦌)}
    (hP : ∀ x ∈ P, L.hom.app _ x ∈ Q) (hQ : ∀ y ∈ Q, (underlyingFunctor hf).hom.app _ y ∈ P)
    {l : fullQCat (underlyingQCat D) P ⟶ fullQCat (underlyingQCat C) Q}
    (adj' : InfinityCat.Adjunction l (fullQCatMap (underlyingFunctor hf) hQ)) {W : SSet.{w}}
    (K : W ⟶ (fullQCat (underlyingQCat D) P).obj) (H : W ⟶ (fullQCat (underlyingQCat C) Q).obj)
    (γ : W ⊗ Δ[1] ⟶ (fullQCat (underlyingQCat C) Q).obj) (hγ₀ : ι₀ ≫ γ = K ≫ l.hom)
    (hγ₁ : ι₁ ≫ γ = H) (hγ : IsInvertibleTransformation γ)
    (η : W ⊗ Δ[1] ⟶ (fullQCat (underlyingQCat D) P).obj)
    (hη : IsCompositeTransformation ((K ▷ Δ[1]) ≫ adj'.unit)
      (γ ≫ (fullQCatMap (underlyingFunctor hf) hQ).hom) η) {n : ℕ} {x : W ⟶ D.total}
    {t : W ⊗ Δ[1] ⟶ D.total} (ht : IsTensorTransformation D.proj n x
      (K ≫ (InfinityCat.fullSubcomplex (underlyingQCat D).obj P).ι) t) {u : W ⊗ Δ[1] ⟶ D.total}
    (hu : IsCompositeTransformation t (η ≫ (InfinityCat.fullSubcomplex (underlyingQCat D).obj P).ι ≫
      (underlying D.proj).ι) u) (v : W _⦋0⦌) :
    ∃ e : SSet.Edge (x.app _ v) (f.app _ (H.app _ v).1.1),
      e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u) ∧
      (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{w} n) (edgeClass D e) ∧
      ∀ ⦃m : FinPtd.{w}⦄ (ψ : FinPtd.of.{w} 1 ⟶ m), (∀ i, ∃ j, ψ j = some i) →
        IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
          (Truncated.mapHomotopyCategory ((truncation 2).map f)) (FinPtd.fold.{w} n) ψ
          (y := Truncated.HomotopyCategory.mk (H.app _ v).1.1) (edgeClass D e) := by
  obtain ⟨e, he, hu'⟩ := exists_isUniversalArrowTo_of_restricted adj hP hQ adj' K H γ hγ₀ hγ₁ hγ η
    hη v
  obtain ⟨τ, τ₂, τ₀, τ₁⟩ := hu
  obtain ⟨d₀, -, d₂⟩ := prism_side_corners τ
  rw [τ₁, τ₂] at d₀
  rw [τ₁, τ₀] at d₂
  let t' : SSet.Edge (x.app _ v) (K.app _ v).1.1 := MapEdge.component t ht.1.ι₀_eq ht.1.ι₁_eq v
  have hlift : (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{w} n) (edgeClass D t') := by
    refine isHomLift_homMk (projNerve D) t' _ ?_
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc]
    refine (congrArg (fun h => SSet.yonedaEquiv (lift _ _ ≫ h)) ht.2.1).trans ?_
    rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
    rfl
  have hi : (e.map (underlying D.proj).ι).edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫
      η ≫ (InfinityCat.fullSubcomplex (underlyingQCat D).obj P).ι ≫ (underlying D.proj).ι) :=
    congrArg ((underlying D.proj).ι.app _) he
  let e' : SSet.Edge (x.app _ v) (f.app _ (H.app _ v).1.1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u))
      ((δ_one_component _ _).trans (by rw [d₀, ht.1.ι₀_eq]))
      ((δ_zero_component _ _).trans (by
        rw [d₂, ← δ_zero_component, ← hi]
        exact (e.map (underlying D.proj).ι).tgt_eq))
  have hc : edgeClass D t' ≫ edgeClass D (e.map (underlying D.proj).ι) = edgeClass D e' :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[2]) ≫ τ))
      ((prism_side_component τ v 2).trans (by rw [τ₂]; rfl))
      ((prism_side_component τ v 0).trans (by rw [τ₀]; exact hi.symm))
      ((prism_side_component τ v 1).trans (by rw [τ₁]; rfl))⟩
  refine ⟨e', rfl, (congrArg ((homotopyIndex D.proj).IsHomLift (FinPtd.fold.{w} n)) hc).mp ?_,
    fun m ψ hψ => ?_⟩
  · have h₁ := ((underlyingToColours D).map (Truncated.HomotopyCategory.homMk e.toTruncated)).2
    exact @IsHomLift.comp_lift_id_right _ _ _ _ (homotopyIndex D.proj) _ _ _ _ _ _ _ hlift _ h₁
  · exact (congrArg (fun g => IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
      (Truncated.mapHomotopyCategory ((truncation 2).map f)) (FinPtd.fold.{w} n) ψ
      (y := Truncated.HomotopyCategory.mk (H.app _ v).1.1) g) hc).mp
        (isUniversalOver_of_underlying hf t' (ht.2.2 v) hlift e hu' ψ hψ)

open MonoidalCategory CartesianMonoidalCategory in
/-- **Tensor products followed by units on full subcomplexes are universal** at every object. -/
theorem exists_isUniversalOver_of_subcomplexes {L : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction L (underlyingFunctor hf))
    {A : (underlying D.proj : SSet.{w}).Subcomplex} {B : (underlying C.proj : SSet.{w}).Subcomplex}
    {P : Set ((underlying D.proj : SSet.{w}) _⦋0⦌)} {Q : Set ((underlying C.proj : SSet.{w}) _⦋0⦌)}
    (hA : A = InfinityCat.fullSubcomplex _ P) (hB : B = InfinityCat.fullSubcomplex _ Q)
    (hL : Subcomplex.range (A.ι ≫ L.hom) ≤ B) {hA' : Quasicategory (A : SSet.{w})}
    {hB' : Quasicategory (B : SSet.{w})} {l : (⟨A, hA'⟩ : SSet.QCat.{w}) ⟶ ⟨B, hB'⟩}
    {R : (B : SSet.{w}) ⟶ A} (hR : R ≫ A.ι = B.ι ≫ (underlyingFunctor hf).hom)
    (adj' : InfinityCat.Adjunction l (ObjectProperty.homMk R)) {W : SSet.{w}}
    {K : W ⟶ (A : SSet.{w})} {H : W ⟶ (B : SSet.{w})}
    {γ : W ⊗ Δ[1] ⟶ (B : SSet.{w})} (hγ₀ : ι₀ ≫ γ = K ≫ l.hom)
    (hγ₁ : ι₁ ≫ γ = H) (hγ : IsInvertibleTransformation γ)
    {η : W ⊗ Δ[1] ⟶ (A : SSet.{w})}
    (hη : IsCompositeTransformation ((K ▷ Δ[1]) ≫ adj'.unit) (γ ≫ R) η) {n : ℕ}
    {x : W ⟶ D.total} {t : W ⊗ Δ[1] ⟶ D.total} (ht : IsTensorTransformation D.proj n x (K ≫ A.ι) t)
    {u : W ⊗ Δ[1] ⟶ D.total}
    (hu : IsCompositeTransformation t (η ≫ A.ι ≫ (underlying D.proj).ι) u) (v : W _⦋0⦌) :
    ∃ e : SSet.Edge (x.app _ v) (f.app _ (H.app _ v).1.1),
      e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u) ∧
      (homotopyIndex D.proj).IsHomLift (FinPtd.fold.{w} n) (edgeClass D e) ∧
      ∀ ⦃m : FinPtd.{w}⦄ (ψ : FinPtd.of.{w} 1 ⟶ m), (∀ i, ∃ j, ψ j = some i) →
        IsUniversalOver (homotopyIndex D.proj) (homotopyIndex C.proj)
          (Truncated.mapHomotopyCategory ((truncation 2).map f)) (FinPtd.fold.{w} n) ψ
          (y := Truncated.HomotopyCategory.mk (H.app _ v).1.1) (edgeClass D e) := by
  subst hA hB
  have hP : ∀ x ∈ P, L.hom.app _ x ∈ Q := fun M hM => (vertex_mem_fullSubcomplex_iff _).1
    (hL (Opposite.op ⦋0⦌) ⟨⟨M, (vertex_mem_fullSubcomplex_iff _).2 hM⟩, rfl⟩)
  have hQ : ∀ y ∈ Q, (underlyingFunctor hf).hom.app _ y ∈ P := fun M hM => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hR (Opposite.op ⦋0⦌))
      ⟨M, (vertex_mem_fullSubcomplex_iff _).2 hM⟩
    exact (vertex_mem_fullSubcomplex_iff _).1
      (Eq.mp (congrArg (· ∈ (InfinityCat.fullSubcomplex _ P).obj _) h) (R.app _ _).2)
  obtain rfl : R = (fullQCatMap (underlyingFunctor hf) hQ).hom :=
    (cancel_mono (InfinityCat.fullSubcomplex _ P).ι).1 (hR.trans (fullQCatMap_ι _ hQ).symm)
  exact exists_isUniversalOver_of_restricted hf adj hP hQ (l := l) adj' K H γ hγ₀ hγ₁ hγ η hη ht hu
    v

open MonoidalCategory CartesianMonoidalCategory in
/-- **Tensor products followed by units on full subcomplexes are universal** at every object, for
symmetric monoidal infinity-categories given by their projections. -/
theorem exists_isUniversalOver_of_projections {S T : SSet.{w}} {p : S ⟶ NFin.{w}}
    {q : T ⟶ NFin.{w}} {hp : IsSymmetricMonoidal p} {hq : IsSymmetricMonoidal q} {f : S ⟶ T}
    (hf : IsSymmetricMonoidalFunctor ⟨S, p, hp⟩ ⟨T, q, hq⟩ f)
    {L : underlyingQCat ⟨T, q, hq⟩ ⟶ underlyingQCat ⟨S, p, hp⟩}
    (adj : InfinityCat.Adjunction L (underlyingFunctor hf))
    {A : (underlying q : SSet.{w}).Subcomplex} {B : (underlying p : SSet.{w}).Subcomplex}
    {P : Set ((underlying q : SSet.{w}) _⦋0⦌)} {Q : Set ((underlying p : SSet.{w}) _⦋0⦌)}
    (hA : A = InfinityCat.fullSubcomplex _ P) (hB : B = InfinityCat.fullSubcomplex _ Q)
    (hL : Subcomplex.range (A.ι ≫ L.hom) ≤ B) {hA' : Quasicategory (A : SSet.{w})}
    {hB' : Quasicategory (B : SSet.{w})} {l : (⟨A, hA'⟩ : SSet.QCat.{w}) ⟶ ⟨B, hB'⟩}
    {R : (B : SSet.{w}) ⟶ A} (hR : R ≫ A.ι = B.ι ≫ (underlyingFunctor hf).hom)
    (adj' : InfinityCat.Adjunction l (ObjectProperty.homMk R)) {W : SSet.{w}}
    {K : W ⟶ (A : SSet.{w})} {H : W ⟶ (B : SSet.{w})}
    {γ : W ⊗ Δ[1] ⟶ (B : SSet.{w})} (hγ₀ : ι₀ ≫ γ = K ≫ l.hom)
    (hγ₁ : ι₁ ≫ γ = H) (hγ : IsInvertibleTransformation γ)
    {η : W ⊗ Δ[1] ⟶ (A : SSet.{w})}
    (hη : IsCompositeTransformation ((K ▷ Δ[1]) ≫ adj'.unit) (γ ≫ R) η) {n : ℕ}
    {x : W ⟶ T} {t : W ⊗ Δ[1] ⟶ T} (ht : IsTensorTransformation q n x (K ≫ A.ι) t)
    {u : W ⊗ Δ[1] ⟶ T} (hu : IsCompositeTransformation t (η ≫ A.ι ≫ (underlying q).ι) u)
    (v : W _⦋0⦌) :
    ∃ e : SSet.Edge (x.app _ v) (f.app _ (H.app _ v).1.1),
      e.edge = SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ u) ∧
      (homotopyIndex q).IsHomLift (FinPtd.fold.{w} n)
        (Truncated.HomotopyCategory.homMk e.toTruncated) ∧
      ∀ ⦃m : FinPtd.{w}⦄ (ψ : FinPtd.of.{w} 1 ⟶ m), (∀ i, ∃ j, ψ j = some i) →
        IsUniversalOver (homotopyIndex q) (homotopyIndex p)
          (Truncated.mapHomotopyCategory ((truncation 2).map f)) (FinPtd.fold.{w} n) ψ
          (y := Truncated.HomotopyCategory.mk (H.app _ v).1.1)
          (Truncated.HomotopyCategory.homMk e.toTruncated) :=
  exists_isUniversalOver_of_subcomplexes hf adj hA hB hL hR adj' hγ₀ hγ₁ hγ hη ht hu v

end SymmetricMonoidal

end SatakeTheory
