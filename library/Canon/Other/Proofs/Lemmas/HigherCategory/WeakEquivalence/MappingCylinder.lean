import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.PreTrivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConeMap

/-!
# Mapping cylinders

The mapping cylinder of `φ : A ⟶ B` lies in the product of the cone on `A` with `B`: below a
simplex off the tip is one of `A` over its second component. It retracts onto `B`, and its start
is a weak equivalence exactly when `φ` is one.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift lift_snd)

universe u

namespace SSet

variable {A B L D : SSet.{u}} (φ : A ⟶ B)

/-- The mapping cylinder of a map. -/
def mappingCylinder_o : (cone A ⊗ B).Subcomplex where
  obj m := {p | ∀ h : stdSimplex.asOrderHom (ConeSimplex.height p.1) 0 = 0,
    φ.app m (ConeSimplex.below p.1 h) = p.2}
  map ψ := fun _ hp h ↦ (NatTrans.naturality_apply φ ψ _).trans
    (congrArg (B.map ψ) (hp (ConeSimplex.start_eq_zero h)))

namespace mappingCylinder_o

/-- The start of the mapping cylinder. -/
noncomputable def start : A ⟶ (mappingCylinder_o φ : SSet.{u}) :=
  Subcomplex.lift (lift (cone.base A) φ) (by
    rintro m - ⟨a, rfl⟩ h
    rfl)

instance : Mono (start φ) := by
  have : ∀ m, Function.Injective ((start φ).app m) := fun m a a' h ↦
    (mono_iff_injective ((cone.base A).app m)).1 inferInstance
      (congrArg Prod.fst (congrArg Subtype.val h) :)
  have : ∀ m, Mono ((start φ).app m) := fun m ↦ (mono_iff_injective _).2 (this m)
  exact NatTrans.mono_of_mono_app _

theorem start_comp : start φ ≫ (mappingCylinder_o φ).ι ≫ snd _ _ = φ :=
  rfl

/-- A simplex of the start is one of height zero. -/
theorem mem_range_start {m : SimplexCategoryᵒᵖ} {p : (mappingCylinder_o φ : SSet.{u}).obj m} :
    p ∈ (Subcomplex.range (start φ)).obj m ↔
      ∀ i, stdSimplex.asOrderHom (ConeSimplex.height p.1.1) i = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, rfl⟩ i
    rfl
  · refine ⟨ConeSimplex.below p.1.1 (h 0), Subtype.ext ?_⟩
    refine Prod.ext (ConeSimplex.eq_of (stdSimplex.objEquiv.injective ?_) fun _ _ ↦ rfl)
      (p.2 (h 0))
    ext i
    exact congrArg Fin.val (h i).symm

/-- The end of the mapping cylinder. -/
noncomputable def top : B ⟶ (mappingCylinder_o φ : SSet.{u}) :=
  Subcomplex.lift (lift (const (cone.tip A)) (𝟙 B)) (by
    rintro m - ⟨x, rfl⟩ h
    exact absurd (show (1 : Fin 2) = 0 from h) (by decide))

theorem top_ι : top φ ≫ (mappingCylinder_o φ).ι = lift (const (cone.tip A)) (𝟙 B) :=
  rfl

theorem top_snd : top φ ≫ (mappingCylinder_o φ).ι ≫ snd _ _ = 𝟙 B :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (top_ι φ)).trans (lift_snd _ _))

instance : Mono (top φ) := mono_of_mono_fac (h := 𝟙 B) (top_snd φ)

/-- A simplex of the end is one of height one. -/
theorem mem_range_top {m : SimplexCategoryᵒᵖ} {p : (mappingCylinder_o φ : SSet.{u}).obj m} :
    p ∈ (Subcomplex.range (top φ)).obj m ↔
      ∀ i, stdSimplex.asOrderHom (ConeSimplex.height p.1.1) i = 1 := by
  refine ⟨?_, fun h ↦ ⟨p.1.2, Subtype.ext (Prod.ext (cone.eq_tip_of_mem h).symm rfl)⟩⟩
  rintro ⟨b, rfl⟩ i
  rfl

/-- Lifting the height: the mapping cylinder deforms onto its end. -/
noncomputable def push : (mappingCylinder_o φ : SSet.{u}) ⊗ Δ[1] ⟶ (mappingCylinder_o φ : SSet.{u}) :=
  Subcomplex.lift (lift (((mappingCylinder_o φ).ι ≫ fst _ _) ▷ Δ[1] ≫ cone.push A)
    (fst _ _ ≫ (mappingCylinder_o φ).ι ≫ snd _ _)) (by
    rintro m - ⟨⟨p, e⟩, rfl⟩ h
    exact p.2 (Fin.le_zero_iff.1
      ((le_sup_left (b := stdSimplex.asOrderHom e 0)).trans_eq h)))

theorem push_ι : push φ ≫ (mappingCylinder_o φ).ι =
    lift (((mappingCylinder_o φ).ι ≫ fst _ _) ▷ Δ[1] ≫ cone.push A)
      (fst _ _ ≫ (mappingCylinder_o φ).ι ≫ snd _ _) :=
  rfl

theorem ι₀_push : ι₀ ≫ push φ = 𝟙 _ := by
  rw [← cancel_mono (mappingCylinder_o φ).ι, Category.assoc, push_ι,
    CartesianMonoidalCategory.comp_lift, ι₀_comp_assoc, cone.ι₀_push, Category.comp_id,
    ι₀_fst_assoc, Category.id_comp]
  ext1 <;> simp

theorem ι₁_push : ι₁ ≫ push φ = ((mappingCylinder_o φ).ι ≫ snd _ _) ≫ top φ := by
  rw [← cancel_mono (mappingCylinder_o φ).ι, Category.assoc, push_ι,
    CartesianMonoidalCategory.comp_lift, ι₁_comp_assoc, cone.ι₁_push, ι₁_fst_assoc,
    Category.assoc _ (top φ), top_ι, CartesianMonoidalCategory.comp_lift]
  simp

theorem unionProd_le_preimage_push :
    (Subcomplex.range (top φ)).unionProd Λ[1, Fin.last 1] ≤
      (Subcomplex.range (top φ)).preimage (push φ) := by
  rintro m ⟨p, e⟩ hz
  refine (mem_range_top φ).2 (cone.tipPart_unionProd_le A m (?_ :
    ((p.1.1, e) : (cone A ⊗ Δ[1]).obj m) ∈ _))
  rcases hz with ⟨-, he⟩ | ⟨hp, -⟩
  exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨(mem_range_top φ).1 hp, trivial⟩]

/-- The mapping cylinder retracts onto the target. -/
theorem isWeakEquivalence_snd : Canon.IsWeakEquivalence ((mappingCylinder_o φ).ι ≫ snd _ _) :=
  .of_isHomotopic (g := top φ) (.symm (.of_homotopy (push φ) (ι₀_push φ) (ι₁_push φ)))
    (.of_eq (top_snd φ))

/-- The cylinder on the source in the mapping cylinder. -/
noncomputable def body : A ⊗ Δ[1] ⟶ (mappingCylinder_o φ : SSet.{u}) :=
  Subcomplex.lift (lift (cone.body A) (fst _ _ ≫ φ)) (by
    rintro m - ⟨x, rfl⟩ h
    rfl)

theorem start_eq : start φ = ι₀ ≫ body φ :=
  rfl

section desc

variable {φ} {P X : SSet.{u}} (a : (A ⊗ Δ[1]) ⊗ P ⟶ X) (g : B ⊗ P ⟶ X)
  (ha : ι₁ ▷ P ≫ a = φ ▷ P ≫ g)

/-- The map out of the mapping cylinder, with a parameter, given by one on the cylinder on the
source and one on the target which agree at the end. -/
noncomputable def desc : (mappingCylinder_o φ : SSet.{u}) ⊗ P ⟶ X where
  app m := ↾fun x ↦
    if h : stdSimplex.asOrderHom (ConeSimplex.height x.1.1.1) 0 = 0 then
      a.app m ((ConeSimplex.below x.1.1.1 h, ConeSimplex.height x.1.1.1), x.2)
    else g.app m (x.1.1.2, x.2)
  naturality m m' f := ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨c, b⟩, hc⟩, s⟩ ↦ by
    change (if h : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f (ConeSimplex.height c)) 0 = 0
        then a.app m' ((A.map f (ConeSimplex.below c (ConeSimplex.start_eq_zero h)),
          (Δ[1] : SSet.{u}).map f (ConeSimplex.height c)), P.map f s)
        else g.app m' (B.map f b, P.map f s)) =
      X.map f (if h : stdSimplex.asOrderHom (ConeSimplex.height c) 0 = 0 then
        a.app m ((ConeSimplex.below c h, ConeSimplex.height c), s) else g.app m (b, s))
    by_cases h : stdSimplex.asOrderHom (ConeSimplex.height c) 0 = 0
    · rw [dif_pos h]
      refine Eq.trans ?_ (NatTrans.naturality_apply a f _)
      split_ifs with h'
      · rfl
      · have e : (Δ[1] : SSet.{u}).map f (ConeSimplex.height c) =
            (ι₁.app m' (A.map f (ConeSimplex.below c h)) : (A ⊗ Δ[1]).obj m').2 := by
          refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
            (funext fun i ↦ le_antisymm (Fin.le_last _) ((Fin.one_le_of_ne_zero h').trans
              ((stdSimplex.asOrderHom _).monotone (Fin.zero_le i))))))
        refine Eq.trans ?_ (congrArg (fun z ↦ a.app m' ((A.map f (ConeSimplex.below c h), z),
          P.map f s)) e.symm)
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app ha m')
          ((A.map f (ConeSimplex.below c h), P.map f s) : (A ⊗ P).obj m')).symm
        exact congrArg (fun z ↦ g.app m' (z, P.map f s))
          ((congrArg (B.map f) (hc h).symm).trans (NatTrans.naturality_apply φ f _).symm)
    · rw [dif_neg h, dif_neg fun h' ↦ h (ConeSimplex.start_eq_zero h')]
      exact NatTrans.naturality_apply g f ((b, s) : (B ⊗ P).obj m)

theorem body_desc : body φ ▷ P ≫ desc a g ha = a := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, e⟩, s⟩ ↦ ?_
  by_cases h : stdSimplex.asOrderHom e 0 = 0
  · exact dif_pos h
  · refine (dif_neg h).trans ?_
    have e' : e = (ι₁.app m x : (A ⊗ Δ[1]).obj m).2 :=
      stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i ↦ le_antisymm (Fin.le_last _) ((Fin.one_le_of_ne_zero h).trans
          ((stdSimplex.asOrderHom e).monotone (Fin.zero_le i))))))
    refine Eq.trans ?_ (congrArg (fun z ↦ a.app m ((x, z), s)) e'.symm)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app ha m) ((x, s) : (A ⊗ P).obj m)).symm

theorem desc_app_of_ne {m : SimplexCategoryᵒᵖ}
    (x : ((mappingCylinder_o φ : SSet.{u}) ⊗ P).obj m)
    (h : ¬ stdSimplex.asOrderHom (ConeSimplex.height x.1.1.1) 0 = 0) :
    (desc a g ha).app m x = g.app m (x.1.1.2, x.2) :=
  dif_neg h

theorem top_desc : top φ ▷ P ≫ desc a g ha = g :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    desc_app_of_ne a g ha ((top φ ▷ P).app m x)
      fun h ↦ absurd (show (1 : Fin 2) = 0 from h) (by decide)

end desc

/-- The start of the mapping cylinder is a weak equivalence exactly when the map is. -/
theorem isWeakEquivalence_range_start_iff :
    Canon.IsWeakEquivalence (Subcomplex.range (start φ)).ι ↔ Canon.IsWeakEquivalence φ := by
  conv_rhs => rw [← start_comp φ, ← Subfunctor.toRange_ι (start φ), Category.assoc]
  rw [(Canon.IsWeakEquivalence.of_isIso _).comp_iff_right,
    (isWeakEquivalence_snd φ).comp_iff_left]

end mappingCylinder_o

namespace cone

/-- A simplex of a cone with one of another simplicial set is one of the cone on the product. -/
noncomputable def pair (L D : SSet.{u}) : cone L ⊗ D ⟶ cone (L ⊗ D) where
  app m := ↾fun (p : (cone L ⊗ D).obj m) ↦
    ⟨ConeSimplex.height p.1, fun h ↦ (ConeSimplex.below p.1 h, p.2)⟩
  naturality _ _ _ := rfl

end cone

end SSet
