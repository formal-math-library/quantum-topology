import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocallyExact
import Canon.Lemmas.WebsterWilliamson.Resolution.MayerVietoris
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Square
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Free sheaves of modules on presheaves of sets
-/

universe w v u

open CategoryTheory Limits Opposite Abelian

noncomputable section

namespace CategoryTheory

/-- The free module functor takes intersections to intersections. -/
theorem Square.IsPullback.map_free {s : Square (Type v)} (h : s.IsPullback) (R : Type v)
    [CommRing R] (h₂ : Function.Injective s.f₂₄) (h₃ : Function.Injective s.f₃₄) :
    (s.map (ModuleCat.free R)).IsPullback := by
  classical
  have hw (x : s.X₁) : s.f₂₄ (s.f₁₂ x) = s.f₃₄ (s.f₁₃ x) := congr($(s.fac) x)
  have h₁₂ : Function.Injective s.f₁₂ := fun x y hxy ↦ Types.ext_of_isPullback h hxy
    (h₃ (by rw [← hw, ← hw, hxy]))
  refine Square.IsPullback.of_map (forget _) ((Types.isPullback_iff _ _ _ _).2
    ⟨(Square.map (Square.map s (ModuleCat.free R)) (forget _)).fac, ?_, ?_⟩)
  · rintro (x : s.X₁ →₀ R) (y : s.X₁ →₀ R) ⟨hxy, -⟩
    exact Finsupp.mapDomain_injective h₁₂ hxy
  · rintro (x : s.X₂ →₀ R) (y : s.X₃ →₀ R) (hxy : x.mapDomain s.f₂₄ = y.mapDomain s.f₃₄)
    have hx : ↑x.support ⊆ Set.range s.f₁₂ := fun a ha ↦ by
      have : s.f₂₄ a ∈ (x.mapDomain s.f₂₄).support := by
        rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply h₂]
        exact Finsupp.mem_support_iff.1 ha
      rw [hxy] at this
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support this)
      obtain ⟨c, hc, -⟩ := Types.exists_of_isPullback h a b hb.symm
      exact ⟨c, hc⟩
    let z : s.X₁ →₀ R := x.comapDomain s.f₁₂ h₁₂.injOn
    have hz : z.mapDomain s.f₁₂ = x := Finsupp.mapDomain_comapDomain _ h₁₂ _ hx
    refine ⟨z, hz, Finsupp.mapDomain_injective h₃ ?_⟩
    change Finsupp.mapDomain s.f₃₄ (z.mapDomain s.f₁₃) = _
    rw [← hxy, ← hz, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · z) (funext fun x ↦ (hw x).symm)

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Type v) [CommRing R]
  [HasSheafify J (ModuleCat.{v} R)]

/-- The free sheaf of modules of a presheaf of sets. -/
abbrev freeSheaf : (Cᵒᵖ ⥤ Type v) ⥤ Sheaf J (ModuleCat.{v} R) :=
  (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R) ⋙ presheafToSheaf J _

variable {J R}

/-- Let two subsets of a presheaf of sets cover it locally. Then morphisms from the free sheaf are
determined by the restrictions to the subsets. -/
theorem Square.isCovered_map_freeSheaf {s : Square (Cᵒᵖ ⥤ Type v)}
    (h : ∀ (q : C) (x : s.X₄.obj (op q)), ∃ T ∈ J q, ∀ ⦃p : C⦄ (f : p ⟶ q), T f →
      s.X₄.map f.op x ∈ Set.range (s.f₂₄.app (op p)) ∪ Set.range (s.f₃₄.app (op p))) :
    (s.map (freeSheaf J R)).IsCovered := by
  intro B g h₂ h₃
  let adj := sheafificationAdjunction J (ModuleCat.{v} R)
  let e (X : Cᵒᵖ ⥤ Type v) : ((freeSheaf J R).obj X ⟶ B) ≃ (X ⋙ ModuleCat.free R ⟶ B.obj) :=
    adj.homEquiv (X ⋙ ModuleCat.free R) B
  have he (X : Cᵒᵖ ⥤ Type v) : e X 0 = 0 :=
    (adj.homEquiv_unit _ _ _).trans
      ((congrArg (adj.unit.app _ ≫ ·) ((sheafToPresheaf J _).map_zero _ B)).trans comp_zero)
  have key {X : Cᵒᵖ ⥤ Type v} (a : X ⟶ s.X₄) (h : (freeSheaf J R).map a ≫ g = 0) (p : Cᵒᵖ)
      (y : X.obj p) : (e _ g).app p (ModuleCat.freeMk (a.app p y)) = 0 := by
    have h₁ := (adj.homEquiv_naturality_left (Functor.whiskerRight a (ModuleCat.free R)) g).symm
    have h₂ := congr(($(h₁.trans ((congrArg (e _) h).trans (he _)))).app p (ModuleCat.freeMk y))
    exact (congrArg ((e _ g).app p) (ModuleCat.free_map_apply _ _).symm).trans h₂
  refine (e _).injective (NatTrans.ext (funext fun q ↦ ModuleCat.free_hom_ext fun x ↦ ?_))
  obtain ⟨T, hT, h⟩ := h q.unop x
  refine (StatementNotions.WebsterWilliamson.section_ext B hT fun p f hf ↦ ?_).trans
    congr(($(he _)).app q (ModuleCat.freeMk x)).symm
  refine Eq.trans ?_ (map_zero _).symm
  refine (NatTrans.naturality_apply (e _ g) f.op _).symm.trans
    ((congrArg ((e _ g).app _) (ModuleCat.free_map_apply _ _)).trans ?_)
  obtain ⟨y, hy⟩ | ⟨y, hy⟩ := h f hf
  · exact (congrArg (fun x ↦ (e _ g).app _ (ModuleCat.freeMk x)) hy.symm).trans (key _ h₂ _ y)
  · exact (congrArg (fun x ↦ (e _ g).app _ (ModuleCat.freeMk x)) hy.symm).trans (key _ h₃ _ y)

theorem Square.IsPullback.map_freeSheaf {s : Square (Cᵒᵖ ⥤ Type v)} (h : s.IsPullback)
    (h₂ : ∀ q, Function.Injective (s.f₂₄.app q)) (h₃ : ∀ q, Function.Injective (s.f₃₄.app q)) :
    (s.map (freeSheaf J R)).IsPullback := by
  have : (s.map ((Functor.whiskeringRight _ _ _).obj (ModuleCat.free R))).IsPullback :=
    .of_forall_isPullback_app fun q ↦ Square.IsPullback.map_free
      (s := s.map ((evaluation _ _).obj q)) (IsPullback.app h q) R (h₂ q) (h₃ q)
  exact this.map (presheafToSheaf J _)

end CategoryTheory
