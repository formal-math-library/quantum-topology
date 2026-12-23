import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra
import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal


universe u v

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

namespace CommFunctorSpace

variable {A S C : SSet.{u}}

theorem toHom_comp {f : A ⟶ S} {q : C ⟶ S} (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom v ≫ q = f := by
  have hc := congrArg (fun φ => yonedaEquiv.symm v ≫ φ) (pullback.condition
    (f := (ihom A).map q) (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [relativeFunctorSpace.toHom, homOfVertex, Category.assoc, ← uncurry_natural_right,
    SSet.yonedaEquiv_symm_comp, hc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply,
    uncurry_curry, lift_fst_assoc, Category.id_comp]

noncomputable def vertexOfHom {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
      Equiv.symm_apply_apply, ← curry_natural_right, Category.assoc, hF]))

theorem toHom_vertexOfHom {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    relativeFunctorSpace.toHom (vertexOfHom F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← SSet.yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

theorem mem_symmetricMonoidalFunctors {p : A ⟶ finPointedNerve.{u}}
    {q : C ⟶ finPointedNerve.{u}} (v : (relativeFunctorSpace p q) _⦋0⦌)
    (h : ∀ e, IsCocartesianEdge p e →
      IsCocartesianEdge q ((relativeFunctorSpace.toHom v).app _ e)) :
    v ∈ (symmetricMonoidalFunctors p q).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex v ≤ edgePreservingFunctors p q (IsCocartesianEdge p)
      (IsCocartesianEdge q) := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa using h
  exact hle _ (Subcomplex.mem_ofSimplex_obj v)

theorem isCocartesianEdge_id {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := by simp }⟩⟩

theorem isSymmetricMonoidal_id :
    IsSymmetricMonoidalInfinityCategory (𝟙 finPointedNerve.{u}) := by
  refine ⟨⟨MorphismProperty.id_mem _ _,
    fun _ g hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩⟩,
    MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge_id g⟩, ?_, ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp,
      fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl, isCocartesianEdge_id _⟩⟩

instance isStrictSegal_uliftFunctor_obj (X : SSet.{u}) [IsStrictSegal X] :
    IsStrictSegal ((uliftFunctor : SSet.{u} ⥤ SSet.{max u v}).obj X) where
  segal n := by
    constructor
    · intro a b h
      refine ULift.ext a b ((IsStrictSegal.segal (X := X) n).1 (Truncated.Path.ext ?_ ?_))
      · funext i
        exact congrArg ULift.down (congrArg (fun p => Truncated.Path.vertex p i) h)
      · funext i
        exact congrArg ULift.down (congrArg (fun p => Truncated.Path.arrow p i) h)
    · intro p
      obtain ⟨Δ, hΔ⟩ := (IsStrictSegal.segal (X := X) n).2
        (Truncated.Path₁.mk (fun i => ULift.down (p.vertex i)) (fun i => ULift.down (p.arrow i))
          (fun i => congrArg ULift.down (p.arrow_src i))
          (fun i => congrArg ULift.down (p.arrow_tgt i)))
      refine ⟨ULift.up Δ, Truncated.Path.ext ?_ ?_⟩
      · funext i
        exact ULift.ext _ _ (congrArg (fun q => Truncated.Path.vertex q i) hΔ)
      · funext i
        exact ULift.ext _ _ (congrArg (fun q => Truncated.Path.arrow q i) hΔ)

def comm : SymmetricMonoidalQCat.{u} :=
  ⟨⟨finPointedNerve.{u}, inferInstance⟩, 𝟙 _, isSymmetricMonoidal_id⟩

end CommFunctorSpace
