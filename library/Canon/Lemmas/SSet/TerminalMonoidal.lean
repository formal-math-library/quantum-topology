import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

/-!
# The terminal symmetric monoidal ∞-category

The identity of the nerve of finite pointed sets is a symmetric monoidal ∞-category whose
underlying ∞-category is a point: the point is its unit object and the first projection is its
tensor product.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace SSet.TerminalMonoidal

/-- Every edge is cocartesian for an identity map. -/
theorem isCocartesianEdge {X : SSet.{u}} (e : X _⦋1⦌) : IsCocartesianEdge (𝟙 X) e :=
  fun _ _ τ _ sq =>
    ⟨⟨{ l := τ
        fac_left := by simpa using sq.w.symm
        fac_right := by simp }⟩⟩

/-- The identity of the nerve of finite pointed sets is a symmetric monoidal ∞-category. -/
theorem isSymmetricMonoidal :
    IsSymmetricMonoidalInfinityCategory (𝟙 finPointedNerve.{u}) := by
  refine ⟨⟨MorphismProperty.id_mem _ _, fun _ g hg => ⟨g, hg, rfl, isCocartesianEdge g⟩⟩,
    MorphismProperty.id_mem _ _, fun _ g _ hg => ⟨g, hg, rfl, isCocartesianEdge g⟩, ?_, ?_⟩
  · intro n x e _ _ k ω₀ σ τ₀ τ _ _ _ h₀ hσ hτ
    exact ⟨τ₀, by simpa using h₀, by simp,
      fun i => ⟨τ i, by simpa using hσ i, by simp, hτ i⟩⟩
  · intro n c hc
    exact ⟨finStarVertex n, fun i => finStarEdge (FinPointed.proj n i), rfl, fun i =>
      ⟨ULift.ext _ _ (ComposableArrows.ext₀ rfl),
        Eq.trans (b := finStarVertex 1) (ULift.ext _ _ (ComposableArrows.ext₀ rfl))
          (hc i).symm, rfl, isCocartesianEdge _⟩⟩

/-- The object of the underlying ∞-category, a point. -/
def point : (underlyingCategory (𝟙 finPointedNerve.{u})) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (const (finStarVertex 1)) (𝟙 _)
    (by rw [Category.comp_id, Category.id_comp]) :
      Δ[0] ⟶ underlyingCategory (𝟙 finPointedNerve.{u}))

/-- The object of the underlying ∞-category is a unit object. -/
theorem isMonoidalUnitObject_point :
    IsMonoidalUnitObject (𝟙 finPointedNerve.{u}) ((underlyingι _).app _ point) :=
  ⟨finStarEdge (FinPointed.fold 0), isCocartesianEdge _, rfl, by
    rw [point, ← yonedaEquiv_comp, pullback.lift_fst, yonedaEquiv_const]
    exact ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩

/-- A map to the underlying ∞-category lies over the one-element set. -/
theorem comp_underlyingι {A : SSet.{u}}
    (g : A ⟶ underlyingCategory (𝟙 finPointedNerve.{u})) :
    g ≫ underlyingι _ = const (finStarVertex 1) := by
  have h := pullback.condition (f := 𝟙 finPointedNerve.{u})
    (g := const (X := Δ[0]) (finStarVertex.{u} 1))
  rw [Category.comp_id] at h
  rw [underlyingι, h, comp_const, comp_const]

/-- Over the identity, a constant homotopy is a cocartesian transport. -/
theorem isCocartesianTransport {A : SSet.{u}} {m n : ℕ}
    (f : FinPointed.of m ⟶ FinPointed.of n) :
    IsCocartesianTransport (𝟙 finPointedNerve.{u}) (finStarEdge f)
      (const (X := A) (finStarVertex m)) (const (finStarVertex n))
      (snd _ _ ≫ yonedaEquiv.symm (finStarEdge f)) := by
  refine ⟨?_, ?_, Category.comp_id _, fun _ => isCocartesianEdge _⟩
  · rw [lift_snd_assoc, const_comp]
    congr 1
  · rw [lift_snd_assoc, const_comp]
    congr 1

/-- The tensor functor of the terminal symmetric monoidal ∞-category. -/
def tensorFunctor : TensorFunctor (𝟙 finPointedNerve.{u}) where
  pair := const (finStarVertex 2)
  tensor := fst _ _
  transport_fst := ⟨_, by
    rw [comp_underlyingι]; exact isCocartesianTransport (FinPointed.proj 2 0)⟩
  transport_snd := ⟨_, by
    rw [comp_underlyingι]; exact isCocartesianTransport (FinPointed.proj 2 1)⟩
  transport_tensor := ⟨_, by
    rw [comp_underlyingι]
    exact isCocartesianTransport (FinPointed.ofPartial (m := 2) (n := 1) fun _ => some 0)⟩

end SSet.TerminalMonoidal

end
