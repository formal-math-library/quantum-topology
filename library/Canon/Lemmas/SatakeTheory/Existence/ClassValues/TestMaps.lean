import Canon.Lemmas.SatakeTheory.Existence.ClassValues.OperationValues

/-!
# Values of operators along maps of test points

Classes at a part of the operation of a test point move along maps of test points, and so do the
values of operators.

## Main definitions

* `SatakeTheory.pointMap`: a map of test points at one part.

## Main results

* `SatakeTheory.IsValue.map`: values of operators along maps of test points.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Koszul
  LanglandsTheory LanglandsSpectral

namespace SatakeTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {σ : ComposableArrows O n}

/-- A map of test points at one part. -/
def pointMap {z z' : T} (f : z ⟶ z') {x : SubOperation π σ}
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj x}
    {g' : o.obj z' ⟶ (SubOperation.toOperation σ).obj x} (w : o.map f ≫ g' = g) :
    (⟨z, x, g⟩ : PartTest o σ) ⟶ ⟨z', x, g'⟩ where
  left := f
  right := 𝟙 x
  w := by simp [w]

/-- Maps of test points and maps to smaller parts commute. -/
theorem pointMap_shrink {z z' : T} (f : z ⟶ z') {x y : SubOperation π σ} (h : x ⟶ y)
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj x}
    {g' : o.obj z' ⟶ (SubOperation.toOperation σ).obj x}
    {e : o.obj z ⟶ (SubOperation.toOperation σ).obj y}
    {e' : o.obj z' ⟶ (SubOperation.toOperation σ).obj y} (w : o.map f ≫ g' = g)
    (w' : o.map f ≫ e' = e) (v : g ≫ (SubOperation.toOperation σ).map h = e)
    (v' : g' ≫ (SubOperation.toOperation σ).map h = e') :
    pointMap f w ≫ shrink h v' = shrink h v ≫ pointMap f w' :=
  CommaMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {G : nerve (OperationTest o) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {k : Type u} [CommRing k] [Algebra ℚ k]
  {s : partPoints ω σ ⟶ moduleFamily k} {i j : Fin (n + 1)} (hij : i ≤ j)
  {β : W ⟶ DGAlgebra k} (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)

include hs in
/-- Composites of maps of test points with parts, if one of the maps keeps the level. -/
theorem takes_testEdge_comp {c c' c'' : PartTest o σ} {f : c ⟶ c'} {g : c' ⟶ c''}
    (hl : c.right.level = c'.right.level ∨ c'.right.level = c''.right.level) {ξ η θ : ClassTuple k}
    (hf : Takes (testEdge hG s f) ξ η) (hg : Takes (testEdge hG s g) η θ) :
    Takes (testEdge hG s (f ≫ g)) ξ θ := by
  obtain hl | hl := hl
  exacts [takes_testEdge_comp_left hG hs _ hl hf hg, takes_testEdge_comp_right hG hs _ hl hf hg]

include hs in
/-- Classes move in one way along both sides of a square. -/
theorem takes_testEdge_of_square {a b c d : PartTest o σ} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c}
    {g' : c ⟶ d} (e : f ≫ g = f' ≫ g')
    (hl : a.right.level = b.right.level ∨ b.right.level = d.right.level)
    (hl' : a.right.level = c.right.level ∨ c.right.level = d.right.level)
    {ξ η η' θ : ClassTuple k} (hf : Takes (testEdge hG s f) ξ η)
    (hf' : Takes (testEdge hG s f') ξ η') (hg' : Takes (testEdge hG s g') η' θ) :
    Takes (testEdge hG s g) η θ := by
  obtain ⟨θ', hg⟩ := exists_takes (testEdge hG s g) hf.target
  have h := takes_testEdge_comp hG hs hl hf hg
  rw [e] at h
  rwa [h.unique (takes_testEdge_comp hG hs hl' hf' hg')] at hg

include hs in
/-- **Values of operators move along maps of test points.** -/
theorem IsValue.map {b : Fin (π.obj (σ.obj j)).card} {z z' : T} (f : z ⟶ z')
    {g : o.obj z ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)}
    {g' : o.obj z' ⟶ (SubOperation.toOperation σ).obj (intervalPart σ hij b)} (w : o.map f ≫ g' = g)
    {ξ ξ' : Fin (π.obj (σ.obj i)).card → ClassTuple k} {η η' : ClassTuple k}
    (h : IsValue hG s hij b g ξ η)
    (hξ : ∀ a (ha : positionMap π (σ.map (homOfLE hij)) a = some b),
      Takes (testEdge hG s (pointMap f (g := g ≫ (SubOperation.toOperation σ).map (atInput hij ha))
        (g' := g' ≫ (SubOperation.toOperation σ).map (atInput hij ha))
          (by rw [← Category.assoc, w]))) (ξ a) (ξ' a))
    (hη : Takes (testEdge hG s (pointMap f (g := g ≫ (SubOperation.toOperation σ).map
      (atOutput hij b)) (g' := g' ≫ (SubOperation.toOperation σ).map (atOutput hij b))
        (by rw [← Category.assoc, w]))) η η') :
    IsValue hG s hij b g' ξ' η' := by
  obtain ⟨ζ, hin, hout⟩ := h
  obtain ⟨ζ', hζ⟩ := exists_takes (testEdge hG s (pointMap f w)) hout.source
  refine ⟨ζ', fun a ha => ?_, ?_⟩
  · exact takes_testEdge_of_square hG hs (pointMap_shrink f (atInput hij ha) w _ rfl rfl)
      (Or.inl rfl) (Or.inl rfl) hζ (hin a ha) (hξ a ha)
  · exact takes_testEdge_of_square hG hs (pointMap_shrink f (atOutput hij b) w _ rfl rfl)
      (Or.inl rfl) (Or.inr rfl) hζ hout hη

end SatakeTheory
