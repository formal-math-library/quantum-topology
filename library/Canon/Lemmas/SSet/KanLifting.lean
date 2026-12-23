import Canon.Lemmas.SSet.Anodyne

/-!
# Kan complexes lift against monomorphic weak equivalences

Restriction along a monomorphism `i : A ⟶ B`, between the function complexes into a Kan complex
`K`, is a Kan fibration, so it lifts edges with a prescribed source. A weak equivalence `i` has,
for every `g : A ⟶ K`, a map `h : B ⟶ K` with `i ≫ h` homotopic to `g`; lifting the homotopy,
an edge of the function complex from `A`, moves `h` to an extension of `g` itself. Hence a Kan
complex has the right lifting property against the monomorphisms that are weak equivalences, and
over a category with a terminal object the constant diagram at a Kan complex is injectively
fibrant.
-/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u v w

namespace SSet.KanHomotopy

open SSet CartesianMonoidalCategory MonoidalClosed HomotopicalAlgebra modelCategoryQuillen

/-- A Kan fibration lifts the target of an edge whose source is the image of a vertex: there is
a vertex over the target. -/
theorem exists_vertex_of_fibration {E B : SSet.{u}} (ρ : E ⟶ B) [Fibration ρ] (x : E _⦋0⦌)
    {y : B _⦋0⦌} (e : SSet.Edge (ρ.app _ x) y) : ∃ x' : E _⦋0⦌, ρ.app _ x' = y := by
  have hl : HasLiftingProperty (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ :=
    anodyneExtensions.horn_ι (n := 1) 0 ρ (by
      rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq : CommSq ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫ SSet.const x)
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ (yonedaEquiv.symm e.edge) := ⟨by
    apply horn.hom_ext
    intro j hj
    obtain rfl : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    rw [← horn.yonedaEquiv_ι, ← yonedaEquiv_comp, ← yonedaEquiv_comp, Category.assoc,
      horn.ι_ι_assoc, horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      e.src_eq, SSet.const_comp, SSet.comp_const, yonedaEquiv_const]⟩
  refine ⟨yonedaEquiv (stdSimplex.δ 0 ≫ sq.lift), ?_⟩
  rw [← yonedaEquiv_comp, Category.assoc, sq.fac_right, stdSimplex.δ_comp_yonedaEquiv_symm,
    Equiv.apply_symm_apply, e.tgt_eq]

/-- Every vertex of the function complex is the vertex of a map. -/
theorem funVertex_surjective {X Y : SSet.{u}} (w : ((ihom X).obj Y) _⦋0⦌) :
    ∃ l : X ⟶ Y, funVertex l = w := by
  refine ⟨lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫ uncurry (yonedaEquiv.symm w), ?_⟩
  have h : fst X Δ[0] ≫ lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [funVertex, reassoc_of% h, curry_uncurry, Equiv.apply_symm_apply]

/-- A map is determined by its vertex in the function complex. -/
theorem funVertex_injective {X Y : SSet.{u}} :
    Function.Injective (funVertex : (X ⟶ Y) → ((ihom X).obj Y) _⦋0⦌) := by
  intro f g h
  have h' := curry_injective (yonedaEquiv.injective h)
  simpa using congrArg (fun φ => lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X) ≫ φ) h'

/-- A Kan complex has the right lifting property against the monomorphisms that are weak
equivalences: a map `g : A ⟶ K` extends along `i : A ⟶ B`. -/
theorem exists_extension_of_weakEquivalences {A B K : SSet.{u}} [KanComplex K] (i : A ⟶ B)
    [Mono i] (hi : SSet.weakEquivalences i) (g : A ⟶ K) : ∃ l : B ⟶ K, i ≫ l = g := by
  obtain ⟨h, ⟨H⟩⟩ := (hi K inferInstance).1 g
  obtain ⟨w, hw⟩ := exists_vertex_of_fibration ((MonoidalClosed.pre i).app K) (funVertex h)
    (y := funVertex g) (by rw [pre_app_funVertex]; exact homotopyEdge H)
  obtain ⟨l, rfl⟩ := funVertex_surjective w
  exact ⟨l, funVertex_injective (by rw [← pre_app_funVertex]; exact hw)⟩

/-- Over a category with a terminal object, the constant diagram at a Kan complex is injectively
fibrant: a map from a diagram to a constant diagram is determined by its component at the
terminal object, and that component extends along a monomorphic weak equivalence. -/
theorem injectiveFibrations_const_of_kanComplex {J : Type v} [Category.{w} J] {t : J}
    (ht : IsTerminal t) (K : SSet.{u}) [KanComplex K] :
    SimplicialPresheaf.injectiveFibrations J (terminal.from ((Functor.const J).obj K)) := by
  intro A B i hi
  have : Mono (i.app t) := hi.1 t
  refine ⟨fun {f g} _ => ?_⟩
  obtain ⟨l₀, hl₀⟩ := exists_extension_of_weakEquivalences (K := K) (i.app t) (hi.2 t) (f.app t)
  have hnat : ∀ ⦃j j' : J⦄ (φ : j ⟶ j'), B.map φ ≫ B.map (ht.from j') ≫ l₀ =
      (B.map (ht.from j) ≫ l₀) ≫ ((Functor.const J).obj K).map φ := fun j j' φ => by
    rw [← Category.assoc, ← B.map_comp, ht.hom_ext (φ ≫ ht.from j') (ht.from j)]
    exact (Category.comp_id _).symm
  let l : B ⟶ (Functor.const J).obj K :=
    { app := fun j => B.map (ht.from j) ≫ l₀, naturality := hnat }
  refine ⟨⟨⟨l, ?_, terminal.hom_ext _ _⟩⟩⟩
  ext j : 2
  have hf : A.map (ht.from j) ≫ f.app t = f.app j :=
    (f.naturality (ht.from j)).trans (Category.comp_id _)
  change i.app j ≫ B.map (ht.from j) ≫ l₀ = f.app j
  rw [← Category.assoc, ← i.naturality, Category.assoc, hl₀, hf]

end SSet.KanHomotopy
