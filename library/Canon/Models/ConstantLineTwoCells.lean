import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace ConstantLineTwoCells

open CategoryTheory.NFoldSimplicialObject

attribute [local instance] ConstPlumbing.deltaGeneratedSpace_I

/-- The one-point Delta-generated space.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The constant 2-fold simplicial space at the point, the terminal (∞,2)-category.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev pt₂ : NFoldSimplicialObject 2 DeltaGenerated.{0} := (Functor.const _).obj pt

/-- In the terminal (∞,2)-category any two points of `Hom(x, y)` at one level are equal.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem pt₂_oneMorphism_eq (x y : pt₂.obj fun _ => op ⦋0⦌) (k : Fin 1 → SimplexCategoryᵒᵖ)
    (f g : (homObject pt₂ x y).obj k) : f = g := by
  obtain ⟨⟨γ, e, δ⟩, hf⟩ := f
  obtain ⟨⟨γ', e', δ'⟩, hg⟩ := g
  have h1 : γ = γ' := ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _
  have h2 : e = e' := Subsingleton.elim (α := PUnit.{1}) _ _
  have h3 : δ = δ' := ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit.{1}) _ _
  subst h1 h2 h3
  rfl

/-- In the terminal (∞,2)-category any two 2-morphisms with one boundary are equal.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem pt₂_twoMorphism_eq (x y : pt₂.obj fun _ => op ⦋0⦌)
    (f g : (homObject pt₂ x y).obj fun _ => op ⦋0⦌)
    (a b : (homObject (homObject pt₂ x y) f g).obj fun _ => op ⦋0⦌) : a = b := by
  obtain ⟨⟨γ, e, δ⟩, ha⟩ := a
  obtain ⟨⟨γ', e', δ'⟩, hb⟩ := b
  have h1 : γ = γ' := ContinuousMap.ext fun _ => pt₂_oneMorphism_eq x y _ _ _
  have h2 : e = e' := pt₂_oneMorphism_eq x y _ _ _
  have h3 : δ = δ' := ContinuousMap.ext fun _ => pt₂_oneMorphism_eq x y _ _ _
  subst h1 h2 h3
  rfl

/-- The Euclidean space `ℝⁿ` as the type `Fin n → ℝ`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev E (n : ℕ) : Type := Fin n → ℝ

/-- `ℝⁿ` is Delta-generated: it is one of the generating spaces.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem deltaGeneratedSpace_E (n : ℕ) : DeltaGeneratedSpace (E n) :=
  inferInstanceAs (Topology.IsGeneratedBy (fun n : ℕ => Fin n → ℝ) ((fun n : ℕ => Fin n → ℝ) n))

attribute [local instance] deltaGeneratedSpace_E

/-- The square `I × I` is Delta-generated, a retract of `ℝ²`.

Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem deltaGeneratedSpace_square : DeltaGeneratedSpace (I × I) :=
  ConstPlumbing.deltaGeneratedSpace_of_retract (m := 2)
    (fun v => (Set.projIcc 0 1 zero_le_one (v 0), Set.projIcc 0 1 zero_le_one (v 1)))
    (by fun_prop) (fun s => ![(s.1 : ℝ), s.2]) (by fun_prop) (fun s => by ext <;> simp)

attribute [local instance] deltaGeneratedSpace_square

/-- A map from a Delta-generated space into a space is continuous into its Delta-generated
coreflection as soon as it is continuous into the space.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem continuous_into_coreflection {Z : Type} [TopologicalSpace Z] [DeltaGeneratedSpace Z]
    (T : TopCat.{0}) (g : Z → T) (hg : Continuous g) :
    Continuous (X := Z) (Y := (TopCat.toDeltaGenerated.obj T : Type)) g :=
  (Topology.IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun n : ℕ => Fin n → ℝ) g).2 hg

/-- The line `ℝ¹` as a Delta-generated space.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev R : DeltaGenerated.{0} := DeltaGenerated.of (E 1)

/-- The constant 2-fold simplicial space at the line: a 2-fold simplicial space (Segal and
completeness not proved here).

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev XR : NFoldSimplicialObject 2 DeltaGenerated.{0} := (Functor.const _).obj R

/-- The object `0` of `XR`.

Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev o : XR.obj fun _ => op ⦋0⦌ := (0 : E 1)

/-- The 1-fold simplicial space `Hom_XR(o, o)`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev W : NFoldSimplicialObject 1 DeltaGenerated.{0} := homObject XR o o

/-- The point `(t ↦ c t, c, t ↦ c (1 - t))` of `Hom_XR(o, o)` at any level: the 1-simplex at `c`
with straight paths from `o` and back to `o`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
def loopAt (c : ℝ) (k : Fin 1 → SimplexCategoryᵒᵖ) : W.obj k :=
  (⟨(⟨fun t => fun _ => c * t, by fun_prop⟩, fun _ => c,
      ⟨fun t => fun _ => c * (1 - (t : ℝ)), by fun_prop⟩),
    show (fun _ => c * ((0 : I) : ℝ)) = (0 : E 1) by funext; simp,
    show (fun _ => c * ((1 : I) : ℝ)) = (fun _ => c) by funext; simp,
    show (fun _ => c * (1 - ((0 : I) : ℝ))) = (fun _ => c) by funext; simp,
    show (fun _ => c * (1 - ((1 : I) : ℝ))) = (0 : E 1) by funext; simp⟩ :
    homSpace XR o o k)

/-- `loopAt` depends continuously on its parameter.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem loopAt_continuous {Z : Type} [TopologicalSpace Z] [DeltaGeneratedSpace Z]
    (c : Z → ℝ) (hc : Continuous c) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    Continuous (fun z => loopAt (c z) k) := by
  refine continuous_into_coreflection (TopCat.of (homSpace XR o o k))
    (fun z => (loopAt (c z) k : homSpace XR o o k)) ?_
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : Z × I => fun _ : Fin 1 => c p.1 * (p.2 : ℝ)
    fun_prop
  · change Continuous fun z => fun _ : Fin 1 => c z
    fun_prop
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    change Continuous fun p : Z × I => fun _ : Fin 1 => c p.1 * (1 - (p.2 : ℝ))
    fun_prop

/-- The identity 1-morphism `f = 1_o` of `XR`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev f : W.obj fun _ => op ⦋0⦌ := idLoop XR o

/-- The constant point `(0, 0, 0)` of `Hom_XR(o, o)` at any level.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev zeroLoop (k : Fin 1 → SimplexCategoryᵒᵖ) : W.obj k :=
  (⟨(⟨fun _ => fun _ => 0, continuous_const⟩, fun _ => 0, ⟨fun _ => fun _ => 0, continuous_const⟩),
    rfl, rfl, rfl, rfl⟩ : homSpace XR o o k)

/-- `loopAt 0` is the constant point.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem loopAt_zero (k : Fin 1 → SimplexCategoryᵒᵖ) : loopAt 0 k = zeroLoop k := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext t
    show (fun _ : Fin 1 => (0 : ℝ) * (t : ℝ)) = (0 : E 1)
    funext; simp
  · rfl
  · ext t
    show (fun _ : Fin 1 => (0 : ℝ) * (1 - (t : ℝ))) = (0 : E 1)
    funext; simp

/-- The unique level of a 0-fold simplicial space.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
abbrev k0 : Fin 0 → SimplexCategoryᵒᵖ := fun _ => op ⦋0⦌

/-- The 2-morphism `f ⇒ f` of `XR` with middle 1-simplex `loopAt r` of `Hom_XR(o, o)`, joined
to `f` by the straight paths `s ↦ loopAt (r s)` and `s ↦ loopAt (r (1 - s))`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
def twoMor (r : ℝ) : (homObject W f f).obj k0 :=
  (⟨(⟨fun s => loopAt (r * s) _, loopAt_continuous (fun s : I => r * s) (by fun_prop) _⟩,
      loopAt r _,
      ⟨fun s => loopAt (r * (1 - s)) _, loopAt_continuous (fun s : I => r * (1 - s))
        (by fun_prop) _⟩),
    show loopAt (r * ((0 : I) : ℝ)) _ = zeroLoop _ by
      rw [Set.Icc.coe_zero, mul_zero]; exact loopAt_zero _,
    show loopAt (r * ((1 : I) : ℝ)) _ = loopAt r _ by rw [Set.Icc.coe_one, mul_one],
    show loopAt (r * (1 - ((0 : I) : ℝ))) _ = loopAt r _ by
      rw [Set.Icc.coe_zero, sub_zero, mul_one],
    show loopAt (r * (1 - ((1 : I) : ℝ))) _ = zeroLoop _ by
      rw [Set.Icc.coe_one, sub_self, mul_zero]; exact loopAt_zero _⟩ : homSpace W f f k0)

/-- `twoMor 0` is the identity 2-morphism `1_f`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem twoMor_zero : twoMor 0 = idLoop W f := by
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext s
    show loopAt (0 * (s : ℝ)) _ = zeroLoop _
    rw [zero_mul]; exact loopAt_zero _
  · exact loopAt_zero _
  · ext s
    show loopAt (0 * (1 - (s : ℝ))) _ = zeroLoop _
    rw [zero_mul]; exact loopAt_zero _

/-- `twoMor` depends continuously on its parameter in the interval.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem twoMor_continuous : Continuous (fun r : I => twoMor r) := by
  refine continuous_into_coreflection (TopCat.of (homSpace W f f k0))
    (fun r : I => (twoMor r : homSpace W f f k0)) ?_
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact loopAt_continuous (fun p : I × I => (p.1 : ℝ) * p.2) (by fun_prop) _
  · exact loopAt_continuous (fun r : I => (r : ℝ)) (by fun_prop) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact loopAt_continuous (fun p : I × I => (p.1 : ℝ) * (1 - p.2)) (by fun_prop) _

/-- `twoMor 1` and the identity 2-morphism `1_f` are different points: their middle 1-simplices
pass through `1` and `0`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem twoMor_one_ne : twoMor 1 ≠ idLoop W f := by
  intro h
  have h' := congrArg (fun z : (homObject W f f).obj k0 =>
    ((z : homSpace W f f k0).1.2.1 : homSpace XR o o _).1.2.1 0) h
  change (1 : ℝ) = 0 at h'
  exact one_ne_zero h'

/-- `twoMor 1` and the identity 2-morphism `1_f` are joined by a path in the space of
2-morphisms `f ⇒ f`.

See more: none.
Catalogue: none; auxiliary to qt-def-having-adjoints-for-k-morphisms. -/
theorem joined_idLoop_twoMor_one : Joined (idLoop W f) (twoMor 1) :=
  ⟨{ toFun := (fun r : I => twoMor r)
     continuous_toFun := twoMor_continuous
     source' := by
      show twoMor ((0 : I) : ℝ) = _
      rw [Set.Icc.coe_zero]; exact twoMor_zero
     target' := by
      show twoMor ((1 : I) : ℝ) = _
      rw [Set.Icc.coe_one] }⟩

end ConstantLineTwoCells
