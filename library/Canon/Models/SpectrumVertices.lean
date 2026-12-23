import Canon.Models.ConeOverPoint
import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.AlgebraicTopology.Orbispace.DeckTransformation

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed

noncomputable section

namespace SpectrumVertices

open SSet ContractToPoint ConeOverPoint

/-- The map represented by the vertex of a diagram is the diagram.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem homOfVertex_diagramVertex {C D : SSet.{u + 1}} (q : C ⟶ D) :
    homOfVertex (diagramVertex q) = q := by
  rw [homOfVertex, diagramVertex, Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc,
    Category.id_comp]

/-- A diagram `N(ℤ × ℤ) ⟶ S` that is final off the diagonal and has pullback diagonal squares,
as a vertex of the stabilization of `S`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def spectrumOfDiagram (q : nerve (ULift.{u + 1} (ℤ × ℤ)) ⟶ kanComplexNerve.{u})
    (ht : ∀ i j : ℤ, i ≠ j →
      IsHomTerminal kanComplexNerve.{u} (q.app _ (nerveEquiv.symm ⟨(i, j)⟩)))
    (hs : ∀ i : ℤ, IsPullbackSquareOf kanComplexNerve.{u}
      (q.app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
      (q.app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))) :
    (SSet.stabilization SSet.kanComplexNerve.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨diagramVertex q, fun f => by
    rw [simplex_zero_hom_eq_id f, op_id, Functor.map_id_apply]
    change (∀ i j : ℤ, i ≠ j → IsHomTerminal kanComplexNerve.{u}
        ((homOfVertex (diagramVertex q)).app _ (nerveEquiv.symm ⟨(i, j)⟩))) ∧
      ∀ i : ℤ, IsPullbackSquareOf kanComplexNerve.{u}
        ((homOfVertex (diagramVertex q)).app _ (gridSimplex (i, i) (i, i + 1) (i + 1, i + 1)))
        ((homOfVertex (diagramVertex q)).app _ (gridSimplex (i, i) (i + 1, i) (i + 1, i + 1)))
    rw [homOfVertex_diagramVertex]
    exact ⟨ht, hs⟩⟩

/-- The vertex of `Sp` of `spectrumOfDiagram q` has the underlying diagram `q`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem homOfVertex_spectrumOfDiagram (q : nerve (ULift.{u + 1} (ℤ × ℤ)) ⟶ kanComplexNerve.{u})
    (ht) (hs) : homOfVertex ((SSet.stabilization SSet.kanComplexNerve.{u}).ι.app _ (spectrumOfDiagram q ht hs)) = q :=
  homOfVertex_diagramVertex q

/-- The zero spectrum: the constant diagram at `Δ⁰`, a vertex of `Sp`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def zeroSpectrum : (SSet.stabilization SSet.kanComplexNerve.{u} : SSet.{u + 1}) _⦋0⦌ :=
  spectrumOfDiagram (const kanComplexNerve.point.{u})
    (fun i j _ => (congrArg (IsHomTerminal Spc.{u})
      (FinalPoint.const_app_zero (A := nerve (ULift.{u + 1} (ℤ × ℤ))) (Y := Spc.{u}) pt.{u}
        (nerveEquiv.symm ⟨(i, j)⟩))).mpr isHomTerminal_pt)
    (fun _ => isPullbackSquareOf_pt _ _ (fun _ => rfl) fun _ => rfl)

/-- Every value of the zero spectrum is `Δ⁰`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem zeroSpectrum_app (x : (nerve (ULift.{u + 1} (ℤ × ℤ))) _⦋0⦌) :
    (homOfVertex ((SSet.stabilization SSet.kanComplexNerve.{u}).ι.app _ zeroSpectrum)).app _ x =
      (pt.{u} : kanComplexNerve.{u} _⦋0⦌) := by
  change (homOfVertex (diagramVertex (const kanComplexNerve.point.{u}))).app _ x = _
  rw [homOfVertex_diagramVertex]
  exact FinalPoint.const_app_zero _ _

section Second

/-- The Kan complex `V` at `true`, `Δ⁰` at `false`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def objOf (V : Kan.{u}) (b : Bool) : Kan.{u} :=
  match b with
  | true => V
  | false => ptK.{u}

/-- The maps between the values of `objOf`: the identity of `V`, the point `v₀` of `V`, and the
maps to `Δ⁰`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def mapOf (V : Kan.{u}) (v₀ : V.obj _⦋0⦌) (b b' : Bool) : objOf V b ⟶ objOf V b' :=
  match b, b' with
  | true, true => 𝟙 V
  | false, true => ObjectProperty.homMk (yonedaEquiv.symm v₀)
  | true, false => toPtK V
  | false, false => toPtK ptK.{u}

variable (V : Kan.{u})

/-- Two maps into `Δ⁰` are equal.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem hom_to_false_ext (b : Bool) (f g : objOf V b ⟶ objOf V false) : f = g := by
  ext : 1
  exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The corner `(0, 2)` of `ℤ × ℤ`, which lies in no diagonal square.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
abbrev corner : ULift.{u + 1} (ℤ × ℤ) := ⟨(0, 2)⟩

/-- Whether a point of `ℤ × ℤ` is the corner `(0, 2)`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def isCorner (x : ULift.{u + 1} (ℤ × ℤ)) : Bool := decide (x = corner)

/-- A point other than `(0, 2)` is no corner.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem isCorner_false {a b : ℤ} (h : ¬ (a = 0 ∧ b = 2)) :
    isCorner (⟨(a, b)⟩ : ULift.{u + 1} (ℤ × ℤ)) = false := by
  simp only [isCorner, corner, decide_eq_false_iff_not, ULift.up.injEq, Prod.mk.injEq]
  exact h

/-- The corner is the corner.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem isCorner_corner : isCorner corner.{u} = true :=
  decide_eq_true rfl

/-- Between two corners there is only the corner.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem isCorner_between {x y z : ULift.{u + 1} (ℤ × ℤ)} (hxy : x ≤ y) (hyz : y ≤ z)
    (hx : isCorner x = true) (hz : isCorner z = true) : isCorner y = true := by
  simp only [isCorner, decide_eq_true_eq] at hx hz ⊢
  subst hx
  exact le_antisymm (hz ▸ hyz) hxy

/-- The functor `ℤ × ℤ ⥤ Kan` that is `V` at `(0, 2)` and `Δ⁰` elsewhere.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def cornerFunctor (v₀ : V.obj _⦋0⦌) : ULift.{u + 1} (ℤ × ℤ) ⥤ Kan.{u} where
  obj x := objOf V (isCorner x)
  map {x y} _ := mapOf V v₀ (isCorner x) (isCorner y)
  map_id x := by
    generalize isCorner x = b
    cases b
    · exact hom_to_false_ext V false _ _
    · rfl
  map_comp {x y z} f g := by
    have key := isCorner_between (leOfHom f) (leOfHom g)
    generalize isCorner x = bx at key ⊢
    generalize isCorner y = b at key ⊢
    generalize isCorner z = bz at key ⊢
    cases bz
    · exact hom_to_false_ext V _ _ _
    cases b
    · cases bx
      · change mapOf V v₀ false true = toPtK ptK.{u} ≫ mapOf V v₀ false true
        rw [hom_to_false_ext V false (toPtK ptK.{u}) (𝟙 _)]
        exact (Category.id_comp _).symm
      · exact absurd (key rfl rfl) (by simp)
    · cases bx
      · exact (Category.comp_id _).symm
      · exact (Category.comp_id _).symm

/-- The diagram `N(ℤ × ℤ) ⟶ S` of `cornerFunctor`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def cornerDiagram (v₀ : V.obj _⦋0⦌) : nerve (ULift.{u + 1} (ℤ × ℤ)) ⟶ kanComplexNerve.{u} :=
  kanComplexNerve.ofFunctor (cornerFunctor V v₀)

variable {V} in
/-- For a final vertex `V` of `S` with a point `v₀`, the diagram that is `V` at `(0, 2)` and
`Δ⁰` elsewhere is a spectrum object, a vertex of `Sp`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
def spectrumAt (v₀ : V.obj _⦋0⦌)
    (hv : IsHomTerminal kanComplexNerve.{u} (kanComplexNerve.ofKanComplex V)) :
    (SSet.stabilization SSet.kanComplexNerve.{u} : SSet.{u + 1}) _⦋0⦌ :=
  spectrumOfDiagram (cornerDiagram V v₀)
    (fun i j _ => by
      cases h : isCorner (⟨(i, j)⟩ : ULift.{u + 1} (ℤ × ℤ))
      · have e : (cornerDiagram V v₀).app (Opposite.op ⦋0⦌)
            (nerveEquiv.symm (⟨(i, j)⟩ : ULift.{u + 1} (ℤ × ℤ))) = pt.{u} :=
          vertex_ext _ _ (by
            change objOf V (isCorner ⟨(i, j)⟩) = ptK.{u}
            rw [h]
            rfl)
        exact (congrArg (IsHomTerminal Spc.{u}) e).mpr isHomTerminal_pt
      · have e : (cornerDiagram V v₀).app (Opposite.op ⦋0⦌)
            (nerveEquiv.symm (⟨(i, j)⟩ : ULift.{u + 1} (ℤ × ℤ))) =
            kanComplexNerve.ofKanComplex V :=
          vertex_ext _ _ (by
            change objOf V (isCorner ⟨(i, j)⟩) = V
            rw [h]
            rfl)
        exact (congrArg (IsHomTerminal kanComplexNerve.{u}) e).mpr hv)
    (fun i => isPullbackSquareOf_pt _ _
      (fun j => by
        fin_cases j
        · change objOf V (isCorner ⟨(i, i)⟩) = ptK.{u}
          rw [isCorner_false (by omega)]
          rfl
        · change objOf V (isCorner ⟨(i, i + 1)⟩) = ptK.{u}
          rw [isCorner_false (by omega)]
          rfl
        · change objOf V (isCorner ⟨(i + 1, i + 1)⟩) = ptK.{u}
          rw [isCorner_false (by omega)]
          rfl)
      (fun j => by
        fin_cases j
        · change objOf V (isCorner ⟨(i, i)⟩) = ptK.{u}
          rw [isCorner_false (by omega)]
          rfl
        · change objOf V (isCorner ⟨(i + 1, i)⟩) = ptK.{u}
          rw [isCorner_false (by omega)]
          rfl
        · change objOf V (isCorner ⟨(i + 1, i + 1)⟩) = ptK.{u}
          rw [isCorner_false (by omega)]
          rfl))

variable {V} in
/-- The spectrum `spectrumAt` is not the zero spectrum when `V` is not `Δ⁰`: its value at
`(0, 2)` is `V`.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem spectrumAt_ne_zero (v₀ : V.obj _⦋0⦌)
    (hv : IsHomTerminal kanComplexNerve.{u} (kanComplexNerve.ofKanComplex V))
    (hne : kanComplexNerve.ofKanComplex V ≠ kanComplexNerve.point.{u}) :
    spectrumAt v₀ hv ≠ zeroSpectrum := by
  intro h
  have e := congrArg (fun E => (homOfVertex ((SSet.stabilization SSet.kanComplexNerve.{u}).ι.app _ E)).app
    (Opposite.op ⦋0⦌) (nerveEquiv.symm corner.{u})) h
  change (homOfVertex (diagramVertex (cornerDiagram V v₀))).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm corner.{u}) =
    (homOfVertex (diagramVertex (const kanComplexNerve.point.{u} :
      nerve (ULift.{u + 1} (ℤ × ℤ)) ⟶ kanComplexNerve.{u}))).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm corner.{u}) at e
  rw [homOfVertex_diagramVertex, homOfVertex_diagramVertex] at e
  refine hne (Eq.trans ?_ (e.trans (FinalPoint.const_app_zero _ _)))
  exact vertex_ext _ _ (by
    change V = objOf V (isCorner corner.{u})
    rw [isCorner_corner.{u}]
    rfl)

end Second

/-- Given a final vertex of `S` other than `Δ⁰` (with a point), `Sp` has two distinct vertices.
See more: Lurie, Higher Algebra, §1.4, unnumbered prose.
Catalogue: none; auxiliary to ht-def-parametrized-spectra. -/
theorem spectra_exists_ne_of_final (V : Kan.{u}) (v₀ : V.obj _⦋0⦌)
    (hv : IsHomTerminal kanComplexNerve.{u} (kanComplexNerve.ofKanComplex V))
    (hne : kanComplexNerve.ofKanComplex V ≠ kanComplexNerve.point.{u}) :
    ∃ E E' : (SSet.stabilization SSet.kanComplexNerve.{u} : SSet.{u + 1}) _⦋0⦌, E ≠ E' :=
  ⟨_, _, spectrumAt_ne_zero v₀ hv hne⟩

end SpectrumVertices
