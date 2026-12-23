/-
Khovanov's field theory, degree by degree, from the dotted cobordisms.
-/
import Canon.BarNatan.KhovanovHomology
import Canon.Khovanov.ColouredHomology.DegreePart
import Canon.Lemmas.BarNatan.DottedKhovanov
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank

/-!
# The two forms of Khovanov's field theory

The library has Khovanov's field theory twice: `BarNatan.khovanovTQFT` is given by the Frobenius
algebra with the basis `v₊`, `v₋`, and `BarNatan.ShiftedDotted.tqftPart` by the dotted cobordisms
out of the empty collection of circles, degree by degree.  Over the integers they agree: the part
of degree `j` of the second at `O{m}` is the part of degree `j - m` of the first at `O`
(`SharedLemmasB.DottedFieldTheory.partEquiv`), and cobordisms without dots act alike
(`SharedLemmasB.DottedFieldTheory.partEquiv_map`).
-/

open CategoryTheory

namespace SharedLemmasB.DottedFieldTheory

open BarNatan

/-- A combination of dotted disks is homogeneous exactly when its coefficients vanish outside one
degree. -/
theorem mem_homogeneous_iff {R : Type} [CommRing R] {O : Smoothing 0} {d : ℤ}
    (f : Cob3Dotl.of R (Smoothing.circles 0) ⟶ Cob3Dotl.of R O) :
    f ∈ Cob3Dotl.homogeneous R (Smoothing.circles 0) O d ↔
      ∀ S, dottedEval R (Smoothing.circles 0) O f S ≠ 0 → O.stateDegree S = d := by
  classical
  rw [Cob3Dotl.homogeneous_eq_span_dotDisks]
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨T, rfl⟩ := hx
      intro S hS
      have h : dottedEval R (Smoothing.circles 0) O
          (Cob3Dotl.homMk R (DottedCobordism.dotDisks _ O T.1)) = Pi.single T.1 1 :=
        dottedEvalEquiv_homMk_dotDisks R _ O T.1
      rw [h] at hS
      by_cases hST : S = T.1
      · rw [hST, T.2]
      · exact absurd (Pi.single_eq_of_ne hST _) hS
    | zero => exact fun S hS => absurd (by rw [map_zero]; rfl) hS
    | add x y _ _ hx hy =>
      intro S hS
      rw [map_add, Pi.add_apply] at hS
      by_cases h : dottedEval R (Smoothing.circles 0) O x S = 0
      · exact hy S fun h' => hS (by rw [h, h', add_zero])
      · exact hx S h
    | smul a x _ hx =>
      refine fun S hS => hx S fun h => hS ?_
      rw [map_smul, Pi.smul_apply, h, smul_zero]
  · intro h
    rw [← (dottedDisksBasis R (Smoothing.circles 0) O).sum_repr f]
    refine Submodule.sum_mem _ fun T _ => ?_
    by_cases hT : dottedEval R (Smoothing.circles 0) O f T = 0
    · have h0 : (dottedDisksBasis R (Smoothing.circles 0) O).repr f T = 0 := hT
      rw [h0, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨T, h T hT⟩, ?_⟩)
      exact (dottedDisksBasis_apply R (Smoothing.circles 0) O T).symm

variable {O O' : Smoothing 0} {m m' j : ℤ}

/-- **The dotted field theory is Khovanov's field theory, degree by degree.**  The part of degree
`j` at the collection `O{m}`, shifted by `m`, is the part of degree `j - m` of Khovanov's theory
at `O`; the isomorphism takes the coefficients of the dotted disks. -/
noncomputable def partEquiv (O : Smoothing 0) (m j : ℤ) :
    (ShiftedDotted.tqftPart ℤ).obj (ShiftedDotted.of ℤ O m) j ≃+
      (khovanovTQFT.obj (Cob3l.of O)).part (j - m) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun f => ⟨dottedEval ℤ (Smoothing.circles 0) O
        ((ShiftedDotted.forget ℤ 0).map f), (mem_homogeneous_iff _).mp f.property⟩)
      fun f g => Subtype.ext (map_add (dottedEval ℤ (Smoothing.circles 0) O) _ _))
    ⟨fun f g h => WideSubcategory.hom_ext _
        ((dottedEval_bijective_of_isEmpty ℤ _ _).1 (congrArg Subtype.val h)),
      fun v => by
        obtain ⟨f, hf⟩ := (dottedEval_bijective_of_isEmpty ℤ (Smoothing.circles 0) O).2 v.1
        refine ⟨ShiftedDotted.homMk ℤ f ((mem_homogeneous_iff f).mpr (hf ▸ v.2)), Subtype.ext hf⟩⟩

/-- The isomorphisms are natural for the cobordisms without dots: such a cobordism, read as a
morphism of degree `0` between shifted collections, acts as Khovanov's theory does. -/
theorem partEquiv_map (φ : ShiftedDotted.of ℤ O m ⟶ ShiftedDotted.of ℤ O' m')
    (g : Cob3l.of O ⟶ Cob3l.of O')
    (h : (ShiftedDotted.forget ℤ 0).map φ = (Cob3l.toDotted ℤ 0).map g)
    (f : (ShiftedDotted.tqftPart ℤ).obj (ShiftedDotted.of ℤ O m) j) :
    (partEquiv O' m' j (((ShiftedDotted.tqftPart ℤ).map φ j).hom f)).1 =
      (khovanovTQFT.map g).hom.hom (partEquiv O m j f).1 := by
  change dottedEval ℤ (Smoothing.circles 0) O'
    ((ShiftedDotted.forget ℤ 0).map f ≫ (ShiftedDotted.forget ℤ 0).map φ) = _
  rw [h]
  refine (dottedEval_comp _ _).trans (funext fun S => ?_)
  exact dottedFunctor_map_toDotted ℤ g (dottedEval ℤ (Smoothing.circles 0) O
    ((ShiftedDotted.forget ℤ 0).map f)) S

end SharedLemmasB.DottedFieldTheory
