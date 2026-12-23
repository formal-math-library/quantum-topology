import Canon.Lemmas.MainEquivalence.Zeros.GluedSection
import Canon.Lemmas.MainEquivalence.Zeros.RegularIdeal

/-!
# The line of a divisor

An ideal with regular equations is the ideal of a section of a line. In particular finitely many
points of a curve over any base are the zeros of a section of a line.

## Main results

* `MainEquivalence.SectionOfLine.exists_line`
* `MainEquivalence.SectionOfLine.exists_line_hasZeros`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace MainEquivalence.SectionOfLine

section

open scoped MonObj

variable {k : Type u} [Field k] {Y Z : Over (Spec (CommRingCat.of k))} {J : Y.left.IdealSheafData}

/-- Near each point the ideal is that of a function. -/
theorem exists_equation (hJ : HasRegularEquations J) (y : Y.left) :
    ∃ V : Y.left.Opens, y ∈ V ∧ ∃ e : openOver V ⟶ lineMonoid k,
      J.comap (openι V).left = (lineZero k).comap e.left := by
  obtain ⟨V, hy, -, f, -, hf⟩ := hJ.exists_le (U := ⊤) (y := y) trivial
  have hV : IsAffine (openOver V.1).left := V.2
  obtain ⟨e, he⟩ := exists_coordinateOfMap_eq (Z := openOver V.1)
    ((openι V.1).left.appLE V.1 ⊤ (Scheme.Opens.ι_preimage_self V.1).ge f)
  refine ⟨V.1, hy, e, Scheme.IdealSheafData.ext_of_isAffine ?_⟩
  rw [ideal_comap_lineZero, he]
  refine (Scheme.IdealSheafData.ideal_comap_eq_map _ _ V ⟨⊤, isAffineOpen_top _⟩
    (Scheme.Opens.ι_preimage_self V.1).ge).trans ?_
  rw [hf, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z => Ideal.span {z})
    (ConcreteCategory.congr_hom ((openOver V.1).left.presheaf.map_id _) _).symm

/-- The ideal of a function does not change if this is multiplied by an invertible function. -/
theorem comap_lineZero_mul (f : Z ⟶ lineMonoid k) (u : Z ⟶ lineUnits k) :
    (lineZero k).comap (f * u ≫ lineUnitsInclusion k).left = (lineZero k).comap f.left := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [ideal_comap_lineZero, ideal_comap_lineZero, coordinateOfMap_mul, map_mul,
    coordinateOfMap_lineUnitsInclusion]
  exact Ideal.span_singleton_mul_right_unit ((MultiplicativePoint.isUnit_coordinate u).map _) _

theorem ideal_eq_of_comap_eq {X : Scheme.{u}} {I J : X.IdealSheafData} {W : X.affineOpens}
    (h : I.comap W.1.ι = J.comap W.1.ι) : I.ideal W = J.ideal W := by
  have : IsAffine W.1.toScheme := W.2
  have h' := congrArg (fun I => (I.ideal ⟨⊤, isAffineOpen_top _⟩).map W.1.topIso.hom.hom) h
  simpa only [Scheme.IdealSheafData.ideal_comap_opensι, Ideal.map_map, ← CommRingCat.hom_comp,
    Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id] using h'

/-- **An ideal with regular equations is the ideal of a section of a line.** -/
theorem exists_line (hJ : HasRegularEquations J) :
    ∃ (L : SchemeTorsor (lineUnits k) Y) (s : SectionOfLine L),
      J.comap L.proj.left = (lineZero k).comap s.toFun.left := by
  let S : Y.left.Opens → Prop := fun V => ∃ e : openOver V ⟶ lineMonoid k,
    J.comap (openι V).left = (lineZero k).comap e.left
  have hS : ∀ V' V, V' ≤ V → S V → S V' := fun V' V h ⟨e, he⟩ => ⟨openIncl h ≫ e, by
    rw [← openIncl_ι h, Over.comp_left, Over.comp_left, Scheme.IdealSheafData.comap_comp, he,
      Scheme.IdealSheafData.comap_comp]⟩
  choose e he using fun i : {V // S V} => i.2
  have hr (i : {V // S V}) : HasRegularEquations ((lineZero k).comap (e i).left) := by
    have : Flat (openι i.1).left := inferInstanceAs (Flat i.1.ι)
    exact he i ▸ hJ.comap _
  have hc {V' V : Y.left.Opens} (h : V' ≤ V) (hV : S V) :
      ∃ c : openOver V' ⟶ lineUnits k,
        e ⟨V', hS _ _ h hV⟩ * c ≫ lineUnitsInclusion k = openIncl h ≫ e ⟨V, hV⟩ := by
    refine exists_mul_lineUnitsInclusion_eq (hr _) ?_
    rw [← he, Over.comp_left, Scheme.IdealSheafData.comap_comp, ← he,
      ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, openIncl_ι]
  choose c hc using @hc
  have hcc {V'' V' V : Y.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V) :
      c (h'.trans h) hV = (openIncl h' ≫ c h hV) * c h' (hS _ _ h hV) := by
    refine eq_of_mul_lineUnitsInclusion_eq (hr ⟨V'', hS _ _ (h'.trans h) hV⟩) ?_
    rw [hc, mul_comp_lineUnitsInclusion, mul_left_comm, hc, mul_comm, Category.assoc,
      ← MonObj.comp_mul, hc, ← Category.assoc, openIncl_comp]
  have hcov := exists_equation (k := k) hJ
  have : Flat (lineUnits k).hom :=
    inferInstanceAs (Flat (ClassicalLanglands.ClassifyingStack.multiplicativeGroup k).hom)
  have : LocallyOfFinitePresentation (lineUnits k).hom := inferInstanceAs
    (LocallyOfFinitePresentation (ClassicalLanglands.ClassifyingStack.multiplicativeGroup k).hom)
  obtain ⟨P, π, inst, hP, hflat, hsurj, hlfp, σ, hσ, hσc⟩ :=
    exists_torsor_of_cocycle S hS hcov c hcc
  let F : SchemeTorsor (lineUnits k) Y :=
    { tot := P
      proj := π
      action := GrpObj.RightAction.ofPoints RightActObj.act RightActObj.act_one RightActObj.act_mul
      act_proj := hP.w
      isPullback := hP
      flat := hflat
      surjective := hsurj
      locallyOfFinitePresentation := hlfp }
  obtain ⟨s, hs⟩ := exists_of_frames (F := F) hS (σ := fun i => σ i.2) (fun i => hσ i.2) (e := e)
    (fun i j h => ⟨c h i.2, hσc h i.2, hc h i.2⟩) hcov
  refine ⟨F, s, ?_⟩
  choose V hV eV using fun p : F.tot.left => hcov (F.proj.left p)
  choose W hW hp hWV using fun p : F.tot.left =>
    exists_isAffineOpen_mem_and_subset (U := F.proj.left ⁻¹ᵁ V p) (hV p)
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun p => ⟨W p, hW p⟩)
    (top_le_iff.1 fun p _ => TopologicalSpace.Opens.mem_iSup.2 ⟨p, hp p⟩) fun p => ?_
  have h : (J.comap F.proj.left).comap (W p).ι =
      ((lineZero k).comap s.toFun.left).comap (W p).ι := by
    let z : openOver (W p) ⟶ F.tot := openι (W p)
    obtain ⟨t, ht, -⟩ := openOver_lift (V p) (z ≫ F.proj) (by
      rintro _ ⟨x, rfl⟩
      exact hWV p x.2)
    obtain ⟨w, hw, -⟩ := F.existsUnique_translation (t ≫ σ (eV p)) z (by
      rw [Category.assoc, hσ, ht])
    have h := s.lift_act_mul (t ≫ σ (eV p)) w
    rw [← Category.assoc, hw, Category.assoc, hs ⟨V p, eV p⟩] at h
    have h₁ := comap_lineZero_mul (z ≫ s.toFun) w
    rw [h, Over.comp_left, Scheme.IdealSheafData.comap_comp, ← he,
      ← Scheme.IdealSheafData.comap_comp, ← Over.comp_left, ht, Over.comp_left, Over.comp_left,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp] at h₁
    exact h₁
  exact ideal_eq_of_comap_eq (W := ⟨W p, hW p⟩) h

end

/-- **Finitely many points of a curve over any base are the zeros of a section of a line.** -/
theorem exists_line_hasZeros {k : Type u} [Field k] [IsAlgClosed k]
    {X S : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {ι : Type*} [Fintype ι]
    (x : ι → (S ⟶ X)) :
    ∃ (L : SchemeTorsor (lineUnits k) (X ⊗ S)) (s : SectionOfLine L), s.HasZeros x :=
  exists_line (hasRegularEquations_graphsIdeal_family x)

end MainEquivalence.SectionOfLine

end
