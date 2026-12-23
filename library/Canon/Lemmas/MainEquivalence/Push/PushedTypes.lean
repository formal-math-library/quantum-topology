import Canon.Lemmas.MainEquivalence.Push.TypeMaps

/-!
# The type of a bundle with a push

Let `V₀` be the push of a bundle `V` for `M` along a section of a line, for a cocharacter that is
central in `M`.  A bundle for `P` whose push along the section has type `V₀` has type `V`, in one
way only.

## Main result

* `MainEquivalence.TypePush.existsUnique_type`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X P M : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj M]
  {π : P ⟶ M} [IsMonHom π] {c : Contraction P} {c' : Contraction M}

/-- The cocycle of the push, in the quotient where the cocharacter is central. -/
theorem pushCocycle_comp_eq_centralMul (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    {Y : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y} (s : SectionOfLine L)
    (E : SchemeTorsor P Y) : pushCocycle c s E ≫ π =
      snd _ _ ≫ π ▷ lineUnits k ≫ centralMul c'.cocharacter := by
  rw [pushCocycle, MonObj.mul_comp, Category.assoc, hc.act_comp, hc', centralMul,
    MonObj.comp_mul, MonObj.comp_mul]
  simp [hc.cocharacter_comp]

variable [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom]

/-- A torsor whose push is induced to the push of `T` is induced to `T`, in one way. -/
theorem PushMap.existsUnique_mapOver_induced (hc' : c'.act = snd _ _) (hc : c.IsCompatible c' π)
    {Y Y₀ Z Z₀ : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Z}
    {s : SectionOfLine L} {T : SchemeTorsor M Z} {T₀ : SchemeTorsor M Z₀} {q₀ : Z ⟶ Z₀}
    (t : PushMap c' s T q₀ T₀) {E : SchemeTorsor P Y} {F : SchemeTorsor P Y₀} {q : Y ⟶ Z}
    {g : Y ⟶ Y₀} {g₀ : Y₀ ⟶ Z₀} (hg : g ≫ g₀ = q ≫ q₀) (m : PushMap c (s.pullback q) E g F)
    {e₀ : F.tot ⟶ T₀.tot} (he₀ : e₀ ≫ T₀.proj = F.proj ≫ g₀)
    (hb : F.act ≫ e₀ = lift (fst _ _ ≫ e₀) (snd _ _ ≫ π) ≫ T₀.act)
    {r : MapOver q (inducedAlong π E) T → ((E.prod (L.pullback q)).tot ⟶ (T.prod L).tot)}
    (hr₁ : ∀ τ, r τ ≫ T.prodFst L = E.prodFst _ ≫ toInducedAlong π E ≫ τ.hom)
    (hr₂ : ∀ τ, r τ ≫ T.prodSnd L = E.prodSnd _ ≫ L.pullbackFst q) :
    ∃! τ : MapOver q (inducedAlong π E) T, m.hom ≫ e₀ = r τ ≫ t.hom := by
  have := c'.isMonHom
  have h₁ := t.act_hom.trans (congrArg (fun κ => lift (fst _ _ ≫ t.hom) κ ≫ T₀.act)
    (pushCocycle_eq_centralMul hc' s T))
  have H := SchemeTorsor.isPullback_of_twist t.hom_proj h₁
  let ψ : (E.prod (L.pullback q)).tot ⟶ (T.prod L).tot :=
    H.lift (m.hom ≫ e₀) (E.prodSnd _ ≫ L.pullbackFst q) (by
      rw [Category.assoc, he₀, reassoc_of% m.hom_proj, hg, Category.assoc, L.pullbackFst_proj_assoc,
        SchemeTorsor.prod_proj, Category.assoc, reassoc_of% (E.isPullback_prodFst _).w])
  have hψ₁ : ψ ≫ t.hom = m.hom ≫ e₀ := H.lift_fst _ _ _
  have hψ₂ : ψ ≫ T.prodSnd L = E.prodSnd _ ≫ L.pullbackFst q := H.lift_snd _ _ _
  have hψ : (E.prod (L.pullback q)).act ≫ ψ =
      lift (fst _ _ ≫ ψ) (snd _ _ ≫ π ▷ lineUnits k) ≫ (T.prod L).act := by
    refine H.hom_ext ?_ ?_
    · rw [Category.assoc, hψ₁, reassoc_of% m.act_hom, hb, Category.assoc, h₁,
        comp_lift_assoc, comp_lift_assoc]
      refine congrArg (· ≫ T₀.act) (congrArg₂ lift ?_ ?_)
      · rw [lift_fst_assoc, lift_fst_assoc, Category.assoc, Category.assoc, hψ₁]
      · rw [lift_snd_assoc, lift_snd_assoc, pushCocycle_comp_eq_centralMul hc' hc, Category.assoc]
    · rw [Category.assoc, hψ₂, SchemeTorsor.act_prodSnd_assoc, Category.assoc,
        SchemeTorsor.act_prodSnd, comp_lift_assoc, L.act_pullbackFst, comp_lift_assoc]
      simp [hψ₂]
  obtain ⟨τ, hτ, hu⟩ := SchemeTorsor.existsUnique_mapOver_of_equivariant
    (E := E.prod (L.pullback q)) (T := inducedAlong π E) (F := T) (q := q)
    (κ := snd _ _ ≫ fst P (lineUnits k) ≫ π) (t := E.prodFst _ ≫ toInducedAlong π E)
    (h := ψ ≫ T.prodFst L)
    (by rw [Category.assoc, toInducedAlong_proj, SchemeTorsor.prod_proj])
    (by
      rw [SchemeTorsor.act_prodFst_assoc, act_toInducedAlong, comp_lift_assoc]
      simp)
    (by rw [Category.assoc, (T.isPullback_prodFst L).w, reassoc_of% hψ₂, L.pullbackFst_proj,
      SchemeTorsor.prod_proj, Category.assoc, reassoc_of% (E.isPullback_prodFst _).w])
    (by
      rw [reassoc_of% hψ, SchemeTorsor.act_prodFst, comp_lift_assoc]
      simp)
  have h₃ (τ) : r τ ≫ T.prodFst L = (E.prodFst _ ≫ toInducedAlong π E) ≫ τ.hom :=
    (hr₁ τ).trans (Category.assoc _ _ _).symm
  have h₄ (τ) : r τ ≫ T.prodSnd L = ψ ≫ T.prodSnd L := (hr₂ τ).trans hψ₂.symm
  refine ⟨τ, ?_, fun τ' h => hu _ ?_⟩
  · exact hψ₁.symm.trans (congrArg (· ≫ t.hom) ((T.isPullback_prodFst L).hom_ext
      ((h₃ τ).trans hτ) (h₄ τ)).symm)
  · exact (h₃ τ').symm.trans (congrArg (· ≫ T.prodFst L)
      (H.hom_ext (h.symm.trans hψ₁.symm) (h₄ τ')))

/-- A bundle whose push has type `V₀` has type `V`, in one way. -/
theorem TypePush.existsUnique_type {V V₀ : BunPoint X M} (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' π) (t : TypePush c' V V₀) (b : BundlesOfType X π V₀)
    {A : CommAlgCat.{u} k} {E : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A))}
    {φ : b.right.algebra ⟶ A} {f : V.algebra ⟶ A} (hf : b.hom.map ≫ φ = t.base ≫ f)
    (m : PushMap c (t.sec.pullback (X ◁ (algSpec (.of k)).map f.op)) E
      (X ◁ (algSpec (.of k)).map φ.op) b.right.torsor) :
    ∃! τ : MapOver (X ◁ (algSpec (.of k)).map f.op) (inducedAlong π E) V.torsor,
      m.hom ≫ b.toType = t.pairMap (π := π) (StructuredArrow.mk (Y := (⟨A, E⟩ : BunPoint X P))
        (⟨f, τ⟩ : V ⟶ (inducedFunctor X π).obj ⟨A, E⟩)) ≫ t.map.hom :=
  t.map.existsUnique_mapOver_induced hc' hc ((whiskerLeft_algSpec_comp X _ _).trans
    ((congrArg (fun g => X ◁ (algSpec (.of k)).map (Quiver.Hom.op g)) hf).trans
      (whiskerLeft_algSpec_comp X _ _).symm)) m b.toType_proj
    (SchemeTorsor.act_toInducedAlong_comp b.right.torsor b.hom.torsor)
    (fun _ => pairMap_fst _) (fun _ => pairMap_snd _)

end MainEquivalence
