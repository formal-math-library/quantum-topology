/-
Extensions of the normalised ends of a crossing, for the braid move.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CrossingExtensions
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalEnd
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingTriangles

/-!
# The braid move of two crossings

A nonsplit extension of `Q{d}` by `O_Δ` is the normalised twisted kernel.  So a triangulated
functor fixing `O_Δ` and taking the end `Q{d}` at one position to the end at another takes the one
kernel to the other, as long as neither image is the sum of its ends; an object that some functor
makes `O_Δ` is no such sum, as `O_Δ` has no idempotents.  With conjugation by two crossings as the
functor this is the third Reidemeister move of Cautis and Kamnitzer.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_iso_normalisedTwistedCrossing`
* `KernelCalculus.CautisKamnitzer.nonempty_obj_normalisedTwistedCrossing_iso`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram DerivedCategory

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

/-- A distinguished triangle with its ends replaced by isomorphic objects. -/
theorem exists_distTriang_of_iso_ends {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C]
    [Preadditive C] [∀ k : ℤ, (shiftFunctor C k).Additive] [Pretriangulated C] {T : Triangle C}
    (hT : T ∈ distTriang C) {M K : C} (u : T.obj₁ ≅ M) (v : T.obj₃ ≅ K) :
    ∃ (f : M ⟶ T.obj₂) (g : T.obj₂ ⟶ K) (h : K ⟶ M⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C :=
  ⟨_, _, _, isomorphic_distinguished _ hT
    (Triangle.mk (u.inv ≫ T.mor₁) (T.mor₂ ≫ v.hom)
      (v.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map u.hom))
    (Triangle.isoMk _ _ u.symm (Iso.refl _) v.symm (Category.comp_id _)
      (((Category.assoc _ _ _).trans (congrArg (T.mor₂ ≫ ·) v.hom_inv_id)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm)) (by
        show (v.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map u.hom) ≫ u.inv⟦(1 : ℤ)⟧' =
          v.inv ≫ T.mor₃
        rw [Category.assoc, Category.assoc, ← Functor.map_comp, u.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id]))⟩

variable {N n : ℕ} (hn : n + 2 ≤ N) (d : ℤ) (w : Fin 2 → ℤ)

/-- **A nonsplit extension of `Q{d}` by `O_Δ` is the normalised twisted kernel.** -/
theorem nonempty_iso_normalisedTwistedCrossing (i : Fin (n + 1))
    {S : ShortComplex (crossingProduct hn d w).Modules} (hS : S.ShortExact)
    (e₁ : S.X₁ ≅ diagonalSheaf hn d w) (e₃ : S.X₃ ≅ normalisedCapComponent hn d w i)
    (hns : IsEmpty S.Splitting) :
    Nonempty (normalisedTwistedCrossing hn d w i ≅ S.X₂) := by
  let L := (crossingProduct hn d w).twist (-d)
  let R := (crossingProduct hn d w).twist d
  let α : L ⋙ R ≅ 𝟭 _ := twistTwistFunctorIso (add_neg_cancel d)
  let a := L.mapIso e₁
  let c := L.mapIso e₃ ≪≫ twistTwistIso (capComponentSheaf hn d w i) (neg_add_cancel d)
  have hz : (a.inv ≫ L.map S.f) ≫ L.map S.g ≫ c.hom = 0 := by
    rw [Category.assoc, ← L.map_comp_assoc, S.zero, L.map_zero, zero_comp, comp_zero]
  let e : ShortComplex.mk (a.inv ≫ L.map S.f) (L.map S.g ≫ c.hom) hz ≅ S.map L :=
    ShortComplex.isoMk a.symm (Iso.refl _) c.symm (Category.comp_id _).symm
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
        ((congrArg (L.map S.g ≫ ·) c.hom_inv_id.symm).trans (Category.assoc _ _ _).symm)))
  obtain ⟨b⟩ := nonempty_iso_twistedCrossingSheaf hn d w i
    (ShortComplex.shortExact_of_iso e.symm (hS.map_of_exact L))
    ⟨fun s => hns.elim (((s.ofIso e).map R).ofIso (S.mapNatIso α))⟩
  exact ⟨R.mapIso b ≪≫ α.app S.X₂⟩

variable (i i' : Fin (n + 1))
  (F G G' : DerivedCategory (crossingProduct hn d w).Modules ⥤
    DerivedCategory (crossingProduct hn d w).Modules) [F.CommShift ℤ] [F.IsTriangulated]
  [G.Additive] [G'.Additive]

/-- **The third Reidemeister move**: a functor fixing `O_Δ` and taking `Q{d}` at `i` to `Q{d}` at
`i'` takes the normalised twisted kernel at `i` to that at `i'`, if two functors make these two
objects `O_Δ` and keep the ends nonzero. -/
theorem nonempty_obj_normalisedTwistedCrossing_iso
    (u : F.obj (inDegreeZero hn d w (diagonalSheaf hn d w)) ≅
      inDegreeZero hn d w (diagonalSheaf hn d w))
    (v : F.obj (inDegreeZero hn d w (normalisedCapComponent hn d w i)) ≅
      inDegreeZero hn d w (normalisedCapComponent hn d w i'))
    (g : G.obj (F.obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i))) ≅
      inDegreeZero hn d w (diagonalSheaf hn d w))
    (g' : G'.obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i')) ≅
      inDegreeZero hn d w (diagonalSheaf hn d w))
    (hd : ¬ IsZero (G.obj (inDegreeZero hn d w (diagonalSheaf hn d w))))
    (hd' : ¬ IsZero (G'.obj (inDegreeZero hn d w (diagonalSheaf hn d w))))
    (hq : ¬ IsZero (G.obj (inDegreeZero hn d w (normalisedCapComponent hn d w i'))))
    (hq' : ¬ IsZero (G'.obj (inDegreeZero hn d w (normalisedCapComponent hn d w i')))) :
    Nonempty (F.obj (inDegreeZero hn d w (normalisedTwistedCrossing hn d w i)) ≅
      inDegreeZero hn d w (normalisedTwistedCrossing hn d w i')) := by
  obtain ⟨ι, π, δ, hU⟩ := exists_distTriang_twistedCrossing hn d w i
  obtain ⟨ι', π', δ', hU'⟩ := exists_distTriang_twistedCrossing hn d w i'
  have hF := F.map_distinguished _ hU
  have hsplit := fun e he => eq_zero_or_eq_id_single_diagonalSheaf hn d w e he
  obtain ⟨f₁, f₂, f₃, hT⟩ := exists_distTriang_of_iso_ends hF (T := F.mapTriangle.obj _) u v
  refine DerivedCategory.nonempty_iso_of_nonsplit (fun S S' hS hS' e₁ e₃ e₁' e₃' hns hns' => ?_)
    hT hU' (G.isEmpty_iso_biprod g hsplit hd hq) (G'.isEmpty_iso_biprod g' hsplit hd' hq')
  obtain ⟨a⟩ := nonempty_iso_normalisedTwistedCrossing hn d w i' hS e₁ e₃ hns
  obtain ⟨b⟩ := nonempty_iso_normalisedTwistedCrossing hn d w i' hS' e₁' e₃' hns'
  exact ⟨a.symm ≪≫ b⟩

end KernelCalculus.CautisKamnitzer

end
