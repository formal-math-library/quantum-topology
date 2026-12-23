/-
The antisymmetriser on `N` strands in the skein category without coupons.
-/
import Canon.Lemmas.Homfly.SkeinCategory.Spanning
import Canon.Lemmas.Homfly.SUNSkein.ColumnImage
import Canon.Lemmas.SkeinStructure.NegligibleSkein.ColumnIdempotent
import Canon.Lemmas.SkeinStructure.Purification.UnitImage
import Canon.Lemmas.TensorCat.SubcategoryModular
import Canon.Lemmas.VerlindeSL.ModularVer
import Canon.Lemmas.VerlindeSL.SkeinFunctor
import Canon.SkeinStructure.NegligibleSkein

/-!
# The column with `N` cells before it is identified with the unit

For `s` of order above `N` in the squares, the Verlinde category of `SL_N` takes the
antisymmetriser on `N` strands to the unit object, and a morphism of the skein category which it
kills is negligible, the empty word having only scalar endomorphisms.

* `SkeinStructure.NegligibleSkein.exists_smul_id_unit`: the endomorphisms of the empty word.
* `SkeinStructure.NegligibleSkein.antisymmetriserImage_object`: the object of the antisymmetriser
  is invertible and transparent, of dimension `1` and with trivial twist.
* `SkeinStructure.NegligibleSkein.antisymmetriser_object`: the same for the column in Blanchet's
  category.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl VerlindeSL TangleB BraidRep

noncomputable section

universe w

namespace SkeinStructure.NegligibleSkein

open Homfly

/-- The empty word has only scalar endomorphisms in the skein category. -/
theorem exists_smul_id_unit {k : Type w} [Field k] {a v : kˣ} {z δ : k}
    (f : 𝟙_ (SkeinCategory k a v z δ) ⟶ 𝟙_ (SkeinCategory k a v z δ)) :
    ∃ c : k, f = c • 𝟙 _ := by
  suffices h : f ∈ Submodule.span k {𝟙 (𝟙_ (SkeinCategory k a v z δ))} by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨c, hc.symm⟩
  refine Submodule.span_le.2 ?_ (SkeinCategory.mem_span_map a v z δ (a := FT.of [])
    (b := FT.of []) f)
  rintro _ ⟨T, rfl⟩
  refine Submodule.span_le.2 ?_ (map_mem_span_braid (SkeinCategory.tangleFunctor a v z δ)
    (SkeinCategory.map_crossing a v z δ) (SkeinCategory.map_kink a v z δ)
    (SkeinCategory.map_circle a v z δ) 0 T)
  rintro _ ⟨b, rfl⟩
  refine Submodule.subset_span (Set.mem_singleton_iff.2 ?_)
  change (SkeinCategory.tangleFunctor a v z δ).map (rep (FT.of [false]) 0 b).hom = _
  rw [rep_eq_one_of_le_one _ (Nat.zero_le 1)]
  exact (SkeinCategory.tangleFunctor a v z δ).map_id _

variable {N K : ℕ} {x s : ℂˣ}

/-- The object of the antisymmetriser on `N` strands, in the completion by all idempotents divided
by its negligible morphisms, is invertible, of dimension `1`, with trivial twist, and
transparent. -/
theorem antisymmetriserImage_object (hN : 2 ≤ N) (hc : (x : ℂ) ^ N * (s : ℂ) = 1)
    (hNl : N < orderOf (s ^ 2)) :
    let A : purifiedSkein ℂ N x s := antisymmetriserImage ℂ N x s N
    TensorCat.IsInvertible A ∧
      TensorCat.ribbonScalarDim ℂ (purifiedTwist ℂ N x s) A = 1 ∧
      (purifiedTwist ℂ N x s).hom.app A = 𝟙 A ∧
      BraidedCategory.IsTransparent A := by
  intro A
  simp only [A, antisymmetriserImage, idempotentImage]
  rw [dif_pos (antisymmetriser_comp_self hNl)]
  let _ := Ver.braided hc
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨hRig⟩ := hF.rigid
  let hR : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
  have := hF.monoidalPreadditiveB
  obtain ⟨G, hGb, hGa, hGl, hGt, ⟨e⟩⟩ := Ver.exists_skeinFunctor hc hN hNl hR
  obtain ⟨i, r, hir, hri⟩ := Ver.exists_split_antisymmetriser hc hN hNl
  let F := powImageIso G e N
  have hir' : (i ≫ F.inv) ≫ F.hom ≫ r = 𝟙 _ := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, hir]
  have hri' : (F.hom ≫ r) ≫ i ≫ F.inv = G.map (antisymmetriser x s
      (SkeinCategory.obj (k := ℂ) x (s ^ N)⁻¹ ((s : ℂ) - (↑s⁻¹ : ℂ)) (qInt s N) [false]) N) := by
    rw [Category.assoc, ← Category.assoc r, hri, ← Category.assoc,
      ← map_antisymmetriser G e x s N, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hne : 𝟙 (𝟙_ (Ver s N).1) ≠ 0 := fun h => hF.unit_end.1.ne (one_ne_zero (α := ℂ))
    (by rw [map_one, map_zero]; exact h)
  have hend := fun f => exists_smul_id_unit (a := x) (v := (s ^ N)⁻¹)
    (z := (s : ℂ) - (↑s⁻¹ : ℂ)) (δ := qInt s N) f
  have hI : ∀ {P Q : completedSkein ℂ N x s} (f : P ⟶ Q), (∀ g : Q ⟶ P,
      TensorCat.ribbonTrace (completedTwist ℂ N x s) (f ≫ g) = 0) →
      f ∈ (negligibleSkeinIdeal ℂ N x s).hom P Q := fun _ h => h
  obtain ⟨hθ, -, -⟩ := Ver.skein_data hc hN hNl hR
  have hd := Purification.ribbonDim_of_retract_unit G hGt hne hend
    (negligibleSkeinIdeal ℂ N x s) (antisymmetriser_comp_self hNl) _ _ hir' hri' hθ.1
  refine ⟨Purification.isInvertible_of_retract_unit G hGt hne hend _ hI
      (antisymmetriser_comp_self hNl) _ _ hir' hri', ?_,
    Purification.twist_of_retract_unit G hGt hne hend _ hI
      (antisymmetriser_comp_self hNl) _ _ hri' hθ.1,
    Purification.isTransparent_of_retract_unit G hGt hne hend _ hI
      (antisymmetriser_comp_self hNl) _ _ hir' hri'⟩
  refine (congrArg (TensorCat.endScalar ℂ (C := purifiedSkein ℂ N x s)) hd).trans
    (TensorCat.endScalar_id (C := purifiedSkein ℂ N x s) ℂ fun h0 => ?_)
  have hmem := ((negligibleSkeinIdeal ℂ N x s).quotientFunctor_map_eq_zero_iff
    (𝟙 (𝟙_ (completedSkein ℂ N x s)))).1 ((CategoryTheory.Functor.map_id _ _).trans h0)
  have htr := hmem (𝟙 _)
  rw [Category.id_comp] at htr
  have hu : TensorCat.ribbonDim (completedTwist ℂ N x s) (𝟙_ _) = 𝟙 _ :=
    TensorCat.ribbonDim_unit _ (isRibbon_completedTwist ℂ N x s).1.app_unit
  have h01 : (𝟙 (𝟙_ (completedSkein ℂ N x s))) = 0 := hu.symm.trans htr
  exact hne (by
    rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G),
      show 𝟙 (G.obj (𝟙_ _)) = 0 from (G.map_id _).symm.trans
        ((congrArg G.map (congrArg Idempotents.Karoubi.Hom.f h01)).trans (G.map_zero _ _)),
      Limits.comp_zero, Limits.zero_comp])

/-- **The column with `N` cells** in Blanchet's category `H^{(N,K,a)}` is invertible, of dimension
`1`, with trivial twist, and transparent. -/
theorem antisymmetriser_object (hN : 2 ≤ N) (hK : 1 ≤ K) (hc : (x : ℂ) ^ N * (s : ℂ) = 1)
    (hNl : N < orderOf (s ^ 2)) :
    let A : NegligibleSkeinCategory ℂ N x s K := NegligibleSkeinCategory.column x s hK
    TensorCat.IsInvertible A ∧
      TensorCat.ribbonScalarDim ℂ (NegligibleSkeinCategory.twist x s) A = 1 ∧
      (NegligibleSkeinCategory.twist x s).hom.app A = 𝟙 A ∧
      BraidedCategory.IsTransparent A := by
  intro A
  obtain ⟨⟨Y, hY, hε, hη⟩, hdim, htw, htr⟩ := antisymmetriserImage_object hN hc hNl
  let P := labelledObjects ℂ N x s K
  let X : P.FullSubcategory := A
  have hPX : P X.obj := X.property
  let Y' : P.FullSubcategory :=
    ⟨Y, labelledObjects_of_iso ℂ N x s (labelledObjects_dual ℂ N x s hPX)
      (rightDualIso (HasRightDual.exact (X := X.obj)) hY)⟩
  let _ : ExactPairing X.obj Y'.obj := hY
  let iX : ExactPairing X Y' := P.exactPairingFullSubcategory X Y'
  refine ⟨⟨Y', iX, ?_, ?_⟩, ?_, P.hom_ext htw, fun Z => P.hom_ext (htr Z.obj)⟩
  · exact @isIso_of_fully_faithful _ _ _ _ P.ι _ _ _ _ _ hε
  · exact @isIso_of_fully_faithful _ _ _ _ P.ι _ _ _ _ _ hη
  · refine (TensorCat.endScalar_fullSubcategory P (k := ℂ) _).trans ?_
    exact (congrArg (TensorCat.endScalar ℂ (C := purifiedSkein ℂ N x s))
      (TensorCat.ribbonDim_restrictTwist_hom P (purifiedTwist ℂ N x s)
        (fun _ h => labelledObjects_dual ℂ N x s h) X)).trans hdim

end SkeinStructure.NegligibleSkein

end
