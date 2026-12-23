/-
The tensor product of modules of blob complexes if every manifold has one field.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedGluing
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.Isomorphisms
import Canon.Lemmas.StatementNotions.PLBlobCategory.SumZero
import Canon.Lemmas.StatementNotions.PLBlobLabels.Examples

/-!
# The tensor product if every manifold has one field

Let every manifold have at most one field, and let the multiples of a field be local relations only
if they are zero.  Then blob complexes are the coefficients in degree `0`, all gluing maps are
isomorphisms, and gluing is a quasi-isomorphism from the tensor product of two modules.

## Main results

* `PLBlob.LocalRelations.exactAt_tensorProduct`: the tensor product in positive degrees.
-/

open CategoryTheory MonoidalCategory Set

universe w

noncomputable section

namespace PLBlob.LocalRelations

open SystemOfFields BlobCategory StatementNotions.ChainPairing SignedTuples
open FurtherProofs.BlobGluing FieldTheoryResults.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} [∀ X : Manifold (n + 1), Subsingleton (S.Field X)]
  {K : Type w} [CommRing K]

/-- All diagrams with blobs are zero. -/
theorem chain_eq_zero_of_subsingleton {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {m : ℕ}
    (hm : m ≠ 0) (B : Fin m ↪ Blob X) (x v) : (sumZero S K).chain C B x v = 0 := by
  by_cases hx : (sumZero S K).IsDiagram C (entries B) x v
  · have hB : (entries B).Nonempty := ⟨B ⟨0, Nat.pos_of_ne_zero hm⟩, by simp [entries]⟩
    refine (congrArg _ ((diagram_congr fun t ht => ?_).trans (diagram_zero hB x))).trans
      (map_zero _)
    have h := (hx.2 t ht).2
    ext y
    have := uniqueOfSubsingleton y
    simpa [LinearMap.mem_ker, Finsupp.linearCombination_unique, Unique.eq_default y] using h
  · exact (congrArg _ (diagram_eq_zero hx)).trans (map_zero _)

/-- The blob complex is exact in positive degrees. -/
theorem exactAt_blobComplex {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {m : ℕ}
    (hm : m ≠ 0) : ((sumZero S K).blobComplex C).ExactAt m := by
  have h : 𝟙 (((sumZero S K).blobComplex C).X m) = 0 :=
    ModuleCat.hom_ext (chains_hom_ext fun B x v _ => by
      rw [chain_eq_zero_of_subsingleton hm, map_zero, map_zero])
  exact ShortComplex.exact_of_isZero_X₂ _ ((Limits.IsZero.iff_id_eq_zero _).2 h)

/-- The only field gives all chains. -/
theorem isIso_ofField {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {x : S.Field X}
    (hx : S.bd x ∈ C) : IsIso ((sumZero S K).ofField C x) := by
  obtain ⟨ε, hε⟩ := exists_coefficientSum K C
  refine ⟨ε, hε x hx, blobComplex_hom_ext fun {m} B y v _ => ?_⟩
  obtain rfl | hm := eq_or_ne m 0
  · rw [chain_zero, Subsingleton.elim y x]
    refine unitHom_injective ?_
    rw [← unitHom_comp, ← unitHom_comp, Category.comp_id, ← Category.assoc]
    exact (congrArg (· ≫ _) (hε x hx)).trans (Category.id_comp _)
  · rw [chain_eq_zero_of_subsingleton hm, map_zero, map_zero]

/-- Gluing maps are isomorphisms. -/
theorem IsGluingMap.isIso {X X' W : Manifold (n + 1)} {C : Set (S.Field X.boundary)}
    {C' : Set (S.Field X'.boundary)} {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
    {m : (sumZero S K).blobComplex C ⊗ (sumZero S K).blobComplex C' ⟶ (sumZero S K).blobComplex D}
    (hm : (sumZero S K).IsGluingMap i i' m) {x : S.Field X} {y : S.Field X'} (hx : S.bd x ∈ C)
    (hy : S.bd y ∈ C') : IsIso m := by
  obtain ⟨w, hw, h⟩ := hm.exists_ofField hx hy
  have h1 := isIso_ofField (K := K) hx
  have h2 := isIso_ofField (K := K) hy
  have h3 : IsIso ((λ_ _).inv ≫ ((sumZero S K).ofField C x ⊗ₘ (sumZero S K).ofField C' y) ≫ m) :=
    h ▸ isIso_ofField hw
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ m _ (@IsIso.of_isIso_comp_left _ _ _ _ _ _ _ _ h3)

variable {M M' W : Manifold (n + 1)} {Y : Manifold n}
  {G : GluedAlong M M' Y W} {d : S.Field Y.bdry} {r : S.Field G.left.rest}
  {r' : S.Field G.right.rest} {A : (sumZero S K).BlobCategory d} (R : A.RightModule G.left r)
  (L : A.LeftModule G.right r') {ι : Y.bdry → G.left.rest}
  (hι : ∀ y, G.left.restIncl (ι y) = G.left.incl (Y.bdryIncl y)) (hr : S.Restricts ι r d)
  {ι' : Y.bdry → G.right.rest}
  (hι' : ∀ y, G.right.restIncl (ι' y) = G.right.incl (Y.bdryIncl y)) (hr' : S.Restricts ι' r' d)
  (hS : ∀ X : Manifold (n + 1), Function.Surjective (S.bd : S.Field X → S.Field X.boundary))

include hι hr hι' hr' hS

/-- **Positive degrees**: the tensor product is exact. -/
theorem exactAt_tensorProduct [Unique {x : S.Field Y // S.Restricts Y.bdryIncl x d}] {q : ℕ}
    (hq : q ≠ 0) : (AInfinityCategory.tensorProduct R.toRightModule L.toLeftModule).ExactAt q := by
  obtain ⟨m, hm, ht⟩ := exists_gluingMaps_stretch R L
  have hl (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (J) :=
    existsUnique_collar_right (J := J) G.left hι hr x.2 (by omega)
  have hl' (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (J) :=
    existsUnique_collar_left (J := J) G.right hι' hr' x.2 (by omega)
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨2⁻¹, by norm_num, by norm_num⟩⟩
  have h : QuasiIso (hocolimDesc (decompositionCocone R.toRightModule L.toLeftModule m ht)) := by
    refine CutDiagram.quasiIso_cutCocone _ _ _ _ (fun u v h => ?_) fun u => ?_
    · obtain ⟨c, hz, -⟩ := existsUnique_cylinder (J := .mk h) u.2.2 v.2.2 (by omega)
      obtain ⟨z, rfl⟩ := hS _ c
      obtain ⟨c, hy, -⟩ := hl' v.2 (.mk v.1.2.2)
      obtain ⟨y, rfl⟩ := hS _ c
      exact (L.isGluingMap_act u.2 v.2 h v.1.2.2).isIso hz hy
    · obtain ⟨c, hx, -⟩ := hl u.2 (.mk u.1.2.1)
      obtain ⟨x, rfl⟩ := hS _ c
      obtain ⟨c, hy, -⟩ := hl' u.2 (.mk u.1.2.2)
      obtain ⟨y, rfl⟩ := hS _ c
      exact (hm u).isIso hx hy
  exact (quasiIsoAt_iff_exactAt' (hocolimDesc
    (decompositionCocone R.toRightModule L.toLeftModule m ht)) q (exactAt_blobComplex hq)).1
      inferInstance

end PLBlob.LocalRelations

end
