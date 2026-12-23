/-
The ends of composite algebras in rows.
-/
import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.SegalSpace.HomotopyHom
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.TensorPart.Segal
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Ends.RowEquivalences

/-!
# The ends of composite algebras in rows

The two ends of the composite algebras in rows are a Kan fibration at every level: restriction to
two disjoint ends is an inner fibration along which equivalences lift.

## Main results

* `Supplements.hasFibrantEnds_of_isAlgRows`: rows with monomorphic degeneracies.
* `Supplements.hasFibrantEnds_level`: the rows of `Rex_k`.
-/

universe u v w

open CategoryTheory Simplicial MonoidalCategory Opposite InfinityCat HigherCat HigherCat.Bridge
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CartesianMonoidalCategory (lift)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace Supplements

/-- Changing the shape alone restricts the maps. -/
theorem tripleMap_id_right {n m : ℕ} (𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}) (k : SegalGamma)
    {I J : Fin n → SimplexCategory} (f : I ⟶ J) (l : Fin m → SimplexCategory)
    (j : SimplexCategory) :
    tripleMap 𝒱 k f (𝟙 l) (𝟙 j) = (ihom (SSet.stdSimplex.{u}.obj j)).map
      ((MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app (rowBase 𝒱 n k l)) := by
  let D := SSet.stdSimplex.{u}.obj j
  have hs : shapeMap 𝒱 k f (𝟙 l) =
      (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map f)).app (rowBase 𝒱 n k l) := by
    rw [shapeMap, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      MonoidalCategory.id_whiskerRight, CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  refine (congrArg (_ ≫ ·) ((congrArg (fun F : D ⟶ D => (MonoidalClosed.pre F).app _)
    (show _ = 𝟙 _ from SSet.stdSimplex.{u}.map_id j)).trans ?_)).trans
      ((Category.comp_id _).trans (congrArg (ihom D).map hs))
  rw [MonoidalClosed.pre_id]
  rfl

section Rows

variable {𝒱 : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
  (hdeg : ∀ (l : Fin 1 → SimplexCategory) (e : (𝒱.obj (op (zeroIndex 1))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex 1))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsDeltaOfSymmetric (π.app (op (zeroIndex 1))) r → HasGoodRelativeTensorProducts r)

/-- The chains of algebras of a row at the simplices of a single direction. -/
def rowChains (l : Fin 1 → SimplexCategory) (j : SimplexCategory) :
    SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj a := (core ((ihom (SSet.stdSimplex.{u}.obj j)).obj
    (rowAlg π 1 (1 : ℕ) (fun _ => a.unop) l : SSet.{u})) : SSet.{u})
  map f := coreMap ((ihom (SSet.stdSimplex.{u}.obj j)).map
    (rowAlgRestrict (1 : ℕ) hπ hdeg le_rfl hgood l (fun _ => f.unop)))
  map_id a := (congrArg (fun g => coreMap ((ihom _).map g))
    (rowAlgRestrict_id (1 : ℕ) hπ hdeg le_rfl hgood l (I := fun _ => a.unop))).trans (by
      rw [CategoryTheory.Functor.map_id, coreMap_id])
  map_comp f g := (congrArg (fun g => coreMap ((ihom _).map g))
    (rowAlgRestrict_comp (1 : ℕ) hπ hdeg le_rfl hgood l (I := fun _ => _) (J := fun _ => _)
      (K := fun _ => _) (fun _ => g.unop) (fun _ => f.unop))).trans (by
        rw [CategoryTheory.Functor.map_comp, coreMap_comp])

/-- The composite algebras at a fixed row and length of chains are the chains of algebras. -/
theorem nonempty_slice_iso {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1 + 1)}
    (hY : IsAlgRows π 1 Y) (k : (Canon.MultiSimplex 2)ᵒᵖ) :
    Nonempty (Canon.MultiSimplicialSpace.sliceAt' (n := 2) (Y.obj (1 : ℕ)) k ≅
      rowChains hπ hdeg hgood (fun _ => k.unop 1) (k.unop 0)) := by
  let s : SimplexCategory ⥤ (Fin (1 + 1 + 1) → SimplexCategory) :=
    { obj := fun a => (Canon.MultiSimplex.cons 2).obj (a, k.unop)
      map := fun f => (Canon.MultiSimplex.cons 2).map ((f, 𝟙 k.unop) : (_, k.unop) ⟶ (_, k.unop))
      map_id := fun _ => (Canon.MultiSimplex.cons 2).map_id _
      map_comp := fun f g => by
        refine Eq.trans ?_ ((Canon.MultiSimplex.cons 2).map_comp _ _)
        exact congrArg (Canon.MultiSimplex.cons 2).map (Prod.ext rfl (Category.id_comp _).symm) }
  let I : SimplexCategory ⥤ (Fin 1 → SimplexCategory) := Functor.pi' fun _ => 𝟭 _
  have hI : I = s ⋙ takeFunctor 2 1 ⋙ initFunctor 1 := Functor.pi_ext _ _ fun t => by
    obtain rfl : t = 0 := Subsingleton.elim _ _
    rfl
  have hl : (Functor.const _).obj (fun _ => k.unop 1) = s ⋙ dropFunctor 2 1 :=
    Functor.pi_ext _ _ fun t => by
      obtain rfl : t = 0 := Subsingleton.elim _ _
      rfl
  have hj : (Functor.const _).obj (k.unop 0) =
      s ⋙ takeFunctor 2 1 ⋙ Pi.eval (fun _ => SimplexCategory) (Fin.last 1) := rfl
  refine nonempty_restriction_iso hπ hdeg le_rfl hgood hY (1 : ℕ) s (eqToIso hI) (eqToIso hl)
    (eqToIso hj) (rowChains hπ hdeg hgood (fun _ => k.unop 1) (k.unop 0))
      (fun _ => chainsIncl _ π _ _ _) (fun _ => mono_chainsIncl _ _ _ _ _) (fun _ => rfl)
        fun f => ?_
  refine Eq.trans ?_ (congrArg (chainsIncl _ π _ _ _ ≫ ·)
    (tripleMap_id_right 𝒱 (1 : ℕ) (I.map f) (fun _ => k.unop 1) (k.unop 0))).symm
  let D := SSet.stdSimplex.{u}.obj (k.unop 0)
  have h := congrArg (ihom D).map
    (rowAlgRestrict_incl (1 : ℕ) hπ hdeg le_rfl hgood (fun _ => k.unop 1) (I.map f))
  have h' : ∀ {J : Fin 1 → SimplexCategory},
      chainsIncl (1 : ℕ) π J (fun _ => k.unop 1) (k.unop 0) =
        (core _).ι ≫ (ihom D).map (rowAlgIncl π (1 : ℕ) J (fun _ => k.unop 1)) := fun {J} =>
    (Category.assoc _ _ _).trans (congrArg ((core _).ι ≫ ·) ((ihom D).map_comp _ _).symm)
  rw [h', h']
  exact congrArg ((core _).ι ≫ ·)
    ((((ihom D).map_comp _ _).symm.trans h).trans ((ihom D).map_comp _ _))

variable (hmono : ∀ (l : Fin 1 → SimplexCategory) (c : NFin.{u} _⦋0⦌) (j : ℕ),
    IsHomotopyPullback (coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c)))
      (coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱).map (toZero l).op) (imageRow_map_proj π (toZero l)) c))))

include hπ hdeg hgood hmono in
/-- The ends of composite algebras in rows are Kan fibrations. -/
theorem hasFibrantEnds_of_isAlgRows {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1 + 1)}
    (hY : IsAlgRows π 1 Y) :
    Canon.MultiSimplicialSpace.HasFibrantEnds (n := 2) (Y.obj (1 : ℕ)) := fun k => by
  let l : Fin 1 → SimplexCategory := fun _ => k.unop 1
  let T := rowChains hπ hdeg hgood l (k.unop 0)
  obtain ⟨φ⟩ : Nonempty (Canon.MultiSimplicialSpace.sliceAt' (n := 2) (Y.obj (1 : ℕ)) k ≅ T) :=
    nonempty_slice_iso hπ hdeg hgood hY k
  let d : Fin 2 → ((fun _ => ⦋0⦌ : Fin 1 → SimplexCategory) ⟶ fun _ => ⦋1⦌) :=
    fun v _ => SimplexCategory.δ v
  have hd : ∀ v i, Mono (d v i) := fun v i => inferInstanceAs (Mono (SimplexCategory.δ v))
  have hne : ∀ x y, d 1 0 x ≠ d 0 0 y := fun x y h => by
    obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : y = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact absurd (congrArg Fin.val h) (by decide)
  have := fun I l => quasicategory_rowAlg (n := 1) hπ (1 : ℕ) I l
  have := innerFibration_lift_rowAlgRestrict (1 : ℕ) hπ hdeg le_rfl hgood l (hd 1) (hd 0)
    (i := 0) hne
  have hT : Fibration (lift (T.map (SimplexCategory.δ 1).op) (T.map (SimplexCategory.δ 0).op)) :=
    Checks.MoritaMapping.fibration_lift_coreMap_ihom_map (liftsEquivalences_rowAlgRestrict hπ hdeg
      hgood hmono l (fun _ => le_rfl) (hd 1) (hd 0) (i := 0) hne) _
  let ψ := φ.inv.app (op ⦋0⦌)
  let g := lift (T.map (SimplexCategory.δ (n := 0) 1).op) (T.map (SimplexCategory.δ 0).op)
  have hφ : ∀ v : Fin 2, (Canon.MultiSimplicialSpace.sliceAt' (n := 2) (Y.obj (1 : ℕ)) k).map
      (SimplexCategory.δ v).op =
        φ.hom.app (op ⦋1⦌) ≫ T.map (SimplexCategory.δ v).op ≫ ψ := fun v => by
    rw [← φ.hom.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have h : Fibration (φ.hom.app (op ⦋1⦌) ≫ g ≫ (ψ ⊗ₘ ψ)) := inferInstance
  rw [CartesianMonoidalCategory.lift_map, CartesianMonoidalCategory.comp_lift, ← hφ, ← hφ] at h
  exact h

end Rows

open Published2.DuskinNerve ComparisonTheorems.TCPresentation

/-- The constant chains of a bicategory form a homotopy monomorphism over every pointed finite
set. -/
theorem isHomotopyPullback_diag_imageRow_toZero {B : Type u} [Bicategory.{w, v} B]
    {π : rows B ⟶ (Functor.const _).obj NFin.{max u v w}}
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ (l : Fin 1 → SimplexCategory) (e : ((rows B).obj (op (zeroIndex 1))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex 1))) e →
        IsCoCartesianEdge (π.app (op l)) (((rows B).map (toZero l).op).app _ e))
    (l : Fin 1 → SimplexCategory) (c : NFin.{max u v w} _⦋0⦌) (j : ℕ) :
    IsHomotopyPullback (coreMap ((ihom (Δ[j] : SSet.{max u v w})).map (𝟙 _)))
      (coreMap ((ihom (Δ[j] : SSet.{max u v w})).map (𝟙 _)))
      (coreMap ((ihom (Δ[j] : SSet.{max u v w})).map (SSet.fibreOverMap
        ((imageRow (rows B)).map (toZero l).op) (imageRow_map_proj π (toZero l)) c)))
      (coreMap ((ihom (Δ[j] : SSet.{max u v w})).map (SSet.fibreOverMap
        ((imageRow (rows B)).map (toZero l).op) (imageRow_map_proj π (toZero l)) c))) := by
  have h := isHomotopyPullback_imageRow_fibre hπ hdeg (isIso_imageRowIncl_app B) (w₁ := 𝟙 _)
    (w₂ := 𝟙 _) (v₁ := toZero l) (v₂ := toZero l) rfl (Δ[j]) (by
      rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, coreMap_id]
      exact isHomotopyPullback_diag_coreMap_const B (l 0).len _) c
  have hid : SSet.fibreOverMap ((imageRow (rows B)).map (𝟙 (zeroIndex 1)).op)
      (imageRow_map_proj π (𝟙 _)) c = 𝟙 _ := (cancel_mono (SSet.Subcomplex.ι _)).1 (by
    rw [SSet.fibreOverMap_ι, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.id_comp])
  rwa [hid] at h

/-- The ends of the composite algebras in the rows of `Rex_k` are Kan fibrations. -/
theorem hasFibrantEnds_level {k : Type w} [Field k]
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
    {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι) :
    Canon.MultiSimplicialSpace.HasFibrantEnds (n := 2) (Y.obj (1 : ℕ)) :=
  hasFibrantEnds_of_isAlgRows (RexOp.isSymmetricMonoidal_rowsProj k)
    (fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he)
    (fun _ _ => hasGoodRelativeTensorProducts_rexProj k)
    (isHomotopyPullback_diag_imageRow_toZero (RexOp.isSymmetricMonoidal_rowsProj k)
      fun _ e he => RexOp.isCoCartesianEdge_rows_map _ e he) ⟨ι, hι⟩

end Supplements
