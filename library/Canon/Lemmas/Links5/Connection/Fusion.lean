import Canon.Lemmas.Links5.Connection.FlatTensor
import Canon.Published5.ConnectionProduct

/-!
# Flat fields and the Connes fusion

The bimodule of a product of connections is the Connes fusion of their bimodules. This comparison
carries the maps of flat fields next to an identity, the associator and the unitors of the fusion to
maps of flat fields.

## Main results

* `Links5.hom_ext_open`, `Links5.hom_ext_open_open`: maps out of a fusion are determined by their
  values on open strings.
* `Links5.whiskerLeft_prodIso`, `Links5.whiskerRight_prodIso`
* `Links5.associator_prodIso`, `Links5.leftUnitor_prodIso`, `Links5.rightUnitor_prodIso`
-/

open CategoryTheory Filter
open scoped Matrix
open FieldTheoryResults.ConnesFusion (pairVector)

noncomputable section

namespace Links5

open Published5 PointedGraph PathSystem VonNeumannAlgebra Connection

variable {K L M N : PointedGraph} {α α' α'' : Connection K L} {β β' : Connection L M}

theorem toHom_idFlat (α : Connection K L) : (idFlat α).toHom = 𝟙 α.toBimodule :=
  Bimodule.Hom.ext ((congrArg toCLM (toIntertwiner_idFlat α)).trans (toCLM_id α.paths))

theorem toHom_compFlat (u : FlatField α α') (v : FlatField α' α'') :
    (compFlat u v).toHom = u.toHom ≫ v.toHom :=
  Bimodule.Hom.ext ((congrArg toCLM (toIntertwiner_compFlat u v)).trans (toCLM_comp _ _))

/-! ### Connes fusion over string algebras -/

section Fusion

variable {X X' : Bimodule K.stringAlgebra L.stringAlgebra}
  {Y Y' : Bimodule L.stringAlgebra M.stringAlgebra} {Z : Bimodule M.stringAlgebra N.stringAlgebra}

/-- The Connes fusion over a string algebra. -/
abbrev fusion (X : Bimodule K.stringAlgebra L.stringAlgebra)
    (Y : Bimodule L.stringAlgebra M.stringAlgebra) : RelativeTensorProduct L.standardForm X Y :=
  BimoduleBicategory.fusion (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm) X Y

/-- A map of bimodules next to the identity on the left. -/
abbrev whiskerLeft (X : Bimodule K.stringAlgebra L.stringAlgebra) (f : Y ⟶ Y') :
    (fusion X Y).toBimodule ⟶ (fusion X Y').toBimodule :=
  BimoduleBicategory.whiskerLeft (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm) X f

/-- A map of bimodules next to the identity on the right. -/
abbrev whiskerRight (f : X ⟶ X') (Y : Bimodule L.stringAlgebra M.stringAlgebra) :
    (fusion X Y).toBimodule ⟶ (fusion X' Y).toBimodule :=
  BimoduleBicategory.whiskerRight (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm) f Y

/-- The associator of the Connes fusion. -/
abbrev associator (X : Bimodule K.stringAlgebra L.stringAlgebra)
    (Y : Bimodule L.stringAlgebra M.stringAlgebra) (Z : Bimodule M.stringAlgebra N.stringAlgebra) :
    (fusion (fusion X Y).toBimodule Z).toBimodule ≅ (fusion X (fusion Y Z).toBimodule).toBimodule :=
  BimoduleBicategory.associator (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
    (T := BimoduleBicategory.of N.standardForm) X Y Z

theorem whiskerLeft_tmul (f : Y ⟶ Y') (ξ η) :
    (whiskerLeft X f).toCLM ((fusion X Y).tmul ξ η) = (fusion X Y').tmul ξ (f.toCLM η) :=
  BimoduleBicategory.whiskerLeft_tmul (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm) X f ξ η

theorem whiskerRight_tmul (f : X ⟶ X') (ξ η) :
    (whiskerRight f Y).toCLM ((fusion X Y).tmul ξ η) =
      (fusion X' Y).tmul (L.standardForm.boundedVectorsComp f.toCLM f.comp_right ξ) η :=
  BimoduleBicategory.whiskerRight_tmul (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm) f Y ξ η

end Fusion

/-- Maps out of a fusion with the bimodule of a connection are determined by their values on open
strings. -/
theorem hom_ext_open {Y : Bimodule L.stringAlgebra M.stringAlgebra}
    {Z : Bimodule K.stringAlgebra M.stringAlgebra} {f g : (fusion α.toBimodule Y).toBimodule ⟶ Z}
    (h : ∀ (x : L.paths.intertwiners α.paths) η,
      f.toCLM ((fusion α.toBimodule Y).tmul (bounded x) η) =
        g.toCLM ((fusion α.toBimodule Y).tmul (bounded x) η)) : f = g := by
  obtain ⟨ι, _, b, hb⟩ := exists_basis α.exists_nonempty_path
  exact Bimodule.Hom.ext ((fusion α.toBimodule Y).ext_of_basis (ξ := bounded) (b := b)
    (transfer_toCLM_one hb) h)

/-- A flat field sends an open string to an open string. -/
theorem boundedVectorsComp_toHom (u : FlatField α α') (x : L.paths.intertwiners α.paths) :
    L.standardForm.boundedVectorsComp u.toHom.toCLM u.toHom.comp_right (bounded x) =
      bounded (comp u.toIntertwiner x) :=
  Subtype.ext (toCLM_comp _ _).symm

theorem whiskerLeft_prodIso (α : Connection K L) (u : FlatField β β') :
    whiskerLeft α.toBimodule u.toHom ≫ (prodIso α β').hom =
      (prodIso α β).hom ≫ (besideLeft α u).toHom :=
  hom_ext_open fun x η => by
    show (prodIso α β').hom.toCLM ((whiskerLeft α.toBimodule u.toHom).toCLM _) =
      (besideLeft α u).toHom.toCLM ((prodIso α β).hom.toCLM _)
    rw [whiskerLeft_tmul]
    refine (prodIso_tmul (β := β') x _).trans ?_
    refine Eq.trans ?_ (congrArg (besideLeft α u).toHom.toCLM (prodIso_tmul (β := β) x η)).symm
    exact (DFunLike.congr_fun ((toCLM_comp _ _).symm.trans
      ((congrArg toCLM (comp_mulOpen_toIntertwiner x u)).trans (toCLM_comp _ _))) η)

theorem whiskerRight_prodIso (u : FlatField α α') (β : Connection L M) :
    whiskerRight u.toHom β.toBimodule ≫ (prodIso α' β).hom =
      (prodIso α β).hom ≫ (besideRight u β).toHom :=
  hom_ext_open fun x η => by
    show (prodIso α' β).hom.toCLM ((whiskerRight u.toHom β.toBimodule).toCLM _) =
      (besideRight u β).toHom.toCLM ((prodIso α β).hom.toCLM _)
    rw [whiskerRight_tmul, boundedVectorsComp_toHom]
    refine (prodIso_tmul (β := β) (comp u.toIntertwiner x) η).trans ?_
    refine Eq.trans ?_ (congrArg (besideRight u β).toHom.toCLM (prodIso_tmul (β := β) x η)).symm
    exact DFunLike.congr_fun ((congrArg toCLM (mulOpen_comp u x)).trans (toCLM_comp _ _)) η

theorem sum_comp_comp_adjoint {H₁ H₂ H₃ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃] {ι κ : Type*} [Fintype ι]
    [Fintype κ] {S : ι → H₂ →L[ℂ] H₃} {T : κ → H₁ →L[ℂ] H₂}
    (hS : ∑ i, S i ∘L ContinuousLinearMap.adjoint (S i) = 1)
    (hT : ∑ j, T j ∘L ContinuousLinearMap.adjoint (T j) = 1) :
    ∑ p : ι × κ, (S p.1 ∘L T p.2) ∘L 1 ∘L ContinuousLinearMap.adjoint (S p.1 ∘L T p.2) = 1 := by
  refine (Fintype.sum_prod_type _).trans (Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hS)
  have h : ∀ j, (S i ∘L T j) ∘L 1 ∘L ContinuousLinearMap.adjoint (S i ∘L T j) =
      S i ∘L (T j ∘L ContinuousLinearMap.adjoint (T j)) ∘L ContinuousLinearMap.adjoint (S i) :=
    fun j => by
      rw [ContinuousLinearMap.adjoint_comp]
      rfl
  refine (Finset.sum_congr rfl fun j _ => h j).trans ?_
  rw [← ContinuousLinearMap.comp_finsetSum, ← ContinuousLinearMap.finsetSum_comp, hT]
  rfl

/-- Maps out of a triple fusion are determined by their values on open strings. -/
theorem hom_ext_open_open {Z : Bimodule M.stringAlgebra N.stringAlgebra}
    {W : Bimodule K.stringAlgebra N.stringAlgebra}
    {f g : (fusion (fusion α.toBimodule β.toBimodule).toBimodule Z).toBimodule ⟶ W}
    (h : ∀ (x : L.paths.intertwiners α.paths) (y : M.paths.intertwiners β.paths) ζ,
      f.toCLM ((fusion _ Z).tmul (pairVector (fusion α.toBimodule β.toBimodule)
        (bounded x) (bounded y)) ζ) =
      g.toCLM ((fusion _ Z).tmul (pairVector (fusion α.toBimodule β.toBimodule)
        (bounded x) (bounded y)) ζ)) : f = g := by
  obtain ⟨ι, _, a, ha⟩ := exists_basis α.exists_nonempty_path
  obtain ⟨κ, _, b, hb⟩ := exists_basis β.exists_nonempty_path
  have h1 := sum_comp_comp_adjoint (H₁ := M.paths.Space) (H₂ := β.toBimodule.space)
    (S := fun i => (fusion α.toBimodule β.toBimodule).creation (bounded (a i)))
    (T := fun j => toCLM (b j)) ((fusion α.toBimodule β.toBimodule).sum_creation_comp_adjoint
      (ξ := bounded) (b := a) (transfer_toCLM_one ha)) (transfer_toCLM_one hb)
  let ξ : L.paths.intertwiners α.paths × M.paths.intertwiners β.paths →
      M.standardForm.boundedVectors (fusion α.toBimodule β.toBimodule).toBimodule := fun p =>
    pairVector (fusion α.toBimodule β.toBimodule) (bounded p.1) (bounded p.2)
  have h2 : transfer (fun j : ι × κ => (ξ (a j.1, b j.2)).1) 1 = 1 := h1
  exact Bimodule.Hom.ext ((fusion _ Z).ext_of_basis (b := fun j : ι × κ => (a j.1, b j.2)) h2
    fun p ζ => h p.1 p.2 ζ)

theorem associator_tmul {X : Bimodule K.stringAlgebra L.stringAlgebra}
    {Y : Bimodule L.stringAlgebra M.stringAlgebra} {Z : Bimodule M.stringAlgebra N.stringAlgebra}
    (ξ η ζ) : (associator X Y Z).hom.toCLM ((fusion (fusion X Y).toBimodule Z).tmul
      (pairVector (fusion X Y) ξ η) ζ) =
        (fusion X (fusion Y Z).toBimodule).tmul ξ ((fusion Y Z).tmul η ζ) :=
  BimoduleBicategory.associator_tmul (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) (R := BimoduleBicategory.of M.standardForm)
    (T := BimoduleBicategory.of N.standardForm) X Y Z ξ η ζ

/-- A product of open strings as a bounded vector. -/
theorem boundedVectorsComp_prodIso (x : L.paths.intertwiners α.paths)
    (y : M.paths.intertwiners β.paths) :
    M.standardForm.boundedVectorsComp (prodIso α β).hom.toCLM (prodIso α β).hom.comp_right
      (pairVector (fusion α.toBimodule β.toBimodule) (bounded x) (bounded y)) =
      bounded (comp (mulOpen β x) y) :=
  Subtype.ext <| ContinuousLinearMap.ext fun v => (prodIso_tmul (β := β) x _).trans
    (DFunLike.congr_fun (toCLM_comp (mulOpen β x) y) v).symm

/-- The associator of the bimodules of three connections. -/
theorem associator_prodIso (α : Connection K L) (β : Connection L M) (γ : Connection M N) :
    (associator α.toBimodule β.toBimodule γ.toBimodule).hom ≫
        whiskerLeft α.toBimodule (prodIso β γ).hom ≫ (prodIso α (β.prod γ)).hom =
      whiskerRight (prodIso α β).hom γ.toBimodule ≫ (prodIso (α.prod β) γ).hom ≫
        (assocFlat α β γ).toHom :=
  hom_ext_open_open fun x y ζ => by
    show (prodIso α (β.prod γ)).hom.toCLM ((whiskerLeft α.toBimodule (prodIso β γ).hom).toCLM
        ((associator α.toBimodule β.toBimodule γ.toBimodule).hom.toCLM _)) =
      (assocFlat α β γ).toHom.toCLM ((prodIso (α.prod β) γ).hom.toCLM
        ((whiskerRight (prodIso α β).hom γ.toBimodule).toCLM _))
    rw [associator_tmul, whiskerLeft_tmul, whiskerRight_tmul, boundedVectorsComp_prodIso]
    have h1 := congrArg (prodIso α (β.prod γ)).hom.toCLM (congrArg
      ((fusion α.toBimodule (β.prod γ).toBimodule).tmul (bounded x)) (prodIso_tmul (β := γ) y ζ))
    have h2 := congrArg (assocFlat α β γ).toHom.toCLM
      (prodIso_tmul (β := γ) (comp (mulOpen β x) y) ζ)
    refine h1.trans ((prodIso_tmul (β := β.prod γ) x _).trans (Eq.trans ?_ h2.symm))
    exact DFunLike.congr_fun ((toCLM_comp _ _).symm.trans
      ((congrArg toCLM (mulOpen_mulOpen x y).symm).trans (toCLM_comp _ _))) ζ

/-- The left unitor of the Connes fusion. -/
abbrev leftUnitor (Y : Bimodule K.stringAlgebra L.stringAlgebra) :
    (fusion K.standardForm.toBimodule Y).toBimodule ≅ Y :=
  BimoduleBicategory.leftUnitor (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) Y

/-- The right unitor of the Connes fusion. -/
abbrev rightUnitor (X : Bimodule K.stringAlgebra L.stringAlgebra) :
    (fusion X L.standardForm.toBimodule).toBimodule ≅ X :=
  BimoduleBicategory.rightUnitor (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) X

/-- A string as a bounded vector of the standard form. -/
def stringVector (a : K.Strings) : K.standardForm.boundedVectors K.standardForm.toBimodule :=
  ⟨K.standardForm.rep ⟨toCLM a, toCLM_mem a⟩,
    StandardForm.mem_boundedVectors.2 (K.standardForm.toBimodule.left_right_comm _)⟩

theorem leftUnitor_prodIso (α : Connection K L) :
    whiskerRight (unitIso K).hom α.toBimodule ≫ (prodIso (one K) α).hom ≫ (unitLeftFlat α).toHom =
      (leftUnitor α.toBimodule).hom := by
  have h0 : ∀ (P : Type) [Fintype P] [DecidableEq P], 1 * (1 : Matrix P P ℂ)ᴴ = 1 :=
    fun P _ _ => by rw [Matrix.conjTranspose_one, Matrix.mul_one]
  have h1 : transfer (fun _ : Unit => (stringVector (PathSystem.id K.paths)).1) 1 = 1 :=
    transfer_toCLM_one (x := fun _ : Unit => PathSystem.id K.paths) (.of_forall fun n w =>
      (Fintype.sum_unique _).trans (h0 (K.Path n w)))
  refine Bimodule.Hom.ext ((fusion K.standardForm.toBimodule α.toBimodule).ext_of_basis
    (ξ := stringVector) (b := fun _ : Unit => PathSystem.id K.paths) h1 fun a η => ?_)
  have h2 : K.standardForm.boundedVectorsComp (unitIso K).hom.toCLM (unitIso K).hom.comp_right
      (stringVector a) = bounded (comp (unitOpen K) a) := Subtype.ext (toCLM_comp _ _).symm
  show (unitLeftFlat α).toHom.toCLM ((prodIso (one K) α).hom.toCLM
    ((whiskerRight (unitIso K).hom α.toBimodule).toCLM _)) = _
  rw [whiskerRight_tmul, h2]
  refine (congrArg (unitLeftFlat α).toHom.toCLM
    (prodIso_tmul (β := α) (comp (unitOpen K) a) η)).trans ?_
  refine Eq.trans ?_ (BimoduleBicategory.leftUnitor_tmul (P := BimoduleBicategory.of K.standardForm)
    (Q := BimoduleBicategory.of L.standardForm) α.toBimodule (stringVector a)
      ⟨toCLM a, toCLM_mem a⟩ η rfl).symm
  exact DFunLike.congr_fun ((toCLM_comp _ _).symm.trans
    ((congrArg toCLM (unitLeftFlat_mulOpen a)).trans (α.left_toCLM a).symm)) η

theorem rightUnitor_prodIso (α : Connection K L) :
    whiskerLeft α.toBimodule (unitIso L).hom ≫ (prodIso α (one L)).hom ≫ (unitRightFlat α).toHom =
      (rightUnitor α.toBimodule).hom :=
  hom_ext_open fun x v => by
    show (unitRightFlat α).toHom.toCLM ((prodIso α (one L)).hom.toCLM
      ((whiskerLeft α.toBimodule (unitIso L).hom).toCLM _)) = _
    rw [whiskerLeft_tmul]
    refine (congrArg (unitRightFlat α).toHom.toCLM
      (prodIso_tmul (β := one L) x (toCLM (unitOpen L) v))).trans ?_
    refine Eq.trans ?_ (BimoduleBicategory.rightUnitor_tmul
      (P := BimoduleBicategory.of K.standardForm) (Q := BimoduleBicategory.of L.standardForm)
        α.toBimodule (bounded x) v).symm
    refine DFunLike.congr_fun (f := toCLM (unitRightFlat α).toIntertwiner ∘L
      toCLM (mulOpen (one L) x) ∘L toCLM (unitOpen L)) ?_ v
    rw [← toCLM_comp, ← toCLM_comp, unitRightFlat_mulOpen]
    rfl

end Links5
