import Canon.Lemmas.SSet.CocycleSpace
import Canon.Lemmas.StableMappingClass.RationalLoop.Injectivity
import Canon.Lemmas.StableMappingClass.RationalLoop.Spheres

/-!
# Cocycle models of Eilenberg–MacLane spaces

The cochains of the standard simplices in a fixed degree form a contractible simplicial set; the
coboundary maps it onto the cocycles of the next degree with the cocycles of the degree as fibres.
Over `ℚ` these are simplicial vector spaces and give the homology of the models.

## Main definitions

* `StableMappingClass.RationalLoop.cochainSpace`, `cochainMod`: the cochains.
* `StableMappingClass.RationalLoop.cocycleMod`: the cocycles, as simplicial vector spaces.

## Main results

* `StableMappingClass.RationalLoop.homol_cocycleMod_eq_zero`: the cocycles have no homology
  outside their degree.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

section Space

variable (A : Type) [AddCommGroup A] (n : ℕ)

/-- The simplicial set of the cochains of the standard simplices in a fixed degree. -/
def cochainSpace : SSet.{0} where
  obj k := (SSet.stdSimplex.obj k.unop) _⦋n⦌ → A
  map θ := ↾fun c => SSet.pullCochain (SSet.stdSimplex.map θ.unop) c
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change SSet.pullCochain (SSet.stdSimplex.map (𝟙 k.unop)) c = c
    rw [CategoryTheory.Functor.map_id SSet.stdSimplex.{0} k.unop]
    rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun c => ?_
    change SSet.pullCochain (SSet.stdSimplex.map (θ'.unop ≫ θ.unop)) c =
      SSet.pullCochain (SSet.stdSimplex.map θ'.unop)
        (SSet.pullCochain (SSet.stdSimplex.map θ.unop) c)
    rw [CategoryTheory.Functor.map_comp SSet.stdSimplex.{0}]
    rfl

instance (k : SimplexCategoryᵒᵖ) : AddCommGroup ((cochainSpace A n).obj k) :=
  inferInstanceAs (AddCommGroup ((SSet.stdSimplex.obj k.unop) _⦋n⦌ → A))

/-- The coboundary of cochains, onto cocycles. -/
def coboundaryMap : cochainSpace A n ⟶ SSet.cocycleSpace A (n + 1) where
  app k := ↾fun c => ⟨SSet.coboundary c, SSet.coboundary_coboundary c⟩
  naturality k k' θ := by
    ext c
    exact Subtype.ext (SSet.coboundary_pullCochain (SSet.stdSimplex.map θ.unop) c)

/-- Keeping the values of a cochain on the simplices in the end one of the cylinder. -/
def maskEnd {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj k)
    (c : (SSet.stdSimplex.obj k.unop) _⦋n⦌ → A) : (SSet.stdSimplex.obj k.unop) _⦋n⦌ → A :=
  fun s => if ∀ i : Fin (n + 1),
    ((Δ[1] : SSet.{0}).map (SSet.stdSimplex.objEquiv s).op t : (Δ[1] : SSet.{0}) _⦋n⦌) i = 1
    then c s else 0

/-- Masking cochains by the end of the cylinder, a contraction. -/
def cochainContraction : cochainSpace A n ⊗ Δ[1] ⟶ cochainSpace A n where
  app k := ↾fun p => maskEnd A n p.2 p.1
  naturality k k' θ := by
    ext ⟨c, t⟩
    exact funext fun s => rfl

/-- The contraction starts at zero. -/
theorem ι₀_cochainContraction (k : SimplexCategoryᵒᵖ) (c : (cochainSpace A n).obj k) :
    (SSet.ι₀ ≫ cochainContraction A n).app k c = 0 := by
  funext s
  exact if_neg fun h => zero_ne_one (α := Fin 2) (h 0)

/-- The contraction ends at the identity. -/
theorem ι₁_cochainContraction : SSet.ι₁ ≫ cochainContraction A n = 𝟙 (cochainSpace A n) := by
  ext k c
  exact funext fun s => if_pos fun i => rfl

variable {A n}

/-- Prepending the vertex zero to a simplex of a standard simplex. -/
def coneSimplex {m j : ℕ} (s : (Δ[m] : SSet.{0}) _⦋j⦌) : (Δ[m] : SSet.{0}) _⦋j + 1⦌ :=
  SSet.stdSimplex.objMk ⟨Fin.cases 0 s, by
    intro a b h
    induction a using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction b using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ b =>
        exact (SSet.stdSimplex.objEquiv s).toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩

/-- The zeroth face of a cone is the simplex. -/
theorem δ_zero_coneSimplex {m j : ℕ} (s : (Δ[m] : SSet.{0}) _⦋j⦌) :
    (Δ[m] : SSet.{0}).δ 0 (coneSimplex s) = s := by
  ext i
  rfl

/-- The other faces of a cone are cones on the faces. -/
theorem δ_succ_coneSimplex {m j : ℕ} (i : Fin (j + 2)) (s : (Δ[m] : SSet.{0}) _⦋j + 1⦌) :
    (Δ[m] : SSet.{0}).δ i.succ (coneSimplex s) = coneSimplex ((Δ[m] : SSet.{0}).δ i s) := by
  ext a
  induction a using Fin.cases with
  | zero => rfl
  | succ a =>
    exact congrArg (fun z => (Fin.cases (0 : Fin (m + 1)) (fun b => s b) z : Fin (m + 1)).val)
      (Fin.succ_succAbove_succ i a)

/-- A cocycle of a standard simplex is the coboundary of its cone. -/
theorem coboundary_cone {m j : ℕ} (c : (Δ[m] : SSet.{0}) _⦋j + 1⦌ → A)
    (hc : SSet.coboundary c = 0) : SSet.coboundary (fun s => c (coneSimplex s)) = c := by
  funext s
  have h := congrFun hc (coneSimplex s)
  simp only [SSet.coboundary, Fin.sum_univ_succ (n := j + 2), Pi.zero_apply, Fin.val_zero,
    pow_zero, one_smul, Fin.val_succ, pow_succ, δ_zero_coneSimplex, δ_succ_coneSimplex, mul_neg,
    mul_one, neg_smul, Finset.sum_neg_distrib, add_neg_eq_zero] at h
  exact h.symm

/-- The coboundary is onto the cocycles. -/
theorem coboundaryMap_surjective (m : ℕ) :
    Function.Surjective ((coboundaryMap A n).app (op ⦋m⦌)) :=
  fun c => ⟨fun s => c.1 (coneSimplex s), Subtype.ext (coboundary_cone c.1 c.2)⟩

end Space

/-- The simplicial vector space of rational cochains. -/
def cochainMod (n : ℕ) : SMod where
  obj k := ModuleCat.of ℚ ((SSet.stdSimplex.obj k.unop) _⦋n⦌ → ℚ)
  map θ := ModuleCat.ofHom
    (LinearMap.funLeft ℚ ℚ ((SSet.stdSimplex.map θ.unop).app (op ⦋n⦌)))
  map_id k := by
    ext1
    exact LinearMap.ext fun c => ConcreteCategory.congr_hom ((cochainSpace ℚ n).map_id k) c
  map_comp θ θ' := by
    ext1
    exact LinearMap.ext fun c => ConcreteCategory.congr_hom ((cochainSpace ℚ n).map_comp θ θ') c

/-- The linear coboundary of rational cochains. -/
def coboundaryLinear (L : SSet.{0}) (n : ℕ) : (L _⦋n⦌ → ℚ) →ₗ[ℚ] (L _⦋n + 1⦌ → ℚ) :=
  (SSet.coboundaryHom L n).toRatLinearMap

/-- The simplicial vector space of rational cocycles. -/
def cocycleMod (n : ℕ) : SMod where
  obj k := ModuleCat.of ℚ (LinearMap.ker (coboundaryLinear (SSet.stdSimplex.obj k.unop) n))
  map θ := ModuleCat.ofHom
    { toFun := fun c => ⟨((SSet.cocycleSpace ℚ n).map θ ⟨c.1, c.2⟩).1,
        ((SSet.cocycleSpace ℚ n).map θ ⟨c.1, c.2⟩).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id k := by
    ext1
    exact LinearMap.ext fun c => Subtype.ext
      (congrArg Subtype.val (ConcreteCategory.congr_hom ((SSet.cocycleSpace ℚ n).map_id k)
        ⟨c.1, c.2⟩))
  map_comp θ θ' := by
    ext1
    exact LinearMap.ext fun c => Subtype.ext
      (congrArg Subtype.val (ConcreteCategory.congr_hom ((SSet.cocycleSpace ℚ n).map_comp θ θ')
        ⟨c.1, c.2⟩))

/-- The inclusion of the cocycles. -/
def cocycleIncl (n : ℕ) : cocycleMod n ⟶ cochainMod n where
  app _ := ModuleCat.ofHom (Submodule.subtype _)
  naturality _ _ _ := rfl

/-- The coboundary onto the cocycles. -/
def coboundaryProj (n : ℕ) : cochainMod n ⟶ cocycleMod (n + 1) where
  app k := ModuleCat.ofHom (LinearMap.codRestrict _ (coboundaryLinear _ n)
    fun c => SSet.coboundary_coboundary c)
  naturality k k' θ := by
    ext1
    exact LinearMap.ext fun c => Subtype.ext
      (SSet.coboundary_pullCochain (SSet.stdSimplex.map θ.unop) c)

/-- The short exact sequence of cocycles, cochains and cocycles of the next degree. -/
def modelSES (n : ℕ) : SES where
  sub := cocycleMod n
  mid := cochainMod n
  quo := cocycleMod (n + 1)
  incl := cocycleIncl n
  proj := coboundaryProj n
  incl_injective _ := Subtype.val_injective
  proj_surjective m c :=
    ⟨fun s => c.1 (coneSimplex s), Subtype.ext (coboundary_cone c.1 c.2)⟩
  comp_eq_zero := by
    ext k c
    exact Subtype.ext c.2
  exists_of_proj_eq_zero _ x h := ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩

/-- The vertex of a simplicial vector space's free line at a vertex. -/
def vertexLine {X : SSet.{0}} (v : X _⦋0⦌) : 𝟙_ SMod ⟶ freeS.obj X where
  app n := ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _
    (simplexElt ((SSet.const v : X ⟶ X).app n
      (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v))))
  naturality n m θ := by
    ext1
    refine LinearMap.ext_ring ?_
    show ((1 : ℚ) • simplexElt _) = ((freeS.obj X).map θ).hom ((1 : ℚ) • simplexElt _)
    rw [one_smul, one_smul, map_simplexElt_face]
    exact congrArg simplexElt ((NatTrans.naturality_apply (SSet.const v : X ⟶ X) θ _).symm.trans
      (congrArg _ ((Functor.map_comp_apply X _ _ _).symm.trans rfl))).symm

/-- A simplicial vector space with a pairing with the free vector space of an interval that is
zero at one end and the identity at the other has no homology. -/
theorem homol_eq_zero_of_pairing {M : SMod} (P : freeS.obj Δ[1] ⊗ M ⟶ M)
    (h₀ : vertexLine (SSet.stdSimplex.obj₀Equiv.symm 0) ▷ M ≫ P = 0)
    (h₁ : vertexLine (SSet.stdSimplex.obj₀Equiv.symm 1) ▷ M ≫ P = (λ_ M).hom)
    (n : ℕ) (x : homol M n) : x = 0 := by
  let p : Fin 2 → ((Δ[0] : SSet.{0}) ⟶ Δ[1]) := fun i =>
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)
  let o : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hv : ∀ i, vertexLine (SSet.stdSimplex.obj₀Equiv.symm i) =
      vertexLine o ≫ freeS.map (p i) := by
    intro i
    refine NatTrans.ext (funext fun k => ?_)
    ext1
    refine LinearMap.ext_ring ?_
    show ((1 : ℚ) • simplexElt _) = ((freeS.map (p i)).app k).hom ((1 : ℚ) • simplexElt _)
    rw [one_smul, one_smul, map_simplexElt]
    rfl
  have H : Homotopic (p 0) (p 1) := by
    refine Homotopic.of_map (snd Δ[0] Δ[1]) ?_ ?_ <;>
    · refine NatTrans.ext (funext fun k => ?_)
      ext z
      apply SSet.stdSimplex.objEquiv.injective
      ext j : 3
      rfl
  have key' : ∀ {f g : (Δ[0] : SSet.{0}) ⟶ Δ[1]}, Homotopic f g →
      homolMap (freeS.map f ▷ M) n = homolMap (freeS.map g ▷ M) n := by
    intro f g h
    induction h with
    | rel a b hab =>
      obtain ⟨F⟩ := hab
      rw [← tensorHom_id, ← tensorHom_id]
      exact homolMap_eq_of_homotopy (homotopyTensor
        (F.toSimplicialObjectHomotopy.whiskerRight (ModuleCat.free ℚ)) (𝟙 M)) n
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have key := key' H
  have e : ∀ i, homolMap (vertexLine (SSet.stdSimplex.obj₀Equiv.symm i) ▷ M ≫ P) n =
      homolMap P n ∘ₗ homolMap (freeS.map (p i) ▷ M) n ∘ₗ homolMap (vertexLine o ▷ M) n := by
    intro i
    rw [hv i, comp_whiskerRight, homolMap_comp, homolMap_comp]
  have hz : homolMap (λ_ M).hom n = 0 := by
    rw [← h₁, e, ← key, ← e, h₀, homolMap_zero]
  rw [← LinearMap.id_apply (R := ℚ) x, ← homolMap_id, ← (λ_ M).inv_hom_id, homolMap_comp, hz,
    LinearMap.zero_comp, LinearMap.zero_apply]

/-- Masking rational cochains is linear. -/
def maskLinear (n : ℕ) {k : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{0}).obj k) :
    ((SSet.stdSimplex.obj k.unop) _⦋n⦌ → ℚ) →ₗ[ℚ] ((SSet.stdSimplex.obj k.unop) _⦋n⦌ → ℚ) where
  toFun := maskEnd ℚ n t
  map_add' c c' := funext fun s => by
    simp only [maskEnd, Pi.add_apply]
    split_ifs <;> simp
  map_smul' r c := funext fun s => by
    simp only [maskEnd, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- Masking rational cochains, as a pairing. -/
def cochainPairing (n : ℕ) : freeS.obj Δ[1] ⊗ cochainMod n ⟶ cochainMod n where
  app k := ModuleCat.ofHom (TensorProduct.lift
    (ModuleCat.freeDesc (M := ModuleCat.of ℚ ((cochainMod n).obj k →ₗ[ℚ] (cochainMod n).obj k))
      (↾fun t => maskLinear n t)).hom)
  naturality k k' θ := by
    ext1
    refine TensorProduct.ext ?_
    refine congrArg ModuleCat.Hom.hom (freeS_ext (f := ModuleCat.ofHom _) (g := ModuleCat.ofHom _)
      fun t => LinearMap.ext fun c => ?_)
    show TensorProduct.lift _
        (((freeS.obj Δ[1]).map θ).hom (simplexElt t) ⊗ₜ[ℚ] ((cochainMod n).map θ).hom c) =
      ((cochainMod n).map θ).hom (TensorProduct.lift _ (simplexElt t ⊗ₜ[ℚ] c))
    rw [map_simplexElt_face]
    refine (TensorProduct.lift.tmul _ _).trans ((LinearMap.congr_fun
      (ModuleCat.freeDesc_apply _ _) _).trans (Eq.trans ?_
        (congrArg ((cochainMod n).map θ).hom ((TensorProduct.lift.tmul _ _).trans
          (LinearMap.congr_fun (ModuleCat.freeDesc_apply _ t) c))).symm))
    exact funext fun s => rfl

/-- Rational cochains have no homology. -/
theorem homol_cochainMod_eq_zero (n j : ℕ) (x : homol (cochainMod n) j) : x = 0 := by
  refine homol_eq_zero_of_pairing (cochainPairing n) ?_ ?_ j x <;>
    refine NatTrans.ext (funext fun k => ?_) <;> ext1 <;>
    refine TensorProduct.ext ?_ <;> refine LinearMap.ext_ring (LinearMap.ext fun c => ?_)
  · refine (congrArg (fun v => TensorProduct.lift _ (v ⊗ₜ[ℚ] c)) (one_smul ℚ (simplexElt _))).trans
      ((TensorProduct.lift.tmul _ _).trans ((LinearMap.congr_fun
        (ModuleCat.freeDesc_apply _ _) c).trans ?_))
    exact ι₀_cochainContraction ℚ n k c
  · refine (congrArg (fun v => TensorProduct.lift _ (v ⊗ₜ[ℚ] c)) (one_smul ℚ (simplexElt _))).trans
      ((TensorProduct.lift.tmul _ _).trans ((LinearMap.congr_fun
        (ModuleCat.freeDesc_apply _ _) c).trans ?_))
    refine Eq.trans ?_ (one_smul ℚ c).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_cochainContraction ℚ n) k) c

/-- The connecting maps between the models are bijective. -/
theorem modelSES_δ_bijective (n j : ℕ) : Function.Bijective ((modelSES n).δ j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y =>
    (modelSES n).exists_δ_eq y (homol_cochainMod_eq_zero n j _)⟩
  obtain ⟨b, rfl⟩ := (modelSES n).exists_proj_eq x hx
  exact (congrArg _ (homol_cochainMod_eq_zero n (j + 1) b)).trans (map_zero _)

/-- The cocycles of degree zero are the constants. -/
def cocycleModZeroIso : cocycleMod 0 ≅ (SimplicialObject.const _).obj (ModuleCat.of ℚ ℚ) where
  hom :=
    { app := fun k => ModuleCat.ofHom
        { toFun := fun c => (SSet.cocycleSpace.toConst ℚ).app k ⟨c.1, c.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun k k' θ => by
        ext1
        exact LinearMap.ext fun c => NatTrans.naturality_apply (SSet.cocycleSpace.toConst ℚ) θ
          ⟨c.1, c.2⟩ }
  inv :=
    { app := fun k => ModuleCat.ofHom
        { toFun := fun a => ⟨((SSet.cocycleSpace.ofConst ℚ).app k a).1,
            ((SSet.cocycleSpace.ofConst ℚ).app k a).2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      naturality := fun _ _ θ => by
        ext1
        exact LinearMap.ext fun a => Subtype.ext (congrArg Subtype.val
          (NatTrans.naturality_apply (SSet.cocycleSpace.ofConst ℚ) θ a)) }
  hom_inv_id := by
    ext k c
    exact Subtype.ext (congrArg Subtype.val (ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.cocycleSpace.zeroIso ℚ).hom_inv_id k) ⟨c.1, c.2⟩))
  inv_hom_id := by
    ext k
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.cocycleSpace.zeroIso ℚ).inv_hom_id k) (1 : ℚ)

/-- The cocycle models have no homology outside their degree. -/
theorem homol_cocycleMod_eq_zero : ∀ {n j : ℕ}, j ≠ n → ∀ x : homol (cocycleMod n) j, x = 0
  | 0, 0, h, _ => absurd rfl h
  | 0, j + 1, _, x => by
    rw [← LinearMap.id_apply (R := ℚ) x, ← homolMap_id, ← cocycleModZeroIso.hom_inv_id,
      homolMap_comp, LinearMap.comp_apply, homol_const_succ_eq_zero _ j
        (homolMap cocycleModZeroIso.hom (j + 1) x), map_zero]
  | n + 1, 0, _, x => by
    obtain ⟨y, rfl⟩ := (modelSES n).proj_zero_surjective x
    exact (congrArg _ (homol_cochainMod_eq_zero n 0 y)).trans (map_zero _)
  | n + 1, j + 1, h, x => (modelSES_δ_bijective n j).1 <| by
    rw [homol_cocycleMod_eq_zero (n := n) (j := j) (by omega) ((modelSES n).δ j x)]
    exact (map_zero _).symm

end StableMappingClass.RationalLoop
