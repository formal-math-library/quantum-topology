import Canon.Lemmas.InfinityCat.ModuleUnit.ActionEnds
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OrbitImages
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.SystemWeights
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FibreProductEquivalences

/-!
# Frames of a local system of a commutative group

Let `H` be a commutative affine group over an algebraically closed field.  The elements of `H` are
automorphisms of each local system of `H`, so all its frames at a point `x` are equivalent.

## Main results

* `DerivedGeometry.Prestack.areNaturallyEquivalentOver_fibreProduct_of_section`: points of fibres of
  a map with a section up to equivalence.
* `SatakeTheory.MainEquivalence.exists_trivial_translate`: translates by the trivial torsor.
* `SatakeTheory.MainEquivalence.areNaturallyEquivalentOver_framedTorsor`: frames.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet AlgebraicGeometry
open InfinityCat (AreNaturallyEquivalentOver)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W Y Z V : Prestack k}

/-- A map equivalent to the image of a map `t` along a left fibration is the image of one equivalent
to `t`. -/
theorem exists_lift_of_areNaturallyEquivalentOver {p : Y ⟶ Z} (hp : leftFibrations (Hom.points p))
    {t : W ⟶ Y} {s : W ⟶ Z}
    (h : AreNaturallyEquivalentOver Z.proj (Hom.points (t ≫ p)) (Hom.points s)) :
    ∃ t' : W ⟶ Y, t' ≫ p = s ∧
      AreNaturallyEquivalentOver Y.proj (Hom.points t) (Hom.points t') := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨-, H, H₀, H₁, hH, -⟩ := h
  have := InfinityCat.leftAnodyne_ι₀ W.points (Hom.points p) hp
  have sq : CommSq (Hom.points t) ι₀ (Hom.points p) H := ⟨H₀.symm⟩
  have hl : sq.lift ≫ Y.proj = fst _ _ ≫ W.proj := by
    rw [← Hom.points_proj p, sq.fac_right_assoc, hH, Hom.points_proj]
  refine ⟨ObjectProperty.homMk (Over.homMk (ι₁ ≫ sq.lift) ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext ?_),
    areNaturallyEquivalentOver_of_overHomotopy Y.property sq.lift sq.fac_left rfl hl⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hl).trans (ι₁_fst_assoc _ _))
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) sq.fac_right).trans H₁)

variable {r : Y ⟶ V} {c : V ⟶ Y} {u b : point k ⟶ V}

/-- A point of the fibre of `r` over a point in the image of `c` comes from the fibre of `c ≫ r`. -/
theorem exists_comp_mapLeft_eq {s : point k ⟶ fibreProduct r u}
    (hs : s ≫ fibreProduct.fst r u = b ≫ c) :
    ∃ q : point k ⟶ fibreProduct (c ≫ r) u, q ≫ fibreProduct.mapLeft c rfl = s := by
  have sq := fibreProduct.isPullback_fst_mapLeft c r u
  have w : b.hom.left ≫ c.hom.left = s.hom.left ≫ (fibreProduct.fst r u).hom.left :=
    congrArg (fun m ↦ m.hom.left) hs.symm
  have hw : sq.lift _ _ w ≫ (fibreProduct (c ≫ r) u).obj.hom = (point k).obj.hom := by
    rw [← Over.w (fibreProduct.fst (c ≫ r) u).hom, sq.lift_fst_assoc, Over.w b.hom]
  exact ⟨ObjectProperty.homMk (Over.homMk (sq.lift _ _ w) hw),
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ w))⟩

/-- The fibres of a map equivalent to the identity are points. -/
theorem rlp_monomorphisms_fibre {f : V ⟶ V}
    (hf : AreNaturallyEquivalentOver V.proj (Hom.points f) (Hom.points (𝟙 V))) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (fibreProduct f u).proj := by
  have := animatedAlgebras.quasicategory k
  have := V.property.innerFibration
  obtain ⟨θ, hθ, -⟩ := exists_isPointwiseEquivalence_fibreProduct (f := f) (g := u) (f' := 𝟙 V)
    (g' := u) (isPointwiseEquivalence_id V) (isPointwiseEquivalence_id _)
    (isPointwiseEquivalence_id V) (by simpa only [Category.comp_id] using hf)
    (by
      rw [Category.comp_id, Category.id_comp]
      exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
  have h₁ : IsPointwiseEquivalence (fibreProduct.snd (𝟙 V) u) := isPointwiseEquivalence_of_rlp
    (InfinityCat.pathFibreProduct.trivialFibrations_snd_id u.hom V.property)
  have e : θ ≫ fibreProduct.snd (𝟙 V) u = toPoint (fibreProduct f u) :=
    ObjectProperty.hom_ext _ (Over.mkIdTerminal.hom_ext _ _)
  have h₂ : IsPointwiseEquivalence (toPoint (fibreProduct f u)) := by
    rw [← e]
    exact hθ.comp h₁
  exact h₂.rlp_monomorphisms (fibreProduct f u).property

/-- If `r : Y ⟶ V` has a section `c` up to equivalence, the points of the fibre of `r` at `u` that
lie over one point in the image of `c` are equivalent. -/
theorem areNaturallyEquivalentOver_fibreProduct_of_section
    (hc : AreNaturallyEquivalentOver V.proj (Hom.points (c ≫ r)) (Hom.points (𝟙 V)))
    {t t' : point k ⟶ fibreProduct r u}
    (h : AreNaturallyEquivalentOver Y.proj (Hom.points (t ≫ fibreProduct.fst r u))
      (Hom.points (b ≫ c)))
    (h' : AreNaturallyEquivalentOver Y.proj (Hom.points (t' ≫ fibreProduct.fst r u))
      (Hom.points (b ≫ c))) :
    AreNaturallyEquivalentOver (fibreProduct r u).proj (Hom.points t) (Hom.points t') := by
  have := animatedAlgebras.quasicategory k
  have hq := leftFibrations.isCoCartesianFibration (fibreProduct r u).property
  obtain ⟨s, hs, h₁⟩ := exists_lift_of_areNaturallyEquivalentOver
    (fibreProduct.leftFibrations_fst r u) h
  obtain ⟨s', hs', h₁'⟩ := exists_lift_of_areNaturallyEquivalentOver
    (fibreProduct.leftFibrations_fst r u) h'
  obtain ⟨q, rfl⟩ := exists_comp_mapLeft_eq hs
  obtain ⟨q', rfl⟩ := exists_comp_mapLeft_eq hs'
  have e := InfinityCat.areNaturallyEquivalentOver_comp_overHom (fibreProduct r u).property
    (fibreProduct.mapLeft (g := u) c rfl : fibreProduct (c ≫ r) u ⟶ _).hom
    (InfinityCat.areNaturallyEquivalentOver_of_rlp (rlp_monomorphisms_fibre hc)
      ((Over.w q.hom).trans (Over.w q'.hom).symm))
  exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq h₁
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq e
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq h₁'))

end DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral LanglandsTheory
  SatakeTheory.Tori HopfAlgebra SatakeTheory.CoarseFunctor
open scoped TensorProduct

variable {k : Type u} [Field k] [CharZero k] {B C : Type u} [CommRing B] [HopfAlgebra k B]
  [CommRing C] [HopfAlgebra k C] {i : B →ₐc[k] C} {BB BC : Prestack k}
  {ηB : classifyingPoints k B ⟶ BB.obj} {ηC : classifyingPoints k C ⟶ BC.obj}

/-- **The trivial torsor of a central subgroup** does not move the torsors of the group. -/
theorem exists_trivial_translate
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k B R),
      Commute (pointsPrecomp i R z) g)
    (hB : IsClassifyingStack k B ηB) (hC : IsClassifyingStack k C ηC) {a : prod BC BB ⟶ BB}
    (ha : IsInducedClassifyingMap (mulCentral hc) (productClassifyingMap ηC ηB) ηB a) :
    ∃ b : point k ⟶ BC, AreNaturallyEquivalentOver BB.proj
      (Hom.points (prod.lift (toPoint BB ≫ b) (𝟙 BB) ≫ a)) (Hom.points (𝟙 BB)) := by
  have := (point k).property.innerFibration
  obtain ⟨η₀, hη₀⟩ := exists_isClassifyingStack_point (k := k) (H := k) fun _ ↦ ⟨fun _ _ ↦
    Units.ext (WithConv.ext (Subsingleton.elim _ _))⟩
  obtain ⟨b, hb⟩ := exists_inducedMap hη₀ hC (Bialgebra.counitBialgHom k C)
  have h₀ : IsInducedClassifyingMap (Bialgebra.unitBialgHom k B) ηB η₀ (toPoint BB) := by
    have e : ηB ≫ (toPoint BB).hom = classifyingPointsMap (Bialgebra.unitBialgHom k B) ≫ η₀ :=
      Over.mkIdTerminal.hom_ext _ _
    exact (congrArg (fun m ↦ AreNaturallyEquivalentOver (point k).proj (ηB ≫ (toPoint BB).hom).left
      m.left) e).mp (InfinityCat.CatTransfer.areNaturallyEquivalentOver_rfl _)
  let ρ : C ⊗[k] B →ₐc[k] B :=
    (Bialgebra.TensorProduct.lid k B : k ⊗[k] B →ₐc[k] B).comp
      (Bialgebra.TensorProduct.map (Bialgebra.counitBialgHom k C) (.id k B))
  have h₁ : IsInducedClassifyingMap ρ ηB (productClassifyingMap ηC ηB)
      (prod.lift (toPoint BB ≫ b) (𝟙 BB)) := by
    have e₁ : ρ.comp (FDComod.includeLeftBialgHom k C B) =
        (Bialgebra.unitBialgHom k B).comp (Bialgebra.counitBialgHom k C) :=
      BialgHom.ext fun c ↦ (Algebra.algebraMap_eq_smul_one _).symm
    have e₂ : ρ.comp (FDComod.includeRightBialgHom k C B) = BialgHom.id k B :=
      BialgHom.ext fun b ↦ by
        change (Coalgebra.counit (R := k) (1 : C)) • b = b
        simp
    exact isInducedClassifyingMap_lift (e₁ ▸ isInducedClassifyingMap_comp h₀ hb)
      (e₂ ▸ isInducedClassifyingMap_id ηB)
  have h₂ : ρ.comp (mulCentral hc) = BialgHom.id k B := by
    have h (y : B ⊗[k] B) : ρ ((i : B →ₗ[k] C).rTensor B y) =
        TensorProduct.lid k B ((Coalgebra.counit (R := k) (A := B)).rTensor B y) := by
      induction y with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y => exact congrArg (· • y) (CoalgHomClass.counit_comp_apply i x)
    refine BialgHom.ext fun b ↦ ?_
    change ρ (mulCentral hc b) = b
    rw [mulCentral_apply, h, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]
  exact ⟨b, areNaturallyEquivalentOver_of_induced hB hB
    (h₂ ▸ isInducedClassifyingMap_comp h₁ ha) (isInducedClassifyingMap_id ηB)⟩

/-- **The frames of a local system of a commutative group** at a point are equivalent. -/
theorem areNaturallyEquivalentOver_framedTorsor [IsAlgClosed k] [Coalgebra.IsCocomm k C]
    {X : Over (Spec (CommRingCat.of k))} (hC : IsClassifyingStack k C ηC)
    (x : point k ⟶ schemeDeRham X) {u : point k ⟶ BC}
    {t t' : point k ⟶ fibreProduct (evaluationAt x BC) u}
    (h : AreNaturallyEquivalentOver (localSystems X BC).proj (t ≫ fibreProduct.fst _ _).hom.left
      (t' ≫ fibreProduct.fst _ _).hom.left) :
    AreNaturallyEquivalentOver (fibreProduct (evaluationAt x BC) u).proj t.hom.left
      t'.hom.left := by
  have := animatedAlgebras.quasicategory k
  have hq := leftFibrations.isCoCartesianFibration (localSystems X BC).property
  have hc (R : CommAlgCat.{u} k) (z g : HopfAlgebra.Points k C R) :
      Commute (pointsPrecomp (BialgHom.id k C) R z) g := Units.ext (mul_comm _ _)
  obtain ⟨a, ha⟩ := exists_inducedMap (isClassifyingStack_productClassifyingMap hC hC) hC
    (mulCentral hc)
  obtain ⟨m, hm⟩ := exists_isPointwiseMap X a
  obtain ⟨b, hb⟩ := exists_trivial_translate hc hC hC ha
  -- the products of the local system of `t` with constant ones
  let s := t ≫ fibreProduct.fst (evaluationAt x BC) u
  let c : BC ⟶ localSystems X BC := prod.lift (𝟙 BC) (toPoint BC ≫ s) ≫ m
  have h₁ : c ≫ evaluationAt x BC =
      prod.lift (𝟙 BC) (toPoint BC ≫ s ≫ evaluationAt x BC) ≫ a := by
    rw [Category.assoc, hm.comp_evaluationAt, ← Category.assoc]
    refine congrArg (· ≫ a) (Prestack.prod.hom_ext ?_ ?_)
    · rw [Category.assoc, Prestack.prod.map_fst, Category.comp_id, Prestack.prod.lift_fst,
        Prestack.prod.lift_fst]
    · rw [Category.assoc, Prestack.prod.map_snd, Prestack.prod.lift_snd,
        reassoc_of% Prestack.prod.lift_snd, Category.assoc]
  have h₂ : b ≫ c = s ≫ prod.lift (toPoint _ ≫ b) (𝟙 _) ≫ m := by
    have e (f : point k ⟶ point k) : f = 𝟙 _ :=
      ObjectProperty.hom_ext _ (Over.mkIdTerminal.hom_ext _ _)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m) (Prestack.prod.hom_ext ?_ ?_)).trans (Category.assoc _ _ _))
    · rw [Category.assoc, Prestack.prod.lift_fst, Category.assoc, Prestack.prod.lift_fst,
        ← Category.assoc, e (s ≫ _), Category.comp_id, Category.id_comp]
    · rw [Category.assoc, Prestack.prod.lift_snd, Category.assoc, Prestack.prod.lift_snd,
        ← Category.assoc, e (b ≫ _), Category.comp_id, Category.id_comp]
  have h₃ : AreNaturallyEquivalentOver (localSystems X BC).proj (Hom.points s)
      (Hom.points (b ≫ c)) := by
    rw [h₂]
    have h₄ := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left (Hom.points s)
      (hm.areNaturallyEquivalentOver_lift hb)
    rw [localSystemsMap_id] at h₄
    exact InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq h₄
  refine areNaturallyEquivalentOver_fibreProduct_of_section (c := c) (b := b) ?_ h₃
    (InfinityCat.CatTransfer.areNaturallyEquivalentOver_trans hq
      (InfinityCat.CatTransfer.areNaturallyEquivalentOver_symm hq h) h₃)
  rw [h₁]
  exact areNaturallyEquivalentOver_translate hc hC hC ha (isInducedClassifyingMap_id ηC) _

end SatakeTheory.MainEquivalence
