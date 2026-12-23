import Canon.MainEquivalence.LinePush
import Canon.MainEquivalence.TorsorTwist

/-!
# Untwisting a torsor

Let `j : Z ⟶ G` be a homomorphism to the centre of `G`. For a torsor `W` of `G` and a torsor `L` of
`Z` on one base there is a torsor `T` whose twist by `L` is `W`. If a central cocharacter contracts
a group, then `T` is the type of the bundles whose pushes along sections of `L` have the type `W`.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_untwist`: the torsor `T`.
* `MainEquivalence.exists_typePush`: types of pushed bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard SatakeTheory.MainEquivalence
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G Z Y : Over B} [GrpObj G] [GrpObj Z] {j : Z ⟶ G}

/-- The inverse of a homomorphism to the centre. -/
theorem IsCentralPoint.isMonHom_inv [IsMonHom j] (hj : IsCentralPoint j) : IsMonHom j⁻¹ where
  one_hom := by
    simp only [MonObj.one_eq_one, GrpObj.comp_inv, MonObj.one_comp, inv_one]
  mul_hom := by
    have h : μ[Z] = fst Z Z * snd Z Z := by rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have h' : (j⁻¹ ⊗ₘ j⁻¹) ≫ μ[G] = (fst _ _ ≫ j⁻¹) * (snd _ _ ≫ j⁻¹) := by
      rw [Hom.mul_def, lift_fst_comp_snd_comp]
    rw [h', h, GrpObj.comp_inv, GrpObj.comp_inv, GrpObj.comp_inv, MonObj.mul_comp, mul_inv_rev,
      ← mul_inv_rev, ← mul_inv_rev, hj]

omit [GrpObj Z] in
/-- The product of a point with one of a subgroup. -/
theorem lift_centralMul {V : Over B} (t : V ⟶ G) (u : V ⟶ Z) :
    lift t u ≫ centralMul j = t * (u ≫ j) := by
  rw [centralMul, MonObj.comp_mul, lift_fst, lift_snd_assoc]

/-- The action on an inverse image as an action of pairs. -/
theorem act_pullback_eq (P : SchemeTorsor G Y) (L : SchemeTorsor Z Y) :
    (P.pullback L.proj).act =
      lift (fst (P.prod L).tot G) (lift (snd (P.prod L).tot G) 1) ≫ (P.prod L).act := by
  have h₁ : lift (fst (P.prod L).tot G) (lift (snd (P.prod L).tot G) 1) ≫ (P.prod L).act ≫
      P.prodFst L = lift (fst (P.prod L).tot G ≫ P.prodFst L) (snd (P.prod L).tot G) ≫ P.act := by
    rw [act_prodFst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst]
  have h₂ : lift (fst (P.prod L).tot G) (lift (snd (P.prod L).tot G) 1) ≫ (P.prod L).act ≫
      P.prodSnd L = fst (P.prod L).tot G ≫ P.prodSnd L := by
    rw [act_prodSnd, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_snd]
    exact L.action.act_one_point _
  exact (P.isPullback_prodFst L).hom_ext
    ((P.act_pullbackFst L.proj).trans (h₁.symm.trans (Category.assoc _ _ _).symm))
    ((P.pullback L.proj).act_proj.trans (h₂.symm.trans (Category.assoc _ _ _).symm))

variable [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- **Untwisting**: a torsor is the twist of another one by a torsor of a central subgroup. -/
theorem exists_untwist [IsMonHom j] (hj : IsCentralPoint j) (W : SchemeTorsor G Y)
    (L : SchemeTorsor Z Y) : ∃ (T : SchemeTorsor G Y) (h : (T.prod L).tot ⟶ W.tot),
      h ≫ W.proj = (T.prod L).proj ∧
        (T.prod L).act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ centralMul j) ≫ W.act := by
  have := hj.isMonHom_inv
  have hj' : IsCentralPoint j⁻¹ := fun V t g => by
    rw [GrpObj.comp_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, hj, mul_inv_cancel_right]
  have := isMonHom_centralMul hj'
  let T := inducedAlong (centralMul j⁻¹) (W.prod L)
  let a : (W.prod L).tot ⟶ T.tot := toInducedAlong (centralMul j⁻¹) (W.prod L)
  have ha : a ≫ T.proj = W.prodSnd L ≫ L.proj :=
    (toInducedAlong_proj _ _).trans (W.isPullback_prodFst L).w
  -- points of the products
  have hW : ∀ {V : Over B} (x : V ⟶ (W.prod L).tot) (t : V ⟶ G) (u : V ⟶ Z),
      lift x (lift t u) ≫ (W.prod L).act ≫ a = lift (x ≫ a) (t * (u ≫ j)⁻¹) ≫ T.act := by
    intro V x t u
    rw [act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_centralMul,
      GrpObj.comp_inv]
  let φ : (W.prod L).tot ⟶ (T.prod L).tot :=
    (T.isPullback_prodFst L).lift a (W.prodSnd L) ha
  have hφ₁ : φ ≫ T.prodFst L = a := IsPullback.lift_fst _ _ _ _
  have hφ₂ : φ ≫ T.prodSnd L = W.prodSnd L := IsPullback.lift_snd _ _ _ _
  have hφ : ∀ {V : Over B} (x : V ⟶ (W.prod L).tot) (t : V ⟶ G) (u : V ⟶ Z),
      lift (x ≫ φ) (lift t u) ≫ (T.prod L).act =
        lift x (lift (t * (u ≫ j)) u) ≫ (W.prod L).act ≫ φ := by
    intro V x t u
    refine (T.isPullback_prodFst L).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, Category.assoc, hφ₁, hW, mul_inv_cancel_right,
        act_prodFst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, Category.assoc, hφ₁]
    · rw [Category.assoc, Category.assoc, Category.assoc, hφ₂, act_prodSnd, act_prodSnd,
        comp_lift_assoc, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_snd, lift_fst_assoc,
        lift_snd_assoc, lift_snd, Category.assoc, hφ₂]
  have : IsIso φ := by
    let Φ : W.pullback L.proj ⟶ T.pullback L.proj := ⟨φ, hφ₂, by
      have h := hφ (fst (W.prod L).tot G) (snd (W.prod L).tot G) 1
      refine (congrArg (· ≫ φ) (act_pullback_eq W L)).trans (Eq.trans ?_
        (congrArg (lift (fst (W.prod L).tot G ≫ φ) (snd (W.prod L).tot G) ≫ ·)
          (act_pullback_eq T L)).symm)
      rw [MonObj.one_comp, mul_one] at h
      have h' : lift (fst (W.prod L).tot G ≫ φ) (snd (W.prod L).tot G) ≫
          lift (fst (T.prod L).tot G) (lift (snd (T.prod L).tot G) 1) ≫ (T.prod L).act =
            lift (fst (W.prod L).tot G ≫ φ) (lift (snd (W.prod L).tot G) 1) ≫ (T.prod L).act := by
        rw [comp_lift_assoc, comp_lift, lift_fst, lift_snd, MonObj.comp_one]
      exact (Category.assoc _ _ _).trans (h.symm.trans h'.symm)⟩
    exact isIso_hom Φ
  refine ⟨T, inv φ ≫ W.prodFst L, ?_, ?_⟩
  · rw [Category.assoc, IsIso.inv_comp_eq, prod_proj, reassoc_of% hφ₁]
    exact (toInducedAlong_proj _ (W.prod L)).symm
  · have h := hφ (fst (T.prod L).tot (G ⊗ Z) ≫ inv φ) (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _)
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← comp_lift, lift_fst_snd,
      Category.comp_id, lift_fst_snd, Category.id_comp] at h
    rw [h, Category.assoc, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, act_prodFst,
      comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, Category.assoc, centralMul,
      MonObj.comp_mul]

end AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X M : Over (Spec (CommRingCat.of k))} [GrpObj M]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {c' : Contraction M}
  {V₀ : BunPoint X M}

omit [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] in
/-- The cocharacter of a trivial contraction is central. -/
theorem Contraction.isCentralPoint (hc' : c'.act = snd _ _) :
    SchemeTorsor.IsCentralPoint c'.cocharacter :=
  fun V t g => by
    have h := c'.units_act t g
    rw [hc', lift_snd] at h
    exact (mul_inv_eq_iff_eq_mul.1 h.symm)

/-- A torsor is the push of one that does not depend on the section. -/
theorem exists_forall_pushMap (hc' : c'.act = snd _ _) {Y Y₀ : Over (Spec (CommRingCat.of k))}
    (q : Y ⟶ Y₀) (W : SchemeTorsor M Y₀) (L : SchemeTorsor (lineUnits k) Y) :
    ∃ (T : SchemeTorsor M Y) (h : (T.prod L).tot ⟶ W.tot), ∀ s : SectionOfLine L,
      ∃ m : PushMap c' s T q W, m.hom = h := by
  have := c'.isMonHom
  obtain ⟨T, h, h₁, h₂⟩ := SchemeTorsor.exists_untwist (c'.isCentralPoint hc') (W.pullback q) L
  refine ⟨T, h ≫ W.pullbackFst q, fun s => ⟨⟨_, ?_, ?_⟩, rfl⟩⟩
  · rw [Category.assoc, SchemeTorsor.pullbackFst_proj, reassoc_of% h₁]
  · rw [reassoc_of% h₂, SchemeTorsor.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd,
      pushCocycle, hc', lift_snd, centralMul, MonObj.comp_mul]
    rfl

/-- **Types of pushed bundles** exist and do not depend on the section. -/
theorem exists_typePush (hc' : c'.act = snd _ _) {A : CommAlgCat.{u} k} (f : V₀.algebra ⟶ A)
    (L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))) :
    ∃ (T : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (op A)))
      (h : (T.prod L).tot ⟶ V₀.torsor.tot), ∀ s : SectionOfLine L,
        ∃ m : PushMap c' s T (X ◁ (algSpec (.of k)).map f.op) V₀.torsor, m.hom = h :=
  exists_forall_pushMap hc' _ V₀.torsor L

end MainEquivalence

end
