import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Functions
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Charts.Affine

/-!
# Sections of associated bundles over affine charts

Let `j : Spec B → Y` be an open immersion with image `U` and let `q` exhibit the torsor of an
algebra `A` over `B` as the restriction of a torsor `P` along `j`. For a representation `V` with
basis and coefficients `c` the sections of the associated bundle over `U` are, through `q` and
the coordinates, the rows of `A` for the contragredient comatrix `(i, l) ↦ S (c l i)`, compatibly
with restriction.

## Main definitions

* `ClassicalLanglands.BunG.Chart.sectionRows`: the rows of a section.

## Main results

* `ClassicalLanglands.BunG.Chart.bijective_sectionRows`: they are all the rows, each once.
* `ClassicalLanglands.BunG.Chart.sectionRows_res`: compatibility with restriction.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian
open scoped TensorProduct

namespace SatakeTheory.RankOne.FDComod.IsComatrix

open _root_.FDComod

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {n : ℕ} {c : Fin n → Fin n → H}

/-- A family is fixed by the action twisted with a comatrix exactly when it transforms by the
contragredient comatrix. -/
theorem forall_tmul_one_eq_iff (hc : IsComatrix (k := k) c) (ρ : A → A ⊗[k] H) (a : Fin n → A) :
    (∀ i, a i ⊗ₜ[k] (1 : H) = ∑ l, ρ (a l) * ((1 : A) ⊗ₜ[k] c i l)) ↔
      ∀ j, ρ (a j) = ∑ i, a i ⊗ₜ[k] HopfAlgebra.antipode k (c j i) := by
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · calc ρ (a j) = ∑ l, ρ (a l) * ((1 : A) ⊗ₜ[k] ∑ i, HopfAlgebra.antipode k (c j i) * c i l) := by
          simp only [hc.sum_antipode_mul, TensorProduct.tmul_ite, mul_ite, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Algebra.TensorProduct.one_def, mul_one]
      _ = ∑ i, (∑ l, ρ (a l) * ((1 : A) ⊗ₜ[k] c i l)) *
            ((1 : A) ⊗ₜ[k] HopfAlgebra.antipode k (c j i)) := by
          simp only [TensorProduct.tmul_sum, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm (c i l)]
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by
          rw [← h i, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · calc a i ⊗ₜ[k] (1 : H) =
          ∑ m, a m ⊗ₜ[k] ∑ l, c i l * HopfAlgebra.antipode k (c l m) := by
          simp only [hc.sum_mul_antipode, TensorProduct.tmul_ite, Finset.sum_ite_eq,
            Finset.mem_univ, if_true]
      _ = ∑ l, ρ (a l) * ((1 : A) ⊗ₜ[k] c i l) := by
          simp only [h, TensorProduct.tmul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm (c i l)]

end SatakeTheory.RankOne.FDComod.IsComatrix

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π) {V : FDComod.{u, u} k H} {n : ℕ}
  (b : Module.Basis (Fin n) k V)

/-- The coordinates of a twisted function. -/
theorem coord_actTwist (U : Y.Opens) (s : totalSections f π U ⊗[k] V) (i : Fin n) :
    TensorProduct.equivFinsuppOfBasisRight b (actTwist f π α hα V U s) i =
      ∑ l, actMap f π α hα U (TensorProduct.equivFinsuppOfBasisRight b s l) *
        groupMap f π U (FDComod.coeff V b i l) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy, add_mul, Finset.sum_add_distrib]
  | tmul a v =>
    conv_lhs => rw [← b.sum_repr v]
    simp only [TensorProduct.tmul_sum, map_sum, Finsupp.finsetSum_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [TensorProduct.tmul_smul, map_smul, map_smul, Finsupp.smul_apply, actTwist_tmul, evalCoact]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, FDComod.coact_basis, map_sum,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul, AlgHom.toLinearMap_apply, Finset.smul_sum,
      TensorProduct.smul_tmul', smul_eq_mul, Finsupp.finsetSum_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, b.repr_self, Finsupp.single_apply,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_smul,
      smul_mul_assoc]

/-- A tensor is an equivariant section exactly when its coordinates are fixed by the twisted
action. -/
theorem mem_equivariantSections_iff_coord (U : Y.Opens) (s : totalSections f π U ⊗[k] V) :
    s ∈ equivariantSections f π α hα V U ↔
      ∀ i, projMap f π U (TensorProduct.equivFinsuppOfBasisRight b s i) =
        ∑ l, actMap f π α hα U (TensorProduct.equivFinsuppOfBasisRight b s l) *
          groupMap f π U (FDComod.coeff V b i l) := by
  show constTwist f π V U s = actTwist f π α hα V U s ↔ _
  rw [← (TensorProduct.equivFinsuppOfBasisRight b).injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [constTwist, coords_rTensor, coord_actTwist]
  rfl

namespace BunG.Chart

open _root_.ClassicalLanglands.BunG

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [CommRing B] [Algebra k B]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {T : HopfAlgebra.AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
  (hq : BeilinsonDrinfeldGrassmannian.IsBaseChange T.torsor P j q) {U : Y.left.Opens} (hU : ∀ x,
    j.left x ∈ U)

include hq hU in
/-- The chart maps into the preimage of its image. -/
theorem top_le_preimage : ⊤ ≤ q.left ⁻¹ᵁ (P.proj.left ⁻¹ᵁ U) := fun x _ ↦ by
  show P.proj.left (q.left x) ∈ U
  have h : P.proj.left (q.left x) = j.left (T.torsor.proj.left x) :=
    congrArg (fun f ↦ f.left x) hq.isPullback.w
  rw [h]
  exact hU _

/-- Functions on the part of the torsor over the chart, as elements of the algebra. -/
def funMap : totalSections Y.hom P.proj.left U →ₐ[k] T :=
  specPullback q.left ((congrArg (q.left ≫ ·) (Over.w P.proj)).trans (Over.w q))
    (top_le_preimage hq hU)

/-- The map `Spec (A ⊗ H) ⟶ P × G` of a chart. -/
def productMap : Spec (.of (T ⊗[k] H)) ⟶
    pullback (P.proj.left ≫ Y.hom) (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  pullback.lift
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeft :
      T →ₐ[k] T ⊗[k] H).toRingHom) ≫ q.left)
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      H →ₐ[k] T ⊗[k] H).toRingHom))
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((congrArg (q.left ≫ ·) (Over.w P.proj)).trans
      (Over.w q))).trans
      ((Over.w (algHomEquivSpec (Algebra.TensorProduct.includeLeft :
        T →ₐ[k] T ⊗[k] H))).trans
          (Over.w (algHomEquivSpec (Algebra.TensorProduct.includeRight :
            H →ₐ[k] T ⊗[k] H))).symm)))

include hq in
/-- The chart of `P × G` as the action of affine points. -/
theorem productMap_comp_schemeAct :
    productMap (q := q) ≫ P.schemeAct =
      Spec.map (CommRingCat.ofHom T.isAlgebraCoaction.algHom.toRingHom) ≫ q.left := by
  have h : algHomEquivSpec T.isAlgebraCoaction.algHom ≫ q =
      lift (algHomEquivSpec Algebra.TensorProduct.includeLeft ≫ q)
        (algHomEquivSpec Algebra.TensorProduct.includeRight) ≫ P.act := by
    have ha : SchemeTorsor.specAct T.isAlgebraCoaction ≫ q =
        lift (fst ((Spec (.of T)).asOver (Spec (.of k)))
          ((Spec (.of H)).asOver (Spec (.of k))) ≫ q) (snd _ _) ≫ P.act := hq.act
    have e := (specTensorIso T H).hom ≫= ha
    rw [SchemeTorsor.specAct, Category.assoc,
      Iso.hom_inv_id_assoc, comp_lift_assoc, specTensorIso_hom_fst_assoc,
      specTensorIso_hom_snd] at e
    exact e
  refine Eq.trans ?_ (congrArg (fun f ↦ f.left) h).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.act.left) ?_)
  apply pullback.hom_ext
  · refine Eq.trans ?_ (congrArg (fun f ↦ f.left) (lift_fst
      (algHomEquivSpec (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] H) ≫ q)
      (algHomEquivSpec Algebra.TensorProduct.includeRight))).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pullback.lift_fst _ _ _).trans
      (Category.comp_id _))).trans (pullback.lift_fst _ _ _))
  · refine Eq.trans ?_ (congrArg (fun f ↦ f.left) (lift_snd
      (algHomEquivSpec (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] H) ≫ q)
      (algHomEquivSpec Algebra.TensorProduct.includeRight))).symm
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((pullback.lift_snd _ _ _).trans
      (Category.comp_id _))).trans (pullback.lift_snd _ _ _))

/-- Functions on the part of `P × G` over the chart, as elements of `A ⊗ H`. -/
def productFunMap : productSections (H := H) Y.hom P.proj.left U →ₐ[k] T ⊗[k] H :=
  specPullback (productMap (q := q))
    ((pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((congrArg (q.left ≫ ·) (Over.w P.proj)).trans (Over.w q))).trans
        (Over.w (algHomEquivSpec (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] H))))))
    (fun x _ ↦ by
      show (productMap (q := q) ≫ pullback.fst _ _) x ∈ P.proj.left ⁻¹ᵁ U
      rw [productMap, pullback.lift_fst]
      exact top_le_preimage hq hU trivial)

variable {hq hU}

/-- Functions constant in the group variable. -/
theorem productFunMap_projMap (x : totalSections Y.hom P.proj.left U) :
    productFunMap hq hU (projMap Y.hom P.proj.left U x) = funMap hq hU x ⊗ₜ 1 :=
  (specPullback_overMap x).trans
    (specPullback_comp (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] H)
      (pullback.lift_fst _ _ _).symm x)

/-- Functions along the action. -/
theorem productFunMap_actMap (x : totalSections Y.hom P.proj.left U) :
    productFunMap hq hU (actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj U x) =
      T.coaction.coact (funMap hq hU x) :=
  (specPullback_overMap x).trans
    (specPullback_comp T.isAlgebraCoaction.algHom (productMap_comp_schemeAct hq).symm x)

/-- Functions on the group. -/
theorem productFunMap_groupMap (h : H) :
    productFunMap hq hU (groupMap Y.hom P.proj.left U h) = 1 ⊗ₜ h := by
  refine Eq.trans (specPullback_overMap (hh := pullback.condition.symm) (toSpecSections H h)) ?_
  exact specPullback_toSpecSections
    (Algebra.TensorProduct.includeRight : H →ₐ[k] T ⊗[k] H) (pullback.lift_snd _ _ _) h

variable (hq hU)

include hq hU in
/-- The functions over the chart are those of the algebra. -/
theorem bijective_funMap (hj : IsOpenImmersion j.left) (hU' : U ≤ j.left.opensRange) :
    Function.Bijective (funMap hq hU) := by
  let g : Spec (.of T) ⟶ P.tot.left := q.left
  have : IsOpenImmersion g :=
    MorphismProperty.of_isPullback (hq.isPullback.map (Over.forget _)).flip hj
  refine bijective_specPullback (g := g) fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := hU' hx
  obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
    (hq.isPullback.map (Over.forget _)) x y hy.symm
  exact ⟨z, hz⟩

include hq hU in
/-- The functions on the product over the chart are those of `A ⊗ H`. -/
theorem bijective_productFunMap (hj : IsOpenImmersion j.left) (hU' : U ≤ j.left.opensRange) :
    Function.Bijective (productFunMap hq hU) := by
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have : IsAffineHom P.proj.left := P.isAffineHom_proj
  have hUeq : U = j.left.opensRange := le_antisymm hU' (by rintro _ ⟨x, rfl⟩; exact hU x)
  have haff : IsAffineOpen U := by
    let g : Spec (.of B) ⟶ Y.left := j.left
    have : IsOpenImmersion g := hj
    rw [hUeq]
    exact isAffineOpen_opensRange g
  have h : (productFunMap hq hU).comp (productLift Y.hom P.proj.left U) =
      Algebra.TensorProduct.map (funMap hq hU) (AlgHom.id k H) :=
    Algebra.TensorProduct.ext' fun a c ↦ by
      simp [productLift, productFunMap_projMap, productFunMap_groupMap]
  refine (Function.Bijective.of_comp_iff _ (bijective_productLift Y.hom P.proj.left haff)).1 ?_
  rw [← AlgHom.coe_comp, h]
  exact TensorProduct.map_bijective (bijective_funMap hq hU hj hU') Function.bijective_id

variable {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)

/-- The coordinates of an equivariant section over the chart form a row. -/
theorem funMap_coord_mem_rows {s : totalSections Y.hom P.proj.left U ⊗[k] V}
    (hs : s ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U) :
    (fun i ↦ funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b s i)) ∈
      T.rows fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i) := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2
    (((FDComod.isComatrix_coeff V b).forall_tmul_one_eq_iff T.coaction.coact _).1 fun i ↦ ?_)
  have e := congrArg (productFunMap hq hU) ((mem_equivariantSections_iff_coord
    Y.hom P.proj.left P.schemeAct P.schemeAct_proj b U s).1 hs i)
  simp only [map_sum, map_mul, productFunMap_projMap, productFunMap_actMap,
    productFunMap_groupMap] at e
  exact e

/-- The rows of a section of the associated bundle over the chart. -/
def sectionRows :
    equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U →+
      T.rows fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i) where
  toFun s := ⟨_, funMap_coord_mem_rows hq hU b s.2⟩
  map_zero' := Subtype.ext (funext fun i ↦ by simp)
  map_add' s s' := Subtype.ext (funext fun i ↦ by simp)

/-- The entries of the rows of a section. -/
theorem sectionRows_apply
    (s : equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U) (i : Fin n) :
    (sectionRows hq hU b s : Fin n → T) i =
      funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b s.1 i) :=
  rfl

/-- **Over a chart the sections are the rows of the algebra.** -/
theorem bijective_sectionRows (hj : IsOpenImmersion j.left) (hU' : U ≤ j.left.opensRange) :
    Function.Bijective (sectionRows hq hU b) := by
  have hσ := bijective_funMap hq hU hj hU'
  constructor
  · intro s s' h
    refine Subtype.ext ((TensorProduct.equivFinsuppOfBasisRight b).injective
      (Finsupp.ext fun i ↦ hσ.1 ?_))
    exact congrFun (congrArg Subtype.val h) i
  · intro v
    choose a ha using fun i ↦ hσ.2 ((v : Fin n → T) i)
    let s : totalSections Y.hom P.proj.left U ⊗[k] V :=
      (TensorProduct.equivFinsuppOfBasisRight b).symm (Finsupp.equivFunOnFinite.symm a)
    have hs : ∀ i, TensorProduct.equivFinsuppOfBasisRight b s i = a i := fun i ↦ by
      rw [show s = _ from rfl, LinearEquiv.apply_symm_apply]
      rfl
    have hrow := ((FDComod.isComatrix_coeff V b).forall_tmul_one_eq_iff
      (T.coaction.coact) (v : Fin n → T)).2
      ((RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 v.2)
    refine ⟨⟨s, (mem_equivariantSections_iff_coord _ _ _ _ b U s).2 fun i ↦
      (bijective_productFunMap hq hU hj hU').1 ?_⟩,
      Subtype.ext (funext fun i ↦ (congrArg (funMap hq hU) (hs i)).trans (ha i))⟩
    simp only [map_sum, map_mul, productFunMap_projMap, productFunMap_actMap,
      productFunMap_groupMap, hs, ha]
    exact hrow i

variable {B' : Type u} [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
  {T' : HopfAlgebra.AffineTorsor k H B'} {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ Y}
  {q' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ P.tot}
  (hq' : BeilinsonDrinfeldGrassmannian.IsBaseChange T'.torsor P j' q') {U' : Y.left.Opens}
  (hU'' : ∀ x, j'.left x ∈ U')

/-- **The rows are compatible with restriction.** -/
theorem sectionRows_res (f : HopfAlgebra.AffineTorsor.Hom φ T T') (hf : f.specMap ≫ q = q')
    (h : U' ≤ U)
    (s : equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U) :
    (sectionRows hq' hU'' b
        (equivariantRes Y.hom P.proj.left P.schemeAct P.schemeAct_proj V h s) : Fin n → T') =
      f.toAlgHom ∘ (sectionRows hq hU b s : Fin n → T) := by
  funext i
  rw [Function.comp_apply, sectionRows_apply, sectionRows_apply]
  show funMap hq' hU'' (TensorProduct.equivFinsuppOfBasisRight b
    ((totalRes Y.hom P.proj.left h).toLinearMap.rTensor V s.1) i) = _
  rw [coords_rTensor]
  simp only [funMap, totalRes, AlgHom.toLinearMap_apply]
  have e : Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom) ≫ q.left = q'.left ≫ 𝟙 P.tot.left :=
    (congrArg (fun f ↦ f.left) hf).trans (Category.comp_id q'.left).symm
  refine Eq.trans (specPullback_overMap (A := T') (Z := P.tot.left) (Z' := P.tot.left)
    (z := P.proj.left ≫ Y.hom) (z' := P.proj.left ≫ Y.hom) _) ?_
  exact specPullback_comp (A := T) (B := T') f.toAlgHom e _

end BunG.Chart

end SatakeTheory.RankOne.ClassicalLanglands
