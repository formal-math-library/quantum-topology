import Canon.Lemmas.SatakeTheory.ArcOrbits.ImmersedOrbits
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FamilyLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeTangents

/-!
# Cohomology along near arcs

The cohomology of crystals on lattices along a family of loops commutes with base change.  If the
family represents the orbit of `t^l` under the arcs with constant term in the opposite Borel
subgroup, the cohomology does not change when the other factor is multiplied by such an arc.

## Main results

* `SatakeTheory.HeckeSlices.nonempty_loopCohomology_comp_pull`: base change.
* `SatakeTheory.HeckeSlices.nonempty_loopCohomology_iso`: invariance.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsStatement.PuncturedDiscData SatakeTheory.Transforms
open PositiveGradedBialgebra (pointHom)
open SatakeTheory.OneLabel (classWindow_eq_iff loopTorsorClass_eq_iff map_classWindow)
open SatakeTheory.PointFibre (centre)
open scoped PowerSeries

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {m : ℕ}

section Products

variable {A A' : CommAlgCat.{u} k} (q : A ⟶ A') (B : CommAlgCat.{u} k)

/-- The map of products of a map of the first factor. -/
def prodMap : prodAlgebra A B ⟶ prodAlgebra A' B :=
  CommAlgCat.ofHom (Algebra.TensorProduct.map q.hom (.id k B))

theorem prodFst_comp_prodMap : prodFst A B ≫ prodMap q B = q ≫ prodFst A' B :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeLeft q.hom (.id k B))

theorem prodSnd_comp_prodMap : prodSnd A B ≫ prodMap q B = prodSnd A' B :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight q.hom (.id k B))

/-- **Base change of products.** -/
theorem isPullback_prodMap : IsPullback (testHom (prodMap q B)) (testHom (prodFst A' B))
    (testHom (prodFst A B)) (testHom q) := by
  have h : testHom (prodMap q B) ≫ testHom (prodFst A B) =
      testHom (prodFst A' B) ≫ testHom q := by
    rw [← testHom_comp, ← testHom_comp, prodFst_comp_prodMap]
  have h' : IsPullback ((testHom (prodMap q B)).left ≫ (testHom (prodSnd A B)).left)
      (testHom (prodFst A' B)).left (testScheme B).hom ((testHom q).left ≫ (testScheme A).hom) := by
    rw [← Over.comp_left, ← testHom_comp, prodSnd_comp_prodMap, Over.w]
    exact (isPullback_prodAlgebra A' B).flip
  exact .of_map (Over.forget _) h
    (.of_right h' (congrArg Over.Hom.left h) (isPullback_prodAlgebra A B).flip)

end Products

theorem mapLoop_comp {A B C : CommAlgCat.{u} k} (f : A ⟶ B) (g : B ⟶ C) (x : LoopGroup k H A) :
    mapLoop (f ≫ g) x = mapLoop g (mapLoop f x) := rfl

variable [Algebra.FinitePresentation k H]

section Automorphisms

variable {Q C : CommAlgCat.{u} k} {V : LoopGroup k H C}

/-- Loops with one class have one class over larger algebras. -/
theorem loopTorsorClass_mapLoop_congr {x y : LoopGroup k H Q}
    (h : loopTorsorClass k H Q x = loopTorsorClass k H Q y) (f : Q ⟶ C) :
    loopTorsorClass k H C (mapLoop f x) = loopTorsorClass k H C (mapLoop f y) :=
  (OneLabel.map_loopTorsorClass f x).symm.trans
    ((congrArg ((torsorGrassmannian (hopfGroup k H)).map f) h).trans
      (OneLabel.map_loopTorsorClass f y))

/-- The products of a family of loops after a map of its parameters that multiplies its classes. -/
theorem loopTorsorClass_mapLoop_mulLoops {b : LoopGroup k H Q}
    {r : prodAlgebra Q C ⟶ prodAlgebra Q C} (h : prodFst Q C ≫ r = prodFst Q C)
    (h' : loopTorsorClass k H _ (mapLoop (prodSnd Q C ≫ r) V) =
      loopTorsorClass k H _ (mulLoops b V)) (g : LoopGroup k H Q) :
    loopTorsorClass k H _ (mapLoop r (mulLoops g V)) =
      loopTorsorClass k H _ (mulLoops (g * b) V) := by
  obtain ⟨a, ha⟩ := loopTorsorClass_eq_iff.1 h'
  refine loopTorsorClass_eq_iff.2 ⟨a, ?_⟩
  have h₁ : mapLoop r (mulLoops g V) =
      mapLoop (prodFst Q C ≫ r) g * mapLoop (prodSnd Q C ≫ r) V := map_mul _ _ _
  have h₂ : mulLoops (g * b) V = mapLoop (prodFst Q C) g * mulLoops b V :=
    (congrArg (· * _) (map_mul _ g b)).trans (mul_assoc _ _ _)
  rw [h₁, h₂, h, mul_assoc, ha]

/-- **A loop that moves a universal family of classes inside itself** acts on its parameters. -/
theorem exists_isIso_prod {b : LoopGroup k H Q}
    (h : ∃ φ : C ⟶ prodAlgebra Q C,
      loopTorsorClass k H _ (mapLoop φ V) = loopTorsorClass k H _ (mulLoops b V))
    (h' : ∃ φ : C ⟶ prodAlgebra Q C,
      loopTorsorClass k H _ (mapLoop φ V) = loopTorsorClass k H _ (mulLoops b⁻¹ V))
    (hV : ∀ φ : C ⟶ prodAlgebra Q C, loopTorsorClass k H _ (mapLoop φ V) =
      loopTorsorClass k H _ (mulLoops 1 V) → φ = prodSnd Q C) :
    ∃ r : prodAlgebra Q C ⟶ prodAlgebra Q C, IsIso r ∧ prodFst Q C ≫ r = prodFst Q C ∧
      ∀ g : LoopGroup k H Q, loopTorsorClass k H _ (mapLoop r (mulLoops g V)) =
        loopTorsorClass k H _ (mulLoops (g * b) V) := by
  let c := CommAlgCat.binaryCofanIsColimit Q C
  have key {b b' : LoopGroup k H Q} (hb : b' * b = 1) {r r' : prodAlgebra Q C ⟶ prodAlgebra Q C}
      (h₁ : prodFst Q C ≫ r = prodFst Q C)
      (h₂ : loopTorsorClass k H _ (mapLoop (prodSnd Q C ≫ r) V) =
        loopTorsorClass k H _ (mulLoops b' V)) (h₁' : prodFst Q C ≫ r' = prodFst Q C)
      (h₂' : loopTorsorClass k H _ (mapLoop (prodSnd Q C ≫ r') V) =
        loopTorsorClass k H _ (mulLoops b V)) : r ≫ r' = 𝟙 _ := by
    refine BinaryCofan.IsColimit.hom_ext c ?_ ?_
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ r') h₁).trans
        (h₁'.trans (Category.comp_id _).symm))
    · refine (hV (prodSnd Q C ≫ r ≫ r') ?_).trans (Category.comp_id _).symm
      rw [← hb, ← loopTorsorClass_mapLoop_mulLoops h₁' h₂' b', ← Category.assoc, mapLoop_comp]
      exact loopTorsorClass_mapLoop_congr h₂ r'
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨r, h₁, rfl⟩ := BinaryCofan.IsColimit.desc' c (prodFst Q C) φ
  obtain ⟨r', h₁', rfl⟩ := BinaryCofan.IsColimit.desc' c (prodFst Q C) φ'
  exact ⟨r, ⟨r', key (mul_inv_cancel b) h₁ hφ h₁' hφ', key (inv_mul_cancel b) h₁' hφ' h₁ hφ⟩, h₁,
    loopTorsorClass_mapLoop_mulLoops h₁ hφ⟩

end Automorphisms

section BaseChange

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} {ρ : MatrixRealisation k H} {M N : ℕ}
  {b : BunPoint X (hopfGroup k H)} {Q Q' : CommAlgCat.{u} k} {f : b.algebra ⟶ Q}
  {f' : b.algebra ⟶ Q'} {q : Q ⟶ Q'}

/-- The restriction to a family of loops depends on their classes alone. -/
theorem loopPull_congr {f f' : b.algebra ⟶ Q} (hf : f = f') {g g' : LoopGroup k H Q}
    (h : OneLabel.HasLevel ρ N g) (h' : OneLabel.HasLevel ρ N g')
    (hg : loopTorsorClass k H Q g = loopTorsorClass k H Q g') : loopPull f h = loopPull f' h' := by
  subst hf
  exact congrArg (fun w => Crystals.pull (schemeMap (prod.lift (testHom f) w)))
    ((classWindow_eq_iff _ _).2 hg)

/-- The restriction to a family of loops over a larger algebra. -/
theorem loopPull_comp_pull (f : b.algebra ⟶ Q) {g : LoopGroup k H Q} (h : OneLabel.HasLevel ρ N g)
    (q : Q ⟶ Q') : loopPull f h ⋙ Crystals.pull (schemeMap (testHom q)) =
      loopPull (f ≫ q) (h.map q.hom) := by
  rw [loopPull, ← Crystals.pull_comp, schemeMap_comp, prod.comp_lift, ← testHom_comp]
  exact congrArg (fun w => Crystals.pull (schemeMap (prod.lift (testHom (f ≫ q)) w)))
    ((map_classWindow _ q).trans ((classWindow_eq_iff _ _).2 (OneLabel.map_loopTorsorClass q g)))

/-- The cohomology along families of loops that agree up to a map of the parameters. -/
theorem nonempty_loopCohomology_comp_pull_iso
    {r : prodAlgebra Q (coordinates k m) ⟶ prodAlgebra Q' (coordinates k m)}
    (sq : IsPullback (testHom r) (testHom (prodFst Q' _)) (testHom (prodFst Q _)) (testHom q))
    (hr : prodFst Q (coordinates k m) ≫ r = q ≫ prodFst Q' (coordinates k m)) (hf : f ≫ q = f')
    {g : LoopGroup k H Q} (hg : OneLabel.HasLevel ρ M g) {g' : LoopGroup k H Q'}
    (hg' : OneLabel.HasLevel ρ M g') {v v' : LoopGroup k H (coordinates k m)}
    (hv : OneLabel.HasLevel ρ N v) (hv' : OneLabel.HasLevel ρ N v')
    (h : loopTorsorClass k H _ (mapLoop r (mulLoops g v)) =
      loopTorsorClass k H _ (mulLoops g' v')) :
    Nonempty (loopCohomology f hg hv ⋙ Crystals.pull (schemeMap (testHom q)) ≅
      loopCohomology f' hg' hv') := by
  obtain ⟨e⟩ := (isProduct_schemeMap (isPullback_prodAlgebra Q _).flip).nonempty_comp_pull_iso
    (isCartesian_schemeMap sq) (spaceCohomologyAdjunction Q m) (spaceCohomologyAdjunction Q' m)
  have h₁ : (f ≫ prodFst Q (coordinates k m)) ≫ r = f' ≫ prodFst Q' (coordinates k m) := by
    rw [Category.assoc, hr, ← hf, Category.assoc]
  have h₂ := (loopPull_comp_pull (f ≫ prodFst Q (coordinates k m)) (hasLevel_mulLoops hg hv)
    r).trans (loopPull_congr h₁ _ (hasLevel_mulLoops hg' hv') h)
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (eqToIso h₂) _⟩

variable (f) in
/-- **Base change** of the cohomology along a family of loops. -/
theorem nonempty_loopCohomology_comp_pull {g : LoopGroup k H Q} (hg : OneLabel.HasLevel ρ M g)
    {v : LoopGroup k H (coordinates k m)} (hv : OneLabel.HasLevel ρ N v) {Q' : CommAlgCat.{u} k}
    (q : Q ⟶ Q') : Nonempty (loopCohomology f hg hv ⋙ Crystals.pull (schemeMap (testHom q)) ≅
      loopCohomology (f ≫ q) (hg.map q.hom) hv) := by
  let C := coordinates k m
  exact nonempty_loopCohomology_comp_pull_iso (isPullback_prodMap q C) (prodFst_comp_prodMap q C)
    rfl hg _ hv hv (congrArg _ ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (congrArg (mapLoop · g) (prodFst_comp_prodMap q C))
        (congrArg (mapLoop · v) (prodSnd_comp_prodMap q C)))))

end BaseChange

section Near

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P P' : BorelTorus k H Λ} [P.radical.IsHopfIdeal k] {l : Λ →+ ℤ} {Q : CommAlgCat.{u} k}
  {v : Points k (H ⧸ P.radical) (MvPolynomial (Fin m) k)⟦X⟧}

/-- The translates of the universal family by an arc belong to one map of the parameters. -/
theorem existsUnique_mapLoop_arcLoop [P'.borel.IsHopfIdeal k]
    (hv : ∀ a, PowerSeries.constantCoeff (pointHom v a) = algebraMap k _ (Coalgebra.counit a))
    (hv' : ∀ (R : CommAlgCat.{u} k) (b : ArcGroup k H R),
      (∀ a ∈ P'.borel, PowerSeries.constantCoeff (pointHom b a) = 0) →
      ∃! f : MvPolynomial (Fin m) k →ₐ[k] R, loopTorsorClass k H R
          (P.arcLoop l (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom f) v)) =
        loopTorsorClass k H R (ArcGroup.toLoopGroup k H R b *
          pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l)))
    {b : ArcGroup k H Q} (hb : pointsMap k H (centre Q) b ∈ (subgroupPoints P'.borel).range) :
    ∃! φ : coordinates k m ⟶ prodAlgebra Q (coordinates k m),
      loopTorsorClass k H _ (mapLoop φ (P.arcLoop (R := coordinates k m) l v)) =
        loopTorsorClass k H _ (mulLoops (ArcGroup.toLoopGroup k H Q b) (P.arcLoop l v)) := by
  let C := coordinates k m
  let w : ArcGroup k H C := subgroupPoints P.radical v
  let c : ArcGroup k H (prodAlgebra Q C) := pointsMap k H (PowerSeries.mapAlgHom
    (prodFst Q C).hom) b * pointsMap k H (PowerSeries.mapAlgHom (prodSnd Q C).hom) w
  have hw : pointsMap k H (centre C) w = 1 :=
    Units.ext (WithConv.ofConv_injective (AlgHom.ext fun a => (hv (Ideal.Quotient.mk _ a)).trans
      (congrArg (algebraMap k C) (counit_mk P.radical a))))
  obtain ⟨p, hp⟩ := hb
  have hc : pointsMap k H (centre (prodAlgebra Q C)) c =
      subgroupPoints P'.borel (pointsMap k _ (prodFst Q C).hom p) := by
    refine (map_mul _ _ _).trans ?_
    have h₁ := congrArg (pointsMap k H (prodSnd Q C).hom) hw
    have h₂ := congrArg (pointsMap k H (prodFst Q C).hom) hp
    rw [map_one] at h₁
    exact (congrArg₂ (· * ·) h₂.symm h₁).trans (mul_one _)
  obtain ⟨f, hf, huniq⟩ := hv' (prodAlgebra Q C) c fun a ha =>
    (congrArg (fun g => pointHom g a) hc).trans (subgroupPoints_vanish _ _ ha)
  have hT : ArcGroup.toLoopGroup k H (prodAlgebra Q C) c * pointsMap k H
      (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k (prodAlgebra Q C))) (P.loopPoint l) =
        mulLoops (ArcGroup.toLoopGroup k H Q b) (P.arcLoop l v) := by
    rw [mulLoops, mapLoop, mapLoop, map_toLoopGroup, BorelTorus.pointsMap_arcLoop, map_mul,
      mul_assoc]
    rfl
  rw [hT] at hf huniq
  refine ⟨CommAlgCat.ofHom f, ?_, fun φ hφ => CommAlgCat.hom_ext (huniq φ.hom ?_)⟩
  · exact (congrArg _ (BorelTorus.pointsMap_arcLoop (CommAlgCat.ofHom f) l v)).trans hf
  · exact (congrArg _ (BorelTorus.pointsMap_arcLoop φ l v)).symm.trans hφ

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} {ρ : MatrixRealisation k H} {M N : ℕ}
  {b : BunPoint X (hopfGroup k H)} (f : b.algebra ⟶ Q) {g : LoopGroup k H Q}
  (hg : OneLabel.HasLevel ρ M g)

/-- **The cohomology along near arcs is invariant** under the arcs with constant term in the
opposite Borel subgroup. -/
theorem nonempty_loopCohomology_iso
    (hv : ∀ a, PowerSeries.constantCoeff (pointHom v a) = algebraMap k _ (Coalgebra.counit a))
    (hv' : ∀ (R : CommAlgCat.{u} k) (b : ArcGroup k H R),
      (∀ a ∈ P'.borel, PowerSeries.constantCoeff (pointHom b a) = 0) →
      ∃! f : MvPolynomial (Fin m) k →ₐ[k] R, loopTorsorClass k H R
          (P.arcLoop l (pointsMap k (H ⧸ P.radical) (PowerSeries.mapAlgHom f) v)) =
        loopTorsorClass k H R (ArcGroup.toLoopGroup k H R b *
          pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint l)))
    (hl : OneLabel.HasLevel ρ N (P.arcLoop (R := coordinates k m) l v)) {b : ArcGroup k H Q}
    (hb : ∀ a ∈ P'.borel, PowerSeries.constantCoeff (pointHom b a) = 0) :
    Nonempty (loopCohomology f (hg.mul_toLoopGroup b) hl ≅ loopCohomology f hg hl) := by
  have : P'.borel.IsHopfIdeal k := P'.isBorel.prop.1.1
  have key {b : ArcGroup k H Q}
      (hb : pointsMap k H (centre Q) b ∈ (subgroupPoints P'.borel).range) :=
    existsUnique_mapLoop_arcLoop hv hv' hb
  have hb' : pointsMap k H (centre Q) b ∈ (subgroupPoints P'.borel).range :=
    exists_subgroupPoints_eq P'.borel hb
  have hinv := key (b := b⁻¹) (by rw [map_inv]; exact inv_mem hb')
  have hone := key (b := 1) (by rw [map_one]; exact one_mem _)
  rw [map_inv] at hinv
  rw [map_one] at hone
  obtain ⟨r, hr, h₁, h₂⟩ := exists_isIso_prod (key hb').exists hinv.exists fun φ hφ =>
    hone.unique hφ (congrArg _ ((one_mul _).symm.trans (congrArg (· * _) (map_one _).symm)))
  let C := coordinates k m
  have hpull {r : prodAlgebra Q C ⟶ prodAlgebra Q C} [IsIso r] (h : prodFst Q C ≫ r = prodFst Q C)
      {g' : LoopGroup k H Q} (hg' : OneLabel.HasLevel ρ M g')
      (hr : loopTorsorClass k H _ (mapLoop r (mulLoops g (P.arcLoop (R := C) l v))) =
        loopTorsorClass k H _ (mulLoops g' (P.arcLoop (R := C) l v))) :
      Nonempty (loopCohomology f hg hl ⋙ Crystals.pull (schemeMap (testHom (𝟙 Q))) ≅
        loopCohomology f hg' hl) := by
    have h' := h.trans (Category.id_comp (prodFst Q C)).symm
    exact nonempty_loopCohomology_comp_pull_iso (.of_horiz_isIso ⟨by
      rw [← testHom_comp, ← testHom_comp, h']⟩) h' (Category.comp_id f) hg hg' hl hl hr
  obtain ⟨i⟩ := hpull h₁ (hg.mul_toLoopGroup b) (h₂ g)
  obtain ⟨j⟩ := hpull (Category.comp_id _) hg rfl
  exact ⟨i.symm ≪≫ j⟩

end Near

end SatakeTheory.HeckeSlices

end
