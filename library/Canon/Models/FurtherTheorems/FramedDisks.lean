import Canon.ChainFactorization.CollarAlgebra
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.FactorizationHomology.CubeDeformation.Hom
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CoCartesianSectionsHomotopy
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.FullyFaithfulPostcomp
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Restrictions
import Canon.Models.FurtherTheory.SetHomology.Existence

/-!
# Little cubes and framed disks

Up to homotopy the rectilinear embeddings of unions of cubes are all their framed embeddings.  So
restriction from the disjoint unions of framed disks, with all framed embeddings, to the unions of
cubes with rectilinear embeddings is an equivalence of the algebras in every symmetric monoidal
∞-category, and factorization homology is left adjoint to restriction to framed disks.

## Main definitions and results

* `FurtherTheorems.FramedDisks.diskFamilies n`: the disjoint unions of framed disks.
* `FurtherTheorems.FramedDisks.isEquivalence_of_isRestrictionAlong_cubesToDisks`: the algebras agree.
* `FurtherTheorems.FramedDisks.isFactorizationHomology_iff_disks`: factorization homology of the algebras
  over framed disks.

See more: Ayala, Francis and Tanaka, *Factorization homology of stratified spaces*,
Proposition 2.12.
-/

universe u v

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open SimplicialCategory CoherentNerve InfinityCat FactorizationHomology ChainFactorization
open FurtherTheory.AnimatedEquivalence FurtherTheory.SetHomology FieldTheoryResults.DefectTriple

noncomputable section

namespace FurtherTheorems.FramedDisks

section Nerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] [∀ X Y : C, KanComplex (sHom X Y)] [∀ X Y : D, KanComplex (sHom X Y)]

/-- A simplicial functor that acts on mapping objects by weak equivalences is fully faithful on
coherent nerves. -/
theorem isFullyFaithful_mapOfEnriched (F : EnrichedFunctor SSet.{v} C D)
    (hF : ∀ X Y, HigherCat.IsWeakEquivalence (F.map X Y)) :
    InfinityCat.IsFullyFaithful (mapOfEnriched F) := by
  have : Quasicategory (SimplicialNerve C) := inferInstance
  have : Quasicategory (SimplicialNerve D) := inferInstance
  have hp : ∀ {a b : (SimplicialNerve C) _⦋0⦌} {a' b' : (SimplicialNerve D) _⦋0⦌}
      (ha : (mapOfEnriched F).app _ a = a') (hb : (mapOfEnriched F).app _ b = b'),
      HigherCat.IsWeakEquivalence (push (mapOfEnriched F) ha hb) →
        HigherCat.IsWeakEquivalence (mapSpaceMap (mapOfEnriched F) a b) := by
    rintro a b _ _ rfl rfl h
    rwa [show push (mapOfEnriched F) rfl rfl = mapSpaceMap (mapOfEnriched F) a b from
      MapSpace.hom_ext_family (by
        rw [← Category.id_comp (push _ rfl rfl), family_push, MapSpace.family_id]
        exact (whiskerRight_mapSpaceMap_comp_eval _ _ _).symm)] at h
  refine isFullyFaithful_iff.2 fun a b => ?_
  have := underObjects.kanComplex_mapSpace (C := SimplicialNerve C) a b
  have := underObjects.kanComplex_mapSpace (C := SimplicialNerve D)
    ((mapOfEnriched F).app _ a) ((mapOfEnriched F).app _ b)
  refine isHomotopyEquivalence_of_isWeakEquivalence ?_
  obtain ⟨X, rfl⟩ := exists_eq_vertexOf a
  obtain ⟨Y, rfl⟩ := exists_eq_vertexOf b
  refine hp (mapOfEnriched_vertexOf F X) (mapOfEnriched_vertexOf F Y)
    ((isWeakEquivalence_mappingUnit X Y).of_comp_left ?_)
  rw [mappingUnit_push]
  exact ((Ulift.isWeakEquivalence_iff_higherCat _).1 ((Ulift.isWeakEquivalence_map_iff _).2
    ((Ulift.isWeakEquivalence_iff_higherCat _).2 (hF X Y)))).comp
      (isWeakEquivalence_mappingUnit (F.obj X) (F.obj Y))

end Nerve

section Restriction

variable {C V : SSet.{u}} {p : C ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- Every vertex of a cylinder lies at one of its two ends. -/
theorem exists_end_eq {K : SSet.{u}} (y : (K ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ x : K _⦋0⦌, (ι₀ : K ⟶ K ⊗ Δ[1]).app _ x = y ∨ (ι₁ : K ⟶ K ⊗ Δ[1]).app _ x = y := by
  obtain ⟨x, t⟩ := y
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  fin_cases i
  · exact ⟨x, Or.inl (ι₀_app_zero x)⟩
  · exact ⟨x, Or.inr (ι₁_app_zero x)⟩

/-- A natural equivalence over pointed finite sets between two functors from `C` to itself acts on
the symmetric monoidal functors out of `C`: restriction along the one is naturally equivalent to
restriction along the other. -/
theorem areNaturallyEquivalent_of_isRestrictionAlong [InnerFibration q] {a b : C ⟶ C}
    {Φ : C ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ Φ = a) (h₁ : ι₁ ≫ Φ = b) (hp : Φ ≫ p = fst C Δ[1] ≫ p)
    (hΦ : IsInvertibleTransformation Φ)
    {ra rb : (FunTensor p q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u})}
    (hra : ra ≫ (FunTensor p q).ι = (FunTensor p q).ι ≫ (MonoidalClosed.pre a).app V)
    (hrb : rb ≫ (FunTensor p q).ι = (FunTensor p q).ι ≫ (MonoidalClosed.pre b).app V) :
    AreNaturallyEquivalent ra rb := by
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = (FunTensor p q).ι ▷ Δ[1] ≫ homotopyPrecomp Φ V := ⟨_, rfl⟩
  have hend {r : (FunTensor p q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u})} {c : C ⟶ C}
      (hr : r ≫ (FunTensor p q).ι = (FunTensor p q).ι ≫ (MonoidalClosed.pre c).app V)
      (v : (Δ[1] : SSet.{u}) _⦋0⦌) (hc : lift (𝟙 C) (SSet.const v) ≫ Φ = c) :
      lift (𝟙 _) (SSet.const v) ≫ Ω = r ≫ (FunTensor p q).ι := by
    rw [hr, ← ι_homotopyPrecomp Φ hc V, hΩ]
    rfl
  have e₀ : ι₀ ≫ Ω = ra ≫ (FunTensor p q).ι := hend hra _ h₀
  have e₁ : ι₁ ≫ Ω = rb ≫ (FunTensor p q).ι := hend hrb _ h₁
  have hq : (FunTensor p q).ι ≫ (ihom C).map q = SSet.const (homVertexEquiv C NFin.{u} p) :=
    (congrArg (Subcomplex.homOfLE (inf_le_left : FunTensor p q ≤ fibre _ _) ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)
  have hΩq : Ω ≫ (ihom C).map q = SSet.const (homVertexEquiv C NFin.{u} p) := by
    have h : (SSet.const (homVertexEquiv C NFin.{u} p) : (FunTensor p q : SSet.{u}) ⟶ _) =
      MonoidalClosed.curry (fst C _ ≫ p) := rfl
    rw [hΩ, Category.assoc, homotopyPrecomp_natural, ← comp_whiskerRight_assoc, hq, h,
      curry_homotopyPrecomp Φ (by rw [whiskerRight_fst_assoc, hp, whiskerRight_fst_assoc]), ← h,
      comp_const]
  have hle : Subcomplex.range Ω ≤ FunTensor p q := by
    refine le_inf (range_le_fibre _ _ _ hΩq) (range_le_fullSubcomplex Ω fun y => ?_)
    obtain ⟨x, rfl | rfl⟩ := exists_end_eq y
    · rw [← NatTrans.comp_app_apply, e₀]
      exact (vertex_mem_fullSubcomplex_iff _).1 (ra.app _ x).2.2
    · rw [← NatTrans.comp_app_apply, e₁]
      exact (vertex_mem_fullSubcomplex_iff _).1 (rb.app _ x).2.2
  refine ⟨Subcomplex.lift Ω hle, ?_, ?_, fun x => ?_⟩
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, e₀]
  · rw [← cancel_mono (FunTensor p q).ι, Category.assoc, Subcomplex.lift_ι, e₁]
  · have hx : (homVertexEquiv C V).symm x.1 ≫ q = p :=
      ((vertex_mem_fullSubcomplex_iff _).1 x.2.2).1
    have hr {r : (FunTensor p q : SSet.{u}) ⟶ (FunTensor p q : SSet.{u})} {c : C ⟶ C}
        (hr : r ≫ (FunTensor p q).ι = (FunTensor p q).ι ≫ (MonoidalClosed.pre c).app V) :
        (homVertexEquiv C V).symm (r.app _ x).1 = c ≫ (homVertexEquiv C V).symm x.1 := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) x
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h
      exact (congrArg _ h).trans (homVertexEquiv_symm_pre_app _ _)
    have ha : a ≫ p = p := by rw [← h₀, Category.assoc, hp, ι₀_fst_assoc]
    obtain ⟨e, he, hi⟩ := exists_edge_funTensor_of_transformation (x := ra.app _ x)
      (y := rb.app _ x) (H := Φ ≫ (homVertexEquiv C V).symm x.1)
      (by rw [← Category.assoc, h₀, hr hra]) (by rw [← Category.assoc, h₁, hr hrb])
      (by rw [Category.assoc, hx, hp, hr hra, Category.assoc, hx, ha])
      fun k => isInvertibleEdge_of_edge_eq (f := (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ))).map ((homVertexEquiv C V).symm x.1))
          ((SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ Φ)
            ((homVertexEquiv C V).symm x.1)).symm.trans (congrArg SSet.yonedaEquiv
              (Category.assoc _ _ _))) ((hΦ k).map _)
    refine isInvertibleEdge_of_edge_eq (f := e) (Subtype.ext (he.trans ?_)) hi
    have h : lift (SSet.const x.1) (𝟙 Δ[1]) ≫ homotopyPrecomp Φ V =
        (lift (SSet.const x) (𝟙 Δ[1]) ≫ Subcomplex.lift Ω hle) ≫ (FunTensor p q).ι := by
      rw [Category.assoc, Subcomplex.lift_ι, hΩ]
      rfl
    rw [← component_homotopyPrecomp, h]
    exact SSet.yonedaEquiv_comp _ (FunTensor p q).ι

end Restriction

section Adjunction

attribute [local instance] TwoCells.homCategoryQCat

/-- A functor out of the target of an equivalence is a left adjoint exactly when its composite with
the equivalence is one. -/
theorem nonempty_adjunction_equivalence_comp_iff {A A' T : SSet.QCat.{u}} {R : A ⟶ A'}
    (hR : IsEquivalence R.hom) (G : A' ⟶ T) (r : T ⟶ A) :
    Nonempty (InfinityCat.Adjunction (R ≫ G) r) ↔
      Nonempty (InfinityCat.Adjunction G (r ≫ R)) := by
  obtain ⟨Ψ, ⟨a⟩, ⟨b⟩, ⟨η⟩, ⟨ε⟩⟩ := exists_adjoints_of_isEquivalence hR
  refine (Adjunction.nonempty_iff_bicategory (R ≫ G) r).trans (Iff.trans
    ⟨fun ⟨c⟩ => (b.comp c).nonempty_of_isoLeft ?_, fun ⟨c⟩ => (a.comp c).nonempty_of_isoRight ?_⟩
    (Adjunction.nonempty_iff_bicategory G (r ≫ R)).symm)
  · exact (Bicategory.associator Ψ R G).symm ≪≫ Bicategory.whiskerRightIso ε G ≪≫
      Bicategory.leftUnitor G
  · exact Bicategory.associator r R Ψ ≪≫ Bicategory.whiskerLeftIso r η.symm ≪≫
      Bicategory.rightUnitor r

end Adjunction

section Disks

variable {n : ℕ} {V : SSet.{1}} {q : V ⟶ NFin.{1}}

/-- A part of a simplicial set lies in the full part on its vertices. -/
theorem le_fullSubcomplex_vertices {X : SSet.{1}} (A : X.Subcomplex) :
    A ≤ InfinityCat.fullSubcomplex X {v | v ∈ A.obj (op ⦋0⦌)} :=
  fun _ _ hx v => A.map v.op hx

/-- The disjoint unions of framed disks with all their framed embeddings.  An open cube is a framed
disk, so this is the full part of the framed manifolds on the unions of cubes. -/
abbrev diskFamilies (n : ℕ) : (FrOp.{1} n).Subcomplex :=
  InfinityCat.fullSubcomplex (FrOp.{1} n) {v | v ∈ (cubeFamilies.{1} n).obj (op ⦋0⦌)}

/-- The map of the framed disks to the nerve of pointed finite sets. -/
abbrev diskFamilies.proj (n : ℕ) : (diskFamilies n : SSet.{1}) ⟶ NFin.{1} :=
  (diskFamilies n).ι ≫ FrOp.proj.{1} n

/-- The unions of cubes with rectilinear embeddings as framed disks. -/
abbrev cubesToDisks (n : ℕ) : (cubeFamilies.{1} n : SSet.{1}) ⟶ (diskFamilies n : SSet.{1}) :=
  Subcomplex.homOfLE (le_fullSubcomplex_vertices _)

/-- The framed manifolds form a quasicategory. -/
theorem quasicategory_frOp (n : ℕ) : Quasicategory (FrOp.{1} n) := by
  have : ∀ a b : FrFam.{1} n, KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  exact inferInstanceAs (Quasicategory (SimplicialNerve (FrFam.{1} n)))

/-- The inclusion of the rectilinear morphisms between two unions of cubes in all framed morphisms is
a homotopy equivalence. -/
theorem isHomotopyEquiv_homMap (a b : RectFam.{1} n) : (RectFam.homMap a b).hom.IsHomotopyEquiv := by
  obtain ⟨g, H, hg, hH⟩ := RectFam.exists_deformation a b
  let i : C(a ⟶ b, a.1 ⟶ b.1) := ⟨fun f => f.1, continuous_subtype_val⟩
  let r : C(a.1 ⟶ b.1, a ⟶ b) := ⟨fun f => ⟨g f, hg f⟩, g.continuous.subtype_mk _⟩
  let L : ContinuousMap.Homotopy (ContinuousMap.id (a ⟶ b)) (r.comp i) :=
    { toFun := fun q => ⟨H (q.1, q.2.1), hH q.1 q.2.1 q.2.2⟩
      continuous_toFun := Continuous.subtype_mk (H.continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun f => Subtype.ext (H.apply_zero f.1)
      map_one_left := fun f => Subtype.ext (H.apply_one f.1) }
  exact ⟨r, ⟨L.symm⟩, ⟨H.symm⟩⟩

/-- Unions of cubes with rectilinear embeddings are equivalent to framed disks with all framed
embeddings: the rectilinear embeddings are all framed embeddings up to homotopy. -/
theorem isEquivalence_cubesToDisks (n : ℕ) : IsEquivalence (cubesToDisks n) := by
  have := quasicategory_frOp n
  have := quasicategory_cubeFamilies.{1} n
  have : ∀ a b : FrFam.{1} n, KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : ∀ a b : RectFam.{1} n, KanComplex (sHom a b) := fun a b =>
    inferInstanceAs (KanComplex (TopCat.toSSet.obj (TopCat.of (a ⟶ b))))
  have : Quasicategory (SimplicialNerve (RectFam.{1} n)) := inferInstance
  have h₁ : InfinityCat.IsFullyFaithful (RectFam.nerveMap.{1} (n := n)) :=
    isFullyFaithful_mapOfEnriched RectFam.functor fun a b =>
      CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_isHomotopyEquiv _
        (isHomotopyEquiv_homMap a b)
  have h₂ := isFullyFaithful_comp_of_quasicategory
    (isEquivalence_of_isIso (RectFam.nerveIso.{1} (n := n)).inv).isFullyFaithful_mapSpace h₁
  have h₃ : (RectFam.nerveIso.{1} (n := n)).inv ≫ RectFam.nerveMap =
      cubesToDisks n ≫ (diskFamilies n).ι := by
    rw [Iso.inv_comp_eq]
    rfl
  refine isEquivalence_of_isFullyFaithful (isFullyFaithful_of_comp_fullInclusion
    (isFullInclusion_infinityCat_fullSubcomplex _) (h₃ ▸ h₂).toQuasicategory) fun d => ?_
  exact ⟨⟨d.1, (vertex_mem_fullSubcomplex_iff _).1 d.2⟩, Edge.id d, isInvertibleEdge_id d⟩

/-- The disjoint union of cubes is that of framed disks. -/
theorem isSymMonFunctor_cubesToDisks (n : ℕ) :
    IsSymMonFunctor (cubeFamilies.proj.{1} n) (diskFamilies.proj n) (cubesToDisks n) :=
  ⟨rfl, fun e he => isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ (isSymMonFunctor_ι.2 e he)⟩

/-- Every map of pointed sets lifts to a disjoint union of framed disks, which is also one of framed
manifolds. -/
theorem exists_isCoCartesianEdge_diskFamilies (n : ℕ) (x : (diskFamilies n : SSet.{1}) _⦋0⦌)
    (f : NFin.{1} _⦋1⦌) (hf : NFin.δ 1 f = (diskFamilies.proj n).app _ x) :
    ∃ e : (diskFamilies n : SSet.{1}) _⦋1⦌, (diskFamilies n : SSet.{1}).δ 1 e = x ∧
      (diskFamilies.proj n).app _ e = f ∧ IsCoCartesianEdge (diskFamilies.proj n) e ∧
        IsCoCartesianEdge (FrOp.proj.{1} n) ((diskFamilies n).ι.app _ e) := by
  obtain ⟨u, hu, hu', hc⟩ := (isCoCartesianFibration_cubeFamilies.{1} n).2
    ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩ f hf
  exact ⟨(cubesToDisks n).app _ u, Subtype.ext (congrArg Subtype.val hu :), hu',
    (isSymMonFunctor_cubesToDisks n).2 u hc, isSymMonFunctor_ι.2 u hc⟩

/-- The framed disks have disjoint unions. -/
theorem isCoCartesianFibration_diskFamilies (n : ℕ) :
    IsCoCartesianFibration (diskFamilies.proj n) := by
  have := quasicategory_frOp n
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _, fun x f hf => ?_⟩
  obtain ⟨e, h₁, h₂, h₃, -⟩ := exists_isCoCartesianEdge_diskFamilies n x f hf
  exact ⟨e, h₁, h₂, h₃⟩

/-- The framed disks are a symmetric monoidal part of the framed manifolds. -/
theorem isSymMonFunctor_diskFamilies (n : ℕ) :
    IsSymMonFunctor (diskFamilies.proj n) (FrOp.proj.{1} n) (diskFamilies n).ι := by
  have := quasicategory_frOp n
  exact ⟨rfl, fun e he => isCoCartesianEdge_map_of_exists_lift
    (isCoCartesianFibration_diskFamilies n).1
    (innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _) _
    (exists_isCoCartesianEdge_diskFamilies n) he⟩

/-- **Algebras over framed disks are algebras over little cubes**: restriction from the framed disks
with all framed embeddings to the cubes with rectilinear embeddings is an equivalence. -/
theorem isEquivalence_of_isRestrictionAlong_cubesToDisks [IsSymmetricMonoidal q]
    {R : (FunTensor (diskFamilies.proj n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    (hR : IsRestrictionAlong (cubeFamilies.proj n) (diskFamilies.proj n) q (cubesToDisks n) R) :
    IsEquivalence R := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
  have hp := isCoCartesianFibration_cubeFamilies.{1} n
  have hp' := isCoCartesianFibration_diskFamilies n
  obtain ⟨-, -, g, hg, hgc, hη, hε⟩ := CatTransfer.exists_inverse_preserving hp hp'
    ((isEquivalence_cubesToDisks n).isEquivalenceOver hp hp' rfl)
  obtain ⟨S, hS⟩ := exists_isRestrictionAlong ⟨hg, hgc⟩ q
  obtain ⟨H, H₀, H₁, Hp, hH⟩ := hη.exists_invertibleTransformation
  obtain ⟨K, K₀, K₁, Kp, hK⟩ := hε.exists_invertibleTransformation
  have h : InnerFibration (diskFamilies.proj n) := hp'.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  rw [IsRestrictionAlong] at hR hS
  refine ⟨inferInstance, inferInstance, S, ?_, ?_⟩
  · refine (areNaturallyEquivalent_of_isRestrictionAlong (q := q) K₀ K₁ ?_ hK ?_ ?_).symm
    · rw [Kp, Category.assoc]
      exact congrArg (fst _ _ ≫ ·) hg
    · rw [Category.assoc, hS, reassoc_of% hR, MonoidalClosed.pre_map, NatTrans.comp_app]
    · rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
  · refine (areNaturallyEquivalent_of_isRestrictionAlong (q := q) H₀ H₁ ?_ hH ?_ ?_).symm
    · rw [Hp, Category.id_comp]
    · rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp, Category.comp_id]
    · rw [Category.assoc, hR, reassoc_of% hS, MonoidalClosed.pre_map, NatTrans.comp_app]

/-- **Factorization homology is left adjoint to restriction to the framed disks** with all their
framed embeddings.  Here `R`, restriction from disks to cubes, is the equivalence of the algebras
over framed disks with those over little cubes. -/
theorem isFactorizationHomology_iff_disks [IsSymmetricMonoidal q]
    {R : (FunTensor (diskFamilies.proj n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    (hR : IsRestrictionAlong (cubeFamilies.proj n) (diskFamilies.proj n) q (cubesToDisks n) R)
    (G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})) :
    FurtherTheory.SetHomology.IsFactorizationHomology q G ↔
      ∃ (res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
          (FunTensor (diskFamilies.proj n) q : SSet.{1}))
        (hC : Quasicategory (FunTensor (diskFamilies.proj n) q : SSet.{1}))
        (hD : Quasicategory (FunTensor (FrOp.proj.{1} n) q : SSet.{1})),
        IsRestrictionAlong (diskFamilies.proj n) (FrOp.proj n) q (diskFamilies n).ι res ∧
          Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk (R ≫ G))
            (ObjectProperty.homMk res)) := by
  have eR := isEquivalence_of_isRestrictionAlong_cubesToDisks hR
  have key (hD : Quasicategory (FunTensor (FrOp.proj.{1} n) q : SSet.{1}))
      (res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
        (FunTensor (diskFamilies.proj n) q : SSet.{1})) :=
    nonempty_adjunction_equivalence_comp_iff (A := ⟨_, eR.1⟩) (A' := ⟨_, eR.2.1⟩) (T := ⟨_, hD⟩)
      (R := ObjectProperty.homMk R) eR (ObjectProperty.homMk G) (ObjectProperty.homMk res)
  have hcomp {res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (diskFamilies.proj n) q : SSet.{1})}
      (h : IsRestrictionAlong (diskFamilies.proj n) (FrOp.proj n) q (diskFamilies n).ι res) :
      IsRestrictionAlong (cubeFamilies.proj n) (FrOp.proj n) q (cubeFamilies n).ι (res ≫ R) := by
    rw [← Subcomplex.homOfLE_ι (le_fullSubcomplex_vertices (cubeFamilies.{1} n))]
    rw [IsRestrictionAlong] at hR h ⊢
    rw [Category.assoc, hR, reassoc_of% h, MonoidalClosed.pre_map, NatTrans.comp_app]
  constructor
  · rintro ⟨res', hC', hD, hres', adj⟩
    obtain ⟨res, hres⟩ := exists_isRestrictionAlong (isSymMonFunctor_diskFamilies n) q
    obtain rfl : res' = res ≫ R := by
      rw [← cancel_mono (FunTensor (cubeFamilies.proj.{1} n) q).ι]
      exact Eq.trans hres' (Eq.symm (hcomp hres))
    exact ⟨res, eR.1, hD, hres, (key hD res).2 adj⟩
  · rintro ⟨res, hC, hD, hres, adj⟩
    exact ⟨res ≫ R, eR.2.1, hD, hcomp hres, (key hD res).1 adj⟩

end Disks

end FurtherTheorems.FramedDisks

end
