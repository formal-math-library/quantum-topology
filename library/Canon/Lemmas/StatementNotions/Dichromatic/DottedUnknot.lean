/-
The dichromatic invariant of the product of the circle and the 3-sphere.
-/
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.ReshetikhinTuraev.CutTrace
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.Surgery.UnknotSurgery
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.GlobalDimRibbon
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.QuantumInvariant.Dichromatic

/-!
# The dotted unknot, and the transparent dimension of an identity functor

One dotted unknot presents `S¹ × S³`, and its normalised value for a pivotal functor
`F : C ⥤ D` is `dim Ω_C / dim (FΩ_C)'`.  For the identity functor of a ribbon fusion category over
the complex numbers `dim Ω_C'` is the sum of the squares of the dimensions of the transparent
simple objects.  These squares are positive real numbers and the unit contributes `1`, so the sum
is `1` only for a trivial Müger centre.

## Main results

* `StatementNotions.linkInvariant_dotted_unknot`: the value of the dotted unknot.
* `StatementNotions.IsInvariant.circle_prod_sphere`: the invariant of a manifold diffeomorphic to
  `S¹ × S³`.
* `StatementNotions.hasTrivialMugerCenter_of_transparentDim_id_eq_one`: the transparent dimension
  detects a nontrivial Müger centre.
-/

universe w v v' u u'

noncomputable section

namespace StatementNotions

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev Dichromatic
open scoped Manifold ContDiff

section General

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D}

/-- The coloured invariant of the empty word on one strand is the dimension of the colour. -/
theorem colouredTrace_unknot {I : Type*} (V : I → D) [HasBiproduct V] (hθ : IsTwist θ)
    (col : Component ([] : List (Fin (1 - 1) × Bool)) → I) :
    braidClosureValue.colouredTrace θ V ([] : List (Fin (1 - 1) × Bool)) col =
      ribbonDim θ (V (col (Component.mk _ 0))) := by
  have h : (BraidRep.rep (⨁ V) 1 (Braid.BraidGroup.mk 1
      (FreeGroup.mk ([] : List (Fin (1 - 1) × Bool))))).hom = 𝟙 _ := by
    rw [BraidRep.rep_eq_one_of_le_one (⨁ V) le_rfl]
    rfl
  unfold braidClosureValue.colouredTrace
  rw [h, Category.comp_id]
  have h1 : ribbonTrace θ (𝟙 (𝟙_ D)) = 𝟙 (𝟙_ D) := ribbonDim_unit θ hθ.app_unit
  change ribbonTrace θ ((biproduct.π V _ ≫ biproduct.ι V _) ⊗ₘ 𝟙 (𝟙_ D)) = _
  rw [ribbonTrace_tensorHom hθ, ribbonTrace_π_ι, h1, Category.comp_id]

/-- The dotted unknot of framing `0` is evaluated to `dim Ω_D`, and its normalised value is
`dim Ω_C / dim (FΩ_C)'`. -/
theorem linkInvariant_dotted_unknot [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
    [HasBiproduct (colour F)] (hD : IsPremodular k θ) (hD0 : premodularDim k θ ≠ 0) :
    linkInvariant k θ F ([] : List (Fin (1 - 1) × Bool)) Set.univ =
      kirbyDim k C / transparentDim k θ F := by
  classical
  let _ : Unique (Component ([] : List (Fin (1 - 1) × Bool))) :=
    { default := Component.mk _ 0, uniq := by decide }
  have hval : kirbyEvaluation k θ F ([] : List (Fin (1 - 1) × Bool)) Set.univ =
      premodularDim k θ := by
    rw [kirbyEvaluation, colourEvaluation, (Equiv.funUnique _ _).symm.sum_comp _ |>.symm,
      Fintype.sum_sum_type, hD.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype]
    simp only [colouredTrace_unknot _ hD.2.1, Fintype.prod_unique]
    simp [colour, weight, ribbonScalarDim, sq]
  rw [linkInvariant, hval, Set.compl_univ, Set.ncard_empty, Set.ncard_univ, Nat.card_unique,
    pow_one, Nat.cast_zero, Nat.cast_one, zero_sub, zpow_neg_one]
  field_simp

end General

/-- The empty word on one strand has the unknot of framing `0` as framed closure. -/
theorem isFramedClosure_unknot :
    Braid.IsFramedClosure ([] : List (Fin (1 - 1) × Bool))
      (⟨Knot.SphereTube.greatCircle, fun _ => 0⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (fun _ => Component.mk [] 0) := by
  rw [Surgery.Unknot.greatCircle_eq_unknot_toSphere]
  obtain ⟨f, hf⟩ := Braid.ClosedBraid.isClosedBraid_nil_unknot
  refine ⟨f, Knot.unknot, hf, Knot.Link.IsotopicB.refl _,
    fun c => congrArg _ (Subsingleton.elim _ _), fun c => ?_⟩
  rw [linkingMatrix_nil]
  rfl

variable {k : Type w} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} {F : C ⥤ D} [F.Monoidal]

/-- Where the invariant is defined at all, it takes the value `dim Ω_C / dim (FΩ_C)'` on every
manifold diffeomorphic to `S¹ × S³`. -/
theorem IsInvariant.circle_prod_sphere {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
    {o : Manifold.Orientation (𝓡 4) W} {z : k} (h : IsInvariant k θ F W o z)
    {V : Type} [TopologicalSpace V] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V]
    [IsManifold (𝓡 4) ∞ V] {o' : Manifold.Orientation (𝓡 4) V}
    {p : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
      (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hp : p.Diffeomorphic o') :
    IsInvariant k θ F V o' (kirbyDim k C / transparentDim k θ F) := by
  obtain ⟨hC, hA, hL, hD, hθ, hSC, hSD, h1, h2, h3, -, -, -, -, -, -, -, -, -, i₁, i₂, hb, -⟩ := h
  refine ⟨hC, hA, hL, hD, hθ, hSC, hSD, h1, h2, h3,
    ModelWithCorners.Boundaryless.boundary_eq_empty, 1, [], 1, _, _, Set.univ,
    isFramedClosure_unknot, (Kirby.isDottedPresentation_greatCircle p).of_diffeomorphic hp,
    i₁, i₂, hb, ?_⟩
  obtain ⟨hpre, -⟩ := hD
  have himage : ((fun _ : Fin 1 => Component.mk ([] : List (Fin (1 - 1) × Bool)) 0) '' Set.univ) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun c => ⟨0, trivial, ?_⟩
    obtain ⟨a, rfl⟩ := Component.mk_surjective _ c
    exact congrArg _ (Subsingleton.elim _ _)
  rw [himage, linkInvariant_dotted_unknot hpre h2]

/-- Some closed connected manifold charted over `ℝ⁴` is oriented diffeomorphic to `S¹ × S³`. -/
theorem exists_fourManifold_diffeomorphic_circle_prod_sphere :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : SecondCountableTopology W)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) W) (_ : IsManifold (𝓡 4) ∞ W)
      (_ : CompactSpace W) (_ : ConnectedSpace W) (o : Manifold.Orientation (𝓡 4) W)
      (p : Manifold.Orientation ((𝓡 1).prod (𝓡 3))
        (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      p.Diffeomorphic o := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨p, -⟩ := Kirby.exists_isDottedPresentation_greatCircle
  obtain ⟨W, _, _, hW, ⟨Φ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace ((𝓡 1).prod (𝓡 3))
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4) ∞
    (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) p Φ
  let h := Φ.toHomeomorph
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
    refine Subtype.connectedSpace ?_
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact ⟨W, _, h.t2Space, h.symm.isEmbedding.secondCountableTopology, _, hW, h.compactSpace,
    h.surjective.connectedSpace h.continuous, o, p, Φ, ho⟩

section Transparent

variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E] {ϑ : 𝟭 E ≅ 𝟭 E}

/-- The square of the dimension of a simple object of a ribbon fusion category over the complex
numbers is a positive real number. -/
theorem exists_pos_ribbonScalarDim_sq (hE : IsPremodular ℂ ϑ) (a : SimpleClass E) :
    ∃ r : ℝ, 0 < r ∧ ribbonScalarDim ℂ ϑ a.out ^ 2 = r := by
  have := hE.1
  have : Finite (SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian ℂ E
  have := Fintype.ofFinite (SimpleClass E)
  let ψ : ∀ b : SimpleClass E, b.out ≅ ((b.outᘁ : E)ᘁ : E) := fun b =>
    PivotalCategoryB.isoOfLeftDualPairing (twistedPairing ϑ b.out)
  obtain ⟨P, -, hroot, hnonneg⟩ := exists_monic_aeval_squaredNormOf_out ℂ E ψ a
  rw [hE.2.squaredNormOf_eq ℂ] at hroot
  obtain ⟨r, hr, hd⟩ := hnonneg _ hroot
  refine ⟨r, hr.lt_of_ne' fun h0 => pow_ne_zero 2 (ribbonScalarDim_ne_zero ℂ ϑ a.out) ?_, hd⟩
  rw [hd, h0, Complex.ofReal_zero]

/-- **The transparent dimension detects a nontrivial Müger centre.**  If the transparent part of
the Kirby colour of a ribbon fusion category over the complex numbers has dimension `1`, the
Müger centre is trivial. -/
theorem hasTrivialMugerCenter_of_transparentDim_id_eq_one (hE : IsPremodular ℂ ϑ)
    (h : letI : PivotalCategoryB E := twistPivotal ϑ hE.2.1
      transparentDim ℂ ϑ (𝟭 E) = 1) :
    HasTrivialMugerCenter E := by
  classical
  let : PivotalCategoryB E := twistPivotal ϑ hE.2.1
  have := hE.1
  have := IsFusion.simple_unit ℂ E
  have : Finite (SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian ℂ E
  have := Fintype.ofFinite (SimpleClass E)
  have hsplit : ∀ X : E, Simple X → ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X := fun X _ =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2
  choose r hr hrd using exists_pos_ribbonScalarDim_sq hE
  have hterm : ∀ a : SimpleClass E,
      transparentPart ℂ (imageKirbyColour ℂ (𝟭 E)) a * ribbonScalarDim ℂ ϑ a.out =
        if mugerCenter E a.out then (r a : ℂ) else 0 := fun a => by
    rw [transparentPart, imageKirbyColour, finsum_eq_single _ a fun b hb => by
        rw [Functor.id_obj, SimpleClass.finrank_hom_out ℂ hsplit, if_neg (Ne.symm hb),
          Nat.cast_zero, mul_zero],
      Functor.id_obj, SimpleClass.finrank_hom_out ℂ hsplit, if_pos rfl, Nat.cast_one, mul_one,
      hE.2.scalarDim_twistPivotal ℂ, ite_mul, zero_mul, ← sq, hrd]
  obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := E)
  have hu : mugerCenter E (SimpleClass.unit ℂ E).out := fun Y _ => by
    have := doubleBraiding_naturality_left i.hom Y
    rw [centralize_unit_left Y, Category.comp_id] at this
    exact (cancel_mono (i.hom ▷ Y)).1 (by rw [Category.id_comp, Category.assoc, ← this])
  have hone : r (SimpleClass.unit ℂ E) = 1 := by
    have := hrd (SimpleClass.unit ℂ E)
    rw [ribbonScalarDim_unit_out ℂ ϑ hE.2.1, one_pow] at this
    exact_mod_cast this.symm
  have hsum : ∑ a : SimpleClass E, (if mugerCenter E a.out then r a else 0) = (1 : ℝ) := by
    apply Complex.ofReal_injective
    rw [transparentDim, finsum_congr hterm, finsum_eq_sum_of_fintype] at h
    simpa [Complex.ofReal_sum, apply_ite Complex.ofReal] using h
  refine (hasTrivialMugerCenter_iff_forall_simple ℂ).2 fun X hX hT => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  by_contra hne
  have hneq : SimpleClass.mk X ≠ SimpleClass.unit ℂ E := fun he =>
    hne ⟨e.symm ≪≫ eqToIso (congrArg SimpleClass.out he) ≪≫ i⟩
  have hTX : mugerCenter E (SimpleClass.mk X).out := fun Y hY => by
    have := doubleBraiding_naturality_left e.hom Y
    rw [hT Y hY, Category.comp_id] at this
    exact (cancel_mono (e.hom ▷ Y)).1 (by rw [Category.id_comp, Category.assoc, ← this])
  have hle := Finset.add_le_sum (f := fun a : SimpleClass E => if mugerCenter E a.out then r a else 0)
    (fun a _ => by split_ifs <;> [exact (hr a).le; exact le_rfl])
    (Finset.mem_univ (SimpleClass.mk X)) (Finset.mem_univ (SimpleClass.unit ℂ E)) hneq
  simp only [hu, hTX, if_true, hone, hsum] at hle
  linarith [hr (SimpleClass.mk X)]

end Transparent

end StatementNotions

end
