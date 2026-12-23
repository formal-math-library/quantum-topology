import Canon.Lemmas.ComplementaryLemmas.Spectral.InitialAlgebra
import Canon.Lemmas.FoundationalLemmas.WeakPullback.Isofibration
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepTrivialFibration
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.DegenerateCells
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Initial sections

Sections of an inner fibration over a category with an initial object are initial if they are
coCartesian out of that object and the fibre over it is contractible. Empty tensor products have
contractible fibres.

## Main results

* `InfinityCat.isStronglyInitial_sectionsWith`
* `InfinityCat.IsCoCartesianFibration.isCoCartesianEdge_of_target`
* `Supplements.trivialFibrations_toUnit_fibre`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  InfinityCat Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp IsWeakEquivalence

noncomputable section

namespace InfinityCat

variable {J : Type u} [Category.{0} J] {j₀ : J} {V B : SSet.{u}} {q : V ⟶ B} {b : nerve J ⟶ B}
  {P : (nerve J ⟶ V) → Prop}

/-- **Sections that are coCartesian out of an initial object are initial**, if the fibre over that
object is contractible. -/
theorem isStronglyInitial_sectionsWith [InnerFibration q] (h₀ : IsInitial j₀)
    (hf : trivialFibrations (toUnit (fibre q (b.app _ (nerveEquiv.symm j₀)) : SSet.{u})))
    {A : (sectionsWith q b P : SSet.{u}) _⦋0⦌}
    (hA : ∀ j, IsCoCartesianEdge q
      (((homVertexEquiv _ V).symm A.1).app (op ⦋1⦌) (nerve.edgeMk (h₀.to j)).edge)) :
    IsStronglyInitial A := by
  intro n σ hσ
  let c := σ ≫ (sectionsWith q b P).ι
  let s := MonoidalClosed.uncurry c
  have hs : s ≫ q = fst _ _ ≫ b := uncurry_sections_comp (σ ≫ Subcomplex.homOfLE inf_le_left)
  have hv : lift (𝟙 (nerve J)) (SSet.const (boundaryVertex n 0)) ≫ s =
      (homVertexEquiv _ V).symm A.1 :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry c _).symm.trans
      (congrArg (fun a : (sectionsWith q b P : SSet.{u}) _⦋0⦌ => (homVertexEquiv _ V).symm a.1) hσ)
  -- the base change, and the values at the initial object
  have : InnerFibration (pullback.snd q b) :=
    Straightening.innerFibration_of_isPullback (IsPullback.of_hasPullback q b) inferInstance
  have hb : (atInitial j₀ _ ≫ s) ≫ q = SSet.const (b.app _ (nerveEquiv.symm j₀)) := by
    rw [Category.assoc, hs, lift_fst_assoc]
    exact SSet.const_comp _ _
  have sq : CommSq (Subcomplex.lift _ (range_le_fibre _ _ _ hb)) ∂Δ[n + 1].ι
    (toUnit (fibre q (b.app _ (nerveEquiv.symm j₀)) : SSet.{u})) (toUnit _) := ⟨toUnit_unique _ _⟩
  have := hf ∂Δ[n + 1].ι (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨x, hx'⟩ : ∃ x, ∂Δ[n + 1].ι ≫ x = Subcomplex.lift _ (range_le_fibre _ _ _ hb) :=
    ⟨sq.lift, sq.fac_left⟩
  have hx : (x ≫ (fibre q _).ι) ≫ q = SSet.const (nerveEquiv.symm j₀) ≫ b := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
    exact (SSet.const_comp _ _).symm
  obtain ⟨w, hw, hws⟩ := ComplementaryLemmas.exists_extension_sections (p := pullback.snd q b) h₀
    (pullback.lift s (fst _ _) hs) (pullback.lift_snd _ _ _) (pullback.lift _ _ hx)
    (pullback.lift_snd _ _ _) (pullback.hom_ext (by
      rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        ← Category.assoc _ x,
        hx', Subcomplex.lift_ι]) (by
      rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, lift_fst]
      exact (SSet.comp_const _ _).symm)) fun j => IsCoCartesianEdge.of_isPullback
        (IsPullback.of_hasPullback q b) (by
      refine (congrArg (IsCoCartesianEdge q) ?_).mp (hA j)
      rw [← hv]
      exact (congrArg (fun φ : nerve J ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ V => φ.app (op ⦋1⦌)
        ((nerve.edgeMk (h₀.to j)).edge, (∂Δ[n + 1] : SSet.{u}).σ 0 (boundaryVertex n 0)))
          (pullback.lift_fst s (fst _ _) hs)).symm)
  obtain ⟨τ, hτ⟩ := exists_hom_sectionsWith (π := q) (m := b) (P := P) (w ≫ pullback.fst q b)
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, hw]) fun t => by
      let t' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨t, by simp [boundary_obj_eq_univ]⟩
      refine (congrArg P ?_).mp (sectionsWith_vertex (σ.app _ t')).2
      refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry c t').trans ?_
      have e : s = nerve J ◁ ∂Δ[n + 1].ι ≫ w ≫ pullback.fst q b := by
        rw [reassoc_of% hws, pullback.lift_fst]
      change lift (𝟙 (nerve J)) (SSet.const t') ≫ s = _
      rw [e, lift_whiskerLeft_assoc, SSet.const_comp]
      rfl
  refine ⟨τ, (cancel_mono (sectionsWith q b P).ι).1 (MonoidalClosed.uncurry_injective ?_)⟩
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hτ, reassoc_of% hws, pullback.lift_fst]

/-- An edge is coCartesian if the fibre over its target is contractible. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_of_target {D : Type u} [Category.{0} D]
    {X : SSet.{u}} {q : X ⟶ nerve D} (hq : IsCoCartesianFibration q) (e : X _⦋1⦌)
    (h : trivialFibrations (toUnit (fibre q (q.app _ (X.δ 0 e)) : SSet.{u}))) :
    IsCoCartesianEdge q e := by
  have := hq.1
  obtain ⟨e', h₁, he, hc⟩ := hq.2 (X.δ 1 e) (q.app _ e) (δ_naturality_apply q 1 e).symm
  obtain ⟨t, h₂', h₁', ht⟩ := hc.exists_two_simplex e h₁.symm ((nerve D).σ 1 (q.app _ e))
    ((δ_comp_σ_succ_apply (S := nerve D) 1 _).trans he.symm)
    (δ_comp_σ_self_apply (S := nerve D) 1 _)
  have h₀ : q.app _ (X.δ 0 t) = (nerve D).σ 0 (q.app _ (X.δ 0 e)) := by
    rw [δ_naturality_apply, ht, δ_naturality_apply]
    exact δ_comp_σ_of_le_apply (S := nerve D) (i := 0) (j := 0) (Fin.zero_le _) _
  let ε : (fibre q (q.app _ (X.δ 0 e)) : SSet.{u}) _⦋1⦌ :=
    ⟨X.δ 0 t, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, h₀.symm⟩⟩
  have := kanComplex_of_trivialFibrations_toUnit h
  have : Quasicategory X := quasicategory_of_innerFibration q
  have hi := (isInvertibleEdge_iff_edge _).1
    ((isInvertibleEdge_of_kanComplex (Edge.mk' ε)).map (fibre q _).ι)
  rw [← h₁']
  exact IsCoCartesianEdge.comp_triangle hq.1 t (h₂' ▸ hc)
    (isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _) hi)

end InfinityCat

namespace Supplements

variable {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n} {I : Fin n → SimplexCategory}

/-- An empty tensor product has one value. -/
theorem trivialFibrations_toUnit_fibre (hp : IsDeltaMonoidal n p) (hI : IsEmpty (DeltaN.Cell I)) :
    trivialFibrations (toUnit (fibre p (NDelta.pt I) : SSet.{u})) := by
  obtain ⟨F, -, hF⟩ := hp.segal I
  have h : IsEquivalence (toUnit (fibre p (NDelta.pt I) : SSet.{u})) := by
    have := hF.2.1
    exact hF.comp (isEquivalence_of_trivialFibration (toUnit _) fun n => ⟨fun {f _} _ =>
      ⟨⟨⟨Pi.lift fun j => (hI.false j).elim, Pi.hom_ext _ _ fun j => (hI.false j).elim,
        toUnit_unique _ _⟩⟩⟩⟩)
  have := hF.1
  exact rlp_monomorphisms_of_isIsofibration (ComplementaryLemmas.WeakPullback.isIsofibration_toUnit _) h

end Supplements

end
