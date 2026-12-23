import Canon.Lemmas.MainEquivalence.CompactValues.FlatValues
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatBaseChange
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.UnitValues
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.CompositeExtension
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.OrdinaryModules

/-!
# Values at a point with a flat neighbour

Let `s` and `r` be points of a stack over a field `B` and an algebra `Q` that agree over an algebra
`C` that is flat over `Q`.  Let `H` be an exact functor on sheaves.  If the maps from the value at
the structure sheaf to that at the direct image of `Q` are the homology of `Q`, as modules over its
functions, then `H` is bijective on the maps from the structure sheaf to the direct image of `B`.

## Main results

* `SatakeTheory.MainEquivalence.homBijectiveFrom_of_neighbour`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat Pretriangulated

noncomputable section

/-- A base change of a finite module is finite. -/
theorem LinearMap.IsSemilinearBaseChange.module_finite {R S M N : Type*} [CommRing R] [CommRing S]
    {φ : R →+* S} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {g : M →ₛₗ[φ] N}
    (hg : g.IsSemilinearBaseChange) [Module.Finite R M] : Module.Finite S N := by
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := M)
  classical
  refine ⟨⟨T.image g, eq_top_iff.2 fun x _ => ?_⟩⟩
  obtain ⟨n, s, m, rfl⟩ := hg.exists_sum_smul_eq x
  have h : Submodule.span R T ≤ (Submodule.span S (T.image g : Set N)).comap g :=
    Submodule.span_le.2 fun t ht => Submodule.subset_span (Finset.mem_image_of_mem _ ht)
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (h (hT ▸ Submodule.mem_top))

/-- Maps from an object to an image are maps from its value. -/
theorem CategoryTheory.Adjunction.exists_forall_bijective_comp_map {A B : Type*} [Category* A]
    [Category* B] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {X : A} {I : B} (i : L.obj X ≅ I) :
    ∃ u : X ⟶ R.obj I, ∀ V, Function.Bijective fun v : I ⟶ V => u ≫ R.map v := by
  refine ⟨adj.homEquiv _ _ i.hom, fun V => ?_⟩
  have h : (fun v : I ⟶ V => adj.homEquiv _ _ i.hom ≫ R.map v) =
      adj.homEquiv _ _ ∘ i.symm.homFromEquiv := funext fun v =>
    (adj.homEquiv_naturality_right _ _).symm
  rw [h]
  exact (adj.homEquiv _ _).bijective.comp (Equiv.bijective _)

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat _root_.MainEquivalence
open Triangulated.CompactThick (factorsFiniteSums)

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k : Type u} [Field k] [CharZero k] {Q C B : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {φ : Q.1 ⟶ C.1} {χ : B.1 ⟶ C.1}

/-- Maps from the algebra to the shifts of a restriction. -/
theorem exists_addEquiv_restrict {ρ : StableHomotopy (isStableCategory_moduleCategory C) ⥤
      StableHomotopy (isStableCategory_moduleCategory B)} (adj : extendScalars χ ⊣ ρ) (n : ℤ) :
    ∃ ε : ((freeModule C)⟦-n⟧ ⟶ freeModule C) ≃+ (freeModule B ⟶ (ρ.obj (freeModule C))⟦n⟧),
      ∀ x (c : freeModule C ⟶ freeModule C), ε (x ≫ c) = ε x ≫ (ρ.map c)⟦n⟧' := by
  obtain ⟨q⟩ := nonempty_extendScalars_shift_iso χ (-n)
  let i : ((freeModule C)⟦-n⟧ ⟶ freeModule C) ≃+ ((extendScalars χ).obj ((freeModule B)⟦-n⟧) ⟶
      freeModule C) := .mk' q.symm.homFromEquiv fun x y => Preadditive.comp_add _ _ _ q.hom x y
  refine ⟨i.trans ((adj.homAddEquiv _ _).trans (shiftHomEquiv n _ _)), fun x c => ?_⟩
  change shiftHomEquiv n _ _ (adj.homEquiv _ _ (q.hom ≫ x ≫ c)) =
    shiftHomEquiv n _ _ (adj.homEquiv _ _ (q.hom ≫ x)) ≫ _
  rw [← shiftHomEquiv_comp, ← adj.homEquiv_naturality_right, Category.assoc]

/-- The maps from shifts of a flat algebra are finitely generated. -/
theorem finite_hom_shift_freeModule (hφ : IsFlatMap φ) (n : ℤ)
    [Module.Finite (zeroHomology Q.1) ((freeModule Q)⟦n⟧ ⟶ freeModule Q)] :
    Module.Finite (zeroHomology C.1) ((freeModule C)⟦n⟧ ⟶ freeModule C) := by
  have := (isSemilinearBaseChange_extendScalarsHom (Y := freeModule Q) hφ n).module_finite
  obtain ⟨p⟩ := nonempty_extendScalars_shift_iso φ n
  obtain ⟨j⟩ := nonempty_extendScalars_freeModule_iso φ
  exact Module.Finite.equiv (Linear.homCongr (zeroHomology C.1) p j)

variable {Y : Prestack k} {r s : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hr : (dgPoints.algebra Y).app _ r = algebraVertex Q}
  {hs : (dgPoints.algebra Y).app _ s = algebraVertex B} {G G'} (adj : pointValueFunctor hr ⊣ G)
  (adj' : pointValueFunctor hs ⊣ G') [G.CommShift ℤ] [G.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G] [G'.CommShift ℤ] [G'.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G'] {D : Type*} [Category* D]
  [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [HasCoproducts.{u} D]
  {H : StableHomotopy (isStableCategory_qcoh Y) ⥤ D} [H.CommShift ℤ] [H.IsTriangulated]
  [∀ J : Type u, PreservesColimitsOfShape (Discrete J) H]
  (hH : factorsFiniteSums.{u} D (H.obj (hoObj (structureSheaf Y)))) (hφ : IsFlatMap φ)
  [∀ n : ℤ, Module.Finite (zeroHomology Q.1) ((freeModule Q)⟦n⟧ ⟶ freeModule Q)]
  (hB : IsField (zeroHomology B.1))
  (hB' : ∀ n : ℤ, n ≠ 0 → ∀ f : (freeModule B)⟦n⟧ ⟶ freeModule B, f = 0)
  [Nontrivial (zeroHomology C.1)]

include adj adj' hH hφ hB hB' in
/-- **Values at a point with a flat neighbour.** -/
theorem homBijectiveFrom_of_neighbour
    (i : pointValueFunctor hr ⋙ extendScalars φ ≅ pointValueFunctor hs ⋙ extendScalars χ)
    (h₀ : (∀ g : hoObj (structureSheaf Y) ⟶ G'.obj (freeModule B), H.map g = 0) →
      ∀ (n : ℤ) (x : H.obj (hoObj (structureSheaf Y)) ⟶ (H.obj (G'.obj (freeModule B)))⟦n⟧), x = 0)
    (h : ∀ n : ℤ, ∃ θ : (H.obj (hoObj (structureSheaf Y)) ⟶
        (H.obj (G.obj (freeModule Q)))⟦n⟧) ≃+ (freeModule Q ⟶ (freeModule Q)⟦n⟧),
      ∀ x (a : freeModule Q ⟶ freeModule Q), θ (x ≫ (H.map (G.map a))⟦n⟧' ) = θ x ≫ a⟦n⟧' ) :
    H.homBijectiveFrom (hoObj (structureSheaf Y)) (G'.obj (freeModule B)) := by
  obtain ⟨ρ, ⟨a⟩⟩ : ∃ ρ, Nonempty (extendScalars φ ⊣ ρ) :=
    have := isLeftAdjoint_extendScalars φ
    ⟨_, ⟨CategoryTheory.Adjunction.ofIsLeftAdjoint _⟩⟩
  obtain ⟨ρ', ⟨a'⟩⟩ : ∃ ρ, Nonempty (extendScalars χ ⊣ ρ) :=
    have := isLeftAdjoint_extendScalars χ
    ⟨_, ⟨CategoryTheory.Adjunction.ofIsLeftAdjoint _⟩⟩
  have := a'.right_adjoint_additive
  let κ := (adj'.comp a').rightAdjointUniq ((adj.comp a).ofNatIsoLeft i)
  have := hasCoproducts_modules Q
  have := hasCoproducts_modules B
  have hls (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
      LocallySmall.{u} (StableHomotopy (isStableCategory_moduleCategory R)) := by
    obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory R
    exact locallySmall_hoFunctor hp.2.1
  have := hls Q
  have := hls B
  let := hB.toField
  have hO : (pointValueFunctor hs).obj (hoObj (structureSheaf Y)) = freeModule B :=
    congrArg hoObj (pointValue_structureSheaf hs)
  obtain ⟨u, hu⟩ := adj'.exists_forall_bijective_comp_map (eqToIso hO)
  have hρ : Function.Bijective (algebraMap (zeroHomology B.1) (End (freeModule B))) := by
    convert bijective_smul_id_freeModule (R := B) using 2 with r
    exact Algebra.algebraMap_eq_smul_one r
  have hsh (a b : ℤ) (hab : a ≠ b) (f : (freeModule B)⟦a⟧ ⟶ (freeModule B)⟦b⟧) : f = 0 := by
    let i := (shiftFunctorAdd' _ (a - b) b a (sub_add_cancel a b)).app (freeModule B)
    obtain ⟨g, hg⟩ := (shiftFunctor _ b).map_surjective (i.inv ≫ f)
    rw [← cancel_epi i.inv, comp_zero, ← hg, hB' _ (sub_ne_zero.2 hab) g, Functor.map_zero]
  obtain ⟨s, hs⟩ : ∃ s : freeModule B ⟶ ρ'.obj (freeModule C), s ≠ 0 := by
    obtain ⟨j⟩ := nonempty_extendScalars_freeModule_iso χ
    refine ⟨a'.homAddEquiv _ _ j.hom, (map_ne_zero_iff _ (AddEquiv.injective _)).2 fun h => ?_⟩
    refine zero_ne_one ((bijective_smul_id_freeModule (R := C)).1 (a₁ := 0) (a₂ := 1) ?_)
    rw [← cancel_epi j.hom, h, zero_comp, zero_comp]
  let γ : zeroHomology C.1 →+* End (ρ'.obj (freeModule C)) :=
    LanglandsTheory.imageScalar ρ' (algebraMap (zeroHomology C.1) (End (freeModule C)))
  have key (n : ℤ) : ∃ ψ : (H.obj (hoObj (structureSheaf Y)) ⟶
        ((G' ⋙ H).obj (ρ'.obj (freeModule C)))⟦n⟧) ≃+ (freeModule B ⟶ (ρ'.obj (freeModule C))⟦n⟧),
      ∀ x (c : freeModule C ⟶ freeModule C),
        ψ (x ≫ ((G' ⋙ H).map (ρ'.map c))⟦n⟧' ) = ψ x ≫ (ρ'.map c)⟦n⟧' := by
    obtain ⟨θ, hθ⟩ := h n
    obtain ⟨Θ, hΘ⟩ := exists_addEquiv_shift_of_flatObjects (factorsFiniteSums_freeModule Q)
      (fun X hX => isZero_of_forall_hom_eq_zero hX) (flatObjects_restrict_freeModule hφ a)
      (H := G ⋙ H) hH (H' := 𝟭 _) (factorsFiniteSums_freeModule Q) θ hθ
    obtain ⟨ε, hε⟩ := exists_addEquiv_restrict a n
    obtain ⟨ε', hε'⟩ := exists_addEquiv_restrict a' n
    let j : ((G' ⋙ H).obj (ρ'.obj (freeModule C)))⟦n⟧ ≅ ((G ⋙ H).obj (ρ.obj (freeModule C)))⟦n⟧ :=
      (H ⋙ shiftFunctor D n).mapIso (κ.app (freeModule C))
    let i : (H.obj (hoObj (structureSheaf Y)) ⟶ ((G' ⋙ H).obj (ρ'.obj (freeModule C)))⟦n⟧) ≃+
        (H.obj (hoObj (structureSheaf Y)) ⟶ ((G ⋙ H).obj (ρ.obj (freeModule C)))⟦n⟧) :=
      .mk' j.homToEquiv fun _ _ => Preadditive.add_comp ..
    refine ⟨i.trans (Θ.trans (ε.symm.trans ε')), fun x c => ?_⟩
    have h₁ : i (x ≫ ((G' ⋙ H).map (ρ'.map c))⟦n⟧' ) = i x ≫ ((G ⋙ H).map (ρ.map c))⟦n⟧' := by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine congrArg (x ≫ ·) (((H ⋙ shiftFunctor D n).map_comp _ _).symm.trans (Eq.trans ?_
        ((H ⋙ shiftFunctor D n).map_comp _ _)))
      exact congrArg (H ⋙ shiftFunctor D n).map (κ.hom.naturality c)
    obtain ⟨y, hy⟩ := ε.surjective (Θ (i x))
    simp only [AddEquiv.trans_apply, h₁, hΘ, ← hy, Functor.id_map, ← hε,
      AddEquiv.symm_apply_apply, hε']
  have hη : H.map u ≠ 0 := fun hu' => by
    obtain ⟨ψ, -⟩ := key 0
    have h₁ {V} (x : H.obj (hoObj (structureSheaf Y)) ⟶ (G' ⋙ H).obj V) : x = 0 :=
      eq_zero_of_forall_unit_shift hρ (factorsFiniteSums_freeModule B)
        (fun X hX => isZero_of_forall_hom_eq_zero hX) hsh hH (fun n x =>
          (cancel_mono (((G' ⋙ H).commShiftIso n).hom.app _)).1 ((h₀ (fun g => by
            obtain ⟨v, rfl⟩ := (hu _).2 g
            exact (H.map_comp _ _).trans ((congrArg (· ≫ _) hu').trans zero_comp)) n _).trans
              zero_comp.symm)) x
    refine hs ((cancel_mono ((shiftFunctorZero _ ℤ).inv.app _)).1 (ψ.symm.injective ?_))
    exact (cancel_mono ((shiftFunctorZero D ℤ).hom.app _)).1 ((h₁ _).trans (h₁ _).symm)
  intro n
  obtain ⟨ψ, hψ⟩ := key n
  obtain ⟨ε, hε⟩ := exists_addEquiv_restrict a' n
  have := finite_hom_shift_freeModule hφ (-n)
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := zeroHomology C.1)
    (M := (freeModule C)⟦-n⟧ ⟶ freeModule C)
  have h₂ := bijective_shift_of_addEquiv hρ (factorsFiniteSums_freeModule B)
    (fun X hX => isZero_of_forall_hom_eq_zero hX) hsh hH (F := G' ⋙ H) hη hs γ (fun i => ε (g i))
    (fun f => by
      obtain ⟨f, rfl⟩ := ε.surjective f
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
        (hg ▸ Submodule.mem_top : f ∈ _)
      refine ⟨c, (Finset.sum_congr rfl fun i _ => (hε _ _).symm).trans ?_⟩
      rw [← map_sum]
      refine congrArg ε (Finset.sum_congr rfl fun i _ => ?_)
      rw [Algebra.algebraMap_eq_smul_one]
      exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ (Category.comp_id _))) ψ
    fun x c => hψ x _
  have h₃ : (H.map : (_ ⟶ G'.obj ((freeModule B)⟦n⟧)) → _) ∘
      (fun v : freeModule B ⟶ (freeModule B)⟦n⟧ => u ≫ G'.map v) =
      fun f => H.map u ≫ (G' ⋙ H).map f := funext fun v => H.map_comp _ _
  exact H.map_bijective_of_iso (Iso.refl _) ((G'.commShiftIso n).app (freeModule B))
    ((Function.Bijective.of_comp_iff _ (hu _)).1 (h₃ ▸ h₂))

end SatakeTheory.MainEquivalence

end
