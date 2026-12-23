import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.FibreProductAdjointable
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.CoverPoints
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.FieldPoints

/-!
# Sheaves with actions on finite covers

A finite group acts on a finite cover `T` of an affine scheme `S`, and transitively on the geometric
points over each point of `S`.  Let `V` be a prestack over `S`.  The group acts on the 2-fibre
product of `T` and `V`.  Take a sheaf with an action on it and its invariants on `V`.  On a family
of points with the same stabiliser, the inverse image of the invariants is a direct summand of the
sheaf.  It is the sheaf if the stabilisers act trivially.

Original citation: Grothendieck, Sur quelques points d'algèbre homologique.
See more: Bernstein, Stacks in Representation Theory, arXiv:1410.0435, Section 2 (after
Grothendieck, 1957).

## Main results

* `SatakeTheory.MainEquivalence.exists_section_map_of_stabiliser`: the universal invariant arrow has a
  section on families of points with the same stabiliser.
* `SatakeTheory.MainEquivalence.isIso_map_of_trivial_stabilisers`: it is an isomorphism on families of
  points with trivial stabilisers.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] {S R : CommAlgCat.{u} k} {V : ClassicalPrestack k}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}

/-- **Points of finite type** of a 2-fibre product. -/
theorem exists_finiteType_fiberProduct (hR : Algebra.FiniteType k R)
    (hV : ∀ a : V.obj, IsReduced (V.p.obj a) →
      ∃ x : V.obj, Algebra.FiniteType k (V.p.obj x) ∧ Nonempty (x ⟶ a))
    (a : (fiberProduct φ π).obj) (ha : IsReduced ((fiberProduct φ π).p.obj a)) :
    ∃ x : (fiberProduct φ π).obj, Algebra.FiniteType k ((fiberProduct φ π).p.obj x) ∧
      Nonempty (x ⟶ a) := by
  let u := fiberProductFst φ π
  let v := fiberProductSnd φ π
  let α := fromBase u a ≫ eqToHom (v.w_obj a).symm
  obtain ⟨x, _, ⟨m⟩⟩ := hV (v.obj a) ((v.w_obj a).symm ▸ ha)
  obtain ⟨y, -, l, -, hy, hl, hB⟩ := exists_factor_subalgebra m
    (B := (V.p.map m).hom.range ⊔ α.hom.range)
    (.sup ((Subalgebra.fg_iff_finiteType _).2
      (.of_surjective _ (V.p.map m).hom.rangeRestrict_surjective))
      ((Subalgebra.fg_iff_finiteType _).2 (.of_surjective _ α.hom.rangeRestrict_surjective)))
    le_sup_left
  have hα (r) : α.hom r ∈ (V.p.map l).hom.range := hB (le_sup_right (a := (V.p.map m).hom.range)
    (AlgHom.mem_range_self _ r))
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R ⟶ V.p.obj y, ρ ≫ V.p.map l = α :=
    ⟨CommAlgCat.ofHom ((AlgEquiv.ofInjective _ hl).symm.toAlgHom.comp
      (α.hom.codRestrict _ hα)), CommAlgCat.hom_ext (AlgHom.ext fun r =>
        congrArg Subtype.val ((AlgEquiv.ofInjective _ hl).apply_symm_apply ⟨_, hα r⟩))⟩
  have hπ : affineMap φ ≫ ρ = fromBase π y := by
    have h : affineMap φ ≫ α = fromBase π (v.obj a) := by
      have h₁ := fromBase_comp v π a
      rw [← fiberProduct_condition, fromBase_comp_affine] at h₁
      rw [← Category.assoc, h₁, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← hρ, ← fromBase_comp_map π l, ← Category.assoc] at h
    exact CommAlgCat.hom_ext (AlgHom.ext fun s => hl (congrArg (fun g => g.hom s) h))
  let z : (affineBase R).obj := ⟨V.p.obj y, ρ⟩
  have hz : φ.obj z = π.obj y :=
    (obj_eq_fromBase φ z).trans ((congrArg (Sigma.mk _) ((fromBase_comp_affine (BasedFunctor.id _)
      φ z).trans ((congrArg (affineMap φ ≫ ·) (Category.comp_id ρ)).trans hπ))).trans
        (obj_eq_fromBase π y).symm)
  have hu : ρ ≫ V.p.map l ≫ eqToHom (v.w_obj a) = a.fst.2 := by
    rw [← Category.assoc, hρ, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    exact Category.comp_id _
  have h₁ : (affineBase S).p.IsHomLift (V.p.map l ≫ eqToHom (v.w_obj a)) (φ.map (affineHom _ hu)) :=
    isHomLift_map φ (IsHomLift.map (affineBase R).p (affineHom _ hu))
  have h₃ := (IsHomLift.lift_comp_eqToHom_iff _ _ _ (v.w_obj a)).2
    (isHomLift_map π (IsHomLift.map V.p l))
  refine ⟨⟨z, y, eqToIso hz, IsHomLift.eqToHom_domain_lift_id hz (φ.w_obj z)⟩, hy,
    ⟨⟨affineHom _ hu, l, hom_ext_affineBase (f := V.p.map l ≫ eqToHom (v.w_obj a)) ?_ ?_⟩⟩⟩
  · exact @IsHomLift.comp_lift_id_right' _ _ _ _ (affineBase S).p _ _ _ _ _ _ _ h₁ _ _ a.isHomLift
  · exact (IsHomLift.comp_eqToHom_lift_iff _ _ _ hz).2 h₃

end Points

variable {k : Type u} [Field k] [CharZero k]

/-- The invariants of a sheaf with an action of a finite group are a direct summand. -/
theorem exists_summand_sheaf {X : Prestack k} {N : Type*} [Group N] [Finite N]
    {L L' : sheafColours X} {m : N → (L ⟶ L)} (hm : ∀ σ τ, m (σ * τ) = m σ ≫ m τ) {κ : L ⟶ L'}
    (hκ : ∀ σ, m σ ≫ κ = κ) : ∃ (L₀ : sheafColours X) (i : L₀ ⟶ L) (p : L ⟶ L₀) (g : L₀ ⟶ L'),
      i ≫ p = 𝟙 L₀ ∧ (∀ σ, m σ ≫ p = p) ∧ p ≫ g = κ := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let _ : Preadditive (sheafColours X) := RankOne.preadditiveColours hm _
  have := CoarseFunctor.isIdempotentComplete_colours hm X
  exact exists_summand_of_comp_eq ‹_› (fun _ hn => isIso_nsmul_id_sheafColours hn _) hκ

variable {S R : CommAlgCat.{u} k}
  {φ : (affineBase R).toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}

/-- **Base changes of finite maps of affine schemes** have direct images of crystals. -/
theorem isUniversallyLeftAdjointable_snd_of_finite (hS : Algebra.FiniteType k S)
    (hS' : IsReduced S) (hφ : (affineMap φ).hom.toRingHom.Finite) {V : ClassicalPrestack k}
    (π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) :
    IsUniversallyLeftAdjointable (deRhamMap (fiberProductSnd φ π)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine LanglandsTheory.Hecke.isUniversallyLeftAdjointable_deRhamMap_fiberProductSnd ?_ π
  rw [affineMap_injective ((Category.comp_id _).symm.trans (Category.comp_id _).symm :
    affineMap φ = affineMap (ClassicalPrestack.ofFunctorMap (coyoneda.map (affineMap φ).op)))]
  exact isUniversallyLeftAdjointable_deRhamMap_coyoneda hS hS' _ hφ

variable {V : ClassicalPrestack k} {π : V.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory}
  {H : Type*} [Group H] {a : H → ((affineBase R).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory)}
  (hφ : (affineMap φ).hom.toRingHom.Finite) (ha₁ : a 1 = BasedFunctor.id _)
  {ha : ∀ σ τ, (a σ).comp (a τ) = a (σ * τ)} {haφ : ∀ σ, (a σ).comp φ = φ}
  [Finite H] (hS : Algebra.FiniteType k S) (hS' : IsReduced S)
  (hq : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
    (x x' : (affineBase (.of k K)).toBasedCategory ⥤ᵇ (affineBase R).toBasedCategory),
      x.comp φ = x'.comp φ → ∃ σ, x.comp (a σ) = x')
  (M : ActedSheaf (deRhamMap_moveFirst_comp ha haφ π)) {M' : sheafColours V.deRham}
  {κ : M.obj ⟶ (colourPullback (deRhamMap (fiberProductSnd φ π))).obj M'}
  (hκ : IsUniversalInvariant
    (fun _ : Unit => M.toBase fun σ => deRhamMap_moveFirst_snd π (haφ σ)) fun _ => κ)
  {U : ClassicalPrestack k} (hU : ∀ u : U.obj, IsReduced (U.p.obj u) →
    ∃ z : U.obj, Algebra.FiniteType k (U.p.obj z) ∧ Nonempty (z ⟶ u))
  (x : U.toBasedCategory ⥤ᵇ (fiberProduct φ π).toBasedCategory)

include hφ ha₁ hS hS' hq hκ hU

/-- **Universal invariant arrows along finite covers** have sections on families of points that all
have the same stabiliser. -/
theorem exists_section_map_of_stabiliser (N : Subgroup H)
    (hN : ∀ σ ∈ N, x.comp (moveFirst π (haφ σ)) = x)
    (hN' : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (affineBase (.of k K)).toBasedCategory ⥤ᵇ U.toBasedCategory) (σ : H),
        (z.comp x).comp (moveFirst π (haφ σ)) = z.comp x → σ ∈ N) :
    ∃ s, s ≫ (colourPullback (deRhamMap x)).map κ = 𝟙 _ := by
  have := quasicategory_dgAlgebra k
  let F := colourPullback (deRhamMap x)
  have h (σ : N) : colourPullback (deRhamMap (moveFirst π (haφ σ))) ⋙ F = F :=
    colourPullback_of_comp ((deRhamMap_comp' _ _).symm.trans (congrArg deRhamMap (hN σ σ.2)))
  let m (σ : N) : F.obj M.obj ⟶ F.obj M.obj := M.fixedMove (h σ)
  have hm (σ τ) : m (σ * τ) = m σ ≫ m τ := M.fixedMove_mul (h σ) (h τ) (h (σ * τ))
  have hmκ (σ) : m σ ≫ F.map κ = F.map κ := M.fixedMove_comp_map _ (h σ) (hκ.1 ())
  obtain ⟨N', i, p, g, hip, hp, hg⟩ := exists_summand_sheaf hm hmκ
  have : IsIso g := isIso_of_fieldPoints hU fun K _ _ _ z => by
    have key {Z} {χ} := existsUnique_map_point hφ ha₁ (ha := ha) hq
      (isUniversallyLeftAdjointable_snd_of_finite hS hS' hφ π) M hκ (z.comp x) (Z := Z) (χ := χ)
    rw [← colourPullback_of_comp (deRhamMap_comp' z x).symm] at key
    refine isIso_map_of_existsUnique hip hp hg _ fun χ hχ => key fun σ hσ h' => ?_
    rw [M.fixedMove_comp (h ⟨σ, hN' z σ hσ⟩) h']
    exact hχ ⟨σ, hN' z σ hσ⟩
  refine ⟨inv g ≫ i, ?_⟩
  have h₁ : i ≫ F.map κ = g := by rw [← hg, reassoc_of% hip]
  exact (Category.assoc _ _ _).trans ((congrArg (inv g ≫ ·) h₁).trans (IsIso.inv_hom_id g))

/-- **Universal invariant arrows along finite covers** are isomorphisms on families of points with
trivial stabilisers. -/
theorem isIso_map_of_trivial_stabilisers
    (hM : ∀ {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K]
      (z : (affineBase (.of k K)).toBasedCategory ⥤ᵇ U.toBasedCategory) (σ : H),
        (z.comp x).comp (moveFirst π (haφ σ)) = z.comp x →
          ∃ e, (colourPullback (deRhamMap (z.comp x))).map (M.move σ).hom = eqToHom e) :
    IsIso ((colourPullback (deRhamMap x)).map κ) := by
  refine isIso_of_fieldPoints hU fun K _ _ _ z => ?_
  have := isIso_map_point hφ ha₁ (ha := ha) hq
    (isUniversallyLeftAdjointable_snd_of_finite hS hS' hφ π) M hκ (z.comp x) (hM z)
  rwa [← colourPullback_of_comp (deRhamMap_comp' z x).symm] at this

end SatakeTheory.MainEquivalence

end
