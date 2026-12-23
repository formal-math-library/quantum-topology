import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.CharacterBundle
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.FibrewiseVanishing
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.PoincareBundle
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.TranslationKernel
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The Poincaré bundle is non-degenerate on the side of the abelian variety

Let `(B, P)` be a dual of an abelian variety `A` in characteristic zero. The rational points `x`
with `P` trivial on `x × B` form a subgroup of the finite group of translations fixing a suitable
line bundle, and `P` descends to `C × B`, `C` the quotient of `A` by it. If the subgroup is not
trivial, the bundle of a character twists the descended bundle so that all its slices over `B`
are acyclic, and all its slices over `C` but that of the origin; so that one is acyclic too, but
it is the structure sheaf.

## Main results

* `AlgebraicGeometry.pairing_eq_one_of_surjective`: additive classes descend.
* `AlgebraicGeometry.IsDualAbelianVariety.eq_one_of_classAt_eq_one`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Opposite
  TopologicalSpace

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
  Scheme.LineClass Autoduality

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {A C : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [GrpObj C] [IsAbelianVariety C] [IsCommMonObj C]

/-- A class whose inverse image along a surjective homomorphism is additive is additive. -/
theorem pairing_eq_one_of_surjective {π : A ⟶ C} [IsMonHom π] (hπ : Function.Surjective π.left)
    (c : C.left.LineClass)
    (hc : ∀ {S : Over (Spec (CommRingCat.of k))} (x z : S ⟶ A), pairing (along π c) x z = 1)
    {S : Over (Spec (CommRingCat.of k))} (x z : S ⟶ C) : pairing c x z = 1 := by
  have hlift : ∀ {T : Over (Spec (CommRingCat.of k))} (x z : T ⟶ A),
      pairing c (x ≫ π) (z ≫ π) = 1 := fun x z => by
    rw [← hc x z, pairing, pairing, ← MonObj.mul_comp, along_along, along_along, along_along]
  have hone : ∀ {T : Over (Spec (CommRingCat.of k))} (z : T ⟶ C), pairing c (1 : T ⟶ C) z = 1 :=
    fun z => by
      rw [pairing, _root_.one_mul, Hom.one_def, along_toUnit_comp, _root_.one_mul, div_self']
  have : AlgebraicGeometry.IsIntegral A.left := IsAbelianVariety.isIntegral A
  have : AlgebraicGeometry.IsIntegral C.left := IsAbelianVariety.isIntegral C
  have h₁ : pairing c (fst A C ≫ π) (snd A C) = 1 := by
    refine eq_one_of_forall_rational_point η[A] _ ?_ fun s => ?_
    · rw [along_pairing, lift_fst_assoc, lift_snd, Category.assoc, IsMonHom.one_hom,
        ← Hom.one_def]
      exact hone _
    · obtain ⟨a, rfl⟩ := exists_point_comp_eq hπ s
      rw [along_pairing, whiskerLeft_fst_assoc, whiskerLeft_snd, ← Category.assoc]
      exact hlift _ _
  have h₂ : pairing c (fst C C) (snd C C) = 1 := by
    refine eq_one_of_forall_rational_point η[C] _ ?_ fun s => ?_
    · rw [along_pairing, lift_fst, lift_snd, ← Hom.one_def]
      exact hone _
    · obtain ⟨a, rfl⟩ := exists_point_comp_eq hπ s
      have h := congrArg (along (lift (snd C (𝟙_ _) ≫ a) (fst C (𝟙_ _)))) h₁
      rw [along_pairing, along_one, lift_fst_assoc, lift_snd, Category.assoc] at h
      rw [along_pairing, whiskerLeft_fst, whiskerLeft_snd, ← h, pairing, pairing, mul_comm,
        mul_comm (along _ c)]
  have h := congrArg (along (lift x z)) h₂
  rwa [along_pairing, along_one, lift_fst, lift_snd] at h

omit [IsAlgClosed k] in
/-- An additive class other than the trivial one has no cohomology. -/
theorem forall_openCohomology_eq_zero_of_pairing_eq_one [AlgebraicGeometry.IsIntegral A.left]
    {L : A.left.Modules}
    (hL : L.IsInvertible) (hne : LineClass.mk L hL ≠ 1)
    (hadd : pairing (LineClass.mk L hL) (fst A A) (snd A A) = 1) (n : ℕ)
    (α : openCohomology (⊤ : A.left.Opens) L n) : α = 0 := by
  rw [pairing, div_eq_one, ← MonObj.mul_eq_mul] at hadd
  obtain ⟨φ⟩ := mk_eq_mk_iff.1 (show LineClass.mk _ (hL.pullback (μ[A]).left) =
    LineClass.mk _ (hL.pullback (fst A A).left) * LineClass.mk _ (hL.pullback (snd A A).left)
    from hadd)
  exact forall_openCohomology_eq_zero_of_not_trivial hL φ
    (fun h => hne (mk_eq_one_iff.2 h)) n α

namespace IsDualAbelianVariety

variable [CharZero k] {B : Over (Spec (CommRingCat.of k))} [GrpObj B] [IsAbelianVariety B]
  {P : RigidifiedLineBundle η[A] B}

omit [GrpObj C] [IsAbelianVariety C] [IsCommMonObj C]

/-- **Non-degeneracy.** Only the origin of `A` has a trivial bundle on the dual. -/
theorem eq_one_of_classAt_eq_one (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)
    {x : 𝟙_ _ ⟶ A} (hx : classAt P (toUnit B ≫ x) (𝟙 B) = 1) : x = 1 := by
  have : IsCommMonObj A := IsAbelianVariety.isCommMonObj A
  have : IsCommMonObj B := IsAbelianVariety.isCommMonObj B
  have : AlgebraicGeometry.IsIntegral A.left := IsAbelianVariety.isIntegral A
  have : AlgebraicGeometry.IsIntegral B.left := IsAbelianVariety.isIntegral B
  by_contra hne
  -- a line bundle fixed by finitely many translations and the morphism it gives to the dual
  obtain ⟨L, hL, hfin⟩ := IsAbelianVariety.exists_isInvertible_finite_translationStabilizer A
  let Λ : A.left.LineClass := LineClass.mk L hL
  obtain ⟨N, hN, hNc⟩ := mk_surjective (pairing Λ (fst A A) (snd A A))
  obtain ⟨ρ⟩ : Nonempty ((Scheme.Modules.pullback (sectionAlong η[A] A).left).obj N ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
    have h : along (sectionAlong η[A] A) (LineClass.mk N hN) = 1 := by
      rw [hNc, along_pairing, sectionAlong, lift_fst, lift_snd, pairing, ← Hom.one_def,
        _root_.one_mul, Hom.one_def, along_toUnit_comp, _root_.one_mul, div_self']
    exact mk_eq_one_iff.1 h
  have hpic : HasPicZeroFibres N := by
    refine ClassicalLanglands.hasPicZeroFibres_of_trivial_fibre
      (IsAbelianVariety.bijective_appTop A) hN η[A] (mk_eq_one_iff (hL := hN.pullback _) |>.1 ?_)
    change along (A ◁ η[A]) (LineClass.mk N hN) = 1
    rw [hNc, along_pairing, whiskerLeft_fst, whiskerLeft_snd, toUnit_unique (snd A _) (toUnit _),
      pairing, along_toUnit_comp, _root_.mul_one, ← Hom.one_def, _root_.mul_one, div_self']
  obtain ⟨φ, ⟨eφ, -⟩, -⟩ := hP.universal A ⟨⟨N, hN⟩, ρ⟩ hpic
  have hφ : classAt P (fst A A) (snd A A ≫ φ) = pairing Λ (fst A A) (snd A A) := by
    rw [← mk_pullback_bundle, ← hNc]
    exact mk_eq_mk_iff.2 ⟨eφ⟩
  -- the points with trivial bundle
  let H : Subgroup (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A) :=
    { carrier := {a | classAt P (toUnit B ≫ a) (𝟙 B) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [comp_mul, hP.classAt_mul_left hT, ha, hb, _root_.one_mul]
      one_mem' := by
        simp only [Set.mem_ofPred_eq, MonObj.comp_one]
        exact classAt_one_left _
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have h := hP.classAt_mul_left hT (toUnit B ≫ a) (toUnit B ≫ a⁻¹) (𝟙 B)
        rwa [← comp_mul, mul_inv_cancel, MonObj.comp_one, classAt_one_left, ha, _root_.one_mul,
          eq_comm] at h }
  have : Finite H := by
    refine Finite.of_injective
      (β := translationStabilizer L) (Subgroup.inclusion fun a ha => ?_)
      (Subgroup.inclusion_injective _)
    have h := congrArg (along (lift (toUnit A ≫ a) (𝟙 A))) hφ
    rw [along_classAt, along_pairing, lift_fst, lift_snd, lift_snd_assoc, Category.id_comp] at h
    have h₁ : classAt P (toUnit A ≫ a) φ = 1 := by
      have := congrArg (along φ) ha
      rwa [along_classAt, along_one, Category.comp_id, comp_toUnit_assoc] at this
    rw [h₁, pairing, along_toUnit_comp, _root_.one_mul, eq_comm, div_eq_one,
      mul_comm (toUnit A ≫ a)] at h
    exact mk_eq_mk_iff.1 (h.trans (LineClass.pullback_id Λ))
  obtain ⟨C, π, grp, comm, hq, hmon, hC⟩ := exists_quotientAbelianVariety H.subtype
  have : AlgebraicGeometry.IsIntegral C.left := IsAbelianVariety.isIntegral C
  -- the bundle descends
  obtain ⟨M₀, hM₀, hM₀c⟩ := mk_surjective (classAt P (snd B A) (fst B A))
  obtain ⟨σ⟩ : Nonempty ((Scheme.Modules.pullback (sectionAlong η[B] A).left).obj M₀ ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
    have h : along (sectionAlong η[B] A) (LineClass.mk M₀ hM₀) = 1 := by
      rw [hM₀c, along_classAt, sectionAlong, lift_fst, lift_snd, ← Hom.one_def]
      exact hT.classAt_one_right _
    exact mk_eq_one_iff.1 h
  let R : RigidifiedLineBundle η[B] A := ⟨⟨M₀, hM₀⟩, σ⟩
  have hS := surjective_app_snd_of_isIntegral η[B]
  obtain ⟨Q, eQ, -⟩ := RigidifiedLineBundle.exists_pullback_isomorphic hS hq
    (isFreeAction_translationAction _ H.subtype_injective) R fun g => by
      refine (mk_eq_mk_iff.1 (?_ : LineClass.mk (R.pullback
        (translationOver (comp_hom_of_isInvariantQuotient hq) g)).bundle.1
          (hM₀.pullback _) = LineClass.mk M₀ hM₀)).elim
        fun e => RigidifiedLineBundle.isomorphic_of_iso hS e
      change along (B ◁ translationOver _ g) (LineClass.mk M₀ hM₀) = _
      rw [show translationOver (comp_hom_of_isInvariantQuotient hq) g =
        (GrpObj.mulRight (H.subtype g)).hom from Over.OverMorphism.ext rfl, hM₀c, along_classAt,
        whiskerLeft_fst, whiskerLeft_snd, mulRight_hom_eq, comp_mul, Category.comp_id,
        hP.classAt_mul_left hT, comp_toUnit_assoc,
        ← show fst B A ≫ toUnit B ≫ H.subtype g = toUnit (B ⊗ A) ≫ H.subtype g from
          comp_toUnit_assoc _ _]
      have hg : classAt P (toUnit B ≫ H.subtype g) (𝟙 B) = 1 := g.2
      have hg' := congrArg (along (fst B A)) hg
      rw [along_classAt, along_one, Category.comp_id] at hg'
      rw [hg', _root_.mul_one]
  let q : (B ⊗ C).left.LineClass := LineClass.mk Q.bundle.1 Q.bundle.2
  have hq₀ : along (B ◁ π) q = classAt P (snd B A) (fst B A) :=
    (mk_eq_mk_iff.2 ⟨eQ⟩).trans hM₀c
  have hqP : ∀ {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ A) (b : S ⟶ B),
      along (lift b (a ≫ π)) q = classAt P a b := fun a b => by
    have h := congrArg (along (lift b a)) hq₀
    rwa [along_classAt, lift_fst, lift_snd, along_along, lift_whiskerLeft] at h
  have hπ := hq.surjective
  have hkill : ∀ a ∈ H, a ≫ π = 1 := fun a ha => by
    have h : (GrpObj.mulRight a).hom ≫ π = π :=
      Over.OverMorphism.ext (hq.comp_eq (⟨a, ha⟩ : H))
    have hη : η[A] ≫ (GrpObj.mulRight a).hom = a := by
      rw [mulRight_hom_eq, comp_mul, Category.comp_id, comp_toUnit_assoc, toUnit_unit,
        Category.id_comp, show η[A] = 1 by rw [Hom.one_def, toUnit_unit, Category.id_comp],
        _root_.one_mul]
    rw [← hη, Category.assoc, h, IsMonHom.one_hom, Hom.one_def, toUnit_unit, Category.id_comp]
  -- a character and its bundle
  have : NeZero ((Monoid.exponent H : ℕ) : k) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity H k
    (a := ⟨x, hx⟩) fun h => hne (congrArg Subtype.val h)
  obtain ⟨c, hc₁, hc⟩ := hq.exists_lineClass_ne_one_pullback_eq_one
    (isFreeAction_translationAction _ H.subtype_injective) (translationAction_comp_hom _)
    (IsAbelianVariety.bijective_appTop A) χ hχ
  have hc' : along π c = 1 := hc
  -- the twisted bundle
  obtain ⟨M, hM, hMc⟩ := mk_surjective (along (lift (snd C B) (fst C B)) q * along (fst C B) c)
  have hslice : ∀ (S : Over (Spec (CommRingCat.of k))) (a : S ⟶ C) (b : S ⟶ B),
      along (lift a b) (LineClass.mk M hM) = along (lift b a) q * along a c := fun S a b => by
    rw [hMc, along_mul, along_along, along_along, comp_lift, lift_fst, lift_snd]
  have hy : ∀ (y : 𝟙_ _ ⟶ B) (i : ℕ) (α : openCohomology (⊤ : C.left.Opens)
      ((Scheme.Modules.pullback ((ρ_ C).inv ≫ C ◁ y).left).obj M) i), α = 0 := fun y i α => by
    have hcl : LineClass.mk _ (hM.pullback ((ρ_ C).inv ≫ C ◁ y).left) =
        along (lift (toUnit C ≫ y) (𝟙 C)) q * c := by
      change along ((ρ_ C).inv ≫ C ◁ y) (LineClass.mk M hM) = _
      rw [show (ρ_ C).inv ≫ C ◁ y = lift (𝟙 C) (toUnit C ≫ y) by ext <;> simp, hslice]
      exact congrArg _ (LineClass.pullback_id c)
    have hup : along π (along (lift (toUnit C ≫ y) (𝟙 C)) q * c) =
        classAt P (𝟙 A) (toUnit A ≫ y) := by
      rw [along_mul, hc', _root_.mul_one, along_along, comp_lift, comp_toUnit_assoc,
        Category.comp_id, ← hqP, Category.id_comp]
    refine forall_openCohomology_eq_zero_of_pairing_eq_one (hM.pullback _) ?_ ?_ i α
    · rw [hcl]
      intro h1
      have h2 : classAt P (𝟙 A) (toUnit A ≫ y) = 1 := by rw [← hup, h1, along_one]
      have hy1 : y = 1 := hP.eq_of_classAt_eq hT (by
        rw [MonObj.comp_one, hT.classAt_one_right]
        have h3 := congrArg (along (fst A (𝟙_ _))) h2
        rwa [along_classAt, along_one, Category.comp_id, comp_toUnit_assoc,
          ← toUnit_unique (snd A (𝟙_ _)) (toUnit _)] at h3)
      have hQ : along (sectionAlong η[B] C) q = 1 := mk_eq_one_iff.2 ⟨Q.rigidification⟩
      rw [hy1, Hom.one_def, toUnit_unit, Category.id_comp] at h1
      rw [sectionAlong] at hQ
      rw [hQ, _root_.one_mul] at h1
      exact hc₁ h1
    · rw [hcl]
      refine pairing_eq_one_of_surjective hπ _ (fun a b => ?_) _ _
      rw [hup, pairing, along_classAt, along_classAt, along_classAt, Category.comp_id,
        Category.comp_id, Category.comp_id, comp_toUnit_assoc, comp_toUnit_assoc,
        comp_toUnit_assoc, hP.classAt_mul_left hT, div_self']
  have hw : ∀ a : 𝟙_ _ ⟶ A, LineClass.mk _ (hM.pullback ((λ_ B).inv ≫ (a ≫ π) ▷ B).left) =
      classAt P (toUnit B ≫ a) (𝟙 B) := fun a => by
    change along ((λ_ B).inv ≫ (a ≫ π) ▷ B) (LineClass.mk M hM) = _
    rw [show (λ_ B).inv ≫ (a ≫ π) ▷ B = lift (toUnit B ≫ a ≫ π) (𝟙 B) by ext <;> simp,
      hslice, along_toUnit_comp, _root_.mul_one, ← Category.assoc, hqP]
  have ha : ∀ b : 𝟙_ _ ⟶ C, b ∉ ({1} : Set (𝟙_ _ ⟶ C)) → ∀ (i : ℕ)
      (α : openCohomology (⊤ : B.left.Opens)
        ((Scheme.Modules.pullback ((λ_ B).inv ≫ b ▷ B).left).obj M) i), α = 0 := by
    intro b hb i α
    obtain ⟨a, rfl⟩ := exists_point_comp_eq hπ b
    refine forall_openCohomology_eq_zero_of_pairing_eq_one (hM.pullback _) ?_ ?_ i α
    · rw [hw]
      exact fun h => hb (hkill a h)
    · rw [hw, pairing, along_classAt, along_classAt, along_classAt, Category.comp_id,
        Category.comp_id, Category.comp_id, comp_toUnit_assoc, comp_toUnit_assoc,
        comp_toUnit_assoc, hT.classAt_mul_right, div_self']
  have : C.left.IsSeparated := isSeparated_of_spec C.hom
  obtain ⟨E, hE, heE, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : C.left.Opens))
    (x := (η[C]).left (IsLocalRing.closedPoint k)) trivial
  have hFE : ∀ b ∈ ({1} : Set (𝟙_ _ ⟶ C)), b.left ⁻¹ᵁ E = ⊤ := by
    rintro b rfl
    refine top_le_iff.1 fun z _ => ?_
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    obtain rfl : z = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [Hom.one_def, toUnit_unit, Category.id_comp]
    exact heE
  have h0 := forall_openCohomology_fibre_eq_zero hM (Set.finite_singleton _) hE hFE hy ha
    ((1 : 𝟙_ _ ⟶ A) ≫ π) 0
  have htriv := hw 1
  rw [MonObj.comp_one, classAt_one_left] at htriv
  obtain ⟨θ⟩ := mk_eq_one_iff.1 htriv
  exact one_ne_zero (α := Γ(B.left, ⊤))
    (forall_openCohomology_zero_eq_zero_iff.1 (forall_openCohomology_eq_zero_of_iso θ h0)
      (1 : Γ(B.left, ⊤)))

end IsDualAbelianVariety

end SatakeTheory.RankOne.AlgebraicGeometry
