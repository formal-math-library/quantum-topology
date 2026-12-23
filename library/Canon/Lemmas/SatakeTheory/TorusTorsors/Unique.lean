import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Frames
import Canon.Lemmas.SatakeTheory.TorusTorsors.Frames

/-!
# A torsor of a split torus is determined by its lines

Two torsors of a split torus on a locally Noetherian scheme whose lines of characters are
isomorphic are isomorphic. So a line and a cocharacter determine the push-out of the line.

## Main results

* `AlgebraicGeometry.SplitTorus.nonempty_iso_of_lines`
* `LanglandsStatement.IsRhoTorsor.nonempty_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LanglandsStatement
open scoped MonObj

namespace AlgebraicGeometry

/-- An isomorphism takes a frame to the product of any other frame and an invertible function. -/
theorem Scheme.Modules.IsTrivializingSection.exists_isUnit_smul {X : Scheme.{u}}
    {L L' : X.Modules} {U : X.Opens} {e : Γ(L, U)} {f : Γ(L', U)} (he : L.IsTrivializingSection e)
    (hf : L'.IsTrivializingSection f) (φ : L ≅ L') :
    ∃ r : Γ(X, U), IsUnit r ∧ φ.hom.app U e = r • f := by
  have hid {N : X.Modules} (t : Γ(N, U)) : N.presheaf.map (homOfLE (le_refl U)).op t = t :=
    ConcreteCategory.congr_hom (N.presheaf.map_id _) t
  obtain ⟨r, hr⟩ := (hf U le_rfl).2 (φ.hom.app U e)
  obtain ⟨c, hc⟩ := (he U le_rfl).2 (φ.inv.app U f)
  simp only [hid] at hr hc
  refine ⟨r, IsUnit.of_mul_eq_one c ((hf U le_rfl).1 ?_), hr.symm⟩
  simp only [hid]
  rw [mul_comm, mul_smul, hr, ← Hom.app_smul, hc, one_smul]
  exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.app U) φ.inv_hom_id) f

namespace SplitTorus

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))} {I : Type*} (b : Module.Basis I ℤ M)

include b

/-- There is a point of the torus with given functions for the members of a basis of the
characters. -/
theorem exists_charFun_eq {U : Y.left.Opens} {r : I → Γ(Y.left, U)} (hr : ∀ i, IsUnit (r i)) :
    ∃ ρ : openOver U ⟶ scheme k M, ∀ i, charFun U ρ (Multiplicative.ofAdd (b i)) = r i := by
  let ρ : openOver U ⟶ scheme k M := (charactersEquiv M _).symm
    ((Units.map U.topIso.inv.hom.toMonoidHom).comp (AddMonoidHom.toMultiplicativeLeft
      (b.constr ℤ fun i ↦ Additive.ofMul (hr i).unit).toAddMonoidHom))
  refine ⟨ρ, fun i => ?_⟩
  change U.topIso.hom (charactersEquiv M _ ρ (Multiplicative.ofAdd (b i)) :
    Γ((openOver U).left, ⊤)) = _
  rw [MulEquiv.apply_symm_apply]
  refine (Iso.inv_hom_id_apply U.topIso _).trans ?_
  simp [AddMonoidHom.toMultiplicativeLeft]

/-- Points of the torus with the same functions for the members of a basis are equal. -/
theorem eq_of_charFun_eq {U : Y.left.Opens} {x y : openOver U ⟶ scheme k M}
    (h : ∀ i, charFun U x (Multiplicative.ofAdd (b i)) =
      charFun U y (Multiplicative.ofAdd (b i))) : x = y := by
  refine (charactersEquiv M _).injective (MonoidHom.toAdditiveRight.injective
    (AddMonoidHom.toIntLinearMap_injective (b.ext fun i ↦ ?_)))
  exact congrArg Additive.ofMul (Units.ext
    ((ConcreteCategory.bijective_of_isIso U.topIso.hom).1 (h i)))

/-- Torsors with isomorphic lines and sections on a common open cover are isomorphic. -/
theorem nonempty_iso_of_sections {F F' : SchemeTorsor (scheme k M) Y}
    (φ : ∀ i, F.associatedBundle (FDComod.character k (b i)) ≅
      F'.associatedBundle (FDComod.character k (b i)))
    {J : Type*} {U : J → Y.left.Opens} (hU : IsOpenCover U) {s : ∀ y, openOver (U y) ⟶ F.tot}
    (hs : ∀ y, s y ≫ F.proj = openι (U y)) {s' : ∀ y, openOver (U y) ⟶ F'.tot}
    (hs' : ∀ y, s' y ≫ F'.proj = openι (U y)) : Nonempty (F ≅ F') := by
  let _ : RightActObj (scheme k M) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  let _ : RightActObj (scheme k M) F'.tot :=
    { act := F'.act, act_one := F'.action.act_one_point, act_mul := F'.action.act_mul }
  choose r hr hφ using fun y i ↦ (isTrivializingSection_sectionFrame F (hs y)
    (b i)).exists_isUnit_smul (isTrivializingSection_sectionFrame F' (hs' y) (b i)) (φ i)
  choose ρ hρ using fun y ↦ exists_charFun_eq b (hr y)
  let σ : ∀ y, openOver (U y) ⟶ F'.tot := fun y ↦ lift (s' y) (ρ y) ≫ F'.act
  have hσ : ∀ y, σ y ≫ F'.proj = openι (U y) := fun y ↦ by
    simp only [σ, Category.assoc, F'.act_proj, lift_fst_assoc, hs']
  have key : ∀ y z, ∃ τ : openOver (U y ⊓ U z) ⟶ scheme k M,
      lift (openRes inf_le_left ≫ s y) τ ≫ F.act = openRes inf_le_right ≫ s z ∧
        lift (openRes inf_le_left ≫ σ y) τ ≫ F'.act = openRes inf_le_right ≫ σ z := by
    intro y z
    obtain ⟨τ, hτ, -⟩ := F.existsUnique_translation
      (openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ s y)
      (openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ s z)
      (by rw [Category.assoc, Category.assoc, hs, hs, openRes_openι, openRes_openι])
    obtain ⟨τ', hτ', -⟩ := F'.existsUnique_translation
      (openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ s' y)
      (openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ s' z)
      (by rw [Category.assoc, Category.assoc, hs', hs', openRes_openι, openRes_openι])
    refine ⟨τ, hτ, ?_⟩
    have h : openRes (inf_le_left : U y ⊓ U z ≤ U y) ≫ ρ y * τ =
        τ' * openRes (inf_le_right : U y ⊓ U z ≤ U z) ≫ ρ z := by
      refine eq_of_charFun_eq b fun i ↦ ?_
      let L := F.associatedBundle (FDComod.character k (b i))
      let L' := F'.associatedBundle (FDComod.character k (b i))
      have res : ∀ {V W : Y.left.Opens} (h : W ≤ V) (m : Γ(L, V)),
          (φ i).hom.app W (sectionRes L h m) = sectionRes L' h ((φ i).hom.app V m) := fun h m ↦
        ConcreteCategory.congr_hom ((φ i).hom.mapPresheaf.naturality (homOfLE h).op) m
      rw [map_mul, map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply, charFun_openRes,
        charFun_openRes, hρ, hρ]
      have e := congrArg ((φ i).hom.app _) (sectionRes_sectionFrame F (hs y) (hs z) hτ (b i))
      have e' := sectionRes_sectionFrame F' (hs' y) (hs' z) hτ' (b i)
      rw [Hom.app_smul, res, res, hφ, hφ, sectionRes_smul, sectionRes_smul, e',
        ← mul_smul, ← mul_smul] at e
      refine (mul_comm _ _).trans ((isTrivializingSection_sectionFrame F' (hs' y) (b i) _
        inf_le_left).1 e.symm |>.trans (mul_comm _ _))
    simp only [σ, comp_lift_assoc]
    rw [← F'.action.act_mul, h, F'.action.act_mul, hτ']
  have hagree : FramesAgree (G := scheme k M) s σ := fun y z Z p q hpq g hg ↦ by
    have hp : ∀ x : Z.left, (p ≫ openι (U y)).left x ∈ U y ⊓ U z := fun x ↦ by
      refine ⟨(p.left x).2, ?_⟩
      rw [hpq]
      exact (q.left x).2
    obtain ⟨w, hw, -⟩ := openOver_lift (U y ⊓ U z) (p ≫ openι (U y)) (Set.range_subset_iff.2 hp)
    obtain ⟨τ, hτ, hτ'⟩ := key y z
    have hp' : p = w ≫ openRes inf_le_left :=
      openι_cancel (by rw [Category.assoc, openRes_openι, hw])
    have hq' : q = w ≫ openRes inf_le_right :=
      openι_cancel (by rw [Category.assoc, openRes_openι, hw, hpq])
    subst hp' hq'
    have hg' : g = w ≫ τ := by
      refine (F.existsUnique_translation ((w ≫ openRes inf_le_left) ≫ s y)
        ((w ≫ openRes inf_le_right) ≫ s z) ?_).unique hg ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hs, hs, openRes_openι,
          openRes_openι]
      · rw [Category.assoc, Category.assoc, ← hτ, ← comp_lift_assoc]
    subst hg'
    rw [Category.assoc, Category.assoc, ← hτ', ← comp_lift_assoc]
    rfl
  obtain ⟨e, he, he', -⟩ := exists_iso_of_frames F.isPullback F'.isPullback hU hs hσ hagree
  exact ⟨SchemeTorsor.isoMk e he he'⟩

/-- **Torsors of a split torus with isomorphic lines are isomorphic.** -/
theorem nonempty_iso_of_lines [IsLocallyNoetherian Y.left] {F F' : SchemeTorsor (scheme k M) Y}
    (φ : ∀ i, F.associatedBundle (FDComod.character k (b i)) ≅
      F'.associatedBundle (FDComod.character k (b i))) : Nonempty (F ≅ F') := by
  have : Module.Free ℤ M := Module.Free.of_basis b
  choose U₀ hU₀ s₀ hs₀ using exists_local_sections F
  choose U₁ hU₁ s₁ hs₁ using exists_local_sections F'
  exact nonempty_iso_of_sections b φ (U := fun y ↦ U₀ y ⊓ U₁ y)
    (IsOpenCover.mk (eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hU₀ y, hU₁ y⟩))
    (s := fun y ↦ openRes inf_le_left ≫ s₀ y) (s' := fun y ↦ openRes inf_le_right ≫ s₁ y)
    (fun y ↦ by rw [Category.assoc, hs₀, openRes_openι])
    fun y ↦ by rw [Category.assoc, hs₁, openRes_openι]

end SplitTorus

end AlgebraicGeometry

namespace LanglandsStatement

open HopfAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} {C : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian C.left]

/-- The push-out of a line along the sum of the positive coroots is unique up to isomorphism. -/
theorem IsRhoTorsor.nonempty_iso {θ : C.left.Modules} {F F' : SchemeTorsor P.torusGroup C}
    (hF : IsRhoTorsor P θ F) (hF' : IsRhoTorsor P θ F') : Nonempty (F ≅ F') :=
  SplitTorus.nonempty_iso_of_lines (Module.Free.chooseBasis ℤ X)
    fun _ ↦ (hF _).some ≪≫ (hF' _).some.symm

end LanglandsStatement

end
