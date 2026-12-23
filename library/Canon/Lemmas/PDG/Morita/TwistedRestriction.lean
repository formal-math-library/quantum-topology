import Canon.Lemmas.CategoryTheory.Localization.LeftDerivedOfResolution
import Canon.Lemmas.PDG.Derived.Acyclic
import Canon.Lemmas.PDG.Derived.ConeCompact
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Morita.K0
import Canon.Lemmas.PDG.Morita.TensorComm

/-!
# The derived twisted restriction out of a Morita trivial algebra

When tensoring with a generator `P` is an equivalence with the derived category of the ground
ring, resolving by `P ⊗ maps -` gives a derived twisted restriction that turns tensoring with `P`
into tensoring with the twisted restriction of `P`
(`PDG.MatrixFrame.Generator.exists_isDerivedTwistedRestriction`). When the derived category is
zero a derived twisted restriction exists too, and restriction has a left adjoint
(`PDG.exists_isDerivedTwistedRestriction_of_d_eq_one`,
`PDG.exists_leftAdjoint_restrictDerived_of_d_eq_one`).
-/

noncomputable section

open CategoryTheory Limits TensorProduct

namespace PDG

universe u

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
  {A A' B : Alg k p δ}

namespace Mod

omit [Fact p.Prime] [CharP k p] in
/-- An isomorphism is a quasi-isomorphism. -/
theorem isQuasiIso_hom {M N : Mod A} (e : M ≅ N) : IsQuasiIso e.hom :=
  ⟨Hom.base e.inv, e.inv.map_mem, e.inv.map_d,
    IsNullHomotopic.zero.congr fun m =>
      (sub_eq_zero.2 (congrArg (fun f : M ⟶ M => f.toLinearMap m) e.hom_inv_id)).symm,
    IsNullHomotopic.zero.congr fun m =>
      (sub_eq_zero.2 (congrArg (fun f : N ⟶ N => f.toLinearMap m) e.inv_hom_id)).symm⟩

/-- A shift of the first factor is a shift of the tensor product. -/
def shiftTensorIso (P : Mod A) (V : Mod B) (t : ℤ) :
    (P.shift t).tensorMod V ≅ (P.tensorMod V).shift t :=
  have h (n : ℤ) : Submodule.tensorGrading (P.shift t).grading V.grading n =
      Submodule.tensorGrading P.grading V.grading (n - t) := by
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · refine Submodule.tensorGrading_induction
        (p := fun x => x ∈ Submodule.tensorGrading P.grading V.grading (n - t))
        (zero_mem _) (fun i j hij v hv w hw => ?_) (fun _ _ => add_mem)
        (fun c _ => Submodule.smul_mem _ c) hx
      rw [← hij, ← sub_add_eq_add_sub]
      exact Submodule.tmul_mem_tensorGrading hv hw
    · refine Submodule.tensorGrading_induction
        (p := fun x => x ∈ Submodule.tensorGrading (P.shift t).grading V.grading n)
        (zero_mem _) (fun i j hij v hv w hw => ?_) (fun _ _ => add_mem)
        (fun c _ => Submodule.smul_mem _ c) hx
      rw [show n = i + t + j by omega]
      refine Submodule.tmul_mem_tensorGrading ?_ hw
      change v ∈ P.grading (i + t - t)
      rwa [add_sub_cancel_right]
  { hom := ⟨LinearMap.id, fun n x hx => (h n).le hx, fun _ => rfl⟩
    inv := ⟨LinearMap.id, fun n x hx => (h n).ge hx, fun _ => rfl⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }

end Mod

/-- A module with trivial carrier is a zero object of the derived category. -/
theorem isZero_toDerived_of_subsingleton (M : Mod A) [Subsingleton M.carrier] :
    IsZero (toDerived M) :=
  Functor.map_isZero (toHomotopy A ⋙ derivedQ A)
    ((IsZero.iff_id_eq_zero M).2 (Mod.hom_ext fun _ => Subsingleton.elim _ _))

/-- A zero object of the derived category is compact and has the class zero. -/
theorem exists_of_eq_zero_of_isZero {X : DerivedCategory A} (hX : IsZero X) :
    ∃ h : IsCompact.{u} X, GrothendieckGroup.of X h = 0 := by
  have := hasCoproducts_derivedCategory (A := A)
  let M₀ : Mod A := (Mod.regular A).trunc 0 p.zero_le
  let e := (isZero_toDerived_of_subsingleton M₀).iso hX
  exact ⟨(IsCompact.of_subsingleton M₀).of_iso e, (GrothendieckGroup.of_eq_of_iso _
    (IsCompact.of_subsingleton M₀) e.symm).trans (GrothendieckGroup.of_eq_zero_of_subsingleton _ _)⟩

namespace MatrixFrame.Generator

variable {D : MatrixFrame A} (G : Generator D)
  (hB : Function.Bijective (algebraMap k B.carrier)) (hG : G.IsUnital)
  (hcard : (Fintype.card D.ι : k) ≠ 0) (φ : AlgHom A' A) {c : A.carrier} (hc : IsTwist φ c)

include hB hG hcard in
/-- The derived twisted restriction exists, and turns tensoring with the generator into tensoring
with the twisted restriction of the generator. -/
theorem exists_isDerivedTwistedRestriction :
    ∃ XRes : DerivedCategory A ⥤ DerivedCategory A', IsDerivedTwistedRestriction φ hc XRes ∧
      Nonempty (G.P.derivedTensor (B := B) ⋙ XRes ≅
        (G.P.twistedRestrict φ c hc).derivedTensor) := by
  let F' := Localization.lift (D.homotopyMaps hB ⋙ derivedQ B) (homotopyMaps_inverts hB hcard)
    (derivedQ A)
  let T := (G.P.twistedRestrict φ c hc).derivedTensor (B := B)
  have sqT : CatCommSq (G.P.homotopyTensor (B := B)) (derivedQ B) (derivedQ A) G.P.derivedTensor :=
    ⟨(Localization.fac (G.P.homotopyTensor ⋙ derivedQ A) G.P.homotopyTensor_inverts
      (derivedQ B)).symm⟩
  have sqF : CatCommSq (D.homotopyMaps hB) (derivedQ A) (derivedQ B) F' :=
    ⟨(Localization.fac (D.homotopyMaps hB ⋙ derivedQ B) (homotopyMaps_inverts hB hcard)
      (derivedQ A)).symm⟩
  let adj : G.P.homotopyTensor ⊣ D.homotopyMaps hB :=
    (G.adjunction hB).quotient (homotopic B) (homotopic A)
      (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (G.P.homotopic_tensorFunctor h))
      (fun _ _ _ _ h => (functor_map_eq_iff _ _).2 (D.homotopic_mapsFunctor hB h))
  have hunit : IsIso (adj.localization (derivedQ B) (quasiIso B) (derivedQ A) (quasiIso A)
      G.P.derivedTensor F').unit :=
    adj.isIso_localization_unit _ _ _ _ _ _ fun X => ⟨_, G.isQuasiIso_unit X.as hB hG, rfl⟩
  let F : HomotopyCategory A ⥤ DerivedCategory A' := PDG.twistedBimoduleTensorHomotopy φ hc ⋙ derivedQ A'
  let j : G.P.homotopyTensor (B := B) ⋙ F ≅ derivedQ B ⋙ T :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (G.P.homotopyTensorTwistedRestrictIso φ hc) (derivedQ A') ≪≫
        (Localization.fac _ (G.P.twistedRestrict φ c hc).homotopyTensor_inverts (derivedQ B)).symm
  let e : derivedQ A ⋙ F' ⋙ T ≅ (D.homotopyMaps hB ⋙ G.P.homotopyTensor) ⋙ F :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Localization.fac _ (homotopyMaps_inverts hB hcard) _) T ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ j.symm ≪≫
          (Functor.associator _ _ _).symm
  refine ⟨F' ⋙ T, ⟨e.hom ≫ Functor.whiskerRight adj.counit F, ?_⟩,
    ⟨(Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (@asIso _ _ _ _ _ hunit).symm T ≪≫ Functor.leftUnitor T⟩⟩
  refine Functor.isLeftDerivedFunctor_of_resolution (derivedQ A) (quasiIso A) adj.counit
    (fun X => ⟨_, G.isQuasiIso_counit hB hG X.as, rfl⟩) (fun X => ?_) _ e
  set V := (D.homotopyMaps hB).obj X
  have h1 : IsIso (F.map (G.P.homotopyTensor.map (adj.unit.app V))) := by
    have : IsIso ((derivedQ B ⋙ T).map (adj.unit.app V)) := by
      have := Localization.inverts (derivedQ B) (quasiIso B) (adj.unit.app V)
        ⟨_, G.isQuasiIso_unit V.as hB hG, rfl⟩
      rw [Functor.comp_map]
      infer_instance
    exact (NatIso.isIso_map_iff j (adj.unit.app V)).2 this
  have h2 := congrArg F.map (adj.left_triangle_components V)
  rw [F.map_comp, F.map_id] at h2
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h1 (IsIso.id _) h2

end MatrixFrame.Generator

variable (φ : AlgHom A' A) {c : A.carrier} (hc : IsTwist φ c) {b : A.carrier}

/-- If the algebra has an element `b` of degree `-δ` with `∂ b = 1`, the derived twisted
restriction exists and all its values are zero. -/
theorem exists_isDerivedTwistedRestriction_of_d_eq_one (hb : b ∈ A.grading (-δ))
    (hb1 : A.d b = 1) :
    ∃ XRes : DerivedCategory A ⥤ DerivedCategory A', IsDerivedTwistedRestriction φ hc XRes ∧
      ∀ X, IsZero (XRes.obj X) := by
  let M₀ : Mod A := (Mod.regular A).trunc 0 p.zero_le
  have : Subsingleton M₀.carrier := inferInstance
  have := hasCoproducts_derivedCategory (A := A')
  let R : HomotopyCategory A ⥤ HomotopyCategory A :=
    (Functor.const _).obj ((toHomotopy A).obj M₀)
  let ε : R ⟶ 𝟭 (HomotopyCategory A) :=
    { app := fun _ => 0
      naturality := fun _ _ _ => comp_zero.trans zero_comp.symm }
  have hzero : ∀ {M : Mod A}, IsQuasiIso (0 : M₀ ⟶ M) := fun {M} =>
    ⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero M₀.d).symm,
      IsNullHomotopic.zero.congr fun m => Subsingleton.elim _ _,
      (isNullHomotopic_id_of_d_eq_one hb hb1 M).neg.congr fun m => by simp⟩
  let F : HomotopyCategory A ⥤ DerivedCategory A' := PDG.twistedBimoduleTensorHomotopy φ hc ⋙ derivedQ A'
  let e : derivedQ A ⋙ (Functor.const _).obj (toDerived (M₀.twistedRestrict φ c hc)) ≅ R ⋙ F :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => (Category.comp_id _).trans
      ((F.map_id _).symm.trans (Category.id_comp _).symm)
  refine ⟨(Functor.const _).obj (toDerived (M₀.twistedRestrict φ c hc)),
    ⟨e.hom ≫ Functor.whiskerRight ε F, ?_⟩,
    fun _ => ?_⟩
  · refine Functor.isLeftDerivedFunctor_of_resolution (derivedQ A) (quasiIso A) ε
      (fun X => ⟨0, hzero, (toHomotopy A).map_zero M₀ X.as⟩) (fun X => ?_) _ e
    have h0 : ε.app (R.obj X) = 𝟙 _ :=
      ((toHomotopy A).map_zero M₀ M₀).symm.trans
        ((congrArg _ (Mod.hom_ext fun m => Subsingleton.elim _ _)).trans
          ((toHomotopy A).map_id M₀))
    rw [h0, F.map_id]
    exact IsIso.id _
  · have : Subsingleton (M₀.twistedRestrict φ c hc).carrier := ‹Subsingleton M₀.carrier›
    exact isZero_toDerived_of_subsingleton _

variable [Fact (φ.toNonUnitalAlgHom 1 = 1)]

/-- If the algebra has an element `b` of degree `-δ` with `∂ b = 1`, restriction has a left
adjoint, which takes only compact values. -/
theorem exists_leftAdjoint_restrictDerived_of_d_eq_one (hb : b ∈ A.grading (-δ))
    (hb1 : A.d b = 1) :
    ∃ L : DerivedCategory A' ⥤ DerivedCategory A, Nonempty (L ⊣ restrictDerived φ) ∧
      ∀ X, IsCompact.{u} (L.obj X) := by
  let M₀ : Mod A := (Mod.regular A).trunc 0 p.zero_le
  have : Subsingleton M₀.carrier := inferInstance
  have := hasCoproducts_derivedCategory (A := A)
  have hA := isZero_of_d_eq_one hb hb1
  have : Subsingleton (M₀.twistedRestrict φ 0 (IsTwist.zero φ)).carrier :=
    ‹Subsingleton M₀.carrier›
  have hR : ∀ X, IsZero ((restrictDerived φ).obj X) := fun X =>
    IsZero.of_iso (isZero_toDerived_of_subsingleton _)
      ((restrictDerived φ).mapIso ((hA X).iso (hA (toDerived M₀))) ≪≫
        Mod.restrictDerivedIso φ M₀)
  obtain ⟨L, ⟨adj⟩⟩ :=
    isRightAdjoint_of_isZero (toDerived M₀) (restrictDerived φ) hA hR
  exact ⟨L, ⟨adj⟩, fun X => (IsCompact.of_subsingleton M₀).of_iso ((hA _).iso (hA _))⟩

end PDG
