/-
Two twists of the quantum group at a root of unity differ by a group-like element.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Evaluation
import Canon.Lemmas.StatementNotions.SmallHopf.PairRep

/-!
# Two twists at a root of unity

Let `q` be a root of unity.  The twist of the braiding of the R-matrix is the identity on the
objects on which the small quantum group acts by the counit.  Every other twist with this property
differs from it by a group-like element of the small quantum group, so by an element of finite
order.

## Main results

* `StatementNotions.SmallHopf.braidTwist_app_eq_id`: the twist on these objects.
* `StatementNotions.SmallHopf.exists_isGroupLikeElem`: the group-like element.
* `StatementNotions.SmallHopf.exists_pow_eq_one`: it has finite order.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety

noncomputable section

namespace StatementNotions.SmallHopf

/-- Some power of a group-like element of a finite-dimensional Hopf algebra is one. -/
theorem exists_pow_eq_one {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
    {h : H} (hh : IsGroupLikeElem k h) : ∃ n : ℕ, n ≠ 0 ∧ h ^ n = 1 := by
  have : Finite (GroupLike k H) := (linearIndep_groupLikeVal (R := k) (A := H)).finite
  obtain ⟨n, hn, h1⟩ := (isOfFinOrder_of_finite (⟨h, hh⟩ : GroupLike k H)).exists_pow_eq_one
  exact ⟨n, hn.ne', congrArg GroupLike.val h1⟩

/-- Two twists of a braided category differ by a monoidal automorphism of the identity. -/
theorem comp_inv_app_tensor {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {t θ : 𝟭 C ≅ 𝟭 C} (ht : TensorCat.IsTwist t) (hθ : TensorCat.IsTwist θ) (X Y : C) :
    t.hom.app (X ⊗ Y) ≫ θ.inv.app (X ⊗ Y) =
      (t.hom.app X ≫ θ.inv.app X) ⊗ₘ (t.hom.app Y ≫ θ.inv.app Y) := by
  let u (Z : C) : Z ⟶ Z := t.hom.app Z ≫ θ.inv.app Z
  let v (Z : C) : Z ⟶ Z := θ.hom.app Z
  have h (Z : C) : u Z ≫ v Z = t.hom.app Z := by
    simp only [u, v, Category.assoc, θ.inv_hom_id_app, Category.comp_id]
  refine (cancel_mono (θ.hom.app (X ⊗ Y))).1 ((h _).trans ((ht X Y).trans ?_))
  refine Eq.trans ?_ (congrArg ((u X ⊗ₘ u Y) ≫ ·) (hθ X Y)).symm
  rw [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
    ← h, ← h, tensorHom_comp_tensorHom]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  [hq : Fact (G.IsFrobeniusOrder q)]

/-- The twist of an object on which the small quantum group acts by the counit is the identity. -/
theorem braidTwist_app_eq_id (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {V : FreeLusztigRep G ℂ q} (hV : V.obj.smallInvariants = ⊤) :
    (braidTwist D).hom.app V = 𝟙 V := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have hd : drinfeldOperator D V = 1 := by
    unfold drinfeldOperator
    rw [rMatrix_eq_one_left hq.1 hD hV]
    refine LinearMap.ext fun v => (Module.evalEquiv ℂ V.obj.V).injective (LinearMap.ext fun f => ?_)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact contractLeft_apply f v
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (V.obj.linearMap_ext fun x v hv => ?_))
  have h1 := drinfeldOperator_braidTwist D V hv
  rw [hd] at h1
  refine h1.trans ?_
  rcases eq_or_ne v 0 with rfl | h0
  · exact (smul_zero _).trans (map_zero _).symm
  obtain ⟨z, rfl⟩ := LusztigRep.exists_eq_nsmul_of_mem_smallInvariants
    (hV ▸ Submodule.mem_top) hv h0
  rw [hD, Units.val_one, one_smul]
  rfl

/-- **Two twists** that agree on the objects on which the small quantum group acts by the counit
differ by a group-like element of the small quantum group. -/
theorem exists_isGroupLikeElem (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {t : 𝟭 (FreeLusztigRep G ℂ q) ≅ 𝟭 (FreeLusztigRep G ℂ q)}
    (ht : letI := braided (isRMatrixFamily_rFamily D); TensorCat.IsTwist t)
    (h1 : ∀ V : FreeLusztigRep G ℂ q, V.obj.smallInvariants = ⊤ → t.hom.app V = 𝟙 V) :
    ∃ h : SmallHopf G q, IsGroupLikeElem ℂ h ∧ ∀ V : FreeLusztigRep G ℂ q,
      (t.hom.app V).hom.1 = ((braidTwist D).hom.app V).hom.1 ∘ₗ rep V h := by
  let _ := braided (isRMatrixFamily_rFamily D)
  have hθ : TensorCat.IsTwist (braidTwist D) :=
    FreeLusztigRep.isTwist_twist (0 : Λ →+ ZMod 2) fun _ => rfl
  let x : 𝟭 (FreeLusztigRep G ℂ q) ≅ 𝟭 (FreeLusztigRep G ℂ q) := t ≪≫ (braidTwist D).symm
  let X (V : FreeLusztigRep G ℂ q) : Module.End ℂ V.obj.V := (x.hom.app V).hom.1
  have hXt (V W : FreeLusztigRep G ℂ q) : X (V ⊗ W) = TensorProduct.map (X V) (X W) :=
    congrArg (fun f : V ⊗ W ⟶ V ⊗ W => f.hom.1) (comp_inv_app_tensor ht hθ V W)
  have hX1 {V : FreeLusztigRep G ℂ q} (hV : V.obj.smallInvariants = ⊤) : X V = 1 := by
    have h2 : x.hom.app V ≫ (braidTwist D).hom.app V = 𝟙 V := by
      simp [x, h1 V hV]
    rw [braidTwist_app_eq_id hD hV] at h2
    exact congrArg (fun f : V ⟶ V => f.hom.1) ((Category.comp_id _).symm.trans h2)
  obtain ⟨m, hm⟩ := exists_forall_map_rep_eq (fun V => X V ⊗ₜ[ℂ] (1 : ℂ)) (fun {V W} f => by
    have h : f.hom.1 ∘ₗ X V = X W ∘ₗ f.hom.1 :=
      congrArg (fun g : V ⟶ W => g.hom.1) (x.hom.naturality f).symm
    exact congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) h) fun F _ V => by
      have h := hXt (IsFrobeniusMap.pullFree hq.1 F) V
      rw [hX1 (IsFrobeniusMap.smallInvariants_pullFree hq.1 F)] at h
      exact congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) h
  obtain ⟨h, rfl⟩ := (TensorProduct.rid ℂ (SmallHopf G q)).symm.surjective m
  have hh (V : FreeLusztigRep G ℂ q) : rep V h = X V := by
    simpa using congrArg (TensorProduct.rid ℂ _) (hm V)
  refine ⟨h, ⟨?_, ?_⟩, fun V => ?_⟩
  · have h2 : (𝟙_ (FreeLusztigRep G ℂ q)).obj.smallInvariants = ⊤ :=
      eq_top_iff.2 fun c _ a ha => SmallImage.trivial_rho_eq ha c
    have h3 := rep_apply_of_mem_smallInvariants (V := 𝟙_ (FreeLusztigRep G ℂ q)) (v := (1 : ℂ))
      (h2 ▸ Submodule.mem_top) h
    rw [hh, hX1 h2] at h3
    exact (Eq.trans (b := Coalgebra.counit (R := ℂ) h * 1) h3 (mul_one _)).symm
  · obtain ⟨P, hP⟩ := exists_injective_rep hq.1
    refine pairRep_injective hP hP ?_
    have h2 : pairRep (rep P) (rep P) (Coalgebra.comul h) = rep (P ⊗ P) h :=
      (DFunLike.congr_fun (rep_tensorObj P P) h).symm
    rw [h2, hh, hXt, ← hh]
    rfl
  · rw [hh]
    exact congrArg (fun f : V ⟶ V => f.hom.1)
      (show t.hom.app V = x.hom.app V ≫ (braidTwist D).hom.app V by simp [x])

end StatementNotions.SmallHopf

end
