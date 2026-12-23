/-
The braiding of graded vector spaces given by an abelian 3-cocycle.
-/
import Canon.Lemmas.TensorCat.VecG.GradedSpace
import Canon.TensorCat.AbelianCocycleCategory

/-!
# The braided category of graded vector spaces of an abelian 3-cocycle

Let `(ω, c)` be an abelian 3-cocycle of an abelian group `G` with values in the units of a field
`k`.  The finite-dimensional `G`-graded vector spaces with associator `ω` are braided: the braiding
takes `v ⊗ w` to `c g h` times `w ⊗ v` for elements `v`, `w` of degrees `g`, `h`.  The category
`TensorCat.AbelianCocycleCategory k (ω, c)` is equivalent to this braided category.

## Main results

* `TensorCat.GradedSpace.braidedCategory`: the braiding of graded vector spaces.
* `TensorCat.AbelianCocycleCategory.exists_isEquivalence_braided`: the equivalence, which is linear
  and braided.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct groupCohomology

noncomputable section

namespace TensorCat

variable {k : Type u} [Field k] {G : Type v} [CommGroup G]

namespace GradedSpace

section Scalars

variable {ω : mulCocycles₃ G kˣ} {V W U X Y Z : GradedSpace k ω}

/-- The linear map that takes `v ⊗ w` to `c g h` times `w ⊗ v` for elements `v`, `w` of degrees `g`,
`h`. -/
def flipMap (c : G → G → kˣ) (V W : GradedSpace k ω) :
    V.carrier ⊗[k] W.carrier →ₗ[k] W.carrier ⊗[k] V.carrier :=
  TensorProduct.lift (V.desc fun g => (TensorProduct.mk k W.carrier V.carrier).flip.compl₁₂
    (V.piece g).subtype (scaleEquiv (c g) W).toLinearMap)

theorem flipMap_tmul (c : G → G → kˣ) {g h : G} {v : V.carrier} (hv : v ∈ V.piece g)
    {w : W.carrier} (hw : w ∈ W.piece h) : flipMap c V W (v ⊗ₜ w) = (c g h : k) • w ⊗ₜ v := by
  rw [flipMap, TensorProduct.lift.tmul, desc_of_mem _ hv]
  exact (congrArg (· ⊗ₜ v) (scaleEquiv_of_mem (c g) hw)).trans (smul_tmul' _ _ _).symm

theorem flipMap_comp_flipMap {c d : G → G → kˣ} (h : ∀ g h, c g h * d h g = 1) :
    flipMap d W V ∘ₗ flipMap c V W = LinearMap.id :=
  tensor_ext fun g g' v hv w hw => by
    rw [LinearMap.comp_apply, flipMap_tmul c hv hw, map_smul, flipMap_tmul d hw hv, smul_smul,
      ← Units.val_mul, h, Units.val_one, one_smul, LinearMap.id_apply]

/-- The isomorphism `V ⊗ W ≅ W ⊗ V` that takes `v ⊗ w` to `c g h` times `w ⊗ v` for elements `v`,
`w` of degrees `g`, `h`. -/
def braidingIso (c : G → G → kˣ) (V W : GradedSpace k ω) : V ⊗ W ≅ W ⊗ V :=
  isoMk (V := tensorObj V W) (W := tensorObj W V)
    (LinearEquiv.ofLinearMap (flipMap c V W) (flipMap (fun g h => (c h g)⁻¹) W V)
      (flipMap_comp_flipMap fun _ _ => inv_mul_cancel _)
      (flipMap_comp_flipMap fun _ _ => mul_inv_cancel _)) fun _ _ ht =>
    apply_mem_of_tmul (flipMap c V W) (fun g h hn v hv w hw => by
      rw [flipMap_tmul c hv hw]
      exact Submodule.smul_mem _ _ (tmul_mem (by rw [← hn, mul_comm]) hw hv)) ht

theorem braidingIso_tmul (c : G → G → kˣ) {g h : G} {v : V.carrier} (hv : v ∈ V.piece g)
    {w : W.carrier} (hw : w ∈ W.piece h) :
    (braidingIso c V W).hom.toLinearMap (v ⊗ₜ w) = (c g h : k) • w ⊗ₜ v :=
  flipMap_tmul c hv hw

theorem braidingIso_naturality (c : G → G → kˣ) (f : V ⟶ X) (g : W ⟶ Y) :
    (f ⊗ₘ g) ≫ (braidingIso c X Y).hom = (braidingIso c V W).hom ≫ (g ⊗ₘ f) :=
  hom_ext (tensor_ext fun i j v hv w hw =>
    (braidingIso_tmul c (f.mem i v hv) (g.mem j w hw)).trans
      ((congrArg (g ⊗ₘ f).toLinearMap (braidingIso_tmul c hv hw)).trans (map_smul _ _ _)).symm)

theorem associator_inv_tmul {g h m : G} {v : V.carrier} (hv : v ∈ V.piece g) {w : W.carrier}
    (hw : w ∈ W.piece h) {u : U.carrier} (hu : u ∈ U.piece m) :
    (α_ V W U).inv.toLinearMap (v ⊗ₜ (w ⊗ₜ u)) = ((ω.1 g h m)⁻¹ : kˣ).1 • (v ⊗ₜ w) ⊗ₜ u := by
  refine (assocEquiv V W U).symm_apply_eq.2 ?_
  rw [map_smul, assocEquiv_tmul hv hw hu, smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul]

theorem braidingIso_hexagon_forward {c : G → G → kˣ} (h : IsAbelianMulCocycle₃ ω.1 c) :
    (α_ V W U).hom ≫ (braidingIso c V (W ⊗ U)).hom ≫ (α_ W U V).hom =
      (braidingIso c V W).hom ▷ U ≫ (α_ W V U).hom ≫ W ◁ (braidingIso c V U).hom := by
  refine hom_ext (tensor_ext₃ fun a b d v hv w hw u hu => ?_)
  let L₁ := (braidingIso c V (W ⊗ U)).hom.toLinearMap
  let L₂ := (α_ W U V).hom.toLinearMap
  let M₁ := ((braidingIso c V W).hom ▷ U).toLinearMap
  let M₂ := (α_ W V U).hom.toLinearMap
  let M₃ := (W ◁ (braidingIso c V U).hom).toLinearMap
  have e₁ : L₁ (v ⊗ₜ (w ⊗ₜ u)) = (c a (b * d) : k) • (w ⊗ₜ u) ⊗ₜ v :=
    braidingIso_tmul c hv (tmul_mem rfl hw hu)
  have e₂ : L₂ ((w ⊗ₜ u) ⊗ₜ v) = (ω.1 b d a : k) • w ⊗ₜ (u ⊗ₜ v) := assocEquiv_tmul hw hu hv
  have f₁ : M₁ ((v ⊗ₜ w) ⊗ₜ u) = (c a b : k) • (w ⊗ₜ v) ⊗ₜ u :=
    (congrArg (· ⊗ₜ u) (braidingIso_tmul c hv hw)).trans (smul_tmul' _ _ _).symm
  have f₂ : M₂ ((w ⊗ₜ v) ⊗ₜ u) = (ω.1 b a d : k) • w ⊗ₜ (v ⊗ₜ u) := assocEquiv_tmul hw hv hu
  have f₃ : M₃ (w ⊗ₜ (v ⊗ₜ u)) = (c a d : k) • w ⊗ₜ (u ⊗ₜ v) :=
    (congrArg (w ⊗ₜ ·) (braidingIso_tmul c hv hu)).trans (tmul_smul _ _ _)
  refine (congrArg (fun t => L₂ (L₁ t)) (assocEquiv_tmul hv hw hu)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => M₃ (M₂ t)) f₁).symm
  simp only [map_smul]
  rw [e₁, f₂, map_smul, map_smul, e₂, f₃, smul_smul, smul_smul, smul_smul, smul_smul]
  have h' := congrArg Units.val (h.2.1 a b d)
  simp only [Units.val_mul] at h'
  exact congrArg (· • _) (by linear_combination h')

theorem braidingIso_hexagon_reverse {c : G → G → kˣ} (h : IsAbelianMulCocycle₃ ω.1 c) :
    (α_ V W U).inv ≫ (braidingIso c (V ⊗ W) U).hom ≫ (α_ U V W).inv =
      V ◁ (braidingIso c W U).hom ≫ (α_ V U W).inv ≫ (braidingIso c V U).hom ▷ W := by
  refine hom_ext (TensorProduct.ext (linearMap_ext fun a v hv =>
    tensor_ext fun b d w hw u hu => ?_))
  let L₁ := (braidingIso c (V ⊗ W) U).hom.toLinearMap
  let L₂ := (α_ U V W).inv.toLinearMap
  let M₁ := (V ◁ (braidingIso c W U).hom).toLinearMap
  let M₂ := (α_ V U W).inv.toLinearMap
  let M₃ := ((braidingIso c V U).hom ▷ W).toLinearMap
  have e₁ : L₁ ((v ⊗ₜ w) ⊗ₜ u) = (c (a * b) d : k) • u ⊗ₜ (v ⊗ₜ w) :=
    braidingIso_tmul c (tmul_mem rfl hv hw) hu
  have e₂ : L₂ (u ⊗ₜ (v ⊗ₜ w)) = ((ω.1 d a b)⁻¹ : kˣ).1 • (u ⊗ₜ v) ⊗ₜ w :=
    associator_inv_tmul hu hv hw
  have f₁ : M₁ (v ⊗ₜ (w ⊗ₜ u)) = (c b d : k) • v ⊗ₜ (u ⊗ₜ w) :=
    (congrArg (v ⊗ₜ ·) (braidingIso_tmul c hw hu)).trans (tmul_smul _ _ _)
  have f₂ : M₂ (v ⊗ₜ (u ⊗ₜ w)) = ((ω.1 a d b)⁻¹ : kˣ).1 • (v ⊗ₜ u) ⊗ₜ w :=
    associator_inv_tmul hv hu hw
  have f₃ : M₃ ((v ⊗ₜ u) ⊗ₜ w) = (c a d : k) • (u ⊗ₜ v) ⊗ₜ w :=
    (congrArg (· ⊗ₜ w) (braidingIso_tmul c hv hu)).trans (smul_tmul' _ _ _).symm
  refine (congrArg (fun t => L₂ (L₁ t)) (associator_inv_tmul hv hw hu)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => M₃ (M₂ t)) f₁).symm
  simp only [map_smul]
  rw [e₁, f₂, map_smul, map_smul, e₂, f₃, smul_smul, smul_smul, smul_smul, smul_smul]
  have h' := congrArg Units.val (h.2.2 a b d)
  simp only [Units.val_mul] at h'
  exact congrArg (· • _) (by linear_combination h')

end Scalars

/-- **The braided category of graded vector spaces** of the abelian 3-cocycle `ζ = (ω, c)`: the
braiding takes `v ⊗ w` to `c g h` times `w ⊗ v` for elements `v`, `w` of degrees `g`, `h`. -/
instance braidedCategory (ζ : mulAbelianCocycles₃ G kˣ) :
    BraidedCategory (GradedSpace k (mulAbelianCocycles₃.toCocycle ζ)) where
  braiding := braidingIso ζ.1.2
  braiding_naturality_right X _ _ f := braidingIso_naturality ζ.1.2 (𝟙 X) f
  braiding_naturality_left f Z := braidingIso_naturality ζ.1.2 f (𝟙 Z)
  hexagon_forward _ _ _ := braidingIso_hexagon_forward ζ.2
  hexagon_reverse _ _ _ := braidingIso_hexagon_reverse ζ.2

end GradedSpace

namespace AbelianCocycleCategory

variable (ζ : mulAbelianCocycles₃ G kˣ)

/-- The equivalence from the matrix model to graded vector spaces is braided. -/
instance toGradedSpaceBraided :
    (VecG.toGradedSpace (ω := mulAbelianCocycles₃.toCocycle ζ)).Braided where
  braided X Y := by
    refine VecG.tensor_hom_ext fun i j => ?_
    let L := (VecG.toGradedSpace.map (β_ X Y).hom).toLinearMap
    let M := (VecG.tensorIso Y X).hom.toLinearMap
    refine (congrArg L (VecG.tensorIso_single X Y i j)).trans
      ((VecG.toGradedSpace_map_mono _ (VecG.degPreserving_prodComm X Y) _ _).trans ?_)
    exact ((congrArg M (GradedSpace.braidingIso_tmul ζ.1.2 (VecG.single_mem X i 1)
      (VecG.single_mem Y j 1))).trans ((map_smul M _ _).trans
        (congrArg _ (VecG.tensorIso_single Y X j i)))).symm

/-- **The category of an abelian 3-cocycle** `ζ = (ω, c)` is equivalent to the braided category of
finite-dimensional graded vector spaces, whose associator is `ω` and whose braiding takes `v ⊗ w` to
`c g h` times `w ⊗ v` for elements `v`, `w` of degrees `g`, `h`.  The equivalence is linear and
braided, and it takes the object `δ_g` to a line of degree `g`. -/
theorem exists_isEquivalence_braided :
    ∃ (F : AbelianCocycleCategory k ζ ⥤ GradedSpace k (mulAbelianCocycles₃.toCocycle ζ))
      (_ : F.Braided) (_ : F.Additive), F.IsEquivalence ∧ F.Linear k ∧ ∀ g,
        (F.obj (delta ζ g)).piece g = ⊤ ∧ Module.finrank k (F.obj (delta ζ g)).carrier = 1 := by
  have h : ∃ (F : VecG k (mulAbelianCocycles₃.toCocycle ζ) ⥤
      GradedSpace k (mulAbelianCocycles₃.toCocycle ζ)) (_ : F.Braided) (_ : F.Additive),
      F.IsEquivalence ∧ F.Linear k ∧ ∀ g, (F.obj (.single k _ g)).piece g = ⊤ ∧
        Module.finrank k (F.obj (.single k _ g)).carrier = 1 :=
    ⟨VecG.toGradedSpace, inferInstance, inferInstance, VecG.toGradedSpace_isEquivalence,
      inferInstance, fun g => ⟨Submodule.eq_top_iff'.2 fun _ _ h => absurd rfl h,
        Module.finrank_fintype_fun_eq_card k⟩⟩
  exact h

end AbelianCocycleCategory

end TensorCat
