/-
The lines of a 2-cocycle with values in hermitian lines as spaces of morphisms in the matrix
model of graded vector spaces.
-/
import Canon.Lemmas.GroupCohomology.HermitianLine
import Canon.Lemmas.TensorCat.SelfInverseTwist
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# The lines of a 2-cocycle as spaces of morphisms of `Vec_G^ω`

In `Vec_G^ω` the space of morphisms from `δ_{xy}` to `δ_x ⊗ δ_y` is a line, spanned by the
morphism `TensorCat.VecG.fusionHom x y` that sends the basis vector to the pair of basis
vectors, and the associator compares the two ways to split `δ_{xyz}` into three factors: they
differ by `ω x y z` (`TensorCat.VecG.fusionHom_assoc`).

The objects `δ_x` are simple and pairwise not isomorphic, every object is a finite direct sum
of them, `δ_1` is the unit object, `δ_x ⊗ δ_y` is isomorphic to `δ_{xy}` and `δ_{x⁻¹}` is dual
to `δ_x` (`TensorCat.VecG.exists_simple_objects`).

For a 2-cocycle `τ` on `G` with values in hermitian lines and a frame `k` of `τ`, take for `ω`
the inverse of the 3-cocycle of the frame. Sending the vector `k x y` of the frame to
`fusionHom x y` identifies the line `K x y` with the morphisms `δ_{xy} ⟶ δ_x ⊗ δ_y`, and
under these identifications the associator is given by `θ`
(`TensorCat.VecG.exists_lines_assoc`).
-/

namespace TensorCat

namespace VecG

open CategoryTheory MonoidalCategory groupCohomology

universe u v

section Simple

variable (k : Type u) [Field k] {G : Type v} [Group G] (ω : mulCocycles₃ G kˣ)

/-- In `Vec_G^ω` the objects `δ_x` have only scalar endomorphisms and no morphisms between
distinct ones, every object is a finite direct sum of them, the unit object is `δ_1`, the
product `δ_x ⊗ δ_y` is isomorphic to `δ_{xy}`, and the object `δ_{x⁻¹}` is dual to `δ_x`. -/
theorem exists_simple_objects :
    ∃ δ : G → VecG k ω,
      (∀ (x : G) (f : δ x ⟶ δ x), ∃ a : k, f = a • 𝟙 (δ x)) ∧
      (∀ x y : G, x ≠ y → ∀ f : δ x ⟶ δ y, f = 0) ∧
      (∀ W : VecG k ω, ∃ (n : ℕ) (idx : Fin n → G)
        (ι : ∀ j, δ (idx j) ⟶ W) (π : ∀ j, W ⟶ δ (idx j)),
        (∀ j, ι j ≫ π j = 𝟙 _) ∧ (∀ j j', j ≠ j' → ι j ≫ π j' = 0) ∧
          ∑ j, π j ≫ ι j = 𝟙 W) ∧
      Nonempty (𝟙_ (VecG k ω) ≅ δ 1) ∧
      (∀ x y : G, Nonempty (δ x ⊗ δ y ≅ δ (x * y))) ∧
      ∀ x : G, Nonempty (ExactPairing (δ x) (δ x⁻¹)) := by
  refine ⟨fun x => single k ω x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ f => ⟨_, single_hom_eq_smul_id f⟩
  · exact fun _ _ hxy f => single_hom_eq_zero hxy f
  · intro W
    refine ⟨Fintype.card W.ι, fun j => W.deg ((Fintype.equivFin W.ι).symm j),
      fun j => incl W ((Fintype.equivFin W.ι).symm j),
      fun j => proj W ((Fintype.equivFin W.ι).symm j), fun j => incl_proj W _,
      fun j j' h => incl_proj_of_ne W (fun h' => h ((Fintype.equivFin W.ι).symm.injective h')),
      ?_⟩
    rw [← proj_incl_total W]
    exact Equiv.sum_comp (Fintype.equivFin W.ι).symm fun i => proj W i ≫ incl W i
  · exact nonempty_unit_iso_single (k := k) (ω := ω)
  · exact fun x y => nonempty_single_tensor_single_iso (k := k) (ω := ω) x y
  · exact fun x => ⟨instExactPairing (single k ω x)⟩

end Simple

section Fusion

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The morphism from `δ_{xy}` to `δ_x ⊗ δ_y` that sends the basis vector to the pair of
basis vectors. -/
def fusionHom (x y : G) : single k ω (x * y) ⟶ single k ω x ⊗ single k ω y :=
  mono (X := single k ω (x * y)) (Y := single k ω x ⊗ single k ω y)
    (Equiv.prodPUnit PUnit).symm (fun _ => rfl) fun _ => 1

/-- The only matrix entry of the morphism `fusionHom x y` is `1`. -/
theorem mat_fusionHom (x y : G) (u : PUnit) (p : PUnit × PUnit) :
    mat (fusionHom (k := k) (ω := ω) x y) u p = 1 := rfl

/-- Every morphism from `δ_{xy}` to `δ_x ⊗ δ_y` is a multiple of `fusionHom x y`. -/
theorem hom_eq_smul_fusionHom {x y : G} (f : single k ω (x * y) ⟶ single k ω x ⊗ single k ω y) :
    f = mat f PUnit.unit (PUnit.unit, PUnit.unit) • fusionHom x y := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [mat_smul, Matrix.smul_apply, mat_fusionHom, smul_eq_mul, mul_one]

/-- There is no nonzero morphism from `δ_w` to `δ_x ⊗ δ_y` unless `w = x * y`. -/
theorem hom_single_tensor_eq_zero {x y w : G} (h : w ≠ x * y)
    (f : single k ω w ⟶ single k ω x ⊗ single k ω y) : f = 0 := by
  apply hom_ext
  rintro ⟨⟩ ⟨⟨⟩, ⟨⟩⟩
  exact mat_eq_zero f h

/-- Composition with the isomorphism of two equal objects `δ_g` does not change the
matrix. -/
theorem mat_eqToHom_single_comp {g g' : G} (h : g = g') {Y : VecG k ω}
    (f : single k ω g' ⟶ Y) (u : PUnit) (j : Y.ι) :
    mat (eqToHom (congrArg (single k ω) h) ≫ f) u j = mat f u j := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- The two ways to split `δ_{xyz}` into three factors differ by the associator and the
scalar `ω x y z`. -/
theorem fusionHom_assoc (x y z : G) :
    fusionHom (k := k) (ω := ω) (x * y) z ≫ fusionHom x y ▷ single k ω z ≫
        (α_ (single k ω x) (single k ω y) (single k ω z)).hom =
      (ω.1 x y z : k) • (eqToHom (congrArg (single k ω) (mul_assoc x y z)) ≫
        fusionHom x (y * z) ≫ single k ω x ◁ fusionHom y z) := by
  have hs2 : ∀ a b : G, Subsingleton (single k ω a ⊗ single k ω b).ι := fun _ _ =>
    inferInstanceAs (Subsingleton (PUnit × PUnit))
  apply hom_ext
  intro i j
  rw [mat_smul, Matrix.smul_apply, mat_eqToHom_single_comp,
    mat_comp_apply_of_subsingleton (hs2 (x * y) z) _ _ i (PUnit.unit, PUnit.unit) j,
    mat_comp_associator_hom, mat_whiskerRight, if_pos rfl,
    mat_comp_apply_of_subsingleton (hs2 x (y * z)) (fusionHom x (y * z)) _ _
      (PUnit.unit, PUnit.unit) j,
    mat_whiskerLeft, if_pos rfl, mat_fusionHom, mat_fusionHom, mat_fusionHom, mat_fusionHom,
    smul_eq_mul, one_mul, one_mul, mul_one, mul_one]
  exact mul_assoc x y z

end Fusion

section Lines

open HermitianLineCocycle

variable {G : Type v} [Group G] (τ : HermitianLineCocycle G) (k : τ.Frame)

/-- The coordinate of the line `K x y` in which the vector of the frame is `1`, as a linear
isomorphism from `ℂ`: it sends `c` to `c • k x y`. -/
noncomputable def frameLine (x y : G) : ℂ ≃ₗ[ℂ] τ.K x y :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ (τ.K x y) (k.1 x y)) (by
    have hk : k.1 x y ≠ 0 := norm_ne_zero_iff.1 (by rw [k.2]; exact one_ne_zero)
    refine ⟨fun c c' h => ?_, fun v => ?_⟩
    · exact smul_left_injective ℂ hk h
    · exact (finrank_eq_one_iff_of_nonzero' (k.1 x y) hk).1 (τ.finrank_eq_one x y) v)

/-- The coordinate `frameLine` sends `c` to `c • k x y`. -/
theorem frameLine_apply (x y : G) (c : ℂ) : frameLine τ k x y c = c • k.1 x y := rfl

/-- A vector of norm one has a coordinate of norm one. -/
theorem norm_frameLine_symm (x y : G) {v : τ.K x y} (hv : ‖v‖ = 1) :
    ‖(frameLine τ k x y).symm v‖ = 1 := by
  have h := congrArg norm ((frameLine τ k x y).apply_symm_apply v)
  rwa [frameLine_apply, norm_smul, k.2, mul_one, hv] at h

/-- The value of `θ` on four vectors, in terms of their coordinates and of the value on the
frame. -/
theorem θ_eq_frameValue (x y z : G) (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z))
    (d : τ.K x y) :
    τ.θ x y z a b c d =
      (frameLine τ k y z).symm a * starRingEnd ℂ ((frameLine τ k (x * y) z).symm b) *
        (frameLine τ k x (y * z)).symm c * starRingEnd ℂ ((frameLine τ k x y).symm d) *
        (τ.frameValue k x y z : ℂ) := by
  conv_lhs =>
    rw [← (frameLine τ k y z).apply_symm_apply a, ← (frameLine τ k (x * y) z).apply_symm_apply b,
      ← (frameLine τ k x (y * z)).apply_symm_apply c, ← (frameLine τ k x y).apply_symm_apply d]
  simp only [frameLine_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply,
    frameValue, Units.val_mk0]
  ring

/-- The inverse of the 3-cocycle of a frame. -/
noncomputable abbrev frameInv : mulCocycles₃ G ℂˣ :=
  (⟨τ.frameValue k, τ.isMulCocycle₃_frameValue k⟩ : mulCocycles₃ G ℂˣ)⁻¹

/-- The line `K x y` as the space of morphisms from `δ_{xy}` to `δ_x ⊗ δ_y` in the category
of the inverse of the 3-cocycle of the frame `k`: the vector `k x y` goes to
`fusionHom x y`. -/
noncomputable def frameLineHom (x y : G) :
    τ.K x y ≃ₗ[ℂ] (single ℂ (frameInv τ k) (x * y) ⟶
      single ℂ (frameInv τ k) x ⊗ single ℂ (frameInv τ k) y) :=
  (frameLine τ k x y).symm.trans
    { toFun := fun c => c • fusionHom x y
      map_add' := fun c c' => add_smul c c' _
      map_smul' := fun r c => by simp [mul_smul]
      invFun := fun f => mat f PUnit.unit (PUnit.unit, PUnit.unit)
      left_inv := fun c => by
        change mat (c • fusionHom x y) PUnit.unit (PUnit.unit, PUnit.unit) = c
        rw [mat_smul, Matrix.smul_apply, mat_fusionHom, smul_eq_mul, mul_one]
      right_inv := fun f => (hom_eq_smul_fusionHom f).symm }

/-- The isomorphism `frameLineHom` sends a vector `v` of the line `K x y` to its coordinate times
`fusionHom x y`. -/
theorem frameLineHom_apply (x y : G) (v : τ.K x y) :
    frameLineHom τ k x y v = (frameLine τ k x y).symm v • fusionHom x y := rfl

/-- In the category `Vec_G` of the inverse of the 3-cocycle of a frame, the lines of `τ` are
the spaces of morphisms from `δ_{xy}` to `δ_x ⊗ δ_y`, and on vectors of norm one the
associator is given by `θ`. -/
theorem frameLineHom_assoc (x y z : G) (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z))
    (d : τ.K x y) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1) :
    τ.θ x y z a b c d • (frameLineHom τ k (x * y) z b ≫
        frameLineHom τ k x y d ▷ single ℂ (frameInv τ k) z ≫
        (α_ (single ℂ (frameInv τ k) x) (single ℂ (frameInv τ k) y)
          (single ℂ (frameInv τ k) z)).hom) =
      eqToHom (congrArg (single ℂ (frameInv τ k)) (mul_assoc x y z)) ≫
        frameLineHom τ k x (y * z) c ≫ single ℂ (frameInv τ k) x ◁ frameLineHom τ k y z a := by
  have hβ := norm_frameLine_symm τ k (x * y) z hb
  have hδ := norm_frameLine_symm τ k x y hd
  have hβ' : starRingEnd ℂ ((frameLine τ k (x * y) z).symm b) * (frameLine τ k (x * y) z).symm b
      = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ]
    norm_num
  have hδ' : starRingEnd ℂ ((frameLine τ k x y).symm d) * (frameLine τ k x y).symm d = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hδ]
    norm_num
  have hω : ((frameInv τ k).1 x y z : ℂ) * (τ.frameValue k x y z : ℂ) = 1 := by
    change (((τ.frameValue k x y z)⁻¹ : ℂˣ) : ℂ) * (τ.frameValue k x y z : ℂ) = 1
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  simp only [frameLineHom_apply, Linear.smul_comp, Linear.comp_smul,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, smul_smul]
  rw [fusionHom_assoc, smul_smul, θ_eq_frameValue τ k]
  congr 1
  linear_combination
    ((frameLine τ k y z).symm a * (frameLine τ k x (y * z)).symm c *
      (starRingEnd ℂ ((frameLine τ k x y).symm d) * (frameLine τ k x y).symm d) *
      (((frameInv τ k).1 x y z : ℂ) * (τ.frameValue k x y z : ℂ))) * hβ' +
    ((frameLine τ k y z).symm a * (frameLine τ k x (y * z)).symm c *
      (((frameInv τ k).1 x y z : ℂ) * (τ.frameValue k x y z : ℂ))) * hδ' +
    ((frameLine τ k y z).symm a * (frameLine τ k x (y * z)).symm c) * hω

/-- In the category `Vec_G` of the inverse of the 3-cocycle of a frame of `τ`, the objects
`δ_x` have only scalar endomorphisms and no morphisms between distinct ones, the lines
`K x y` are the spaces of morphisms from `δ_{xy}` to `δ_x ⊗ δ_y`, which has no part in another
degree, and the associator is given by `θ`. -/
theorem exists_lines_assoc :
    ∃ (δ : G → VecG ℂ (frameInv τ k))
      (m : ∀ x y : G, τ.K x y ≃ₗ[ℂ] (δ (x * y) ⟶ δ x ⊗ δ y)),
      (∀ (x : G) (f : δ x ⟶ δ x), ∃ a : ℂ, f = a • 𝟙 (δ x)) ∧
      (∀ x y : G, x ≠ y → ∀ f : δ x ⟶ δ y, f = 0) ∧
      (∀ x y w : G, w ≠ x * y → ∀ f : δ w ⟶ δ x ⊗ δ y, f = 0) ∧
      ∀ (x y z : G) (a : τ.K y z) (b : τ.K (x * y) z) (c : τ.K x (y * z)) (d : τ.K x y),
        ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → ‖d‖ = 1 →
        τ.θ x y z a b c d • (m (x * y) z b ≫ m x y d ▷ δ z ≫ (α_ (δ x) (δ y) (δ z)).hom) =
          eqToHom (congrArg δ (mul_assoc x y z)) ≫ m x (y * z) c ≫ δ x ◁ m y z a :=
  ⟨fun x => single ℂ (frameInv τ k) x, frameLineHom τ k,
    fun _ f => ⟨_, single_hom_eq_smul_id f⟩, fun _ _ hxy f => single_hom_eq_zero hxy f,
    fun _ _ _ h f => hom_single_tensor_eq_zero h f,
    fun x y z a b c d _ hb _ hd => frameLineHom_assoc τ k x y z a b c d hb hd⟩

end Lines

end VecG

end TensorCat
