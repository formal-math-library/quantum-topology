/-
A spin theory on bordisms with p₁-structure from one on bordisms with weights.
-/
import Canon.Bordism.SpinExtendedTQFT
import Canon.Lemmas.SpinTQFT.P1.Bordisms

/-!
# From weights to `p₁`-structures

A spin theory on surfaces with Lagrangian subspaces and bordisms with weights, where a weight acts
by a power of one number `lam`, and scalars `BordismB.P1Scalars lam` on bordisms with `p₁`-structure
give a spin theory on bordisms with `p₁`-structure.  The map of a bordism for weight zero, times its
scalar, respects gluing.  So the maps of the cylinders identify the spaces for different Lagrangian
subspaces, and one can be chosen for every surface.

## Main definitions

* `BordismB.SpinExtendedTQFT.IsWeightScalar`: the weights act by the powers of a number.
* `BordismB.P1Scalars.theory`: the theory on bordisms with `p₁`-structure.

## Main results

* `BordismB.P1Scalars.closedValue_theory`: its numbers.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology

noncomputable section

namespace BordismB

/-- Weights act by the powers of `lam`. -/
def SpinExtendedTQFT.IsWeightScalar (Z : SpinExtendedTQFT) (lam : ℂ) : Prop :=
  ∀ (S T : ExtendedSpinSurface) (W : SpinBordism S.toSpinSurface T.toSpinSurface) (n : ℤ),
    Z.map (ExtendedSpinBordism.ofSpinBordism W n) =
      lam ^ n • Z.map (ExtendedSpinBordism.ofSpinBordism W 0)

/-- Two product structures are isomorphic relative to the frames of the ends. -/
theorem isPullback_id_of_isProductSpin {M : ClosedOrientedManifold 2}
    {σ : Manifold.RigidSpinStructure M.orientation}
    {q q' : Manifold.RigidSpinStructure (cylinder M).orientation}
    (h : IsProductSpin σ q) (h' : IsProductSpin σ q') :
    q'.IsPullback id q (cylinder M).endFrames := by
  obtain ⟨u, hu, he⟩ := h.exists_gauge two_pos h'
  refine Manifold.RigidSpinStructure.isPullback_id_iff.2
    ⟨u, ?_, Manifold.RigidSpinStructure.transport_injective he⟩
  rintro p (⟨p₀, hp⟩ | ⟨p₀, hp⟩)
  · rw [IsEndFrame.eq hp (isEndFrame_cylinderFrame_zero p₀), hu]
  · rw [IsEndFrame.eq hp (isEndFrame_cylinderFrame_one p₀), hu]

namespace P1Scalars

variable {lam : ℂ} (C : P1Scalars lam) (Z : SpinExtendedTQFT) {S T S' T' S'' U : SpinP1Surface}

/-- The map of a bordism between the spaces for two Lagrangian subspaces. -/
def phi (W : SpinP1Bordism S T) (L : S.manifold.Lagr) (M : T.manifold.Lagr) :
    Z.space (S.ext L) →ₗ[ℂ] Z.space (T.ext M) :=
  C.c W.toP1Cobordism L M • Z.map (W.ext L M 0)

/-- The product cylinder gives the identity. -/
theorem phi_cylinder (L : S.manifold.Lagr) :
    C.phi Z (SpinP1Bordism.cylinder S) L L = LinearMap.id := by
  rw [phi, SpinP1Bordism.cylinder, C.cylinder, one_smul]
  obtain ⟨W', hW', h⟩ := Z.map_cylinder (S.ext L)
  rw [← h]
  obtain ⟨q', h₀', h₁', hq', rfl⟩ := ExtendedSpinBordism.isCylinder_iff.1 hW'
  exact Z.map_congr _ _ (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
    ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ rfl
    (isPullback_id_of_isProductSpin hq' (exists_isProductSpin S.spin).choose_spec)

/-- Equivalent bordisms have the same map. -/
theorem phi_congr {W W' : SpinP1Bordism S T} (h : W.Equiv W') (L : S.manifold.Lagr)
    (M : T.manifold.Lagr) : C.phi Z W L M = C.phi Z W' L M := by
  rw [phi, phi, C.congr h.toP1Cobordism]
  obtain ⟨ψ, hψ, hin, hout, hs, -⟩ := h
  exact congrArg _ (Z.map_congr (W.ext L M 0) (W'.ext L M 0) ψ hψ hin hout rfl hs)

/-- The map of a bordism respects the grading. -/
theorem phi_parity (W : SpinP1Bordism S T) (L : S.manifold.Lagr) (M : T.manifold.Lagr) (x) :
    C.phi Z W L M (Z.parity (S.ext L) x) = Z.parity (T.ext M) (C.phi Z W L M x) := by
  rw [phi, LinearMap.smul_apply, LinearMap.smul_apply, Z.map_parity, map_smul]

variable {Z} (hZ : Z.IsWeightScalar lam)

include hZ

/-- The map of a gluing is the composition. -/
theorem phi_gluing {W₁ : SpinP1Bordism S T} {W₂ : SpinP1Bordism T U}
    {X : SpinP1Bordism S U} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) (L : S.manifold.Lagr)
    (M : T.manifold.Lagr) (N : U.manifold.Lagr) :
    C.phi Z X L N = C.phi Z W₂ M N ∘ₗ C.phi Z W₁ L M := by
  obtain ⟨h, h'⟩ := SpinP1Bordism.isGluing_iff.1 h
  obtain ⟨β, hβ, -⟩ := M.2
  let n : ℤ := 0 + 0 - β.maslovIndexB (W₁.bordism.pushLagrangian L.1) M.1
    (W₂.bordism.pullLagrangian N.1)
  have hg : (W₁.ext L M 0).toExtendedBordismB.IsGluing (W₂.ext M N 0).toExtendedBordismB
      (X.ext L N n).toExtendedBordismB j₁ j₂ := ⟨h'.1, β, hβ, rfl⟩
  have e := Z.map_gluing (W₁.ext L M 0) (W₂.ext M N 0) (X.ext L N n) j₁ j₂ ⟨hg, h'.2⟩
  have e' := hZ (S.ext L) (U.ext N) X.toSpinBordism n
  have hs : W₁.toP1Cobordism.Glues W₂.toP1Cobordism X.toP1Cobordism L M N n := ⟨j₁, j₂, h, hg⟩
  rw [phi, phi, phi, C.gluing hs, LinearMap.comp_smul, LinearMap.smul_comp, ← e, smul_smul,
    mul_smul]
  exact congrArg _ e'.symm |>.trans (by rw [mul_comm]; rfl)

/-- A cylinder glued to the incoming end changes the Lagrangian subspace. -/
theorem phi_comp_cylinder (W : SpinP1Bordism S T) (L L' : S.manifold.Lagr) (M : T.manifold.Lagr) :
    C.phi Z W L' M ∘ₗ C.phi Z (SpinP1Bordism.cylinder S) L L' = C.phi Z W L M := by
  obtain ⟨X, j₁, j₂, h⟩ := (SpinP1Bordism.cylinder S).exists_isGluing W
  rw [← C.phi_gluing hZ h, C.phi_gluing hZ h L L M, phi_cylinder, LinearMap.comp_id]

/-- A cylinder glued to the outgoing end changes the Lagrangian subspace. -/
theorem cylinder_comp_phi (W : SpinP1Bordism S T) (L : S.manifold.Lagr) (M M' : T.manifold.Lagr) :
    C.phi Z (SpinP1Bordism.cylinder T) M M' ∘ₗ C.phi Z W L M = C.phi Z W L M' := by
  obtain ⟨X, j₁, j₂, h⟩ := W.exists_isGluing (SpinP1Bordism.cylinder T)
  rw [← C.phi_gluing hZ h, C.phi_gluing hZ h L M' M', phi_cylinder, LinearMap.id_comp]

/-- The change of the Lagrangian subspace. -/
def chg (L L' : S.manifold.Lagr) : Z.space (S.ext L) ≃ₗ[ℂ] Z.space (S.ext L') :=
  LinearEquiv.ofLinearMap (C.phi Z (SpinP1Bordism.cylinder S) L L')
    (C.phi Z (SpinP1Bordism.cylinder S) L' L)
    (by rw [C.phi_comp_cylinder hZ, phi_cylinder]) (by rw [C.phi_comp_cylinder hZ, phi_cylinder])

/-- The change of the Lagrangian subspace is the map of the cylinder. -/
theorem chg_apply (L L' : S.manifold.Lagr) (x : Z.space (S.ext L)) :
    C.chg hZ L L' x = C.phi Z (SpinP1Bordism.cylinder S) L L' x := rfl

/-- The maps of a bordism agree with the change at the incoming end. -/
theorem phi_chg (W : SpinP1Bordism S T) (L L' : S.manifold.Lagr) (M : T.manifold.Lagr)
    (x : Z.space (S.ext L)) : C.phi Z W L' M (C.chg hZ L L' x) = C.phi Z W L M x :=
  LinearMap.congr_fun (C.phi_comp_cylinder hZ W L L' M) x

/-- The maps of a bordism agree with the change at the outgoing end. -/
theorem chg_phi (W : SpinP1Bordism S T) (L : S.manifold.Lagr) (M M' : T.manifold.Lagr)
    (x : Z.space (S.ext L)) : C.chg hZ M M' (C.phi Z W L M x) = C.phi Z W L M' x :=
  LinearMap.congr_fun (C.cylinder_comp_phi hZ W L M M') x

/-- The changes of the Lagrangian subspace compose. -/
theorem chg_chg (L L' L'' : S.manifold.Lagr) (x : Z.space (S.ext L)) :
    C.chg hZ L' L'' (C.chg hZ L L' x) = C.chg hZ L L'' x :=
  C.chg_phi hZ (SpinP1Bordism.cylinder S) L L' L'' x

/-- No change of the Lagrangian subspace. -/
theorem chg_self (L : S.manifold.Lagr) (x : Z.space (S.ext L)) : C.chg hZ L L x = x :=
  LinearMap.congr_fun (C.phi_cylinder Z L) x

omit hZ in
variable (Z) in
/-- The isomorphism for a disjoint union with the direct sum of the Lagrangian subspaces. -/
def ten {σ α} (h : S.IsSum S' σ α) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) :
    Z.space (S.ext L) ⊗[ℂ] Z.space (S'.ext L') ≃ₗ[ℂ] Z.space ((S.union S' σ α).ext (L.sum L')) :=
  (Z.tensor (S.ext L) (S'.ext L') σ h.1).trans
    (LinearEquiv.smulOfNeZero ℂ _ (C.v S.toP1Surface S'.toP1Surface L L')
      (C.v_ne_zero S.toP1Surface S'.toP1Surface L L'))

omit hZ in
/-- The isomorphism for a union is that of the theory, times a scalar. -/
theorem ten_apply {σ α} (h : S.IsSum S' σ α) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) (t) :
    C.ten Z h L L' t = C.v S.toP1Surface S'.toP1Surface L L' •
      Z.tensor (S.ext L) (S'.ext L') σ h.1 t := rfl

omit hZ in
/-- The map of a disjoint union is the tensor product. -/
theorem phi_ten {σ₀ α₀} (h₀ : S.IsSum S' σ₀ α₀) {σ₁ α₁} (h₁ : T.IsSum T' σ₁ α₁)
    {W : SpinP1Bordism S T} {W' : SpinP1Bordism S' T'}
    {X : SpinP1Bordism (S.union S' σ₀ α₀) (T.union T' σ₁ α₁)} (hX : W.IsSum W' X)
    (L L' M M') (x : Z.space (S.ext L)) (y : Z.space (S'.ext L')) :
    C.phi Z X (L.sum L') (M.sum M') (C.ten Z h₀ L L' (x ⊗ₜ[ℂ] y)) =
      C.ten Z h₁ M M' (C.phi Z W L M x ⊗ₜ[ℂ] C.phi Z W' L' M' y) := by
  have hc := C.sum W.toP1Cobordism W'.toP1Cobordism L L' M M'
  obtain ⟨β, q, i₀, i₁, i₂, i₃, hβ, hq, rfl⟩ := hX
  obtain rfl := h₀.p1Structure_eq
  obtain rfl := h₁.p1Structure_eq
  obtain rfl := hβ.1.eq_sum hβ.2
  have e := Z.map_sum (W.ext L M 0) (W'.ext L' M' 0) σ₀ h₀.1 σ₁ h₁.1 q i₂ i₃ hq.1 hq.2 x y
  refine (LinearMap.map_smul (C.phi Z _ _ _)
    (C.v S.toP1Surface S'.toP1Surface L L') _).trans ((smul_smul _ _ _).trans
    ((congrArg₂ (· • ·) ((mul_comm _ _).trans hc) e).trans ?_))
  refine Eq.trans ?_ (congrArg (C.ten Z h₁ M M') (TensorProduct.smul_tmul_smul
    (C.c W.toP1Cobordism L M) (C.c W'.toP1Cobordism L' M') (Z.map (W.ext L M 0) x)
    (Z.map (W'.ext L' M' 0) y))).symm
  rw [map_smul]
  exact mul_smul _ _ _

end P1Scalars

end BordismB

namespace BordismB.P1Scalars

variable {lam : ℂ} (C : P1Scalars lam) {Z : SpinExtendedTQFT} {S T S' T' S'' U : SpinP1Surface}
  (hZ : Z.IsWeightScalar lam)

/-- The isomorphisms for unions are natural in the Lagrangian subspaces. -/
theorem chg_ten {σ α} (h : S.IsSum S' σ α) (L M : S.manifold.Lagr) (L' M' : S'.manifold.Lagr)
    (x : Z.space (S.ext L)) (y : Z.space (S'.ext L')) :
    C.chg hZ (S := S.union S' σ α) (L.sum L') (M.sum M') (C.ten Z h L L' (x ⊗ₜ[ℂ] y)) =
      C.ten Z h M M' (C.chg hZ L M x ⊗ₜ[ℂ] C.chg hZ L' M' y) := by
  obtain ⟨D, hD⟩ := (SpinP1Bordism.cylinder S).exists_isSum (SpinP1Bordism.cylinder S') h h
  rw [C.chg_apply hZ L M, C.chg_apply hZ L' M', ← C.phi_ten h h hD L L' M M' x y]
  have hid : C.phi Z D (L.sum L') (L.sum L') (C.ten Z h L L' (x ⊗ₜ[ℂ] y)) =
      C.ten Z h L L' (x ⊗ₜ[ℂ] y) := by
    rw [C.phi_ten h h hD, phi_cylinder, phi_cylinder]
    rfl
  exact (congrArg _ hid.symm).trans (C.chg_phi hZ D (L.sum L') (L.sum L') (M.sum M') _)

variable (lag : ∀ M : ClosedOrientedManifold 2, M.Lagr)

/-- The isomorphism for a disjoint union with the chosen Lagrangian subspaces. -/
def tensor {σ α} (h : S.IsSum S' σ α) :
    Z.space (S.ext (lag S.manifold)) ⊗[ℂ] Z.space (S'.ext (lag S'.manifold)) ≃ₗ[ℂ]
      Z.space ((S.union S' σ α).ext (lag (S.union S' σ α).manifold)) :=
  (C.ten Z h (lag S.manifold) (lag S'.manifold)).trans
    (C.chg hZ (S := S.union S' σ α) ((lag S.manifold).sum (lag S'.manifold))
      (lag (S.union S' σ α).manifold))

/-- It can be read in all Lagrangian subspaces. -/
theorem tensor_chg {σ α} (h : S.IsSum S' σ α) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr)
    (x : Z.space (S.ext L)) (y : Z.space (S'.ext L')) :
    C.tensor hZ lag h (C.chg hZ L _ x ⊗ₜ[ℂ] C.chg hZ L' _ y) =
      C.chg hZ (S := S.union S' σ α) (L.sum L') _ (C.ten Z h L L' (x ⊗ₜ[ℂ] y)) := by
  refine (congrArg (C.chg hZ (S := S.union S' σ α) _ _)
    (C.chg_ten hZ h L (lag S.manifold) L' (lag S'.manifold) x y).symm).trans ?_
  exact C.chg_chg hZ (S := S.union S' σ α) _ _ _ _

/-- The isomorphism for a union, with another subspace for the first surface. -/
theorem tensor_left {σ α} (h : S.IsSum S' σ α) (L : S.manifold.Lagr) (x y) :
    C.tensor hZ lag h (x ⊗ₜ[ℂ] y) = C.chg hZ (S := S.union S' σ α) (L.sum (lag S'.manifold)) _
      (C.ten Z h L (lag S'.manifold) (C.chg hZ _ L x ⊗ₜ[ℂ] y)) := by
  rw [← C.tensor_chg hZ lag h L (lag S'.manifold), C.chg_chg hZ, C.chg_self hZ, C.chg_self hZ]

/-- The isomorphism for a union, with another subspace for the second surface. -/
theorem tensor_right {σ α} (h : S.IsSum S' σ α) (L' : S'.manifold.Lagr) (x y) :
    C.tensor hZ lag h (x ⊗ₜ[ℂ] y) = C.chg hZ (S := S.union S' σ α) ((lag S.manifold).sum L') _
      (C.ten Z h (lag S.manifold) L' (x ⊗ₜ[ℂ] C.chg hZ _ L' y)) := by
  rw [← C.tensor_chg hZ lag h (lag S.manifold) L', C.chg_chg hZ, C.chg_self hZ, C.chg_self hZ]

/-- The map of a disjoint union, for the chosen Lagrangian subspaces. -/
theorem map_sum {σ₀ α₀} (h₀ : S.IsSum S' σ₀ α₀) {σ₁ α₁} (h₁ : T.IsSum T' σ₁ α₁)
    {W : SpinP1Bordism S T} {W' : SpinP1Bordism S' T'}
    {X : SpinP1Bordism (S.union S' σ₀ α₀) (T.union T' σ₁ α₁)} (hX : W.IsSum W' X) (x y) :
    C.phi Z X (lag (S.union S' σ₀ α₀).manifold) (lag (T.union T' σ₁ α₁).manifold)
        (C.tensor hZ lag h₀ (x ⊗ₜ[ℂ] y)) =
      C.tensor hZ lag h₁ (C.phi Z W (lag S.manifold) (lag T.manifold) x ⊗ₜ[ℂ]
        C.phi Z W' (lag S'.manifold) (lag T'.manifold) y) := by
  refine (C.phi_chg hZ X _ _ _ _).trans ((C.chg_phi hZ X ((lag S.manifold).sum (lag S'.manifold))
    ((lag T.manifold).sum (lag T'.manifold)) _ _).symm.trans ?_)
  exact congrArg (C.chg hZ (S := T.union T' σ₁ α₁) _ _)
    (C.phi_ten h₀ h₁ hX (lag S.manifold) (lag S'.manifold) (lag T.manifold) (lag T'.manifold) x y)

/-- The isomorphism for a union respects the grading. -/
theorem tensor_parity {σ α} (h : S.IsSum S' σ α) (x y) :
    C.tensor hZ lag h (Z.parity _ x ⊗ₜ[ℂ] Z.parity _ y) =
      Z.parity _ (C.tensor hZ lag h (x ⊗ₜ[ℂ] y)) := by
  refine Eq.trans ?_ (C.phi_parity Z (SpinP1Bordism.cylinder (S.union S' σ α)) _ _ _)
  refine congrArg (C.chg hZ (S := S.union S' σ α) _ _) ?_
  exact (congrArg (C.v S.toP1Surface S'.toP1Surface (lag S.manifold) (lag S'.manifold) • ·)
    (Z.tensor_parity (S.ext _) (S'.ext _) σ h.1 x y)).trans
      (LinearMap.map_smul (Z.parity _) _ _).symm

omit hZ in
/-- A mapping cylinder of the underlying spin surfaces with Lagrangian subspaces has a
`p₁`-structure. -/
theorem exists_isMappingCylinder {L : S.manifold.Lagr} {M : T.manifold.Lagr}
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    (hf : S.toP1Surface.Preserves T.toP1Surface f)
    {W₀ : ExtendedSpinBordism (S.ext L) (T.ext M)} (hW₀ : W₀.IsMappingCylinder f hf.orientation) :
    ∃ W : SpinP1Bordism S T, W.toP1Cobordism = (P1Cobordism.cylinder T.toP1Surface).relabelIn f hf ∧
      W.IsMappingCylinder f hf.orientation ∧ W.ext L M 0 = W₀ := by
  obtain ⟨q, h₀, h₁, hq, rfl⟩ := hW₀
  exact ⟨.ofP1Cobordism ((P1Cobordism.cylinder T.toP1Surface).relabelIn f hf) q h₀ h₁, rfl,
    SpinP1Bordism.isMappingCylinder_mk hf hq h₀ h₁, rfl⟩

omit hZ in
/-- A scalar comes out of the first factor. -/
theorem ten_smul_left {σ α} (h : S.IsSum S' σ α) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr)
    (a : ℂ) (x : Z.space (S.ext L)) (y : Z.space (S'.ext L')) :
    C.ten Z h L L' ((a • x) ⊗ₜ[ℂ] y) =
      (C.v S.toP1Surface S'.toP1Surface L L' * a) •
        Z.tensor (S.ext L) (S'.ext L') σ h.1 (x ⊗ₜ[ℂ] y) := by
  rw [ten_apply, ← TensorProduct.smul_tmul', map_smul, smul_smul]

omit hZ in
/-- A scalar comes out of the second factor. -/
theorem ten_smul_right {σ α} (h : S.IsSum S' σ α) (L : S.manifold.Lagr) (L' : S'.manifold.Lagr)
    (a : ℂ) (x : Z.space (S.ext L)) (y : Z.space (S'.ext L')) :
    C.ten Z h L L' (x ⊗ₜ[ℂ] (a • y)) =
      (C.v S.toP1Surface S'.toP1Surface L L' * a) •
        Z.tensor (S.ext L) (S'.ext L') σ h.1 (x ⊗ₜ[ℂ] y) := by
  rw [ten_apply, TensorProduct.tmul_smul, map_smul, smul_smul]

omit hZ in
/-- The map of a bordism from a disjoint union. -/
theorem phi_ten_apply {σ α} (h : S.IsSum S' σ α) (W : SpinP1Bordism (S.union S' σ α) T)
    (L : S.manifold.Lagr) (L' : S'.manifold.Lagr) (M : T.manifold.Lagr)
    (t : Z.space (S.ext L) ⊗[ℂ] Z.space (S'.ext L')) :
    C.phi Z W (L.sum L') M (C.ten Z h L L' t) =
      (C.c W.toP1Cobordism (L.sum L') M * C.v S.toP1Surface S'.toP1Surface L L') •
      Z.map (W.ext (L.sum L') M 0) (Z.tensor (S.ext L) (S'.ext L') σ h.1 t) :=
  (LinearMap.map_smul (C.phi Z W (L.sum L') M) (C.v S.toP1Surface S'.toP1Surface L L') _).trans
    ((smul_smul _ _ _).trans (congrArg (· • _) (mul_comm _ _)))

/-- Compatibility with the associativity isomorphisms. -/
theorem map_associator {σ α} (h : S.IsSum S' σ α) {σ' α'} (h' : S'.IsSum S'' σ' α') {τ β}
    (k : (S.union S' σ α).IsSum S'' τ β) {τ' β'} (k' : S.IsSum (S'.union S'' σ' α') τ' β') :
    ∃ W : SpinP1Bordism ((S.union S' σ α).union S'' τ β) (S.union (S'.union S'' σ' α') τ' β'),
      W.IsMappingCylinder (ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold)
        (ClosedOrientedManifold.preserves_sumAssoc S.manifold S'.manifold S''.manifold) ∧
      ∀ x y z, C.phi Z W _ _ (C.tensor hZ lag k (C.tensor hZ lag h (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) =
        C.tensor hZ lag k' (x ⊗ₜ[ℂ] C.tensor hZ lag h' (y ⊗ₜ[ℂ] z)) := by
  let L := lag S.manifold
  let L' := lag S'.manifold
  let L'' := lag S''.manifold
  obtain ⟨W₀, hW₀, e₀⟩ := Z.map_associator (S.ext L) (S'.ext L') (S''.ext L'') σ h.1 σ' h'.1 τ k.1
    τ' k'.1
  obtain ⟨W, hW', hW, rfl⟩ := exists_isMappingCylinder (S := (S.union S' σ α).union S'' τ β)
    (T := S.union (S'.union S'' σ' α') τ' β') (L := (L.sum L').sum L'')
    (M := L.sum (L'.sum L'')) (h.preserves_sumAssoc h' k k') hW₀
  refine ⟨W, hW, fun x y z => ?_⟩
  have e₁ : C.tensor hZ lag k (C.tensor hZ lag h (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      C.chg hZ (S := (S.union S' σ α).union S'' τ β) ((L.sum L').sum L'') _
        (C.ten Z k (L.sum L') L'' (C.ten Z h L L' (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) :=
    (congrArg (fun w => C.tensor hZ lag k (C.tensor hZ lag h (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] w))
      (C.chg_self hZ L'' z).symm).trans (C.tensor_chg hZ lag k (L.sum L') L'' _ z)
  have e₂ : C.tensor hZ lag k' (x ⊗ₜ[ℂ] C.tensor hZ lag h' (y ⊗ₜ[ℂ] z)) =
      C.chg hZ (S := S.union (S'.union S'' σ' α') τ' β') (L.sum (L'.sum L'')) _
        (C.ten Z k' L (L'.sum L'') (x ⊗ₜ[ℂ] C.ten Z h' L' L'' (y ⊗ₜ[ℂ] z))) :=
    (congrArg (fun w => C.tensor hZ lag k' (w ⊗ₜ[ℂ] C.tensor hZ lag h' (y ⊗ₜ[ℂ] z)))
      (C.chg_self hZ L x).symm).trans (C.tensor_chg hZ lag k' L (L'.sum L'') x _)
  rw [e₁, e₂]
  refine (C.phi_chg hZ W _ _ _ _).trans
    ((C.chg_phi hZ W _ (L.sum (L'.sum L'')) _ _).symm.trans (congrArg _ ?_))
  have hc : C.c W.toP1Cobordism ((L.sum L').sum L'') (L.sum (L'.sum L'')) *
      (C.v (S.union S' σ α).toP1Surface S''.toP1Surface (L.sum L') L'' *
        C.v S.toP1Surface S'.toP1Surface L L') =
      C.v S.toP1Surface (S'.union S'' σ' α').toP1Surface L (L'.sum L'') *
        C.v S'.toP1Surface S''.toP1Surface L' L'' := by
    rw [hW']
    obtain rfl := h.p1Structure_eq
    obtain rfl := h'.p1Structure_eq
    obtain rfl := k.p1Structure_eq
    obtain rfl := k'.p1Structure_eq
    exact C.sumAssoc S.toP1Surface S'.toP1Surface S''.toP1Surface L L' L''
  have e := e₀ x y z
  have a₁ : C.ten Z k (L.sum L') L'' (C.ten Z h L L' (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) =
      (C.v (S.union S' σ α).toP1Surface S''.toP1Surface (L.sum L') L'' *
        C.v S.toP1Surface S'.toP1Surface L L') •
        Z.tensor ((S.union S' σ α).ext (L.sum L')) (S''.ext L'') τ k.1
          (Z.tensor (S.ext L) (S'.ext L') σ h.1 (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z) :=
    C.ten_smul_left k (L.sum L') L'' _ _ z
  have a₂ : C.ten Z k' L (L'.sum L'') (x ⊗ₜ[ℂ] C.ten Z h' L' L'' (y ⊗ₜ[ℂ] z)) =
      (C.v S.toP1Surface (S'.union S'' σ' α').toP1Surface L (L'.sum L'') *
        C.v S'.toP1Surface S''.toP1Surface L' L'') •
        Z.tensor (S.ext L) ((S'.union S'' σ' α').ext (L'.sum L'')) τ' k'.1
          (x ⊗ₜ[ℂ] Z.tensor (S'.ext L') (S''.ext L'') σ' h'.1 (y ⊗ₜ[ℂ] z)) :=
    C.ten_smul_right k' L (L'.sum L'') _ x _
  rw [a₁, a₂]
  refine (LinearMap.map_smul (C.phi Z W _ _) _ _).trans ?_
  refine (smul_smul _ _ _).trans ?_
  rw [mul_comm, hc]
  exact congrArg _ e

end BordismB.P1Scalars

namespace BordismB.P1Scalars

variable {lam : ℂ} (C : P1Scalars lam) {Z : SpinExtendedTQFT} {S T S' T' S'' U : SpinP1Surface}
  (hZ : Z.IsWeightScalar lam) (lag : ∀ M : ClosedOrientedManifold 2, M.Lagr)

omit hZ lag in
/-- The only Lagrangian subspace of the surface without points. -/
def bot : SpinP1Surface.empty.manifold.Lagr := emptyLagr

/-- The isomorphism for the surface without points. -/
def unit : Z.space (SpinP1Surface.empty.ext (lag SpinP1Surface.empty.manifold)) ≃ₗ[ℂ] ℂ :=
  (C.chg hZ (S := SpinP1Surface.empty) (lag SpinP1Surface.empty.manifold) bot).trans Z.unit

/-- Compatibility with the left unit isomorphisms. -/
theorem map_leftUnitor {σ α} (h : SpinP1Surface.empty.IsSum S σ α) :
    ∃ W : SpinP1Bordism (SpinP1Surface.empty.union S σ α) S,
      W.IsMappingCylinder (ClosedOrientedManifold.emptySum S.manifold)
        (ClosedOrientedManifold.preserves_emptySum S.manifold) ∧
      ∀ v x, C.phi Z W _ _ (C.tensor hZ lag h (v ⊗ₜ[ℂ] x)) = C.unit hZ lag v • x := by
  let L := lag S.manifold
  obtain ⟨W₀, hW₀, e₀⟩ := Z.map_leftUnitor (S.ext L) σ h.1
  obtain ⟨W, hW', hW, rfl⟩ := exists_isMappingCylinder (S := SpinP1Surface.empty.union S σ α)
    (T := S) (L := bot.sum L) (M := L) h.preserves_emptySum hW₀
  refine ⟨W, hW, fun v x => ?_⟩
  have e₁ : C.tensor hZ lag h (v ⊗ₜ[ℂ] x) =
      C.chg hZ (S := SpinP1Surface.empty.union S σ α) (bot.sum L) _
        (C.ten Z h bot L (C.chg hZ (S := SpinP1Surface.empty) _ bot v ⊗ₜ[ℂ] x)) :=
    C.tensor_left hZ lag h bot v x
  rw [e₁]
  refine (C.phi_chg hZ W _ _ _ _).trans ?_
  have hc : C.c W.toP1Cobordism (bot.sum L) L *
      C.v SpinP1Surface.empty.toP1Surface S.toP1Surface bot L = 1 := by
    rw [hW']
    obtain rfl := h.p1Structure_eq
    exact C.emptySum S.toP1Surface L
  have e := e₀ (C.chg hZ (S := SpinP1Surface.empty) _ bot v) x
  refine (C.phi_ten_apply h W _ _ L _).trans ?_
  rw [hc, one_smul]
  exact e

/-- Compatibility with the right unit isomorphisms. -/
theorem map_rightUnitor {σ α} (h : S.IsSum SpinP1Surface.empty σ α) :
    ∃ W : SpinP1Bordism (S.union SpinP1Surface.empty σ α) S,
      W.IsMappingCylinder (ClosedOrientedManifold.sumEmpty S.manifold)
        (ClosedOrientedManifold.preserves_sumEmpty S.manifold) ∧
      ∀ x v, C.phi Z W _ _ (C.tensor hZ lag h (x ⊗ₜ[ℂ] v)) = C.unit hZ lag v • x := by
  let L := lag S.manifold
  obtain ⟨W₀, hW₀, e₀⟩ := Z.map_rightUnitor (S.ext L) σ h.1
  obtain ⟨W, hW', hW, rfl⟩ := exists_isMappingCylinder (S := S.union SpinP1Surface.empty σ α)
    (T := S) (L := L.sum bot) (M := L) h.preserves_sumEmpty hW₀
  refine ⟨W, hW, fun x v => ?_⟩
  have e₁ : C.tensor hZ lag h (x ⊗ₜ[ℂ] v) =
      C.chg hZ (S := S.union SpinP1Surface.empty σ α) (L.sum bot) _
        (C.ten Z h L bot (x ⊗ₜ[ℂ] C.chg hZ (S := SpinP1Surface.empty) _ bot v)) :=
    C.tensor_right hZ lag h bot x v
  rw [e₁]
  refine (C.phi_chg hZ W _ _ _ _).trans ?_
  have hc : C.c W.toP1Cobordism (L.sum bot) L *
      C.v S.toP1Surface SpinP1Surface.empty.toP1Surface L bot = 1 := by
    rw [hW']
    obtain rfl := h.p1Structure_eq
    exact C.sumEmpty S.toP1Surface L
  have e := e₀ x (C.chg hZ (S := SpinP1Surface.empty) _ bot v)
  refine (C.phi_ten_apply h W _ _ L _).trans ?_
  rw [hc, one_smul]
  exact e

/-- Compatibility with the symmetries. -/
theorem map_braiding {σ α} (h : S.IsSum S' σ α) {σ' α'} (h' : S'.IsSum S σ' α') :
    ∃ W : SpinP1Bordism (S.union S' σ α) (S'.union S σ' α'),
      W.IsMappingCylinder (ClosedOrientedManifold.sumComm S.manifold S'.manifold)
        (ClosedOrientedManifold.preserves_sumComm S.manifold S'.manifold) ∧
      ∀ (a b : ZMod 2) x y, x ∈ Module.End.involutionGrading (Z.parity (S.ext _)) a →
        y ∈ Module.End.involutionGrading (Z.parity (S'.ext _)) b →
        C.phi Z W _ _ (C.tensor hZ lag h (x ⊗ₜ[ℂ] y)) =
          (-1 : ℂ) ^ (a.val * b.val) • C.tensor hZ lag h' (y ⊗ₜ[ℂ] x) := by
  let L := lag S.manifold
  let L' := lag S'.manifold
  obtain ⟨W₀, hW₀, e₀⟩ := Z.map_braiding (S.ext L) (S'.ext L') σ h.1 σ' h'.1
  obtain ⟨W, hW', hW, rfl⟩ := exists_isMappingCylinder (S := S.union S' σ α)
    (T := S'.union S σ' α') (L := L.sum L') (M := L'.sum L) (h.preserves_sumComm h') hW₀
  refine ⟨W, hW, fun a b x y hx hy => ?_⟩
  refine (C.phi_chg hZ W _ _ _ _).trans
    ((C.chg_phi hZ W _ (L'.sum L) _ _).symm.trans ?_)
  have hc : C.c W.toP1Cobordism (L.sum L') (L'.sum L) * C.v S.toP1Surface S'.toP1Surface L L' =
      C.v S'.toP1Surface S.toP1Surface L' L := by
    rw [hW']
    obtain rfl := h.p1Structure_eq
    obtain rfl := h'.p1Structure_eq
    exact C.sumComm S.toP1Surface S'.toP1Surface L L'
  have e := e₀ a b x y hx hy
  refine (congrArg (C.chg hZ (S := S'.union S σ' α') (L'.sum L) _) ?_).trans
    (LinearEquiv.map_smul (C.chg hZ (S := S'.union S σ' α') (L'.sum L) _) _
      (C.ten Z h' L' L (y ⊗ₜ[ℂ] x)))
  refine (C.phi_ten_apply h W L L' _ _).trans ?_
  rw [hc]
  exact (congrArg (C.v S'.toP1Surface S.toP1Surface L' L • ·) e).trans ((smul_smul _ _ _).trans
    ((congrArg (· • _) (mul_comm _ _)).trans (smul_smul _ _ _).symm))

/-- The bent cylinder pairs perfectly. -/
theorem isPerfPair_pairing (S : SpinP1Surface) : ∃ σbar αbar σ α,
    ∃ (h : SpinP1Surface.IsSum ⟨S.manifold.reverse, αbar, σbar⟩ S σ α)
    (W : SpinP1Bordism ⟨S.manifold.reverse.sum S.manifold, α, σ⟩ SpinP1Surface.empty),
    S.IsEvaluation W ∧ LinearMap.IsPerfPair (TensorProduct.curry
      ((C.unit hZ lag).toLinearMap ∘ₗ C.phi Z W (lag _) (lag _) ∘ₗ
        (C.tensor hZ lag (S := ⟨S.manifold.reverse, αbar, σbar⟩) h).toLinearMap)) := by
  let L := lag S.manifold
  obtain ⟨σbar, σ, h, q, h₀, h₁, hq, hp⟩ := Z.isPerfPair_pairing (S.ext L)
  let Sbar : SpinP1Surface := ⟨S.manifold.reverse, S.toP1Surface.reverse.p1Structure, σbar⟩
  let Lbar : Sbar.manifold.Lagr := ⟨L.1, (S.ext L).toExtendedSurface.reverse.isLagrangian⟩
  have h' : Sbar.IsSum S σ (Sbar.p1Structure.sum S.p1Structure) :=
    ⟨h, Manifold.P1Lift.isPullback_sum_inl _ _, Manifold.P1Lift.isPullback_sum_inr _ _⟩
  let W : SpinP1Bordism (Sbar.union S σ _) SpinP1Surface.empty :=
    .ofP1Cobordism (P1Cobordism.cylinder S.toP1Surface).bendOut q h₀ h₁
  refine ⟨σbar, _, σ, _, h', W, ⟨W.p1Structure, q, W.p1_inCollar, W.p1_outCollar, h₀, h₁,
    fun _ _ => rfl, hq, rfl⟩, ?_⟩
  have hk : C.c W.toP1Cobordism (Lbar.sum L) bot *
      C.v Sbar.toP1Surface S.toP1Surface Lbar L ≠ 0 :=
    mul_ne_zero (C.c_ne_zero W.toP1Cobordism _ _) (C.v_ne_zero Sbar.toP1Surface S.toP1Surface _ _)
  let e := (C.chg hZ (S := Sbar) (lag Sbar.manifold) Lbar).trans
    (LinearEquiv.smulOfNeZero ℂ _ _ hk)
  let P := TensorProduct.curry (Z.unit.toLinearMap ∘ₗ
    Z.map (W.ext (Lbar.sum L) bot 0) ∘ₗ (Z.tensor (Sbar.ext Lbar) (S.ext L) σ h).toLinearMap)
  have : P.IsPerfPair := hp
  have key := LinearMap.IsPerfPair.compl₁₂ P e (LinearEquiv.refl ℂ (Z.space (S.ext L)))
  refine (congrArg LinearMap.IsPerfPair (LinearMap.ext fun x => LinearMap.ext fun y => ?_)).mpr key
  have e₁ : C.tensor hZ lag h' (x ⊗ₜ[ℂ] y) =
      C.chg hZ (S := Sbar.union S σ _) (Lbar.sum L) _
        (C.ten Z h' Lbar L (C.chg hZ (S := Sbar) _ Lbar x ⊗ₜ[ℂ] y)) :=
    C.tensor_left hZ lag h' Lbar x y
  have e₂ : C.unit hZ lag (C.phi Z W _ (lag _) (C.tensor hZ lag h' (x ⊗ₜ[ℂ] y))) =
      Z.unit (C.phi Z W (Lbar.sum L) bot
        (C.ten Z h' Lbar L (C.chg hZ (S := Sbar) _ Lbar x ⊗ₜ[ℂ] y))) := by
    rw [e₁]
    exact congrArg Z.unit ((congrArg (C.chg hZ (S := SpinP1Surface.empty) _ bot)
      (C.phi_chg hZ W _ _ _ _)).trans (C.chg_phi hZ W _ _ bot _))
  refine e₂.trans ((congrArg Z.unit (C.phi_ten_apply h' W Lbar L bot _)).trans
    ((LinearEquiv.map_smul Z.unit _ _).trans ?_))
  exact (LinearMap.congr_fun (LinearMap.map_smul P (C.c W.toP1Cobordism (Lbar.sum L) bot *
    C.v Sbar.toP1Surface S.toP1Surface Lbar L) (C.chg hZ (S := Sbar) _ Lbar x)) y).symm

omit hZ lag in
/-- The space of the surface without points is even. -/
theorem parity_empty' (L : SpinP1Surface.empty.manifold.Lagr)
    (x : Z.space (SpinP1Surface.empty.ext L)) : Z.parity _ x = x := by
  have : Subsingleton (singularCohomologyB ℝ SpinP1Surface.empty.manifold.carrier ℝ 1) :=
    subsingleton_cohomology_of_isEmpty P1Surface.empty.manifold
  obtain rfl : L = bot := Subtype.ext (Subsingleton.elim _ _)
  exact Z.parity_empty x

/-- The theory on bordisms with `p₁`-structure. -/
def theory : SpinP1TQFT where
  space S := Z.space (S.ext (lag S.manifold))
  addCommGroup _ := inferInstance
  module _ := inferInstance
  finiteDimensional _ := Z.finiteDimensional _
  parity _ := Z.parity _
  map W := C.phi Z W _ _
  tensor _ _ _ _ h := C.tensor hZ lag h
  unit := C.unit hZ lag
  parity_parity _ := Z.parity_parity _
  parity_empty := parity_empty' _
  map_parity W := C.phi_parity Z W _ _
  tensor_parity _ _ _ _ h x y := C.tensor_parity hZ lag h x y
  map_congr _ _ h := C.phi_congr Z h _ _
  map_gluing _ _ _ _ _ h := C.phi_gluing hZ h _ _ _
  map_cylinder S := ⟨_, SpinP1Bordism.isMappingCylinder_cylinder S, C.phi_cylinder Z _⟩
  map_sum _ _ _ _ h₀ _ _ h₁ _ hX x y := C.map_sum hZ lag h₀ h₁ hX x y
  map_associator _ _ _ _ _ h _ _ h' _ _ k _ _ k' := C.map_associator hZ lag h h' k k'
  map_leftUnitor _ _ _ h := C.map_leftUnitor hZ lag h
  map_rightUnitor _ _ _ h := C.map_rightUnitor hZ lag h
  map_braiding _ _ _ _ h _ _ h' := C.map_braiding hZ lag h h'
  isPerfPair_pairing S := C.isPerfPair_pairing hZ lag S

/-- Its numbers. -/
theorem closedValue_theory (X : SpinP1Bordism SpinP1Surface.empty SpinP1Surface.empty) :
    (C.theory hZ lag).closedValue X =
      C.c X.toP1Cobordism bot bot * Z.closedValue X.toSpinBordism 0 :=
  (congrArg Z.unit ((congrArg (C.chg hZ (S := SpinP1Surface.empty) _ bot)
    (C.phi_chg hZ X bot _ _ (Z.unit.symm 1))).trans (C.chg_phi hZ X bot _ bot _))).trans
    (LinearEquiv.map_smul Z.unit _ _)

end BordismB.P1Scalars
