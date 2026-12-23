import Canon.Lemmas.Soergel.Yified.Reduction
import Canon.Lemmas.Soergel.Yified.NaturalHomotopy
import Canon.Lemmas.Soergel.KoszulLast

/-!
# Maps of Hochschild cohomology given on Koszul cochains

A linear map between the Koszul cochains of two complexes, possibly over different numbers of
variables, that commutes with the Koszul differentials gives a map of Hochschild cohomology. Such
a pair of maps, inverse to each other up to a homotopy that anticommutes with the homotopies `ξ`,
gives an isomorphism of the homologies of the differentials `d + ∑ y ξ`.

## Main definitions

* `Soergel.BimoduleComplex.cochainMap`: the induced map on Hochschild cohomology.
* `Soergel.OperatorHomology.negEquiv`: an operator and its negative have the same homology.

## Main results

* `Soergel.BimoduleComplex.exists_yEquiv_of_retraction`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

namespace OperatorHomology

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An operator and its negative have the same homology. -/
def negEquiv (D : Module.End R V) : OperatorHomology (-D) ≃ₗ[R] OperatorHomology D :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ _ _ (Submodule.inclusion (le_of_eq (LinearMap.ker_neg D)))
      (by rintro ⟨_, _⟩ ⟨w, rfl⟩; exact ⟨-w, map_neg D w⟩))
    (Submodule.mapQ _ _ (Submodule.inclusion (le_of_eq (LinearMap.ker_neg D).symm))
      (by rintro ⟨_, _⟩ ⟨w, rfl⟩; exact ⟨-w, (map_neg (-D) w).trans (neg_neg _)⟩))
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))
    (Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl))

theorem negEquiv_comp_act (D P : Module.End R V) (h : Commute (-D) P) (h' : Commute D P) :
    (negEquiv D).toLinearMap ∘ₗ act P h = act P h' ∘ₗ (negEquiv D).toLinearMap :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

end OperatorHomology

namespace BimoduleComplex

variable {k : Type} [CommRing k] {p q r : ℕ} (M : BimoduleComplex k p) (N : BimoduleComplex k q)

/-- A family on all sets of variables and the cochain that it gives for all the variables. -/
def cochainEquiv : (Finset (Fin p) → M.carrier) ≃ₗ[k] M.KoszulCochains Finset.univ :=
  LinearEquiv.funCongrLeft k M.carrier (Equiv.subtypeUnivEquiv fun I => I.subset_univ)

theorem cochainEquiv_apply (φ : Finset (Fin p) → M.carrier) :
    M.cochainEquiv φ = M.univCochain φ :=
  rfl

theorem koszulOn_cochainEquiv (φ : Finset (Fin p) → M.carrier) :
    M.koszulOn Finset.univ (M.cochainEquiv φ) = M.cochainEquiv (M.koszulD φ) :=
  (M.univCochain_koszulD φ).symm

theorem cochainEquiv_symm_koszulOn (v : M.KoszulCochains Finset.univ) :
    M.cochainEquiv.symm (M.koszulOn Finset.univ v) = M.koszulD (M.cochainEquiv.symm v) := by
  conv_lhs => rw [← M.cochainEquiv.apply_symm_apply v, koszulOn_cochainEquiv,
    LinearEquiv.symm_apply_apply]

/-- The class of a Koszul cocycle. -/
def totalClass : ↥(LinearMap.ker M.koszulD) →ₗ[k] M.HochschildTotal Finset.univ :=
  ((M.koszulBoundaries Finset.univ).submoduleOf (LinearMap.ker (M.koszulOn Finset.univ))).mkQ ∘ₗ
    (M.cochainEquiv.toLinearMap ∘ₗ (LinearMap.ker M.koszulD).subtype).codRestrict _ fun φ => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, koszulOn_cochainEquiv,
        Submodule.subtype_apply, LinearMap.mem_ker.mp φ.2, map_zero]

theorem totalClass_surjective : Function.Surjective M.totalClass := by
  intro z
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine ⟨⟨M.cochainEquiv.symm v.1, ?_⟩, congrArg Submodule.Quotient.mk (Subtype.ext
    (M.cochainEquiv.apply_symm_apply v.1))⟩
  rw [LinearMap.mem_ker, ← cochainEquiv_symm_koszulOn, LinearMap.mem_ker.mp v.2, map_zero]

theorem totalClass_eq_of_sub {φ ψ : ↥(LinearMap.ker M.koszulD)}
    {χ : Finset (Fin p) → M.carrier} (h : φ.1 - ψ.1 = M.koszulD χ) :
    M.totalClass φ = M.totalClass ψ := by
  refine (Submodule.Quotient.eq _).mpr ⟨M.cochainEquiv χ, ?_⟩
  rw [koszulOn_cochainEquiv, ← h, map_sub]
  rfl

variable {M N}

/-- The map of Hochschild cohomology of a map of cochains that commutes with the Koszul
differentials. -/
def cochainMap (L : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin q) → N.carrier))
    (hL : ∀ φ, N.koszulD (L φ) = L (M.koszulD φ)) :
    M.HochschildTotal Finset.univ →ₗ[k] N.HochschildTotal Finset.univ :=
  Submodule.mapQ _ _
    ((N.cochainEquiv.toLinearMap ∘ₗ L ∘ₗ M.cochainEquiv.symm.toLinearMap).restrict fun v hv => by
      rw [LinearMap.mem_ker] at hv ⊢
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [koszulOn_cochainEquiv, hL, ← cochainEquiv_symm_koszulOn, hv, map_zero, map_zero,
        map_zero])
    (by
      rintro ⟨_, _⟩ ⟨ψ, rfl⟩
      refine ⟨N.cochainEquiv (L (M.cochainEquiv.symm ψ)), ?_⟩
      rw [koszulOn_cochainEquiv, hL, ← cochainEquiv_symm_koszulOn]
      rfl)

theorem cochainMap_totalClass (L : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin q) → N.carrier))
    (hL : ∀ φ, N.koszulD (L φ) = L (M.koszulD φ)) (φ : ↥(LinearMap.ker M.koszulD)) :
    cochainMap L hL (M.totalClass φ) = N.totalClass
      ⟨L φ.1, by rw [LinearMap.mem_ker, hL, LinearMap.mem_ker.mp φ.2, map_zero]⟩ :=
  congrArg Submodule.Quotient.mk (Subtype.ext
    (congrArg (N.cochainEquiv ∘ L) (M.cochainEquiv.symm_apply_apply φ.1)))

/-- The action on cohomology of an operator of the complex, on classes. -/
theorem hochschildEnd_totalClass (f : M.biCentralizer) (φ : ↥(LinearMap.ker M.koszulD))
    (h : LinearMap.compLeft (f : Module.End k M.carrier) (Finset (Fin p)) φ.1 ∈
      LinearMap.ker M.koszulD) :
    M.hochschildEnd Finset.univ f (M.totalClass φ) = M.totalClass ⟨_, h⟩ :=
  rfl

theorem koszulD_compLeft_of_mem {f : Module.End k M.carrier} (hf : f ∈ M.biCentralizer)
    (φ : Finset (Fin p) → M.carrier) :
    M.koszulD (LinearMap.compLeft f (Finset (Fin p)) φ) =
      LinearMap.compLeft f (Finset (Fin p)) (M.koszulD φ) :=
  M.univCochain_injective <| by
    rw [univCochain_koszulD]
    refine (LinearMap.congr_fun (M.commute_componentwise_koszulOn Finset.univ hf).eq.symm
      (M.univCochain φ)).trans ?_
    rw [Module.End.mul_apply, ← univCochain_koszulD]
    rfl

/-- Wedging a family with an exterior generator. -/
def familyWedge (k : Type) [CommRing k] (V : Type) [AddCommGroup V] [Module k V] (i : Fin p) :
    (Finset (Fin p) → V) →ₗ[k] (Finset (Fin p) → V) :=
  LinearMap.pi fun I => if i ∈ I then koszulSign I i • LinearMap.proj (I.erase i) else 0

theorem familyWedge_apply {V : Type} [AddCommGroup V] [Module k V] (i : Fin p)
    (φ : Finset (Fin p) → V) (I : Finset (Fin p)) :
    familyWedge k V i φ I = if i ∈ I then koszulSign I i • φ (I.erase i) else 0 := by
  rw [familyWedge, LinearMap.pi_apply]
  split <;> rfl

theorem cochainEquiv_familyWedge (i : Fin p) (φ : Finset (Fin p) → M.carrier) :
    M.cochainEquiv (familyWedge k M.carrier i φ) =
      M.exteriorMul Finset.univ i (M.cochainEquiv φ) := by
  funext I
  rw [exteriorMul_apply, cochainEquiv_apply, LinearMap.funLeft_apply, familyWedge_apply]
  rfl

theorem hochschildWedge_totalClass (i : Fin p) (φ : ↥(LinearMap.ker M.koszulD))
    (h : familyWedge k M.carrier i φ.1 ∈ LinearMap.ker M.koszulD) :
    M.hochschildWedge Finset.univ i (M.totalClass φ) = M.totalClass ⟨_, h⟩ :=
  congrArg Submodule.Quotient.mk (Subtype.ext (cochainEquiv_familyWedge i φ.1).symm)

theorem familyWedge_mem_ker (i : Fin p) (φ : ↥(LinearMap.ker M.koszulD)) :
    familyWedge k M.carrier i φ.1 ∈ LinearMap.ker M.koszulD := by
  refine LinearMap.mem_ker.mpr (M.cochainEquiv.injective ?_)
  rw [← koszulOn_cochainEquiv, cochainEquiv_familyWedge, map_zero, ← Module.End.mul_apply,
    M.koszulOn_mul_wedge, LinearMap.neg_apply, Module.End.mul_apply, koszulOn_cochainEquiv,
    LinearMap.mem_ker.mp φ.2, map_zero, map_zero, neg_zero]

theorem mem_hochschildPiece_totalClass {a j b : ℤ} {z : M.HochschildTotal Finset.univ}
    (hz : z ∈ M.hochschildPiece Finset.univ a j b) :
    ∃ φ : ↥(LinearMap.ker M.koszulD), φ.1 ∈ M.hochschildCochain a j b ∧ M.totalClass φ = z := by
  obtain ⟨v, ⟨φ, hφ, hv⟩, rfl⟩ := hz
  refine ⟨⟨φ, LinearMap.mem_ker.mpr (M.cochainEquiv.injective ?_)⟩, hφ,
    congrArg Submodule.Quotient.mk (Subtype.ext hv)⟩
  rw [← koszulOn_cochainEquiv, map_zero, cochainEquiv_apply, hv]
  exact v.2

theorem totalClass_mem_hochschildPiece {a j b : ℤ} {φ : ↥(LinearMap.ker M.koszulD)}
    (hφ : φ.1 ∈ M.hochschildCochain a j b) :
    M.totalClass φ ∈ M.hochschildPiece Finset.univ a j b :=
  ⟨_, ⟨φ.1, hφ, rfl⟩, rfl⟩

/-- A map of cochains of tridegree `(u, v, w)` maps the tridegrees of cohomology accordingly. -/
theorem cochainMap_mem_hochschildPiece
    {L : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin q) → N.carrier)}
    {hL : ∀ φ, N.koszulD (L φ) = L (M.koszulD φ)} {u v w : ℤ}
    (hmem : ∀ a j b φ, φ ∈ M.hochschildCochain a j b →
      L φ ∈ N.hochschildCochain (a + u) (j + v) (b + w))
    {a j b : ℤ} {z : M.HochschildTotal Finset.univ}
    (hz : z ∈ M.hochschildPiece Finset.univ a j b) :
    cochainMap L hL z ∈ N.hochschildPiece Finset.univ (a + u) (j + v) (b + w) := by
  obtain ⟨φ, hφ, rfl⟩ := mem_hochschildPiece_totalClass hz
  rw [cochainMap_totalClass]
  exact totalClass_mem_hochschildPiece (hmem a j b φ.1 hφ)

section Retraction

variable {ι : Type} {κ : Type} [Fintype κ]

theorem lTensor_mem_extensionPiece_of_shift
    {f : M.HochschildTotal Finset.univ →ₗ[k] N.HochschildTotal Finset.univ} {u v w : ℤ}
    (hf : ∀ a j b z, z ∈ M.hochschildPiece Finset.univ a j b →
      f z ∈ N.hochschildPiece Finset.univ (a + u) (j + v) (b + w)) {a j b : ℤ}
    {t : MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ}
    (ht : t ∈ extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b) :
    LinearMap.lTensor (MvPolynomial ι k) f t ∈
      extensionPiece (fun a b => N.hochschildPiece Finset.univ a (j + v) b) (a + u) (b + w) := by
  induction ht using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨m, z, hz, rfl⟩ := ht
    rw [LinearMap.lTensor_tmul]
    refine monomial_tmul_mem_extensionPiece m ?_
    have := hf _ _ _ z hz
    rwa [add_right_comm, add_sub_right_comm]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem extensionDifferential_comp_lTensor {V W : Type} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (c : κ → ι) {d : Module.End k V} {ξ : κ → Module.End k V}
    {d' : Module.End k W} {ξ' : κ → Module.End k W} {f : V →ₗ[k] W} (hd : d' ∘ₗ f = f ∘ₗ d)
    (hξ : ∀ i, ξ' i ∘ₗ f = f ∘ₗ ξ i) :
    extensionDifferential c d' ξ' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) f =
      LinearMap.lTensor (MvPolynomial ι k) f ∘ₗ extensionDifferential c d ξ := by
  refine TensorProduct.ext' fun P v => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, extensionDifferential,
    LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, map_add, map_sum,
    scalarEnd_tmul, coeffMulX, coeffEnd_tmul]
  refine congrArg₂ (· + ·) (congrArg _ (LinearMap.congr_fun hd v)) ?_
  exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.congr_fun (hξ i) v)

/-- A linear map that intertwines two operators does so with polynomial coefficients. -/
theorem lTensor_comp_scalarEnd {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {f : V →ₗ[k] W} {P : Module.End k V} {P' : Module.End k W}
    (h : f ∘ₗ P = P' ∘ₗ f) :
    LinearMap.lTensor (MvPolynomial ι k) f ∘ₗ scalarEnd ι P =
      scalarEnd ι P' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) f :=
  TensorProduct.ext' fun s t => congrArg (s ⊗ₜ[k] ·) (LinearMap.congr_fun h t)

/-- A retraction of Hochschild cohomology that commutes with `d` and the `ξ`, with a homotopy
that anticommutes with the `ξ`, gives an isomorphism of the homologies of `d + ∑ y ξ` which
shifts the tridegrees, commutes with the variables and transports the operators on polynomials
with coefficients in the cohomology that the projection intertwines. -/
theorem exists_yEquiv_of_retraction (c : κ → ι) (u v w : ℤ)
    (d : Module.End k (M.HochschildTotal Finset.univ))
    (ξ : κ → Module.End k (M.HochschildTotal Finset.univ))
    (d' : Module.End k (N.HochschildTotal Finset.univ))
    (ξ' : κ → Module.End k (N.HochschildTotal Finset.univ))
    (A : M.HochschildTotal Finset.univ →ₗ[k] N.HochschildTotal Finset.univ)
    (B : N.HochschildTotal Finset.univ →ₗ[k] M.HochschildTotal Finset.univ)
    (H : Module.End k (M.HochschildTotal Finset.univ))
    (hAd : d' ∘ₗ A = A ∘ₗ d) (hAξ : ∀ i, ξ' i ∘ₗ A = A ∘ₗ ξ i)
    (hBd : d ∘ₗ B = B ∘ₗ d') (hBξ : ∀ i, ξ i ∘ₗ B = B ∘ₗ ξ' i)
    (hAB : A ∘ₗ B = LinearMap.id) (hH : B ∘ₗ A - LinearMap.id = d * H + H * d)
    (hHξ : ∀ i, ξ i * H + H * ξ i = 0)
    (hA : ∀ a j b z, z ∈ M.hochschildPiece Finset.univ a j b →
      A z ∈ N.hochschildPiece Finset.univ (a + u) (j + v) (b + w))
    (hB : ∀ a j b z, z ∈ N.hochschildPiece Finset.univ a j b →
      B z ∈ M.hochschildPiece Finset.univ (a + -u) (j + -v) (b + -w)) :
    ∃ e : OperatorHomology (extensionDifferential c d ξ) ≃ₗ[k]
        OperatorHomology (extensionDifferential c d' ξ'),
      (∀ a j b : ℤ, (yHomologyPiece (extensionDifferential c d ξ) a j b).map e.toLinearMap =
        yHomologyPiece (extensionDifferential c d' ξ') (a + u) (j + v) (b + w)) ∧
      (∀ x (hx : Commute (extensionDifferential c d ξ) (coeffMulX _ x))
        (hx' : Commute (extensionDifferential c d' ξ') (coeffMulX _ x)),
        e.toLinearMap ∘ₗ OperatorHomology.act _ hx =
          OperatorHomology.act _ hx' ∘ₗ e.toLinearMap) ∧
      ∀ (P : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal Finset.univ))
        (P' : Module.End k (MvPolynomial ι k ⊗[k] N.HochschildTotal Finset.univ)),
        LinearMap.lTensor (MvPolynomial ι k) A ∘ₗ P =
            P' ∘ₗ LinearMap.lTensor (MvPolynomial ι k) A →
        ∀ (h : Commute (extensionDifferential c d ξ) P)
          (h' : Commute (extensionDifferential c d' ξ') P'),
          e.toLinearMap ∘ₗ OperatorHomology.act _ h =
            OperatorHomology.act _ h' ∘ₗ e.toLinearMap := by
  let F := LinearMap.lTensor (MvPolynomial ι k) A
  let G := LinearMap.lTensor (MvPolynomial ι k) B
  have hF := extensionDifferential_comp_lTensor c hAd hAξ
  have hG := extensionDifferential_comp_lTensor c hBd hBξ
  have hGF : G ∘ₗ F - LinearMap.id = extensionDifferential c d ξ ∘ₗ scalarEnd ι H +
      scalarEnd ι H ∘ₗ extensionDifferential c d ξ := by
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_id, ← LinearMap.lTensor_sub]
    exact extensionDifferential_add_anticomm c hH hHξ
  have hFG : F ∘ₗ G = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, hAB, LinearMap.lTensor_id]
  let e := OperatorHomology.mapEquiv F G hF hG (scalarEnd ι H) (scalarEnd ι H) hGF 0 0
    (by rw [hFG]; simp)
  refine ⟨e, fun a j b => le_antisymm ?_ ?_, fun x hx hx' =>
    (OperatorHomology.map_comp_act F hF hx hx' (TensorProduct.ext' fun _ _ => rfl)).symm,
    fun P P' hP h h' => (OperatorHomology.map_comp_act F hF h h' hP.symm).symm⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨⟨F t.1, by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hF, LinearMap.comp_apply,
          LinearMap.mem_ker.mp t.2, map_zero]⟩, lTensor_mem_extensionPiece_of_shift hA ht, rfl⟩
  · rintro z ⟨t, ht, rfl⟩
    refine ⟨OperatorHomology.map G hG (Submodule.Quotient.mk t), ⟨⟨G t.1, by
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, hG, LinearMap.comp_apply,
        LinearMap.mem_ker.mp t.2, map_zero]⟩, ?_, rfl⟩, e.apply_symm_apply _⟩
    have := lTensor_mem_extensionPiece_of_shift (ι := ι) hB ht
    rwa [add_neg_cancel_right, add_neg_cancel_right, add_neg_cancel_right] at this

theorem exists_sub_eq_koszulD {φ ψ : Finset (Fin p) → M.carrier} (h : φ = ψ) :
    ∃ χ, φ - ψ = M.koszulD χ :=
  ⟨0, by rw [sub_eq_zero.mpr h, map_zero]⟩

theorem totalClass_ext {W : Type} [AddCommGroup W] [Module k W]
    {f g : M.HochschildTotal Finset.univ →ₗ[k] W}
    (h : ∀ φ, f (M.totalClass φ) = g (M.totalClass φ)) : f = g :=
  LinearMap.ext fun z => by
    obtain ⟨φ, rfl⟩ := M.totalClass_surjective z
    exact h φ

theorem cochainMap_comp_hochschildEnd
    {L : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin q) → N.carrier)}
    (hL : ∀ φ, N.koszulD (L φ) = L (M.koszulD φ)) (f : M.biCentralizer) (g : N.biCentralizer)
    (h : ∀ φ, M.koszulD φ = 0 → ∃ χ, L (LinearMap.compLeft f.1 (Finset (Fin p)) φ) -
      LinearMap.compLeft g.1 (Finset (Fin q)) (L φ) = N.koszulD χ) :
    cochainMap L hL ∘ₗ M.hochschildEnd Finset.univ f =
      N.hochschildEnd Finset.univ g ∘ₗ cochainMap L hL := by
  refine totalClass_ext fun φ => ?_
  have h₁ : LinearMap.compLeft f.1 (Finset (Fin p)) φ.1 ∈ LinearMap.ker M.koszulD := by
    rw [LinearMap.mem_ker, koszulD_compLeft_of_mem f.2, LinearMap.mem_ker.mp φ.2, map_zero]
  have h₂ : LinearMap.compLeft g.1 (Finset (Fin q)) (L φ.1) ∈ LinearMap.ker N.koszulD := by
    rw [LinearMap.mem_ker, koszulD_compLeft_of_mem g.2, hL, LinearMap.mem_ker.mp φ.2, map_zero,
      map_zero]
  obtain ⟨χ, hχ⟩ := h φ.1 (LinearMap.mem_ker.mp φ.2)
  simp only [LinearMap.comp_apply]
  rw [hochschildEnd_totalClass f φ h₁, cochainMap_totalClass, cochainMap_totalClass,
    hochschildEnd_totalClass g _ h₂]
  exact N.totalClass_eq_of_sub hχ

theorem cochainMap_comp_hochschildWedge
    {L : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin q) → N.carrier)}
    (hL : ∀ φ, N.koszulD (L φ) = L (M.koszulD φ)) (i : Fin p) (i' : Fin q)
    (h : ∀ φ, M.koszulD φ = 0 → ∃ χ, L (familyWedge k M.carrier i φ) -
      familyWedge k N.carrier i' (L φ) = N.koszulD χ) :
    cochainMap L hL ∘ₗ M.hochschildWedge Finset.univ i =
      N.hochschildWedge Finset.univ i' ∘ₗ cochainMap L hL := by
  refine totalClass_ext fun φ => ?_
  obtain ⟨χ, hχ⟩ := h φ.1 (LinearMap.mem_ker.mp φ.2)
  simp only [LinearMap.comp_apply]
  rw [hochschildWedge_totalClass i φ (familyWedge_mem_ker i φ), cochainMap_totalClass,
    cochainMap_totalClass, hochschildWedge_totalClass i' _ (familyWedge_mem_ker i' _)]
  exact N.totalClass_eq_of_sub hχ

theorem cochainMap_comp_eq_id
    {L : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin q) → N.carrier)}
    {L' : (Finset (Fin q) → N.carrier) →ₗ[k] (Finset (Fin p) → M.carrier)}
    (hL : ∀ φ, N.koszulD (L φ) = L (M.koszulD φ)) (hL' : ∀ φ, M.koszulD (L' φ) = L' (N.koszulD φ))
    (h : ∀ φ, L (L' φ) = φ) : cochainMap L hL ∘ₗ cochainMap L' hL' = LinearMap.id := by
  refine totalClass_ext fun φ => ?_
  rw [LinearMap.comp_apply, cochainMap_totalClass, cochainMap_totalClass, LinearMap.id_apply]
  exact congrArg N.totalClass (Subtype.ext (h φ.1))

/-- A homotopy of cochains up to coboundaries gives one of Hochschild cohomology. -/
theorem cochainMap_comp_sub_id
    {L : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin q) → N.carrier)}
    {L' : (Finset (Fin q) → N.carrier) →ₗ[k] (Finset (Fin p) → M.carrier)}
    {H : (Finset (Fin p) → M.carrier) →ₗ[k] (Finset (Fin p) → M.carrier)}
    (hL : ∀ φ, N.koszulD (L φ) = L (M.koszulD φ)) (hL' : ∀ φ, M.koszulD (L' φ) = L' (N.koszulD φ))
    (hH : ∀ φ, M.koszulD (H φ) = H (M.koszulD φ))
    (h : ∀ φ, M.koszulD φ = 0 → ∃ χ, L' (L φ) - φ -
      (LinearMap.compLeft M.d (Finset (Fin p)) (H φ) +
        H (LinearMap.compLeft M.d (Finset (Fin p)) φ)) = M.koszulD χ) :
    cochainMap L' hL' ∘ₗ cochainMap L hL - LinearMap.id =
      M.hochschildDifferential Finset.univ * cochainMap H hH +
        cochainMap H hH * M.hochschildDifferential Finset.univ := by
  refine totalClass_ext fun φ => ?_
  have hφ := LinearMap.mem_ker.mp φ.2
  have hd : ∀ ψ, M.koszulD ψ = 0 →
      LinearMap.compLeft M.d (Finset (Fin p)) ψ ∈ LinearMap.ker M.koszulD := fun ψ h => by
    rw [LinearMap.mem_ker, koszulD_compLeft_of_mem (TwistedAction.d_mem_biCentralizer M), h,
      map_zero]
  obtain ⟨χ, hχ⟩ := h φ.1 hφ
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
    Module.End.mul_apply, hochschildDifferential]
  rw [cochainMap_totalClass, cochainMap_totalClass, cochainMap_totalClass,
    hochschildEnd_totalClass _ φ (hd φ.1 hφ),
    hochschildEnd_totalClass _ _ (hd _ (by rw [hH, hφ, map_zero])), cochainMap_totalClass,
    ← map_sub, ← map_add]
  exact M.totalClass_eq_of_sub hχ

end Retraction

end BimoduleComplex

variable {k : Type} [CommRing k] {ι : Type}

theorem BimoduleComplex.map_negEquiv_yHomologyPiece {n : ℕ} {M : BimoduleComplex k n}
    {S : Finset (Fin n)}
    (D : Module.End k (MvPolynomial ι k ⊗[k] M.HochschildTotal S)) (a j b : ℤ) :
    (yHomologyPiece (-D) a j b).map (OperatorHomology.negEquiv D).toLinearMap =
      yHomologyPiece D a j b := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨⟨t.1, le_of_eq (LinearMap.ker_neg D) t.2⟩, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨Submodule.Quotient.mk ⟨t.1, le_of_eq (LinearMap.ker_neg D).symm t.2⟩,
      ⟨_, ht, rfl⟩, rfl⟩

theorem extensionDifferential_neg {V κ : Type} [AddCommGroup V] [Module k V] [Fintype κ]
    (c : κ → ι) (d : Module.End k V) (ξ : κ → Module.End k V) :
    extensionDifferential c (-d) (fun i => -ξ i) = -extensionDifferential c d ξ := by
  refine LinearMap.ext fun t => ?_
  simp only [extensionDifferential, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.sum_apply, Module.End.mul_apply, neg_add, Finset.sum_neg_distrib]

end Soergel
