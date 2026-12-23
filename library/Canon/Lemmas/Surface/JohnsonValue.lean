/-
The algebra of Johnson values on a free group with the boundary word as the relator.
-/
import Canon.Lemmas.GroupTheory.SurfaceRelatorRigidity
import Canon.Lemmas.LinearAlgebra.ExteriorContraction
import Canon.Lemmas.Surface.BoundaryCupValue
import Canon.Surface.JohnsonHomomorphism

/-!
# Johnson values on a free group

Let `F` be free on the `aᵢ`, `bᵢ`, with classes `c` forming a basis of an abelian group `A`, and
let `Q` be plus or minus the symplectic form in that basis.  An endomorphism `θ` of `F` that fixes
`∏ ⁅aᵢ, bᵢ⁆` and is trivial on `A` has exactly one Johnson value in `⋀³A`; values add under
composition; a value may be checked on the generators.

## Main results

* `Surface.isJohnsonValue_iff_of_mulEquiv`: transport along an isomorphism.
* `Surface.IsJohnsonValue.eq`, `Surface.IsJohnsonValue.comp`: uniqueness and additivity.
* `Surface.exists_isJohnsonValue`: existence.
* `Surface.isJohnsonValue_smul_of_generators`: recognition of a decomposable value.
-/

open scoped commutatorElement

namespace Surface

variable {G K A : Type*} [Group G] [Group K] [AddCommGroup A] [Module ℤ A]

/-- A homomorphism maps a product of commutators of a family to the product of the images. -/
private theorem map_prod_ofFn_commutatorElement {n : ℕ} (f : G →* K) (y z : Fin n → G) :
    f (List.ofFn fun i => ⁅y i, z i⁆).prod = (List.ofFn fun i => ⁅f (y i), f (z i)⁆).prod := by
  rw [map_list_prod, List.map_ofFn]
  exact congrArg List.prod (List.ofFn_inj.2 (funext fun i => map_commutatorElement f _ _))

/-- Transport of a Johnson value along an isomorphism, one direction. -/
private theorem isJohnsonValue_of_mulEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K)
    {h : G → A} {h' : K → A} {Q : LinearMap.BilinForm ℤ A} {θ : G → G} {θ' : K → K}
    {t : ⋀[ℤ]^3 A} (hh : ∀ x, h' (e x) = h x) (hθ : ∀ x, e (θ x) = θ' (e x))
    (ht : IsJohnsonValue h Q θ t) : IsJohnsonValue h' Q θ' t := by
  intro a
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨n, y, z, hy, hw⟩ := ht x
  refine ⟨n, fun i => e (y i), fun i => e (z i), ?_, by simpa [hh] using hw⟩
  have h := Subgroup.map_mem_lowerCentralSeries e.toMonoidHom le_top hy
  rw [map_mul, map_mul, map_inv, map_inv, map_prod_ofFn_commutatorElement] at h
  simpa [hθ] using h

/-- Transport of Johnson values along an isomorphism of groups. -/
theorem isJohnsonValue_iff_of_mulEquiv (e : G ≃* K) {h : G → A} {h' : K → A}
    {Q : LinearMap.BilinForm ℤ A} {θ : G → G} {θ' : K → K} {t : ⋀[ℤ]^3 A}
    (hh : ∀ x, h' (e x) = h x) (hθ : ∀ x, e (θ x) = θ' (e x)) :
    IsJohnsonValue h Q θ t ↔ IsJohnsonValue h' Q θ' t :=
  ⟨isJohnsonValue_of_mulEquiv e hh hθ, isJohnsonValue_of_mulEquiv e.symm
    (fun a => by simpa using (hh (e.symm a)).symm)
    fun a => e.injective (by simp [hθ])⟩

section Free

variable {g : ℕ} {hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative A}
  (c : Module.Basis (Fin g ⊕ Fin g) ℤ A) (hc : ∀ x, (hF (FreeGroup.of x)).toAdd = c x)
  {Q : LinearMap.BilinForm ℤ A}

include hc in
/-- The elements of trivial class are the products of commutators. -/
theorem mem_lowerCentralSeries_one_iff (a : FreeGroup (Fin g ⊕ Fin g)) :
    a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 ↔ (hF a).toAdd = 0 := by
  rw [Subgroup.top_lowerCentralSeries_one]
  refine ⟨fun h => congrArg Multiplicative.toAdd (Abelianization.commutator_subset_ker hF h),
    fun h => ?_⟩
  let ψ : A →+ Additive (Abelianization (FreeGroup (Fin g ⊕ Fin g))) :=
    (c.constr ℕ fun x => Additive.ofMul (Abelianization.of (FreeGroup.of x))).toAddMonoidHom
  have hψ : ∀ b, ψ (hF b).toAdd = Additive.ofMul (Abelianization.of b) := fun b =>
    congrArg Additive.ofMul (DFunLike.congr_fun (FreeGroup.ext_hom
      (f := (AddMonoidHom.toMultiplicativeLeft ψ).comp hF) (g := Abelianization.of) fun x => by
        simp [ψ, hc]) b)
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← ofMul_eq_zero, ← hψ, h, map_zero]

/-- The wedge class of an element. -/
private def IsWedge (hF : FreeGroup (Fin g ⊕ Fin g) →* Multiplicative A)
    (w : FreeGroup (Fin g ⊕ Fin g) → ExteriorAlgebra ℤ A) : Prop :=
  (∀ u ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1,
      ∀ v, w (u * v) = w u + w v) ∧
    (∀ p q, w ⁅p, q⁆ = ExteriorAlgebra.ι ℤ (hF p).toAdd * ExteriorAlgebra.ι ℤ (hF q).toAdd) ∧
    ∀ a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2, w a = 0

namespace IsWedge

variable {w : FreeGroup (Fin g ⊕ Fin g) → ExteriorAlgebra ℤ A} (hw : IsWedge hF w)
include hw

private theorem map_one : w 1 = 0 :=
  hw.2.2 1 (one_mem _)

private theorem map_prod {n : ℕ} (y z : Fin n → FreeGroup (Fin g ⊕ Fin g)) :
    w (List.ofFn fun i => ⁅y i, z i⁆).prod =
      ∑ i, ExteriorAlgebra.ι ℤ (hF (y i)).toAdd * ExteriorAlgebra.ι ℤ (hF (z i)).toAdd := by
  induction n with
  | zero => simp [hw.map_one]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, hw.1 _ (Subgroup.commutator_mem_commutator
      (Subgroup.mem_top _) (Subgroup.mem_top _)), hw.2.1, ih, Fin.sum_univ_succ]

private theorem mem_two {a : FreeGroup (Fin g ⊕ Fin g)}
    (ha : a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1) :
    w a ∈ ⋀[ℤ]^2 A := by
  obtain ⟨n, y, z, rfl⟩ := Subgroup.exists_prod_commutatorElement ha
  rw [hw.map_prod, ExteriorAlgebra.exteriorPower, pow_two]
  exact sum_mem fun i _ => Submodule.mul_mem_mul ⟨_, rfl⟩ ⟨_, rfl⟩

private theorem congr {a a' : FreeGroup (Fin g ⊕ Fin g)}
    (_ha' : a' ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1)
    (h : a * a'⁻¹ ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    w a = w a' := by
  have h1 := hw.1 _ (Subgroup.lowerCentralSeries_antitone _ one_le_two h) a'
  rwa [inv_mul_cancel_right, hw.2.2 _ h, zero_add] at h1

private theorem map_conj {a : FreeGroup (Fin g ⊕ Fin g)}
    (ha : a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1)
    (x : FreeGroup (Fin g ⊕ Fin g)) : w (x * a * x⁻¹) = w a := by
  refine hw.congr ha ?_
  have h : x * a * x⁻¹ * a⁻¹ = ⁅a, x⁆⁻¹ := by simp only [commutatorElement_def]; group
  rw [h]
  exact inv_mem (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top x))

/-- An endomorphism that is trivial on `A` does not change the class of a commutator element. -/
private theorem map_apply {θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)}
    (hθ : ∀ x, (hF (θ x)).toAdd = (hF x).toAdd) {a : FreeGroup (Fin g ⊕ Fin g)}
    (ha : a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1) :
    w (θ a) = w a := by
  obtain ⟨n, y, z, rfl⟩ := Subgroup.exists_prod_commutatorElement ha
  rw [map_prod_ofFn_commutatorElement, hw.map_prod, hw.map_prod]
  simp only [hθ]

end IsWedge

variable {θ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)}

/-- Johnson values in terms of the wedge class. -/
private theorem isJohnsonValue_iff {w : FreeGroup (Fin g ⊕ Fin g) → ExteriorAlgebra ℤ A}
    (hw : IsWedge hF w) {θ : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g)}
    {t : ⋀[ℤ]^3 A} :
    IsJohnsonValue (fun a => (hF a).toAdd) Q θ t ↔
      ∀ a, θ a * a⁻¹ ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 ∧
        w (θ a * a⁻¹) = CliffordAlgebra.contractLeft (Q.flip (hF a).toAdd) (t : ExteriorAlgebra ℤ A) := by
  refine ⟨fun h a => ?_, fun h a => ?_⟩
  · obtain ⟨n, y, z, hy, hsum⟩ := h a
    have hP : (List.ofFn fun i => ⁅y i, z i⁆).prod ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 := by
      refine list_prod_mem fun v hv => ?_
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hv
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    refine ⟨?_, by rw [hw.congr hP hy, hw.map_prod, hsum]⟩
    have h1 := mul_mem (Subgroup.lowerCentralSeries_antitone _ one_le_two hy) hP
    rwa [inv_mul_cancel_right] at h1
  · obtain ⟨ha, hwa⟩ := h a
    obtain ⟨n, y, z, hyz⟩ := Subgroup.exists_prod_commutatorElement ha
    refine ⟨n, y, z, by rw [hyz, mul_inv_cancel]; exact one_mem _, ?_⟩
    rw [← hwa, ← hyz, hw.map_prod]

include c hc in
/-- A value may be checked on the generators. -/
private theorem isJohnsonValue_of_forall_of {w : FreeGroup (Fin g ⊕ Fin g) → ExteriorAlgebra ℤ A}
    (hw : IsWedge hF w) {t : ⋀[ℤ]^3 A}
    (h : ∀ x, θ (FreeGroup.of x) * (FreeGroup.of x)⁻¹ ∈
        (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 ∧
      w (θ (FreeGroup.of x) * (FreeGroup.of x)⁻¹) =
        CliffordAlgebra.contractLeft (Q.flip (c x)) (t : ExteriorAlgebra ℤ A)) :
    IsJohnsonValue (fun a => (hF a).toAdd) Q θ t := by
  rw [isJohnsonValue_iff hw]
  have hmul : ∀ a b, θ (a * b) * (a * b)⁻¹ = θ a * a⁻¹ * (a * (θ b * b⁻¹) * a⁻¹) := fun a b => by
    rw [map_mul]; group
  intro a
  induction a using FreeGroup.induction_on with
  | C1 => simp [hw.map_one]
  | of x => simpa [hc] using h x
  | inv_of x hx =>
    obtain ⟨h1, h2⟩ := hx
    have e : θ (FreeGroup.of x)⁻¹ * (FreeGroup.of x)⁻¹⁻¹ = (FreeGroup.of x)⁻¹ *
        (θ (FreeGroup.of x) * (FreeGroup.of x)⁻¹)⁻¹ * (FreeGroup.of x)⁻¹⁻¹ := by
      rw [map_inv]; group
    refine ⟨e ▸ Subgroup.Normal.conj_mem inferInstance _ (inv_mem h1) _, ?_⟩
    rw [e, hw.map_conj (inv_mem h1), map_inv, toAdd_inv, map_neg, map_neg, LinearMap.neg_apply,
      ← h2, eq_neg_iff_add_eq_zero, ← hw.1 _ (inv_mem h1), inv_mul_cancel, hw.map_one]
  | mul a b ha hb =>
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨h3, h4⟩ := hb
    refine ⟨hmul a b ▸ mul_mem h1 (Subgroup.Normal.conj_mem inferInstance _ h3 _), ?_⟩
    rw [hmul, hw.1 _ h1, hw.map_conj h3, h2, h4, map_mul, toAdd_mul, map_add, map_add,
      LinearMap.add_apply]

variable {k : ℤ} (hk : k * k = 1)
  (hQ : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1))

include hQ in
/-- The functional of a generator is the coordinate of its partner. -/
private theorem flip_eq (x : Fin g ⊕ Fin g) :
    Q.flip (c x) = Sum.elim (fun i => (-k) • c.coord (.inr i)) (fun i => k • c.coord (.inl i)) x := by
  classical
  refine c.ext fun y => ?_
  rw [LinearMap.BilinForm.flip_apply, hQ]
  rcases x with i | i <;> rcases y with j | j <;> rcases eq_or_ne j i with rfl | hji <;>
    simp [symplecticSum, Pi.single_apply, *] <;> aesop

include hk hQ in
/-- The coordinate of a generator is the functional of its partner, up to sign. -/
private theorem coord_eq (r : Fin g ⊕ Fin g) :
    c.coord r = Sum.elim (fun i => k • Q.flip (c (.inr i)))
      (fun i => (-k) • Q.flip (c (.inl i))) r := by
  rcases r with i | i <;> simp [flip_eq c hQ, smul_smul, hk]

include hc hk hQ in
/-- **Uniqueness** of the value. -/
theorem IsJohnsonValue.eq {θ : FreeGroup (Fin g ⊕ Fin g) → FreeGroup (Fin g ⊕ Fin g)}
    {t t' : ⋀[ℤ]^3 A} (ht : IsJohnsonValue (fun a => (hF a).toAdd) Q θ t)
    (ht' : IsJohnsonValue (fun a => (hF a).toAdd) Q θ t') : t = t' := by
  obtain ⟨w, hw⟩ : ∃ w, IsWedge hF w := FreeGroup.exists_commutatorWedge c hF
  rw [isJohnsonValue_iff hw] at ht ht'
  have h : ∀ x, CliffordAlgebra.contractLeft (Q.flip (c x)) (t : ExteriorAlgebra ℤ A) =
      CliffordAlgebra.contractLeft (Q.flip (c x)) (t' : ExteriorAlgebra ℤ A) := fun x => by
    rw [← hc x, ← (ht (FreeGroup.of x)).2, ← (ht' (FreeGroup.of x)).2]
  refine Subtype.ext (ExteriorAlgebra.eq_of_contractLeft_coord_eq c three_ne_zero t.2 t'.2
    fun r => ?_)
  rw [coord_eq c hk hQ r]
  rcases r with i | i <;> simp [h]

include c hc in
/-- **Additivity** under composition. -/
theorem IsJohnsonValue.comp {θ θ' : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g)}
    {t t' : ⋀[ℤ]^3 A} (ht : IsJohnsonValue (fun a => (hF a).toAdd) Q θ t)
    (ht' : IsJohnsonValue (fun a => (hF a).toAdd) Q θ' t') :
    IsJohnsonValue (fun a => (hF a).toAdd) Q (θ.comp θ') (t + t') := by
  obtain ⟨w, hw⟩ : ∃ w, IsWedge hF w := FreeGroup.exists_commutatorWedge c hF
  rw [isJohnsonValue_iff hw] at ht ht' ⊢
  have hθ : ∀ x, (hF (θ x)).toAdd = (hF x).toAdd := fun x => by
    have h := (mem_lowerCentralSeries_one_iff c hc _).1 (ht x).1
    rwa [map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg, sub_eq_zero] at h
  intro a
  have hmem : θ (θ' a * a⁻¹) ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 :=
    Subgroup.map_mem_lowerCentralSeries θ le_top (ht' a).1
  have e : θ.comp θ' a * a⁻¹ = θ (θ' a * a⁻¹) * (θ a * a⁻¹) := by
    rw [MonoidHom.comp_apply, map_mul, map_inv]; group
  refine ⟨e ▸ mul_mem hmem (ht a).1, ?_⟩
  rw [e, hw.1 _ hmem, hw.map_apply hθ (ht' a).1, (ht a).2, (ht' a).2,
    Submodule.coe_add, map_add, add_comm]

include hc hk hQ in
/-- **Existence** of the value of an endomorphism that is trivial on the abelianisation and fixes
the boundary word. -/
theorem exists_isJohnsonValue (hθ : ∀ x, (hF (θ x)).toAdd = (hF x).toAdd)
    (hfix : θ (surfaceRelator g) = surfaceRelator g) :
    ∃ t : ⋀[ℤ]^3 A, IsJohnsonValue (fun a => (hF a).toAdd) Q θ t := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, IsWedge hF w := FreeGroup.exists_commutatorWedge c hF
  set δ : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) :=
    fun x => θ (FreeGroup.of x) * (FreeGroup.of x)⁻¹ with hδ
  have hδ1 : ∀ x, δ x ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 :=
    fun x => (mem_lowerCentralSeries_one_iff c hc _).2 (by simp [δ, hθ])
  let T : Fin g ⊕ Fin g → ExteriorAlgebra ℤ A :=
    Sum.elim (fun i => k • w (δ (.inr i))) (fun i => -(k • w (δ (.inl i))))
  have hT : ∀ r, T r ∈ ⋀[ℤ]^2 A := by
    rintro (i | i) <;> simp only [T, Sum.elim_inl, Sum.elim_inr]
    · exact zsmul_mem (hw.mem_two (hδ1 _)) _
    · exact neg_mem (zsmul_mem (hw.mem_two (hδ1 _)) _)
  -- the coefficients
  let D : Fin g ⊕ Fin g → Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) → ℤ := fun p q a =>
    ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (c.coord q)
      (CliffordAlgebra.contractLeft (c.coord p) (w a)))
  let n : Fin g ⊕ Fin g → (FreeGroup (Fin g ⊕ Fin g) →* Multiplicative ℤ) := fun p =>
    (AddMonoidHom.toMultiplicative (c.coord p).toAddMonoidHom).comp hF
  have hcyc := cyclic_of_map_surfaceRelator θ hδ1 hfix n
    (fun p x => by simp [n, hc, Finsupp.single_apply]) D
    (fun p q u hu v => by simp only [D, hw.1 u hu v, map_add])
    (fun p q a b => by
      simp only [D, hw.2.1, ExteriorAlgebra.algebraMapInv_contractLeft_contractLeft]
      rfl)
  let C : Fin g ⊕ Fin g → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ := fun r p q =>
    ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (c.coord q)
      (CliffordAlgebra.contractLeft (c.coord p) (T r)))
  have hC : ∀ p q r, C p q r = C r p q := fun p q r => by
    have h := congrArg (k * ·) (hcyc p q r)
    rcases p with p | p <;> rcases r with r | r <;>
      · simp only [C, T, Sum.elim_inl, Sum.elim_inr, map_neg, map_zsmul, smul_eq_mul]
        simpa only [D, Sum.elim_inl, Sum.elim_inr, mul_neg] using h
  have halt : ∀ r p q, C r p q = -C r q p := fun r p q => by
    simp only [C]
    rw [CliffordAlgebra.contractLeft_comm, map_neg]
  have hdiag : ∀ r p, C r p p = 0 := fun r p => by
    simp [C, CliffordAlgebra.contractLeft_contractLeft]
  -- contractions of elements of degree one are determined by the coefficients
  have hone : ∀ {v v' : ExteriorAlgebra ℤ A}, v ∈ ⋀[ℤ]^1 A → v' ∈ ⋀[ℤ]^1 A →
      (∀ q, ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (c.coord q) v) =
        ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft (c.coord q) v')) → v = v' := by
    intro v v' hv hv' h
    refine ExteriorAlgebra.eq_of_contractLeft_coord_eq c one_ne_zero hv hv' fun q => ?_
    obtain ⟨a, ha⟩ : ∃ a, algebraMap ℤ _ a = CliffordAlgebra.contractLeft (c.coord q) v := by
      simpa [ExteriorAlgebra.exteriorPower, Submodule.one_eq_range] using
        ExteriorAlgebra.contractLeft_mem (c.coord q) (n := 0) hv
    obtain ⟨a', ha'⟩ : ∃ a, algebraMap ℤ _ a = CliffordAlgebra.contractLeft (c.coord q) v' := by
      simpa [ExteriorAlgebra.exteriorPower, Submodule.one_eq_range] using
        ExteriorAlgebra.contractLeft_mem (c.coord q) (n := 0) hv'
    have h' := h q
    rw [← ha, ← ha', ExteriorAlgebra.algebraMap_leftInverse A a,
      ExteriorAlgebra.algebraMap_leftInverse A a'] at h'
    rw [← ha, ← ha', h']
  obtain ⟨t, ht, htT⟩ := ExteriorAlgebra.exists_contractLeft_coord_eq c T hT
    (fun r => hone (ExteriorAlgebra.contractLeft_mem _ (hT r)) (zero_mem _) fun q => by
      have h := hC r r q
      change C r r q = _
      rw [h, hdiag q r]
      simp)
    fun r p => hone (ExteriorAlgebra.contractLeft_mem _ (hT r))
      (neg_mem (ExteriorAlgebra.contractLeft_mem _ (hT p))) fun q => by
        change C r p q = _
        rw [map_neg, map_neg, hC r p q, halt q r p, ← hC p r q]
  refine ⟨⟨t, ht⟩, isJohnsonValue_of_forall_of c hc hw fun x => ⟨hδ1 x, ?_⟩⟩
  change w (δ x) = CliffordAlgebra.contractLeft (Q.flip (c x)) t
  rw [flip_eq c hQ x]
  rcases x with i | i <;>
    simp [htT, T, Algebra.smul_def, ← mul_assoc, ← Int.cast_mul, hk]

include c hc in
/-- **Recognition.** An endomorphism whose displacement on the generators is that of the element
`c i ∧ c j ∧ c l` has `k • (c i ∧ c j ∧ c l)` as its value. -/
theorem isJohnsonValue_smul_of_generators
    (hQ : ∀ x y, Q (c x) (c y) = k * symplecticSum (Pi.single x 1) (Pi.single y 1)) (hk : k * k = 1)
    {i j l : Fin g ⊕ Fin g}
    (h : ∀ y, θ (FreeGroup.of y) * (FreeGroup.of y)⁻¹ *
      (⁅FreeGroup.of j, FreeGroup.of l⁆ ^ symplecticSum (Pi.single i 1) (Pi.single y 1) *
        ⁅FreeGroup.of l, FreeGroup.of i⁆ ^ symplecticSum (Pi.single j 1) (Pi.single y 1) *
        ⁅FreeGroup.of i, FreeGroup.of j⁆ ^ symplecticSum (Pi.single l 1) (Pi.single y 1))⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    IsJohnsonValue (fun a => (hF a).toAdd) Q θ
      (k • exteriorPower.ιMulti ℤ 3 ![c i, c j, c l]) := by
  obtain ⟨w, hw⟩ : ∃ w, IsWedge hF w := FreeGroup.exists_commutatorWedge c hF
  have hcomm : ∀ a b : FreeGroup (Fin g ⊕ Fin g),
      ⁅a, b⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 := fun a b =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have hzpow : ∀ a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1,
      ∀ n : ℤ, w (a ^ n) = n • w a := by
    intro a ha n
    induction n with
    | zero => simp [hw.map_one]
    | succ n ih => rw [zpow_add_one, hw.1 _ (zpow_mem ha _), ih, add_zsmul, one_zsmul]
    | pred n ih =>
      rw [zpow_sub_one, hw.1 _ (zpow_mem ha _), ih, sub_zsmul, one_zsmul,
        add_right_inj, eq_neg_iff_add_eq_zero, ← hw.1 _ (inv_mem ha), inv_mul_cancel, hw.map_one]
  refine isJohnsonValue_of_forall_of c hc hw fun y => ?_
  have hD := mul_mem (mul_mem (zpow_mem (hcomm (FreeGroup.of j) (FreeGroup.of l))
      (symplecticSum (Pi.single i 1) (Pi.single y 1)))
    (zpow_mem (hcomm (FreeGroup.of l) (FreeGroup.of i))
      (symplecticSum (Pi.single j 1) (Pi.single y 1))))
    (zpow_mem (hcomm (FreeGroup.of i) (FreeGroup.of j))
      (symplecticSum (Pi.single l 1) (Pi.single y 1)))
  refine ⟨?_, ?_⟩
  · have h1 := mul_mem (Subgroup.lowerCentralSeries_antitone _ one_le_two (h y)) hD
    rwa [inv_mul_cancel_right] at h1
  · rw [hw.congr hD (h y), hw.1 _ (mul_mem (zpow_mem (hcomm _ _) _) (zpow_mem (hcomm _ _) _)),
      hw.1 _ (zpow_mem (hcomm _ _) _), hzpow _ (hcomm _ _), hzpow _ (hcomm _ _),
      hzpow _ (hcomm _ _), hw.2.1, hw.2.1, hw.2.1, hc, hc, hc]
    simp only [AddSubgroupClass.coe_zsmul, exteriorPower.ιMulti_apply_coe, map_zsmul]
    rw [show ExteriorAlgebra.ιMulti ℤ 3 ![c i, c j, c l] =
        ExteriorAlgebra.ι ℤ (c i) * ExteriorAlgebra.ι ℤ (c j) * ExteriorAlgebra.ι ℤ (c l) by
      simp [ExteriorAlgebra.ιMulti_apply, mul_assoc],
      ExteriorAlgebra.contractLeft_ι_mul_ι_mul_ι]
    simp [hQ, Algebra.smul_def, ← mul_assoc, ← Int.cast_mul, hk, add_assoc]

end Free

end Surface
