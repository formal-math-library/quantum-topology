import Canon.Lemmas.Soergel.RightFreeTensor
import Canon.Lemmas.Soergel.DotSliding

/-!
# Commutators with the right action on complexes that are free on the right

On a complex that is free on the right, a family `R l` of operators is a family of commutators
`K * x' l - x' l * K` with one operator `K` as soon as `[x' m, R l]` is symmetric in `m` and `l`;
if every `R l` is homogeneous, `K` can be taken homogeneous.

## Main results

* `Soergel.BimoduleComplex.RightFree.exists_xr_commutator`.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {P : BimoduleComplex k n}

/-- The projection to a piece commutes with a homogeneous operator, with the degrees shifted. -/
theorem HasBidegree.proj_apply {f : Module.End k P.carrier} {p q : ℤ} (hf : P.HasBidegree f p q)
    (a b : ℤ) (v : P.carrier) :
    Internal.proj (fun c : ℤ × ℤ => P.piece c.1 c.2) P.isInternal (a + p, b + q) (f v) =
      f (Internal.proj (fun c : ℤ × ℤ => P.piece c.1 c.2) P.isInternal (a, b) v) := by
  refine LinearMap.congr_fun (f := (Internal.proj _ P.isInternal (a + p, b + q)) ∘ₗ f)
    (g := f ∘ₗ Internal.proj _ P.isInternal (a, b))
    (Internal.ext_of_isInternal (fun c : ℤ × ℤ => P.piece c.1 c.2) P.isInternal ?_) v
  rintro ⟨a', b'⟩ w hw
  simp only [LinearMap.coe_comp, Function.comp_apply]
  by_cases h : (a', b') = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    rw [Internal.proj_of_mem _ _ (i := (a', b')) hw,
      Internal.proj_of_mem _ _ (i := (a' + p, b' + q)) (hf a' b' w hw)]
  · rw [Internal.proj_of_mem_ne _ _ (fun e => h e.symm) hw, map_zero,
      Internal.proj_of_mem_ne _ _ (j := (a' + p, b' + q)) ?_ (hf a' b' w hw)]
    simp only [ne_eq, Prod.mk.injEq] at h ⊢
    omega

/-- If `R l` is homogeneous and is the commutator of `K₀` with `x' l` for every `l`, then so is it
for the homogeneous component of `K₀` of the complementary bidegree. -/
theorem exists_homogeneous_commutator {R : Fin n → Module.End k P.carrier} {p q : ℤ}
    (hR : ∀ l, P.HasBidegree (R l) p q) (K₀ : Module.End k P.carrier)
    (hK : ∀ l, K₀ * P.xr l - P.xr l * K₀ = R l) :
    ∃ K : Module.End k P.carrier,
      P.HasBidegree K (p - 2) q ∧ ∀ l, K * P.xr l - P.xr l * K = R l := by
  classical
  set Q : ℤ × ℤ → Submodule k P.carrier := fun c => P.piece c.1 c.2
  set π : ℤ × ℤ → Module.End k P.carrier := fun c =>
    Internal.proj Q P.isInternal (c.1 + (p - 2), c.2 + q) ∘ₗ K₀
  obtain ⟨K, hmem⟩ : ∃ K : Module.End k P.carrier, ∀ c v, v ∈ Q c → K v = π c v := by
    refine ⟨DirectSum.toModule k (ℤ × ℤ) P.carrier (fun c => π c ∘ₗ (Q c).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) P.isInternal).symm.toLinearMap, ?_⟩
    intro c v hv
    have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) P.isInternal).symm v =
        DirectSum.lof k (ℤ × ℤ) (fun c => Q c) c ⟨v, hv⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      change v = DirectSum.coeLinearMap Q _
      rw [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hsymm,
      DirectSum.toModule_lof]
    rfl
  refine ⟨K, fun a b v hv => ?_, fun l => ?_⟩
  · rw [hmem (a, b) v hv]
    exact Internal.proj_mem Q P.isInternal (a + (p - 2), b + q) _
  refine Internal.ext_of_isInternal Q P.isInternal ?_
  rintro ⟨a, b⟩ v hv
  have h := LinearMap.congr_fun (hK l) v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, sub_eq_iff_eq_add] at h
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    hmem (a + 2, b) _ (P.xr_mem l a b v hv), hmem (a, b) v hv, sub_eq_iff_eq_add]
  simp only [π, LinearMap.coe_comp, Function.comp_apply]
  have h1 := (hasBidegree_xr (M := P) l).proj_apply (a + (p - 2)) (b + q) (K₀ v)
  rw [show a + (p - 2) + 2 = a + p by ring, add_zero] at h1
  rw [h, map_add, show a + 2 + (p - 2) = a + p by ring, h1,
    Internal.proj_of_mem Q P.isInternal (i := (a + p, b + q)) (hR l a b v hv)]

/-- On a complex that is free on the right, every family `R l` for which `[x' m, R l]` is
symmetric is the family of commutators of one operator with the `x' l`. -/
theorem RightFree.exists_commutator (hP : P.RightFree) (R : Fin n → Module.End k P.carrier)
    (hR : ∀ m l, P.xr m * R l - R l * P.xr m = P.xr l * R m - R m * P.xr l) :
    ∃ K : Module.End k P.carrier, ∀ l, K * P.xr l - P.xr l * K = R l := by
  obtain ⟨W, _, _, e, he⟩ := hP
  set T : Fin n → (P.carrier × P.carrier) →ₗ[k] P.carrier × P.carrier := fun l =>
    ((P.xr l).coprod (R l)).prod (P.xr l ∘ₗ LinearMap.snd k P.carrier P.carrier)
  have hT : ∀ i j, T i ∘ₗ T j = T j ∘ₗ T i := fun i j => by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_
    · have h := LinearMap.congr_fun (hR i j) v.2
      simp only [LinearMap.sub_apply, Module.End.mul_apply, sub_eq_sub_iff_add_eq_add] at h
      show P.xr i (P.xr j v.1 + R j v.2) + R i (P.xr j v.2) =
        P.xr j (P.xr i v.1 + R i v.2) + R j (P.xr i v.2)
      rw [map_add, map_add, add_assoc, add_assoc, P.xr_comm_apply i j v.1, h]
    · exact P.xr_comm_apply i j v.2
  set φ := polyAct T hT
  have hsnd : ∀ (f : MvPolynomial (Fin n) k) (v : P.carrier × P.carrier),
      (φ f v).2 = ract P f v.2 := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      intro v
      rw [ract_C, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      simp
    | add f g hf hg => intro v; simp [map_add, hf, hg]
    | mul_X f i hf =>
      intro v
      rw [polyAct_mul_X, ract_mul_X, hf]
      rfl
  set g : (Fin n →₀ ℕ) → W →ₗ[k] P.carrier := fun α =>
    LinearMap.fst k P.carrier P.carrier ∘ₗ φ (MvPolynomial.monomial α 1) ∘ₗ
      LinearMap.inr k P.carrier P.carrier ∘ₗ e.symm.toLinearMap ∘ₗ Finsupp.lsingle 0
  refine ⟨Finsupp.lsum k g ∘ₗ e.toLinearMap, fun l => LinearMap.ext fun v => ?_⟩
  obtain ⟨u, rfl⟩ := e.symm.surjective v
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | single α w =>
    have hx : (e.symm (Finsupp.single α w)) =
        ract P (MvPolynomial.monomial α 1) (e.symm (Finsupp.single 0 w)) := by
      apply e.injective
      rw [RightFree.apply_ract_monomial P e he, e.apply_symm_apply, e.apply_symm_apply,
        Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, zero_add]
    have hX : (MvPolynomial.monomial (α + Finsupp.single l 1)) (1 : k) =
        MvPolynomial.X l * MvPolynomial.monomial α 1 := by
      rw [MvPolynomial.monomial_add_single, pow_one, mul_comm]
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, he, e.apply_symm_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lsum_single, g,
      Finsupp.lsingle_apply, LinearMap.fst_apply, LinearMap.inr_apply, hX, φ, polyAct_X_mul]
    rw [sub_eq_iff_eq_add']
    rw [hx, ← hsnd (MvPolynomial.monomial α 1) (0, e.symm (Finsupp.single 0 w))]
    rfl

/-- On a complex that is free on the right, a family `R l` of homogeneous operators for which
`[x' m, R l]` is symmetric is the family of commutators with the `x' l` of a homogeneous
operator. -/
theorem RightFree.exists_xr_commutator (hP : P.RightFree) {R : Fin n → Module.End k P.carrier}
    {p q : ℤ} (hd : ∀ l, P.HasBidegree (R l) p q)
    (hR : ∀ m l, P.xr m * R l - R l * P.xr m = P.xr l * R m - R m * P.xr l) :
    ∃ K : Module.End k P.carrier,
      P.HasBidegree K (p - 2) q ∧ ∀ l, K * P.xr l - P.xr l * K = R l := by
  obtain ⟨K₀, hK⟩ := hP.exists_commutator R hR
  exact exists_homogeneous_commutator hd K₀ hK

end BimoduleComplex

end Soergel
