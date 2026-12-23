import Canon.Lemmas.OblomkovRozansky.RationalWeights
import Canon.Lemmas.OblomkovRozansky.StrongTrivialisation
import Canon.MatrixFactorization.Equivariant.Weight

/-!
# The differential graded algebra of invariant forms

Between representations on which `G` acts trivially homogeneous fields have invariant
coefficients, so the factorisations live over the forms with invariant coefficients. These are
preserved by the Chevalley–Eilenberg differential, by homogeneous fields, by the torus
`T^ℓ × T_sc` and by the parity, and are the sum of their weight spaces.

## Main results

* `MatrixFactorization.BorelSpace.ceOn_mem_invariantCochains`,
  `MatrixFactorization.BorelSpace.act_mem_invariantCochains`.
* `MatrixFactorization.BorelSpace.invariantAction`, with `invariantAction_mul` and
  `iSup_weightVectors_invariantAction`.
-/

noncomputable section

namespace MatrixFactorization

namespace BorelSpace

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} (S : BorelSpace G R₀ n ℓ)
  {W W' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

/-- The cochains with invariant coefficients. -/
abbrev invariantCochains (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ (Finset (Root n ℓ) → S.Point → W) :=
  formsIn (Root n ℓ) S.leftInvariants W

/-- The forms with invariant coefficients. -/
abbrev InvariantForms : Type _ :=
  ScalarForms (Root n ℓ) S.leftInvariants

variable {S} {ρ : Representation ℂ (EquivGroup G n ℓ) W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'}

/-- The invariant cochains are the cochains invariant under translation. -/
theorem mem_invariantCochains {m : Finset (Root n ℓ) → S.Point → W} :
    m ∈ S.invariantCochains W ↔
      m ∈ S.cochains W ∧ ∀ (g : G) T z, m T (((g, 1, 1) : EquivGroup G n ℓ) • z) = m T z := by
  refine ⟨fun hm => ⟨fun T => ?_, fun g T z => ?_⟩, fun hm T => ?_⟩
  · exact regularMaps_induction (P := fun f => f ∈ regularMaps S.ring W) (hm T)
      (fun a ha v => smul_vec_mem_regularMaps ha.1 v) fun _ _ h h' => add_mem h h'
  · exact regularMaps_induction (P := fun f => f (((g, 1, 1) : EquivGroup G n ℓ) • z) = f z)
      (hm T) (fun a ha v => by simp [ha.2]) fun a b ha hb => by simp [ha, hb]
  · refine mem_regularMaps_of_dual (hm.1 T) fun φ => ⟨?_, fun g z => by simp [hm.2 g T z]⟩
    exact regularMaps_complex.1 (linearMap_comp_mem_regularMaps φ (hm.1 T))

theorem mem_cochains_of_mem_invariantCochains {m : Finset (Root n ℓ) → S.Point → W}
    (hm : m ∈ S.invariantCochains W) : m ∈ S.cochains W :=
  (mem_invariantCochains.1 hm).1

/-- When `G` acts trivially on the values, the invariant cochains are those fixed by it. -/
theorem mem_invariantCochains_iff_formRep
    (hρ : ∀ g w, ρ ((g, 1, 1) : EquivGroup G n ℓ) w = w)
    {m : Finset (Root n ℓ) → S.Point → W} :
    m ∈ S.invariantCochains W ↔
      m ∈ S.cochains W ∧ ∀ g : G, S.formRep ρ (g, 1, 1) m = m := by
  have h : ∀ g T z, S.formRep ρ (g, 1, 1) m T z =
      m T (((g⁻¹, 1, 1) : EquivGroup G n ℓ) • z) := fun g T z => by
    simp [formRep, strongIncl_left, monomialWeight_left, hρ]
  refine mem_invariantCochains.trans (and_congr_right fun _ => ⟨fun hm g => ?_, fun hm g T z => ?_⟩)
  · funext T z
    rw [h, hm]
  · have := congrFun (congrFun (hm g⁻¹) T) z
    rwa [h, inv_inv] at this

/-- The Chevalley–Eilenberg differential preserves invariance. -/
theorem ceOn_mem_invariantCochains (hρ : IsRationalRep R₀ ρ)
    (htriv : ∀ g w, ρ ((g, 1, 1) : EquivGroup G n ℓ) w = w) (K : Finset (Fin ℓ))
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.invariantCochains W) :
    S.ceOn ρ K m ∈ S.invariantCochains W := by
  obtain ⟨hc, hi⟩ := (mem_invariantCochains_iff_formRep htriv).1 hm
  refine (mem_invariantCochains_iff_formRep htriv).2 ⟨ceOn_mem_cochains hρ hc, fun g => ?_⟩
  have h := ceOn_formRep (s := ((g, 1, 1) : StrongGroup G n ℓ)) hρ K hc
  rw [hi g] at h
  simpa using h.symm

/-- Homogeneous fields between representations with trivial `G` preserve invariance. -/
theorem act_mem_invariantCochains {p : ℤ} {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (hσ : ∀ w, σ (σ w) = w)
    (hρ : ∀ g w, ρ ((g, 1, 1) : EquivGroup G n ℓ) w = w)
    (hρ' : ∀ g w, ρ' ((g, 1, 1) : EquivGroup G n ℓ) w = w)
    {m : Finset (Root n ℓ) → S.Point → W} (hm : m ∈ S.invariantCochains W) :
    S.act σ σ' f m ∈ S.invariantCochains W' := by
  obtain ⟨hc, hi⟩ := (mem_invariantCochains_iff_formRep hρ).1 hm
  refine (mem_invariantCochains_iff_formRep hρ').2
    ⟨act_mem_cochains hf.regular hc, fun g => ?_⟩
  have h := act_formRep ((g, 1, 1) : StrongGroup G n ℓ) hσ hf m
  rw [hi g] at h
  simpa using h.symm

/-- The torus preserves invariance. -/
theorem formsAction_mem_invariantCochains (ρ : Representation ℂ (EquivGroup G n ℓ) W)
    (s : ScaledTorus n ℓ) :
    ∀ m ∈ S.invariantCochains W, formsAction S ρ s m ∈ S.invariantCochains W := fun m hm => by
  obtain ⟨hc, hi⟩ := mem_invariantCochains.1 hm
  refine mem_invariantCochains.2 ⟨formsAction_mem_cochains ρ s m hc, fun g T z => ?_⟩
  have hcomm : (torusIncl G n ℓ s)⁻¹ * ((g, 1, 1) : EquivGroup G n ℓ) =
      (g, 1, 1) * (torusIncl G n ℓ s)⁻¹ := by
    refine Prod.ext ?_ ?_ <;> simp [torusIncl, strongIncl]
  simp only [formsAction_apply, Pi.smul_apply, mapRep_apply]
  rw [← SemigroupAction.mul_smul, hcomm, SemigroupAction.mul_smul, hi]

variable (S) in
/-- The Chevalley–Eilenberg differential of invariant forms. -/
def invariantCe : S.InvariantForms →ₗ[ℂ] S.InvariantForms where
  toFun x := ScalarForms.mk (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) x.coeff)
    (ceOn_mem_invariantCochains isRationalRep_trivial (fun _ _ => rfl) _ x.coeff_mem)
  map_add' x y := ScalarForms.ext <| by
    simp only [ScalarForms.coeff_mk, map_add]
    exact ceOn_add isRationalRep_trivial (mem_cochains_of_mem_invariantCochains x.coeff_mem)
      (mem_cochains_of_mem_invariantCochains y.coeff_mem)
  map_smul' c x := ScalarForms.ext <| by
    simp only [ScalarForms.coeff_mk, map_smul, RingHom.id_apply]
    exact ceOn_smul isRationalRep_trivial c (mem_cochains_of_mem_invariantCochains x.coeff_mem)

theorem coeff_invariantCe (x : S.InvariantForms) :
    (S.invariantCe x).coeff = S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) x.coeff :=
  rfl

/-- The differential anticommutes with the parity. -/
theorem parity_invariantCe (x : S.InvariantForms) :
    ScalarForms.parity (S.invariantCe x) = -S.invariantCe (ScalarForms.parity x) :=
  ScalarForms.ext <| by
    simp only [coeff_invariantCe, ScalarForms.coeff_parity, map_neg]
    exact totalSign_ceOn isRationalRep_trivial (fun _ _ => rfl)
      (mem_cochains_of_mem_invariantCochains x.coeff_mem)

variable (S) in
/-- The torus on invariant forms. -/
def invariantTorusAction : ScaledTorus n ℓ →* Module.End ℂ S.InvariantForms :=
  restrictAction (formsAction S (1 : Representation ℂ (EquivGroup G n ℓ) ℂ))
    (S.invariantCochains ℂ) (formsAction_mem_invariantCochains _)

theorem coeff_invariantTorusAction (s : ScaledTorus n ℓ) (x : S.InvariantForms) :
    (S.invariantTorusAction s x).coeff = formsAction S 1 s x.coeff :=
  rfl

theorem commute_parity_invariantTorusAction (s : ScaledTorus n ℓ) :
    Commute (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants)).toLinearMap
      (S.invariantTorusAction s) :=
  LinearMap.ext fun x => ScalarForms.ext <| funext fun T => funext fun z => by
    simp [coeff_invariantTorusAction, Forms.totalSign, formsAction_apply, mul_left_comm]

variable (S) in
/-- The torus and the parity on invariant forms. -/
def invariantAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ S.InvariantForms :=
  signedAction S.invariantTorusAction ScalarForms.parity.toLinearMap
    (LinearMap.ext ScalarForms.parity_parity) commute_parity_invariantTorusAction

theorem invariantAction_one_right (s : ScaledTorus n ℓ) (x : S.InvariantForms) :
    S.invariantAction (s, 1) x = S.invariantTorusAction s x := by
  rw [invariantAction, signedAction_one_right]

theorem invariantAction_neg_one (s : ScaledTorus n ℓ) (x : S.InvariantForms) :
    S.invariantAction (s, -1) x = S.invariantTorusAction s (ScalarForms.parity x) := by
  rw [invariantAction, signedAction_neg_one]
  rfl

theorem invariantTorusAction_one (s : ScaledTorus n ℓ) :
    S.invariantTorusAction s 1 = 1 :=
  ScalarForms.ext <| funext fun T => funext fun z => by
    rw [coeff_invariantTorusAction, formsAction_apply, ScalarForms.coeff_one]
    by_cases h : T = ∅
    · subst h
      simp [Forms.single_apply_self]
    · simp [Forms.single_apply_ne h]

theorem invariantTorusAction_mul (s : ScaledTorus n ℓ) (x y : S.InvariantForms) :
    S.invariantTorusAction s (x * y) =
      S.invariantTorusAction s x * S.invariantTorusAction s y :=
  ScalarForms.ext <| funext fun T => funext fun z => by
    simp only [coeff_invariantTorusAction, ScalarForms.coeff_mul, formsAction_apply,
      Pi.smul_apply, mapRep_apply, Forms.mul, Forms.id_pow, LinearMap.mul_apply', map_sum,
      MonoidHom.one_apply, Module.End.one_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [show monomialWeight G T = monomialWeight G U * monomialWeight G (T \ U) by
      rw [← monomialWeight_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU)], MonoidHom.mul_apply,
      Units.val_mul]
    ring

theorem invariantAction_one (p : ScaledTorus n ℓ × ℤˣ) : S.invariantAction p 1 = 1 := by
  obtain ⟨s, u⟩ := p
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [invariantAction_one_right, invariantTorusAction_one]
  · rw [invariantAction_neg_one, map_one, invariantTorusAction_one]

/-- The torus and the parity act by algebra automorphisms. -/
theorem invariantAction_mul (p : ScaledTorus n ℓ × ℤˣ) (x y : S.InvariantForms) :
    S.invariantAction p (x * y) = S.invariantAction p x * S.invariantAction p y := by
  obtain ⟨s, u⟩ := p
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [invariantAction_one_right, invariantTorusAction_mul]
  · simp only [invariantAction_neg_one, map_mul, invariantTorusAction_mul]

theorem parity_invariantAction (p : ScaledTorus n ℓ × ℤˣ) (x : S.InvariantForms) :
    ScalarForms.parity (S.invariantAction p x) = S.invariantAction p (ScalarForms.parity x) := by
  obtain ⟨s, u⟩ := p
  have h := fun y => LinearMap.congr_fun (commute_parity_invariantTorusAction (S := S) s).eq y
  simp only [Module.End.mul_apply, AlgHom.toLinearMap_apply] at h
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp only [invariantAction_one_right, h]
  · simp only [invariantAction_neg_one, h]

/-- The invariant forms are the sum of their weight spaces for the torus and the parity. -/
theorem iSup_weightVectors_invariantAction :
    ⨆ χ, weightVectors S.invariantAction χ = ⊤ := by
  refine iSup_weightVectors_signedAction _ _ _
    (iSup_weightVectors_restrictAction (S.invariantCochains ℂ) _ fun m hm => ?_)
  have hm' := mem_cochains_of_mem_invariantCochains hm
  have h : (⟨m, hm'⟩ : S.cochains ℂ) ∈
      ⨆ χ, weightVectors (cochainAction S (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)) χ :=
    iSup_weightVectors_cochainAction (S := S) isRationalRep_trivial ▸ Submodule.mem_top
  suffices H : ∀ x : S.cochains ℂ,
      x ∈ ⨆ χ, weightVectors (cochainAction S (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)) χ →
      (fun s => formsAction S 1 s x.1) ∈ Submodule.span ℂ {f | ∃ (χ : ScaledTorus n ℓ →* ℂ)
        (w : Finset (Root n ℓ) → S.Point → ℂ), f = fun s => χ s • w} from H _ h
  intro x hx
  induction hx using Submodule.iSup_induction' with
  | mem χ y hy =>
    exact Submodule.subset_span ⟨χ, y.1, funext fun s => congrArg Subtype.val (hy s)⟩
  | zero =>
    simp only [ZeroMemClass.coe_zero, map_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    simp only [Submodule.coe_add, map_add]
    exact Submodule.add_mem _ hy hz

end BorelSpace

end MatrixFactorization
