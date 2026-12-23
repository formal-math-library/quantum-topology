import Canon.Lemmas.Analysis.WeylSystem.Basic

/-!
# Composites of products of functions of generators and intertwiners

An operator between two Weyl systems is put in the form: functions of generators of the target
system, followed by an intertwiner of the systems along a linear map. A composite of such
operators has this form again, with the vectors transported by the partial composites of the linear
maps. If the functions give a scalar and the linear map is that of a reference equivalence, then
Schur's lemma makes the composite a scalar multiple of the reference.

## Main definitions

* `WeylSystem.Intertwines`: an intertwiner along a linear map.
* `WeylSystem.generatorProd`: a product of functions of generators.
* `WeylSystem.composite`, `WeylSystem.compositeMap`: composites along a sequence.

## Main results

* `WeylSystem.exists_composite_eq`: the normal form of a composite.
* `WeylSystem.exists_composite_eq_smul`: a relation up to a phase.
-/

open scoped BoundedContinuousFunction

noncomputable section

namespace WeylSystem

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

section Two

variable {H H' H'' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H'] [NormedAddCommGroup H''] [InnerProductSpace ℂ H'']
  {ω ω' : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H} {W' : E → H' →L[ℂ] H'}
  {W'' : E → H'' →L[ℂ] H''}

/-- `K` intertwines the system `W'` with the system `W` along the linear map `L`. -/
def Intertwines (W' : E → H' →L[ℂ] H') (W : E → H →L[ℂ] H) (L : E →ₗ[ℝ] E) (K : H' →L[ℂ] H) :
    Prop :=
  ∀ v x, K (W' v x) = W (L v) (K x)

/-- Intertwiners compose. -/
theorem Intertwines.comp {L L' : E →ₗ[ℝ] E} {K : H' →L[ℂ] H} {K' : H'' →L[ℂ] H'}
    (h : Intertwines W' W L K) (h' : Intertwines W'' W' L' K') :
    Intertwines W'' W (L ∘ₗ L') (K ∘L K') := fun v x => by
  simp [h' v x, h (L' v)]

variable [CompleteSpace H] [CompleteSpace H']

/-- A product of bounded functions of generators. -/
def generatorProd (hW : WeylSystem ω W) (l : List ((ℝ →ᵇ ℂ) × E)) : H →L[ℂ] H :=
  (l.map fun p => (hW.group p.2).calculus p.1).prod

/-- The product of a concatenation. -/
theorem generatorProd_append (hW : WeylSystem ω W) (l l' : List ((ℝ →ᵇ ℂ) × E)) :
    hW.generatorProd (l ++ l') = hW.generatorProd l * hW.generatorProd l' := by
  simp [generatorProd]

/-- An intertwiner carries functions of a generator to functions of the image generator. -/
theorem Intertwines.calculus_apply (hW : WeylSystem ω W) (hW' : WeylSystem ω' W')
    {L : E →ₗ[ℝ] E} {K : H' →L[ℂ] H} (h : Intertwines W' W L K) (v : E) (f : ℝ →ᵇ ℂ) (x : H') :
    K ((hW'.group v).calculus f x) = (hW.group (L v)).calculus f (K x) := by
  have key := hW'.intertwine_calculus hW K L 0 (fun v x => by simp [h v x]) v f x
  rwa [show f.compContinuous ⟨fun y => y + (0 : E →ₗ[ℝ] ℝ) v, by fun_prop⟩ = f by
    ext y; simp] at key

/-- An intertwiner carries a product of functions of generators to the transported product. -/
theorem Intertwines.generatorProd_apply (hW : WeylSystem ω W) (hW' : WeylSystem ω' W')
    {L : E →ₗ[ℝ] E} {K : H' →L[ℂ] H} (h : Intertwines W' W L K) (l : List ((ℝ →ᵇ ℂ) × E))
    (x : H') :
    K (hW'.generatorProd l x) = hW.generatorProd (l.map fun p => (p.1, L p.2)) (K x) := by
  induction l generalizing x with
  | nil => simp [generatorProd]
  | cons p l ih =>
    simp only [generatorProd, List.map_cons, List.prod_cons, mul_apply_eq_comp] at ih ⊢
    rw [h.calculus_apply hW hW', ih]

end Two

variable {H : ℕ → Type*} [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℂ (H m)]

/-- The composite `T 0 ∘ ⋯ ∘ T (n - 1)`. -/
def composite (T : ∀ m, H (m + 1) →L[ℂ] H m) : ∀ n, H n →L[ℂ] H 0
  | 0 => 1
  | n + 1 => composite T n ∘L T n

/-- The composite `L 0 ∘ ⋯ ∘ L (n - 1)` of linear maps. -/
def compositeMap (L : ℕ → E →ₗ[ℝ] E) : ℕ → E →ₗ[ℝ] E
  | 0 => LinearMap.id
  | n + 1 => compositeMap L n ∘ₗ L n

/-- A composite of isometries is an isometry. -/
theorem norm_composite_apply {T : ∀ m, H (m + 1) →L[ℂ] H m} {n : ℕ}
    (hT : ∀ m < n, ∀ x, ‖T m x‖ = ‖x‖) (x : H n) : ‖composite T n x‖ = ‖x‖ := by
  induction n with
  | zero => simp [composite]
  | succ n ih =>
    simp [composite, ih (fun m hm => hT m (hm.trans n.lt_succ_self)), hT n n.lt_succ_self]

variable [∀ m, CompleteSpace (H m)] {ω : ℕ → LinearMap.BilinForm ℝ E}
  {W : ∀ m, E → H m →L[ℂ] H m} (hW : ∀ m, WeylSystem (ω m) (W m))
  {L : ℕ → E →ₗ[ℝ] E} {T : ∀ m, H (m + 1) →L[ℂ] H m} {l : ℕ → List ((ℝ →ᵇ ℂ) × E)}

/-- **Normal form of a composite.** -/
theorem exists_composite_eq {n : ℕ}
    (hT : ∀ m < n, ∃ (c : ℂ) (K : H (m + 1) →L[ℂ] H m),
      Intertwines (W (m + 1)) (W m) (L m) K ∧ T m = c • ((hW m).generatorProd (l m) ∘L K)) :
    ∃ (c : ℂ) (K : H n →L[ℂ] H 0), Intertwines (W n) (W 0) (compositeMap L n) K ∧
      composite T n = c • ((hW 0).generatorProd ((List.range n).flatMap fun m =>
        (l m).map fun p => (p.1, compositeMap L m p.2)) ∘L K) := by
  induction n with
  | zero => exact ⟨1, 1, fun v x => rfl, by simp [composite, generatorProd]; rfl⟩
  | succ n ih =>
    obtain ⟨c, K, hK, hc⟩ := ih fun m hm => hT m (hm.trans n.lt_succ_self)
    obtain ⟨c', K', hK', hc'⟩ := hT n n.lt_succ_self
    refine ⟨c * c', K ∘L K', hK.comp hK', ?_⟩
    ext x
    rw [List.range_succ, List.flatMap_append, generatorProd_append]
    simp [composite, hc, hc', smul_smul, hK.generatorProd_apply (hW 0) (hW n)]
    ring_nf

/-- **A relation up to a phase.** If the transported functions multiply to a scalar, the linear
maps compose to the surjective map `M` of a reference equivalence `R`, and the commutant of the
first system is trivial, the composite is a phase times `R`. -/
theorem exists_composite_eq_smul {n : ℕ}
    (hT : ∀ m < n, ∃ (c : ℂ) (K : H (m + 1) →L[ℂ] H m),
      Intertwines (W (m + 1)) (W m) (L m) K ∧ T m = c • ((hW m).generatorProd (l m) ∘L K))
    (hnorm : ∀ m < n, ∀ x, ‖T m x‖ = ‖x‖) {z : ℂ}
    (hprod : (hW 0).generatorProd ((List.range n).flatMap fun m =>
      (l m).map fun p => (p.1, compositeMap L m p.2)) = z • 1)
    {M : E →ₗ[ℝ] E} (hM : compositeMap L n = M) (hM' : Function.Surjective M)
    (R : H n ≃ₗᵢ[ℂ] H 0) (hR : ∀ v x, R (W n v x) = W 0 (M v) (R x))
    (hschur : ∀ S : H 0 →L[ℂ] H 0, (∀ v, Commute S (W 0 v)) → ∃ a : ℂ, S = a • 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ x, composite T n x = a • R x := by
  obtain ⟨c, K, hK, hc⟩ := exists_composite_eq hW hT
  set S : H 0 →L[ℂ] H 0 := K ∘L (R.symm.toContinuousLinearEquiv : H 0 →L[ℂ] H n) with hS
  obtain ⟨a, ha⟩ := hschur S fun v => by
    obtain ⟨u, rfl⟩ := hM' v
    refine ContinuousLinearMap.ext fun y => ?_
    have h1 : R.symm (W 0 (M u) y) = W n u (R.symm y) :=
      R.injective (by simp [hR])
    simp [hS, h1, hK u, hM]
  have key : ∀ x, composite T n x = (c * z * a) • R x := fun x => by
    have h1 := DFunLike.congr_fun ha (R x)
    simp [hS] at h1
    rw [hc, hprod]
    simp [h1, smul_smul]
  by_cases hne : ∀ x : H n, x = 0
  · exact ⟨1, norm_one, fun x => by simp [hne x]⟩
  obtain ⟨x, hx⟩ := not_forall.1 hne
  refine ⟨c * z * a, ?_, key⟩
  have h1 := congrArg (‖·‖) (key x)
  simp only [norm_composite_apply hnorm, norm_smul, LinearIsometryEquiv.norm_map] at h1
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 hx)).1 h1.symm

end WeylSystem
