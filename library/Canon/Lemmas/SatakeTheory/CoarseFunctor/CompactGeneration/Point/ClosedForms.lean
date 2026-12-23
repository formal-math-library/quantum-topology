import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.ClosedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Point.WeightsExact
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.Complex

/-!
# The Spencer complex at closed points

Forms with values in the tensor product with `D ⧸ D m`, for the maximal ideals `m` in a closed
subset, are filtered by the powers of `m` that kill their values.  If they are exact, with this
filtration, then the maps from the Spencer complex to `D` are uniformly exact at the closed points.

## Main results

* `SatakeTheory.CoarseFunctor.Point.exactAtClosedPoints_spencerComplex`
-/

universe u

noncomputable section

open scoped TensorProduct

open CategoryTheory ClassicalLanglands ClassicalLanglands.DeRhamForm
  SatakeTheory.CoarseFunctor.Spencer

attribute [local instance] SatakeTheory.CoarseFunctor.Point.tensorLieRingModule

namespace SatakeTheory.CoarseFunctor.Point

/-- A combination of a finite family of maps is one of the set of these maps. -/
theorem exists_sum_image {S D M κ : Type*} [CommRing S] [Ring D] [AddCommGroup M] [Module D M]
    [DecidableEq (M →ₗ[D] D)] (ι : S →+* D) (K : Finset κ) (b : κ → M →ₗ[D] D) (s : κ → S) :
    ∃ s' : (M →ₗ[D] D) → S, ∀ x,
      ∑ b' ∈ K.image b, b' x * ι (s' b') = ∑ i ∈ K, b i x * ι (s i) := by
  refine ⟨fun b' => ∑ i ∈ K with b i = b', s i, fun x => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to fun i hi => Finset.mem_image_of_mem b hi]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]

variable {A L D E : Type u} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] [Ring D] (ρ : FieldAction A L D) [AddCommGroup E] [Module A E]
  [Module.Finite A L] [Module.Projective A L] [Module.Finite A E] [Module.Projective A E]

/-- **The coordinates of the universal form generate** the term of the Spencer complex: a submodule
that contains them is everything. -/
theorem eq_top_of_universalForm {p : ℕ} {P' : Submodule D (spencerTerm (L := L) ρ E p)}
    (h : ∀ {n : ℕ} (g : E →ₗ[A] Fin n → A) (v : Fin p → L) (j : Fin n), ρ.toConnection.symm
      (coordinate ρ g (spencerTerm (L := L) ρ E p) j (spencerForms ρ E p _ (𝟙 _) v)) ∈ P') :
    P' = ⊤ := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A E
  let π : spencerTerm (L := L) ρ E p ⟶ ModuleCat.of D (spencerTerm (L := L) ρ E p ⧸ P') :=
    ModuleCat.ofHom P'.mkQ
  have hπ : π = 0 := by
    refine (spencerForms ρ E p _).injective (AlternatingMap.ext fun v => ?_)
    rw [← Category.id_comp π, spencerForms_comp, map_zero, LinearMap.compAlternatingMap_apply,
      ← sum_tmul_coordinate ρ f g hfg _ ((ρ.map π.hom).lTensor E _)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [coordinate_lTensor]
    have h0 : ρ.map π.hom (coordinate ρ g _ j (spencerForms ρ E p _ (𝟙 _) v)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 (h g v j)
    rw [h0, TensorProduct.tmul_zero]
  refine (Submodule.eq_top_iff').2 fun x => ?_
  exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun f => f.hom x) hπ)

/-- A function in a high power of an ideal, times an operator, is a combination of operators times
functions in a given power, uniformly in the ideal and the power. -/
def PassesPowers : Prop :=
  ∀ Q : D, ∃ o : ℕ, ∀ (m : Ideal A) (j : ℕ), ∀ a ∈ m ^ (j + o),
    ρ.coeff a * Q ∈ (m ^ j).map ρ.coeff

variable {ρ}

omit [Module.Finite A L] [Module.Projective A L] in
/-- A power of an ideal carries an operator to the left ideal of this ideal. -/
theorem PassesPowers.exists_pow (hρ : PassesPowers ρ) (m : Ideal A) (Q : D) :
    ∃ j : ℕ, ∀ a ∈ m ^ j, ρ.coeff a * Q ∈ m.map ρ.coeff := by
  obtain ⟨o, ho⟩ := hρ Q
  exact ⟨1 + o, by simpa using ho m 1⟩

/-- For a map from a term of the Spencer complex the powers of an ideal that kill the values of its
form kill the image of each element, up to a shift that depends on the element only. -/
theorem exists_shift (hρ : PassesPowers ρ) {p : ℕ} (x : spencerTerm (L := L) ρ E p) :
    ∃ d : ℕ, ∀ (m : Ideal A) (j : ℕ) (K : ModuleCat.{u} D) (ψ : spencerTerm (L := L) ρ E p ⟶ K),
      spencerForms ρ E p K ψ ∈ formsInto (L := L) p (powerTorsion m _ j) →
        ∀ a ∈ m ^ (j + d), ρ.coeff a • ψ.hom x = 0 := by
  let P' : Submodule D (spencerTerm (L := L) ρ E p) :=
    { carrier := {x | ∃ d : ℕ, ∀ (m : Ideal A) (j : ℕ) (K : ModuleCat.{u} D)
        (ψ : spencerTerm (L := L) ρ E p ⟶ K),
        spencerForms ρ E p K ψ ∈ formsInto (L := L) p (powerTorsion m _ j) →
          ∀ a ∈ m ^ (j + d), ρ.coeff a • ψ.hom x = 0}
      zero_mem' := ⟨0, fun m j K ψ _ a _ => by rw [map_zero, smul_zero]⟩
      add_mem' := by
        rintro x y ⟨d, hd⟩ ⟨d', hd'⟩
        refine ⟨max d d', fun m j K ψ h a ha => ?_⟩
        rw [map_add, smul_add, hd m j K ψ h a (Ideal.pow_le_pow_right (by omega) ha),
          hd' m j K ψ h a (Ideal.pow_le_pow_right (by omega) ha), add_zero]
      smul_mem' := by
        rintro Q x ⟨d, hd⟩
        obtain ⟨o, ho⟩ := hρ Q
        refine ⟨d + o, fun m j K ψ h a ha => ?_⟩
        rw [map_smul, smul_smul]
        rw [← add_assoc] at ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ (ho m (j + d) a ha)
        · rintro _ ⟨s, hs, rfl⟩
          exact hd m j K ψ h s hs
        · exact zero_smul _ _
        · intro R R' _ _ hR hR'
          rw [add_smul, hR, hR', add_zero]
        · intro R R' _ hR'
          rw [smul_eq_mul, mul_smul, hR', smul_zero] }
  have : P' = ⊤ := eq_top_of_universalForm ρ fun g v j => ⟨0, fun m i K ψ h a ha => by
    have h0 := (Submodule.mem_torsionBySet_iff _ _).1 (h v) ⟨a, ha⟩
    rw [← Category.id_comp ψ, spencerForms_comp, LinearMap.compAlternatingMap_apply] at h0
    have h1 := congrArg (coordinate ρ g K j) h0
    rw [map_zero] at h1
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (map_smul (coordinate ρ g K j) a _).symm
    rw [coordinate_lTensor]
    rfl⟩
  exact (this ▸ Submodule.mem_top : x ∈ P')

/-- The reduction of an operator modulo the left ideal of an ideal of functions. -/
abbrev reduction (ρ : FieldAction A L D) (m : Ideal A) :
    ModuleCat.of D D ⟶ ModuleCat.of D (D ⧸ m.map ρ.coeff) :=
  ModuleCat.ofHom (m.map ρ.coeff).mkQ

/-- For a map from a term of the Spencer complex to `D` one power of each ideal `m` kills the values
of its form modulo `D m`. -/
theorem exists_forall_mem_formsInto (hρ : PassesPowers ρ) {p : ℕ}
    (φ : spencerTerm (L := L) ρ E p ⟶ ModuleCat.of D D) : ∃ j : ℕ, ∀ m : Ideal A,
      spencerForms ρ E p _ (φ ≫ reduction ρ m) ∈ formsInto (L := L) p (powerTorsion m _ j) := by
  let N' (j : ℕ) : Submodule A (E ⊗[A] ρ.Connection D) := ⨅ m : Ideal A,
    (powerTorsion m (E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff)) j).comap
      ((ρ.map (reduction ρ m).hom).lTensor E)
  have hmono : Monotone N' := fun i j h => iInf_mono fun m =>
    Submodule.comap_mono (monotone_powerTorsion h)
  have hN' (t : E ⊗[A] ρ.Connection D) : ∃ j, t ∈ N' j := by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _⟩
    | tmul x P =>
      obtain ⟨o, ho⟩ := hρ (ρ.toConnection.symm P)
      refine ⟨1 + o, (Submodule.mem_iInf _).2 fun m => (Submodule.mem_torsionBySet_iff _ _).2 ?_⟩
      rintro ⟨a, ha⟩
      have h0 : a • ρ.map (reduction ρ m).hom P = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 (by simpa using ho m 1 a ha)
      change a • (x ⊗ₜ[A] ρ.map (reduction ρ m).hom P) = 0
      rw [← TensorProduct.tmul_smul, h0, TensorProduct.tmul_zero]
    | add s t hs ht =>
      obtain ⟨i, hi⟩ := hs
      obtain ⟨j, hj⟩ := ht
      exact ⟨max i j, add_mem (hmono (le_max_left i j) hi) (hmono (le_max_right i j) hj)⟩
  obtain ⟨j, hj⟩ := exists_mem_formsInto hmono hN' (spencerForms ρ E p _ φ)
  refine ⟨j, fun m v => ?_⟩
  rw [spencerForms_comp]
  exact (Submodule.mem_iInf _).1 (hj v) m

/-- **Exactness at closed points.**  Let finitely many operators generate, at all maximal ideals
`m` containing `I`, the elements of `D ⧸ D m` that a given power of `m` kills.  If the forms with
values in the tensor product with `D ⧸ D m` are exact at these ideals, and within the forms whose
values a power of `m` kills, then the maps from the Spencer complex to `D` are uniformly exact at
the closed points. -/
theorem exactAtClosedPoints_spencerComplex [LieRingModule L E] [IsFlatConnection A L E]
    {I : Ideal A} (hρ : PassesPowers ρ)
    (hG : ∀ j : ℕ, ∃ G : Finset D, ∀ m : Ideal A, m.IsMaximal → I ≤ m → ∀ P : D,
      (∀ a ∈ m ^ j, ρ.coeff a * P ∈ m.map ρ.coeff) →
        ∃ a : D → A, P - ∑ g ∈ G, g * ρ.coeff (a g) ∈ m.map ρ.coeff)
    (h : ∀ m : Ideal A, m.IsMaximal → I ≤ m →
      (∀ θ : L [⋀^Fin 0]→ₗ[A] E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff), diff 0 θ = 0 → θ = 0) ∧
      ∀ p j : ℕ, ∀ θ ∈ formsInto (L := L) (N := E ⊗[A] ρ.Connection (D ⧸ m.map ρ.coeff)) (p + 1)
        (powerTorsion m _ j), diff (p + 1) θ = 0 →
          ∃ θ' ∈ formsInto p (powerTorsion m _ j), diff p θ' = θ) :
    ExactAtClosedPoints ρ.coeff (spencerComplex (L := L) ρ E) I := by
  classical
  have hclosed (m : Ideal A) (i : ℕ) (φ : (spencerComplex (L := L) ρ E).X i →ₗ[D] D)
      (hφ : ∀ h x, φ ((spencerComplex (L := L) ρ E).d h i x) ∈ m.map ρ.coeff) :
      diff i (spencerForms ρ E i _ (ModuleCat.ofHom φ ≫ reduction ρ m)) = 0 := by
    have h0 : (spencerComplex (L := L) ρ E).d (i + 1) i ≫ ModuleCat.ofHom φ ≫ reduction ρ m =
        0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2 (hφ (i + 1) x)
    exact (spencerForms_d ρ i _).symm.trans
      ((congrArg (spencerForms ρ E (i + 1) _) h0).trans (map_zero _))
  intro i φ
  cases i with
  | zero =>
    refine ⟨∅, fun m hm hIm hφ => ⟨0, fun x => ?_⟩⟩
    have := (spencerForms (L := L) ρ E 0 _).injective
      (((h m hm hIm).1 _ (hclosed m 0 φ hφ)).trans (map_zero _).symm)
    rw [Finset.sum_empty, sub_zero]
    exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun f => f.hom x) this)
  | succ p =>
    rw [ChainComplex.next_nat_succ]
    obtain ⟨j, hj⟩ := exists_forall_mem_formsInto hρ (p := p + 1) (ModuleCat.ofHom φ)
    obtain ⟨n, f, g, -, -, hfg⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective D (spencerTerm (L := L) ρ E p)
    choose d hd using fun q => exists_shift hρ (f (Pi.single q 1))
    obtain ⟨G, hG⟩ := hG (j + Finset.univ.sup d)
    let b (q : Fin n × D) : spencerTerm (L := L) ρ E p →ₗ[D] D :=
      (LinearMap.proj q.1 ∘ₗ g).smulRight q.2
    refine ⟨(Finset.univ ×ˢ G).image b, fun m hm hIm hφ => ?_⟩
    obtain ⟨θ, hθ, hdθ⟩ := (h m hm hIm).2 p j _ (hj m) (hclosed m (p + 1) φ hφ)
    obtain ⟨ψ, rfl⟩ := (spencerForms ρ E p (ModuleCat.of D (D ⧸ m.map ρ.coeff))).surjective θ
    have hψ : (spencerComplex (L := L) ρ E).d (p + 1) p ≫ ψ = ModuleCat.ofHom φ ≫ reduction ρ m :=
      (spencerForms ρ E (p + 1) _).injective ((spencerForms_d ρ p ψ).trans hdθ)
    have hQ (q : Fin n) : ∃ a : D → A,
        Submodule.Quotient.mk (∑ g ∈ G, g * ρ.coeff (a g)) = ψ.hom (f (Pi.single q 1)) := by
      obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (ψ.hom (f (Pi.single q 1)))
      obtain ⟨a, ha⟩ := hG m hm hIm P fun a ha => (Submodule.Quotient.mk_eq_zero _).1 <|
        (congrArg (ρ.coeff a • ·) hP).trans <| hd q m j _ ψ hθ a <|
          Ideal.pow_le_pow_right (Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ q)) j) ha
      exact ⟨a, ((Submodule.Quotient.eq _).2 ha).symm.trans hP⟩
    choose a ha using hQ
    obtain ⟨s, hs⟩ := exists_sum_image ρ.coeff (Finset.univ ×ˢ G) b fun q => a q.1 q.2
    have hx (y : spencerTerm (L := L) ρ E p) : (m.map ρ.coeff).mkQ
        (∑ q ∈ Finset.univ ×ˢ G, b q y * ρ.coeff (a q.1 q.2)) = ψ.hom y := by
      have hy : ∑ q, g y q • f (Pi.single q 1) = y := by
        simp only [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← map_sum,
          Finset.univ_sum_single]
        exact LinearMap.congr_fun hfg y
      conv_rhs => rw [← hy, map_sum]
      rw [Finset.sum_product, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [map_smul, ← ha, ← Submodule.mkQ_apply, ← map_smul, Finset.smul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun g' _ => mul_assoc _ _ _)
    refine ⟨s, fun x => (Submodule.Quotient.eq _).1 (Eq.trans ?_
      ((congrArg Submodule.Quotient.mk (hs _)).trans (hx _)).symm)⟩
    exact (congrArg (fun f => f.hom x) hψ).symm

end SatakeTheory.CoarseFunctor.Point
