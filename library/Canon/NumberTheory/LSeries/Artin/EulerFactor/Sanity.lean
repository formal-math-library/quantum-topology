import Canon.NumberTheory.LSeries.Artin.EulerFactor

noncomputable section

open ValuativeRel IsDedekindDomain

namespace Representation

/-- `det(1 - q^{-s} ρ(Fr) | V^I)⁻¹` on a line `V = ℂ` on which `I` acts trivially and `Fr` by
`a`: `(1 - a q^{-s})⁻¹`. -/
theorem inertiaLFactor_line {G : Type*} [Group G] (ρ : Representation ℂ G ℂ) (I : Subgroup G)
    (Fr : G) (a : ℂ) (hI : ∀ g ∈ I, ρ g = 1) (hFr : ∀ z, ρ Fr z = a * z) (q : ℕ) (s : ℂ) :
    ρ.inertiaLFactor I Fr q s = (1 - a * (q : ℂ) ^ (-s))⁻¹ := by
  have hinv : ∀ z : ℂ, z ∈ invariants (ρ.comp I.subtype) := fun z =>
    (mem_invariants _ z).2 fun g => by
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, hI g.1 g.2,
        Module.End.one_apply]
  have h : ∀ v ∈ invariants (ρ.comp I.subtype), ρ Fr v ∈ invariants (ρ.comp I.subtype) :=
    fun v _ => hinv _
  have htop : invariants (ρ.comp I.subtype) = ⊤ := eq_top_iff.2 fun z _ => hinv z
  rw [inertiaLFactor, dif_pos h]
  congr 1
  have key : (1 - ((q : ℂ) ^ (-s)) • (ρ Fr).restrict h) =
      (1 - a * (q : ℂ) ^ (-s)) • LinearMap.id := by
    refine LinearMap.ext fun z => Subtype.ext ?_
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply,
      LinearMap.coe_restrict_apply, Submodule.coe_sub, Submodule.coe_smul, hFr, LinearMap.id_coe,
      id_eq, smul_eq_mul]
    ring
  rw [key, LinearMap.det_smul, LinearMap.det_id, mul_one,
    (LinearEquiv.ofTop _ htop).finrank_eq, Module.finrank_self, pow_one]

/-- On a line `V = ℂ` on which some `g ∈ I` acts nontrivially, `V^I = 0` and
`det(1 - q^{-s} ρ(Fr) | V^I)⁻¹ = 1`. -/
theorem inertiaLFactor_line_ramified {G : Type*} [Group G] (ρ : Representation ℂ G ℂ)
    (I : Subgroup G) (Fr g : G) (hg : g ∈ I) (hne : ρ g ≠ 1) (q : ℕ) (s : ℂ) :
    ρ.inertiaLFactor I Fr q s = 1 := by
  have hbot : ∀ z ∈ invariants (ρ.comp I.subtype), z = 0 := by
    intro z hz
    by_contra hz0
    apply hne
    have h1 : ρ g z = z := (mem_invariants _ z).1 hz ⟨g, hg⟩
    have h2 : ρ g z = z * ρ g 1 := by simpa using (ρ g).map_smul z 1
    refine LinearMap.ext_ring ?_
    rw [Module.End.one_apply]
    exact mul_left_cancel₀ hz0 (by rw [← h2, h1, mul_one])
  have : Subsingleton (invariants (ρ.comp I.subtype)) :=
    ⟨fun x y => Subtype.ext ((hbot x x.2).trans (hbot y y.2).symm)⟩
  unfold inertiaLFactor
  split_ifs
  · rw [LinearMap.det_eq_one_of_subsingleton, inv_one]
  · rfl

/-- `det(1 - q^{-s} ρ(Fr) | V^I)⁻¹ = 1` when `V = 0`. -/
theorem inertiaLFactor_of_subsingleton {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] (ρ : Representation ℂ G V) (I : Subgroup G) (Fr : G) (q : ℕ) (s : ℂ) :
    ρ.inertiaLFactor I Fr q s = 1 := by
  unfold inertiaLFactor
  split_ifs
  · rw [LinearMap.det_eq_one_of_subsingleton, inv_one]
  · rfl

end Representation

namespace IsNonarchimedeanLocalField

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ks : Type*) [Field Ks] [Algebra K Ks] [IsSepClosure K Ks]

/-- The local L-series of the trivial one-dimensional representation of `W_K` is
`(1 - q^{-s})⁻¹`, `q = |𝓀[K]|` (the local factor of the Dedekind zeta function). -/
theorem artinLFactor_trivial (s : ℂ) :
    artinLFactor K Ks (Representation.trivial ℂ (weilGroup K Ks) ℂ) s =
      (1 - (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by
  unfold artinLFactor
  rw [Representation.inertiaLFactor_line _ _ _ 1 (fun _ _ => rfl) (fun z => (one_mul z).symm),
    one_mul]

/-- An unramified character `ρ` of `W_K` (trivial on inertia) sending every element acting on
`K^un` as the arithmetic Frobenius `Frob_K` to `a` has local L-series `(1 - a q^{-s})⁻¹`. -/
theorem artinLFactor_unramified (ρ : Representation ℂ (weilGroup K Ks) ℂ) (a : ℂ)
    (hI : ∀ w : weilGroup K Ks, (∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (w : Ks ≃ₐ[K] Ks) x = x) → ρ w = 1)
    (hFr : ∀ w : weilGroup K Ks, (∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks,
      (w : Ks ≃ₐ[K] Ks) x = (frobeniusMaxUnramified K Ks x : Ks)) → ∀ z, ρ w z = a * z)
    (s : ℂ) :
    artinLFactor K Ks ρ s = (1 - a * (Nat.card 𝓀[K] : ℂ) ^ (-s))⁻¹ := by
  unfold artinLFactor
  refine Representation.inertiaLFactor_line _ _ _ a (fun g hg => hI g fun x => ?_) ?_ _ _
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x x.2
  · refine hFr _ fun x => ?_
    exact AlgEquiv.liftNormal_commutes (frobeniusMaxUnramified K Ks) Ks x

/-- A character `ρ` of `W_K` nontrivial on the inertia group (on some `w` fixing `K^un`) has
`V^I = 0`, so its local L-series is `1`. -/
theorem artinLFactor_ramified (ρ : Representation ℂ (weilGroup K Ks) ℂ) (w : weilGroup K Ks)
    (hw : ∀ x : IntermediateField.maxUnramified 𝒪[K] K Ks, (w : Ks ≃ₐ[K] Ks) x = x)
    (hρ : ρ w ≠ 1) (s : ℂ) :
    artinLFactor K Ks ρ s = 1 := by
  unfold artinLFactor
  exact Representation.inertiaLFactor_line_ramified _ _ _ w
    ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hw ⟨x, hx⟩) hρ _ _

/-- The local L-series of a representation on `V = 0` is `1`. -/
theorem artinLFactor_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Subsingleton V] (ρ : Representation ℂ (weilGroup K Ks) V) (s : ℂ) :
    artinLFactor K Ks ρ s = 1 := by
  unfold artinLFactor
  exact Representation.inertiaLFactor_of_subsingleton _ _ _ _ _

end IsNonarchimedeanLocalField

namespace NumberField

open IsNonarchimedeanLocalField

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

variable {K : Type*} [Field K] [NumberField K]
  [∀ v : HeightOneSpectrum (𝓞 K), IsNonarchimedeanLocalField (v.adicCompletion K)]
  {W : Type*} [Group W]

/-- The Artin–Hecke L-series of the trivial one-dimensional representation is the Euler product
`∏_v (1 - q_v^{-s})⁻¹` of the Dedekind zeta function over all finite places, `q_v = |𝓀[K_v]|`. -/
theorem artinHeckeLSeries_trivial
    (ι : ∀ v : HeightOneSpectrum (𝓞 K),
      weilGroup (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) →* W) (s : ℂ) :
    artinHeckeLSeries (Representation.trivial ℂ W ℂ) ι s =
      ∏' v : HeightOneSpectrum (𝓞 K), (1 - (Nat.card 𝓀[v.adicCompletion K] : ℂ) ^ (-s))⁻¹ :=
  tprod_congr fun _ => artinLFactor_trivial _ _ s

/-- The Artin–Hecke L-series of a representation on `V = 0` is `1`. -/
theorem artinHeckeLSeries_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Subsingleton V] (ρ : Representation ℂ W V)
    (ι : ∀ v : HeightOneSpectrum (𝓞 K),
      weilGroup (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) →* W) (s : ℂ) :
    artinHeckeLSeries ρ ι s = 1 :=
  (tprod_congr fun _ => artinLFactor_of_subsingleton _ _ _ s).trans tprod_one

/-- The partial L-series `L^S` of the trivial one-dimensional representation is the Euler product
`∏_{v ∉ S} (1 - q_v^{-s})⁻¹` (the Dedekind zeta function with the factors at `S` removed). -/
theorem artinHeckePartialLSeries_trivial
    (ι : ∀ v : HeightOneSpectrum (𝓞 K),
      weilGroup (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) →* W)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    artinHeckePartialLSeries (Representation.trivial ℂ W ℂ) ι S s =
      ∏' v : {v : HeightOneSpectrum (𝓞 K) // v ∉ S},
        (1 - (Nat.card 𝓀[v.1.adicCompletion K] : ℂ) ^ (-s))⁻¹ :=
  tprod_congr fun _ => artinLFactor_trivial _ _ s

/-- Removing no places changes nothing: `L^∅(s, ρ) = L(s, ρ)`. -/
theorem artinHeckePartialLSeries_empty {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ W V)
    (ι : ∀ v : HeightOneSpectrum (𝓞 K),
      weilGroup (v.adicCompletion K) (SeparableClosure (v.adicCompletion K)) →* W) (s : ℂ) :
    artinHeckePartialLSeries ρ ι ∅ s = artinHeckeLSeries ρ ι s := by
  unfold artinHeckePartialLSeries artinHeckeLSeries
  exact (Equiv.subtypeUnivEquiv fun v => Finset.notMem_empty v).tprod_eq
    fun v : HeightOneSpectrum (𝓞 K) => artinLFactor (v.adicCompletion K)
      (SeparableClosure (v.adicCompletion K)) (ρ.comp (ι v)) s

end NumberField

end

