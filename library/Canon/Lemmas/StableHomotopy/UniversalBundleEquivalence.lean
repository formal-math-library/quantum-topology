import Canon.Lemmas.StableHomotopy.HomotopyGroupFunctor
import Canon.Lemmas.StableHomotopy.ThomSphere
import Canon.Lemmas.StableHomotopy.TowerComparison
import Canon.Lemmas.SymmetryType.JoinRetraction

/-!
# Changing the universal bundle in the equivariant Madsen–Tillmann spectra

An equivariant map with an inverse up to equivariant homotopy induces a weak equivalence of Thom
spectra. Since `E Ĥ_{m+1}` maps back to `E Ĥ_m` equivariantly along `î_m`, and any two such maps
between universal bundles are equivariantly homotopic, the comparison of the equivariant Thom
spectrum formed with `E Ĥ_m` and `Σᵐ MTH_m^β`, formed with `E Ĥ_{m+1}`, is a Borel weak
equivalence.

## Main results

* `StiefelThom.weakEquivalences_spectrumMap`: homotopy equivalences of the bases give weak
  equivalences.
* `StiefelThom.weakEquivalences_spectrumMap_of_join`: the case of universal bundles.
* `StiefelThom.exists_map_of_kernel`: passing from an extension by `{±1}` to its kernel.
* `SymmetryType.Stabilization.borelWeakEquivalences_universalBundleComparison`.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n m : ℕ}

section Inverse

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] [MulAction Γ P]
  [MulAction Γ' P'] {ρ : Γ →* orthogonalGroup (Fin m) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ}

/-- An equivariant map along an isomorphism of groups, with an inverse up to homotopies through
equivariant maps, induces a weak equivalence of Thom spectra. -/
theorem weakEquivalences_spectrumMap {φ : Γ →* Γ'} {ψ : Γ' →* Γ} (hψ : ∀ γ, ψ (φ γ) = γ)
    (hφ : ∀ γ, φ (ψ γ) = γ) (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f) {g : P' → P}
    (hg : ∀ γ p, g (γ • p) = ψ γ • g p) (hgc : Continuous g) {h : P × I → P}
    (hh : ∀ (r : I) (γ : Γ) (p : P), h (γ • p, r) = γ • h (p, r)) (hhc : Continuous h)
    (h0 : ∀ p, h (p, 0) = g (f p)) (h1 : ∀ p, h (p, 1) = p) {h' : P' × I → P'}
    (hh' : ∀ (r : I) (γ : Γ') (p : P'), h' (γ • p, r) = γ • h' (p, r)) (hhc' : Continuous h')
    (h0' : ∀ p, h' (p, 0) = f (g p)) (h1' : ∀ p, h' (p, 1) = p) (c : Bool) :
    SequentialSpectrum.weakEquivalences
      (spectrumMap hρ hf hfc c : spectrum ρ P c n ⟶ spectrum ρ' P' c n) := by
  have hρ' : ∀ γ, ρ (ψ γ) = ρ' γ := fun γ => by rw [← hρ, hφ]
  let F : spectrum ρ P c n ⟶ spectrum ρ' P' c n := spectrumMap hρ hf hfc c
  let G : spectrum ρ' P' c n ⟶ spectrum ρ P c n := spectrumMap hρ' hg hgc c
  have hgf : ∀ γ p, (g ∘ f) (γ • p) = MonoidHom.id Γ γ • (g ∘ f) p := fun γ p => by
    simp [hf, hg, hψ]
  have hfg : ∀ γ p, (f ∘ g) (γ • p) = MonoidHom.id Γ' γ • (f ∘ g) p := fun γ p => by
    simp [hf, hg, hφ]
  have e₁ : spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) hgf (hgc.comp hfc) c = F ≫ G := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  have e₂ : spectrumMap (φ := MonoidHom.id Γ') (fun _ => rfl) hfg (hfc.comp hgc) c = G ≫ F := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  have i₁ : spectrumMap (P := P) (P' := P) (n := n) (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ)
      (fun _ => rfl) (f := id) (fun _ _ => rfl) continuous_id c = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  have i₂ : spectrumMap (P := P') (P' := P') (n := n) (φ := MonoidHom.id Γ') (ρ := ρ') (ρ' := ρ')
      (fun _ => rfl) (f := id) (fun _ _ => rfl) continuous_id c = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  have k₁ := (spectrumMapHomotopy (n := n) (ρ := ρ) (ρ' := ρ) (φ := MonoidHom.id Γ) (fun _ => rfl)
    hh hhc hgf (hgc.comp hfc) (f₁ := id) (fun _ _ => rfl) continuous_id h0 h1 c).eq_in_ho
  have k₂ := (spectrumMapHomotopy (n := n) (ρ := ρ') (ρ' := ρ') (φ := MonoidHom.id Γ')
    (fun _ => rfl) hh' hhc' hfg (hfc.comp hgc) (f₁ := id) (fun _ _ => rfl) continuous_id h0' h1'
    c).eq_in_ho
  rw [e₁, i₁, Functor.map_comp, CategoryTheory.Functor.map_id] at k₁
  rw [e₂, i₂, Functor.map_comp, CategoryTheory.Functor.map_id] at k₂
  exact (SequentialSpectrum.weakEquivalences_iff_isIso F).2 ⟨_, k₁, k₂⟩

end Inverse

section Join

variable {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [MulAction Γ (MilnorJoin.Point A)] [MulAction Γ' (MilnorJoin.Point B)]
  {ρ : Γ →* orthogonalGroup (Fin m) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ}

/-- For groups acting on infinite joins through homomorphisms, a map that is equivariant along an
isomorphism and has an equivariant map in the other direction induces a weak equivalence of Thom
spectra: the composites are equivariantly homotopic to the identities. -/
theorem weakEquivalences_spectrumMap_of_join (a : Γ →* A)
    (ha : ∀ γ (p : MilnorJoin.Point A), γ • p = a γ • p) (b : Γ' →* B)
    (hb : ∀ γ (p : MilnorJoin.Point B), γ • p = b γ • p) {φ : Γ →* Γ'} {ψ : Γ' →* Γ}
    (hψ : ∀ γ, ψ (φ γ) = γ) (hφ : ∀ γ, φ (ψ γ) = γ) (hρ : ∀ γ, ρ' (φ γ) = ρ γ)
    {f : MilnorJoin.Point A → MilnorJoin.Point B} (hf : ∀ γ p, f (γ • p) = φ γ • f p)
    (hfc : Continuous f) {g : MilnorJoin.Point B → MilnorJoin.Point A}
    (hg : ∀ γ p, g (γ • p) = ψ γ • g p) (hgc : Continuous g) (c : Bool) :
    SequentialSpectrum.weakEquivalences (spectrumMap hρ hf hfc c :
      spectrum ρ (MilnorJoin.Point A) c n ⟶ spectrum ρ' (MilnorJoin.Point B) c n) := by
  obtain ⟨h, hhc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy a
    (hgc.comp hfc) continuous_id
    (fun γ p => by simp only [Function.comp_apply]; rw [hf, hg, hψ, ha]) fun γ p => ha γ p
  obtain ⟨h', hhc', hh', h0', h1'⟩ := MilnorJoin.exists_equivariant_homotopy b
    (hfc.comp hgc) continuous_id
    (fun γ p => by simp only [Function.comp_apply]; rw [hg, hf, hφ, hb]) fun γ p => hb γ p
  exact weakEquivalences_spectrumMap hψ hφ hρ hf hfc hg hgc
    (fun r γ p => (hh r γ p).trans (ha γ _).symm) hhc h0 h1
    (fun r γ p => (hh' r γ p).trans (hb γ _).symm) hhc' h0' h1' c

end Join

section Kernel

/-- If `r : E G → E Γ` is equivariant along `ι : Γ → G` and `j : K → Γ` is the kernel of a
continuous homomorphism to `{±1}`, some map `E G → E K` is equivariant along `ι ∘ j`: the
elements of each sign are moved into the kernel by one fixed element of that sign. -/
theorem exists_map_of_kernel {G K : Type} [Group G] [TopologicalSpace G] {Γ : Type} [Group Γ]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] [Group K] [TopologicalSpace K]
    [CompactSpace K] (ι : Γ →* G) (r : C(MilnorJoin.Point G, MilnorJoin.Point Γ))
    (hr : ∀ γ x, r (ι γ • x) = γ • r x) (ε : Γ →* ℤˣ) (hεc : Continuous ε) (j : K →* Γ)
    (hjc : Continuous j) (hinj : Function.Injective j) (hj : ∀ h, ε (j h) = 1)
    (hker : ∀ g, ε g = 1 → ∃ h, j h = g) :
    ∃ R : C(MilnorJoin.Point G, MilnorJoin.Point K), ∀ h x, R (ι (j h) • x) = h • R x := by
  classical
  let τ : ℤˣ → Γ := fun s => if h : ∃ γ, ε γ = s then h.choose else 1
  have hτ : ∀ g, ε (τ (ε g)) = ε g := fun g => by
    have h : ∃ γ, ε γ = ε g := ⟨g, rfl⟩
    simp only [τ, dif_pos h]
    exact h.choose_spec
  let s : Γ → K := fun g => Function.invFun j (g * (τ (ε g))⁻¹)
  have hs : ∀ g, j (s g) = g * (τ (ε g))⁻¹ := fun g => by
    refine Function.invFun_eq (hker _ ?_)
    rw [map_mul, map_inv, hτ, mul_inv_cancel]
  have hsc : Continuous s := by
    refine (hjc.isClosedEmbedding hinj).isEmbedding.isInducing.continuous_iff.2 ?_
    rw [show j ∘ s = fun g => g * (τ (ε g))⁻¹ from funext hs]
    exact continuous_id.mul (((continuous_of_discreteTopology (f := τ)).comp hεc).inv)
  obtain ⟨R, hR⟩ := MilnorJoin.exists_map_of_shares j (M := 1) (fun _ _ => 1) (fun _ => s)
    (fun _ => continuous_const) (fun _ _ => zero_le_one) (fun _ => by simp) (fun _ _ _ => rfl)
    (fun _ => hsc.continuousOn) (fun _ h g _ => hinj (by
      rw [map_mul, hs, hs, map_mul, hj, one_mul, mul_assoc]))
  exact ⟨R.comp r, fun h x => by
    show R (r (ι (j h) • x)) = h • R (r x)
    rw [hr, hR]⟩

end Kernel

end StiefelThom

namespace SymmetryType.Stabilization

open StiefelThom

variable {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization) (k : ℕ)

/-- The map to `Σᵐ MTH_m^β` from the equivariant Thom spectrum formed with the universal bundle
of `Ĥ_m` itself is a Borel weak equivalence: the two choices of universal bundle give equivalent
`ℤ/2`-spectra. -/
theorem borelWeakEquivalences_universalBundleComparison [NeZero n] :
    GSpectrum.borelWeakEquivalences ℤˣ (T.universalBundleComparison k :
      GSpectrum.madsenTillmannSuspension (T.extendedRep k) ⟶
        T.equivariantMadsenTillmannSuspension k) := by
  obtain ⟨r, hr⟩ := T.exists_joinRetraction k
  let Γ := T.extendedGroup k
  let ι := T.extendedIncl k
  obtain ⟨h, hhc, hh, h0, h1⟩ := MilnorJoin.exists_equivariant_homotopy (P := MilnorJoin.Point Γ)
    (MonoidHom.id Γ) (r.continuous.comp
        (MilnorJoin.continuous_mapFun (T.continuous_extendedIncl k)))
    continuous_id
    (fun γ p => (congrArg r (MilnorJoin.mapFun_smul ι γ p)).trans (hr γ _)) fun _ _ => rfl
  let : MulAction Γ (MilnorJoin.Point (T.extendedGroup (k + 1))) := MulAction.compHom _ ι
  obtain ⟨h', hhc', hh', h0', h1'⟩ := MilnorJoin.exists_equivariant_homotopy
    (P := MilnorJoin.Point (T.extendedGroup (k + 1))) ι
    ((MilnorJoin.continuous_mapFun (T.continuous_extendedIncl k)).comp r.continuous)
    continuous_id
    (fun γ p => (congrArg (MilnorJoin.mapFun ι) (hr γ p)).trans (MilnorJoin.mapFun_smul ι γ _))
    fun _ _ => rfl
  exact weakEquivalences_spectrumMap
    (P := ReflectionJoin (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k)))
    (P' := ReflectionJoin (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom)
    (φ := MonoidHom.id Γ) (ψ := MonoidHom.id Γ) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
    (f := ReflectionJoin.map (sign (T.extendedRep k)) (MonoidHom.id (T.extendedGroup k))
      (sign (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom ι)
    (ReflectionJoin.map_smul (ι := MonoidHom.id (T.extendedGroup k)) (fun _ => rfl) (fun _ => rfl))
    (ReflectionJoin.continuous_map (T.continuous_extendedIncl k))
    (g := fun p => (r p.1, p.2))
    (fun γ p => Prod.ext (hr γ p.1) rfl)
    ((r.continuous.comp continuous_fst).prodMk continuous_snd)
    (h := fun a => (h (a.1.1, a.2), a.1.2)) (fun t γ p => Prod.ext (hh t γ p.1) rfl)
    ((hhc.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
    (fun p => Prod.ext (h0 p.1) rfl) (fun p => Prod.ext (h1 p.1) rfl)
    (h' := fun a => (h' (a.1.1, a.2), a.1.2)) (fun t γ p => Prod.ext (hh' t γ p.1) rfl)
    ((hhc'.comp (continuous_fst.fst.prodMk continuous_snd)).prodMk continuous_fst.snd)
    (fun p => Prod.ext (h0' p.1) rfl) (fun p => Prod.ext (h1' p.1) rfl) true

end SymmetryType.Stabilization
