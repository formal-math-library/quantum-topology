import Canon.Lemmas.StableHomotopy.ThomPoint
import Canon.Lemmas.StableHomotopy.FundamentalLoopsIso
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# The Madsen–Tillmann spectrum of the trivial group is the sphere spectrum

A homotopy of equivariant maps `P → P'` induces a homotopy of the maps of Thom spectra.  For the
trivial group `H`, Milnor's universal bundle `EH` is contractible, so that the collapse of `EH`
to a point induces a weak equivalence from `Σ⁰ MTH`, the Thom spectrum of the bundles `ℝ^q` over
`EH`, to the Thom spectrum over a point.  The latter has fundamental loops, hence `Σ⁰ MTH` is
isomorphic to the sphere spectrum in the homotopy category of spectra.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

section Homotopy

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n m : ℕ} {P P' : Type} [TopologicalSpace P]
  [TopologicalSpace P'] [MulAction Γ P] [MulAction Γ' P']
  {ρ : Γ →* orthogonalGroup (Fin m) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ} {φ : Γ →* Γ'}

/-- The maps of Thom spaces over a continuous family of equivariant maps `P → P'`, parametrised
by the interval, are jointly continuous. -/
theorem Space.continuous_map_family (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {h : P × I → P'}
    (hh : ∀ (r : I) (γ : Γ) (p : P), h (γ • p, r) = φ γ • h (p, r)) (hc : Continuous h)
    (c : Bool) (q : ℕ) :
    Continuous fun z : Space ρ P c n q × I =>
      (Space.map hρ (f := fun p => h (p, z.2)) (hh z.2) z.1 : Space ρ' P' c n q) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
  have hd : Continuous fun y : Disc P c q n m × I =>
      (Disc.map (fun p => h (p, y.2)) y.1 : Disc P' c q n m) := by
    have hval : Continuous fun y : Disc P c q n m × I => y.1.1 :=
      continuous_subtype_val.comp continuous_fst
    exact Continuous.subtype_mk ((hc.comp (hval.fst.prodMk continuous_snd)).prodMk hval.snd) _
  have hs : Continuous fun y : (Disc P c q n m ⊕ Unit) × I =>
      Sum.map (Disc.map fun p => h (p, y.2)) (id : Unit → Unit) y.1 := by
    have h' : Continuous (Sum.map (fun y : Disc P c q n m × I =>
        (Disc.map (fun p => h (p, y.2)) y.1 : Disc P' c q n m)) (fun y : Unit × I => y.1) ∘
          (Homeomorph.sumProdDistrib : (Disc P c q n m ⊕ Unit) × I ≃ₜ _)) :=
      (hd.sumMap continuous_fst).comp (Homeomorph.continuous _)
    refine h'.congr ?_
    rintro ⟨x | u, r⟩ <;> rfl
  exact continuous_quotient_mk'.comp hs

/-- A homotopy through equivariant maps between two equivariant maps `P → P'` induces a homotopy
of the maps of Thom spectra over them. -/
noncomputable def spectrumMapHomotopy (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {h : P × I → P'}
    (hh : ∀ (r : I) (γ : Γ) (p : P), h (γ • p, r) = φ γ • h (p, r)) (hc : Continuous h)
    {f₀ f₁ : P → P'} (hf₀ : ∀ γ p, f₀ (γ • p) = φ γ • f₀ p) (hf₀c : Continuous f₀)
    (hf₁ : ∀ γ p, f₁ (γ • p) = φ γ • f₁ p) (hf₁c : Continuous f₁) (h0 : ∀ p, h (p, 0) = f₀ p)
    (h1 : ∀ p, h (p, 1) = f₁ p) (c : Bool) :
    SequentialSpectrum.Homotopy
      (spectrumMap hρ hf₀ hf₀c c : spectrum ρ P c n ⟶ spectrum ρ' P' c n)
      (spectrumMap hρ hf₁ hf₁c c) :=
  SequentialSpectrum.Homotopy.ofLevelwise
    (fun q => ⟨fun z => Space.map hρ (f := fun p => h (p, z.2)) (hh z.2) z.1,
      Space.continuous_map_family hρ hh hc c q⟩)
    (fun _ _ => rfl)
    (fun q s x r => by
      induction x using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl)
    (fun q x => by
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ') (Subtype.ext (Prod.ext (h0 _) rfl))
        · rfl)
    (fun q x => by
      induction x using Quotient.inductionOn with
      | _ a =>
        rcases a with x | u
        · exact congrArg (Space.mk ρ') (Subtype.ext (Prod.ext (h1 _) rfl))
        · rfl)

end Homotopy

section Collapse

variable {Γ : Type} [Group Γ] {P : Type} [TopologicalSpace P] [MulAction Γ P]
  (ρ : Γ →* orthogonalGroup (Fin 0) ℝ)

/-- The collapse of `P` to a point, as a map from the Thom spectrum of the bundles `ℝ^q` over
the orbit space of `P` to the Thom spectrum over a point. -/
noncomputable def collapsePoint (c : Bool) : spectrum ρ P c 0 ⟶ spectrum ρ Unit c 0 :=
  spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun _ => ()) (fun _ _ => rfl)
    continuous_const c

variable [Subsingleton Γ]

omit [TopologicalSpace P] in
/-- Under a trivial group every map is equivariant. -/
theorem map_smul_of_subsingleton {P' : Type} [MulAction Γ P'] (f : P → P') (γ : Γ) (p : P) :
    f (γ • p) = (MonoidHom.id Γ) γ • f p := by
  rw [Subsingleton.elim γ 1, one_smul, map_one, one_smul]

/-- For a trivial group and a contractible space `P`, the collapse of `P` to a point induces an
isomorphism of Thom spectra in the homotopy category of spectra. -/
theorem isIso_map_collapsePoint [ContractibleSpace P] (c : Bool) :
    IsIso (SequentialSpectrum.toHomotopyCategory.map (collapsePoint (P := P) ρ c)) := by
  obtain ⟨e₀, ⟨H⟩⟩ := id_nullhomotopic P
  let i : spectrum ρ Unit c 0 ⟶ spectrum ρ P c 0 :=
    spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun _ => e₀)
      (map_smul_of_subsingleton fun _ : Unit => e₀) continuous_const c
  have h1 : i ≫ collapsePoint ρ c = 𝟙 _ := SequentialSpectrum.hom_ext fun q z => by
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  have e0 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := id) (fun _ _ => rfl)
      continuous_id c : spectrum ρ P c 0 ⟶ spectrum ρ P c 0) = 𝟙 _ :=
    SequentialSpectrum.hom_ext fun q z => by
      induction z using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl
  have e1 : (spectrumMap (φ := MonoidHom.id Γ) (fun _ => rfl) (f := fun _ => e₀)
      (map_smul_of_subsingleton fun _ : P => e₀) continuous_const c :
        spectrum ρ P c 0 ⟶ spectrum ρ P c 0) =
        collapsePoint ρ c ≫ i :=
    SequentialSpectrum.hom_ext fun q z => by
      induction z using Quotient.inductionOn with
      | _ a => rcases a with x | u <;> rfl
  have h2 : SequentialSpectrum.toHomotopyCategory.map (collapsePoint ρ c ≫ i) =
      SequentialSpectrum.toHomotopyCategory.map (𝟙 _) := by
    rw [← e1, ← e0]
    exact (spectrumMapHomotopy (φ := MonoidHom.id Γ) (ρ := ρ) (ρ' := ρ) (fun _ => rfl)
      (h := fun y => H (y.2, y.1)) (fun r γ p => map_smul_of_subsingleton (fun p => H (r, p)) γ p)
      (H.continuous.comp continuous_swap) (fun _ _ => rfl) continuous_id
      (map_smul_of_subsingleton fun _ : P => e₀) continuous_const (fun p => H.apply_zero p)
      (fun p => H.apply_one p) c).eq_in_ho.symm
  exact ⟨SequentialSpectrum.toHomotopyCategory.map i,
    by rw [← Functor.map_comp, h2, CategoryTheory.Functor.map_id],
    by rw [← Functor.map_comp, h1, CategoryTheory.Functor.map_id]⟩

/-- For a trivial group and a contractible space `P`, the collapse of `P` to a point is a weak
equivalence of Thom spectra. -/
theorem weakEquivalences_collapsePoint [ContractibleSpace P] (c : Bool) :
    SequentialSpectrum.weakEquivalences (collapsePoint (P := P) ρ c) :=
  (SequentialSpectrum.weakEquivalences_iff_isIso _).2 (isIso_map_collapsePoint ρ c)

/-- For a trivial group and a contractible space `P`, the Thom spectrum of the bundles `ℝ^q`
over `P` is isomorphic to the sphere spectrum in the homotopy category of spectra. -/
theorem nonempty_iso_sphereSpectrum [ContractibleSpace P] (c : Bool) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj (spectrum ρ P c 0) ≅
      SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) := by
  have : MulAction.IsPretransitive Γ Unit := ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
  have := isIso_map_collapsePoint (P := P) ρ c
  exact ⟨asIso (SequentialSpectrum.toHomotopyCategory.map (collapsePoint (P := P) ρ c)) ≪≫
    (thomFundamentalLoops ρ () c).iso SequentialSpectrum.sphereFundamentalLoops⟩

end Collapse

end StiefelThom

/-- The Madsen–Tillmann spectrum `Σ⁰ MTH` of a trivial group `H` is isomorphic to the sphere
spectrum in the homotopy category of spectra. -/
theorem SequentialSpectrum.nonempty_madsenTillmannSuspension_iso_sphereSpectrum {H : Type}
    [Group H] [Subsingleton H] [TopologicalSpace H] (ρ : H →ₜ* orthogonalGroup (Fin 0) ℝ) :
    Nonempty (SequentialSpectrum.toHomotopyCategory.obj
      (SequentialSpectrum.madsenTillmannSuspension ρ) ≅
        SequentialSpectrum.toHomotopyCategory.obj SequentialSpectrum.sphereSpectrum.{0}) :=
  StiefelThom.nonempty_iso_sphereSpectrum _ true
