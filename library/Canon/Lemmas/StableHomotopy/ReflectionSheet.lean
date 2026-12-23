import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.Lemmas.StableHomotopy.HomotopicHomeomorph

/-!
# One sheet of the universal bundle with signs

Let `ε : Γ → {±1}` be onto, with kernel the image of `j : K → Γ`. The orbits of `Γ` in
`E Γ' × {±1}` are the orbits of `K` in the sheet `E Γ' × {1}`, so the inclusion of the sheet
induces homeomorphisms of the Thom spaces and a weak equivalence of the Thom spectra.

## Main statements

* `StiefelThom.weakEquivalences_spectrumMap_sheet`.
-/

open Matrix CategoryTheory
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {Γ Γ' K : Type} [Group Γ] [Group Γ'] [TopologicalSpace Γ'] [ContinuousMul Γ'] [Group K]
  {ε : Γ →* ℤˣ} {φ : Γ →* Γ'} {j : K →* Γ} [MulAction K (MilnorJoin Γ')]
  {N q : ℕ} {c : Bool}

/-- A fixed element of sign `ε γ = s`, for a homomorphism `ε` onto `{±1}`. -/
def signLift (hε : Function.Surjective ε) (s : ℤˣ) : Γ :=
  (hε s).choose

theorem map_signLift (hε : Function.Surjective ε) (s : ℤˣ) : ε (signLift hε s) = s :=
  (hε s).choose_spec

variable (ε φ) in
/-- The inclusion `p ↦ (p, 1)` of the sheet `1`. -/
def sheetPoint (p : MilnorJoin Γ') : ReflectionJoin ε φ :=
  (p, 1)

omit [ContinuousMul Γ'] in
variable (ε φ) in
theorem continuous_sheetPoint : Continuous (sheetPoint ε φ) :=
  continuous_id.prodMk continuous_const

/-- The point of the sheet `1` in the orbit of a point, without its sign. -/
def Disc.toSheet (hε : Function.Surjective ε) (ρ' : Γ →* orthogonalGroup (Fin N) ℝ)
    (x : Disc (ReflectionJoin ε φ) c q N N) : Disc (MilnorJoin Γ') c q N N :=
  Disc.map (fun p : ReflectionJoin ε φ => p.1) (Disc.smul ρ' (signLift hε x.1.1.2) x)

theorem Disc.continuous_toSheet (hε : Function.Surjective ε)
    (ρ' : Γ →* orthogonalGroup (Fin N) ℝ) :
    Continuous (Disc.toSheet hε ρ' : Disc (ReflectionJoin ε φ) c q N N → _) := by
  have hval : Continuous fun x : Disc (ReflectionJoin ε φ) c q N N => x.1 :=
    continuous_subtype_val
  have hs : Continuous fun x : Disc (ReflectionJoin ε φ) c q N N => x.1.1.2 := hval.fst.snd
  exact Continuous.subtype_mk
    ((((continuous_of_discreteTopology (f := fun s => φ (signLift hε s))).comp hs).smul
        hval.fst.fst).prodMk
      ((hval.snd.fst.matrix_mul ((continuous_of_discreteTopology
        (f := fun s => ((ρ' (signLift hε s)⁻¹ : orthogonalGroup (Fin N) ℝ) :
          Matrix (Fin N) (Fin N) ℝ))).comp hs)).prodMk hval.snd.snd)) _

variable {ρ : K →* orthogonalGroup (Fin N) ℝ} {ρ' : Γ →* orthogonalGroup (Fin N) ℝ}
  (hε : Function.Surjective ε) (hj : ∀ k, ε (j k) = 1) (hker : ∀ γ, ε γ = 1 → ∃ k, j k = γ)
  (hK : ∀ k (p : MilnorJoin Γ'), k • p = φ (j k) • p) (hρ : ∀ k, ρ' (j k) = ρ k)

omit [ContinuousMul Γ'] in
include hj hK in
/-- The inclusion of the sheet `1` is equivariant. -/
theorem sheetPoint_smul (k : K) (p : MilnorJoin Γ') :
    sheetPoint ε φ (k • p) = j k • sheetPoint ε φ p :=
  Prod.ext (hK k p) (((mul_one _).trans (hj k)).symm)

/-- The map of Thom spaces back to the sheet. -/
def Space.toSheet : Space ρ' (ReflectionJoin ε φ) c N q → Space ρ (MilnorJoin Γ') c N q :=
  Quotient.map' (Sum.map (Disc.toSheet hε ρ') id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [h.1, trivial]
      · rcases b with x | u
        exacts [h.2, trivial]
    · rcases a with x | u
      · let τ := signLift hε x.1.1.2
        let τ' := signLift hε (ε γ * x.1.1.2)
        obtain ⟨k, hk⟩ := hker (τ' * γ * τ⁻¹) (by
          rw [map_mul, map_mul, map_inv, map_signLift, map_signLift, mul_right_comm (ε γ),
            Int.units_mul_self, one_mul, mul_inv_cancel])
        refine Or.inr ⟨k, congrArg Sum.inl ?_⟩
        show _ = Disc.map (fun p : ReflectionJoin ε φ => p.1) (Disc.smul ρ' τ' (Disc.smul ρ' γ x))
        rw [← Disc.smul_mul, show τ' * γ = j k * τ by rw [hk, inv_mul_cancel_right],
          Disc.smul_mul]
        refine Subtype.ext (Prod.ext (hK k _) (Prod.ext ?_ rfl))
        show _ * (ρ k⁻¹).1 = _ * (ρ' (j k)⁻¹).1
        rw [← map_inv, hρ]
        rfl
      · exact Or.inr ⟨1, rfl⟩)

theorem Space.continuous_toSheet :
    Continuous (Space.toSheet hε hker hK hρ :
      Space ρ' (ReflectionJoin ε φ) c N q → Space ρ (MilnorJoin Γ') c N q) :=
  Continuous.quotient_map' ((Disc.continuous_toSheet hε ρ').sumMap continuous_id) _

include hε hker in
/-- The inclusion of the sheet `1` induces a weak equivalence of Thom spectra. -/
theorem weakEquivalences_spectrumMap_sheet :
    SequentialSpectrum.weakEquivalences (spectrumMap (n := N) (ρ := ρ) (ρ' := ρ') hρ
      (f := sheetPoint ε φ) (sheetPoint_smul hj hK) (continuous_sheetPoint ε φ) c) := by
  refine SequentialSpectrum.weakEquivalences_of_homotopic_homeomorph _
    (fun q =>
      { toFun := Space.map (ρ := ρ) (ρ' := ρ') hρ (sheetPoint_smul hj hK)
        invFun := Space.toSheet hε hker hK hρ
        left_inv := fun z => ?_
        right_inv := fun z => ?_
        continuous_toFun := Space.continuous_map hρ _ (continuous_sheetPoint ε φ)
        continuous_invFun := Space.continuous_toSheet hε hker hK hρ })
    (fun q => ⟨fun p => Space.map hρ (sheetPoint_smul hj hK) p.1,
      (Space.continuous_map hρ _ (continuous_sheetPoint ε φ)).comp continuous_fst⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  · induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · obtain ⟨k, hk⟩ := hker (signLift hε (1 : ℤˣ)) (map_signLift hε 1)
        refine (congrArg (Space.mk ρ) ?_).trans (Space.mk_smul k x)
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
        · show φ (signLift hε 1) • x.1.1 = k • x.1.1
          rw [hK, hk]
        · show x.1.2.1 * (ρ' (signLift hε 1)⁻¹).1 = x.1.2.1 * (ρ k⁻¹).1
          rw [← hk, ← map_inv, hρ]
      · rfl
  · induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · refine (congrArg (Space.mk ρ') ?_).trans (Space.mk_smul (signLift hε x.1.1.2) x)
        refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
        show (1 : ℤˣ) = ε (signLift hε x.1.1.2) * x.1.1.2
        rw [map_signLift, Int.units_mul_self]
      · rfl

end StiefelThom
