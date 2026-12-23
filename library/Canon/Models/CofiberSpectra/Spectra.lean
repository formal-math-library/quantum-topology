import Canon.Models.CofiberSpectra.LevelCGWH


namespace SuspensionSpectrum

open Topology OnePoint

universe u

theorem compactlyGeneratedSpace_compact_prod (Y : Type) [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] (A : Type u) [TopologicalSpace A] [CompactlyGeneratedSpace A] :
    CompactlyGeneratedSpace (Y × A) := by
  refine uCompactlyGeneratedSpace_of_continuous_maps fun {Z} _ f h => ?_
  refine (CompactlyGeneratedCarriers.isQuotientMap_testSum A).continuous_lift_prod_right ?_
  have hc : ∀ i : (S : CompHaus.{u}) × C(S, A), Continuous fun q : i.1 × Y => f (q.2, i.2 q.1) :=
    fun i => h (CompHaus.of (i.1 × Y)) ⟨fun q => (q.2, i.2 q.1),
      continuous_snd.prodMk (i.2.continuous.comp continuous_fst)⟩
  let G : (Σ i : (S : CompHaus.{u}) × C(S, A), i.1) → C(Y, Z) := fun p =>
    ⟨fun y => f (y, CompactlyGeneratedCarriers.testSum A p),
      (hc p.1).comp (continuous_const.prodMk continuous_id)⟩
  have hG : Continuous G :=
    continuous_sigma fun i => (ContinuousMap.curry ⟨_, hc i⟩).continuous
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨G, hG⟩).comp continuous_swap

variable (X : TopSpectrum.{u})

theorem continuous_σ (n : ℕ) : Continuous fun p : sphere 1 × X.X n => X.σ n p.1 p.2 := by
  have := X.cg n
  have := compactlyGeneratedSpace_compact_prod (sphere 1) (X.X n)
  exact continuous_from_uCompactlyGeneratedSpace _ fun S g => X.kcont_σ n g

def suspσ (n : ℕ) (t : sphere 1) :
    CofiberSpectra.SuspCarrier (X.base n) → CofiberSpectra.SuspCarrier (X.base (n + 1)) :=
  Quot.map (fun p => (X.σ n t p.1, p.2)) fun p q h => by
    have hc : ∀ p : X.X n × unitInterval, PointedTopCat.SuspensionCollapsed (X.base n) p →
        PointedTopCat.SuspensionCollapsed (X.base (n + 1)) (X.σ n t p.1, p.2) :=
      fun p hp => hp.imp (fun e => show X.σ n t p.1 = X.base (n + 1) by rw [e, X.σ_base]) id
    exact ⟨hc p h.1, hc q h.2⟩

theorem continuous_suspσ (n : ℕ) :
    Continuous fun p : sphere 1 × CofiberSpectra.SuspCarrier (X.base n) => suspσ X n p.1 p.2 := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  exact continuous_quot_mk.comp (((continuous_σ X n).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd))

def spectrum : TopSpectrum.{u} where
  X n := CofiberSpectra.SuspCarrier (X.base n)
  cg n := by
    have := X.cg n
    exact CompactlyGeneratedCarriers.compactlyGeneratedSpace_suspCarrier (X.base n)
  wh n := by
    have := X.cg n
    have := X.wh n
    exact SuspensionCarrierCGWH.weakHausdorffSpace_suspCarrier (X.base n)
  base n := Quot.mk _ (X.base n, 0)
  σ := suspσ X
  kcont_σ n := fun _ g => (continuous_suspσ X n).comp g.continuous
  σ_infty n x := by
    induction x using Quot.ind with
    | mk p =>
      exact Quot.sound ⟨Or.inl (X.σ_infty n p.1), Or.inr (Or.inl rfl)⟩
  σ_base n t := by
    show Quot.mk _ (X.σ n t (X.base n), (0 : unitInterval)) = Quot.mk _ (X.base (n + 1), 0)
    rw [X.σ_base]

def suspSpectrum : CofiberSpectra.SuspSpectrum X where
  spectrum := spectrum X
  level _ := Homeomorph.refl _
  level_base _ := rfl
  level_σ _ _ _ _ := rfl

theorem suspSpectrumStatement : CofiberSpectra.SuspSpectrumStatement.{u} :=
  fun X => ⟨suspSpectrum X⟩

theorem suspSpectrumStatement_unfolded :
    ∀ X : TopSpectrum.{u}, Nonempty (CofiberSpectra.SuspSpectrum X) :=
  suspSpectrumStatement

end SuspensionSpectrum

namespace LoopSpectrumBuild

open CategoryTheory Topology OnePoint KificationLemmas

universe u

theorem kcont_comp {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : KContinuous.{u} f) {K : Type u} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {φ : K → Y} (hφ : Continuous φ) : Continuous (f ∘ φ) :=
  hf (i := CompHaus.of K) ⟨φ, hφ⟩

variable (X : TopSpectrum.{u})

abbrev LoopCarrier (n : ℕ) : Type u :=
  TopCat.toCompactlyGenerated.{u, u}.obj (TopCat.of (Path (X.base n) (X.base n)))

def loopEquiv (n : ℕ) : LoopCarrier X n ≃ Path (X.base n) (X.base n) := Equiv.refl _

theorem continuous_loopEquiv (n : ℕ) : Continuous (loopEquiv X n) :=
  continuous_toSpace (TopCat.of (Path (X.base n) (X.base n)))

theorem kcont_loopEquiv_symm (n : ℕ) : KContinuous.{u} (loopEquiv X n).symm :=
  fun K g => continuous_toKification (TopCat.of (Path (X.base n) (X.base n))) K g

def loopσPath (n : ℕ) (t : sphere 1) (ω : Path (X.base n) (X.base n)) :
    Path (X.base (n + 1)) (X.base (n + 1)) where
  toFun s := X.σ n t (ω s)
  continuous_toFun := by
    have h := kcont_comp (X.kcont_σ n)
      (φ := fun s : ULift.{u} unitInterval => (t, ω s.down)) (continuous_const.prodMk
        (ω.continuous.comp continuous_uliftDown))
    exact h.comp continuous_uliftUp
  source' := by simp [X.σ_base]
  target' := by simp [X.σ_base]

def loopσ (n : ℕ) (t : sphere 1) (ω : LoopCarrier X n) : LoopCarrier X (n + 1) :=
  (loopEquiv X (n + 1)).symm (loopσPath X n t (loopEquiv X n ω))

theorem kcont_loopσ (n : ℕ) :
    KContinuous.{u} fun p : sphere 1 × LoopCarrier X n => loopσ X n p.1 p.2 := by
  intro S g
  let g₁ : S → sphere 1 := fun x => (g x).1
  let g₂ : S → Path (X.base n) (X.base n) := fun x => loopEquiv X n (g x).2
  have hg₁ : Continuous g₁ := continuous_fst.comp g.continuous
  have hg₂ : Continuous g₂ :=
    (continuous_loopEquiv X n).comp (continuous_snd.comp g.continuous)
  have hψ : Continuous fun p : S × ULift.{u} unitInterval => (g₁ p.1, g₂ p.1 p.2.down) :=
    (hg₁.comp continuous_fst).prodMk ((Path.continuous_uncurry_iff.mpr hg₂).comp
      (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
  have hσ := kcont_comp (X.kcont_σ n) hψ
  have hpath : Continuous fun x : S => loopσPath X n (g₁ x) (g₂ x) := by
    refine Path.continuous_uncurry_iff.mp ?_
    exact hσ.comp (continuous_fst.prodMk (continuous_uliftUp.comp continuous_snd))
  exact (kcont_loopEquiv_symm X (n + 1)) (i := CompHaus.of S) ⟨_, hpath⟩

def loopTopSpectrum : TopSpectrum.{u} where
  X := LoopCarrier X
  cg n := (TopCat.toCompactlyGenerated.{u, u}.obj
    (TopCat.of (Path (X.base n) (X.base n)))).is_compactly_generated
  wh n := @CofiberSpectra.loopWH (X.X n) _ (X.wh n) (X.base n)
  base n := (loopEquiv X n).symm (Path.refl _)
  σ := loopσ X
  kcont_σ := kcont_loopσ X
  σ_infty n ω := by
    refine Path.ext (funext fun s => ?_)
    exact X.σ_infty n _
  σ_base n t := by
    refine Path.ext (funext fun s => ?_)
    exact X.σ_base n t

end LoopSpectrumBuild

namespace CofiberSpectra

open LoopSpectrumBuild

universe u

def loopSpectrum (X : TopSpectrum.{u}) : LoopSpectrum X where
  spectrum := loopTopSpectrum X
  level := loopEquiv X
  continuous_level := continuous_loopEquiv X
  kcont_level_symm := kcont_loopEquiv_symm X
  level_base _ := rfl
  level_σ _ _ _ _ := rfl

theorem loopSpectrum_exists : LoopSpectrumStatement.{u} := fun X => ⟨loopSpectrum X⟩

end CofiberSpectra
