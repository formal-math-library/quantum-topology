/-
Framed links which are simple over the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Core
import Canon.Lemmas.Skein.Fibred.Charts
import Canon.Lemmas.Skein.Fibred.Cores

/-!
# Framed links which are simple over the once-punctured torus

A framed link of the thickened once-punctured torus is simple over the surface when the shadows
of its cores are disjoint embedded closed curves.  These curves lift to the plane, to a system of
lifted curves (`Skein.Punctured.IsPMulti`), and the link may be pushed along the fibres until its
cores lie at the level `0`.  So its class in the skein algebra is a multiple of the class of the
system of lifted curves.

## Main results

* `Skein.Punctured.isPMulti_of_isCoreSystem_level`: curves of the plane over which the curves
  at the level `0` form a core system are a system of lifted curves.
* `Skein.Punctured.exists_smul_pClass_of_isSimpleOver`: the class of a framed link which is
  simple over the punctured torus is a multiple of the class of a system of lifted curves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- Let the curves `γ i` of the plane be smooth, avoid the lattice and advance by integer vectors
in one turn.  If the curves over them in the thickened punctured torus, at the level `0`, form a
core system, then the curves `γ i` form a system of lifted curves. -/
theorem isPMulti_of_isCoreSystem_level {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} {w : Fin n → ℤ × ℤ}
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hl : ∀ i s, γ i s ∉ lattice)
    (hw : ∀ i s, γ i (s + 1) = γ i s + (((w i).1 : ℝ), ((w i).2 : ℝ)))
    (hc : Fibred.IsCoreSystem (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      fun i s => (proj (γ i s), (0 : ℝ))) : IsPMulti γ := by
  have hinj : ∀ i j s s', γ i s - γ j s' ∈ lattice → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' h
    refine hc.2.2.2.1 i j s s' ?_
    show (proj (γ i s), (0 : ℝ)) = (proj (γ j s'), (0 : ℝ))
    rw [(proj_eq_proj_iff (hl i s) (hl j s')).2 h]
  refine ⟨fun i => ⟨w i, hγ i, hw i, fun s => ?_, hl i, fun s s' h => (hinj i i s s' h).2⟩,
    fun i j s s' h => (hinj i j s s' h).1⟩
  -- the velocity of the lift does not vanish, since the curve over it is immersed
  refine (injective_mfderiv_proj_comp_iff (hγ i) (hl i) s).1 fun u v huv => ?_
  have hσ : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) (fun s => proj (γ i s)) s :=
    (contMDiff_proj_comp (hγ i).contMDiff (hl i)).mdifferentiable (by simp) s
  have hz : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => (0 : ℝ)) s :=
    mdifferentiableAt_const
  refine hc.2.2.1 i s ?_
  rw [mfderiv_prodMk hσ hz, mfderiv_const]
  exact Prod.ext huv rfl

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- The class of a framed link which is simple over the punctured torus is a multiple of the
class of a system of lifted curves. -/
theorem exists_smul_pClass_of_isSimpleOver
    {L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (Surface.puncturedTorus × ℝ)}
    (hL : Fibred.IsSimpleOver (thickenedOrientation o')
      (Prod.fst : Surface.puncturedTorus × ℝ → Surface.puncturedTorus) L) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → ℝ × ℝ), IsPMulti γ ∧
      ∃ r : R, SkeinModule.mk (thickenedOrientation o') R A L = r • pClass o' R A γ := by
  obtain ⟨n, b, hb, hLb, hreg, h0⟩ := hL
  have hc := Fibred.isCoreSystem_of_isBandFamily hb
  have hE2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    simp
  -- the cores are pushed along the fibres to the level `0`
  obtain ⟨hc0, hspan⟩ := Fibred.coreSpan_eq_coreSpan_level (Fibred.isFibred_fst hE2 o') R A hc
    hreg h0
  -- the shadows of the cores are lifted to the plane
  have hσ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ fun s => (b i (s, 0)).1 :=
    fun i => contMDiff_fst.comp (hc.1 i)
  have hσper : ∀ i s, (b i (s + 1, 0)).1 = (b i (s, 0)).1 :=
    fun i s => congrArg Prod.fst (hc.2.1 i s)
  choose γ w hγ hγl hγp hγw using fun i => exists_lift (hσ i) (hσper i)
  have hfun : (fun i s => ((b i (s, 0)).1, (0 : ℝ))) = fun i => liftCore (γ i) fun _ => 0 := by
    funext i s
    rw [liftCore, hγp i s]
  have hmulti : IsPMulti γ := by
    refine isPMulti_of_isCoreSystem_level hγ hγl hγw ?_
    rw [hfun] at hc0
    exact hc0
  refine ⟨n, γ, hmulti, ?_⟩
  have hmem := Fibred.mk_mem_coreSpan (thickenedOrientation o') R A hb hLb
  rw [hspan, hfun, coreSpan_liftCore o' R A hmulti (fun _ => contDiff_const) fun _ _ => rfl]
    at hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
  exact ⟨r, hr.symm⟩

end Skein.Punctured
