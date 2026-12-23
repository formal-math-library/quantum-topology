/-
Classes on the bundle of surfaces that die on the group of two discs.
-/
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Canon.Lemmas.StableMappingClass.Kappa.LinkingCocycle
import Canon.Lemmas.StableMappingClass.Kappa.SplitChains

/-!
# Classes that die on two discs

Forgetting one of two discs maps the group of two discs onto the extension of the stabiliser by
the free group, with kernel the powers of the twist round the disc, and there the intersection
form is the coboundary of the exponent of the disc.  So a class of the bundle of closed surfaces
that dies on the group of two discs restricts to the extension as a multiple of the form.

## Main definitions

* `StableMappingClass.Recon.discBundle g`: from two discs to the bundle of closed surfaces.

## Main results

* `StableMappingClass.Recon.exists_eq_smul_formCochain`: the restriction.
-/

open groupCohomology CategoryTheory Surface.Johnson
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {g : ℕ}

variable (g) in
/-- Forgetting one of two discs, on the extension by the free group. -/
def discForget : formGroup g →* FreeOver (MonoidHom.id (wordStabilizer g)) :=
  (SemidirectProduct.map (MonoidHom.id _) (MonoidHom.id _) fun _ => MonoidHom.ext fun _ => rfl).comp
    (bundleHom g)

variable (g) in
/-- The group of two discs over the bundle of closed surfaces. -/
def discBundle : formGroup g →*
    SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g))) :=
  (toClosed (MonoidHom.id _)).comp (discForget g)

/-- Forgetting one of two discs is onto. -/
theorem surjective_discForget : Function.Surjective (discForget g) := fun y => by
  obtain ⟨x, hx⟩ := surjective_bundleHom g ⟨y.left, y.right⟩
  refine ⟨x, ?_⟩
  rw [discForget, MonoidHom.comp_apply, hx]
  exact SemidirectProduct.ext rfl rfl

/-- The form is the coboundary of the exponent of the disc. -/
theorem formCochain_discForget (x y : formGroup g) :
    formCochain (MonoidHom.id (wordStabilizer g)) ![discForget g x, discForget g y] =
      (discIndex (x : DiscPair g) : ℚ) + discIndex (y : DiscPair g) -
        discIndex ((x * y : formGroup g) : DiscPair g) := by
  rw [Subgroup.coe_mul, discIndex_mul x.2.1 x.2.2,
    form_flip (expo (pushPart (x : DiscPair g)))]
  change ((form (expo (pushPart (x : DiscPair g)))
    (expo (forgetEnd (x : DiscPair g) (pushPart (y : DiscPair g)))) : ℤ) : ℚ) = _
  push_cast
  ring

/-- **A class that dies on two discs is a multiple of the form** on the extension by the free
group. -/
theorem exists_eq_smul_formCochain (hT : Closing.TwistKernel (g + 1))
    (z : cocycles (Rep.trivial ℚ (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) ℚ)
      2)
    (hz : groupCohomology.map (A := Rep.trivial ℚ _ ℚ) (B := Rep.trivial ℚ (formGroup g) ℚ)
      (discBundle g) (𝟙 _) 2 (π _ 2 z) = 0) :
    ∃ (l : ℚ) (v : (Fin 1 → FreeOver (MonoidHom.id (wordStabilizer g))) → ℚ),
      (fun t => iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed (MonoidHom.id _) ∘ t)) =
        l • formCochain (MonoidHom.id (wordStabilizer g)) +
          inhomogeneousCochains.d (Rep.trivial ℚ _ ℚ) 1 v := by
  obtain ⟨zA, hzA, hzAx⟩ := map_π (discBundle g) z
  obtain ⟨h, hh⟩ :=
    exists_eq_add_d (f := zA) (f' := 0) ((hzA.symm.trans hz).trans (map_zero _).symm)
  rw [map_zero, zero_add] at hh
  let F : FreeOver (MonoidHom.id (wordStabilizer g)) →
      FreeOver (MonoidHom.id (wordStabilizer g)) → ℚ := fun u u' =>
    iCocycles (Rep.trivial ℚ _ ℚ) 2 z (toClosed (MonoidHom.id _) ∘ ![u, u'])
  have hF : ∀ x y : formGroup g, F (discForget g x) (discForget g y) =
      h ![x] + h ![y] - h ![x * y] := fun x y => by
    have h1 := (congrFun hh ![x, y]).symm.trans (hzAx ![x, y])
    rw [show h = fun t => h ![t 0] from funext fun t => congrArg h (funext fun i => by
      fin_cases i; rfl), d_one_apply (fun s => h ![s])] at h1
    refine (Eq.trans ?_ h1.symm).trans (by simp; ring)
    exact congrArg (iCocycles (Rep.trivial ℚ _ ℚ) 2 z) (funext fun i => by fin_cases i <;> rfl)
  let c : formGroup g := ⟨⟨disc, 1⟩, ⟨by simp, by simp⟩, fun v => by simp [pushPart]⟩
  let l : ℚ := h ![c] - h ![1]
  let D : formGroup g → ℚ := fun x => h ![x] - l * discIndex (x : DiscPair g)
  let G : FreeOver (MonoidHom.id (wordStabilizer g)) →
      FreeOver (MonoidHom.id (wordStabilizer g)) → ℚ := fun u u' =>
    F u u' - l * formCochain (MonoidHom.id (wordStabilizer g)) ![u, u']
  have hD : ∀ x y : formGroup g, G (discForget g x) (discForget g y) = D x + D y - D (x * y) :=
    fun x y => by
      simp only [G, D, hF, formCochain_discForget]
      ring
  have hc0 : discForget g c = 1 := by
    refine SemidirectProduct.ext ?_ ?_
    · change pushPart (c : DiscPair g) = 1
      simp [c, pushPart]
    · refine Subtype.ext (MulEquiv.ext fun v => ?_)
      change forgetEnd (c : DiscPair g) v = v
      simp [c, forgetEnd_apply]
  have hnorm : ∀ x k : formGroup g, discForget g k = 1 → D (x * k) = D x + D k - D 1 :=
    fun x k hk => by
      have e := hD x k
      rw [hk, ← map_one (discForget g), hD x 1, mul_one] at e
      linarith
  have hDc : D c = D 1 := by simp [D, l, c, discIndex]
  have hpow : ∀ n : ℤ, D (c ^ n) = D 1 := fun n => by
    induction n with
    | zero => simp
    | succ i ih => rw [zpow_add_one, hnorm _ _ hc0, ih, hDc]; ring
    | pred i ih =>
      have e := hnorm (c ^ (-(i : ℤ) - 1)) c hc0
      rw [← zpow_add_one, sub_add_cancel, ih, hDc] at e
      linarith
  have hwd : ∀ x k : formGroup g, discForget g k = 1 → D (x * k) = D x := fun x k hk => by
    obtain ⟨n, hn⟩ := eq_disc_zpow hT k.2.1 (congrArg SemidirectProduct.left hk) fun v =>
      congrArg (fun u : FreeOver (MonoidHom.id (wordStabilizer g)) => (u.right : MulAut _) v) hk
    have hkc : k = c ^ n := Subtype.ext (by
      rw [hn, SubgroupClass.coe_zpow]
      exact ((map_zpow (SemidirectProduct.inl : DiscFree g →* DiscPair g) disc n)).trans rfl)
    rw [hnorm x k hk, hkc, hpow]
    ring
  choose pre hpre using surjective_discForget (g := g)
  refine ⟨l, fun t => D (pre (t 0)), funext fun t => ?_⟩
  rw [Pi.add_apply, d_one_apply (fun u => D (pre u)), Pi.smul_apply, smul_eq_mul]
  have e := hD (pre (t 0)) (pre (t 1))
  rw [hpre, hpre] at e
  have h2 : D (pre (t 0) * pre (t 1)) = D (pre (t 0 * t 1)) := by
    rw [← hwd (pre (t 0 * t 1)) ((pre (t 0 * t 1))⁻¹ * (pre (t 0) * pre (t 1)))
      (by simp [hpre]), mul_inv_cancel_left]
  rw [h2] at e
  have ht : t = ![t 0, t 1] := funext fun i => by fin_cases i <;> rfl
  simp only [G, F, ← ht] at e
  linarith

end StableMappingClass.Recon
