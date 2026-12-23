import Canon.Lemmas.Soergel.Singular.Extended

/-!
# Strict retractions between complexes of bimodules

A complex is a strict retract of another when chain maps of degree zero, linear over both rings,
compose to the identity on it.  Restrictions and changes of variables keep strict retractions.

Everything here is a helper for proofs; no notion of the library is defined in this file.

Up to homotopy, retractions also pass through homotopy equivalences.

## Main results

* `Soergel.GradedBimoduleComplex.IsStrictRetract.comap`, `IsStrictRetract.extendScalars`.
* `Soergel.GradedBimoduleComplex.IsHtpyRetract.htpy_trans`: retractions up to homotopy between
  complexes equivalent to given ones.
-/

open TensorProduct

noncomputable section

namespace Soergel.GradedBimoduleComplex

variable {k : Type} [CommRing k] {ι κ μ σ ι' κ' : Type} {wl : ι → ℤ} {wm : κ → ℤ} {wr : μ → ℤ}
  {wl' : ι' → ℤ} {wm' : κ' → ℤ}

/-- `X` is a strict retract of `T`: chain maps of degree zero over both rings compose to the
identity of `X`. -/
def IsStrictRetract (X T : GradedBimoduleComplex k wl wm) : Prop :=
  ∃ (f : T.carrier →ₗ[k] X.carrier) (g : X.carrier →ₗ[k] T.carrier),
    IsBimodHom T X 0 0 f ∧ IsBimodHom X T 0 0 g ∧ (∀ t, f (T.d t) = X.d (f t)) ∧
      (∀ x, g (X.d x) = T.d (g x)) ∧ ∀ x, f (g x) = x

/-- `X` is a retract of `T` up to homotopy. -/
def IsHtpyRetract (X T : GradedBimoduleComplex k wl wm) : Prop :=
  ∃ (f : T.carrier →ₗ[k] X.carrier) (g : X.carrier →ₗ[k] T.carrier)
    (H : X.carrier →ₗ[k] X.carrier),
    IsBimodHom T X 0 0 f ∧ IsBimodHom X T 0 0 g ∧ IsBimodHom X X 0 (-1) H ∧
      (∀ t, f (T.d t) = X.d (f t)) ∧ (∀ x, g (X.d x) = T.d (g x)) ∧
      ∀ x, f (g x) - x = X.d (H x) + H (X.d x)

variable {X T U X' T' : GradedBimoduleComplex k wl wm}

/-- A strict retraction is one up to homotopy. -/
theorem IsStrictRetract.isHtpyRetract (h : IsStrictRetract X T) : IsHtpyRetract X T := by
  obtain ⟨f, g, hf, hg, hfd, hgd, hfg⟩ := h
  exact ⟨f, g, 0, hf, hg, IsBimodHom.zero X X 0 (-1), hfd, hgd, fun x => by simp [hfg]⟩

/-- A retraction up to homotopy tensored on the right. -/
theorem IsHtpyRetract.tensor_right (h : IsHtpyRetract X T)
    (Y : GradedBimoduleComplex k wm wr) : IsHtpyRetract (X.tensor Y) (T.tensor Y) := by
  obtain ⟨f, g, H, hf, hg, hH, hfd, hgd, hfg⟩ := h
  refine ⟨tensorMap f LinearMap.id hf.xr fun _ _ => rfl,
    tensorMap g LinearMap.id hg.xr fun _ _ => rfl,
    tensorMap H LinearMap.id hH.xr fun _ _ => rfl,
    (hf.tensorMap (IsBimodHom.id Y)).congr_deg (add_zero 0) (add_zero 0),
    (hg.tensorMap (IsBimodHom.id Y)).congr_deg (add_zero 0) (add_zero 0),
    (hH.tensorMap (IsBimodHom.id Y)).congr_deg (by simp) (by simp),
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · induction t using tensor_induction with
    | tmul m y => simp [tensor_d_tmul, hfd, hf.sign_apply_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
  · induction t using tensor_induction with
    | tmul m y => simp [tensor_d_tmul, hgd, hg.sign_apply_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
  · induction t using tensor_induction with
    | tmul m y =>
      simp only [tensor_d_tmul, map_add, tensorMap_tmul, LinearMap.id_coe, id_eq,
        hH.sign_apply_neg_one, neg_tmul]
      rw [← sub_tmul, hfg m, add_tmul]
      abel
    | add p q hp hq =>
      simp only [map_add]
      rw [add_sub_add_comm, hp, hq]
      abel

/-- A retraction up to homotopy passes to equivalent complexes. -/
theorem IsHtpyRetract.htpy_trans (h : IsHtpyRetract X T) (hX : HtpyEquiv X X')
    (hT : HtpyEquiv T T') : IsHtpyRetract X' T' := by
  obtain ⟨f, g, H, hf, hg, hH, hfd, hgd, hfg⟩ := h
  obtain ⟨a⟩ := hX
  obtain ⟨b⟩ := hT
  refine ⟨a.f ∘ₗ f ∘ₗ b.g, b.f ∘ₗ g ∘ₗ a.g,
    a.f ∘ₗ f ∘ₗ b.h ∘ₗ g ∘ₗ a.g + a.f ∘ₗ H ∘ₗ a.g + a.h',
    (a.hf.comp (hf.comp b.hg)).congr_deg (by simp) (by simp),
    (b.hf.comp (hg.comp a.hg)).congr_deg (by simp) (by simp),
    (((a.hf.comp (hf.comp (b.hh.comp (hg.comp a.hg)))).congr_deg (by simp) (by simp)).add
      ((a.hf.comp (hH.comp a.hg)).congr_deg (by simp) (by simp))).add a.hh',
    fun t => by simp [b.g_d, hfd, a.f_d], fun x => by simp [a.g_d, hgd, b.f_d], fun x => ?_⟩
  have h₁ := congrArg (fun v => a.f (f v)) (b.gf (g (a.g x)))
  have h₂ := congrArg a.f (hfg (a.g x))
  have h₃ := a.fg x
  simp only [map_sub, map_add, ← hgd, ← a.g_d] at h₁ h₂
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add, ← a.f_d, ← hfd]
  rw [show a.f (f (b.g (b.f (g (a.g x))))) - x =
    (a.f (f (b.g (b.f (g (a.g x))))) - a.f (f (g (a.g x)))) +
      (a.f (f (g (a.g x))) - a.f (a.g x)) + (a.f (a.g x) - x) by abel, h₁, h₂, h₃]
  simp only [hgd, a.g_d, a.f_d, hfd]
  abel

/-- A strict retraction with renamed variables. -/
theorem IsStrictRetract.comap (h : IsStrictRetract X T) (u : ι' → ι) (v : κ' → κ)
    (hu : ∀ i, wl (u i) = wl' i) (hv : ∀ j, wm (v j) = wm' j) :
    IsStrictRetract (X.comap u v hu hv) (T.comap u v hu hv) := by
  obtain ⟨f, g, hf, hg, hfd, hgd, hfg⟩ := h
  exact ⟨f, g, ⟨fun i => hf.xl (u i), fun j => hf.xr (v j), hf.mem⟩,
    ⟨fun i => hg.xl (u i), fun j => hg.xr (v j), hg.mem⟩, hfd, hgd, hfg⟩

/-- A strict retraction extended by further variables. -/
theorem IsStrictRetract.extendScalars (h : IsStrictRetract X T) (ws : σ → ℤ) :
    IsStrictRetract (X.extendScalars ws) (T.extendScalars ws) := by
  obtain ⟨f, g, hf, hg, hfd, hgd, hfg⟩ := h
  let V : ∀ {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B],
      (A →ₗ[k] B) → (A ⊗[k] MvPolynomial σ k →ₗ[k] B ⊗[k] MvPolynomial σ k) :=
    fun u => TensorProduct.map u LinearMap.id
  have h₁ : V f ∘ₗ V T.d = V X.d ∘ₗ V f := by
    simp only [V, ← TensorProduct.map_comp]
    rw [show f ∘ₗ T.d = X.d ∘ₗ f from LinearMap.ext hfd]
  have h₂ : V g ∘ₗ V X.d = V T.d ∘ₗ V g := by
    simp only [V, ← TensorProduct.map_comp]
    rw [show g ∘ₗ X.d = T.d ∘ₗ g from LinearMap.ext hgd]
  have h₃ : V f ∘ₗ V g = LinearMap.id := by
    simp only [V, ← TensorProduct.map_comp]
    rw [show f ∘ₗ g = LinearMap.id from LinearMap.ext hfg, LinearMap.id_comp, TensorProduct.map_id]
  exact ⟨V f, V g, hf.extendScalars ws, hg.extendScalars ws,
    fun t => LinearMap.congr_fun h₁ t, fun t => LinearMap.congr_fun h₂ t,
    fun t => LinearMap.congr_fun h₃ t⟩

end Soergel.GradedBimoduleComplex
