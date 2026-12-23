import Canon.Models.LinkingNumber.Count
import Canon.Models.LinkingNumber.Laws

noncomputable section
open Set
open scoped unitInterval
namespace Linking
namespace MirrorLaw
open Ray Complex ComplexConjugate

/-- The antilinear map `J (v₁, v₂) = (v̄₁, -v̄₂)` on spinors. -/
def J (v : V) : V := (conj v.1, -conj v.2)

lemma continuous_J : Continuous J := by
  unfold J
  have := Complex.continuous_conj
  fun_prop

/-- `J` as a continuous map. -/
def Jc : C(V, V) := ⟨J, continuous_J⟩

lemma J_ne {v : V} (hv : v ≠ 0) : J v ≠ 0 := by
  intro h
  apply hv
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [J, Prod.fst_zero, Prod.snd_zero, neg_eq_zero, map_eq_zero] at h1 h2
  exact Prod.ext h1 h2

lemma ua_mirror (p : E) : ua (mirror p) = -ua p := by
  simp [ua, nr, mirror, neg_div]

lemma ub_mirror (p : E) : ub (mirror p) = ub p := by
  simp [ub, nr, mirror]

lemma uc_mirror (p : E) : uc (mirror p) = uc p := by
  simp [uc, nr, mirror]

lemma Pm_J (p : E) (v : V) : Pm (mirror p) (J v) = J (Pm p v) := by
  rw [Pm_apply, Pm_apply, ua_mirror, ub_mirror, uc_mirror]
  simp only [J, map_mul, map_add, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ext <;> ring

lemma ln_J {p : E} {v : V} (h : Ln p v) : Ln (mirror p) (J v) :=
  ⟨by rw [Pm_J, h.1], J_ne h.2⟩

lemma ip_J (v w : V) : ip (J v) (J w) = conj (ip v w) := by
  simp only [ip, J, map_add, map_mul, map_neg, Complex.conj_conj]
  ring

lemma ip_smul_right (a : ℂ) (v w : V) : ip v (a • w) = conj a * ip v w := by
  simp only [ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul]
  ring

lemma inc_conj (r : C(I, ℂ)) (hr : ∀ t, r t ≠ 0) (r' : C(I, ℂ)) (h : ∀ t, r' t = conj (r t)) :
    inc r' = conj (inc r) := by
  obtain ⟨L, hL⟩ := logEx cI r hr
  have hc : Continuous fun t => conj (L t) := Complex.continuous_conj.comp L.continuous
  rw [inc_eq r L hL, inc_eq r' ⟨fun t => conj (L t), hc⟩ (fun t => by
    simp only [ContinuousMap.coe_mk, h, ← hL, ← Complex.exp_conj])]
  simp

/-- The factor `ν` with `ip w (ell (σ ∘ γ)) = ν · ip w (J (ell γ))`. -/
def nu (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) : C(I, ℂ) :=
  ⟨fun t => conj (ip (ell (mirror.comp γ) t) (J (ell γ t)) / ip (J (ell γ t)) (J (ell γ t))), by
    have h1 := continuous_ip (ell (mirror.comp γ)).continuous
      (continuous_J.comp (ell γ).continuous)
    have h2 := continuous_ip (continuous_J.comp (ell γ).continuous)
      (continuous_J.comp (ell γ).continuous)
    exact Complex.continuous_conj.comp (h1.div h2 fun t =>
      ip_self_ne (J_ne ((ell_spec γ hγ).1 t).2))⟩

lemma ell_mirror (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) (t : I) :
    ell (mirror.comp γ) t = conj (nu γ hγ t) • J (ell γ t) := by
  have hm : ∀ t, (mirror.comp γ) t ≠ 0 := fun t h => hγ t (by
    have := congrArg mirror h
    simpa [mirror, Prod.ext_iff] using this)
  have h1 := ((ell_spec _ hm).1 t)
  have h2 := ln_J ((ell_spec γ hγ).1 t)
  simp only [nu, ContinuousMap.coe_mk, Complex.conj_conj]
  exact same_line h2.2 (Pm_det h1.1 h2.1)

lemma nu_ne (γ : C(I, E)) (hγ : ∀ t, γ t ≠ 0) (t : I) : nu γ hγ t ≠ 0 := by
  have hm : ∀ t, (mirror.comp γ) t ≠ 0 := fun t h => hγ t (by
    have := congrArg mirror h
    simpa [mirror, Prod.ext_iff] using this)
  intro h
  have := ell_mirror γ hγ t
  rw [h, map_zero, zero_smul] at this
  exact ((ell_spec _ hm).1 t).2 this

/-- The side term of `σ ∘ F` with the lift `J ∘ W`: the conjugate side term of `F`, plus a
correction that depends only on the side path `F ∘ j`. -/
lemma R_mirror (F : C(I × I, E)) (hF : ∀ x, F x ≠ 0) (W : C(I × I, V)) (hW : Lift F W)
    (j : C(I, I × I)) :
    R (mirror.comp F) (Jc.comp W) j = inc (nu (F.comp j) fun t => hF (j t)) + conj (R F W j) := by
  set γ := F.comp j
  have hγ : ∀ t, γ t ≠ 0 := fun t => hF (j t)
  obtain ⟨g, hg⟩ := logEx cI (nu γ hγ) (nu_ne γ hγ)
  let r : C(I, ℂ) := ⟨fun t => conj (rat γ (W.comp j) t),
    Complex.continuous_conj.comp (rat γ (W.comp j)).continuous⟩
  have hr0 : ∀ t, rat γ (W.comp j) t ≠ 0 := rat_ne γ hγ _ fun t => hW (j t)
  have hr : ∀ t, r t ≠ 0 := fun t => by simpa [r] using hr0 t
  have e : (mirror.comp F).comp j = mirror.comp γ := rfl
  unfold R
  rw [e, inc_mul r g hr _ (fun t => ?_), inc_eq _ g hg, inc_conj _ hr0 r fun t => rfl]
  simp only [rat, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hg, r, ell_mirror γ hγ,
    ip_smul_right, Complex.conj_conj]
  exact congrArg _ (ip_J _ _)

/-- On a map of the torus the mirror negates the count. -/
theorem cnt_mirror (F : C(I × I, E)) (hF : ∀ p, F p ≠ 0) (hb : ∀ s, F (s, 0) = F (s, 1))
    (hl : ∀ t, F (0, t) = F (1, t)) : cnt (mirror.comp F) = -cnt F := by
  obtain ⟨W, hW⟩ := lift_ex (cP cI cI) F hF
  have hF' : ∀ x, (mirror.comp F) x ≠ 0 := fun x h => hF x (by
    have := congrArg mirror h
    simpa [mirror, Prod.ext_iff] using this)
  have hW' : Lift (mirror.comp F) (Jc.comp W) := fun x => ln_J (hW x)
  have ebt : F.comp jb = F.comp jt := ContinuousMap.ext fun s => hb s
  have elr : F.comp jl = F.comp jr := ContinuousMap.ext fun t => hl t
  have nbt : inc (nu (F.comp jb) fun t => hF (jb t)) = inc (nu (F.comp jt) fun t => hF (jt t)) :=
    by simp only [ebt]
  have nlr : inc (nu (F.comp jl) fun t => hF (jl t)) = inc (nu (F.comp jr) fun t => hF (jr t)) :=
    by simp only [elr]
  have e : Ds (mirror.comp F) (Jc.comp W) = conj (Ds F W) := by
    simp only [Ds, R_mirror F hF W hW, nbt, nlr, map_add, map_sub]
    ring
  refine cnt_eq _ hF' _ hW' (-cnt F) ?_
  rw [e, ← cnt_spec F hF W hW]
  simp only [map_mul, map_intCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end MirrorLaw

/-- A count exists: `Ray.cnt` of `Count.lean` (`cnt_laws`), with the mirror law on maps
of the torus proved for it. -/
theorem countEx : CountEx :=
  ⟨Ray.cnt, cnt_laws.1, cnt_laws.2.1, cnt_laws.2.2.1, cnt_laws.2.2.2.1, MirrorLaw.cnt_mirror,
    cnt_laws.2.2.2.2⟩

/-- The chosen count `theCount` is a count. -/
theorem isCount_theCount : IsCount theCount := by
  unfold theCount
  rw [dif_pos countEx]
  exact countEx.choose_spec

/-- The zero function is not a count: it fails `std`. -/
theorem not_isCount_zero : ¬ IsCount fun _ => 0 := fun h => by simpa using h.std

variable {c : C(I × I, E) → ℤ}

/-- A homotopy of two closed curves keeping them disjoint preserves the passages. -/
theorem pass_homotopy_closed (hc : IsCount c) (A B : C(I × I, E))
    (hne : ∀ t u v, A (t, u) ≠ B (t, v)) (hA : ∀ t, A (t, 0) = A (t, 1))
    (hB : ∀ t, B (t, 0) = B (t, 1)) :
    pass c (A.comp ⟨fun u => (0, u), by fun_prop⟩) (B.comp ⟨fun v => (0, v), by fun_prop⟩) =
      pass c (A.comp ⟨fun u => (1, u), by fun_prop⟩) (B.comp ⟨fun v => (1, v), by fun_prop⟩) :=
  Laws.pass_homotopy hc A B hne (.inr hA) (.inr hB)

/-- Mirror: `lk(σα, σβ) = -lk(α, β)` for the mirror `σ (x, y, z) = (-x, y, z)`. -/
theorem lk_mirror (α β : C(I, E)) (hα : α 0 = α 1) (hβ : β 0 = β 1)
    (hne : ∀ u v, α u ≠ β v) : lk (mirror.comp α) (mirror.comp β) = -lk α β := by
  have e : (mirror.comp α).comp ContinuousMap.fst - (mirror.comp β).comp ContinuousMap.snd =
      mirror.comp (α.comp ContinuousMap.fst - β.comp ContinuousMap.snd) := by
    ext p <;> simp [mirror]
    ring
  unfold lk pass
  rw [e]
  exact isCount_theCount.reflect _ (fun p => sub_ne_zero.2 (hne _ _))
    (fun s => by simp [hβ]) (fun t => by simp [hα])

/-- A homotopy of closed curves keeping them disjoint (a link homotopy) preserves `lk`. -/
theorem lk_homotopy (A B : C(I × I, E)) (hne : ∀ t u v, A (t, u) ≠ B (t, v))
    (hA : ∀ t, A (t, 0) = A (t, 1)) (hB : ∀ t, B (t, 0) = B (t, 1)) :
    lk (A.comp ⟨fun u => (0, u), by fun_prop⟩) (B.comp ⟨fun v => (0, v), by fun_prop⟩) =
      lk (A.comp ⟨fun u => (1, u), by fun_prop⟩) (B.comp ⟨fun v => (1, v), by fun_prop⟩) :=
  pass_homotopy_closed isCount_theCount A B hne hA hB

/-- `coords` is injective: it permutes the coordinates. -/
theorem coords_injective : Function.Injective Linking.coords := by
  intro p q h
  simp only [Linking.coords, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  ext k
  fin_cases k
  · exact h.2.2
  · exact h.1
  · exact h.2.1

end Linking
