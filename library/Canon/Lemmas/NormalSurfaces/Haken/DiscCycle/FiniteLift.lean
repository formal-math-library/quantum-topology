/-
Finite classes in the lift of a connected surface.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Spherical
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite classes in the lift of a connected surface

A finite connected exact flag surface has Euler characteristic two: the closed cochains mod 2 are
the changes of functions of the points, and the boundaries of sides have even sum over the
polygons.  A finite class in the exact lift of a connected surface covers it with as many sheets
as translations keep the class, so the Euler characteristic times that number is two.  When no
translation is an involution the number is one and the surface is a sphere.

## Main results

* `NormalSurfaces.Haken.IsExactSurface.eulerChar_eq_two`: finite connected exact surfaces.
* `NormalSurfaces.FlagMove.isSpherical_of_finite_liftClass`: a finite lifted class gives a sphere.
-/

open Equiv StateCircles FlagSurface

namespace NormalSurfaces.Haken

variable {Φ : Type} {r₀ r₁ r₂ : Perm Φ}

open scoped Classical in
/-- **A function with even sum round every polygon changes along the sides as a function that is
one at the two flags of a corner.** -/
private theorem exists_cornerChange [Fintype Φ] (h : IsFlagSurface r₀ r₁ r₂) (a : Φ → ZMod 2)
    (hcyc : ∀ q : Quotient (circleSetoid r₀ r₁),
      ∑ p with (⟦p⟧ : Quotient (circleSetoid r₀ r₁)) = q, a p = 0) :
    ∃ F : Φ → ZMod 2, (∀ p, F (r₁ p) = F p) ∧ ∀ p, F p + F (r₀ p) = a p + a (r₀ p) := by
  let sF := circleSetoid r₀ r₁
  let D : (Φ → ZMod 2) →ₗ[ZMod 2] (Φ → ZMod 2) :=
    { toFun := fun G p => G p + G (r₁ p) + (G (r₀ p) + G (r₁ (r₀ p)))
      map_add' := fun G G' => funext fun p => by simp only [Pi.add_apply]; ring
      map_smul' := fun a G => funext fun p => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  -- a functional that vanishes on the changes is constant round the polygons
  have hmem : (fun p => a p + a (r₀ p)) ∈ LinearMap.range D := by
    by_contra hne
    obtain ⟨f, hf, hfD⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
    let m : Φ → ZMod 2 := fun p => f (Pi.single p 1)
    have hfm : ∀ G, f G = ∑ p, G p * m p := fun G => by
      conv_lhs => rw [pi_eq_sum_univ' G]
      simp [m]
    have hreflect : ∀ (r : Perm Φ) (a b : Φ → ZMod 2), (∀ p, r (r p) = p) →
        ∑ p, a (r p) * b p = ∑ p, a p * b (r p) := fun r a b hr => by
      rw [← Equiv.sum_comp r]
      simp only [hr]
    let u : Φ → ZMod 2 := fun p => m p + m (r₀ p)
    have hadj : ∀ G, f (D G) = ∑ p, G p * (u p + u (r₁ p)) := fun G => by
      simp only [hfm, D, LinearMap.coe_mk, AddHom.coe_mk, u, mul_add, add_mul,
        Finset.sum_add_distrib]
      rw [hreflect r₁ G m h.invol₁, hreflect r₀ G m h.invol₀,
        hreflect r₀ (fun p => G (r₁ p)) m h.invol₀, hreflect r₁ G (fun p => m (r₀ p)) h.invol₁]
      ring
    have hu₁ : ∀ p, u (r₁ p) = u p := fun p => by
      have hD : f (D (Pi.single p 1)) = 0 := (Submodule.eq_bot_iff _).1 hfD _
        (Submodule.mem_map.2 ⟨_, LinearMap.mem_range_self D _, rfl⟩)
      rw [hadj, Finset.sum_eq_single p (fun q _ hq => by simp [hq]) (by simp),
        Pi.single_eq_same, one_mul] at hD
      exact (CharTwo.add_eq_zero.1 hD).symm
    have hu₀ : ∀ p, u (r₀ p) = u p := fun p => by simp only [u, h.invol₀]; ring
    refine hf ?_
    rw [hfm]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [hreflect r₀ (a) m h.invol₀, ← Finset.sum_add_distrib,
      ← Finset.sum_fiberwise Finset.univ fun p => (⟦p⟧ : Quotient sF)]
    refine Finset.sum_eq_zero fun q _ => ?_
    induction q using Quotient.ind with
    | _ p₀ =>
      rw [Finset.sum_congr rfl fun p hp => show _ = a p * u p₀ by
        rw [← mul_add, show u p₀ = u p from circleSetoid_le (r := Setoid.ker u)
          (fun x => (hu₀ x).symm) (fun x => (hu₁ x).symm)
          (Setoid.symm' sF (Quotient.exact (Finset.mem_filter.1 hp).2))],
        ← Finset.sum_mul, hcyc, zero_mul]
  obtain ⟨G, hG⟩ := hmem
  exact ⟨fun p => G p + G (r₁ p), fun p => by simp only [h.invol₁, add_comm], congrFun hG⟩

/-- The smaller number of the two flags at one end of a side differs from that at the other end,
for an injective numbering. -/
private theorem min_apply_ne (h : IsFlagSurface r₀ r₁ r₂) {f : Φ → ℕ}
    (hf : ∀ {a b : Φ}, f a = f b → a = b) (p : Φ) :
    min (f (r₀ p)) (f (r₂ (r₀ p))) ≠ min (f p) (f (r₂ p)) := fun hp => by
  rcases min_choice (f (r₀ p)) (f (r₂ (r₀ p))) with h₁ | h₁ <;>
    rcases min_choice (f p) (f (r₂ p)) with h₂ | h₂ <;> rw [h₁, h₂] at hp
  · exact h.ne₀ p (hf hp)
  · exact h.ne₀₂ p (hf hp)
  · exact h.ne₀₂ p ((h.invol₂ (r₀ p)).symm.trans (congrArg r₂ (hf hp)))
  · exact h.ne₀ p (r₂.injective (hf hp))

/-- **A finite connected exact flag surface has Euler characteristic two.** -/
theorem IsExactSurface.eulerChar_eq_two [Finite Φ] (hex : IsExactSurface r₀ r₁ r₂)
    (h : IsFlagSurface r₀ r₁ r₂) (hc : IsConnected r₀ r₁ r₂) (φ₀ : Φ) :
    eulerChar r₀ r₁ r₂ = 2 := by
  classical
  refine le_antisymm (h.eulerChar_le_two hc) ?_
  cases nonempty_fintype Φ
  let sV := circleSetoid r₁ r₂
  let sE := circleSetoid r₀ r₂
  let sF := circleSetoid r₀ r₁
  have : Fintype (Quotient sV) := Fintype.ofFinite _
  have : Fintype (Quotient sE) := Fintype.ofFinite _
  have : Fintype (Quotient sF) := Fintype.ofFinite _
  -- one end of each side, seen from both polygons
  let e := Finite.equivFin Φ
  let key : Φ → ℕ := fun p => min (e p).1 (e (r₂ p)).1
  have hkey₂ : ∀ p, key (r₂ p) = key p := fun p => by simp [key, h.invol₂, min_comm]
  have hinj : ∀ {a b : Φ}, (e a).1 = (e b).1 → a = b := fun hab => e.injective (Fin.ext hab)
  have hkey₀ : ∀ p, key (r₀ p) ≠ key p := min_apply_ne h hinj
  let half : (Φ → ZMod 2) → Φ → ZMod 2 := fun z p => if key p < key (r₀ p) then z p else 0
  have hhalf₂ : ∀ z : Φ → ZMod 2, (∀ p, z (r₂ p) = z p) → ∀ p, half z (r₂ p) = half z p :=
    fun z hz p => by simp only [half, hkey₂, hz, h.comm]
  let ι : (Quotient sE → ZMod 2) →ₗ[ZMod 2] (Φ → ZMod 2) :=
    LinearMap.funLeft (ZMod 2) (ZMod 2) fun p => ⟦p⟧
  let δ₀ : (Quotient sV → ZMod 2) →ₗ[ZMod 2] (Φ → ZMod 2) :=
    { toFun := fun g p => g ⟦p⟧ + g ⟦r₀ p⟧
      map_add' := fun g g' => funext fun p => add_add_add_comm _ _ _ _
      map_smul' := fun a g => funext fun p => (mul_add a _ _).symm }
  let δ₁ : (Quotient sE → ZMod 2) →ₗ[ZMod 2] (Quotient sF → ZMod 2) :=
    { toFun := fun z q => ∑ p with (⟦p⟧ : Quotient sF) = q, half (ι z) p
      map_add' := fun z z' => funext fun q => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by simp only [half, map_add]; split <;> simp
      map_smul' := fun a z => funext fun q => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by simp only [half, map_smul]; split <;> simp }
  let tot : (Quotient sF → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Fintype.linearCombination (ZMod 2) fun _ => 1
  have hι : Function.Injective ι := fun z z' e => funext fun q => by
    induction q using Quotient.ind with
    | _ p => exact congrFun e p
  have hι₂ : ∀ z p, ι z (r₂ p) = ι z p := fun z p =>
    congrArg z (Quotient.sound (circleSetoid_right r₀ r₂ p)).symm
  have hι₀ : ∀ z p, ι z (r₀ p) = ι z p := fun z p =>
    congrArg z (Quotient.sound (circleSetoid_left r₀ r₂ p)).symm
  -- a closed cochain is the change of a corner function
  have hle : (LinearMap.ker δ₁).map ι ≤ LinearMap.range δ₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have hcyc : ∀ q : Quotient sF, ∑ p with (⟦p⟧ : Quotient sF) = q, half (ι z) p = 0 :=
      fun q => congrFun (LinearMap.mem_ker.1 hz) q
    obtain ⟨F, hF₁, hFa⟩ := exists_cornerChange h _ hcyc
    have hF : ∀ p, F p + F (r₀ p) = ι z p := fun p => by
      rw [hFa]
      simp only [half, h.invol₀, hι₀]
      rcases lt_or_gt_of_ne (hkey₀ p) with hlt | hlt <;> simp [hlt, hlt.not_gt]
    obtain ⟨P, hP₁, hP₂, hP⟩ := hex (Multiplicative (ZMod 2)) (fun p => .ofAdd (F p))
      (fun p => congrArg Multiplicative.ofAdd (hF₁ p)) fun p => congrArg Multiplicative.ofAdd <| by
        show -F (r₂ p) + F (r₀ (r₂ p)) = -F p + F (r₀ p)
        rw [CharTwo.neg_eq, CharTwo.neg_eq, hF, hF, hι₂]
    refine ⟨Quotient.lift (fun p => (P p).toAdd) fun a b e => circleSetoid_le
      (r := Setoid.ker fun p => (P p).toAdd) (fun x => congrArg Multiplicative.toAdd (hP₁ x).symm)
      (fun x => congrArg Multiplicative.toAdd (hP₂ x).symm) e, funext fun p => ?_⟩
    have hp := congrArg Multiplicative.toAdd (hP p)
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, CharTwo.neg_eq] at hp
    exact hp.trans (hF p)
  have htot : LinearMap.range δ₁ ≤ LinearMap.ker tot := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    simp only [tot, Fintype.linearCombination_apply, smul_eq_mul, mul_one]
    show ∑ q : Quotient sF, ∑ p with (⟦p⟧ : Quotient sF) = q, half (ι z) p = 0
    rw [Finset.sum_fiberwise Finset.univ]
    exact Finset.sum_involution (fun p _ => r₂ p)
      (fun p _ => by rw [hhalf₂ _ (hι₂ z), CharTwo.add_self_eq_zero])
      (fun p _ _ => h.ne₂ p) (fun p _ => Finset.mem_univ _) fun p _ => h.invol₂ p
  have h₁ := LinearMap.finrank_range_add_finrank_ker δ₁
  have h₀ := LinearMap.finrank_range_add_finrank_ker δ₀
  have h₂ := LinearMap.finrank_range_add_finrank_ker tot
  have hker : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker δ₀) := by
    have hmem : (fun _ => 1 : Quotient sV → ZMod 2) ∈ LinearMap.ker δ₀ :=
      LinearMap.mem_ker.2 (funext fun p => CharTwo.add_self_eq_zero _)
    have : Nontrivial (LinearMap.ker δ₀) :=
      ⟨⟨⟨_, hmem⟩, 0, fun e => one_ne_zero (congrFun (congrArg Subtype.val e) ⟦φ₀⟧)⟩⟩
    exact Module.finrank_pos
  have hrange : 1 ≤ Module.finrank (ZMod 2) (LinearMap.range tot) := by
    have hmem : (1 : ZMod 2) ∈ LinearMap.range tot :=
      ⟨Pi.single ⟦φ₀⟧ 1, by simp [tot, Fintype.linearCombination_apply]⟩
    have : Nontrivial (LinearMap.range tot) :=
      ⟨⟨⟨_, hmem⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩⟩
    exact Module.finrank_pos
  have hdim := Submodule.finrank_mono hle
  have hdim' := Submodule.finrank_mono htot
  rw [← ((LinearMap.ker δ₁).equivMapOfInjective ι hι).finrank_eq] at hdim
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h₀ h₁ h₂
  simp only [eulerChar, numCircles]
  dsimp only [sV, sE, sF] at *
  omega

end NormalSurfaces.Haken

namespace NormalSurfaces.FlagMove

variable {Φ Ψ G : Type} [Group G] {r₀ r₁ r₂ : Perm Φ} {s₀ s₁ s₂ : Perm Ψ} {shift U : Φ → G}

/-- The lift of a flag surface is one. -/
private theorem isFlagSurface_lift {s₀ s₁ s₂ : Perm Ψ} (h : IsFlagSurface r₀ r₁ r₂)
    (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹) (hshift : ∀ φ, shift (r₀ φ) = shift φ)
    (π : Ψ ≃ Φ × G) (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1)) : IsFlagSurface s₀ s₁ s₂ :=
  { invol₀ := fun x => π.injective (by simp [h₀, h.invol₀])
    invol₁ := fun x => π.injective (by simp [h₁, h.invol₁])
    invol₂ := fun x => π.injective (by
      simp [h₂, h.invol₂, hU, mul_assoc])
    ne₀ := fun x e => h.ne₀ (π x).1 (by simpa [h₀] using congrArg (fun y => (π y).1) e)
    ne₁ := fun x e => h.ne₁ (π x).1 (by simpa [h₁] using congrArg (fun y => (π y).1) e)
    ne₂ := fun x e => h.ne₂ (π x).1 (by simpa [h₂] using congrArg (fun y => (π y).1) e)
    comm := fun x => π.injective (by simp [h₀, h₂, h.comm, hshift])
    ne₀₂ := fun x e => h.ne₀₂ (π x).1 (by simpa [h₀, h₂] using congrArg (fun y => (π y).1) e) }

/-- An exact surface has exact components. -/
private theorem isExactSurface_component {s₀ s₁ s₂ : Perm Ψ}
    (hex : Haken.IsExactSurface s₀ s₁ s₂) (ψ₀ : Ψ) :
    Haken.IsExactSurface (componentPerm₀ s₀ s₁ s₂ ψ₀) (componentPerm₁ s₀ s₁ s₂ ψ₀)
      (componentPerm₂ s₀ s₁ s₂ ψ₀) := by
  classical
  set S := flagSetoid s₀ s₁ s₂ with hS
  let C := Component s₀ s₁ s₂ ψ₀
  set A₀ := componentPerm₀ s₀ s₁ s₂ ψ₀
  set A₁ := componentPerm₁ s₀ s₁ s₂ ψ₀
  set A₂ := componentPerm₂ s₀ s₁ s₂ ψ₀
  intro H _ F hF₁ hF₂
  let F' : Ψ → H := fun x => if hx : x ∈ C then F ⟨x, hx⟩ else 1
  have hin : ∀ x : C, F' x.1 = F x := fun x => dif_pos x.2
  have hout : ∀ x, x ∉ C → F' x = 1 := fun x hx => dif_neg hx
  have m : ∀ {r : Perm Ψ}, (∀ x, S x (r x)) → ∀ x, r x ∈ C ↔ x ∈ C := fun hr x =>
    apply_mem_class_iff hr ψ₀ x
  have m₀ := m (flagSetoid_apply₀ s₀ s₁ s₂)
  have m₁ := m (flagSetoid_apply₁ s₀ s₁ s₂)
  have m₂ := m (flagSetoid_apply₂ s₀ s₁ s₂)
  obtain ⟨P, hP₁, hP₂, hP⟩ := hex H F' (fun x => by
      by_cases hx : x ∈ C
      · exact (hin (A₁ ⟨x, hx⟩)).trans ((hF₁ _).trans (hin ⟨x, hx⟩).symm)
      · rw [hout x hx, hout _ (mt (m₁ x).1 hx)]) (fun x => by
      by_cases hx : x ∈ C
      · have e := hF₂ ⟨x, hx⟩
        rw [← hin (A₂ ⟨x, hx⟩), ← hin (A₀ (A₂ ⟨x, hx⟩)), ← hin ⟨x, hx⟩,
          ← hin (A₀ ⟨x, hx⟩)] at e
        exact e
      · rw [hout x hx, hout _ (mt (m₂ x).1 hx), hout _ (mt (m₀ x).1 hx),
          hout _ (mt (m₀ _).1 (mt (m₂ x).1 hx))])
  refine ⟨fun x => P x.1, fun x => hP₁ x.1, fun x => hP₂ x.1, fun x => ?_⟩
  rw [← hin x, ← hin (A₀ x)]
  exact hP x.1

/-- Without involutions a set of at most two elements that has one and every square of its
elements has one element only. -/
private theorem card_eq_one_of_dvd_two {K : Set G} (hG : ∀ a : G, a * a = 1 → a = 1)
    (hK₁ : (1 : G) ∈ K) (hsq : ∀ c ∈ K, c * c ∈ K) (hdvd : Nat.card K ∣ 2) : Nat.card K = 1 := by
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with e | e
  · exact e
  · exfalso
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, huniv⟩ := Nat.card_eq_two_iff.1 e
    obtain ⟨c, hc, hc1⟩ : ∃ c ∈ K, c ≠ (1 : G) := by
      by_cases ha1 : a = 1
      · exact ⟨b, hb, fun hb1 => hab (Subtype.ext (ha1.trans hb1.symm))⟩
      · exact ⟨a, ha, ha1⟩
    have hcc : c * c ∈ K := hsq c hc
    have hmem : ∀ k : K, k = ⟨a, ha⟩ ∨ k = ⟨b, hb⟩ := fun k => by
      simpa using huniv.symm.subset (Set.mem_univ k)
    rcases hmem ⟨c * c, hcc⟩ with e₁ | e₁ <;> rcases hmem ⟨c, hc⟩ with e₂ | e₂ <;>
      rcases hmem ⟨1, hK₁⟩ with e₃ | e₃ <;>
      simp only [Subtype.mk.injEq] at e₁ e₂ e₃ <;>
      first
        | exact hc1 (e₂.trans e₃.symm)
        | exact hc1 (hG c (e₁.trans e₃.symm))
        | exact hc1 (mul_eq_left.1 (e₁.trans e₂.symm))

/-- A left translation of a lift maps classes to classes. -/
private theorem translate_rel (π : Ψ ≃ Φ × G)
    (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1)) (a : G) {x y : Ψ}
    (hxy : flagSetoid s₀ s₁ s₂ x y) :
    flagSetoid s₀ s₁ s₂ (π.symm ((π x).1, a * (π x).2)) (π.symm ((π y).1, a * (π y).2)) := by
  let T : Ψ → Ψ := fun x => π.symm ((π x).1, a * (π x).2)
  have hle : flagSetoid s₀ s₁ s₂ ≤ (flagSetoid s₀ s₁ s₂).comap T := by
    refine flagSetoid_le (fun x => ?_) (fun x => ?_) fun x => ?_ <;> rw [Setoid.comap_rel]
    · rw [show T (s₀ x) = s₀ (T x) from π.injective (by simp [T, h₀])]
      exact flagSetoid_apply₀ _ _ _ _
    · rw [show T (s₁ x) = s₁ (T x) from π.injective (by simp [T, h₁])]
      exact flagSetoid_apply₁ _ _ _ _
    · rw [show T (s₂ x) = s₂ (T x) from π.injective (by simp [T, h₂, mul_assoc])]
      exact flagSetoid_apply₂ _ _ _ _
  exact hle hxy

/-- Every flag of a connected surface lies below every class of a lift. -/
private theorem exists_flag_over (h : IsFlagSurface r₀ r₁ r₂) (hconn : IsConnected r₀ r₁ r₂)
    (π : Ψ ≃ Φ × G) (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1)) (ψ₀ : Ψ) (φ : Φ) :
    ∃ x, flagSetoid s₀ s₁ s₂ ψ₀ x ∧ (π x).1 = φ := by
  let R : Setoid Φ := Setoid.ker fun a : Φ => ∃ x, flagSetoid s₀ s₁ s₂ ψ₀ x ∧ (π x).1 = a
  have hstep : ∀ (r : Perm Φ) (s : Perm Ψ), (∀ a, r (r a) = a) →
      (∀ x, (π (s x)).1 = r (π x).1) → (∀ x, flagSetoid s₀ s₁ s₂ x (s x)) →
      ∀ a, R a (r a) := by
    refine fun r s hr hrs hs a => propext ⟨?_, ?_⟩ <;> rintro ⟨x, hx, e⟩ <;>
      refine ⟨s x, Setoid.trans' _ hx (hs x), ?_⟩
    · rw [hrs, e]
    · rw [hrs, e, hr]
  have hle : flagSetoid r₀ r₁ r₂ ≤ R := flagSetoid_le
    (hstep r₀ s₀ h.invol₀ (fun x => by rw [h₀]) (flagSetoid_apply₀ s₀ s₁ s₂))
    (hstep r₁ s₁ h.invol₁ (fun x => by rw [h₁]) (flagSetoid_apply₁ s₀ s₁ s₂))
    (hstep r₂ s₂ h.invol₂ (fun x => by rw [h₂]) (flagSetoid_apply₂ s₀ s₁ s₂))
  exact (hle (hconn (π ψ₀).1 φ)).mp ⟨ψ₀, Setoid.refl' _ _, rfl⟩

/-- **A finite class in the exact lift of a connected surface gives a sphere**, when no
translation is an involution. -/
theorem isSpherical_of_finite_liftClass [Finite Φ] (h : IsFlagSurface r₀ r₁ r₂)
    (hconn : IsConnected r₀ r₁ r₂) (hU : ∀ φ, shift φ = U φ * (U (r₂ φ))⁻¹)
    (hUτ : ∀ φ, U (r₁ φ) = U φ) (hshift : ∀ φ, shift (r₀ φ) = shift φ)
    (hG : ∀ a : G, a * a = 1 → a = 1) (π : Ψ ≃ Φ × G)
    (h₀ : ∀ ψ, π (s₀ ψ) = (r₀ (π ψ).1, (π ψ).2))
    (h₁ : ∀ ψ, π (s₁ ψ) = (r₁ (π ψ).1, (π ψ).2))
    (h₂ : ∀ ψ, π (s₂ ψ) = (r₂ (π ψ).1, (π ψ).2 * shift (π ψ).1))
    (hex : Haken.IsExactSurface s₀ s₁ s₂) {ψ₀ : Ψ}
    (hfin : {ψ | flagSetoid s₀ s₁ s₂ ψ₀ ψ}.Finite) : IsSpherical r₀ r₁ r₂ := by
  classical
  set S := flagSetoid s₀ s₁ s₂ with hS
  let C := Component s₀ s₁ s₂ ψ₀
  have : Finite C := hfin.to_subtype
  have hsurf : IsFlagSurface s₀ s₁ s₂ := isFlagSurface_lift h hU hshift π h₀ h₁ h₂
  set A₀ := componentPerm₀ s₀ s₁ s₂ ψ₀
  set A₁ := componentPerm₁ s₀ s₁ s₂ ψ₀
  set A₂ := componentPerm₂ s₀ s₁ s₂ ψ₀
  have hA : IsFlagSurface A₀ A₁ A₂ := isFlagSurface_component hsurf ψ₀
  have hAex : Haken.IsExactSurface A₀ A₁ A₂ := isExactSurface_component hex ψ₀
  have hAconn := isConnected_component s₀ s₁ s₂ ψ₀
  have hχ := hAex.eulerChar_eq_two hA hAconn ⟨ψ₀, Setoid.refl' _ ψ₀⟩
  -- translations keep the classes
  let T : G → Ψ → Ψ := fun a x => π.symm ((π x).1, a * (π x).2)
  have hT : ∀ a {x y}, S x y → S (T a x) (T a y) := translate_rel π h₀ h₁ h₂
  have hTT : ∀ a b x, T a (T b x) = T (a * b) x := fun a b x => by simp [T, mul_assoc]
  -- every flag below has equally many flags of the class above it
  let p : C → Φ := fun x => (π x.1).1
  let K : Set G := {a | S ψ₀ (T a ψ₀)}
  have hsurjp : ∀ φ, ∃ x : C, p x = φ := fun φ =>
    have ⟨y, hy, e⟩ := exists_flag_over h hconn π h₀ h₁ h₂ ψ₀ φ
    ⟨⟨y, hy⟩, e⟩
  have hmemK : ∀ {a x}, S ψ₀ x → (a ∈ K ↔ S ψ₀ (T a x)) := fun {a x} hx =>
    ⟨fun ha => Setoid.trans' S ha (hT a hx), fun ha => Setoid.trans' S ha
      (Setoid.symm' S (hT a hx))⟩
  have hfib : ∀ φ, Nat.card {x // p x = φ} = Nat.card K := fun φ => by
    obtain ⟨⟨x, hx⟩, hp⟩ := hsurjp φ
    have hp' : (π x).1 = φ := hp
    exact Nat.card_congr
      { toFun := fun y => ⟨(π y.1.1).2 * (π x).2⁻¹, (hmemK hx).2 (by
          rw [show T ((π y.1.1).2 * (π x).2⁻¹) x = y.1.1 from
            π.injective (Prod.ext (by simpa [T] using hp'.trans y.2.symm) (by simp [T]))]
          exact y.1.2)⟩
        invFun := fun a => ⟨⟨T a.1 x, (hmemK hx).1 a.2⟩, by simp [p, T, hp']⟩
        left_inv := fun y => Subtype.ext (Subtype.ext (π.injective
          (Prod.ext (by simpa [T] using hp'.trans y.2.symm) (by simp [T]))))
        right_inv := fun a => Subtype.ext (by simp [T]) }
  have hne : ∀ x y : C, p x = p y → (π x.1).2 = (π y.1).2 → x = y := fun x y e e' =>
    Subtype.ext (π.injective (Prod.ext e e'))
  have hV := numCircles_eq_mul p (A := A₁) (B := A₂) (a := r₁) (b := r₂)
    (fun x => congrArg Prod.fst (h₁ x.1)) (fun x => congrArg Prod.fst (h₂ x.1))
    (fun x y e ep => hne x y ep (mul_right_cancel (b := U (p y)) (by
      have hle : circleSetoid A₁ A₂ ≤ Setoid.ker fun x : C => (π x.1).2 * U (p x) :=
        circleSetoid_le (fun x => by
          show _ = (π (s₁ x.1)).2 * U (π (s₁ x.1)).1
          rw [h₁, hUτ]) fun x => by
          show _ = (π (s₂ x.1)).2 * U (π (s₂ x.1)).1
          rw [h₂, hU]
          simp [p, mul_assoc]
      calc _ = (π x.1).2 * U (p x) := by rw [ep]
        _ = _ := hle e))) hfib
  have hF := numCircles_eq_mul p (A := A₀) (B := A₁) (a := r₀) (b := r₁)
    (fun x => congrArg Prod.fst (h₀ x.1)) (fun x => congrArg Prod.fst (h₁ x.1))
    (fun x y e ep => hne x y ep ((circleSetoid_le (r := Setoid.ker fun x : C => (π x.1).2)
      (fun x => by show _ = (π (s₀ x.1)).2; rw [h₀])
      (fun x => by show _ = (π (s₁ x.1)).2; rw [h₁])) e)) hfib
  have hE := numCircles_eq_mul p (A := A₀) (B := A₂) (a := r₀) (b := r₂)
    (fun x => congrArg Prod.fst (h₀ x.1)) (fun x => congrArg Prod.fst (h₂ x.1))
    (fun x y e ep => by
      have f₀ : ∀ z : C, p (A₀ z) = r₀ (p z) := fun z => congrArg Prod.fst (h₀ z.1)
      have f₂ : ∀ z : C, p (A₂ z) = r₂ (p z) := fun z => congrArg Prod.fst (h₂ z.1)
      rcases (hA.circleSetoid₀₂_iff x y).1 e with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd (ep.trans (f₀ x)).symm (h.ne₀ _)
      · exact absurd (ep.trans (f₂ x)).symm (h.ne₂ _)
      · exact absurd ((congrArg r₀ (ep.trans ((f₀ _).trans (congrArg r₀ (f₂ x))))).trans
          (h.invol₀ _)) (h.ne₀₂ _)) hfib
  have hmul : (Nat.card K : ℤ) * eulerChar r₀ r₁ r₂ = 2 := by
    rw [← hχ, eulerChar, eulerChar, hV, hE, hF]
    push_cast
    ring
  -- the translations that keep the class are trivial
  have hK₁ : (1 : G) ∈ K := by
    show S ψ₀ (T 1 ψ₀)
    rw [show T 1 ψ₀ = ψ₀ from by simp [T]]
  have hone : Nat.card K = 1 := card_eq_one_of_dvd_two hG hK₁ (fun c hc => by
    show S ψ₀ (T (c * c) ψ₀)
    rw [← hTT]
    exact (hmemK hc).1 hc) (by
    have : (Nat.card K : ℤ) ∣ 2 := ⟨_, hmul.symm⟩
    exact_mod_cast this)
  rw [hone, Nat.cast_one, one_mul] at hmul
  have hcard : Nat.card (Quotient (flagSetoid r₀ r₁ r₂)) = 1 :=
    Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Quotient.inductionOn₂ a b
      fun a b => Quotient.sound (hconn a b)⟩, ⟨⟦(π ψ₀).1⟧⟩⟩
  unfold IsSpherical defect
  omega

end NormalSurfaces.FlagMove
