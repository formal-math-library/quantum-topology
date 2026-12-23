/-
Functions on the classes of maps of a closed surface to the circle, modulo two.
-/
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.HandleLoops
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.TwistCoordinates
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Functions on the classes of maps to the circle, modulo two

The twists about the curves of the handles of a closed surface act transitively on the classes of
maps to the circle modulo two, other than zero.  So any two functions on the classes of two surfaces
of one genus that have odd values agree modulo two after a diffeomorphism that preserves
orientations.

## Main results

* `Supplements.exists_modTwoAction_eq`: the action on the classes modulo two is transitive.
* `Supplements.exists_diffeomorph_even`: functions on the classes.
-/

open Set Function Bruschlinsky Surface StatementNotions Surface.StandardModel Surface.StandardCut
open FurtherTheory.HandleCycles (isHandleCurves_standard)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Coordinates

variable {n : ℕ} {P : (Fin (n + 1) → ZMod 2 × ZMod 2) → Prop}
  (h₁ : ∀ j x, P (update x j ((x j).1, (x j).2 + (x j).1)) → P x)
  (h₂ : ∀ j x, P (update x j ((x j).1 + (x j).2, (x j).2)) → P x)
include h₁ h₂

/-- Two twists move the coordinates of a handle to all values but zero. -/
private theorem of_update {x : Fin (n + 1) → ZMod 2 × ZMod 2} {j : Fin (n + 1)} (hx : x j ≠ 0)
    {q : ZMod 2 × ZMod 2} (hq : q ≠ 0) (h : P (update x j q)) : P x := by
  have key : ∀ p : ZMod 2 × ZMod 2, p ≠ 0 → p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by decide
  have h1 (p : ZMod 2 × ZMod 2) : P (update x j (p.1, p.2 + p.1)) → P (update x j p) := fun h =>
    h₁ j _ (by simpa using h)
  have h2 (p : ZMod 2 × ZMod 2) : P (update x j (p.1 + p.2, p.2)) → P (update x j p) := fun h =>
    h₂ j _ (by simpa using h)
  have h3 : P (update x j (1, 1)) → P (update x j (1, 0)) := h1 (1, 0)
  have h4 : P (update x j (1, 0)) → P (update x j (1, 1)) := h1 (1, 1)
  have h5 : P (update x j (1, 1)) → P (update x j (0, 1)) := h2 (0, 1)
  have h6 : P (update x j (0, 1)) → P (update x j (1, 1)) := h2 (1, 1)
  have h7 : P (update x j (x j)) := by
    obtain e | e | e := key _ hx <;> obtain rfl | rfl | rfl := key _ hq <;> rw [e] <;> tauto
  rwa [update_eq_self] at h7

/-- The twists about the curves of the handles move the coordinates to all values but zero. -/
private theorem of_ne_zero
    (h₃ : ∀ (j : Fin n) x, P (update (update x j.castSucc
      ((x j.castSucc).1, (x j.castSucc).2 + ((x j.castSucc).1 + (x j.succ).1))) j.succ
        ((x j.succ).1, (x j.succ).2 + ((x j.castSucc).1 + (x j.succ).1))) → P x)
    (h₀ : P (update 0 0 (1, 0))) {x : Fin (n + 1) → ZMod 2 × ZMod 2} (hx : x ≠ 0) : P x := by
  suffices h : ∀ k ≤ n, ∀ x : Fin (n + 1) → ZMod 2 × ZMod 2, x ≠ 0 →
      (∀ i : Fin (n + 1), k < (i : ℕ) → x i = 0) → P x from
    h n le_rfl x hx fun i hi => absurd i.is_lt (by omega)
  intro k
  induction k with
  | zero =>
    intro _ x hx h
    have h1 (i : Fin (n + 1)) (hi : i ≠ 0) : x i = 0 :=
      h i (Nat.pos_of_ne_zero fun h => hi (Fin.ext h))
    refine of_update h₁ h₂ (j := 0) (q := (1, 0)) (fun h0 => hx (funext fun i => ?_)) (by decide) ?_
    · rcases eq_or_ne i 0 with rfl | hi
      exacts [h0, h1 i hi]
    · have h2 : x = update (0 : Fin (n + 1) → ZMod 2 × ZMod 2) 0 (x 0) := eq_update_iff.2 ⟨rfl, h1⟩
      rwa [h2, update_idem]
  | succ k ih =>
    intro hk x hx h
    let j : Fin n := ⟨k, by omega⟩
    have hj : j.castSucc ≠ j.succ := Fin.castSucc_lt_succ.ne
    have h0 (i : Fin (n + 1)) (hi : k < (i : ℕ)) (hi' : i ≠ j.succ) : x i = 0 :=
      h i (lt_of_le_of_ne hi fun h => hi' (Fin.ext h.symm))
    have hboth (x : Fin (n + 1) → ZMod 2 × ZMod 2) (hx : x j.castSucc ≠ 0) (hx' : x j.succ ≠ 0)
        (h0 : ∀ i : Fin (n + 1), k < (i : ℕ) → i ≠ j.succ → x i = 0) : P x := by
      refine of_update h₁ h₂ hx (q := (1, 0)) (by decide) (of_update h₁ h₂ (j := j.succ)
        (q := (0, 1)) (by rwa [update_of_ne hj.symm]) (by decide) (h₃ j _ ?_))
      refine ih (by omega) _ (fun h => ?_) fun i hi => ?_
      · have h1 := congrFun h j.castSucc
        simp [hj] at h1
      · rcases eq_or_ne i j.succ with rfl | hi'
        · have h1 : (1 : ZMod 2) + 1 = 0 := by decide
          simp [hj, h1]
        · have hi'' : i ≠ j.castSucc := fun h => hi.ne (congrArg Fin.val h).symm
          simp [hi', hi'', h0 i hi hi']
    by_cases h1 : x j.succ = 0
    · refine ih (by omega) x hx fun i hi => ?_
      rcases eq_or_ne i j.succ with rfl | hi'
      exacts [h1, h0 i hi hi']
    · by_cases h2 : x j.castSucc = 0
      · refine of_update h₁ h₂ h1 (q := (1, 0)) (by decide)
          (h₃ j _ (hboth _ ?_ ?_ fun i hi hi' => ?_))
        · simp [hj, h2]
        · simp [hj, h2]
        · have hi'' : i ≠ j.castSucc := fun h => hi.ne (congrArg Fin.val h).symm
          simp [hi', hi'', h0 i hi hi']
      · exact hboth x h2 h1 h0

end Coordinates

/-- **The mapping classes act transitively** on the classes of maps of a standard surface to the
circle modulo two, other than zero. -/
theorem exists_modTwoAction_eq {n : ℕ} {v w : ModN (H1 (standard (n + 1))) 2} (hv : v ≠ 0)
    (hw : w ≠ 0) : ∃ m : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1))),
      modTwoAction _ m v = w := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have ha (j : Fin (n + 1)) := exists_isDehnTwist_of_isSmoothLoop hE (standardOrientation (n + 1))
    (isSmoothLoop_across j (s := 1) (by norm_num))
  have hb (j : Fin (n + 1)) := exists_isDehnTwist_of_isSmoothLoop hE (standardOrientation (n + 1))
    (isSmoothLoop_rim j)
  have hc (j : Fin n) := exists_isDehnTwist_of_isSmoothLoop hE (standardOrientation (n + 1))
    (isSmoothLoop_gap (k := j.succ) (by simp))
  obtain ⟨ν, h1, h2, h3⟩ := exists_handleCoordinates (isHandleCurves_standard n) ha hb
  have h0 : ν 0 = 0 := funext fun i => by
    obtain ⟨s, hs⟩ := ha i.rev
    obtain ⟨t, ht⟩ := hb i.rev
    have h4 := congrFun (h1 _ s (.inl hs) 0) i
    have h5 := congrFun (h2 _ t ht 0) i
    have h6 (m : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1)))) :
        modTwoAction _ m 0 = 0 := by
      obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective m⁻¹
      rw [← inv_inv m, ← hf, modTwoAction_inv, map_zero]
    rw [h6, Fin.rev_rev, update_self] at h4 h5
    have h7 := congrArg Prod.snd h4
    have h8 := congrArg Prod.fst h5
    exact Prod.ext (by simpa using h7.symm) (by simpa using h8.symm)
  have key {v : ModN (H1 (standard (n + 1))) 2} (hv : v ≠ 0) :
      ∃ m : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1))),
        modTwoAction _ m v = ν.symm (update 0 0 (1, 0)) := by
    have h4 {x y} {s : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1)))}
        (h : ν (modTwoAction _ s⁻¹ (ν.symm x)) = y)
        (hy : ∃ m : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1))),
          modTwoAction _ m (ν.symm y) = ν.symm (update 0 0 (1, 0))) :
        ∃ m : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1))),
          modTwoAction _ m (ν.symm x) = ν.symm (update 0 0 (1, 0)) := by
      obtain ⟨m, hm⟩ := hy
      exact ⟨m * s⁻¹, by rw [map_mul, Equiv.Perm.mul_apply, ← hm, ← h, ν.symm_apply_apply]⟩
    have h5 := of_ne_zero (P := fun x =>
      ∃ m : Mod (standardOrientation (n + 1)) (∅ : Set (standard (n + 1))),
        modTwoAction _ m (ν.symm x) = ν.symm (update 0 0 (1, 0)))
      (fun j x => ?_) (fun j x => ?_) (fun j x => ?_) ⟨1, by rw [map_one]; rfl⟩
      (x := ν v) fun h => hv (ν.injective (h.trans h0.symm))
    · simpa using h5
    · obtain ⟨s, hs⟩ := ha j.rev
      exact h4 ((h1 _ s (.inl hs) _).trans (by simp))
    · obtain ⟨s, hs⟩ := hb j.rev
      exact h4 ((h2 _ s hs _).trans (by simp))
    · obtain ⟨s, hs⟩ := hc j.rev
      exact h4 ((h3 _ s hs _).trans (by simp))
  obtain ⟨m, hm⟩ := key hv
  obtain ⟨m', hm'⟩ := key hw
  exact ⟨m'⁻¹ * m, by rw [map_mul, Equiv.Perm.mul_apply, hm, map_inv, Equiv.Perm.inv_eq_iff_eq,
    hm']⟩

/-- A function with an odd value is the product with a class modulo two other than zero, for the cup
form. -/
private theorem exists_eq_form {T : Type} [TopologicalSpace T]
    {B : LinearMap.BilinForm (ZMod 2) (ModN (H1 T) 2)}
    (hB : ∀ a, (∀ b, B a b = 0) → a = 0) [FiniteDimensional (ZMod 2) (ModN (H1 T) 2)]
    {a : H1 T →+ ℤ} (ha : ∃ c, Odd (a c)) :
    ∃ v ≠ 0, ∀ c, (a c : ZMod 2) = B v (ModN.mkQ 2 c) := by
  let f : ModN (H1 T) 2 →ₗ[ZMod 2] ZMod 2 :=
    ModN.liftEquiv'.symm ⟨(Int.castAddHom (ZMod 2)).comp a, fun c => by
      rw [nsmul_eq_mul]
      simp [CharTwo.two_eq_zero]⟩
  have h1 : Surjective B := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ZMod 2)).symm).1 ((injective_iff_map_eq_zero B).2 fun a h =>
      hB a fun b => by rw [h, LinearMap.zero_apply])
  obtain ⟨v, hv⟩ := h1 f
  have h2 (c) : (a c : ZMod 2) = B v (ModN.mkQ 2 c) := by rw [hv]; rfl
  refine ⟨v, fun h0 => ?_, h2⟩
  obtain ⟨c, hc⟩ := ha
  have h3 := h2 c
  rw [h0, map_zero, LinearMap.zero_apply, ZMod.intCast_eq_zero_iff_even] at h3
  exact (Int.not_even_iff_odd.2 hc) h3

/-- Functions on the classes of maps of a standard surface to the circle. -/
private theorem exists_diffeomorph_standard {g : ℕ} {a' a : H1 (standard g) →+ ℤ}
    (ha' : ∃ c, Odd (a' c)) (ha : ∃ c, Odd (a c)) :
    ∃ Φ : standard g ≃ₘ⟮𝓡 2, 𝓡 2⟯ standard g,
      (standardOrientation g).Preserves (standardOrientation g) Φ ∧
        ∀ c, Even (a' (pullback (Φ.toHomeomorph : C(standard g, standard g)) c) + a c) := by
  obtain ⟨B, -, hB, _, h1, h2⟩ :=
    (isOfType_of_homeomorph_standard (Homeomorph.refl (standard g))).exists_parityForm
  obtain ⟨v', hv', h3⟩ := exists_eq_form hB ha'
  obtain ⟨v, hv, h4⟩ := exists_eq_form hB ha
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hv <| by
    have := Module.finrank_zero_iff.1 (h1.trans (by rw [h]))
    exact Subsingleton.elim _ _
  obtain ⟨m, hm⟩ := exists_modTwoAction_eq hv hv'
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective m⁻¹
  rw [← inv_inv m, ← hf, modTwoAction_inv] at hm
  obtain ⟨⟨⟨h5, h6, h7⟩, -⟩, -⟩ := f.2
  refine ⟨⟨(f : standard (n + 1) ≃ₜ standard (n + 1)).toEquiv, h5, h6⟩, h7, fun c => ?_⟩
  have h8 := h2 f v (ModN.mkQ 2 c)
  rw [hm, pullbackModTwo_mkQ, ← h3, ← h4] at h8
  refine ZMod.intCast_eq_zero_iff_even.1 ?_
  rw [Int.cast_add, ← h8]
  exact CharTwo.add_self_eq_zero _

/-- **Functions on the classes of maps to the circle, modulo two.**  Let two functions on the
classes of maps of two closed surfaces of one genus to the circle have odd values.  A diffeomorphism
that preserves orientations carries one to the other, modulo two. -/
theorem exists_diffeomorph_even {S S' : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] {g : ℕ}
    (o' : Manifold.Orientation (𝓡 2) S') (o : Manifold.Orientation (𝓡 2) S)
    (hS' : IsOfType S' g 0 0) (hS : IsOfType S g 0 0) {a' : H1 S' →+ ℤ} {a : H1 S →+ ℤ}
    (ha' : ∃ c, Odd (a' c)) (ha : ∃ c, Odd (a c)) :
    ∃ Φ : S' ≃ₘ⟮𝓡 2, 𝓡 2⟯ S, o'.Preserves o Φ ∧
      ∀ c, Even (a' (pullback (Φ.toHomeomorph : C(S', S)) c) + a c) := by
  have hT : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨H, hH⟩ := exists_diffeomorph_of_isOfType (standardOrientation g) o hT hS
  obtain ⟨H', hH'⟩ := exists_diffeomorph_of_isOfType o' (standardOrientation g) hS' hT
  obtain ⟨φ, hφ, h1⟩ := exists_diffeomorph_standard
    (a' := a'.comp (pullback (H'.toHomeomorph : C(S', standard g))).toAddMonoidHom)
    (a := a.comp (pullbackEquiv H.toHomeomorph).symm.toLinearMap.toAddMonoidHom)
    (by
      obtain ⟨c, hc⟩ := ha'
      obtain ⟨c, rfl⟩ := (pullbackEquiv H'.toHomeomorph).surjective c
      exact ⟨c, hc⟩)
    (by
      obtain ⟨c, hc⟩ := ha
      exact ⟨pullbackEquiv H.toHomeomorph c,
        (congrArg (fun c => Odd (a c)) ((pullbackEquiv H.toHomeomorph).symm_apply_apply c)).mpr hc⟩)
  refine ⟨(H'.trans φ).trans H, (hH'.diffeomorph_trans hφ).diffeomorph_trans hH, fun c => ?_⟩
  have h2 : pullback (((H'.trans φ).trans H).toHomeomorph : C(S', S)) c =
      pullback (H'.toHomeomorph : C(S', standard g))
        (pullback (φ.toHomeomorph : C(standard g, standard g))
          (pullback (H.toHomeomorph : C(standard g, S)) c)) := by
    rw [← pullback_comp, ← pullback_comp]
    rfl
  rw [h2]
  exact (congrArg (fun c' => Even (_ + a c'))
    ((pullbackEquiv H.toHomeomorph).symm_apply_apply c)).mp (h1 (pullbackEquiv H.toHomeomorph c))

end Supplements
