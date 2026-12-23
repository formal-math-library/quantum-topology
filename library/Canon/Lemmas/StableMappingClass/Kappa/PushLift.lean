/-
The central extension by the boundary twist, pulled back to the surface with boundary.
-/
import Canon.Lemmas.StableMappingClass.Johnson.RelatorExponent
import Canon.Lemmas.StableMappingClass.Kappa.Pushes
import Mathlib.Algebra.Group.MinimalAxioms

/-!
# Lifting point pushes to the surface with one boundary circle

Let `M` be the stabiliser of the surface word `R` and `T` the conjugation by `R`, and assume that
only powers of `T` act trivially on the closed surface group.  Then `(w, φ) ↦ conj w ∘ φ` from the
semidirect product of `F` by `M` to the automorphisms of the closed surface group has a lift to
`M` whose defect is the intersection form: `λ y * λ z = T ^ form (w_y) (φ_y w_z) * λ (y z)`.  The
lift takes the value `T ^ 2` at the loop `R`.

The one point to prove is that a pair of two discs over the identity gives the power of `T` by
minus its exponent; two nilpotent groups with integer coordinates detect this.

## Main results

* `StableMappingClass.Kappa.eq_neg_discIndex`: the power of `T` of a pair over the identity.
* `StableMappingClass.Kappa.exists_bundleLift`: the lift.
-/

open scoped commutatorElement
open Surface (surfaceRelator)
open Surface.Johnson (Homology wordStabilizer form expo genA genB)

noncomputable section

namespace StableMappingClass.Kappa

variable {g n : ℕ}

/-- Coordinates of a nilpotent group read off from the unipotent matrices of size five supported
on the path that the disc, then `a`, then `b` travel. -/
@[ext]
private structure DiscTest where
  /-- The exponent of the disc. -/
  e : ℤ
  /-- The exponent of `a`. -/
  x : ℤ
  /-- The exponent of `b`. -/
  y : ℤ
  /-- The product of the disc and `a`. -/
  p : ℤ
  /-- The product of `a` and `b`. -/
  r : ℤ
  /-- The product of the three. -/
  q : ℤ

namespace DiscTest

private instance : Mul DiscTest :=
  ⟨fun u v => ⟨u.e + v.e, u.x + v.x, u.y + v.y, u.p + v.p + u.e * v.x, u.r + v.r + u.x * v.y,
    u.q + v.q + u.e * v.r + u.p * v.y⟩⟩

private instance : One DiscTest := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

private instance : Inv DiscTest :=
  ⟨fun u => ⟨-u.e, -u.x, -u.y, -u.p + u.e * u.x, -u.r + u.x * u.y,
    -u.q + u.e * u.r + u.p * u.y - u.e * u.x * u.y⟩⟩

private theorem mul_eq (u v : DiscTest) : u * v = ⟨u.e + v.e, u.x + v.x, u.y + v.y,
    u.p + v.p + u.e * v.x, u.r + v.r + u.x * v.y, u.q + v.q + u.e * v.r + u.p * v.y⟩ := rfl

private theorem one_eq : (1 : DiscTest) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl

private theorem inv_eq (u : DiscTest) : u⁻¹ = ⟨-u.e, -u.x, -u.y, -u.p + u.e * u.x,
    -u.r + u.x * u.y, -u.q + u.e * u.r + u.p * u.y - u.e * u.x * u.y⟩ := rfl

private instance : Group DiscTest :=
  Group.ofLeftAxioms (fun u v w => by ext <;> simp only [mul_eq] <;> ring)
    (fun u => by ext <;> simp only [mul_eq, one_eq] <;> ring)
    (fun u => by ext <;> simp only [mul_eq, one_eq, inv_eq] <;> ring)

end DiscTest

/-- Coordinates of a nilpotent group read off from the unipotent matrices of size four supported
on the path that `a`, then `b`, then `a` again travel. -/
@[ext]
private structure WordTest where
  /-- The exponent of `a`. -/
  x : ℤ
  /-- The exponent of `b`. -/
  y : ℤ
  /-- The product of `a` and `b`. -/
  r : ℤ
  /-- The product of `a`, `b` and `a`. -/
  t : ℤ

namespace WordTest

private instance : Mul WordTest :=
  ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.r + v.r + u.x * v.y,
    u.t + v.t + u.x * (v.x * v.y - v.r) + u.r * v.x⟩⟩

private instance : One WordTest := ⟨⟨0, 0, 0, 0⟩⟩

private instance : Inv WordTest := ⟨fun u => ⟨-u.x, -u.y, -u.r + u.x * u.y, -u.t⟩⟩

private theorem mul_eq (u v : WordTest) : u * v = ⟨u.x + v.x, u.y + v.y,
    u.r + v.r + u.x * v.y, u.t + v.t + u.x * (v.x * v.y - v.r) + u.r * v.x⟩ := rfl

private theorem one_eq : (1 : WordTest) = ⟨0, 0, 0, 0⟩ := rfl

private theorem inv_eq (u : WordTest) :
    u⁻¹ = ⟨-u.x, -u.y, -u.r + u.x * u.y, -u.t⟩ := rfl

private instance : Group WordTest :=
  Group.ofLeftAxioms (fun u v w => by ext <;> simp only [mul_eq] <;> ring)
    (fun u => by ext <;> simp only [mul_eq, one_eq] <;> ring)
    (fun u => by ext <;> simp only [mul_eq, one_eq, inv_eq] <;> ring)

/-- Powers of the image of the word. -/
private theorem zpow_word (m : ℤ) : (⟨0, 0, 1, -1⟩ : WordTest) ^ m = ⟨0, 0, m, -m⟩ := by
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, one_eq]; ext <;> simp
  | succ m ih => rw [zpow_add_one, ih, mul_eq]; ext <;> simp; ring
  | pred m ih => rw [zpow_sub_one, ih, inv_eq, mul_eq]; ext <;> simp <;> ring

end WordTest

/-- The values of the first test on the generators: the last handle and the disc are seen. -/
private def discValue : Option (Fin (n + 1) ⊕ Fin (n + 1)) → DiscTest
  | none => ⟨1, 0, 0, 0, 0, 0⟩
  | some (.inl i) => if i = Fin.last n then ⟨0, 1, 0, 0, 0, 0⟩ else 1
  | some (.inr i) => if i = Fin.last n then ⟨0, 0, 1, 0, 0, 0⟩ else 1

/-- The values of the second test on the generators. -/
private def wordValue : Fin (n + 1) ⊕ Fin (n + 1) → WordTest
  | .inl i => if i = Fin.last n then ⟨1, 0, 0, 0⟩ else 1
  | .inr i => if i = Fin.last n then ⟨0, 1, 0, 0⟩ else 1

/-- The second test at the word. -/
private theorem wordTest_relator :
    FreeGroup.lift (wordValue (n := n)) (surfaceRelator (n + 1)) = ⟨0, 0, 1, -1⟩ := by
  rw [surfaceRelator_last, map_mul, map_list_prod, List.map_ofFn, List.prod_eq_one, one_mul]
  · simp [wordValue, commutatorElement_def, WordTest.mul_eq, WordTest.inv_eq]
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    simp [map_commutatorElement, wordValue, Fin.castSucc_ne_last]

/-- The relations between the two tests on the image of an element with the first disc forgotten,
on its image with the second forgotten, and on the element. -/
private theorem test_relation (y : DiscFree (n + 1)) :
    let d := FreeGroup.lift (discValue (n := n)) y
    let u := FreeGroup.lift (wordValue (n := n)) (merge y)
    let v := FreeGroup.lift (wordValue (n := n)) (forget y)
    d.e = (discExp y).toAdd ∧ d.x = v.x ∧ d.y = v.y ∧ d.r = v.r ∧ u.x = v.x ∧ u.y = v.y ∧
      u.r = v.r - d.e ∧ u.t = v.t - 2 * d.p + d.x * d.e + d.e := by
  induction y using FreeGroup.induction_on with
  | C1 => simp [DiscTest.one_eq, WordTest.one_eq]
  | of o =>
    rcases o with _ | i | i
    · simp [discValue, merge, forget, discExp, wordTest_relator, WordTest.inv_eq,
        WordTest.one_eq]
    all_goals by_cases h : i = Fin.last n <;>
      simp [discValue, wordValue, merge, forget, discExp, DiscTest.one_eq, WordTest.one_eq, h]
  | inv_of o ih =>
    simp only [map_inv, toAdd_inv, DiscTest.inv_eq, WordTest.inv_eq] at ih ⊢
    obtain ⟨he, hx, hy, hr, hux, huy, hur, hut⟩ := ih
    refine ⟨by rw [he], by rw [hx], by rw [hy], by rw [hr, hx, hy], by rw [hux], by rw [huy],
      by rw [hur, hux, huy]; ring, by rw [hut]; ring⟩
  | mul a b ha hb =>
    simp only [map_mul, toAdd_mul, DiscTest.mul_eq, WordTest.mul_eq] at ha hb ⊢
    obtain ⟨he, hx, hy, hr, hux, huy, hur, hut⟩ := ha
    obtain ⟨he', hx', hy', hr', hux', huy', hur', hut'⟩ := hb
    refine ⟨by rw [he, he'], by rw [hx, hx'], by rw [hy, hy'], by rw [hr, hr', hx, hy'],
      by rw [hux, hux'], by rw [huy, huy'], by rw [hur, hur', hux, huy']; ring, ?_⟩
    rw [hut, hut', hux, hux', huy', hur, hur', hx, hx']
    ring

/-- An element over a generator, with no exponent of the disc, has the first test of the
generator up to the coordinates that pass through the disc. -/
private theorem discTest_of_forget {y : DiscFree (n + 1)} (hy : (discExp y).toAdd = 0)
    {v : Fin (n + 1) ⊕ Fin (n + 1)} (hv : forget y = FreeGroup.of v) :
    let d := FreeGroup.lift (discValue (n := n)) y
    d.e = 0 ∧ d.x = (wordValue v).x ∧ d.y = (wordValue v).y ∧ d.r = (wordValue v).r := by
  obtain ⟨he, hx, hy', hr, -⟩ := test_relation y
  rw [hv, FreeGroup.lift_apply_of] at hx hy' hr
  exact ⟨he.trans hy, hx, hy', hr⟩

/-- **The power of the boundary twist of a pair over the identity**: if the pair fixes every loop
after forgetting the second disc, pushes along the trivial loop and becomes the conjugation by
`R ^ m` after forgetting the first, then `m` is minus its exponent. -/
theorem eq_neg_discIndex {x : DiscPair (n + 1)} (hx : x ∈ formGroup (n + 1))
    (hid : ∀ v, forgetEnd x v = v) (hpush : pushPart x = 1) {m : ℤ}
    (hm : ∀ v, mergeEnd x v = surfaceRelator (n + 1) ^ m * v * (surfaceRelator (n + 1) ^ m)⁻¹) :
    m = -discIndex x := by
  have hexp : ∀ v, (discExp (x.right (incl v))).toAdd = 0 := fun v => by
    rw [hx.2 v, hpush]; simp
  have hgen : ∀ v, forget (x.right (incl (FreeGroup.of v))) = FreeGroup.of v := fun v => by
    rw [← forgetEnd_apply, hid]
  -- the first test: the product of the disc and `a` vanishes on the image of the last `a`
  have hp : (FreeGroup.lift (discValue (n := n)) (x.right (incl (genA (Fin.last n))))).p = 0 := by
    have h := congrArg (FreeGroup.lift (discValue (n := n))) hx.1.1
    rw [map_mul x.right, hx.1.2, surfaceRelator_last] at h
    simp only [map_mul, map_list_prod, List.map_ofFn] at h
    have hlow : ∀ i : Fin n,
        ⁅FreeGroup.lift (discValue (n := n)) (x.right (incl (genA i.castSucc))),
          FreeGroup.lift (discValue (n := n)) (x.right (incl (genB i.castSucc)))⁆ = 1 := by
      intro i
      obtain ⟨a1, a2, a3, a4⟩ := discTest_of_forget (hexp _) (hgen (.inl i.castSucc))
      obtain ⟨b1, b2, b3, b4⟩ := discTest_of_forget (hexp _) (hgen (.inr i.castSucc))
      simp only [wordValue, Fin.castSucc_ne_last, if_false, WordTest.one_eq] at a2 a3 a4 b2 b3 b4
      simp [-incl_of, commutatorElement_def, DiscTest.mul_eq, DiscTest.inv_eq, DiscTest.one_eq,
        a1, a2, a3, a4, b1, b2, b3, b4]
    rw [List.prod_eq_one, List.prod_eq_one, one_mul, one_mul] at h
    · obtain ⟨a1, a2, a3, a4⟩ := discTest_of_forget (hexp _) (hgen (.inl (Fin.last n)))
      obtain ⟨b1, b2, b3, b4⟩ := discTest_of_forget (hexp _) (hgen (.inr (Fin.last n)))
      obtain ⟨-, u2, u3, u4, -⟩ := test_relation x.left
      simp only [pushPart] at hpush
      rw [hpush] at u2 u3 u4
      simp only [wordValue, if_true, map_one, WordTest.one_eq] at a2 a3 a4 b2 b3 b4 u2 u3 u4
      have hq := congrArg DiscTest.q h
      simp [-incl_of, disc, commutatorElement_def, DiscTest.mul_eq, DiscTest.inv_eq, a1, a2,
        a3, a4, b1, b2, b3, b4, u2, u3, u4] at hq
      simp [discValue] at hq
      simp only [incl_of]
      linarith
    all_goals
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
      simp only [Function.comp_apply, map_commutatorElement]
    · simp [discValue, Fin.castSucc_ne_last]
    · exact hlow i
  -- the second test
  have h := congrArg (FreeGroup.lift (wordValue (n := n))) (hm (genA (Fin.last n)))
  rw [mergeEnd_apply, discAction_apply] at h
  simp only [map_mul, map_inv, map_zpow, wordTest_relator, WordTest.zpow_word,
    FreeGroup.lift_apply_of] at h
  obtain ⟨he, a2, a3, a4, hax, hay, har, hat⟩ := test_relation (x.right (incl (genA (Fin.last n))))
  obtain ⟨ue, u2, u3, u4, hux, huy, hur, -⟩ := test_relation x.left
  simp only [pushPart] at hpush
  rw [hgen, FreeGroup.lift_apply_of] at a2 a3 a4 hax hay har hat
  rw [hpush] at u2 u3 u4 hux huy hur
  rw [hexp] at he
  simp only [wordValue, if_true, map_one, WordTest.one_eq]
    at a2 a3 a4 hax hay har hat u2 u3 u4 hux huy hur h
  have ht := congrArg WordTest.t h
  simp [-incl_of, WordTest.mul_eq, WordTest.inv_eq, hax, hay, har, hat, he, hp, a2, hux, huy,
    hur, ue, discIndex] at ht ⊢
  linarith

variable (g) in
/-- The conjugation by the word, in its stabiliser. -/
def wordTwist : wordStabilizer g :=
  ⟨MulAut.conj (surfaceRelator g), by simp [MulAction.mem_stabilizer_iff]⟩

@[simp] theorem coe_wordTwist : (wordTwist g : MulAut _) = MulAut.conj (surfaceRelator g) := rfl

/-- The conjugation by the word is central in its stabiliser. -/
theorem wordTwist_commute (θ : wordStabilizer g) : Commute (wordTwist g) θ := by
  have h : (θ : MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g) = surfaceRelator g := θ.2
  refine Subtype.ext (MulEquiv.ext fun v => ?_)
  simp [h]

/-- The form is antisymmetric. -/
theorem form_flip (u v : Homology g) : form v u = -form u v := by
  have h : LinearMap.flip (form (g := g)) = -form := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring (Finsupp.lhom_ext' fun q =>
      LinearMap.ext_ring ?_)
    change form (Finsupp.single q 1) (Finsupp.single p 1) =
      -form (Finsupp.single p 1) (Finsupp.single q 1)
    rw [Surface.Johnson.form_single, Surface.Johnson.form_single]
    rcases p with p | p <;> rcases q with q | q <;>
      simp [Surface.Johnson.J_entries, eq_comm] <;> split_ifs <;> simp
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

/-- The element of the stabiliser given by a pair: forget the first disc and multiply by the
twist to the power of the exponent. -/
def liftOfPair (x : formGroup g) : wordStabilizer g :=
  mergeHom g (toDisc g x) * wordTwist g ^ discIndex (x : DiscPair g)

/-- The defect of the lift on pairs is the intersection form. -/
theorem liftOfPair_mul (x y : formGroup g) : liftOfPair x * liftOfPair y =
    wordTwist g ^ form (expo (pushPart (x : DiscPair g)))
      (expo (forgetEnd (x : DiscPair g) (pushPart (y : DiscPair g)))) * liftOfPair (x * y) := by
  simp only [liftOfPair, map_mul, Subgroup.coe_mul, discIndex_mul x.2.1 x.2.2,
    form_flip (expo (pushPart (x : DiscPair g))), zpow_add]
  have hc : ∀ (k : ℤ) (θ : wordStabilizer g), wordTwist g ^ k * θ = θ * wordTwist g ^ k :=
    fun k θ => (wordTwist_commute θ).zpow_left k
  generalize mergeHom g (toDisc g x) = a
  generalize mergeHom g (toDisc g y) = b
  generalize form (expo (pushPart (x : DiscPair g)))
    (expo (forgetEnd (x : DiscPair g) (pushPart (y : DiscPair g)))) = k
  rw [hc k]
  simp only [mul_assoc]
  rw [← mul_assoc (wordTwist g ^ discIndex (x : DiscPair g)) b, hc, mul_assoc]
  group

/-- A pair over the identity has trivial lift. -/
theorem liftOfPair_eq_one
    (hker : ∀ θ : wordStabilizer g, (∀ v, (QuotientGroup.mk ((θ : MulAut _) v) :
      FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g}) =
        QuotientGroup.mk v) → θ ∈ Subgroup.zpowers (wordTwist g))
    (x : formGroup g) (hx : bundleHom g x = 1) : liftOfPair x = 1 := by
  have hid : ∀ v, forgetEnd (x : DiscPair g) v = v := fun v => by
    have h := congrArg (fun z : FreeBundle g => (z.right : MulAut _) v) hx
    simpa using h
  have hpush : pushPart (x : DiscPair g) = 1 := congrArg SemidirectProduct.left hx
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hker (mergeHom g (toDisc g x)) fun v => by
    rw [mergeHom_apply, mergeEnd_apply, mk_merge, coe_toDisc, discAction_apply, map_mul, map_mul,
      map_inv, forget_right x.2.1, forget_incl, hid, show forget (x : DiscPair g).left = 1 from
      hpush, one_mul, inv_one, mul_one])
  cases g with
  | zero => exact Subtype.ext (MulEquiv.toMonoidHom_injective
      (FreeGroup.ext_hom _ _ fun v => v.elim Fin.elim0 Fin.elim0))
  | succ n =>
    have hm' : m = -discIndex (x : DiscPair (n + 1)) := eq_neg_discIndex x.2 hid hpush fun v => by
      have h := congrArg (fun θ : wordStabilizer (n + 1) => (θ : MulAut _) v) hm
      simpa [← map_zpow, MulAut.conj_apply] using h.symm
    rw [liftOfPair, ← hm, ← zpow_add, hm', neg_add_cancel, zpow_zero]

/-- **The lift.**  If only powers of the twist act trivially on the closed surface group, the map
`(w, φ) ↦ conj w ∘ φ` lifts from the semidirect product to the stabiliser with the intersection
form as defect, is the identity on the stabiliser and takes the value `T ^ 2` at the word. -/
theorem exists_bundleLift
    (hker : ∀ θ : wordStabilizer g, (∀ v, (QuotientGroup.mk ((θ : MulAut _) v) :
      FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g}) =
        QuotientGroup.mk v) → θ ∈ Subgroup.zpowers (wordTwist g)) :
    ∃ lift : FreeBundle g → wordStabilizer g,
      (∀ y v, (QuotientGroup.mk ((lift y : MulAut _) v) :
          FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g}) =
        QuotientGroup.mk (y.left * (y.right : MulAut _) v * y.left⁻¹)) ∧
      (∀ y z, lift y * lift z = wordTwist g ^ form (expo y.left)
        (expo ((y.right : MulAut _) z.left)) * lift (y * z)) ∧
      (∀ θ, lift (SemidirectProduct.inr θ) = θ) ∧
      lift (SemidirectProduct.inl (surfaceRelator g)) = wordTwist g ^ (2 : ℤ) := by
  choose pre hpre using surjective_bundleHom g
  have hwd : ∀ x x', bundleHom g x = bundleHom g x' → liftOfPair x = liftOfPair x' := by
    intro x x' h
    have hk : bundleHom g (x'⁻¹ * x) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
    have hmul := liftOfPair_mul x' (x'⁻¹ * x)
    have hp : pushPart ((x'⁻¹ * x : formGroup g) : DiscPair g) = 1 :=
      congrArg SemidirectProduct.left hk
    rw [liftOfPair_eq_one hker _ hk, mul_inv_cancel_left, hp, map_one, Surface.Johnson.expo_one,
      map_zero, zpow_zero, one_mul, mul_one] at hmul
    exact hmul.symm
  refine ⟨fun y => liftOfPair (pre y), fun y v => ?_, fun y z => ?_, fun θ => ?_, ?_⟩
  · have hR : (QuotientGroup.mk (surfaceRelator g) :
        FreeGroup (Fin g ⊕ Fin g) ⧸ Subgroup.normalClosure {surfaceRelator g}) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
    have hl : forget (pre y : DiscPair g).left = y.left :=
      congrArg SemidirectProduct.left (hpre y)
    have hr : ∀ w, forgetEnd (pre y : DiscPair g) w = (y.right : MulAut _) w := fun w =>
      congrArg (fun z : FreeBundle g => (z.right : MulAut _) w) (hpre y)
    have hT : ∀ (k : ℤ) w, ((wordTwist g ^ k : wordStabilizer g) : MulAut _) w =
        surfaceRelator g ^ k * w * (surfaceRelator g ^ k)⁻¹ := fun k w => by
      rw [SubgroupClass.coe_zpow, coe_wordTwist, ← map_zpow, MulAut.conj_apply]
    simp only [liftOfPair, Subgroup.coe_mul, MulAut.mul_apply, hT, mergeHom_apply, coe_toDisc,
        map_mul, map_inv,
      map_zpow, mergeEnd_relator (pre y).2.1, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      QuotientGroup.mk_zpow, hR, one_zpow, one_mul, inv_one, mul_one]
    rw [mergeEnd_apply, mk_merge, discAction_apply, map_mul, map_mul, map_inv,
      forget_right (pre y).2.1, forget_incl, hl, hr]
    simp
  · have h := liftOfPair_mul (pre y) (pre z)
    rw [h]
    congr 1
    · rw [← bundleHom_left, hpre, ← bundleHom_left, hpre]
      have hr := congrArg (fun w : FreeBundle g => (w.right : MulAut _) z.left) (hpre y)
      simp only [bundleHom_right, forgetHom_apply, coe_toDisc] at hr
      rw [hr]
    · exact hwd _ _ (by rw [map_mul, hpre, hpre, hpre])
  · dsimp only
    rw [hwd _ (extendHom g θ) (by rw [hpre, bundleHom_extendHom])]
    refine Subtype.ext (MulEquiv.ext fun v => ?_)
    simp [liftOfPair, extendHom, discIndex, mergeEnd_apply, discAction_apply]
  · have hR := expo_surfaceRelator g
    let X : DiscFree g := incl (surfaceRelator g) * disc
    have hX : (⟨X⁻¹, MulAut.conj X⟩ : DiscPair g) ∈ formGroup g := by
      refine ⟨⟨by simp [X, mul_assoc], by simp [X, mul_assoc]⟩, fun v => ?_⟩
      simp [pushPart, X, hR]
    let k : formGroup g := ⟨_, hX⟩
    have hk : bundleHom g k =
        ⟨(surfaceRelator g)⁻¹, wordTwist g⟩ := by
      refine SemidirectProduct.ext ?_ (Subtype.ext (MulEquiv.ext fun v => ?_))
      · simp [k, pushPart, X]
      · simp [k, forgetEnd_apply, X]
    have hlift : liftOfPair k = wordTwist g ^ (-1 : ℤ) := by
      have h1 : mergeHom g (toDisc g k) = 1 := Subtype.ext (MulEquiv.ext fun v => by
        rw [mergeHom_apply, mergeEnd_apply, coe_toDisc, discAction_apply]
        change merge (X⁻¹ * (X * incl v * X⁻¹) * X⁻¹⁻¹) = v
        simp [mul_assoc])
      have h2 : discIndex (k : DiscPair g) = -1 := by simp [k, discIndex, X]
      rw [liftOfPair, h1, one_mul, h2]
    have h := liftOfPair_mul (pre (SemidirectProduct.inl (surfaceRelator g))) k
    have hp : expo (pushPart (pre (SemidirectProduct.inl (surfaceRelator g)) : DiscPair g)) = 0 :=
      by rw [← bundleHom_left, hpre]; exact hR
    rw [hp, map_zero, LinearMap.zero_apply, zpow_zero, one_mul, hlift,
      hwd (_ * k) (extendHom g (wordTwist g)) (by
        rw [map_mul, hpre, hk, bundleHom_extendHom]
        refine SemidirectProduct.ext ?_ (by simp)
        simp)] at h
    have hT : liftOfPair (extendHom g (wordTwist g)) = wordTwist g := by
      refine Subtype.ext (MulEquiv.ext fun v => ?_)
      simp [liftOfPair, extendHom, discIndex, mergeEnd_apply, discAction_apply]
    rw [hT, zpow_neg_one, mul_inv_eq_iff_eq_mul] at h
    exact h.trans (zpow_two _).symm

end StableMappingClass.Kappa
