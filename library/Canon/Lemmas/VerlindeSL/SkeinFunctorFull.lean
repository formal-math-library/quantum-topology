/-
The evaluation of the skein category with coupons in the Verlinde category is full.
-/
import Canon.Lemmas.CategoryTheory.MonoidalWordFull
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.VerlindeSL.BraidSpan
import Canon.Lemmas.VerlindeSL.SkeinFunctor

/-!
# The evaluation of the skein category with coupons is full

Let `G` be a braided linear functor from Blanchet's skein category with coupons to `Ver q n` that
sends the upward point to the vector object.  The braids fill the endomorphisms of the images of
the powers of the upward point, the pair of coupons goes to an antisymmetriser of trace one, so
a power is a retract through images of the power with `n` more points, and powers of incongruent
exponents have no morphisms between them.  Bending strands extends this to all words.

* `Homfly.CouponSkeinCategory.exists_coupon_morphisms`: the coupons on the tensor powers.
* `VerlindeSL.Ver.map_surjective_of_braided`, `VerlindeSL.Ver.full_of_braided`: fullness.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal QuantumGroup
  KazhdanWenzl
open TangleB (FT)

universe w

noncomputable section

namespace Homfly.CouponSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The value of a combination of tangles is its image under the linear extension. -/
theorem combValue_eq_lift_map {X Y : FreeLinear k FT} (f : X ⟶ Y) :
    combValue (N := N) x s X Y f = (FreeLinear.lift k (inclusion (N := N) x s)).map f := by
  induction f using FreeLinear.hom_induction with
  | zero => exact (map_zero _).trans ((FreeLinear.lift k (inclusion (N := N) x s)).map_zero X Y).symm
  | add f g hf hg => exact (map_add _ f g).trans ((congrArg₂ _ hf hg).trans (Functor.map_add _).symm)
  | smul r f hf =>
    exact (map_smul _ r f).trans ((congrArg _ hf).trans (Functor.map_smul _ _ _).symm)
  | hsingle t => exact (combValue_single x s t).trans (FreeLinear.lift_map_single _ t).symm

variable (k N) in
/-- **The coupons on the powers of the upward point**: morphisms `u : 𝟙 ⟶ P^N` and
`h : P^N ⟶ 𝟙` with `h ≫ u` the antisymmetriser. -/
theorem exists_coupon_morphisms :
    ∃ (u : 𝟙_ (CouponSkeinCategory k N x s) ⟶ BraidRep.tensorPow (obj x s [false]) N)
      (h : BraidRep.tensorPow (obj x s [false]) N ⟶ 𝟙_ (CouponSkeinCategory k N x s)),
      h ≫ u = antisymmetriser x s (obj (k := k) (N := N) x s [false]) N := by
  let H := FreeLinear.lift k (inclusion (k := k) (N := N) x s)
  let _ : H.Monoidal := FreeLinear.liftMonoidal _
  let _ : H.Braided := FreeLinear.liftBraided _
  let E : H.obj (BraidRep.tensorPow (wordObj k [false]) N) ≅
      BraidRep.tensorPow (obj x s [false]) N :=
    powImageIso H (Iso.refl (H.obj (wordObj k [false]))) N
  refine ⟨couponOut x s ≫ E.hom, E.inv ≫ couponIn x s, ?_⟩
  have h := map_antisymmetriser H (W := wordObj k [false]) (Iso.refl _) x s N
  have hE : couponIn x s ≫ couponOut (k := k) (N := N) x s =
      H.map (antisymmetriser x s (wordObj k [false]) N) :=
    (couponIn_comp_couponOut x s).trans (combValue_eq_lift_map x s _)
  refine (Category.assoc _ _ _).trans ((Iso.inv_comp_eq _).2 ?_)
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ E.hom) hE)).trans h

end Homfly.CouponSkeinCategory

namespace VerlindeSL

open Homfly (CouponSkeinCategory powImageIso)
open BraidRep (tensorPow)

variable {q x : ℂˣ} {n : ℕ} (hc : (x : ℂ) ^ n * (q : ℂ) = 1)

/-- A retraction through an idempotent that factors through the unit object in two ways: the
second way splits it as well. -/
theorem Ver.comp_eq_id_of_comp_eq {A : (Ver q n).1} {ν u : 𝟙_ (Ver q n).1 ⟶ A}
    {ν' h : A ⟶ 𝟙_ (Ver q n).1} (hν : ν ≫ ν' = 𝟙 _) (he : h ≫ u = ν' ≫ ν) : u ≫ h = 𝟙 _ := by
  obtain ⟨c, hz⟩ := Ver.exists_eq_smul_id_unit (u ≫ h)
  have h1 : c • 𝟙 (𝟙_ (Ver q n).1) = 𝟙 _ := by
    have hl : (ν ≫ h) ≫ (u ≫ h) ≫ (u ≫ ν') = c • ((ν ≫ h) ≫ (u ≫ ν')) := by
      rw [hz, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    have hr : (ν ≫ h) ≫ (u ≫ h) ≫ (u ≫ ν') = ν ≫ (h ≫ u) ≫ (h ≫ u) ≫ ν' := by
      simp only [Category.assoc]
    have hr' : (ν ≫ h) ≫ (u ≫ ν') = ν ≫ (h ≫ u) ≫ ν' := by simp only [Category.assoc]
    rw [hr, hr', he] at hl
    simp only [Category.assoc, hν, Category.comp_id] at hl
    exact hl.symm
  rw [hz, h1]

/-- **A braided linear functor of the skein category with coupons that sends the upward point to
the vector object is full.** -/
theorem Ver.map_surjective_of_braided (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2)) :
    let _ := Ver.braided hc
    ∀ (G : CouponSkeinCategory ℂ n x q ⥤ (Ver q n).1) [G.Braided] [G.Additive] [G.Linear ℂ],
      (G.obj (CouponSkeinCategory.obj x q [false]) ≅ Ver.vectorObj q n) →
        ∀ A B, Function.Surjective (G.map : (A ⟶ B) → (G.obj A ⟶ G.obj B)) := by
  intro _ G _ _ _ e
  let P : CouponSkeinCategory ℂ n x q := CouponSkeinCategory.obj x q [false]
  let X := Ver.vectorObj q n
  let E : ∀ a, G.obj (tensorPow P a) ≅ lpow X a :=
    fun a => powImageIso G e a ≪≫ (rightPowIso X a).symm
  -- equal exponents: the braids
  have hEq : ∀ a, Function.Surjective
      (G.map : (tensorPow P a ⟶ tensorPow P a) → _) := by
    intro a f
    obtain ⟨b, hb⟩ := Ver.braidSumEnd_surjective hc hn hnl a
      ((powImageIso G e a).inv ≫ f ≫ (powImageIso G e a).hom)
    refine ⟨Homfly.braidSumEnd ℂ P a b, (cancel_mono (powImageIso G e a).hom).1 ?_⟩
    rw [Homfly.map_braidSumEnd G e a b, hb, Iso.hom_inv_id_assoc]
  -- the coupons split the unit object off the power `n`
  obtain ⟨u, h, hu⟩ := CouponSkeinCategory.exists_coupon_morphisms ℂ n x q
  have huh : G.map u ≫ G.map h = 𝟙 _ := by
    have h1 := one_add_sq_ne_zero hn hnl
    obtain ⟨ν, ν', hν, hν', -⟩ := Ver.exists_det_morphisms hc hnl h1
    have hanti : G.map h ≫ G.map u ≫ (powImageIso G e n).hom =
        (powImageIso G e n).hom ≫ (rightPowIso X n).inv ≫ (ν' ≫ ν) ≫ (rightPowIso X n).hom := by
      rw [← Category.assoc, ← G.map_comp, hu, Homfly.map_antisymmetriser G e x q n]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [Ver.antisymmetriser_eq hc h1 hnl]
      exact congrArg (fun z => (powImageIso G e (m + 1)).hom ≫ (rightPowIso X (m + 1)).inv ≫ z ≫
        (rightPowIso X (m + 1)).hom) hν'.symm
    have key : (ε G ≫ G.map u ≫ (E n).hom) ≫ ((E n).inv ≫ G.map h ≫ η G) = 𝟙 _ := by
      refine Ver.comp_eq_id_of_comp_eq hν ?_
      have h2 := congrArg (fun z => (E n).inv ≫ z ≫ (rightPowIso X n).inv) hanti
      simp only [E, Iso.trans_inv, Iso.symm_inv, Category.assoc,
        Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h2
      simpa [E] using h2
    simp only [Category.assoc, Iso.hom_inv_id_assoc] at key
    rw [← cancel_epi (ε G), ← cancel_mono (η G), Category.assoc, Category.assoc, key]
    simp
  -- `n` more points
  have hRetr : ∀ a, ∃ (i : tensorPow P a ⟶ tensorPow P (a + n))
      (r : tensorPow P (a + n) ⟶ tensorPow P a), G.map i ≫ G.map r = 𝟙 _ := by
    intro a
    let A : tensorPow P a ⊗ tensorPow P n ≅ tensorPow P (a + n) :=
      ((rightPowIso P a).symm ⊗ᵢ (rightPowIso P n).symm) ≪≫ lpowAdd P a n ≪≫
        rightPowIso P (a + n)
    refine ⟨(ρ_ _).inv ≫ tensorPow P a ◁ u ≫ A.hom, A.inv ≫ tensorPow P a ◁ h ≫ (ρ_ _).hom, ?_⟩
    simp only [G.map_comp, Category.assoc]
    rw [← G.map_comp_assoc A.hom, Iso.hom_inv_id, G.map_id, Category.id_comp,
      ← Category.assoc (G.map (tensorPow P a ◁ u)), ← G.map_comp, ← MonoidalCategory.whiskerLeft_comp,
      Functor.Monoidal.map_whiskerLeft, G.map_comp, huh]
    simp [← G.map_comp]
  have hStep : ∀ j a, ∃ (i : tensorPow P a ⟶ tensorPow P (a + j * n))
      (r : tensorPow P (a + j * n) ⟶ tensorPow P a), G.map i ≫ G.map r = 𝟙 _ := by
    intro j
    induction j with
    | zero =>
      intro a
      rw [Nat.zero_mul, Nat.add_zero]
      exact ⟨𝟙 _, 𝟙 _, by simp⟩
    | succ j ih =>
      intro a
      obtain ⟨i, r, hir⟩ := ih a
      obtain ⟨i', r', hir'⟩ := hRetr (a + j * n)
      rw [show a + (j + 1) * n = a + j * n + n by ring]
      refine ⟨i ≫ i', r' ≫ r, ?_⟩
      rw [G.map_comp, G.map_comp, Category.assoc, ← Category.assoc (G.map i'), hir',
        Category.id_comp, hir]
  -- all exponents
  have hPow : ∀ a b, Function.Surjective (G.map : (tensorPow P a ⟶ tensorPow P b) → _) := by
    intro a b
    by_cases hab : a ≡ b [MOD n]
    · have hid : ∀ c, G.map (𝟙 (tensorPow P c)) ≫ G.map (𝟙 (tensorPow P c)) = 𝟙 _ := by simp
      rcases le_total a b with hle | hle
      · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 hab
        obtain rfl : b = a + j * n := by rw [mul_comm]; omega
        obtain ⟨i, r, hir⟩ := hStep j a
        exact G.surjective_map_of_retract i r (𝟙 _) (𝟙 _) hir (hid _) (hEq _)
      · obtain ⟨j, hj⟩ := (Nat.modEq_iff_dvd' hle).1 hab.symm
        obtain rfl : a = b + j * n := by rw [mul_comm]; omega
        obtain ⟨i, r, hir⟩ := hStep j b
        exact G.surjective_map_of_retract (𝟙 _) (𝟙 _) i r (hid _) hir (hEq _)
    · intro f
      refine ⟨0, ?_⟩
      rw [G.map_zero]
      have h0 : (E a).inv ≫ f ≫ (E b).hom = 0 :=
        not_not.1 fun hne => hab (Ver.modEq_of_hom_ne_zero q n hn _ hne)
      have h2 := congrArg (fun z => (E a).hom ≫ z ≫ (E b).inv) h0
      simpa using h2.symm
  -- all words
  let _ : ExactPairing P (CouponSkeinCategory.obj x q [true]) :=
    let _ : ExactPairing (TangleB.FT.of [false]) (TangleB.FT.of [true]) :=
      TangleB.FT.strandPairing false
    Functor.Monoidal.mapExactPairing (CouponSkeinCategory.inclusion (k := ℂ) (N := n) x q)
      (TangleB.FT.of [false]) (TangleB.FT.of [true])
  intro A B
  obtain ⟨⟨a⟩⟩ := A
  obtain ⟨⟨b⟩⟩ := B
  exact Functor.Monoidal.surjective_map_of_tensorPow G P (CouponSkeinCategory.obj x q [true])
    (fun w => CouponSkeinCategory.obj x q w) ⟨Iso.refl _⟩
    (fun c w => by cases c <;> exact ⟨Iso.refl _⟩) hPow a b

/-- **Fullness**, as a property of the functor. -/
theorem Ver.full_of_braided (hn : 2 ≤ n) (hnl : n < orderOf (q ^ 2)) :
    let _ := Ver.braided hc
    ∀ (G : CouponSkeinCategory ℂ n x q ⥤ (Ver q n).1) [G.Braided] [G.Additive] [G.Linear ℂ],
      (G.obj (CouponSkeinCategory.obj x q [false]) ≅ Ver.vectorObj q n) → G.Full := by
  intro _ G _ _ _ e
  exact ⟨fun {A B} => Ver.map_surjective_of_braided hc hn hnl G e A B⟩

end VerlindeSL

end
