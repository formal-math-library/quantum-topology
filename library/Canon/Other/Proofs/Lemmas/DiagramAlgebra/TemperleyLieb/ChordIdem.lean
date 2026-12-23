import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClebschGordan
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalPairing

/-!
# The idempotent of two bundles of a row of petals

A Jones–Wenzl idempotent absorbs every element on some of its strands at the cost of the
coefficient of the identity, so the idempotent on the two bundles of a petal absorbs what acts on
either. On a row of two petals of `k` strands it survives the band.

## Main results

* `Canon.TL.tensorHom_id_comp_clasp`: absorption;
* `Canon.TL.exists_closureTrace_comp_band_ne_zero`: two petals of one colour survive the band.
-/

noncomputable section

universe u

open CategoryTheory Module Polynomial MonoidalCategory
open Canon.PlanarMatching (petalSize)

namespace Canon

namespace PlanarMatching

/-- A juxtaposition that is straight strands is made of straight strands. -/
theorem eq_id_and_eq_id_of_tensor {n m : ℕ} {D : PlanarMatching n n} {E : PlanarMatching m m}
    (h : D.tensor E = PlanarMatching.id (n + m)) :
    D = PlanarMatching.id n ∧ E = PlanarMatching.id m := by
  constructor <;> refine PlanarMatching.ext (funext fun x => ?_)
  · have h' := congrArg (fun F => F.partner (tensorEquiv n n m m (Sum.inl x))) h
    simp only [tensor_partner, Sum.map_inl, id_partner] at h'
    refine Sum.inl_injective ((tensorEquiv n n m m).injective (h'.trans ?_))
    rcases x with i | i <;> rfl
  · have h' := congrArg (fun F => F.partner (tensorEquiv n n m m (Sum.inr x))) h
    simp only [tensor_partner, Sum.map_inr, id_partner] at h'
    refine Sum.inr_injective ((tensorEquiv n n m m).injective (h'.trans ?_))
    rcases x with i | i <;> rfl

/-- Straight strands turned by a half turn are straight. -/
theorem rotate_id (n : ℕ) : (PlanarMatching.id n).rotate = PlanarMatching.id n := by
  refine PlanarMatching.ext (funext fun x => ?_)
  rcases x with i | i <;> simp [rotate, id_partner]

end PlanarMatching

namespace TL

section Ring

variable {R : Type u} [CommRing R] {δ : R} {n m : ℕ}

/-- The coefficient of the identity is multiplicative on juxtapositions. -/
theorem idCoeff_tensorHom (x : TLCat.of δ n ⟶ TLCat.of δ n) (y : TLCat.of δ m ⟶ TLCat.of δ m) :
    idCoeff (End.of (tensorHom δ x y)) = idCoeff (End.of x) * idCoeff (End.of y) := by
  induction x using hom_induction with
  | h0 =>
    rw [zero_tensorHom]
    exact (map_zero idCoeff).trans ((zero_mul _).symm.trans
      (congrArg (· * _) (map_zero idCoeff).symm))
  | hadd x x' hx hx' =>
    rw [add_tensorHom]
    refine (map_add idCoeff _ _).trans (((congrArg₂ (· + ·) hx hx').trans
      (add_mul _ _ _).symm).trans (congrArg (· * _) (map_add idCoeff _ _).symm))
  | hsingle D a =>
    induction y using hom_induction with
    | h0 =>
      rw [tensorHom_zero]
      exact (map_zero idCoeff).trans ((mul_zero _).symm.trans
        (congrArg (_ * ·) (map_zero idCoeff).symm))
    | hadd y y' hy hy' =>
      rw [tensorHom_add]
      refine (map_add idCoeff _ _).trans (((congrArg₂ (· + ·) hy hy').trans
        (mul_add _ _ _).symm).trans (congrArg (_ * ·) (map_add idCoeff _ _).symm))
    | hsingle E b =>
      rw [smul_tensorHom, tensorHom_smul, tensorHom_diagram, smul_smul]
      refine (map_smul idCoeff _ (diagram δ (D.tensor E))).trans
        (Eq.trans ?_ (congrArg₂ (· * ·) (map_smul idCoeff a (diagram δ D)).symm
          (map_smul idCoeff b (diagram δ E)).symm))
      erw [idCoeff_diagram, idCoeff_diagram, idCoeff_diagram]
      simp only [smul_eq_mul]
      by_cases hD : D = PlanarMatching.id n ∧ E = PlanarMatching.id m
      · obtain ⟨rfl, rfl⟩ := hD
        rw [if_pos (PlanarMatching.tensor_id n m), if_pos rfl, if_pos rfl]
        ring
      · rw [if_neg fun h => hD (PlanarMatching.eq_id_and_eq_id_of_tensor h)]
        rcases not_and_or.1 hD with h | h <;> rw [if_neg h] <;> ring

/-- Turning by a half turn keeps the coefficient of the identity. -/
theorem idCoeff_rightAdjointMate (x : TLCat.of δ n ⟶ TLCat.of δ n) :
    idCoeff (End.of ((xᘁ : TLCat.of δ n ⟶ TLCat.of δ n))) = idCoeff (End.of x) := by
  induction x using hom_induction with
  | h0 => rw [rightAdjointMate_zero]
  | hadd x y hx hy =>
    rw [rightAdjointMate_add]
    exact (map_add idCoeff _ _).trans ((congrArg₂ (· + ·) hx hy).trans (map_add idCoeff _ _).symm)
  | hsingle D a =>
    rw [rightAdjointMate_smul, rightAdjointMate_diagram]
    refine (map_smul idCoeff a (diagram δ D.rotate)).trans
      (Eq.trans ?_ (map_smul idCoeff a (diagram δ D)).symm)
    refine congrArg (a • ·) ((idCoeff_diagram _).trans (Eq.trans ?_ (idCoeff_diagram _).symm))
    by_cases hD : D = PlanarMatching.id n
    · rw [if_pos hD, if_pos (hD ▸ PlanarMatching.rotate_id n)]
    · rw [if_neg hD, if_neg fun h => hD (by
        rw [← PlanarMatching.rotate_rotate D, h, PlanarMatching.rotate_id])]

/-- A clasp absorbs an element on either side at the cost of the coefficient of the identity. -/
theorem comp_clasp_and_clasp_comp {P : TemperleyLieb δ n} (hP : IsInternalClasp P)
    (w : TLCat.of δ n ⟶ TLCat.of δ n) :
    w ≫ P.asHom = idCoeff (End.of w) • P.asHom ∧ P.asHom ≫ w = idCoeff (End.of w) • P.asHom :=
  ⟨hP.mul_eq (End.of w), hP.mul_eq' (End.of w)⟩

/-- A clasp next to straight strands absorbs an element on its strands at the cost of the
coefficient of the identity. -/
theorem tensorHom_id_comp_clasp {P : TemperleyLieb δ n} (hP : IsInternalClasp P)
    (w : TLCat.of δ n ⟶ TLCat.of δ n) :
    tensorHom δ w (𝟙 (TLCat.of δ m)) ≫ tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) =
        idCoeff (End.of w) • tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) ∧
      tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) ≫ tensorHom δ w (𝟙 (TLCat.of δ m)) =
        idCoeff (End.of w) • tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) := by
  constructor <;> rw [tensorHom_comp, Category.comp_id]
  · rw [(comp_clasp_and_clasp_comp hP w).1, smul_tensorHom]
  · rw [(comp_clasp_and_clasp_comp hP w).2, smul_tensorHom]

/-- A clasp next to straight strands absorbs an element on its first strands at the cost of the
coefficient of the identity. -/
theorem tensorHom_id_id_comp_clasp {l : ℕ} {P : TemperleyLieb δ (n + l)} (hP : IsInternalClasp P)
    (w : TLCat.of δ n ⟶ TLCat.of δ n) :
    tensorHom δ (tensorHom δ w (𝟙 (TLCat.of δ l))) (𝟙 (TLCat.of δ m)) ≫
          tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) =
        idCoeff (End.of w) • tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) ∧
      tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) ≫
          tensorHom δ (tensorHom δ w (𝟙 (TLCat.of δ l))) (𝟙 (TLCat.of δ m)) =
        idCoeff (End.of w) • tensorHom δ P.asHom (𝟙 (TLCat.of δ m)) := by
  have h : idCoeff (End.of (tensorHom δ w (𝟙 (TLCat.of δ l)))) = idCoeff (End.of w) := by
    rw [idCoeff_tensorHom, ← diagram_id, idCoeff_diagram, if_pos rfl, mul_one]
  rw [← h]
  exact tensorHom_id_comp_clasp hP _

end Ring

section Field

variable {K : Type u} [Field K] {δ : K} {k : ℕ}

/-- Two petals of colour `k` followed by empty petals have the idempotents of four bundles. -/
theorem petalIdem_eq_of_two : ∀ {g : ℕ} {a : Fin g → ℕ}, 2 ≤ g →
    (∀ j : Fin g, (j : ℕ) < 2 → a j = k) → (∀ j : Fin g, 2 ≤ (j : ℕ) → a j = 0) →
    ∃ h : petalSize a = k + k + (k + k),
      petalIdem δ a = eqToHom (of_congr h) ≫
        tensorHom δ (tensorHom δ (jonesWenzl δ k).asHom (jonesWenzl δ k).asHom)
          (tensorHom δ (jonesWenzl δ k).asHom (jonesWenzl δ k).asHom) ≫
        eqToHom (of_congr h.symm)
  | 0, _, hg, _, _ | 1, _, hg, _, _ => absurd hg (by omega)
  | g + 3, a, _, hk, h0 => by
    obtain ⟨h, e⟩ := petalIdem_eq_of_two (g := g + 2) (a := fun j => a j.castSucc) (by omega)
      (fun j hj => hk _ hj) fun j hj => h0 _ hj
    have hl : a (Fin.last (g + 2)) = 0 := h0 _ (by simp)
    have hr : ∀ {n c : ℕ} (hc : c = 0) (f : TLCat.of δ n ⟶ TLCat.of δ n),
        tensorHom δ (tensorHom δ f (jonesWenzl δ c).asHom) (jonesWenzl δ c).asHom =
          eqToHom (of_congr (by omega)) ≫ f ≫ eqToHom (of_congr (by omega)) := by
      rintro n c rfl f
      rw [show (jonesWenzl δ 0).asHom = 𝟙 (TLCat.of δ 0) from rfl, tensorHom_id_zero,
        tensorHom_id_zero]
      simp
    refine ⟨by rw [petalSize, h, hl, add_zero, add_zero], ?_⟩
    rw [petalIdem, hr hl, e]
    simp
    rfl
  | 2, a, _, hk, _ => by
    have h1 : a (Fin.last 1) = k := hk _ (by simp)
    have hadd : ∀ {n n' m : ℕ} (hn : n' = n) (f : TLCat.of δ n ⟶ TLCat.of δ n)
        (f' : TLCat.of δ m ⟶ TLCat.of δ m),
        tensorHom δ (eqToHom (of_congr hn) ≫ f ≫ eqToHom (of_congr hn.symm)) f' =
          eqToHom (of_congr (congrArg (· + m) hn)) ≫ tensorHom δ f f' ≫
            eqToHom (of_congr (congrArg (· + m) hn).symm) := by
      rintro n n' m rfl f f'
      simp
    have h2 : a (Fin.last 0).castSucc = k := hk _ (by simp)
    refine ⟨by simp [petalSize, hk 0 (by simp), hk 1 (by simp)]; omega, ?_⟩
    have key : ∀ c d : ℕ, ∀ hc : c = k, ∀ hd : d = k,
        tensorHom δ (tensorHom δ
            (tensorHom δ (tensorHom δ (𝟙 (TLCat.of δ 0)) (jonesWenzl δ c).asHom)
              (jonesWenzl δ c).asHom)
            (jonesWenzl δ d).asHom) (jonesWenzl δ d).asHom =
          eqToHom (of_congr (by omega)) ≫
            tensorHom δ (tensorHom δ (jonesWenzl δ k).asHom (jonesWenzl δ k).asHom)
              (tensorHom δ (jonesWenzl δ k).asHom (jonesWenzl δ k).asHom) ≫
            eqToHom (of_congr (by omega)) := by
      rintro c d rfl rfl
      rw [id_zero_tensorHom, hadd, hadd, hadd, tensorHom_assoc (tensorHom δ _ _)]
      all_goals first | omega | simp
    exact key _ _ h2 h1

/-- At a loop value where the colours up to `2 k` exist, the idempotent on the two bundles of the
first of two petals of colour `k` survives the band. -/
theorem exists_closureTrace_comp_band_ne_zero {g : ℕ} (hg : 2 ≤ g) {a : Fin g → ℕ}
    (hk : ∀ j : Fin g, (j : ℕ) < 2 → a j = k) (h0 : ∀ j : Fin g, 2 ≤ (j : ℕ) → a j = 0)
    (hu : ∀ j : ℕ, 1 ≤ j → j < k + k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
    (hG : ∀ n ≤ k + k, IsUnit (gramMatrix δ n).det) :
    ∃ (h : petalSize a = k + k + (k + k))
      (D E : PlanarMatching 0 (petalSize a)),
      closureTrace (diagram δ D ≫
        (eqToHom (of_congr h) ≫
          tensorHom δ (jonesWenzl δ (k + k)).asHom (𝟙 (TLCat.of δ (k + k))) ≫
          eqToHom (of_congr h.symm)) ≫
        petalBand δ a a ≫ diagram δ E.reflect) ≠ 0 := by
  obtain ⟨h, hP⟩ := petalIdem_eq_of_two (δ := δ) hg hk h0
  refine ⟨h, ?_⟩
  set e := eqToHom (of_congr (δ := δ) h) with he
  set e' := eqToHom (of_congr (δ := δ) h.symm) with he'
  set J := (jonesWenzl δ k).asHom with hJ
  set J₂ := (jonesWenzl δ (k + k)).asHom with hJ₂
  have hJ₂c := (isJonesWenzl_jonesWenzl_of_le hu (show k + k ≤ k + k + 1 by omega)).isInternalClasp
  have habs : J₂ ≫ tensorHom δ J J = J₂ := by
    rw [(comp_clasp_and_clasp_comp hJ₂c _).2, idCoeff_tensorHom,
      show idCoeff (End.of J) = 1 from
        (isJonesWenzl_jonesWenzl_of_le hu (show k ≤ k + k + 1 by omega)).idCoeff_eq_one]
    simp [hJ₂]
  have hsq : J₂ ≫ J₂ᘁ = J₂ := by
    rw [(comp_clasp_and_clasp_comp hJ₂c _).2, idCoeff_rightAdjointMate,
      show idCoeff (End.of J₂) = 1 from hJ₂c.idCoeff_eq_one, one_smul]
  -- the straight value
  have hval : closureTrace (diagram δ (PlanarMatching.nestedCup (k + k)) ≫
      tensorHom δ J₂ J₂ ≫ diagram δ (PlanarMatching.nestedCap (k + k))) =
        closureTrace J₂ := by
    have hmate : tensorHom δ (𝟙 (TLCat.of δ (k + k))) J₂ ≫
        diagram δ (PlanarMatching.nestedCap (k + k)) =
          tensorHom δ (J₂ᘁ) (𝟙 (TLCat.of δ (k + k))) ≫
            diagram δ (PlanarMatching.nestedCap (k + k)) :=
      (rightAdjointMate_comp_evaluation (f := J₂)).symm
    have hb := coevaluation_comp_bendHom (J₂ ≫ J₂ᘁ)
    change diagram δ (PlanarMatching.nestedCup (k + k)) ≫
      tensorHom δ (J₂ ≫ J₂ᘁ) (𝟙 (TLCat.of δ (k + k))) ≫ _ = _ at hb
    rw [show tensorHom δ J₂ J₂ = tensorHom δ J₂ (𝟙 (TLCat.of δ (k + k))) ≫
        tensorHom δ (𝟙 (TLCat.of δ (k + k))) J₂ by rw [tensorHom_comp]; simp, Category.assoc,
      hmate, ← Category.assoc (tensorHom δ J₂ _), tensorHom_comp, Category.comp_id]
    refine (congrArg closureTrace hb).trans ?_
    rw [map_smul, hsq]
    refine (congrArg (closureTrace J₂ • ·) (closureTrace_id (δ := δ) 0)).trans ?_
    simp
  set c := ∏ j, (closureTrace (jonesWenzl δ (a j)).asHom)⁻¹
  have hak : ∀ j, a j ≤ k + k := fun j => by
    rcases lt_or_ge (j : ℕ) 2 with hj | hj
    · rw [hk j hj]; omega
    · rw [h0 j hj]; omega
  have hak' : ∀ j, a j ≤ k := fun j => by
    rcases lt_or_ge (j : ℕ) 2 with hj | hj
    · rw [hk j hj]
    · rw [h0 j hj]; omega
  have hband : petalIdem δ a ≫ petalBand δ a a ≫ petalIdem δ a = c • petalIdem δ a := by
    rw [petalIdem_comp_petalBand_comp (k := k) (fun j h1 h2 => hu j h1 (by omega)) hak' hak'
      (fun n hn => hG n (by omega)), dif_pos rfl, eqToHom_refl, Category.comp_id]
  set x : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a) :=
    diagram δ (PlanarMatching.nestedCup (k + k)) ≫
      tensorHom δ (𝟙 (TLCat.of δ (k + k))) J₂ ≫ e' with hx
  set y : TLCat.of δ (petalSize a) ⟶ TLCat.of δ 0 :=
    petalIdem δ a ≫ e ≫ diagram δ (PlanarMatching.nestedCap (k + k)) with hy
  set z := e ≫ tensorHom δ J₂ (𝟙 (TLCat.of δ (k + k))) ≫ e' with hz
  have hee : e' ≫ e = 𝟙 _ := eqToHom_trans _ _
  have hxz : x ≫ z = diagram δ (PlanarMatching.nestedCup (k + k)) ≫
      tensorHom δ J₂ J₂ ≫ e' ≫ petalIdem δ a := by
    rw [hP, hx, hz]
    simp only [Category.assoc, reassoc_of% hee]
    rw [← Category.assoc (tensorHom δ (𝟙 _) J₂), tensorHom_comp,
      ← Category.assoc (tensorHom δ J₂ J₂), tensorHom_comp, habs]
    simp
  have hne : closureTrace (x ≫ z ≫ petalBand δ a a ≫ y) ≠ 0 := by
    rw [← Category.assoc x, hxz, hy]
    simp only [Category.assoc]
    rw [reassoc_of% hband, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
      map_smul, hP]
    simp only [Category.assoc, reassoc_of% hee]
    rw [← Category.assoc (tensorHom δ J₂ J₂), tensorHom_comp, habs, hval, smul_eq_mul]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero
      (closureTrace_jonesWenzl_ne_zero hu (Nat.lt_succ_of_le (hak j)))) ?_
    exact closureTrace_jonesWenzl_ne_zero hu (Nat.lt_succ_self _)
  by_contra hall
  push Not at hall
  refine hne ?_
  induction x using hom_induction with
  | h0 => simp
  | hadd x x' hx hx' => rw [Preadditive.add_comp, map_add, hx, hx', add_zero]
  | hsingle D r =>
    rw [Linear.smul_comp, map_smul]
    refine smul_eq_zero_of_right _ ?_
    induction y using hom_induction with
    | h0 => simp
    | hadd y y' hy hy' =>
      rw [Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add, map_add, hy, hy',
        add_zero]
    | hsingle E s =>
      rw [Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, map_smul,
        ← E.reflect_reflect, hall]
      exact smul_zero _

end Field

end TL

end Canon

end
