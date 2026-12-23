import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.LoopValue
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RootOfUnity
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Uncappable

/-!
# The tensor ideals of the Temperley–Lieb category at a root of unity

Let `δ = q + q⁻¹` where `q ^ 2` is a primitive `m`-th root of unity. A tensor ideal with a member
that is not negligible contains the unit, so is everything. A non-zero ideal of negligible
morphisms has, after bending, its first non-zero member on `2 (m - 1)` points; there every
adjacent cup annihilates it, so it is a multiple of the bent Jones–Wenzl idempotent on `m - 1`
strands, which generates the negligible morphisms.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory MonoidalCategory PlanarMatching Polynomial

section Bend

variable {R : Type*} [CommRing R] {δ : R} {X Y : TLCat δ}

/-- A morphism with its target bent round to the source. -/
def bendHom (f : X ⟶ Y) : X ⊗ Y ⟶ 𝟙_ (TLCat δ) :=
  f ▷ Y ≫ ε_ Y Y

/-- Bending back recovers the morphism. -/
theorem unbend_bendHom (f : X ⟶ Y) :
    (ρ_ X).inv ≫ X ◁ η_ Y Y ≫ (α_ X Y Y).inv ≫ bendHom f ▷ Y ≫ (λ_ Y).hom = f := by
  rw [bendHom, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id,
    Category.comp_id, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Bending is injective. -/
theorem bendHom_ne_zero {f : X ⟶ Y} (h : f ≠ 0) : bendHom f ≠ 0 := fun h0 => h (by
  rw [← unbend_bendHom f, h0]
  simp)

/-- Closing a bent endomorphism gives its trace. -/
theorem coevaluation_comp_bendHom (f : X ⟶ X) :
    η_ X X ≫ bendHom f = closureTrace f • 𝟙 (𝟙_ (TLCat δ)) := by
  rw [← catTrace_eq_closureTrace_smul]
  obtain ⟨n⟩ := X
  change _ = _ ≫ tensorHom δ (f ≫ 𝟙 _) _ ≫ _
  rw [Category.comp_id]
  rfl

variable {I : ∀ n m, Submodule R (TLCat.of δ n ⟶ TLCat.of δ m)} (hI : IsTensorIdeal δ I)
include hI

/-- A tensor ideal contains the bent forms of its members. -/
theorem IsTensorIdeal.bendHom_mem {n k : ℕ} {a : TLCat.of δ n ⟶ TLCat.of δ k} (ha : a ∈ I n k) :
    bendHom a ∈ I (n + k) 0 :=
  hI.comp_right _ (hI.tensor_right (𝟙 (TLCat.of δ k)) ha)

/-- A tensor ideal contains a morphism with its bent form. -/
theorem IsTensorIdeal.mem_of_bendHom_mem {n k : ℕ} {a : TLCat.of δ n ⟶ TLCat.of δ k}
    (ha : bendHom a ∈ I (n + k) 0) : a ∈ I n k := by
  rw [← unbend_bendHom a]
  exact hI.comp_left _ (hI.comp_left _ (hI.comp_left _ (hI.comp_right _
    (hI.tensor_right (𝟙 (TLCat.of δ k)) ha))))

/-- A tensor ideal that contains the identity of no points contains everything. -/
theorem IsTensorIdeal.eq_top_of_id_mem (h : 𝟙 (TLCat.of δ 0) ∈ I 0 0) (n k : ℕ) :
    I n k = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  have := hI.comp_left (eqToHom (of_congr (δ := δ) (zero_add n).symm))
    (hI.comp_right (eqToHom (of_congr (δ := δ) (zero_add k))) (hI.tensor_right f h))
  simpa [id_zero_tensorHom] using this

end Bend

section Field

variable {K : Type*} [Field K] {q : Kˣ} {δ : K} {m : ℕ}
  {I : ∀ n m, Submodule K (TLCat.of δ n ⟶ TLCat.of δ m)}

/-- A tensor ideal with a morphism that is not negligible is everything. -/
theorem IsTensorIdeal.eq_top_of_not_isNegligible (hI : IsTensorIdeal δ I) {n k : ℕ}
    {a : TLCat.of δ n ⟶ TLCat.of δ k} (ha : a ∈ I n k) (hn : ¬IsNegligible a) :
    ∀ i j, I i j = ⊤ := by
  obtain ⟨g, hg⟩ := not_forall.1 hn
  refine hI.eq_top_of_id_mem ?_
  have h := hI.comp_left (η_ (TLCat.of δ k) (TLCat.of δ k)) (hI.bendHom_mem (hI.comp_left g ha))
  rw [coevaluation_comp_bendHom] at h
  exact ((I 0 0).smul_mem_iff hg).1 h

variable [CharZero K]

/-- In a tensor ideal of negligible morphisms a morphism to no points is zero below `2 (m - 1)`
points, and there all cups annihilate it. -/
theorem IsTensorIdeal.eq_zero_of_lt (hI : IsTensorIdeal δ I)
    (hN : ∀ n k a, a ∈ I n k → IsNegligible a) (hm : 2 ≤ m)
    (hq : IsPrimitiveRoot ((q : K) ^ 2) m) (hδ : δ = q + ((q⁻¹ : Kˣ) : K)) :
    ∀ l < 2 * (m - 1), ∀ x ∈ I l 0, x = 0 := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl x hx
    by_contra hne
    rcases l with _ | _ | n
    · have hs : Subsingleton (PlanarMatching 0 0) :=
        ⟨fun D E => PlanarMatching.ext (funext fun z => z.elim Fin.elim0 Fin.elim0)⟩
      obtain ⟨c, rfl⟩ := eq_smul_diagram (PlanarMatching.id 0) x
      have := hN _ _ _ hx (𝟙 _)
      rw [Category.id_comp, map_smul, diagram_id, closureTrace_id, pow_zero, smul_eq_mul,
        mul_one] at this
      exact hne (by rw [this, zero_smul])
    · refine hne ((basis δ _ 0).repr.map_eq_zero_iff.1 (Finsupp.ext fun D => absurd
        (even_add_of_planarMatching D) (by decide)))
    · exact hl.ne (eq_two_mul_of_forall_cupAt_comp_eq_zero hm hq hδ
        (fun i => ih n (by omega) (by omega) _ (hI.comp_left _ hx)) hne)

/-- A non-zero morphism to no points on `2 (m - 1)` points in one such ideal has every such
morphism in another as a multiple. -/
theorem IsTensorIdeal.exists_eq_smul (hI : IsTensorIdeal δ I)
    (hN : ∀ n k a, a ∈ I n k → IsNegligible a)
    {J : ∀ n m, Submodule K (TLCat.of δ n ⟶ TLCat.of δ m)}
    (hJ : IsTensorIdeal δ J) (hN' : ∀ n k a, a ∈ J n k → IsNegligible a) (hm : 2 ≤ m)
    (hq : IsPrimitiveRoot ((q : K) ^ 2) m) (hδ : δ = q + ((q⁻¹ : Kˣ) : K)) {l : ℕ}
    (hl : l = 2 * (m - 1)) {x y : TLCat.of δ l ⟶ TLCat.of δ 0} (hx : x ∈ I l 0) (hy : y ∈ J l 0)
    (hne : x ≠ 0) : ∃ c : K, y = c • x := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 2 := ⟨l - 2, by omega⟩
  exact exists_eq_smul_of_forall_cupAt_comp_eq_zero hδ hl
    (fun i => hI.eq_zero_of_lt hN hm hq hδ n (by omega) _ (hI.comp_left _ hx))
    (fun i => hJ.eq_zero_of_lt hN' hm hq hδ n (by omega) _ (hJ.comp_left _ hy)) hne

/-- At a root of unity the only tensor ideals are zero, everything and the negligible morphisms. -/
theorem IsTensorIdeal.eq_bot_or_eq_top_or_negligible (hm : 2 ≤ m)
    (hq : IsPrimitiveRoot ((q : K) ^ 2) m) (hδ : δ = q + ((q⁻¹ : Kˣ) : K))
    (hI : IsTensorIdeal δ I) :
    (∀ n k, I n k = ⊥) ∨ (∀ n k, I n k = ⊤) ∨ ∀ n k a, a ∈ I n k ↔ IsNegligible a := by
  classical
  by_cases hN : ∀ n k a, a ∈ I n k → IsNegligible a
  swap
  · push Not at hN
    obtain ⟨n, k, a, ha, hn⟩ := hN
    exact .inr (.inl (hI.eq_top_of_not_isNegligible ha hn))
  by_cases hbot : ∀ n k, I n k = ⊥
  · exact .inl hbot
  refine .inr (.inr fun n k a => ⟨hN n k a, fun ha => ?_⟩)
  obtain ⟨N, rfl⟩ : ∃ N, m = N + 1 := ⟨m - 1, by omega⟩
  have hu : ∀ j : ℕ, 1 ≤ j → j < N → (Chebyshev.S K j).eval δ ≠ 0 := fun j _ hj =>
    hδ ▸ chebyshevS_ne_zero_of_isPrimitiveRoot_sq hq (by omega)
  have h0 : (Chebyshev.S K N).eval δ = 0 :=
    hδ ▸ chebyshevS_eq_zero_of_isPrimitiveRoot_sq hm hq
  obtain ⟨l, x, hx, hne, hmin⟩ : ∃ l, ∃ x ∈ I l 0, x ≠ 0 ∧ ∀ i < l, ∀ y ∈ I i 0, y = 0 := by
    have h : ∃ l, ∃ x ∈ I l 0, x ≠ 0 := by
      push Not at hbot
      obtain ⟨n, k, hnk⟩ := hbot
      obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnk
      exact ⟨n + k, bendHom b, hI.bendHom_mem hb, bendHom_ne_zero hb0⟩
    obtain ⟨x, hx, hne⟩ := Nat.find_spec h
    exact ⟨Nat.find h, x, hx, hne, fun i hi y hy => by
      by_contra hy0
      exact Nat.find_min h hi ⟨y, hy, hy0⟩⟩
  have hl : l = N + N := by
    rcases Nat.lt_or_ge l (2 * N) with hlt | hge
    · exact absurd (hI.eq_zero_of_lt hN hm hq hδ l (by simpa using hlt) x hx) hne
    · obtain ⟨n', rfl⟩ : ∃ n', l = n' + 2 := ⟨l - 2, by omega⟩
      have := eq_two_mul_of_forall_cupAt_comp_eq_zero hm hq hδ
        (fun i => hmin n' (by omega) _ (hI.comp_left _ hx)) hne
      omega
  subst hl
  let f := (jonesWenzl δ N).asHom
  obtain ⟨c, hc⟩ := hI.exists_eq_smul hN isTensorIdeal_negligible (fun _ _ _ h => h) hm hq hδ
    (by omega) hx (isTensorIdeal_negligible.bendHom_mem (a := f) (isNegligible_jonesWenzl hu h0))
    hne
  have hf : f ∈ I N N := hI.mem_of_bendHom_mem (hc ▸ (I _ 0).smul_mem c hx)
  exact mem_of_isNegligible hu I (fun _ _ _ _ u v _ h => hI.comp_left u (hI.comp_right v h))
    (fun r _ => by rw [wenzlSeq_eq_tensorHom_id]; exact hI.tensor_right _ hf) ha

end Field

end Canon.TL
