import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TorusFaces
import Mathlib.Algebra.Group.AddChar

/-!
# Exponents of lifts of flags

A complex of graded faces twisted through a character of an exponent group depends on the lifts of
the faces through the signed sum of their exponents. So when the faces lifted by their last
vertices are cut along a closed set lifted by their first vertices, and the remaining faces fall
into components of known torsion in every gauge, the two torsions differ by the
character of one sum of exponents and by the constants of the components.

## Main results

* `Canon.BasedChainComplex.torsion_ofFaces_lift`
* `Canon.BasedChainComplex.exists_sign_torsion_ofFaces_cut`
* `Canon.BasedChainComplex.exists_sign_torsion_ofFaces_components`
* `Canon.BasedChainComplex.exists_sign_torsion_flagTranslation`
* `Canon.BasedChainComplex.exists_sign_torsion_segmentTranslation`
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {F : Type*} [Field F]

/-- A complex of faces cut along a closed set with acyclic quotient is acyclic with the closed set,
and then its torsion is, up to sign, the product of the two torsions. -/
theorem exists_sign_torsion_ofFaces_cut {a : σ → σ → F} (ha : IsSquareZero deg a) {p : σ → Prop}
    [DecidablePred p] (hp : ∀ r s, p s → a r s ≠ 0 → p r)
    (hA : IsSquareZero (fun s : Subtype p => deg s) fun r s => a r s)
    (hB : IsSquareZero (fun s : {s // ¬p s} => deg s) fun r s => a r s)
    (hBa : (ofFaces _ _ hB).IsAcyclic) :
    ((ofFaces deg a ha).IsAcyclic ↔ (ofFaces _ _ hA).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hC : (ofFaces deg a ha).IsAcyclic) (hAa : (ofFaces _ _ hA).IsAcyclic),
        hC.torsion = ((ε : ℤ) : F) * hAa.torsion * hBa.torsion := by
  have hπ := submatrix_faceSplit ha hp hA hB
  obtain ⟨L, hL⟩ : ∃ L, (ofFaces deg a ha).length ≤ L ∧ (ofFaces _ _ hA).length ≤ L ∧
      (ofFaces _ _ hB).length ≤ L :=
    ⟨max (ofFaces deg a ha).length (max (ofFaces _ _ hA).length (ofFaces _ _ hB).length), by omega⟩
  refine ⟨isAcyclic_iff_of_quotient (C := ofFaces deg a ha) (A := ofFaces _ _ hA)
    (B := ofFaces _ _ hB) (faceSplit deg p) hπ hBa,
    extensionSign (a := (ofFaces _ _ hA).rank) (b := (ofFaces _ _ hB).rank)
      (c := (ofFaces deg a ha).rank) (faceSplit deg p) L, fun hC hAa => ?_⟩
  exact torsion_eq_extensionSign_mul (C := ofFaces deg a ha) (A := ofFaces _ _ hA)
    (B := ofFaces _ _ hB) (faceSplit deg p) hπ L hC hAa hBa hL.1 hL.2.1 hL.2.2

/-- Complexes of faces whose coefficients correspond under a bijection have the same torsion, up
to sign. -/
theorem exists_sign_torsion_ofFaces_equiv {τ : Type*} [Fintype τ] {deg' : τ → ℕ}
    {a : σ → σ → F} (ha : IsSquareZero deg a) {b : τ → τ → F} (hb : IsSquareZero deg' b)
    (φ : σ ≃ τ) (hφ : ∀ s, deg' (φ s) = deg s) (hab : ∀ r s, b (φ r) (φ s) = a r s) :
    ((ofFaces deg a ha).IsAcyclic ↔ (ofFaces deg' b hb).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hC : (ofFaces deg a ha).IsAcyclic) (hD : (ofFaces deg' b hb).IsAcyclic),
        hD.torsion = ((ε : ℤ) : F) * hC.torsion := by
  obtain ⟨h, ε, hε⟩ := exists_sign_torsion_ofFaces ha hb φ hφ (fun _ => 1)
    fun r s _ => by simp [hab]
  exact ⟨h, ε, fun hC hD => by simpa using hε hC hD⟩

/-- A complex that is a union of components, with no coefficient between two of them, is acyclic
when they are, and its torsion is then, up to sign, the product of theirs. -/
theorem exists_sign_torsion_ofFaces_components {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : σ → σ → F} (ha : IsSquareZero deg a) (q : σ → ι)
    (hq : ∀ r s, a r s ≠ 0 → q r = q s) (K : ι → F)
    (hK : ∀ j (h : IsSquareZero (fun s : {s // q s = j} => deg s) fun r s => a r s),
      ∃ (hac : (ofFaces _ _ h).IsAcyclic) (ε : ℤˣ), hac.torsion = ((ε : ℤ) : F) * K j) :
    ∃ (hac : (ofFaces deg a ha).IsAcyclic) (ε : ℤˣ),
      hac.torsion = ((ε : ℤ) : F) * ∏ j, K j := by
  suffices key : ∀ (S : Finset ι)
      (h : IsSquareZero (fun s : {s // q s ∈ S} => deg s) fun r s => a r s),
      ∃ (hac : (ofFaces _ _ h).IsAcyclic) (ε : ℤˣ),
        hac.torsion = ((ε : ℤ) : F) * ∏ j ∈ S, K j by
    have h := ha.restrict (p := fun s => q s ∈ (univ : Finset ι)) fun _ _ _ _ _ _ _ => mem_univ _
    obtain ⟨hac, ε, hε⟩ := key univ h
    obtain ⟨hiff, ε', hε'⟩ := exists_sign_torsion_ofFaces_equiv h ha
      (Equiv.subtypeUnivEquiv fun s => mem_univ (q s)) (fun _ => rfl) fun _ _ => rfl
    exact ⟨hiff.1 hac, ε' * ε, by rw [hε' hac (hiff.1 hac), hε]; push_cast; ring⟩
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro h
    have he : ∀ i, IsEmpty (Fin ((ofFaces _ _ h).rank i)) := fun i => by
      rw [show (ofFaces _ _ h).rank i = 0 from
        Fintype.card_eq_zero_iff.2 ⟨fun s => Finset.notMem_empty _ s.1.2⟩]
      infer_instance
    have hac : (ofFaces _ _ h).IsAcyclic := fun i => by
      have := he i
      infer_instance
    refine ⟨hac, 1, ?_⟩
    rw [IsAcyclic.torsion, torsion, AdaptedLifts.value]
    simp only [Units.val_one, Int.cast_one, prod_empty, mul_one]
    exact prod_eq_one fun i _ => by
      have := he i
      rw [Matrix.det_isEmpty, _root_.one_zpow]
  | insert j S hj ih =>
    intro h
    let T := {s // q s ∈ insert j S}
    have hp : ∀ r s : T, q s.1 ∈ S → a r s ≠ 0 → q r.1 ∈ S := fun r s hs h0 => hq _ _ h0 ▸ hs
    have hA := h.restrict (p := fun s : T => q s.1 ∈ S) (convex_of_closed hp).1
    have hB := h.restrict (p := fun s : T => ¬q s.1 ∈ S) (convex_of_closed hp).2
    have hj' := ha.restrict (p := fun s => q s = j) fun r t _ hr _ h0 _ => (hq r t h0).symm.trans hr
    have hS := ha.restrict (p := fun s => q s ∈ S) fun r t _ hr _ h0 _ => by
      rwa [← hq r t h0]
    let φj : {s // q s = j} ≃ {s : T // ¬q s.1 ∈ S} :=
      { toFun := fun s => ⟨⟨s.1, mem_insert.2 (.inl s.2)⟩, fun hs => hj (by
          rwa [show q s.1 = j from s.2] at hs)⟩
        invFun := fun s => ⟨s.1.1, (mem_insert.1 s.1.2).resolve_right s.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let φS : {s // q s ∈ S} ≃ {s : T // q s.1 ∈ S} :=
      { toFun := fun s => ⟨⟨s.1, mem_insert_of_mem s.2⟩, s.2⟩
        invFun := fun s => ⟨s.1.1, s.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    obtain ⟨acj, εj, tj⟩ := hK j hj'
    obtain ⟨iffj, δj, sj⟩ :=
      exists_sign_torsion_ofFaces_equiv hj' hB φj (fun _ => rfl) fun _ _ => rfl
    obtain ⟨acS, εS, tS⟩ := ih hS
    obtain ⟨iffS, δS, sS⟩ :=
      exists_sign_torsion_ofFaces_equiv hS hA φS (fun _ => rfl) fun _ _ => rfl
    obtain ⟨iff, ε, t⟩ := exists_sign_torsion_ofFaces_cut h hp hA hB (iffj.1 acj)
    refine ⟨iff.2 (iffS.1 acS), ε * δS * εS * δj * εj, ?_⟩
    rw [t (iff.2 (iffS.1 acS)) (iffS.1 acS), sS acS, sj acj, tS, tj, prod_insert hj]
    push_cast
    ring

/-- Equal coefficients give equal torsions. -/
theorem torsion_ofFaces_congr {a b : σ → σ → F} (h : a = b) {ha : IsSquareZero deg a}
    {hb : IsSquareZero deg b} (hC : (ofFaces deg a ha).IsAcyclic)
    (hD : (ofFaces deg b hb).IsAcyclic) : hC.torsion = hD.torsion := by
  subst h
  rfl

variable {G : Type*} [AddCommGroup G] (E : AddChar G Fˣ)

/-- The alternating product of the values of a character is its value at the alternating sum. -/
theorem prod_addChar_zpow (deg : σ → ℕ) (c : σ → G) :
    ∏ s, ((E (c s) : Fˣ) : F) ^ ((-1 : ℤ) ^ deg s) = E (∑ s, (-1 : ℤ) ^ deg s • c s) := by
  classical
  induction (univ : Finset σ) using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [prod_insert hj, sum_insert hj, ih, AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow,
      Units.val_mul, Units.val_zpow_eq_zpow_val]

variable {d : σ → σ → ℤ}

/-- Lifting every face `c` higher changes the exponents by the coboundary of `c` and multiplies
the torsion by the character of the alternating sum of `c`. -/
theorem torsion_ofFaces_lift (g : σ → σ → G) (c : σ → G)
    (h₀ : IsSquareZero deg (twist d fun r s => E (g r s) : σ → σ → F))
    (h₁ : IsSquareZero deg (twist d fun r s => E (g r s + c s - c r) : σ → σ → F)) :
    ((ofFaces deg _ h₀).IsAcyclic ↔ (ofFaces deg _ h₁).IsAcyclic) ∧
      ∀ (hC : (ofFaces deg _ h₀).IsAcyclic) (hD : (ofFaces deg _ h₁).IsAcyclic),
        hD.torsion = (E (∑ s, (-1 : ℤ) ^ deg s • c s) : F) * hC.torsion := by
  obtain ⟨h, hε⟩ := torsion_ofFaces_gauge h₀ h₁ (fun s => (E (c s))⁻¹) fun r s _ => by
      have : E (g r s + c s - c r) * (E (c s))⁻¹ = (E (c r))⁻¹ * E (g r s) := by
        rw [← AddChar.map_neg_eq_inv, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul,
          ← AddChar.map_add_eq_mul]
        congr 1
        abel
      simp only [twist]
      rw [mul_assoc, mul_left_comm ((((E (c r))⁻¹ : Fˣ)) : F), ← Units.val_mul, ← Units.val_mul,
        this]
  refine ⟨h, fun hC hD => ?_⟩
  rw [hε hC hD, ← prod_addChar_zpow E deg c]
  congr 1
  refine prod_congr rfl fun s _ => ?_
  rw [Units.val_inv_eq_inv_val, _root_.inv_zpow, ← _root_.zpow_neg, pow_succ, mul_neg_one, neg_neg]

/-- Lifting every face `c` higher multiplies the torsion, up to sign, by the character of the
alternating sum of `c`. -/
theorem exists_sign_torsion_ofFaces_lift (g : σ → σ → G) (c : σ → G)
    (h₀ : IsSquareZero deg (twist d fun r s => E (g r s) : σ → σ → F))
    (h₁ : IsSquareZero deg (twist d fun r s => E (g r s + c s - c r) : σ → σ → F)) :
    ((ofFaces deg _ h₀).IsAcyclic ↔ (ofFaces deg _ h₁).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hC : (ofFaces deg _ h₀).IsAcyclic) (hD : (ofFaces deg _ h₁).IsAcyclic),
        hD.torsion = ((ε : ℤ) : F) * E (∑ s, (-1 : ℤ) ^ deg s • c s) * hC.torsion :=
  ⟨(torsion_ofFaces_lift E g c h₀ h₁).1, 1, fun hC hD => by
    rw [(torsion_ofFaces_lift E g c h₀ h₁).2 hC hD, Units.val_one, Int.cast_one, _root_.one_mul]⟩

/-- Faces lifted through `c₁` against a closed set of them lifted through `c₂`, as the flags that
end off the cores lifted by their last simplices against those that start off them lifted by
their first. If each component `j` of the other faces, twisted by the exponents, has torsion `K j`
in every gauge, the torsions differ by the sign, the product of the `K j` and the character of the
exponent `Σ ± c₁ - Σ ± c₂`. -/
theorem exists_sign_torsion_flagTranslation (hd : IsSquareZero deg d) (g : σ → σ → G)
    (hg : IsCocycle d fun r s => E (g r s)) {p : σ → Prop} [DecidablePred p]
    (hp : ∀ r s, p s → d r s ≠ 0 → p r) (c₁ : σ → G) (c₂ : Subtype p → G)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : {s // ¬p s} → ι)
    (hq : ∀ r s : {s // ¬p s}, d r s ≠ 0 → q r = q s)
    (K : ι → F)
    (hK : ∀ j (c' : {s : {s // ¬p s} // q s = j} → Fˣ) (a : _ → _ → F)
      (ha : IsSquareZero (fun s : {s : {s // ¬p s} // q s = j} => deg s.1) a),
      (∀ r s, deg s.1.1 = deg r.1.1 + 1 → a r s * c' s =
        c' r * twist (fun r s : {s : {s // ¬p s} // q s = j} => d r.1 s.1)
          (fun r s => E (g r.1.1 s.1.1)) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : F) * (∏ s, (c' s : F) ^ ((-1 : ℤ) ^ (deg s.1.1 + 1))) * K j)
    (h₁ : IsSquareZero deg (twist d fun r s => E (g r s + c₁ s - c₁ r) : σ → σ → F))
    (h₂ : IsSquareZero (fun s : Subtype p => deg s)
      (twist (fun r s : Subtype p => d r s) fun r s => E (g r s + c₂ s - c₂ r) :
        Subtype p → Subtype p → F)) :
    ((ofFaces deg _ h₁).IsAcyclic ↔ (ofFaces _ _ h₂).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hR : (ofFaces deg _ h₁).IsAcyclic) (hA : (ofFaces _ _ h₂).IsAcyclic),
        hR.torsion = ((ε : ℤ) : F) *
          E (∑ s, (-1 : ℤ) ^ deg s • c₁ s - ∑ s : Subtype p, (-1 : ℤ) ^ deg s.1 • c₂ s) *
            (∏ j, K j) * hA.torsion := by
  classical
  have h0 : IsSquareZero deg (twist d fun r s => E (g r s) : σ → σ → F) := hd.twist hg
  have hne : ∀ r s, (twist d (fun r s => E (g r s)) r s : F) ≠ 0 → d r s ≠ 0 :=
    fun r s h h' => h (by simp [twist, h'])
  have hp0 : ∀ r s, p s → (twist d (fun r s => E (g r s)) r s : F) ≠ 0 → p r :=
    fun r s hs h => hp r s hs (hne r s h)
  have hA0 := h0.restrict (p := p) (convex_of_closed hp0).1
  have hB0 := h0.restrict (p := fun s => ¬p s) (convex_of_closed hp0).2
  -- the middle faces, component by component
  obtain ⟨acB, εB, tB⟩ := exists_sign_torsion_ofFaces_components hB0 q
    (fun r s h => hq r s (hne r.1 s.1 h)) K fun j hj => by
      obtain ⟨hac, ε, hε⟩ := hK j (fun _ => 1) _ hj fun r s _ => by simp [twist]
      exact ⟨hac, ε, by simpa using hε⟩
  obtain ⟨iffC, εC, tC⟩ := exists_sign_torsion_ofFaces_cut h0 hp0 hA0 hB0 acB
  obtain ⟨iff₁, ε₁, t₁⟩ := exists_sign_torsion_ofFaces_lift E g c₁ h0 h₁
  obtain ⟨iff₂, ε₂, t₂⟩ := exists_sign_torsion_ofFaces_lift (d := fun r s : Subtype p => d r s) E
    (fun r s : Subtype p => g r s) c₂ hA0 h₂
  refine ⟨iff₁.symm.trans (iffC.trans iff₂), ε₁ * εC * εB * ε₂, fun hR hA => ?_⟩
  have hC0 := iff₁.2 hR
  have hA0' := iff₂.2 hA
  have tC' : hC0.torsion = ((εC : ℤ) : F) * hA0'.torsion * acB.torsion := tC hC0 hA0'
  rw [t₁ hC0 hR, tC', t₂ hA0' hA, tB, AddChar.map_sub_eq_div]
  simp only [Units.val_mul, Units.val_div_eq_div_val]
  have hne₂ : ((E (∑ s : Subtype p, (-1 : ℤ) ^ deg s.1 • c₂ s) : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rcases Int.units_eq_one_or ε₂ with h | h <;> subst h <;>
    simp only [Units.val_neg, Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one] <;>
      field_simp

/-- The translation between flags that end off the cores, lifted along the segments from their last
simplices, and flags that start off them, lifted along those from their first, with exponents
minus the values `W` of segments between the points `b` of the flags, `β` of their last and `α`
of their first simplices. Between the lifts the weight is minus `W` of the segment of the last,
or first, simplices. If each component of the other flags, twisted by the values, has a known
torsion in every gauge, the exponent is `k₀ = -W(ξ₁) + W(ξ₂)`, the signed sums of the two families
of segments. -/
theorem exists_sign_torsion_segmentTranslation (hd : IsSquareZero deg d) {P : Type*}
    (W : P → P → G) (b : σ → P) {p : σ → Prop} [DecidablePred p]
    (hW : IsCocycle d fun r s => E (-W (b s) (b r)))
    (hp : ∀ r s, p s → d r s ≠ 0 → p r) (β : σ → P) (α : Subtype p → P)
    (hβ : ∀ r s, d r s ≠ 0 →
      W (β s) (b s) + W (b s) (b r) = W (β s) (β r) + W (β r) (b r))
    (hα : ∀ r s : Subtype p, d r s ≠ 0 →
      W (α s) (b s) + W (b s) (b r) = W (α s) (α r) + W (α r) (b r))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : {s // ¬p s} → ι)
    (hq : ∀ r s : {s // ¬p s}, d r s ≠ 0 → q r = q s)
    (K : ι → F)
    (hK : ∀ j (c' : {s : {s // ¬p s} // q s = j} → Fˣ) (a : _ → _ → F)
      (ha : IsSquareZero (fun s : {s : {s // ¬p s} // q s = j} => deg s.1) a),
      (∀ r s, deg s.1.1 = deg r.1.1 + 1 → a r s * c' s =
        c' r * twist (fun r s : {s : {s // ¬p s} // q s = j} => d r.1 s.1)
          (fun r s => E (-W (b s.1.1) (b r.1.1))) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : F) * (∏ s, (c' s : F) ^ ((-1 : ℤ) ^ (deg s.1.1 + 1))) * K j)
    (h₁ : IsSquareZero deg (twist d fun r s => E (-W (β s) (β r)) : σ → σ → F))
    (h₂ : IsSquareZero (fun s : Subtype p => deg s)
      (twist (fun r s : Subtype p => d r s) fun r s => E (-W (α s) (α r)) :
        Subtype p → Subtype p → F)) :
    ((ofFaces deg _ h₁).IsAcyclic ↔ (ofFaces _ _ h₂).IsAcyclic) ∧
      ∃ ε : ℤˣ, ∀ (hR : (ofFaces deg _ h₁).IsAcyclic) (hA : (ofFaces _ _ h₂).IsAcyclic),
        hR.torsion = ((ε : ℤ) : F) *
          E (-(∑ s, (-1 : ℤ) ^ deg s • W (β s) (b s)) +
            ∑ s : Subtype p, (-1 : ℤ) ^ deg s.1 • W (α s) (b s)) * (∏ j, K j) * hA.torsion := by
  have e₁ : (twist d fun r s => E (-W (b s) (b r) + -W (β s) (b s) - -W (β r) (b r)) :
      σ → σ → F) = twist d fun r s => E (-W (β s) (β r)) := funext fun r => funext fun s => by
    rcases eq_or_ne (d r s) 0 with h | h
    · simp [twist, h]
    · simp only [twist]
      congr 3
      rw [eq_sub_of_add_eq' (hβ r s h)]
      abel
  have e₂ : (twist (fun r s : Subtype p => d r s) fun r s : Subtype p =>
        E (-W (b s) (b r) + -W (α s) (b s) - -W (α r) (b r)) : Subtype p → Subtype p → F) =
      twist (fun r s : Subtype p => d r s) fun r s => E (-W (α s) (α r)) :=
    funext fun r => funext fun s => by
      rcases eq_or_ne (d r s) 0 with h | h
      · simp [twist, h]
      · simp only [twist]
        congr 3
        rw [eq_sub_of_add_eq' (hα r s h)]
        abel
  have h₁' : IsSquareZero deg
      (twist d fun r s => E (-W (b s) (b r) + -W (β s) (b s) - -W (β r) (b r)) : σ → σ → F) := by
    rw [e₁]; exact h₁
  have h₂' : IsSquareZero (fun s : Subtype p => deg s) (twist (fun r s : Subtype p => d r s)
      fun r s : Subtype p => E (-W (b s) (b r) + -W (α s) (b s) - -W (α r) (b r)) :
        Subtype p → Subtype p → F) := by
    rw [e₂]; exact h₂
  obtain ⟨hiff, ε, hε⟩ := exists_sign_torsion_flagTranslation E hd (fun r s => -W (b s) (b r)) hW hp
    (fun s => -W (β s) (b s)) (fun s => -W (α s) (b s)) q hq K hK h₁' h₂'
  have f₁ := ofFaces_congr h₁' h₁ e₁
  have f₂ := ofFaces_congr h₂' h₂ e₂
  refine ⟨by rw [← f₁, ← f₂]; exact hiff, ε, fun hR hA => ?_⟩
  have hR' : (ofFaces deg _ h₁').IsAcyclic := f₁ ▸ hR
  have hA' : (ofFaces _ _ h₂').IsAcyclic := f₂ ▸ hA
  rw [← torsion_ofFaces_congr e₁ hR' hR, ← torsion_ofFaces_congr e₂ hA' hA, hε hR' hA']
  simp only [smul_neg, sum_neg_distrib, sub_neg_eq_add]

end Canon.BasedChainComplex

end
