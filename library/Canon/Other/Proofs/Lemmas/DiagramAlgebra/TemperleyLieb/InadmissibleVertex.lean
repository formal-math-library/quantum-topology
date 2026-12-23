import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.FusionRules

/-!
# An inadmissible vertex is negligible

Three bundles of `a`, `b`, `c` strands carrying Jones–Wenzl idempotents meet in a negligible
morphism when the truncated Clebsch–Gordan coefficient vanishes. As each idempotent is the
identity up to diagrams with a turn, every matching of the three bundles is negligible up to
matchings with a turn inside one bundle.

## Main definitions

* `Canon.PlanarMatching.HasGroupTurn`, `Canon.PlanarMatching.HasTopTurn`

## Main results

* `Canon.TL.isNegligible_vertex`
* `Canon.TL.exists_isNegligible_sub_mem`
-/

noncomputable section

universe u

namespace Canon

open Function Sum

namespace PlanarMatching

variable {a b c : ℕ}

/-- Two neighbours among the bottom points, among the first `a` top points or among the last `b`
top points are joined. -/
def HasGroupTurn (a b : ℕ) {c : ℕ} (D : PlanarMatching c (a + b)) : Prop :=
  (∃ i i' : Fin c, (i' : ℕ) = i + 1 ∧ D.partner (inl i) = inl i') ∨
    (∃ j j' : Fin a, (j' : ℕ) = j + 1 ∧
      D.partner (inr (Fin.castAdd b j)) = inr (Fin.castAdd b j')) ∨
    ∃ j j' : Fin b, (j' : ℕ) = j + 1 ∧
      D.partner (inr (Fin.natAdd a j)) = inr (Fin.natAdd a j')

variable {n m k : ℕ}

/-- Two neighbours among the first `a` or among the last `b` top points are joined, or more than
`2 * i` top points are joined to top points. -/
def HasTopTurn (a b i : ℕ) {n : ℕ} (D : PlanarMatching n (a + b)) : Prop :=
  (∃ j j' : Fin a, (j' : ℕ) = j + 1 ∧
      D.partner (inr (Fin.castAdd b j)) = inr (Fin.castAdd b j')) ∨
    (∃ j j' : Fin b, (j' : ℕ) = j + 1 ∧
      D.partner (inr (Fin.natAdd a j)) = inr (Fin.natAdd a j')) ∨
    2 * i < (Finset.univ.filter fun j => ∃ j', D.partner (inr j) = inr j').card

/-- An arc with both ends on the top line of the upper diagram is one of the stack. -/
theorem comp_partner_inr_of_eq (D : PlanarMatching n m) (E : PlanarMatching m k) {j j' : Fin k}
    (h : E.partner (inr j) = inr j') : (D.comp E).partner (inr j) = inr j' := by
  refine (stackPartner_eq_iff D E).2 ⟨fun e => E.partner_ne (inr j) (h.trans ?_), ?_⟩
  · rw [inr.inj e]
  · have := stackSetoid_rel_upper D E (inr j)
    rwa [h] at this

/-- An arc with both ends on the bottom line of the lower diagram is one of the stack. -/
theorem comp_partner_inl_of_eq (D : PlanarMatching n m) (E : PlanarMatching m k) {i i' : Fin n}
    (h : D.partner (inl i) = inl i') : (D.comp E).partner (inl i) = inl i' := by
  refine (stackPartner_eq_iff D E).2 ⟨fun e => D.partner_ne (inl i) (h.trans ?_), ?_⟩
  · rw [inl.inj e]
  · have := stackSetoid_rel_lower D E (inl i)
    rwa [h] at this

/-- A stack on top of a bundle with a turn has one. -/
theorem hasGroupTurn_comp_left {H : PlanarMatching c c} (h : H ≠ PlanarMatching.id c)
    (D : PlanarMatching c (a + b)) : (H.comp D).HasGroupTurn a b := by
  obtain ⟨i, i', hii, hi⟩ := exists_adjacent_of_ne_id H h
  exact .inl ⟨i, i', hii, comp_partner_inl_of_eq H D hi⟩

/-- A stack below two bundles one of which has a turn has one. -/
theorem hasGroupTurn_comp_tensor (D : PlanarMatching c (a + b)) {F : PlanarMatching a a}
    {G : PlanarMatching b b} (h : F ≠ PlanarMatching.id a ∨ G ≠ PlanarMatching.id b) :
    (D.comp (F.tensor G)).HasGroupTurn a b := by
  rcases h with h | h <;> obtain ⟨j, j', hjj, hj⟩ := exists_adjacent_top_of_ne_id _ h
  · refine .inr (.inl ⟨j, j', hjj, comp_partner_inr_of_eq _ _ ?_⟩)
    have := tensor_partner F G (inl (inr j))
    rw [Sum.map_inl, hj] at this
    exact this
  · refine .inr (.inr ⟨j, j', hjj, comp_partner_inr_of_eq _ _ ?_⟩)
    have := tensor_partner F G (inr (inr j))
    rw [Sum.map_inr, hj] at this
    exact this

/-- Below a matching with a turn in a group, anything leaves a turn on the top line. -/
theorem hasTopTurn_comp (D : PlanarMatching n c) {X : PlanarMatching c (a + b)} {i : ℕ}
    (hN : c + 2 * i = a + b) (hX : X.HasGroupTurn a b) : (D.comp X).HasTopTurn a b i := by
  classical
  rcases hX with ⟨u, u', huu, hu⟩ | ⟨j, j', hjj, hj⟩ | ⟨j, j', hjj, hj⟩
  · refine .inr (.inr ?_)
    set S := Finset.univ.filter fun j => ∃ j', X.partner (inr j) = inr j'
    have hsub : S ⊆ Finset.univ.filter fun j => ∃ j', (D.comp X).partner (inr j) = inr j' := by
      intro j hj
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      obtain ⟨j', hj'⟩ := hj
      exact ⟨j', comp_partner_inr_of_eq D X hj'⟩
    have hle : Sᶜ.card ≤ ((Finset.univ : Finset (Fin c)).erase u |>.erase u').card := by
      have hdown : ∀ j ∈ Sᶜ, ∃ v, X.partner (inr j) = inl v := fun j hj => by
        simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_exists] at hj
        rcases h : X.partner (inr j) with v | j'
        exacts [⟨v, rfl⟩, absurd h (hj j')]
      choose g hg using hdown
      refine Finset.card_le_card_of_injOn (fun j => if h : j ∈ Sᶜ then g j h else u)
        (fun j hj => ?_) fun j hj j₂ hj₂ e => ?_
      · rw [Finset.mem_coe] at hj
        simp only [dif_pos hj, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
        constructor <;> intro e <;> have h' := congrArg X.partner (hg j hj) <;>
          rw [partner_partner, e] at h'
        · rw [← hu, partner_partner] at h'
          exact inl_ne_inr h'.symm
        · rw [hu] at h'
          exact inl_ne_inr h'.symm
      · rw [Finset.mem_coe] at hj hj₂
        simp only [dif_pos hj, dif_pos hj₂] at e
        exact inr_injective (X.partner_involutive.injective
          ((hg j hj).trans ((congrArg inl e).trans (hg j₂ hj₂).symm)))
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem
      (by simp [Fin.ext_iff]; omega), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin] at hle
    have := Finset.card_le_card hsub
    have := u'.isLt
    omega
  · exact .inl ⟨j, j', hjj, comp_partner_inr_of_eq D X hj⟩
  · exact .inr (.inl ⟨j, j', hjj, comp_partner_inr_of_eq D X hj⟩)

end PlanarMatching

namespace TL

open CategoryTheory CategoryTheory.Idempotents Module Polynomial MonoidalCategory

section Ring

variable {R : Type u} [CommRing R] {δ : R} {n : ℕ}

/-- An element is its coefficient of the identity up to the other diagrams. -/
theorem sub_idCoeff_smul_mem (y : TemperleyLieb δ n) :
    y - idCoeff y • 1 ∈ Submodule.span R
      (diagram δ '' {D : PlanarMatching n n | D ≠ PlanarMatching.id n}) := by
  classical
  induction y using hom_induction with
  | h0 => simp
  | hadd f g hf hg =>
    rw [show idCoeff (f + g) = idCoeff f + idCoeff g from map_add _ _ _, add_smul,
      add_sub_add_comm]
    exact Submodule.add_mem _ hf hg
  | hsingle D r =>
    rw [show idCoeff (r • diagram δ D) = r • idCoeff (diagram δ D) from map_smul _ _ _,
      smul_assoc, ← smul_sub, idCoeff_diagram]
    refine Submodule.smul_mem _ _ ?_
    split_ifs with h
    · rw [h, one_smul, show diagram δ (PlanarMatching.id n) = (1 : TemperleyLieb δ n) from rfl,
        sub_self]
      exact Submodule.zero_mem _
    · rw [zero_smul, sub_zero]
      exact Submodule.subset_span ⟨D, h, rfl⟩

variable {a b c : ℕ}

variable (δ) in
/-- The combinations of matchings with a turn inside a group. -/
def turnSpan (a b c : ℕ) : Submodule R (TLCat.of δ c ⟶ TLCat.of δ (a + b)) :=
  Submodule.span R (diagram δ '' {D | D.HasGroupTurn a b})

/-- Diagrams below with a turn in the bottom group. -/
theorem comp_mem_turnSpan {y : TLCat.of δ c ⟶ TLCat.of δ c}
    (hy : y ∈ Submodule.span R
      (diagram δ '' {H : PlanarMatching c c | H ≠ PlanarMatching.id c}))
    (f : TLCat.of δ c ⟶ TLCat.of δ (a + b)) : y ≫ f ∈ turnSpan δ a b c := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨H, hH, rfl⟩ := h
    induction f using hom_induction with
    | h0 => simp
    | hadd f g hf hg => rw [Preadditive.comp_add]; exact Submodule.add_mem _ hf hg
    | hsingle D r =>
      rw [Linear.comp_smul, diagram_comp, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, PlanarMatching.hasGroupTurn_comp_left hH D, rfl⟩)
  | zero => simp
  | add y y' _ _ h h' => rw [Preadditive.add_comp]; exact Submodule.add_mem _ h h'
  | smul r y _ h => rw [Linear.smul_comp]; exact Submodule.smul_mem _ r h

/-- Diagrams above with a turn in a top group. -/
theorem diagram_comp_tensorHom_mem_turnSpan (D : PlanarMatching c (a + b))
    {y : TLCat.of δ a ⟶ TLCat.of δ a} {z : TLCat.of δ b ⟶ TLCat.of δ b}
    (h : y ∈ Submodule.span R (diagram δ '' {F : PlanarMatching a a | F ≠ PlanarMatching.id a}) ∨
      z ∈ Submodule.span R (diagram δ '' {G : PlanarMatching b b | G ≠ PlanarMatching.id b})) :
    diagram δ D ≫ tensorHom δ y z ∈ turnSpan δ a b c := by
  have key : ∀ {F G}, (F ≠ PlanarMatching.id a ∨ G ≠ PlanarMatching.id b) →
      diagram δ D ≫ tensorHom δ (diagram δ F) (diagram δ G) ∈ turnSpan δ a b c := fun h => by
    rw [tensorHom_diagram, diagram_comp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, PlanarMatching.hasGroupTurn_comp_tensor D h, rfl⟩)
  rcases h with hy | hz
  · induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨F, hF, rfl⟩ := h
      induction z using hom_induction with
      | h0 => simp [tensorHom_zero]
      | hadd f g hf hg =>
        rw [tensorHom_add, Preadditive.comp_add]
        exact Submodule.add_mem _ hf hg
      | hsingle G r =>
        rw [tensorHom_smul, Linear.comp_smul]
        exact Submodule.smul_mem _ _ (key (.inl hF))
    | zero => simp [zero_tensorHom]
    | add y y' _ _ h h' =>
      rw [add_tensorHom, Preadditive.comp_add]
      exact Submodule.add_mem _ h h'
    | smul r y _ h => rw [smul_tensorHom, Linear.comp_smul]; exact Submodule.smul_mem _ r h
  · induction hz using Submodule.span_induction with
    | mem z h =>
      obtain ⟨G, hG, rfl⟩ := h
      induction y using hom_induction with
      | h0 => simp [zero_tensorHom]
      | hadd f g hf hg =>
        rw [add_tensorHom, Preadditive.comp_add]
        exact Submodule.add_mem _ hf hg
      | hsingle F r =>
        rw [smul_tensorHom, Linear.comp_smul]
        exact Submodule.smul_mem _ _ (key (.inr hG))
    | zero => simp [tensorHom_zero]
    | add z z' _ _ h h' =>
      rw [tensorHom_add, Preadditive.comp_add]
      exact Submodule.add_mem _ h h'
    | smul r z _ h => rw [tensorHom_smul, Linear.comp_smul]; exact Submodule.smul_mem _ r h

/-- Between three elements with identity coefficient one a diagram changes only by matchings with
a turn. -/
theorem comp_comp_sub_mem_turnSpan (D : PlanarMatching c (a + b)) (x : TemperleyLieb δ c)
    (y : TemperleyLieb δ a) (z : TemperleyLieb δ b) (hx : idCoeff x = 1) (hy : idCoeff y = 1)
    (hz : idCoeff z = 1) :
    x.asHom ≫ diagram δ D ≫ tensorHom δ y.asHom z.asHom - diagram δ D ∈ turnSpan δ a b c := by
  have hx' := sub_idCoeff_smul_mem x
  have hy' := sub_idCoeff_smul_mem y
  have hz' := sub_idCoeff_smul_mem z
  rw [hx, one_smul] at hx'
  rw [hy, one_smul] at hy'
  rw [hz, one_smul] at hz'
  have e : x.asHom ≫ diagram δ D ≫ tensorHom δ y.asHom z.asHom - diagram δ D =
      (x.asHom - 𝟙 _) ≫ diagram δ D ≫ tensorHom δ y.asHom z.asHom +
        (diagram δ D ≫ tensorHom δ (y.asHom - 𝟙 _) z.asHom +
          diagram δ D ≫ tensorHom δ (𝟙 _) (z.asHom - 𝟙 _)) := by
    rw [Preadditive.sub_comp, Category.id_comp, sub_tensorHom, tensorHom_sub, tensorHom_id_id,
      Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id]
    abel
  rw [e]
  exact Submodule.add_mem _ (comp_mem_turnSpan hx' _) (Submodule.add_mem _
    (diagram_comp_tensorHom_mem_turnSpan D (.inl hy'))
    (diagram_comp_tensorHom_mem_turnSpan D (.inr hz')))

end Ring

variable {K : Type u} [Field K] {δ : K} {k : ℕ}
  (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Chebyshev.S K j).eval δ ≠ 0)
  (h0 : (Chebyshev.S K (k + 1 : ℕ)).eval δ = 0) {a b c : ℕ} (hk : 1 ≤ k) (ha : a ≤ k) (hb : b ≤ k)
  (hc : c ≤ k) (habc : truncatedCG k a b c = 0)
include hu h0 hk ha hb hc habc

/-- **An inadmissible vertex is negligible.** -/
theorem isNegligible_vertex (f : TLCat.of δ c ⟶ TLCat.of δ (a + b)) :
    IsNegligible ((jonesWenzl δ c).asHom ≫ f ≫
      tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom) := by
  classical
  let P : ℕ → Karoubi (TLCat δ) := fun j =>
    if hj : j ≤ k + 1 then idempotentObj (jonesWenzl δ j)
      (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem
    else (toKaroubi (TLCat δ)).obj (TLCat.of δ j)
  have hP : ∀ (j : ℕ) (hj : j ≤ k + 1), P j = idempotentObj (jonesWenzl δ j)
      (isJonesWenzl_jonesWenzl_of_le hu hj).isIdempotentElem := fun j hj => dif_pos hj
  have fam := isSplittingFamily_semisimplification_jonesWenzl hu h0 hP
  have hdim := finrank_hom_tensor hu h0 hP hk ha b hb c hc
  rw [habc] at hdim
  have : Module.Finite K ((imageFunctor δ).obj (P c) ⟶ (imageFunctor δ).obj (P a ⊗ P b)) :=
    fam.finite_hom ⟨c, by omega⟩ _
  have hsub : Subsingleton ((imageFunctor δ).obj (P c) ⟶ (imageFunctor δ).obj (P a ⊗ P b)) :=
    Module.finrank_zero_iff.1 hdim
  rw [hP a (by omega), hP b (by omega), hP c (by omega)] at hsub
  have hci : (jonesWenzl δ c).asHom ≫ (jonesWenzl δ c).asHom = (jonesWenzl δ c).asHom :=
    (isJonesWenzl_jonesWenzl_of_le hu (by omega)).isIdempotentElem
  have hai : (jonesWenzl δ a).asHom ≫ (jonesWenzl δ a).asHom = (jonesWenzl δ a).asHom :=
    (isJonesWenzl_jonesWenzl_of_le hu (by omega)).isIdempotentElem
  have hbi : (jonesWenzl δ b).asHom ≫ (jonesWenzl δ b).asHom = (jonesWenzl δ b).asHom :=
    (isJonesWenzl_jonesWenzl_of_le hu (by omega)).isIdempotentElem
  let g : idempotentObj (jonesWenzl δ c)
      (isJonesWenzl_jonesWenzl_of_le hu (by omega)).isIdempotentElem ⟶
    idempotentObj (jonesWenzl δ a)
      (isJonesWenzl_jonesWenzl_of_le hu (by omega)).isIdempotentElem ⊗
        idempotentObj (jonesWenzl δ b)
          (isJonesWenzl_jonesWenzl_of_le hu (by omega)).isIdempotentElem :=
    ⟨(jonesWenzl δ c).asHom ≫ f ≫ tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom, by
      show (jonesWenzl δ c).asHom ≫
          ((jonesWenzl δ c).asHom ≫ f ≫
            tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom) ≫
          tensorHom δ (jonesWenzl δ a).asHom (jonesWenzl δ b).asHom = _
      simp only [Category.assoc, tensorHom_comp, hai, hbi]
      rw [← Category.assoc, hci]
      rfl⟩
  exact (imageFunctor_map_eq_zero_iff g).1 (Subsingleton.elim _ _)

/-- Every matching at an inadmissible vertex is negligible up to matchings with a turn. -/
theorem exists_isNegligible_sub_mem (D : PlanarMatching c (a + b)) :
    ∃ z, IsNegligible z ∧ z - diagram δ D ∈ turnSpan δ a b c :=
  ⟨_, isNegligible_vertex hu h0 hk ha hb hc habc (diagram δ D),
    comp_comp_sub_mem_turnSpan D _ _ _
      (isJonesWenzl_jonesWenzl_of_le hu (by omega)).idCoeff_eq_one
      (isJonesWenzl_jonesWenzl_of_le hu (by omega)).idCoeff_eq_one
      (isJonesWenzl_jonesWenzl_of_le hu (by omega)).idCoeff_eq_one⟩

end TL

end Canon
