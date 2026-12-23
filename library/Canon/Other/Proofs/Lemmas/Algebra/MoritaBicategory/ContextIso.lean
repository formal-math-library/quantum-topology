import Canon.Other.Proofs.Algebra.MoritaBicategory.Transfer

/-!
# Isomorphisms of Morita contexts from maps of their bimodules

A bijective bimodule map between the bimodules of two contexts extends to exactly one isomorphism
of contexts, and an isomorphism of contexts is determined by either of its components.
-/

open CategoryTheory Bicategory

universe u

namespace Canon.Alg2

variable {k : Type u} [CommRing k] {A B : Alg2 k} {e e' : A ≌ B}

/-- An element of the inverse's bimodule is determined by its pairings with the bimodule. -/
lemma eq_of_counitPairing_left (e : A ≌ B) {x x' : space e.inv}
    (h : ∀ p, counitPairing e p x = counitPairing e p x') : x = x' := by
  have key : ∀ a : A, lact e.inv a x = lact e.inv a x' := fun a => by
    induction a using unitPairing_induction e with
    | zero => simp
    | pairing n m => rw [pairing_assoc', pairing_assoc', h]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  simpa using key 1

/-- An element of the bimodule is determined by its pairings with the inverse's bimodule. -/
lemma eq_of_counitPairing_right (e : A ≌ B) {p p' : space e.hom}
    (h : ∀ x, counitPairing e p x = counitPairing e p' x) : p = p' := by
  have key : ∀ a : A, ract e.hom p a = ract e.hom p' a := fun a => by
    induction a using unitPairing_induction e with
    | zero => simp
    | pairing n m => rw [← pairing_assoc, ← pairing_assoc, h]
    | add a b ha hb => simp only [map_add, ha, hb]
  simpa using key 1

/-- A bijective map of bimodules has one adjoint map between the inverse bimodules. -/
lemma exists_counitPairing_eq (φ : e.hom ⟶ e'.hom) (hφ : Function.Surjective (app φ))
    (n : space e.inv) :
    ∃ x : space e'.inv, ∀ p, counitPairing e' (app φ p) x = counitPairing e p n := by
  suffices h : ∀ b : B, ∃ x : space e'.inv,
      ∀ p, counitPairing e' (app φ p) x = counitPairing e p n * b by
    simpa using h 1
  intro b
  induction b using counitPairing_induction e' with
  | zero => exact ⟨0, fun p => by simp⟩
  | pairing m y =>
    obtain ⟨p₀, rfl⟩ := hφ m
    refine ⟨lact e'.inv (unitPairing e n p₀) y, fun p => ?_⟩
    rw [← counitPairing_balance, ← app_ract, ← pairing_assoc, app_lact, counitPairing_lact]
  | add b c hb hc =>
    obtain ⟨x, hx⟩ := hb
    obtain ⟨x', hx'⟩ := hc
    exact ⟨x + x', fun p => by rw [map_add, hx, hx', mul_add]⟩

/-- The adjoint of a bijective map of bimodules, as a linear map. -/
noncomputable def adjointMap (φ : e.hom ⟶ e'.hom) (hφ : Function.Surjective (app φ)) :
    space e.inv →ₗ[k] space e'.inv where
  toFun n := (exists_counitPairing_eq φ hφ n).choose
  map_add' n n' := eq_of_counitPairing_left e' fun p' => by
    obtain ⟨p, rfl⟩ := hφ p'
    rw [map_add, (exists_counitPairing_eq φ hφ _).choose_spec,
      (exists_counitPairing_eq φ hφ _).choose_spec,
      (exists_counitPairing_eq φ hφ _).choose_spec, map_add]
  map_smul' c n := eq_of_counitPairing_left e' fun p' => by
    obtain ⟨p, rfl⟩ := hφ p'
    rw [map_smul, (exists_counitPairing_eq φ hφ _).choose_spec,
      RingHom.id_apply, map_smul, (exists_counitPairing_eq φ hφ _).choose_spec]

/-- The adjoint preserves the pairing. -/
lemma counitPairing_adjointMap (φ : e.hom ⟶ e'.hom) (hφ : Function.Surjective (app φ))
    (p : space e.hom) (n : space e.inv) :
    counitPairing e' (app φ p) (adjointMap φ hφ n) = counitPairing e p n :=
  (exists_counitPairing_eq φ hφ n).choose_spec p

/-- The adjoint of a bijective map of bimodules is bijective. -/
lemma bijective_adjointMap (φ : e.hom ⟶ e'.hom) (hφ : Function.Bijective (app φ)) :
    Function.Bijective (adjointMap φ hφ.2) := by
  constructor
  · intro n n' h
    refine eq_of_counitPairing_left e fun p => ?_
    rw [← counitPairing_adjointMap φ hφ.2 p n, ← counitPairing_adjointMap φ hφ.2 p n', h]
  · intro x
    suffices h : ∀ b : B, ∃ n, ∀ p, counitPairing e p n = counitPairing e' (app φ p) x * b by
      obtain ⟨n, hn⟩ := h 1
      refine ⟨n, eq_of_counitPairing_left e' fun p' => ?_⟩
      obtain ⟨p, rfl⟩ := hφ.2 p'
      rw [counitPairing_adjointMap, hn, mul_one]
    intro b
    induction b using counitPairing_induction e with
    | zero => exact ⟨0, fun p => by simp⟩
    | pairing p₀ y =>
      refine ⟨lact e.inv (unitPairing e' x (app φ p₀)) y, fun p => ?_⟩
      have h : ract e.hom p (unitPairing e' x (app φ p₀)) =
          lact e.hom (counitPairing e' (app φ p) x) p₀ := hφ.1 (by
        rw [app_ract, app_lact, pairing_assoc])
      rw [← counitPairing_balance, h, counitPairing_lact]
    | add b c hb hc =>
      obtain ⟨n, hn⟩ := hb
      obtain ⟨n', hn'⟩ := hc
      exact ⟨n + n', fun p => by rw [map_add, hn, hn', mul_add]⟩

/-- A bijective map of bimodules is part of an isomorphism of contexts. -/
theorem exists_equivalenceIso_of_bijective (φ : e.hom ⟶ e'.hom)
    (hφ : Function.Bijective (app φ)) : ∃ α : EquivalenceIso e e', α.homIso.hom = φ := by
  refine ⟨equivalenceIsoOfPairing
    (isoMk (LinearEquiv.ofBijective (app φ) hφ) (fun b p => app_lact φ b p)
      (fun p a => app_ract φ p a))
    (isoMk (LinearEquiv.ofBijective (adjointMap φ hφ.2) (bijective_adjointMap φ hφ))
      (fun a n => eq_of_counitPairing_left e' fun p' => ?_)
      (fun n b => eq_of_counitPairing_left e' fun p' => ?_))
    fun p n => counitPairing_adjointMap φ hφ.2 p n, hom₂_ext fun p => rfl⟩
  · obtain ⟨p, rfl⟩ := hφ.2 p'
    simp only [LinearEquiv.ofBijective_apply]
    rw [counitPairing_adjointMap, ← counitPairing_balance, ← counitPairing_balance, ← app_ract,
      counitPairing_adjointMap]
  · obtain ⟨p, rfl⟩ := hφ.2 p'
    simp only [LinearEquiv.ofBijective_apply]
    rw [counitPairing_adjointMap, counitPairing_ract, counitPairing_ract, counitPairing_adjointMap]

/-- An isomorphism of contexts is determined by its map of the inverse bimodules. -/
lemma equivalenceIso_ext_inv {α β : EquivalenceIso e e'}
    (h : ∀ n, app α.invIso.hom n = app β.invIso.hom n) : α = β := by
  refine equivalenceIso_ext (fun p => eq_of_counitPairing_right e' fun x' => ?_) h
  obtain ⟨x, rfl⟩ : ∃ x, app α.invIso.hom x = x' :=
    ⟨app α.invIso.inv x', app_hom_app_inv α.invIso x'⟩
  rw [counitPairing_equivalenceIso, h, counitPairing_equivalenceIso]

variable {f f' : A ≌ B} {s : A ≌ opp A}

/-- `transferCongr` changes the outer factors of the inverse. -/
lemma app_transferCongr_invIso (α : EquivalenceIso f f') (y : space f.hom) (n : space s.inv)
    (x : space f.hom) :
    app (transferCongr α s).invIso.hom (transferMkInv f s y n x) =
      transferMkInv f' s (app α.homIso.hom y) n (app α.homIso.hom x) := by
  refine (congrArg (app ((symmIso (opContextIso α)).whiskerLeft
    (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)).invIso.hom)
      ((app_whiskerRight_invIso ((symmIso α).whiskerRight s)
        (AdjointEquivalence.symm (opContext f)) (cmk s.inv f.hom y n) (opElt f.hom x)).trans
      (congrArg (fun w => transMkInv (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)
        (AdjointEquivalence.symm (opContext f)) w (opElt f.hom x))
          (app_whiskerRight_invIso (symmIso α) s y n)))).trans ?_
  refine (app_whiskerLeft_invIso (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)
    (symmIso (opContextIso α)) _ (opElt f.hom x)).trans ?_
  exact congrArg (transMkInv (AdjointEquivalence.trans (AdjointEquivalence.symm f') s)
    (AdjointEquivalence.symm (opContext f'))
      (transMkInv (AdjointEquivalence.symm f') s (app α.homIso.hom y) n))
    (app_opMap α.homIso.hom x)

end Canon.Alg2
