/-
Isomorphisms that compose up to sign compose exactly, once their signs are chosen.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.TransitiveLimit
import Canon.Lemmas.StatementNotions.SignedFloerLimit.Correspond

/-!
# Isomorphisms with chosen signs

Let isomorphisms between modules be given that have inverses and composites, and let only the
identity and its negative lead from a module to itself.  Then signs can be chosen for the
isomorphisms so that they form a transitive system.  Another choice gives an isomorphic module of
the system.

## Main results

* `StatementNotions.SignedFloerLimit.IsGroupoid.exists_isTransitiveSystem`: signs can be chosen.
* `StatementNotions.SignedFloerLimit.exists_equiv_compatibleFamilies`: other choices.
* `StatementNotions.SignedFloerLimit.exists_equiv_orbitRel`: the quotient of a group by the signs.
-/

open FloerAnalysis

namespace StatementNotions.SignedFloerLimit

variable {R ι : Type*} [Ring R] {A : ι → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
  {q : ∀ i j, (A i ≃ₗ[R] A j) → Prop} {Φ Φ' : ∀ i j, A i ≃ₗ[R] A j}

/-- **Signs can be chosen**: let isomorphisms with their inverses and composites join any two of the
modules, and let only the identity and its negative lead from a module to itself.  Then some of them
form a transitive system, and the others are the negatives of these. -/
theorem IsGroupoid.exists_isTransitiveSystem (hq : IsGroupoid q) (hj : ∀ i j, ∃ F, q i j F)
    (hl : ∀ {i F}, q i i F → F = .refl R _ ∨ F = .neg R) :
    ∃ Φ : ∀ i j, A i ≃ₗ[R] A j, IsTransitiveSystem Φ ∧ (∀ i j, q i j (Φ i j)) ∧
      ∀ {i j F}, q i j F → F = Φ i j ∨ F = (Φ i j).trans (.neg R) := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨h.elim, ⟨h.elim, h.elim⟩, h.elim, fun {i} => (h.false i).elim⟩
  choose E hE using hj i₀
  refine ⟨fun i j => (E i).symm.trans (E j), ⟨fun i => LinearEquiv.symm_trans_self _,
    fun i j k => LinearEquiv.ext fun x => by simp⟩, fun i j => hq.trans (hq.symm (hE i)) (hE j),
    fun {i j F} hF => ?_⟩
  refine (hl (hq.trans (hq.trans (hE i) hF) (hq.symm (hE j)))).imp (fun h => ?_) fun h => ?_ <;>
  · refine LinearEquiv.ext fun x => ?_
    simpa [LinearEquiv.symm_apply_eq] using LinearEquiv.congr_fun h ((E i).symm x)

/-- **Other choices of the signs** give the same module: transitive systems that agree up to signs
have isomorphic modules, by an isomorphism that keeps the members of the families up to signs. -/
theorem exists_equiv_compatibleFamilies (hΦ : IsTransitiveSystem Φ) (hΦ' : IsTransitiveSystem Φ')
    (h : ∀ i j, Φ' i j = Φ i j ∨ Φ' i j = (Φ i j).trans (.neg R)) :
    ∃ e : compatibleFamilies Φ ≃ₗ[R] compatibleFamilies Φ',
      ∀ i, (∀ a, (e a).1 i = a.1 i) ∨ ∀ a, (e a).1 i = -a.1 i := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have key : ∀ Ψ : ∀ i j, A i ≃ₗ[R] A j, Subsingleton (compatibleFamilies Ψ) := fun Ψ =>
      ⟨fun a b => Subtype.ext (funext hι.elim)⟩
    have := key Φ
    have := key Φ'
    exact ⟨0, hι.elim⟩
  let ev : ∀ {Ψ : ∀ i j, A i ≃ₗ[R] A j}, IsTransitiveSystem Ψ → compatibleFamilies Ψ ≃ₗ[R] A i₀ :=
    fun {Ψ} hΨ => .ofBijective (LinearMap.proj i₀ ∘ₗ (compatibleFamilies Ψ).subtype)
      (hΨ.bijective_compatibleFamilies_apply i₀)
  refine ⟨(ev hΦ).trans (ev hΦ').symm, fun i => ?_⟩
  have key : ∀ a, (((ev hΦ).trans (ev hΦ').symm) a).1 i = Φ' i₀ i (a.1 i₀) := fun a =>
    ((((ev hΦ).trans (ev hΦ').symm) a).2 i₀ i).symm.trans
      (congrArg (Φ' i₀ i) ((ev hΦ').apply_symm_apply (ev hΦ a)))
  refine (h i₀ i).imp (fun h a => ?_) fun h a => ?_ <;>
  · rw [key, h]
    simp [a.2 i₀ i]

/-- **The quotient by the signs**: a map of a group onto a set that has the same value at two
elements exactly when they are equal or opposite makes the set the quotient of the group by `±1`. -/
theorem exists_equiv_orbitRel {M P : Type*} [AddCommGroup M] {g : M → P}
    (hg : Function.Surjective g) (h : ∀ x y, g x = g y ↔ y = x ∨ y = -x) :
    ∃ e : MulAction.orbitRel.Quotient ℤˣ M ≃ P, ∀ x, e ⟦x⟧ = g x := by
  have key : ∀ x y : M, MulAction.orbitRel ℤˣ M x y ↔ g x = g y := fun x y => by
    rw [h, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨u, rfl⟩
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      exacts [⟨1, one_smul _ _⟩, ⟨-1, by simp⟩]
  refine ⟨.ofBijective (Quotient.lift g fun x y hxy => (key x y).1 hxy) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨x⟩ ⟨y⟩ hxy
    exact Quotient.sound ((key x y).2 hxy)
  · exact fun p => (hg p).imp' (Quotient.mk _) fun _ => id

end StatementNotions.SignedFloerLimit
