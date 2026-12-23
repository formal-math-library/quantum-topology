import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Specialisation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TorusFaces

/-!
# The torsion of faces cut along a family of cycles

Let finitely many crossing exponents twist graded faces, each vanishing off the boundary of its
closed set of faces. Deform the twisted complex by weights over a ring with an embedding in a
field such that over the field every closed set is acyclic. Then over the field the torsion does
not depend on the parameters, and so neither does it where the undeformed complex is acyclic.

## Main results

* `Canon.BasedChainComplex.exists_torsion_ofFaces_eq_of_closed`
* `Canon.BasedChainComplex.torsion_eq_of_specialisation`
* `Canon.BasedChainComplex.exists_torsion_ofFaces_eq_of_cycles`
-/

noncomputable section

open Finset

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {F K : Type*} [Field F] [Field K]

/-- Coefficients that agree inside and outside an acyclic closed set of faces have one torsion. -/
theorem exists_torsion_ofFaces_eq_of_closed {a b : σ → σ → F} (ha : IsSquareZero deg a)
    (hb : IsSquareZero deg b) {p : σ → Prop} [DecidablePred p]
    (hpa : ∀ r s, p s → a r s ≠ 0 → p r) (hpb : ∀ r s, p s → b r s ≠ 0 → p r)
    (hab : ∀ r s, (p r ↔ p s) → a r s = b r s)
    (hA : ∀ h : IsSquareZero (fun s : Subtype p => deg s) fun r s => a r.1 s.1,
      (ofFaces _ _ h).IsAcyclic)
    (hC : (ofFaces deg a ha).IsAcyclic) :
    ∃ h : (ofFaces deg b hb).IsAcyclic, h.torsion = hC.torsion := by
  classical
  have hc : IsSquareZero deg fun r s => (a r s, b r s) := fun r s h =>
    Prod.ext (by simpa [Prod.fst_sum] using ha r s h) (by simpa [Prod.snd_sum] using hb r s h)
  have hpc : ∀ r s, p s → (a r s, b r s) ≠ 0 → p r := fun r s hs h =>
    (not_and_or.1 fun h' => h (Prod.ext h'.1 h'.2)).elim (hpa r s hs) (hpb r s hs)
  have hA' := hc.restrict (p := p) (convex_of_closed hpc).1
  have hB' := hc.restrict (p := fun s => ¬p s) (convex_of_closed hpc).2
  exact exists_torsion_eq_of_sub (C := ofFaces deg _ hc) (A := ofFaces _ _ hA')
    (B := ofFaces _ _ hB') (faceSplit deg p) (submatrix_faceSplit hc hpc hA' hB')
    (RingHom.fst F F) (RingHom.snd F F)
    (fun i k j => hab _ _ (iff_of_true (Subtype.prop _) (Subtype.prop _)))
    (fun i k j => hab _ _ (iff_of_false
      (faceEquiv (fun s : {s // ¬p s} => deg s) i k).1.2
      (faceEquiv (fun s : {s // ¬p s} => deg s) (i + 1) j).1.2))
    (hA (hA'.map (RingHom.fst F F))) hC

/-- Complexes with equal torsions over a field in which the ring embeds have equal torsions in
every field where both are acyclic. -/
theorem torsion_eq_of_specialisation {R : Type*} [CommRing R] {C C' : BasedChainComplex R}
    (f : R →+* F) (g : R →+* K) (hg : Function.Injective g) (hf : (C.baseChange f).IsAcyclic)
    (hf' : (C'.baseChange f).IsAcyclic)
    (h : ∀ (h : (C.baseChange g).IsAcyclic) (h' : (C'.baseChange g).IsAcyclic),
      h.torsion = h'.torsion) :
    hf.torsion = hf'.torsion := by
  obtain ⟨hC, a, b, -, hb, hfa, hga⟩ := C.exists_torsion_baseChange_eq_div f g hg hf
  obtain ⟨hC', a', b', -, hb', hfa', hga'⟩ := C'.exists_torsion_baseChange_eq_div f g hg hf'
  have key : a * b' = a' * b := hg (by rw [map_mul, map_mul, ← hga, ← hga', h hC hC']; ring)
  have key' := congrArg f key
  rw [map_mul, map_mul, ← hfa, ← hfa'] at key'
  exact mul_right_cancel₀ (mul_ne_zero hb hb') (by linear_combination key')

variable {κ : Type*} [Fintype κ]

/-- The weights of a family of crossing exponents at parameters. -/
def familyWeight (χ : κ → σ → σ → ℤ) (x : κ → Fˣ) (r s : σ) : Fˣ :=
  ∏ l, x l ^ χ l r s

omit [Fintype σ] in
theorem isCocycle_familyWeight {d : σ → σ → ℤ} {χ : κ → σ → σ → ℤ}
    (hχ : ∀ l r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      χ l r t + χ l t s = χ l r t' + χ l t' s) (x : κ → Fˣ) :
    IsCocycle d (familyWeight χ x) := fun r t t' s h₁ h₂ h₃ h₄ => by
  simp only [familyWeight, ← prod_mul_distrib, ← zpow_add]
  exact prod_congr rfl fun l _ => by rw [hχ l r t t' s h₁ h₂ h₃ h₄]

variable {d : σ → σ → ℤ}

/-- Faces cut along a family of cycles: if deformed weights make every closed set acyclic over a
field in which their ring embeds, the torsion is, at all parameters where the complex is acyclic,
up to sign one constant times the alternating product of the gauge. -/
theorem exists_torsion_ofFaces_eq_of_cycles (hd : IsSquareZero deg d) (χ : κ → σ → σ → ℤ)
    (hχ : ∀ l r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      χ l r t + χ l t s = χ l r t' + χ l t' s)
    (p : κ → σ → Prop) [∀ k, DecidablePred (p k)]
    (hp : ∀ k r s, p k s → d r s ≠ 0 → p k r)
    (hoff : ∀ k r s, d r s ≠ 0 → (p k r ↔ p k s) → χ k r s = 0)
    {R : Type*} [CommRing R] (f : R →+* F) (g : R →+* K) (hg : Function.Injective g)
    (e : Fˣ →* Rˣ) (he : ∀ z : Fˣ, f (e z) = z)
    (v : σ → σ → Rˣ) (hv : IsCocycle d v) (hv₁ : ∀ r s, f (v r s) = 1)
    (hacy : ∀ k (x : κ → Fˣ) (h : IsSquareZero (fun s : Subtype (p k) => deg s) fun r s =>
      twist d (fun r s => Units.map (g : R →* K) (v r s * e (familyWeight χ x r s))) r.1 s.1),
      (ofFaces _ _ h).IsAcyclic)
    (U : Set (κ → Fˣ))
    (hU : ∀ x ∈ U, ∀ h : IsSquareZero deg (twist d (familyWeight χ x) : σ → σ → F),
      (ofFaces deg _ h).IsAcyclic) :
    ∃ K₀ : F, K₀ ≠ 0 ∧ ∀ x ∈ U, ∀ (c : σ → Fˣ) (a : σ → σ → F) (ha : IsSquareZero deg a),
      (∀ r s, deg s = deg r + 1 → a r s * c s = c r * twist d (familyWeight χ x) r s) →
      ∃ (h : (ofFaces deg a ha).IsAcyclic) (ε : ℤˣ),
        h.torsion = ((ε : ℤ) : F) * (∏ s, (c s : F) ^ ((-1 : ℤ) ^ (deg s + 1))) * K₀ := by
  classical
  let W : (κ → Fˣ) → σ → σ → Rˣ := fun x r s => v r s * e (familyWeight χ x r s)
  have hW : ∀ x, IsCocycle d (W x) := fun x r t t' s h₁ h₂ h₃ h₄ => by
    simp only [W]
    rw [mul_mul_mul_comm, ← map_mul, mul_mul_mul_comm, ← map_mul, hv r t t' s h₁ h₂ h₃ h₄,
      isCocycle_familyWeight hχ x r t t' s h₁ h₂ h₃ h₄]
  have hR := fun x => hd.twist (hW x)
  have hF := fun x => hd.twist (isCocycle_familyWeight (F := F) hχ x)
  have hK := fun x => hd.twist ((hW x).map g)
  have eF : ∀ x, (ofFaces deg _ (hR x)).baseChange f = ofFaces deg _ (hF x) := fun x => by
    rw [baseChange_ofFaces]
    exact ofFaces_congr _ _ (funext₂ fun r s => by simp [twist, W, hv₁, he])
  have eK : ∀ x, (ofFaces deg _ (hR x)).baseChange g = ofFaces deg _ (hK x) := fun x =>
    baseChange_ofFaces_twist hd (hW x) g
  -- over the field one parameter is changed at a time
  have hstep : ∀ (x x' : κ → Fˣ) (S : Finset κ) (h : (ofFaces deg _ (hK x)).IsAcyclic),
      ∃ h' : (ofFaces deg _ (hK (S.piecewise x' x))).IsAcyclic, h'.torsion = h.torsion := by
    intro x x' S h
    induction S using Finset.induction_on with
    | empty =>
      have e₀ : ofFaces deg _ (hK ((∅ : Finset κ).piecewise x' x)) = ofFaces deg _ (hK x) :=
        ofFaces_congr _ _ (by rw [Finset.piecewise_empty])
      refine ⟨e₀ ▸ h, ?_⟩
      congr 1
    | insert k S hk ih =>
      obtain ⟨h₁, t₁⟩ := ih
      obtain ⟨h₂, t₂⟩ := exists_torsion_ofFaces_eq_of_closed (hK _)
        (hK ((insert k S).piecewise x' x)) (p := p k)
        (fun r s hs h0 => hp k r s hs fun hd0 => h0 (by simp [twist, hd0]))
        (fun r s hs h0 => hp k r s hs fun hd0 => h0 (by simp [twist, hd0]))
        (fun r s hrs => by
          rcases eq_or_ne (d r s) 0 with h0 | h0
          · simp [twist, h0]
          suffices familyWeight χ (S.piecewise x' x) r s =
              familyWeight χ ((insert k S).piecewise x' x) r s by
            simp only [twist, W, this]
          refine prod_congr rfl fun l _ => ?_
          by_cases hl : l = k
          · subst hl
            rw [hoff l r s h0 hrs, zpow_zero, zpow_zero]
          · rw [Finset.piecewise_insert_of_ne _ _ _ hl])
        (hacy k _) h₁
      exact ⟨h₂, t₂.trans t₁⟩
  by_cases hne : U.Nonempty
  swap
  · exact ⟨1, one_ne_zero, fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have h₀ := hU x₀ hx₀ (hF x₀)
  refine ⟨h₀.torsion, BasedChainComplex.torsion_ne_zero _, fun x hx c a ha hga => ?_⟩
  have hx' := hU x hx (hF x)
  have heq : hx'.torsion = h₀.torsion := by
    have key : ∀ {y : κ → Fˣ} (hy : (ofFaces deg _ (hF y)).IsAcyclic),
        ∃ h' : ((ofFaces deg _ (hR y)).baseChange f).IsAcyclic, h'.torsion = hy.torsion :=
      fun {y} hy => ⟨eF y ▸ hy, by congr 1; exact eF y⟩
    obtain ⟨h₁, t₁⟩ := key hx'
    obtain ⟨h₂, t₂⟩ := key h₀
    rw [← t₁, ← t₂]
    refine torsion_eq_of_specialisation f g hg h₁ h₂ fun k₁ k₂ => ?_
    obtain ⟨k₃, t₃⟩ := hstep x x₀ univ (eK x ▸ k₁)
    have e₁ : (eK x ▸ k₁ : (ofFaces deg _ (hK x)).IsAcyclic).torsion = k₁.torsion := by
      congr 1
      exact (eK x).symm
    rw [← e₁, ← t₃]
    congr 1
    exact (ofFaces_congr _ _ (by rw [Finset.piecewise_univ])).trans (eK x₀).symm
  obtain ⟨hiff, ε, hε⟩ := exists_sign_torsion_ofFaces (hF x) ha (Equiv.refl σ) (fun _ => rfl) c hga
  exact ⟨hiff.1 hx', ε, by rw [hε hx' (hiff.1 hx'), heq]⟩

end Canon.BasedChainComplex

end
