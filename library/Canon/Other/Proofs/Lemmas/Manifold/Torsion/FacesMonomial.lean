import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExponentRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagExponent
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LaurentFaces

/-!
# One sign for the monomial torsion of a set of faces

When faces twisted by additive exponents have, up to sign at each point, a fixed monomial times
the Alexander–Conway function as torsion, and other faces have it with one sign, so do the first.
In particular, by duality, an upward closed set of faces has with one sign some monomial times
that function as torsion as soon as the flags starting in it have.

## Main results

* `Canon.BasedChainComplex.exists_sign_torsion_ofFaces_eq_exp_mul`
* `Canon.EndingFlag.exists_sign_torsion_eq_monomial`
-/

noncomputable section

open Complex
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon

/-- A monomial times the Alexander–Conway function that is, up to sign at each point, the torsion
of faces twisted by exponents is so with one sign, when another such family is. -/
theorem BasedChainComplex.exists_sign_torsion_ofFaces_eq_exp_mul {L : Link}
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f)
    {σ τ : Type*} [Fintype σ] [Fintype τ] {deg : σ → ℕ} {deg' : τ → ℕ} {d : σ → σ → ℤ}
    {d' : τ → τ → ℤ} (hd : IsSquareZero deg d) (hd' : IsSquareZero deg' d')
    {G : σ → σ → Fin L.numComponents → ℤ} {g : τ → τ → Fin L.numComponents → ℤ}
    (hG : ∀ r t t' s, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      G r t + G t s = G r t' + G t' s)
    (hg : ∀ r t t' s, d' r t ≠ 0 → d' t s ≠ 0 → d' r t' ≠ 0 → d' t' s ≠ 0 →
      g r t + g t s = g r t' + g t' s)
    (ha : ∀ u, IsSquareZero deg (twist d fun r s => exponentChar u (G r s) : σ → σ → ℂ))
    (hb : ∀ u, IsSquareZero deg' (twist d' fun r s => exponentChar u (g r s) : τ → τ → ℂ))
    {k : Fin L.numComponents → ℤ}
    (key : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((ofFaces _ _ (ha u)).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (ofFaces _ _ (ha u)).IsAcyclic,
        ∃ ε : ℤˣ, h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u)
    (hcells : ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ), ∀ u : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * u i) ≠ 1) → ((ofFaces _ _ (hb u)).IsAcyclic ↔ f u ≠ 0) ∧
        ∀ h : (ofFaces _ _ (hb u)).IsAcyclic,
          h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u) :
    ∃ ε : ℤˣ, ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ h : (ofFaces _ _ (ha u)).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u := by
  have hL : IsSquareZero deg
      (twist d (fun r s => monomialUnit (G r s)) :
        σ → σ → AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) :=
    hd.twist (BasedChainComplex.isCocycle_monomialUnit hG)
  have hL' : IsSquareZero deg'
      (twist d' (fun r s => monomialUnit (g r s)) :
        τ → τ → AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ)) :=
    hd'.twist (BasedChainComplex.isCocycle_monomialUnit hg)
  obtain ⟨U, hU, hUmem⟩ : ∃ U : Set (Fin L.numComponents → ℂ), IsOpen U ∧
      ∀ x, x ∈ U ↔ ∀ i, exp (2 * x i) ≠ 1 :=
    ⟨⋂ i, {x | exp (2 * x i) ≠ 1},
      isOpen_iInter_of_finite fun i => isOpen_ne.preimage (by fun_prop), fun x => by simp⟩
  obtain ⟨ε₀, v, hcells⟩ := hcells
  obtain ⟨ε, hε⟩ := BasedChainComplex.exists_sign_forall_torsion_eq_exp_mul
    (C := ofFaces _ _ hL) (D := ofFaces _ _ hL') hU (k := k)
    (hf.continuousOn.mono fun x hx i => (hUmem x).1 hx i)
    (fun x hx => by
      rw [BasedChainComplex.baseChange_twist_monomialUnit x hL (ha x)]
      exact key x ((hUmem x).1 hx))
    ⟨ε₀, v, fun x hx => by
      rw [BasedChainComplex.baseChange_twist_monomialUnit x hL' (hb x)]
      exact hcells x ((hUmem x).1 hx)⟩
  refine ⟨ε, fun x hx h => ?_⟩
  have e := BasedChainComplex.baseChange_twist_monomialUnit x hL (ha x)
  have h' := hε x ((hUmem x).2 hx) (e ▸ h)
  convert h' using 2
  exact e.symm

namespace EndingFlag

variable {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} {q : ι → Prop} {m : ℕ} {dim : ι → ℕ}
  {d : ι → ι → ℤ} {o : ι → ℤ} [Fintype (Subtype q)] [Fintype {f : EndingFlag lt q m // q f.first}]
  {V : Type} [LinearOrder V] {τ : Type*} [Fintype τ] {deg' : τ → ℕ} {simplex : τ → Finset V}
  {L : Link}

/-- By duality alone, the faces in an upward closed set twisted by additive exponents have with
one sign a monomial times the Alexander–Conway function as torsion, when the flags starting in it
are simplices that have. -/
theorem exists_sign_torsion_eq_monomial (hE : IsExactAbove lt dim m d o) (hodd : Odd m)
    (hq : ∀ {r s}, q r → lt r s → q s) {G : ι → ι → Fin L.numComponents → ℤ}
    (hG₀ : ∀ r, G r r = 0)
    (hG : ∀ r t t' s, q r → q s → d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      G r t + G t s = G r t' + G t' s)
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f)
    {v : ι → V} (hv : Function.Injective v)
    (φ : {f : EndingFlag lt q m // q f.first} ≃ τ) (hφ : ∀ r, deg' (φ r) = r.1.deg)
    (hsimplex : ∀ r, simplex (φ r) = Finset.univ.image (v ∘ r.1.seq rfl))
    (g : τ → τ → Fin L.numComponents → ℤ)
    (B : {f : EndingFlag lt q m // q f.first} → Fin L.numComponents → ℤ)
    (hgB : ∀ r s : {f : EndingFlag lt q m // q f.first}, incidence r.1 s.1 ≠ 0 →
      g (φ r) (φ s) = -G s.1.first r.1.first + B r - B s)
    (hD : ∀ u, IsSquareZero (fun r : {f : EndingFlag lt q m // q f.first} => r.1.deg)
      fun r s => (twist incidence (fun r s => exponentChar u (-G s.first r.first)) r.1 s.1 : ℂ))
    (hsq : IsSquareZero deg' fun r s => simplexIncidence (simplex r) (simplex s))
    (hadd : ∀ r t t' s, simplexIncidence (simplex r) (simplex t) ≠ 0 →
      simplexIncidence (simplex t) (simplex s) ≠ 0 →
      simplexIncidence (simplex r) (simplex t') ≠ 0 →
      simplexIncidence (simplex t') (simplex s) ≠ 0 → g r t + g t s = g r t' + g t' s)
    (hcells : ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ), ∀ u : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * u i) ≠ 1) → ∀ ha : IsSquareZero deg'
        (twist (fun r s => simplexIncidence (simplex r) (simplex s))
          fun r s => exponentChar u (g r s) : τ → τ → ℂ),
      ((ofFaces deg' _ ha).IsAcyclic ↔ f u ≠ 0) ∧
        ∀ h : (ofFaces deg' _ ha).IsAcyclic,
          h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u) :
    ∃ (ε : ℤˣ) (k : Fin L.numComponents → ℤ), ∀ u : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * u i) ≠ 1) → ∀ hQ : IsSquareZero (fun s : Subtype q => dim s)
        fun r s => (twist d (fun r s => exponentChar u (G r s)) r s : ℂ),
      ((ofFaces _ _ hQ).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (ofFaces _ _ hQ).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u := by
  classical
  have : IsTrans ι lt := ⟨fun _ _ _ => hE.trans⟩
  obtain ⟨ε₀, v₀, hcells⟩ := hcells
  have ha : ∀ u, IsSquareZero deg' (twist (fun r s => simplexIncidence (simplex r) (simplex s))
      fun r s => exponentChar u (g r s) : τ → τ → ℂ) := fun u =>
    hsq.twist fun r t t' s h₁ h₂ h₁' h₂' => by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hadd r t t' s h₁ h₂ h₁' h₂']
  obtain ⟨w, hflags⟩ := exists_exponent_torsion_first hv (fun h => hE.deg_lt h) φ hφ hsimplex
    (fun r s => -G r s) g B hgB ha ⟨v₀, fun x hx =>
      ⟨(hcells x hx (ha x)).1, fun h => ⟨ε₀, (hcells x hx (ha x)).2 h⟩⟩⟩ hD
  have hsqQ : IsSquareZero (fun s : Subtype q => dim s) fun r s => d r s := by
    refine IsSquareZero.restrict (fun r s h => ?_) (p := q)
      fun r t s hr _ h _ => hq hr (hE.lt_of_incidence h)
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_)
      (hE.incidence_mul r s)
    by_contra h0
    exact ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE.deg_of_incidence (left_ne_zero_of_mul h0)⟩)
  have hGQ : ∀ r t t' s : Subtype q, d r t ≠ 0 → d t s ≠ 0 → d r t' ≠ 0 → d t' s ≠ 0 →
      G r t + G t s = G r t' + G t' s := fun r t t' s => hG r.1 t.1 t'.1 s.1 r.2 s.2
  have hQ₀ : ∀ u, IsSquareZero (fun s : Subtype q => dim s)
      fun r s => (twist d (fun r s => exponentChar u (G r s)) r s : ℂ) := fun u =>
    hsqQ.twist (w := fun r s : Subtype q => exponentChar u (G r s)) fun r t t' s h₁ h₂ h₁' h₂' => by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hGQ r t t' s h₁ h₂ h₁' h₂']
  -- the faces at a point are dual to the flags at the inverse point
  obtain ⟨c, hc, hsymm⟩ := hf.exists_apply_neg
  have key : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ((ofFaces _ _ (hQ₀ u)).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (ofFaces _ _ (hQ₀ u)).IsAcyclic,
        ∃ ε : ℤˣ, h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, ((-w) i : ℂ) * u i) * f u := by
    intro u hu
    have hu' : ∀ i, exp (2 * (-u) i) ≠ 1 := fun i => by simpa [exp_neg] using hu i
    have he : (fun r s : {f : EndingFlag lt q m // q f.first} =>
        (twist incidence (fun r s => exponentChar (-u) (-G s.first r.first)) r.1 s.1 : ℂ)) =
        fun r s => twist incidence (fun r s => exponentChar u (G s.first r.first)) r.1 s.1 := by
      simp only [exponentChar_neg, neg_neg]
    have hD' : IsSquareZero (fun r : {f : EndingFlag lt q m // q f.first} => r.1.deg)
        fun r s => (twist incidence (fun r s => exponentChar u (G s.first r.first)) r.1 s.1 : ℂ) :=
      he ▸ hD (-u)
    obtain ⟨hiff, ε₁, h₁⟩ := exists_sign_torsion_first (w := fun r s => exponentChar u (G r s))
      hE hq (fun _ => id) (fun r => by rw [hG₀, AddChar.map_zero_eq_one]) hodd (hQ₀ u) hD'
    have hsame : ofFaces _ _ (hD (-u)) = ofFaces _ _ hD' :=
      BasedChainComplex.ofFaces_congr _ _ he
    obtain ⟨hiff', htor⟩ := hflags (-u) hu'
    rw [hsame] at hiff'
    refine ⟨hiff.trans (hiff'.trans ?_), fun h => ?_⟩
    · rw [hsymm]
      exact mul_ne_zero_iff_left fun h0 => by simp [h0] at hc
    obtain ⟨ε₂, h₂⟩ : ∃ ε : ℤˣ, (hiff.1 h).torsion =
        ((ε : ℤ) : ℂ) * exp (∑ i, (w i : ℂ) * (-u) i) * f (-u) := by
      obtain ⟨ε, hε⟩ := htor (hsame ▸ hiff.1 h)
      refine ⟨ε, ?_⟩
      convert hε using 2
      exact hsame.symm
    obtain ⟨δ, hδ⟩ : ∃ δ : ℤˣ, c = ((δ : ℤ) : ℂ) := by
      rcases eq_or_eq_neg_of_sq_eq_sq c 1 (by simpa using hc) with e | e
      exacts [⟨1, by simp [e]⟩, ⟨-1, by simp [e]⟩]
    refine ⟨ε₁ * ε₂ * δ, ?_⟩
    have h1 := h₁ h (hiff.1 h)
    rw [h₂, hsymm, hδ] at h1
    have hexp : ∑ i, (w i : ℂ) * (-u) i = ∑ i, ((-w) i : ℂ) * u i :=
      Finset.sum_congr rfl fun i _ => by simp
    rw [hexp] at h1
    have hsq : ((ε₁ : ℤ) : ℂ) * (ε₁ : ℤ) = 1 := by
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> simp
    simp only [Units.val_mul, Int.cast_mul]
    linear_combination -((ε₁ : ℤ) : ℂ) * h1 - h.torsion * hsq
  obtain ⟨ε, hε⟩ := BasedChainComplex.exists_sign_torsion_ofFaces_eq_exp_mul hf hsqQ hsq hGQ hadd
    hQ₀ ha key ⟨ε₀, v₀, fun u hu => hcells u hu (ha u)⟩
  exact ⟨ε, -w, fun u hu _ => ⟨(key u hu).1, hε u hu⟩⟩

end EndingFlag

end Canon

end
