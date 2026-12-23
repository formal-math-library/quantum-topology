import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FacesMonomial
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagLast
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagTranslation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.TransferConstant

/-!
# The monomial of the torsion of the faces off a full subcomplex

Let the faces off some faces of a triangulated 3-manifold be twisted by the values `W` of segments
between points of the faces. Subdivided relative to the others they are the flags read by their
last faces. These differ from the flags that start off the others, read by their first faces, by
segments and by components with constant real torsion, and the latter are the simplices of an
exterior with a fixed monomial times the Alexander–Conway function as torsion. So the constant is
a sign, and the faces have, with one sign, that function times the monomial whose exponent is the
difference of the two sums of segments.

## Main results

* `Canon.EndingFlag.exists_sign_torsion_faces_eq_exp_mul`
-/

noncomputable section

open Complex
open Canon.BasedChainComplex (IsSquareZero IsCocycle twist ofFaces)

namespace Canon.EndingFlag

variable {V ι : Type*} [DecidableEq V] [Fintype ι] {face : ι → Finset V} {dim : ι → ℕ}
  {d : ι → ι → ℤ} {o : ι → ℤ} {q : ι → Prop} [Fintype (Subtype q)]
  [Fintype {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first}]
  [DecidablePred fun f : EndingFlag (fun r s => face r ⊂ face s) q 3 => q f.first]
  {V' : Type} [LinearOrder V'] {τ : Type*} [Fintype τ] {deg' : τ → ℕ} {simplex : τ → Finset V'}
  {L : Link}

private theorem isSquareZero_congr {σ : Type*} [Fintype σ] {deg : σ → ℕ} {a b : σ → σ → ℂ}
    (ha : IsSquareZero deg a) (h : ∀ r s, a r s = b r s) : IsSquareZero deg b :=
  funext₂ h ▸ ha

/-- **The monomial of the torsion of the faces off a subcomplex.** With the values `W` of the
segments between the points of the faces as exponents, the complex of the faces in `q` is acyclic
exactly where `f` is not zero, and with one sign its torsion is there the monomial of exponent
`-Σ ± W (last, flag) + Σ ± W (first, flag)` times `f`. -/
theorem exists_sign_torsion_faces_eq_exp_mul (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = dim s + 1)
    (hdown : ∀ s T, T ⊆ face s → T.Nonempty → ∃ t, face t = T)
    (hunit : ∀ r s, face r ⊆ face s → dim s = dim r + 1 → d r s * d r s = 1)
    (haug : ∀ s, ∑ r, d r s * (if dim r = 0 then 1 else 0) = 0)
    (hE : IsExactAbove (fun r s => face r ⊂ face s) dim 3 d o)
    (hq : ∀ {r s}, q r → face r ⊂ face s → q s)
    {P : Type*} (W : P → P → Fin L.numComponents → ℤ) (pt : ι → P)
    (b : EndingFlag (fun r s => face r ⊂ face s) q 3 → P) (C : ι → Set P)
    (hC : ∀ {r s}, face r ⊂ face s → C r ⊆ C s) (hpt : ∀ f, q f → pt f ∈ C f)
    (hb : ∀ s, b s ∈ C s.last)
    (hW : ∀ f, ∀ x ∈ C f, ∀ y ∈ C f, ∀ z ∈ C f, W x y + W y z = W x z)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (comp : {s : EndingFlag (fun r s => face r ⊂ face s) q 3 // ¬q s.first} → κ)
    (hcomp : ∀ r s : {s : EndingFlag (fun r s => face r ⊂ face s) q 3 // ¬q s.first},
      incidence r.1 s.1 ≠ 0 → comp r = comp s)
    (K : κ → ℝ) (hK : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ j (c : {s : {s : EndingFlag (fun r s => face r ⊂ face s) q 3 // ¬q s.first} //
          comp s = j} → ℂˣ) (a : _ → _ → ℂ)
        (ha : IsSquareZero (fun s : {s : {s : EndingFlag (fun r s => face r ⊂ face s) q 3 //
          ¬q s.first} // comp s = j} => s.1.1.deg) a),
      (∀ r s, s.1.1.deg = r.1.1.deg + 1 → a r s * c s =
        c r * twist (fun r s : {s : {s : EndingFlag (fun r s => face r ⊂ face s) q 3 //
            ¬q s.first} // comp s = j} => incidence r.1.1 s.1.1)
          (fun r s => exponentChar u (-W (b s.1.1) (b r.1.1))) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : ℂ) * (∏ s, (c s : ℂ) ^ ((-1 : ℤ) ^ (s.1.1.deg + 1))) * (K j : ℂ))
    {v : ι → V'} (hv : Function.Injective v)
    (φ : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first} ≃ τ)
    (hφ : ∀ r, deg' (φ r) = r.1.deg)
    (hsimplex : ∀ r, simplex (φ r) = Finset.univ.image (v ∘ r.1.seq rfl))
    (g : τ → τ → Fin L.numComponents → ℤ)
    (B : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first} →
      Fin L.numComponents → ℤ)
    (hgB : ∀ r s : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first},
      incidence r.1 s.1 ≠ 0 →
        g (φ r) (φ s) = -W (pt s.1.first) (pt r.1.first) + B r - B s)
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f)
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
    ∃ ε : ℤˣ, ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ hQ : IsSquareZero (fun s : Subtype q => dim s)
        fun r s => (twist d (fun r s => exponentChar u (-W (pt s) (pt r))) r s : ℂ),
      ((ofFaces _ _ hQ).IsAcyclic ↔ f u ≠ 0) ∧ ∀ h : (ofFaces _ _ hQ).IsAcyclic,
        h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i,
          ((-(∑ s : EndingFlag (fun r s => face r ⊂ face s) q 3,
              (-1 : ℤ) ^ s.deg • W (pt s.last) (b s)) +
            ∑ s : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first},
              (-1 : ℤ) ^ s.1.deg • W (pt s.1.first) (b s.1)) i : ℂ) * u i) * f u := by
  classical
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ => hE.trans⟩
  have hle : ∀ {x y}, x = y ∨ face x ⊂ face y → C x ⊆ C y := fun h =>
    h.elim (fun e => e ▸ subset_rfl) hC
  have hW₀ : ∀ {f x}, x ∈ C f → W x x = 0 := fun {f x} hx =>
    add_left_cancel (((hW f x hx x hx x hx)).trans (add_zero _).symm)
  have hanti : ∀ {f x y}, x ∈ C f → y ∈ C f → W x y = -W y x := fun {f x y} hx hy =>
    eq_neg_of_add_eq_zero_left ((hW f x hx y hy x hx).trans (hW₀ hx))
  -- exponents on all pairs of faces
  let G : ι → ι → Fin L.numComponents → ℤ := fun r s => if r = s then 0 else -W (pt s) (pt r)
  have hG₀ : ∀ r, G r r = 0 := fun r => if_pos rfl
  have hG : ∀ r s, q r → G r s = -W (pt s) (pt r) := fun r s hr => by
    by_cases h : r = s
    · subst h
      simp [G, hW₀ (hpt r hr)]
    · exact if_neg h
  have hfirst : ∀ (r : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first})
      (s : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first}), incidence r.1 s.1 ≠ 0 →
      -G s.1.first r.1.first = -W (pt s.1.first) (pt r.1.first) := fun r s h => by
    have hsr := (first_last_of_incidence h).1
    rw [hG _ _ s.2, neg_neg, hanti (hpt _ r.2) (hle hsr (hpt _ s.2))]
  -- the flags read by their first faces
  have hfirst₀ : ∀ u, IsSquareZero
      (fun r : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first} => r.1.deg)
      fun r s => (twist incidence (fun r s => exponentChar u (-W (pt s.first) (pt r.first)))
        r.1 s.1 : ℂ) := fun u => by
    have hsq : IsSquareZero (fun r : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 //
        q f.first} => r.1.deg) fun r s => incidence r.1 s.1 :=
      (isSquareZero_incidence hq : IsSquareZero deg
        (incidence : EndingFlag (fun r s => face r ⊂ face s) q 3 → _ → ℤ)).restrict
        (p := fun f => q f.first) fun r t s _ hs _ h =>
        mem_first_of_incidence (p := q) hq hs h
    refine (hsq.twist (w := fun r s : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 //
      q f.first} => exponentChar u (-W (pt s.1.first) (pt r.1.first))) fun r t t' s h₁ h₂ h₁' h₂' =>
        ?_)
    have e : ∀ {t : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first}},
        incidence r.1 t.1 ≠ 0 → incidence t.1 s.1 ≠ 0 →
          exponentChar u (-W (pt t.1.first) (pt r.1.first)) *
            exponentChar u (-W (pt s.1.first) (pt t.1.first)) =
          exponentChar u (-W (pt s.1.first) (pt r.1.first)) := fun {t} hr hs => by
      rw [← AddChar.map_add_eq_mul, ← hW r.1.first _
        (hle (first_last_of_incidence hr).1 (hle (first_last_of_incidence hs).1 (hpt _ s.2))) _
        (hle (first_last_of_incidence hr).1 (hpt _ t.2)) _ (hpt _ r.2)]
      congr 1
      abel
    rw [e h₁ h₂, e h₁' h₂']
  have hD : ∀ u, IsSquareZero
      (fun r : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first} => r.1.deg)
      fun r s => (twist incidence (fun r s => exponentChar u (-G s.first r.first)) r.1 s.1 : ℂ) :=
    fun u => isSquareZero_congr (hfirst₀ u) fun r s => by
      by_cases h : incidence r.1 s.1 = 0
      · simp [twist, h]
      · simp [twist, hfirst r s h]
  -- the faces
  have hd : IsSquareZero dim d := fun r s h => by
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_)
      (hE.incidence_mul r s)
    by_contra h0
    exact ht (Finset.mem_filter.2 ⟨Finset.mem_univ _, hE.deg_of_incidence (left_ne_zero_of_mul h0)⟩)
  have hsqQ : IsSquareZero (fun s : Subtype q => dim s) fun r s => d r s :=
    hd.restrict (p := q) fun r t s hr _ h _ => hq hr (hE.lt_of_incidence h)
  have haddQ : ∀ {r t s : Subtype q}, d r t ≠ 0 → d t s ≠ 0 → G r t + G t s = G r s :=
    fun {r t s} hr hs => by
      have hts := hE.lt_of_incidence hs
      rw [hG _ _ r.2, hG _ _ t.2, hG _ _ r.2, ← hW s.1 _ (hpt _ s.2) _
        (hC hts (hpt _ t.2)) _ (hC hts (hC (hE.lt_of_incidence hr) (hpt _ r.2)))]
      abel
  have hQ₀ : ∀ u, IsSquareZero (fun s : Subtype q => dim s)
      fun r s => (twist d (fun r s => exponentChar u (G r s)) r s : ℂ) := fun u =>
    hsqQ.twist (w := fun r s : Subtype q => exponentChar u (G r s)) fun r t t' s h₁ h₂ h₁' h₂' => by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, haddQ h₁ h₂, haddQ h₁' h₂']
  have hτ : BasedChainComplex.IsCocycle (fun r s => simplexIncidence (simplex r) (simplex s))
      fun r s => monomialUnit (g r s) := BasedChainComplex.isCocycle_monomialUnit hadd
  have ha : ∀ u, IsSquareZero deg' (twist (fun r s => simplexIncidence (simplex r) (simplex s))
      fun r s => exponentChar u (g r s) : τ → τ → ℂ) := fun u =>
    hsq.twist fun r t t' s h₁ h₂ h₁' h₂' => by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hadd r t t' s h₁ h₂ h₁' h₂']
  have hlast₀ : ∀ u, IsSquareZero deg fun r s : EndingFlag (fun r s => face r ⊂ face s) q 3 =>
      (twist incidence (fun r s => exponentChar u (-W (pt s.last) (pt r.last))) r s : ℂ) :=
    fun u => (isSquareZero_incidence hq : IsSquareZero deg
        (incidence : EndingFlag (fun r s => face r ⊂ face s) q 3 → _ → ℤ)).twist
        fun r t t' s h₁ h₂ h₁' h₂' => by
      have e : ∀ {t : EndingFlag (fun r s => face r ⊂ face s) q 3},
          incidence r t ≠ 0 → incidence t s ≠ 0 →
            exponentChar u (-W (pt t.last) (pt r.last)) *
              exponentChar u (-W (pt s.last) (pt t.last)) =
            exponentChar u (-W (pt s.last) (pt r.last)) := fun {t} hr hs => by
        have ht : pt t.last ∈ C s.last :=
          hle (first_last_of_incidence hs).2 (hpt _ t.mem_last)
        have hr' : pt r.last ∈ C s.last :=
          hle (first_last_of_incidence hs).2
            (hle (first_last_of_incidence hr).2 (hpt _ r.mem_last))
        rw [← AddChar.map_add_eq_mul,
          ← hW s.last (pt s.last) (hpt _ s.mem_last) (pt t.last) ht (pt r.last) hr']
        congr 1
        abel
      rw [e h₁ h₂, e h₁' h₂']
  set k : Fin L.numComponents → ℤ := -(∑ s : EndingFlag (fun r s => face r ⊂ face s) q 3,
      (-1 : ℤ) ^ s.deg • W (pt s.last) (b s)) +
        ∑ s : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first},
          (-1 : ℤ) ^ s.1.deg • W (pt s.1.first) (b s.1) with hk
  obtain ⟨ε₀, v₀, hcells⟩ := hcells
  have hgB' : ∀ r s : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 // q f.first},
      incidence r.1 s.1 ≠ 0 → g (φ r) (φ s) = -G s.1.first r.1.first + B r - B s :=
    fun r s h => by rw [hgB r s h, hfirst r s h]
  have hpoint : ∃ v : Fin L.numComponents → ℤ, ∀ x : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * x i) ≠ 1) → ((ofFaces deg' _ (ha x)).IsAcyclic ↔ f x ≠ 0) ∧
        ∀ h : (ofFaces deg' _ (ha x)).IsAcyclic, ∃ ε : ℤˣ,
          h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * x i) * f x :=
    ⟨v₀, fun x hx => ⟨(hcells x hx (ha x)).1, fun h => ⟨ε₀, (hcells x hx (ha x)).2 h⟩⟩⟩
  obtain ⟨w₁, hflags⟩ := exists_exponent_torsion_first hv (fun h => hE.deg_lt h) φ hφ hsimplex
    (fun r s => -G r s) g B hgB' ha hpoint hD
  -- from the faces to the flags read by their first faces, up to a real constant
  have htransfer : ∀ x : Fin L.numComponents → ℂ, (∀ i, exp (2 * x i) ≠ 1) →
      ((ofFaces _ _ (hQ₀ x)).IsAcyclic ↔ (ofFaces _ _ (hD x)).IsAcyclic) ∧
        ∃ ε : ℤˣ, ∀ (hC' : (ofFaces _ _ (hQ₀ x)).IsAcyclic) (hD' : (ofFaces _ _ (hD x)).IsAcyclic),
          hC'.torsion = ((ε : ℤ) : ℂ) * exponentChar x k * ((∏ j, K j : ℝ) : ℂ) * hD'.torsion := by
    intro x hx
    obtain ⟨hiff, ε₁, h₁⟩ := exists_sign_torsion_last (face := face) (m := 3) hinj hcard hdown
      hE.deg_le (fun r s h => ⟨(hE.lt_of_incidence h).subset, hE.deg_of_incidence h⟩) hunit
      hE.incidence_mul haug (w := fun r s => exponentChar x (G r s))
      (fun r => by rw [hG₀, AddChar.map_zero_eq_one]) (hQ₀ x)
      (isSquareZero_congr (hlast₀ x) fun r s => by simp [twist, hG _ _ r.mem_last])
    obtain ⟨hiff', ε₂, h₂⟩ := exists_sign_torsion_last_first (lt := fun r s => face r ⊂ face s)
      (p := q) (q := q) (m := 3) (exponentChar x) hq hq W pt b C hC hpt hpt hb hW comp hcomp
      (fun j => (K j : ℂ)) (hK x hx) (hlast₀ x) (hfirst₀ x)
    have hLL : ofFaces deg (twist incidence fun r s : EndingFlag (fun r s => face r ⊂ face s) q 3 =>
        exponentChar x (G r.last s.last) : _ → _ → ℂ)
        (isSquareZero_congr (hlast₀ x) fun r s => by simp [twist, hG _ _ r.mem_last]) =
        ofFaces deg _ (hlast₀ x) :=
      BasedChainComplex.ofFaces_congr _ _ (funext₂ fun r s => by simp [twist, hG _ _ r.mem_last])
    have hFF : ofFaces _ _ (hD x) = ofFaces _ _ (hfirst₀ x) :=
      BasedChainComplex.ofFaces_congr _ _ (funext₂ fun r s => by
        by_cases h : incidence r.1 s.1 = 0
        · simp [twist, h]
        · simp [twist, hfirst r s h])
    rw [hLL] at hiff h₁
    rw [hFF]
    refine ⟨hiff.trans hiff', ε₁ * ε₂, fun hC' hD' => ?_⟩
    have e₁ := h₁ hC' (hiff.1 hC')
    have e₂ := h₂ (hiff.1 hC') hD'
    rw [← hk] at e₂
    have h1 : ((ε₁ : ℤ) : ℂ) * (ε₁ : ℤ) = 1 := by
      rcases Int.units_eq_one_or ε₁ with rfl | rfl <;> simp
    rw [Units.val_mul, Int.cast_mul, Complex.ofReal_prod]
    linear_combination -((ε₁ : ℤ) : ℂ) * e₁ + ((ε₁ : ℤ) : ℂ) * e₂ - hC'.torsion * h1
  have hturn : ∀ x : Fin L.numComponents → ℂ, (∀ i, exp (2 * x i) ≠ 1) →
      ∃ ε : ℤˣ, ∀ (hC' : (ofFaces _ _ (hQ₀ (-x))).IsAcyclic)
        (hD' : (ofFaces _ _ (hD x)).IsAcyclic), hD'.torsion = ((ε : ℤ) : ℂ) * hC'.torsion := by
    intro x _
    have hneg : ∀ e, exponentChar x (-e) = exponentChar (-x) e := exponentChar_neg x
    have hD' : IsSquareZero (fun r : {f : EndingFlag (fun r s => face r ⊂ face s) q 3 //
        q f.first} => r.1.deg) fun r s => (twist incidence
          (fun r s => exponentChar (-x) (G s.first r.first)) r.1 s.1 : ℂ) := isSquareZero_congr
            (hD x) fun r s => by simp [twist, hneg]
    obtain ⟨-, ε, hε⟩ := exists_sign_torsion_first (w := fun r s => exponentChar (-x) (G r s)) hE hq
      (fun _ => id) (fun r => by rw [hG₀, AddChar.map_zero_eq_one]) ⟨1, rfl⟩ (hQ₀ (-x)) hD'
    have hsame : ofFaces _ _ (hD x) = ofFaces _ _ hD' :=
      BasedChainComplex.ofFaces_congr _ _ (funext₂ fun r s => by simp [twist, hneg])
    refine ⟨ε, fun h h' => ?_⟩
    have := hε h (hsame ▸ h')
    convert this using 2
  -- somewhere acyclic on both sides, so the constant is a sign
  have hlast : ∀ x : Fin L.numComponents → ℂ, (∀ i, exp (2 * x i) ≠ 1) →
      ((ofFaces _ _ (hQ₀ x)).IsAcyclic ↔ (ofFaces _ _ (hD x)).IsAcyclic) ∧
        ∃ ε : ℤˣ, ∀ (hC' : (ofFaces _ _ (hQ₀ x)).IsAcyclic) (hD' : (ofFaces _ _ (hD x)).IsAcyclic),
          hC'.torsion = ((ε : ℤ) : ℂ) * exp (2 * ∑ i, (k i : ℂ) * x i) * hD'.torsion := by
    intro x hx
    refine ⟨(htransfer x hx).1, ?_⟩
    by_cases hfx : f x = 0
    · exact ⟨1, fun h _ => absurd hfx ((hflags x hx).1.1 ((htransfer x hx).1.1 h))⟩
    obtain ⟨c, hc, hsymm⟩ := hf.exists_apply_neg
    have hx' : ∀ i, exp (2 * (-x) i) ≠ 1 := fun i => by simpa [exp_neg] using hx i
    obtain ⟨ε₁, hR⟩ := BasedChainComplex.exists_sign_eq_of_transfers htransfer hturn hx
      ((htransfer x hx).1.2 ((hflags x hx).1.2 hfx))
      ((htransfer (-x) hx').1.2 ((hflags (-x) hx').1.2 (by
        rw [hsymm]
        exact mul_ne_zero (fun h0 => by simp [h0] at hc) hfx)))
    obtain ⟨ε₂, hε⟩ := (htransfer x hx).2
    refine ⟨ε₂ * ε₁, fun h h' => ?_⟩
    rw [hε h h', hR, ← coe_exponentChar, Units.val_mul, Int.cast_mul, Complex.ofReal_intCast]
    ring
  have key : ∀ x : Fin L.numComponents → ℂ, (∀ i, exp (2 * x i) ≠ 1) →
      ((ofFaces _ _ (hQ₀ x)).IsAcyclic ↔ f x ≠ 0) ∧ ∀ h : (ofFaces _ _ (hQ₀ x)).IsAcyclic,
        ∃ ε : ℤˣ, h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * x i) * f x := fun x hx =>
    exists_sign_torsion_eq_exp_mul (q := q) (G := G) hE ⟨1, rfl⟩ hq hG₀ hf hv φ hφ hsimplex g B
      hgB' ha hpoint hQ₀ hD hlast hx
  -- one sign at all points
  obtain ⟨ε, hε⟩ := BasedChainComplex.exists_sign_torsion_ofFaces_eq_exp_mul (k := k) hf hsqQ hsq
    (fun r t t' s h₁ h₂ h₁' h₂' => (haddQ h₁ h₂).trans (haddQ h₁' h₂').symm) hadd hQ₀ ha key
    ⟨ε₀, v₀, fun x hx => hcells x hx (ha x)⟩
  refine ⟨ε, fun x hx hQ => ?_⟩
  have hsame : ofFaces _ _ hQ = ofFaces _ _ (hQ₀ x) :=
    BasedChainComplex.ofFaces_congr _ _ (funext₂ fun r s => by simp [twist, hG _ _ r.2])
  rw [hsame]
  exact ⟨(key x hx).1, hε x hx⟩

end Canon.EndingFlag

end
