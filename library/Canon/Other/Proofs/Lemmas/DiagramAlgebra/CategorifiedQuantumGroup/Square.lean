import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.DividedPower
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Paths

/-!
# The square of a generating 1-morphism

The nilHecke idempotent on two strands splits the square of a generating 1-morphism into two shifts
of the second divided power.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {lam mu : X}
  {w : SignedSequence I}

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

lemma embedding_map_comp {M N L : (presentation R P).ShiftedPath lam mu}
    {a b c : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam N.path L.path (N.shift - L.shift))
    (hc : c ∈ (quiver R).homogeneousDiagrams k lam M.path L.path (M.shift - L.shift))
    (h : (presentation R P).Congr lam M.path L.path (a * b) c) :
    (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) a ha) ≫
        (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) b hb) =
      (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) c hc) :=
  ((Mat_.embedding _).map_comp _ _).symm.trans (congrArg _
      (ShiftedPath.homMk_eq (S := presentation R P) _ _ h))

lemma embedding_map_comp_eq_zero {M N L : (presentation R P).ShiftedPath lam mu}
    {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam M.path N.path (M.shift - N.shift))
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam N.path L.path (N.shift - L.shift))
    (h : (presentation R P).Congr lam M.path L.path (a * b) 0) :
    (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) a ha) ≫
        (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) b hb) = 0 :=
  (embedding_map_comp ha hb (Submodule.zero_mem _) h).trans (Functor.map_zero _ _ _)

/-- The summand of a shifted sequence cut out by an idempotent combination of diagrams. -/
def summand (h : lam + R.seqWeight w = mu) (t : ℤ) (a : (quiver R).DiagramAlgebra k)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
        (hi : (presentation R P).Congr lam w w (a * a) a) :
    (presentation R P).Completion lam mu where
  X := (Mat_.embedding _).obj ⟨w, h, t⟩
  p := (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) a (by simpa using ha))
  idem := by
    rw [← Functor.map_comp, ShiftedPath.homMk_comp (S := presentation R P)]
    exact congrArg (Mat_.embedding _).map (ShiftedPath.homMk_eq (S := presentation R P) _ _ hi)

/-- Shifting a summand shifts its sequence. -/
def shiftBySummandIso (h : lam + R.seqWeight w = mu) (n : ℤ) {t t' : ℤ} (e : t + n = t')
    (a : (quiver R).DiagramAlgebra k) (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
    (hi : (presentation R P).Congr lam w w (a * a) a) :
    Completion.shiftBy n (summand (R := R) (P := P) h t a ha hi) ≅ summand h t' a ha hi :=
  have hM : ShiftedPath.shiftBy n (⟨w, h, t⟩ : (presentation R P).ShiftedPath lam mu) = ⟨w, h, t'⟩
      :=
    ShiftedPath.ext' rfl e
  Mat_.karoubiDiagonalIso (fun _ => eqToIso hM) fun i j => by
    cases i; cases j
    show (ShiftedPath.shiftFunctor n).map (ShiftedPath.homMk (S := presentation R P)
        (M := ⟨w, h, t⟩) (N := ⟨w, h, t⟩) a (by simpa using ha)) ≫ eqToHom hM =
      eqToHom hM ≫ ShiftedPath.homMk (S := presentation R P) (M := ⟨w, h, t'⟩) (N := ⟨w, h, t'⟩) a
        (by simpa using ha)
    exact ShiftedPath.mk_comp_eqToHom hM hM _ _ rfl

lemma T_smul_of_summand (h : lam + R.seqWeight w = mu) (a : (quiver R).DiagramAlgebra k)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
        (hi : (presentation R P).Congr lam w w (a * a) a) (n t : ℤ) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of (summand h t a ha hi) =
      K0.of (summand h (t + n) a ha hi) := by
  have h1 : ∀ t, (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • K0.of (summand h t a ha hi) =
      K0.of (summand h (t + 1) a ha hi) := fun t =>
    (K0.T_one_smul_of _).trans (SplitK0.of_eq_of_iso (shiftBySummandIso h 1 rfl a ha hi))
  induction n using Int.induction_on generalizing t with
  | zero => rw [LaurentPolynomial.T_zero, one_smul, add_zero]
  | succ i ih => rw [add_comm (i : ℤ), LaurentPolynomial.T_add, mul_smul, ih, h1, add_assoc,
      add_comm (i : ℤ)]
  | pred i ih =>
    have h' := h1 (t + (-i - 1))
    rw [show t + (-(i : ℤ) - 1) + 1 = t + -i by ring, ← ih t] at h'
    rw [sub_eq_add_neg, add_comm (-(i : ℤ)), LaurentPolynomial.T_add, mul_smul, ← h', ← mul_smul,
      ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_smul,
      add_comm (-1 : ℤ), ← sub_eq_add_neg]

lemma of_summand_eq (h : lam + R.seqWeight w = mu) (t t' : ℤ)
    (a b c d : (quiver R).DiagramAlgebra k)
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
        (hb : b ∈ (quiver R).homogeneousDiagrams k lam w w 0)
    (ha' : (presentation R P).Congr lam w w (a * a) a) (hb' : (presentation R P).Congr lam w w
        (b * b)
        b)
    (hc : c ∈ (quiver R).homogeneousDiagrams k lam w w (t - t'))
    (hd : d ∈ (quiver R).homogeneousDiagrams k lam w w (t' - t))
    (hac : (presentation R P).Congr lam w w (a * c) c) (hcb : (presentation R P).Congr lam w w
        (c * b)
        c)
    (hbd : (presentation R P).Congr lam w w (b * d) d) (hda : (presentation R P).Congr lam w w
        (d * a)
        d)
    (hcd : (presentation R P).Congr lam w w (c * d) a) (hdc : (presentation R P).Congr lam w w
        (d * c)
        b) :
    K0.of (summand (R := R) (P := P) h t a ha ha') = K0.of (summand h t' b hb hb') := by
  let F := summand (R := R) (P := P) h t a ha ha'
  let G := summand (R := R) (P := P) h t' b hb hb'
  let u : F.X ⟶ G.X :=
    (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) (M := ⟨w, h, t⟩) (N := ⟨w, h,
        t'⟩) c
        hc)
  let v : G.X ⟶ F.X :=
    (Mat_.embedding _).map (ShiftedPath.homMk (S := presentation R P) (M := ⟨w, h, t'⟩) (N := ⟨w, h,
        t⟩) d
        hd)
  have hu₁ : F.p ≫ u = u := by
    exact embedding_map_comp _ _ _ hac
  have hu₂ : u ≫ G.p = u := by
    exact embedding_map_comp _ _ _ hcb
  have hv₁ : G.p ≫ v = v := by
    exact embedding_map_comp _ _ _ hbd
  have hv₂ : v ≫ F.p = v := by
    exact embedding_map_comp _ _ _ hda
  exact SplitK0.of_eq_of_iso
    { hom := ⟨u, show F.p ≫ u ≫ G.p = u by rw [hu₂, hu₁]⟩
      inv := ⟨v, show G.p ≫ v ≫ F.p = v by rw [hv₂, hv₁]⟩
      hom_inv_id := Karoubi.hom_ext _ _ (by
        show u ≫ v = F.p
        exact embedding_map_comp _ _ _ hcd)
      inv_hom_id := Karoubi.hom_ext _ _ (by
        show v ≫ u = G.p
        exact embedding_map_comp _ _ _ hdc) }

open SignedIndex

lemma dividedIdempotentDiagram_two (s : SignedIndex I) :
    dividedIdempotentDiagram k R s 2 = strandCrossing k R s 2 0 * strandDot k R s 2 0 := by
  simp [dividedIdempotentDiagram, longestWord, descendingWord, staircase, initialProduct]

variable (R P) in
/-- The first divided power is the generating 1-morphism. -/
def dividedPowerOneIso (s : SignedIndex I)
    (h : lam + R.seqWeight (List.replicate 1 s) = mu) :
    dividedPower R P s 1 h ≅ Completion.of ⟨[s], h, 0⟩ := by
  have hM : (⟨List.replicate 1 s, h, -((D.d s.index : ℤ) * (1 : ℕ).choose 2)⟩ :
      (presentation R P).ShiftedPath lam mu) = ⟨[s], h, 0⟩ := ShiftedPath.ext' rfl (by simp)
  refine Mat_.karoubiDiagonalIso (fun _ => eqToIso hM) fun i j => ?_
  cases i; cases j
  refine (ShiftedPath.mk_comp_eqToHom hM hM (a := dividedIdempotentDiagram k R s 1) (b := 1)
    (by simpa using dividedIdempotentDiagram_mem R lam s 1)
    (by simpa using one_mem_homogeneousDiagrams (Q := quiver R) lam [s]) ?_).trans ?_
  · simp [dividedIdempotentDiagram, longestWord, descendingWord, staircase, initialProduct]
  · exact congrArg (eqToHom hM ≫ ·) (Mat_.id_apply_self ((Mat_.embedding _).obj
      (⟨[s], h, 0⟩ : (presentation R P).ShiftedPath lam mu)) PUnit.unit).symm

variable (R P) in
lemma nilHeckeRelations (lam : X) (s : SignedIndex I) (m : ℕ) :
    NilHeckeRelations (A := (presentation R P).EndRing lam (List.replicate m s)) m
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandCrossing_mem s m a⟩)
      (fun a => (presentation R P).toEndRing lam _ ⟨_, strandDot_mem s m a⟩) := by
  cases s with
  | pos i => exact nilHeckeRelations_pos R P lam i m
  | neg i => exact nilHeckeRelations_neg R P lam i m

/-- A sequence is the sum of two shifts of the summand cut out by an idempotent `a`, given maps
`c, d` and `c', d'` through them. -/
lemma nonempty_iso_biprod_summand (h : lam + R.seqWeight w = mu) (t t' : ℤ)
    {a c d c' d' : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k lam w w 0)
    (hi : (presentation R P).Congr lam w w (a * a) a)
    (hc : c ∈ (quiver R).homogeneousDiagrams k lam w w (0 - t))
    (hd : d ∈ (quiver R).homogeneousDiagrams k lam w w (t - 0))
    (hc' : c' ∈ (quiver R).homogeneousDiagrams k lam w w (0 - t'))
    (hd' : d' ∈ (quiver R).homogeneousDiagrams k lam w w (t' - 0))
    (hca : (presentation R P).Congr lam w w (c * a) c)
    (had : (presentation R P).Congr lam w w (a * d) d)
    (hca' : (presentation R P).Congr lam w w (c' * a) c')
    (had' : (presentation R P).Congr lam w w (a * d') d')
    (hdc : (presentation R P).Congr lam w w (d * c) a)
    (hdc' : (presentation R P).Congr lam w w (d' * c') a)
    (h₀ : (presentation R P).Congr lam w w (d * c') 0)
    (h₀' : (presentation R P).Congr lam w w (d' * c) 0)
    (hone : (presentation R P).Congr lam w w (c * d + c' * d') 1) :
    Nonempty (Completion.of (⟨w, h, 0⟩ : (presentation R P).ShiftedPath lam mu) ≅
      summand (R := R) (P := P) h t a ha hi ⊞ summand (R := R) (P := P) h t' a ha hi) := by
  let bic : Limits.BinaryBicone (summand (R := R) (P := P) h t a ha hi)
      (summand (R := R) (P := P) h t' a ha hi) :=
    { pt := Completion.of ⟨w, h, 0⟩
      fst := ⟨(Mat_.embedding _).map (ShiftedPath.homMk (M := ⟨w, h, 0⟩) (N := ⟨w, h, t⟩) c hc),
        (Category.id_comp _).trans (embedding_map_comp _ _ _ hca)⟩
      snd := ⟨(Mat_.embedding _).map (ShiftedPath.homMk (M := ⟨w, h, 0⟩) (N := ⟨w, h, t'⟩) c' hc'),
        (Category.id_comp _).trans (embedding_map_comp _ _ _ hca')⟩
      inl := ⟨(Mat_.embedding _).map (ShiftedPath.homMk (M := ⟨w, h, t⟩) (N := ⟨w, h, 0⟩) d hd),
        (congrArg _ (Category.comp_id _)).trans (embedding_map_comp _ _ _ had)⟩
      inr := ⟨(Mat_.embedding _).map (ShiftedPath.homMk (M := ⟨w, h, t'⟩) (N := ⟨w, h, 0⟩) d' hd'),
        (congrArg _ (Category.comp_id _)).trans (embedding_map_comp _ _ _ had')⟩
      inl_fst := Karoubi.hom_ext _ _ (embedding_map_comp _ _ _ hdc)
      inl_snd := Karoubi.hom_ext _ _ (embedding_map_comp_eq_zero _ _ h₀)
      inr_fst := Karoubi.hom_ext _ _ (embedding_map_comp_eq_zero _ _ h₀')
      inr_snd := Karoubi.hom_ext _ _ (embedding_map_comp _ _ _ hdc') }
  refine ⟨Limits.biprod.uniqueUpToIso _ _
    (Limits.isBinaryBilimitOfTotal bic (Karoubi.hom_ext _ _ ?_))⟩
  have hcd := mul_mem_homogeneousDiagrams hc hd (p := 0 - 0) (by ring)
  have hcd' := mul_mem_homogeneousDiagrams hc' hd' (p := 0 - 0) (by ring)
  let M : (presentation R P).ShiftedPath lam mu := ⟨w, h, 0⟩
  refine Eq.trans ?_ ((Mat_.embedding _).map_id M)
  refine Eq.trans (congrArg₂ (· + ·) (embedding_map_comp (M := M) (L := M) _ _ hcd (Congr.refl _))
    (embedding_map_comp (M := M) (L := M) _ _ hcd' (Congr.refl _))) ?_
  refine (Mat_.embedding _).map_add.symm.trans (congrArg _ ?_)
  exact ShiftedPath.homMk_eq (S := presentation R P) (M := M) (N := M) (add_mem hcd hcd')
    (by simpa using one_mem_homogeneousDiagrams (Q := quiver R) lam w) hone

variable (R P) in
/-- The square of a generating 1-morphism is `E^(2) {d_i} ⊕ E^(2) {-d_i}` in the completion. -/
theorem nonempty_square_iso (s : SignedIndex I)
    (h : lam + R.seqWeight (List.replicate 2 s) = mu) :
    Nonempty (Completion.of (⟨List.replicate 2 s, h, 0⟩ : (presentation R P).ShiftedPath lam mu) ≅
      (dividedPower R P s 2 h).shiftBy (D.d s.index : ℤ) ⊞
        (dividedPower R P s 2 h).shiftBy (-(D.d s.index : ℤ))) := by
  set w := List.replicate 2 s
  set δ : ℤ := D.dot s.index s.index with hδ
  let τ : (presentation R P).endDiagrams w := ⟨_, strandCrossing_mem s 2 0⟩
  let x₀ : (presentation R P).endDiagrams w := ⟨_, strandDot_mem s 2 0⟩
  let x₁ : (presentation R P).endDiagrams w := ⟨_, strandDot_mem s 2 1⟩
  let φ := (presentation R P).toEndRing lam w
  have key : ∀ {p q : (presentation R P).endDiagrams w}, φ p = φ q →
      (presentation R P).Congr lam w w (p : (quiver R).DiagramAlgebra k) q :=
    fun e => (toEndRing_eq_iff _).1 e
  have mτ : (τ : (quiver R).DiagramAlgebra k) ∈
      (quiver R).homogeneousDiagrams k lam w w (-δ) :=
    strandCrossing_mem_homogeneousDiagrams lam s 2 0
  have mx : ∀ a, strandDot k R s 2 a ∈ (quiver R).homogeneousDiagrams k lam w w δ :=
    strandDot_mem_homogeneousDiagrams lam s 2
  set e := τ * x₀ with he
  set b := -(x₁ * τ * x₀) with hb
  have me : (e : (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam w w 0 :=
    mul_mem_homogeneousDiagrams mτ (mx 0) (neg_add_cancel δ)
  have mb : (b : (quiver R).DiagramAlgebra k) ∈ (quiver R).homogeneousDiagrams k lam w w δ :=
    neg_mem (mul_mem_homogeneousDiagrams (mul_mem_homogeneousDiagrams (mx 1) mτ (p := 0) (by ring))
      (mx 0) (zero_add δ))
  -- the identities among the endomorphisms
  set t := φ τ
  set u := φ x₀
  set u' := φ x₁
  have hN := nilHeckeRelations R P lam s 2
  have hsq : t * t = 0 := hN.sq 0 (by norm_num)
  have h₁ : t * u - u' * t = 1 := hN.cross_dot 0 (by norm_num)
  have htut : t * u * t = t := by
    calc t * u * t = (1 + u' * t) * t := by rw [← h₁, sub_add_cancel]
      _ = t := by rw [add_mul, one_mul, mul_assoc, hsq, mul_zero, add_zero]
  have htu't : t * u' * t = -t := by
    have hu : u' * t = t * u - 1 := by rw [← h₁]; abel
    rw [mul_assoc, hu, mul_sub, ← mul_assoc, hsq, zero_mul, mul_one, zero_sub]
  have hee : φ e * φ e = φ e := by simp only [e, map_mul]; rw [← mul_assoc, htut]
  have heτ : φ e * t = t := by simp only [e, map_mul]; exact htut
  have hτe : t * φ e = 0 := by simp only [e, map_mul]; rw [← mul_assoc, hsq, zero_mul]
  have hτb : t * φ b = φ e := by
    simp only [e, b, map_neg, map_mul]
    show t * -(u' * t * u) = t * u
    rw [mul_neg, ← mul_assoc, ← mul_assoc, htu't, neg_mul, neg_neg]
  have hbe : φ b * φ e = φ b := by
    simp only [e, b, map_neg, map_mul]
    show -(u' * t * u) * (t * u) = -(u' * t * u)
    rw [neg_mul, mul_assoc u' t u, mul_assoc u' (t * u), ← mul_assoc (t * u) t u, htut]
  have heb : φ e * φ b = 0 := by
    have hu : u' * t = t * u - 1 := by rw [← h₁]; abel
    have hz : t * u * (u' * t) = 0 := by rw [hu, mul_sub, mul_one, ← mul_assoc, htut, sub_self]
    simp only [e, b, map_neg, map_mul]
    show t * u * -(u' * t * u) = 0
    rw [mul_neg, ← mul_assoc, hz, zero_mul, neg_zero]
  have hone : φ e * φ e + φ b * t = 1 := by
    rw [hee]
    simp only [e, b, map_neg, map_mul]
    show t * u + -(u' * t * u) * t = 1
    rw [neg_mul, mul_assoc u' t u, mul_assoc u', htut, ← sub_eq_add_neg, h₁]
  -- the biproduct
  have hm : dividedIdempotentDiagram k R s 2 ∈ (quiver R).homogeneousDiagrams k lam w w 0 :=
    dividedIdempotentDiagram_mem R lam s 2
  have he2 : (e : (quiver R).DiagramAlgebra k) = dividedIdempotentDiagram k R s 2 :=
    (dividedIdempotentDiagram_two s).symm
  have hi := isIdempotent_dividedIdempotentDiagram R P lam s 2
  have hce : (presentation R P).Congr lam w w ((e * e + b * τ : (presentation R P).endDiagrams w) :
      (quiver R).DiagramAlgebra k) 1 :=
    key (q := 1) ((map_add φ (e * e) (b * τ)).trans
      ((congrArg₂ (· + ·) (map_mul φ e e) (map_mul φ b τ)).trans (hone.trans (map_one φ).symm)))
  obtain ⟨i⟩ := nonempty_iso_biprod_summand (R := R) (P := P) h 0 (-δ) hm hi
    (c := e) (d := e) (c' := b) (d' := τ)
    (by simpa using me) (by simpa using me) (by simpa using mb) (by simpa using mτ)
    (he2 ▸ key (p := e * e) (by rw [map_mul, hee]))
    (he2 ▸ key (p := e * e) (by rw [map_mul, hee]))
    (he2 ▸ key (p := b * e) (by rw [map_mul, hbe]))
    (he2 ▸ key (p := e * τ) (by rw [map_mul, heτ]))
    (he2 ▸ key (p := e * e) (by rw [map_mul, hee]))
    (he2 ▸ key (p := τ * b) (by rw [map_mul, hτb]))
    (key (p := e * b) (q := 0) (by rw [map_mul, heb, map_zero]))
    (key (p := τ * e) (q := 0) (by rw [map_mul, hτe, map_zero]))
    hce
  have hd : δ = 2 * (D.d s.index : ℤ) := D.dot_self _
  refine ⟨i ≪≫ Limits.biprod.mapIso (shiftBySummandIso h _ ?_ _ hm hi).symm
    (shiftBySummandIso h _ ?_ _ hm hi).symm⟩ <;>
  · simp only [hd, Nat.choose_self, Nat.cast_one, mul_one]
    ring

variable (R P) in
/-- The class of the square is `(q^{d_i} + q^{-d_i})` times that of the divided power. -/
lemma ofPath_pair (s : SignedIndex I)
    (h : lam + R.seqWeight (List.replicate 2 s) = mu) :
    K0.ofPath (S := presentation R P) (List.replicate 2 s) h =
      ((LaurentPolynomial.T (D.d s.index : ℤ) + LaurentPolynomial.T (-(D.d s.index : ℤ))) :
        LaurentPolynomial ℤ) • K0.of (dividedPower R P s 2 h) := by
  obtain ⟨i⟩ := nonempty_square_iso R P s h
  have hT : ∀ n : ℤ, K0.of ((dividedPower R P s 2 h).shiftBy n) =
      (LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of (dividedPower R P s 2 h) := fun n =>
    (SplitK0.of_eq_of_iso (shiftBySummandIso h n rfl _ (dividedIdempotentDiagram_mem R lam s 2)
      (isIdempotent_dividedIdempotentDiagram R P lam s 2))).trans
    (T_smul_of_summand h _ _ _ n _).symm
  rw [add_smul, ← hT, ← hT]
  exact (SplitK0.of_eq_of_iso i).trans (SplitK0.of_biprod _ _)

end CategorifiedQuantumGroup

end Canon
