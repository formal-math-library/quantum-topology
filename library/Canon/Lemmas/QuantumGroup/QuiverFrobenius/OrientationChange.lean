/-
Reversing arrows of a quiver between different vertices.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentCrossing
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.EdgeSymmetry
import Canon.Lemmas.ChainFactorization.QuiverMomentReflection

/-!
# Reversing an arrow

For an edge pair `(X, D)` with `S = (1 + c X D)⁻¹` the matrices `(D, -S X)` form an edge pair for
the reversed arrow, with the factors inverted; so do `(-U D, X)` for `U = (1 + c D X)⁻¹`.

* `QuantumGroup.QuiverFrobenius.IsEdgePair.reverse`, `IsEdgePair.reverse'`: the two reversed pairs.
* `QuantumGroup.QuiverFrobenius.reorient`: a family on the reoriented quiver.
-/

noncomputable section

universe u v w

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N M : ℕ}

/-- The reversed pair at two different vertices. -/
theorem isEdgePair_reverse_at {V : Type*} [DecidableEq V] {d : V → ℕ} {s t : V} (hst : s ≠ t)
    {X : Matrix (Fin (d s)) (Fin (d t)) B} {D : Matrix (Fin (d t)) (Fin (d s)) B}
    (h : IsEdgePair q X D) {S : Matrix (Fin (d s)) (Fin (d s)) B}
    (h₁ : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * S = 1)
    (h₂ : S * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1) : IsEdgePair q D (-(S * X)) := by
  obtain ⟨hX, hD⟩ := crosses_source h hst h₁ h₂
  unfold Crosses Braiding.conj at hX hD
  simp only [Braiding.symm] at hX hD
  have hxx := (exch_iff_braid hst X).1 h.xx
  have hdx := (dx_iff_braid hst X D).1 h.dx
  have hrefl : IsReflection q S := h.momentFactor_inv_reflection h₁ h₂
  rw [isReflection_iff_braid] at hrefl
  have hH : (stdBraiding B q d).hom s s = (braidUnit q B (d s)).val := stdBraiding_hom_self q s
  rw [← hH] at hrefl
  set H := (stdBraiding B q d).hom with hHdef
  set I := (stdBraiding B q d).inv with hIdef
  have hIH : ∀ v w, I v w * H w v = 1 := (stdBraiding B q d).inv_hom
  have hHI : ∀ v w, H v w * I w v = 1 := (stdBraiding B q d).hom_inv
  have ht : I t s = H t s := by simp [H, I, stdBraiding_hom_ne q hst.symm,
    stdBraiding_inv_ne q hst.symm]
  have hs : I s t = H s t := by simp [H, I, stdBraiding_hom_ne q hst, stdBraiding_inv_ne q hst]
  set c : k := (q : k) - ↑q⁻¹
  have key : legOne X (d s) * H t s * legOne S (d t) =
      H s s * legOne S (d s) * H s s * legOne X (d s) * H t s := by
    have e := congrArg (H s s * ·) hX
    simp only [← Matrix.mul_assoc, hHI, Matrix.one_mul, ht] at e
    exact e.symm
  refine ⟨h.dd, (exch_iff_braid hst _).2 ?_, (dx_iff_braid hst.symm _ _).2 ?_⟩
  · simp only [legOne_neg, legOne_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
    rw [← hHdef]
    have e : legOne S (d s) * legOne X (d s) * H t s * (legOne S (d t) * legOne X (d t)) =
        legOne S (d s) * H s s * legOne S (d s) * H s s *
          (legOne X (d s) * H t s * legOne X (d t)) := by
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (legOne S (d s)) (legOne X (d s)), Matrix.mul_assoc (legOne S (d s)),
        key]
      simp only [Matrix.mul_assoc]
    rw [e]
    set W := legOne S (d s) * H s s * legOne S (d s) * H s s with hW
    have hc : H s s * W = W * H s s := by
      calc H s s * W = H s s * legOne S (d s) * H s s * legOne S (d s) * H s s := by
            simp only [hW, Matrix.mul_assoc]
        _ = W * H s s := by rw [hrefl]
    rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc W, hxx, Matrix.mul_assoc W]
  · simp only [legOne_neg, legOne_mul, Matrix.neg_mul, Matrix.mul_neg]
    rw [← hHdef, ← hIdef]
    have e1 : legOne X (d t) * H t t * legOne D (d t) =
        H s t * (legOne D (d s) * I s s * legOne X (d s) - 1) * H t s := by
      rw [hdx, add_sub_cancel_right]
      simp only [Matrix.mul_assoc]
      rw [show H s t * H t s = 1 by rw [← hs, hIH], Matrix.mul_one, ← Matrix.mul_assoc (H s t),
        show H s t * H t s = 1 by rw [← hs, hIH], Matrix.one_mul]
    have e2 : legOne X (d t) * I t t * legOne D (d t) =
        H s t * (legOne D (d s) * I s s * legOne X (d s)) * H t s -
          legOne (1 + c • (X * D)) (d t) := by
      have hi : I t t = H t t - c • 1 := by
        rw [eq_sub_iff_add_eq]; exact (stdBraiding_hom_eq_inv_add q t).symm
      rw [hi, Matrix.mul_sub, Matrix.sub_mul, e1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
        legOne_one_add_smul, legOne_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        show H s t * H t s = 1 by rw [← hs, hIH], sub_sub]
    have e3 : legOne S (d t) * (H s t * legOne D (d s) * I s s) =
        H s t * legOne D (d s) * H s s * legOne S (d s) := by
      rw [hD, hs]
    have e4 : legOne S (d t) * legOne X (d t) * I t t * legOne D (d t) =
        H s t * (legOne D (d s) * H s s * (legOne S (d s) * legOne X (d s))) * H t s - 1 := by
      rw [Matrix.mul_assoc (legOne S (d t)), Matrix.mul_assoc (legOne S (d t)), e2, Matrix.mul_sub,
        ← legOne_mul S, h₂, legOne_one]
      simp only [← Matrix.mul_assoc] at e3 ⊢
      rw [e3]
    rw [e4, neg_sub, sub_eq_neg_add]

/-- **The reversed pair `(D, -S X)`** for `S = (1 + c X D)⁻¹`. -/
theorem IsEdgePair.reverse {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
    (h : IsEdgePair q X D) {S : Matrix (Fin N) (Fin N) B}
    (h₁ : (1 + ((q : k) - ↑q⁻¹) • (X * D)) * S = 1)
    (h₂ : S * (1 + ((q : k) - ↑q⁻¹) • (X * D)) = 1) : IsEdgePair q D (-(S * X)) :=
  isEdgePair_reverse_at (d := ![N, M]) (s := 0) (t := 1) (by decide) h h₁ h₂

/-- **The reversed pair `(-U D, X)`** for `U = (1 + c D X)⁻¹`. -/
theorem IsEdgePair.reverse' {X : Matrix (Fin N) (Fin M) B} {D : Matrix (Fin M) (Fin N) B}
    (h : IsEdgePair q X D) {U : Matrix (Fin M) (Fin M) B}
    (h₁ : (1 + ((q : k) - ↑q⁻¹) • (D * X)) * U = 1)
    (h₂ : U * (1 + ((q : k) - ↑q⁻¹) • (D * X)) = 1) : IsEdgePair q (-(U * D)) X := by
  have hm : ∀ {a b c : ℕ} (P : Matrix (Fin a) (Fin b) B) (P' : Matrix (Fin b) (Fin c) B),
      P.submatrix Fin.rev Fin.rev * P'.submatrix Fin.rev Fin.rev =
        (P * P').submatrix Fin.rev Fin.rev := fun P P' =>
    Matrix.submatrix_mul_equiv P P' _ Fin.revPerm _
  have h1 : (1 : Matrix (Fin M) (Fin M) B).submatrix Fin.rev Fin.rev = 1 :=
    Matrix.submatrix_one_equiv Fin.revPerm
  have hY : 1 + (((q⁻¹ : kˣ) : k) - ((q⁻¹⁻¹ : kˣ) : k)) •
      (-D.submatrix Fin.rev Fin.rev * X.submatrix Fin.rev Fin.rev) =
      (1 + ((q : k) - ((q⁻¹ : kˣ) : k)) • (D * X)).submatrix Fin.rev Fin.rev := by
    rw [Matrix.neg_mul, smul_neg, ← neg_smul, neg_sub, inv_inv, hm, Matrix.submatrix_add,
      Matrix.submatrix_smul, Pi.add_apply, Pi.add_apply, h1, Pi.smul_apply, Pi.smul_apply]
  have e := (h.symm.reverse (S := U.submatrix Fin.rev Fin.rev) (by rw [hY, hm, h₁, h1])
    (by rw [hY, hm, h₂, h1])).symm
  rw [Matrix.mul_neg, neg_neg, hm, inv_inv] at e
  simp only [Matrix.submatrix_submatrix, Function.comp_def, Fin.rev_rev] at e
  exact e

section Casts

variable {V : Type*} (d : V → ℕ)

/-- A matrix read at equal vertices. -/
def castMat {r c r' c' : V} (hr : r = r') (hc : c = c') (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    Matrix (Fin (d r')) (Fin (d c')) B :=
  P.submatrix (Fin.cast (congrArg d hr.symm)) (Fin.cast (congrArg d hc.symm))

variable {d} {r c r' c' : V} (hr : r = r') (hc : c = c')

omit [Ring B] in
theorem castMat_rfl (P : Matrix (Fin (d r)) (Fin (d c)) B) : castMat d rfl rfl P = P := rfl

omit [Ring B] in
theorem castMat_castMat {r'' c'' : V} (hr' : r' = r'') (hc' : c' = c'')
    (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    castMat d hr' hc' (castMat d hr hc P) = castMat d (hr.trans hr') (hc.trans hc') P := rfl

theorem castMat_mul {c₂ c₂' : V} (hc₂ : c₂ = c₂') (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (P' : Matrix (Fin (d c)) (Fin (d c₂)) B) :
    castMat d hr hc P * castMat d hc hc₂ P' = castMat d hr hc₂ (P * P') := by
  subst hr hc hc₂
  rfl

theorem castMat_one : castMat d hr hr (1 : Matrix (Fin (d r)) (Fin (d r)) B) = 1 := by
  subst hr
  rfl

theorem castMat_neg (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    castMat d hr hc (-P) = -castMat d hr hc P := rfl

theorem castMat_one_add_smul (a : k) (P : Matrix (Fin (d r)) (Fin (d r)) B) :
    castMat d hr hr (1 + a • P) = 1 + a • castMat d hr hr P := by
  subst hr
  rfl

theorem map_castMat {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] C)
    (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    (castMat d hr hc P).map f = castMat d hr hc (P.map f) := rfl

theorem isEdgePair_castMat {X : Matrix (Fin (d r)) (Fin (d c)) B}
    {D : Matrix (Fin (d c)) (Fin (d r)) B} (h : IsEdgePair q X D) :
    IsEdgePair q (castMat d hr hc X) (castMat d hc hr D) := by
  subst hr hc
  exact h

theorem isLoopPair_castMat (he : r' = c') (X : Matrix (Fin (d r)) (Fin (d c)) B)
    (D : Matrix (Fin (d c)) (Fin (d r)) B)
    (h : IsLoopPair q (X.submatrix id (Fin.cast (congrArg d ((hr.trans he).trans hc.symm))))
      (D.submatrix (Fin.cast (congrArg d ((hr.trans he).trans hc.symm))) id)) :
    IsLoopPair q ((castMat d hr hc X).submatrix id (Fin.cast (congrArg d he)))
      ((castMat d hc hr D).submatrix (Fin.cast (congrArg d he)) id) := by
  subst hr hc
  exact h

variable [DecidableEq V]

theorem isBraidPair_castMat {s t s' t' : V} (hs : s = s') (ht : t = t')
    {P : Matrix (Fin (d r)) (Fin (d c)) B} {P' : Matrix (Fin (d s)) (Fin (d t)) B}
    (h : IsBraidPair q d P P') : IsBraidPair q d (castMat d hr hc P) (castMat d hs ht P') := by
  subst hr hc hs ht
  exact h

theorem isBraidPair_neg_left {s t : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d s)) (Fin (d t)) B} (h : IsBraidPair q d P P') :
    IsBraidPair q d (-P) P' := by
  rw [isBraidPair_iff] at h ⊢
  rw [legOne_neg, legOne_neg, Matrix.mul_neg, Matrix.neg_mul, h]

theorem isBraidPair_neg_right {s t : V} {P : Matrix (Fin (d r)) (Fin (d c)) B}
    {P' : Matrix (Fin (d s)) (Fin (d t)) B} (h : IsBraidPair q d P P') :
    IsBraidPair q d P (-P') := by
  rw [isBraidPair_iff] at h ⊢
  simp only [braidConj, legTwo_neg, Matrix.mul_neg, Matrix.neg_mul] at h ⊢
  rw [h]

end Casts

section Quiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] {d : Q.I₀ → ℕ}
  {s' t' : Q.I₁ → Q.I₀}

/-- The quiver with the arrows of `Q` and other ends. -/
abbrev reoriented (Q : SourceTargetQuiver.{u, v}) (s' t' : Q.I₁ → Q.I₀) :
    SourceTargetQuiver.{u, v} := ⟨Q.I₀, Q.I₁, s', t'⟩

variable (s' t') in
/-- The new ends of each arrow are the old ones in one of the two orders. -/
def IsReorientation : Prop :=
  ∀ e, (s' e = Q.s e ∧ t' e = Q.t e) ∨ (s' e = Q.t e ∧ t' e = Q.s e)

omit [DecidableEq Q.I₀] in
theorem IsReorientation.rev (hor : IsReorientation s' t') {e : Q.I₁}
    (h : ¬(s' e = Q.s e ∧ t' e = Q.t e)) :
    Q.t e = s' e ∧ Q.s e = t' e ∧ Q.s e ≠ Q.t e := by
  have h' := (hor e).resolve_left h
  exact ⟨h'.1.symm, h'.2.symm, fun E => h ⟨h'.1.trans E.symm, h'.2.trans E⟩⟩

variable (hor : IsReorientation s' t') (G : Q.MatrixFamily d B)
  (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
  (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B)
  (X' : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B)
  (D' : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B)

/-- A family on the reoriented quiver, given by new matrices at the reversed arrows. -/
def reorient : (reoriented Q s' t').MatrixFamily d B
  | .inl e => if h : s' e = Q.s e ∧ t' e = Q.t e then castMat d h.1.symm h.2.symm (G (.inl e))
    else castMat d (hor.rev h).1 (hor.rev h).2.1 (X' e)
  | .inr e => if h : s' e = Q.s e ∧ t' e = Q.t e then castMat d h.2.symm h.1.symm (G (.inr e))
    else castMat d (hor.rev h).2.1 (hor.rev h).1 (D' e)

/-- The inverse source factors of the reoriented family. -/
def reorientSourceInv (c : k) (e : Q.I₁) : Matrix (Fin (d (s' e))) (Fin (d (s' e))) B :=
  if h : s' e = Q.s e ∧ t' e = Q.t e then castMat d h.1.symm h.1.symm (Gs e)
  else castMat d (hor.rev h).1 (hor.rev h).1 (targetFactor c G e)

/-- The inverse target factors of the reoriented family. -/
def reorientTargetInv (c : k) (e : Q.I₁) : Matrix (Fin (d (t' e))) (Fin (d (t' e))) B :=
  if h : s' e = Q.s e ∧ t' e = Q.t e then castMat d h.2.symm h.2.symm (Gt e)
  else castMat d (hor.rev h).2.1 (hor.rev h).2.1 (sourceFactor c G e)

variable (c : k) {G Gs Gt X' D'}

omit [Ring B] in
theorem reorient_inl_same {e : Q.I₁} (h : s' e = Q.s e ∧ t' e = Q.t e) :
    reorient hor G X' D' (.inl e) = castMat d h.1.symm h.2.symm (G (.inl e)) := dif_pos h

omit [Ring B] in
theorem reorient_inr_same {e : Q.I₁} (h : s' e = Q.s e ∧ t' e = Q.t e) :
    reorient hor G X' D' (.inr e) = castMat d h.2.symm h.1.symm (G (.inr e)) := dif_pos h

omit [Ring B] in
theorem reorient_inl_rev {e : Q.I₁} (h : ¬(s' e = Q.s e ∧ t' e = Q.t e)) :
    reorient hor G X' D' (.inl e) = castMat d (hor.rev h).1 (hor.rev h).2.1 (X' e) := dif_neg h

omit [Ring B] in
theorem reorient_inr_rev {e : Q.I₁} (h : ¬(s' e = Q.s e ∧ t' e = Q.t e)) :
    reorient hor G X' D' (.inr e) = castMat d (hor.rev h).2.1 (hor.rev h).1 (D' e) := dif_neg h

/-- A homomorphism acts on a reoriented family through its parts. -/
theorem map_reorient {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] C)
    (x : (reoriented Q s' t').I₁ ⊕ (reoriented Q s' t').I₁) :
    (reorient hor G X' D' x).map f = reorient hor (fun x => (G x).map f) (fun e => (X' e).map f)
      (fun e => (D' e).map f) x := by
  rcases x with e | e <;> by_cases h : s' e = Q.s e ∧ t' e = Q.t e
  · rw [reorient_inl_same hor h, reorient_inl_same hor h]; rfl
  · rw [reorient_inl_rev hor h, reorient_inl_rev hor h]; rfl
  · rw [reorient_inr_same hor h, reorient_inr_same hor h]; rfl
  · rw [reorient_inr_rev hor h, reorient_inr_rev hor h]; rfl

omit [Ring B] in
/-- Reorienting back gives the family again. -/
theorem reorient_cancel (hor' : IsReorientation (Q := reoriented Q s' t') Q.s Q.t)
    {G' : (reoriented Q s' t').MatrixFamily d B}
    {Y : ∀ e : Q.I₁, Matrix (Fin (d (t' e))) (Fin (d (s' e))) B}
    {Z : ∀ e : Q.I₁, Matrix (Fin (d (s' e))) (Fin (d (t' e))) B}
    (hG : ∀ x, G x = reorient (Q := reoriented Q s' t') hor' G' Y Z x)
    (hX : ∀ e (h : ¬(s' e = Q.s e ∧ t' e = Q.t e)),
      castMat d (hor.rev h).1 (hor.rev h).2.1 (X' e) = G' (.inl e))
    (hD : ∀ e (h : ¬(s' e = Q.s e ∧ t' e = Q.t e)),
      castMat d (hor.rev h).2.1 (hor.rev h).1 (D' e) = G' (.inr e))
    (x : (reoriented Q s' t').I₁ ⊕ (reoriented Q s' t').I₁) :
    reorient hor G X' D' x = G' x := by
  rcases x with e | e <;> by_cases h : s' e = Q.s e ∧ t' e = Q.t e
  · rw [reorient_inl_same hor h, hG]
    unfold reorient
    simp only
    rw [dif_pos ⟨h.1.symm, h.2.symm⟩]
    rfl
  · exact (reorient_inl_rev hor h).trans (hX e h)
  · rw [reorient_inr_same hor h, hG]
    unfold reorient
    simp only
    rw [dif_pos ⟨h.1.symm, h.2.symm⟩]
    rfl
  · exact (reorient_inr_rev hor h).trans (hD e h)

theorem sourceFactor_reorient_same {e : Q.I₁} (h : s' e = Q.s e ∧ t' e = Q.t e) :
    sourceFactor c (reorient hor G X' D') e =
      castMat d h.1.symm h.1.symm (sourceFactor c G e) := by
  unfold sourceFactor reorient
  simp only [dif_pos h]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.1.symm.trans (h1.trans h.2)) h2
  · exact absurd (h.1.trans (h2.trans h.2.symm)) h1
  · exact (congrArg (fun Z => 1 + c • Z) (castMat_mul _ _ _ _ _)).trans
      (castMat_one_add_smul _ _ _).symm

theorem targetFactor_reorient_same {e : Q.I₁} (h : s' e = Q.s e ∧ t' e = Q.t e) :
    targetFactor c (reorient hor G X' D') e =
      castMat d h.2.symm h.2.symm (targetFactor c G e) := by
  unfold targetFactor reorient
  simp only [dif_pos h]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.1.symm.trans (h1.trans h.2)) h2
  · exact absurd (h.1.trans (h2.trans h.2.symm)) h1
  · exact (congrArg (fun Z => 1 + c • Z) (castMat_mul _ _ _ _ _)).trans
      (castMat_one_add_smul _ _ _).symm

theorem sourceFactor_reorient_rev {e : Q.I₁} (h : ¬(s' e = Q.s e ∧ t' e = Q.t e)) :
    sourceFactor c (reorient hor G X' D') e =
      castMat d (hor.rev h).1 (hor.rev h).1 (1 + c • (X' e * D' e)) := by
  obtain ⟨h1, h2, h3⟩ := hor.rev h
  have hne : ¬(reoriented Q s' t').s e = (reoriented Q s' t').t e := fun E =>
    h3 (h2.trans (E.symm.trans h1.symm))
  unfold sourceFactor
  rw [dif_neg hne, castMat_one_add_smul]
  unfold reorient
  simp only [dif_neg h]
  exact congrArg (fun Z => 1 + c • Z) (castMat_mul _ _ _ _ _)

theorem targetFactor_reorient_rev {e : Q.I₁} (h : ¬(s' e = Q.s e ∧ t' e = Q.t e)) :
    targetFactor c (reorient hor G X' D') e =
      castMat d (hor.rev h).2.1 (hor.rev h).2.1 (1 + c • (D' e * X' e)) := by
  obtain ⟨h1, h2, h3⟩ := hor.rev h
  have hne : ¬(reoriented Q s' t').s e = (reoriented Q s' t').t e := fun E =>
    h3 (h2.trans (E.symm.trans h1.symm))
  unfold targetFactor
  rw [dif_neg hne, castMat_one_add_smul]
  unfold reorient
  simp only [dif_neg h]
  exact congrArg (fun Z => 1 + c • Z) (castMat_mul _ _ _ _ _)

variable [LinearOrder Q.I₁]

/-- **The relations of a reoriented family.** -/
theorem IsLocalizedFamily.reorient (h : IsLocalizedFamily q G Gs Gt)
    (hpair : ∀ e, ¬(s' e = Q.s e ∧ t' e = Q.t e) → IsEdgePair q (X' e) (D' e))
    (hfs : ∀ e, ¬(s' e = Q.s e ∧ t' e = Q.t e) →
      (1 + ((q : k) - ↑q⁻¹) • (X' e * D' e)) * targetFactor ((q : k) - ↑q⁻¹) G e = 1 ∧
        targetFactor ((q : k) - ↑q⁻¹) G e * (1 + ((q : k) - ↑q⁻¹) • (X' e * D' e)) = 1)
    (hft : ∀ e, ¬(s' e = Q.s e ∧ t' e = Q.t e) →
      (1 + ((q : k) - ↑q⁻¹) • (D' e * X' e)) * sourceFactor ((q : k) - ↑q⁻¹) G e = 1 ∧
        sourceFactor ((q : k) - ↑q⁻¹) G e * (1 + ((q : k) - ↑q⁻¹) • (D' e * X' e)) = 1)
    (hX : ∀ e f, ¬(s' e = Q.s e ∧ t' e = Q.t e) → e < f →
      ∀ {r c : Q.I₀} (P : Matrix (Fin (d r)) (Fin (d c)) B),
        IsBraidPair q d (G (.inl e)) P → IsBraidPair q d (G (.inr e)) P →
          IsBraidPair q d (X' e) P ∧ IsBraidPair q d (D' e) P)
    (hY : ∀ e f, ¬(s' e = Q.s e ∧ t' e = Q.t e) → f < e →
      ∀ {r c : Q.I₀} (P : Matrix (Fin (d r)) (Fin (d c)) B),
        IsBraidPair q d P (G (.inl e)) → IsBraidPair q d P (G (.inr e)) →
          IsBraidPair q d P (X' e) ∧ IsBraidPair q d P (D' e)) :
    IsLocalizedFamily q (Q := reoriented Q s' t') (QuiverFrobenius.reorient (Q := Q) hor G X' D')
      (reorientSourceInv (Q := Q) hor G Gs ((q : k) - ↑q⁻¹))
      (reorientTargetInv (Q := Q) hor G Gt ((q : k) - ↑q⁻¹)) := by
  have left : ∀ (e f : Q.I₁) (y : (reoriented Q s' t').I₁ ⊕ (reoriented Q s' t').I₁), e < f →
      Sum.elim id id y = f → ∀ {r c : Q.I₀} (P : Matrix (Fin (d r)) (Fin (d c)) B),
        IsBraidPair q d P (G (.inl f)) → IsBraidPair q d P (G (.inr f)) →
          IsBraidPair q d P (QuiverFrobenius.reorient hor G X' D' y) := by
    intro e f y hef hy r c P h1 h2
    rcases y with a | a <;> (change a = f at hy; subst hy) <;>
      by_cases ha : s' a = Q.s a ∧ t' a = Q.t a <;>
      simp only [QuiverFrobenius.reorient, ha, not_false_eq_true, dif_pos, dif_neg, and_self]
    · exact isBraidPair_castMat rfl rfl _ _ h1
    · exact isBraidPair_castMat rfl rfl _ _ (hY a e ha hef P h1 h2).1
    · exact isBraidPair_castMat rfl rfl _ _ h2
    · exact isBraidPair_castMat rfl rfl _ _ (hY a e ha hef P h1 h2).2
  refine ⟨⟨fun e he => ?_, fun e he => ?_, fun x y hxy => ?_⟩, fun e => ?_, fun e => ?_,
    fun e => ?_, fun e => ?_⟩
  · have hs : s' e = Q.s e ∧ t' e = Q.t e := by
      by_contra hs
      obtain ⟨h1, h2, h3⟩ := hor.rev hs
      exact h3 (h2.trans (he.symm.trans h1.symm))
    have hl := h.loop e (hs.1.symm.trans (he.trans hs.2))
    simp only [QuiverFrobenius.reorient, dif_pos hs]
    revert hl
    generalize G (.inl e) = A
    generalize G (.inr e) = D
    intro hl
    exact isLoopPair_castMat hs.1.symm hs.2.symm he _ _ hl
  · by_cases hs : s' e = Q.s e ∧ t' e = Q.t e
    · have he' : Q.s e ≠ Q.t e := fun E => he (hs.1.trans (E.trans hs.2.symm))
      simp only [QuiverFrobenius.reorient, dif_pos hs]
      exact isEdgePair_castMat _ _ (h.edge e he')
    · simp only [QuiverFrobenius.reorient, dif_neg hs]
      exact isEdgePair_castMat _ _ (hpair e hs)
  · rcases x with e | e <;> by_cases hs : s' e = Q.s e ∧ t' e = Q.t e <;>
      simp only [QuiverFrobenius.reorient, hs, not_false_eq_true, dif_pos, dif_neg, and_self] <;>
      [skip; skip; skip; skip] <;>
      rcases y with f | f <;>
      refine left e f _ hxy rfl _ ?_ ?_ <;>
      first
        | exact isBraidPair_castMat _ _ rfl rfl (h.braid (.inl e) (.inl f) hxy)
        | exact isBraidPair_castMat _ _ rfl rfl (h.braid (.inl e) (.inr f) hxy)
        | exact isBraidPair_castMat _ _ rfl rfl (h.braid (.inr e) (.inl f) hxy)
        | exact isBraidPair_castMat _ _ rfl rfl (h.braid (.inr e) (.inr f) hxy)
        | exact isBraidPair_castMat _ _ rfl rfl (hX e f hs hxy _ (h.braid (.inl e) (.inl f) hxy)
            (h.braid (.inr e) (.inl f) hxy)).1
        | exact isBraidPair_castMat _ _ rfl rfl (hX e f hs hxy _ (h.braid (.inl e) (.inr f) hxy)
            (h.braid (.inr e) (.inr f) hxy)).1
        | exact isBraidPair_castMat _ _ rfl rfl (hX e f hs hxy _ (h.braid (.inl e) (.inl f) hxy)
            (h.braid (.inr e) (.inl f) hxy)).2
        | exact isBraidPair_castMat _ _ rfl rfl (hX e f hs hxy _ (h.braid (.inl e) (.inr f) hxy)
            (h.braid (.inr e) (.inr f) hxy)).2
  all_goals by_cases hs : s' e = Q.s e ∧ t' e = Q.t e
  · rw [sourceFactor_reorient_same _ _ hs, reorientSourceInv, dif_pos hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [h.source_mul, castMat_one])
  · rw [sourceFactor_reorient_rev _ _ hs, reorientSourceInv, dif_neg hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [(hfs e hs).1, castMat_one])
  · rw [sourceFactor_reorient_same _ _ hs, reorientSourceInv, dif_pos hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [h.mul_source, castMat_one])
  · rw [sourceFactor_reorient_rev _ _ hs, reorientSourceInv, dif_neg hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [(hfs e hs).2, castMat_one])
  · rw [targetFactor_reorient_same _ _ hs, reorientTargetInv, dif_pos hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [h.target_mul, castMat_one])
  · rw [targetFactor_reorient_rev _ _ hs, reorientTargetInv, dif_neg hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [(hft e hs).1, castMat_one])
  · rw [targetFactor_reorient_same _ _ hs, reorientTargetInv, dif_pos hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [h.mul_target, castMat_one])
  · rw [targetFactor_reorient_rev _ _ hs, reorientTargetInv, dif_neg hs]
    exact (castMat_mul _ _ _ _ _).trans (by rw [(hft e hs).2, castMat_one])

end Quiver

end QuantumGroup.QuiverFrobenius

end
