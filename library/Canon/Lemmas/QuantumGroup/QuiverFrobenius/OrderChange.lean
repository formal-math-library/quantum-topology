/-
Exchanging two neighbouring arrows in the order of the arrows of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.BraidingGauge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.MomentCrossing

/-!
# Exchanging two neighbouring arrows

Let `e` and `f` be neighbours in an order of the arrows.  The matrices of `e`, conjugated by the
moment matrices of `f` or by their inverses, and those of the other arrows satisfy the relations of
the quiver for the order with `e` and `f` exchanged.

* `QuantumGroup.QuiverFrobenius.arrowGauge`: the new family.
* `QuantumGroup.QuiverFrobenius.IsLocalizedFamily.exchange`, `exchange'`: its relations.
-/

noncomputable section

universe u v

open Matrix SourceTargetQuiver
open scoped Kronecker

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]
  {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [DecidableEq Q.I₁] {d : Q.I₀ → ℕ}
  {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B}

section Gauge

variable {β : Braiding B d} (φ : β.MovingMatrices) (e : Q.I₁)

/-- The family with the matrices of the arrow `e` conjugated. -/
def arrowGauge (G : Q.MatrixFamily d B) : Q.MatrixFamily d B := fun x =>
  if Sum.elim id id x = e then φ.gauge (G x) else G x

/-- Matrices at the sources or targets with that of the arrow `e` conjugated. -/
def endGauge (r : Q.I₁ → Q.I₀) (H : ∀ a, Matrix (Fin (d (r a))) (Fin (d (r a))) B) :
    ∀ a, Matrix (Fin (d (r a))) (Fin (d (r a))) B := fun a =>
  if a = e then φ.gauge (H a) else H a

omit [DecidableEq Q.I₀] [DecidableEq Q.I₁] in
theorem gauge_mul {r c c' : Q.I₀} (P : Matrix (Fin (d r)) (Fin (d c)) B)
    (P' : Matrix (Fin (d c)) (Fin (d c')) B) : φ.gauge P * φ.gauge P' = φ.gauge (P * P') := by
  simp only [Braiding.MovingMatrices.gauge, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (φ.matInv c), φ.matInv_mat, Matrix.one_mul]

omit [DecidableEq Q.I₀] [DecidableEq Q.I₁] in
theorem gauge_one (r : Q.I₀) : φ.gauge (1 : Matrix (Fin (d r)) (Fin (d r)) B) = 1 := by
  rw [Braiding.MovingMatrices.gauge, Matrix.mul_one, φ.mat_matInv]

omit [DecidableEq Q.I₀] in
theorem arrowGauge_of_eq {x : Q.I₁ ⊕ Q.I₁} (h : Sum.elim id id x = e) :
    arrowGauge φ e G x = φ.gauge (G x) := if_pos h

omit [DecidableEq Q.I₀] in
theorem arrowGauge_of_ne {x : Q.I₁ ⊕ Q.I₁} (h : Sum.elim id id x ≠ e) :
    arrowGauge φ e G x = G x := if_neg h

omit [DecidableEq Q.I₀] in
theorem endGauge_of_eq (r : Q.I₁ → Q.I₀) (H : ∀ a, Matrix (Fin (d (r a))) (Fin (d (r a))) B)
    {a : Q.I₁} (h : a = e) : endGauge φ e r H a = φ.gauge (H a) := if_pos h

omit [DecidableEq Q.I₀] in
theorem endGauge_of_ne (r : Q.I₁ → Q.I₀) (H : ∀ a, Matrix (Fin (d (r a))) (Fin (d (r a))) B)
    {a : Q.I₁} (h : a ≠ e) : endGauge φ e r H a = H a := if_neg h

omit [DecidableEq Q.I₀] [DecidableEq Q.I₁] in
theorem gauge_one_add_smul {r : Q.I₀} (c : k) (P : Matrix (Fin (d r)) (Fin (d r)) B) :
    φ.gauge (1 + c • P) = 1 + c • φ.gauge P := by
  simp [Braiding.MovingMatrices.gauge, Matrix.mul_add, Matrix.add_mul, φ.mat_matInv]

theorem sourceFactor_arrowGauge (c : k) (a : Q.I₁) :
    sourceFactor c (arrowGauge φ e G) a = endGauge φ e Q.s (sourceFactor c G) a := by
  have h1 : ∀ hae : a = e, arrowGauge φ e G (.inl a) = φ.gauge (G (.inl a)) ∧
      arrowGauge φ e G (.inr a) = φ.gauge (G (.inr a)) := fun hae =>
    ⟨arrowGauge_of_eq φ e (x := .inl a) hae, arrowGauge_of_eq φ e (x := .inr a) hae⟩
  unfold sourceFactor
  by_cases ha : a = e
  · rw [endGauge_of_eq φ e _ _ ha, (h1 ha).1, (h1 ha).2]
    split_ifs with h
    · exact gauge_submatrix (S := φ.mat) (S' := φ.matInv) (G (.inl a)) h
    · exact (congrArg (fun Z => 1 + c • Z) (gauge_mul φ _ _)).trans (gauge_one_add_smul φ c _).symm
  · rw [endGauge_of_ne φ e _ _ ha, arrowGauge_of_ne φ e (x := .inl a) ha,
      arrowGauge_of_ne φ e (x := .inr a) ha]

theorem targetFactor_arrowGauge (c : k) (a : Q.I₁) :
    targetFactor c (arrowGauge φ e G) a = endGauge φ e Q.t (targetFactor c G) a := by
  have h1 : ∀ hae : a = e, arrowGauge φ e G (.inl a) = φ.gauge (G (.inl a)) ∧
      arrowGauge φ e G (.inr a) = φ.gauge (G (.inr a)) := fun hae =>
    ⟨arrowGauge_of_eq φ e (x := .inl a) hae, arrowGauge_of_eq φ e (x := .inr a) hae⟩
  unfold targetFactor
  by_cases ha : a = e
  · rw [endGauge_of_eq φ e _ _ ha, (h1 ha).1, (h1 ha).2]
    split_ifs with h
    · exact gauge_submatrix (r := Q.t a) (c := Q.s a) (S := φ.mat) (S' := φ.matInv) (G (.inr a))
        h.symm
    · exact (congrArg (fun Z => 1 + c • Z) (gauge_mul φ _ _)).trans (gauge_one_add_smul φ c _).symm
  · rw [endGauge_of_ne φ e _ _ ha, arrowGauge_of_ne φ e (x := .inl a) ha,
      arrowGauge_of_ne φ e (x := .inr a) ha]

omit [DecidableEq Q.I₀] in
theorem endGauge_mul (r : Q.I₁ → Q.I₀) {H H' : ∀ a, Matrix (Fin (d (r a))) (Fin (d (r a))) B}
    (a : Q.I₁) (h : H a * H' a = 1) : endGauge φ e r H a * endGauge φ e r H' a = 1 := by
  unfold endGauge
  split_ifs
  · rw [gauge_mul, h, gauge_one]
  · exact h

/-- Conjugating one arrow keeps all relations but those with the other arrows. -/
theorem IsLocalizedFamily.arrowGauge (o o' : LinearOrder Q.I₁)
    (hβ : β = stdBraiding B q d ∨ β = (stdBraiding B q d).symm)
    (h : letI := o; IsLocalizedFamily q G Gs Gt)
    (hmoves : ∀ x, Sum.elim id id x = e → φ.Moves (G x))
    (hbraid : letI := o'; ∀ x y, Sum.elim id id x < Sum.elim id id y →
      IsBraidPair q d (arrowGauge φ e G x) (arrowGauge φ e G y)) :
    letI := o'; IsLocalizedFamily q (arrowGauge φ e G) (endGauge φ e Q.s Gs)
      (endGauge φ e Q.t Gt) := by
  have hloop : ∀ a (ha : Q.s a = Q.t a), IsLoopPair q
      ((G (.inl a)).submatrix id (Fin.cast (congrArg d ha)))
      ((G (.inr a)).submatrix (Fin.cast (congrArg d ha)) id) := by
    let _ := o; exact h.loop
  have hedge : ∀ a, Q.s a ≠ Q.t a → IsEdgePair q (G (.inl a)) (G (.inr a)) := by
    let _ := o; exact h.edge
  have hS : ∀ a, sourceFactor ((q : k) - ↑q⁻¹) G a * Gs a = 1 ∧
      Gs a * sourceFactor ((q : k) - ↑q⁻¹) G a = 1 := by
    let _ := o; exact fun a => ⟨h.source_mul a, h.mul_source a⟩
  have hT : ∀ a, targetFactor ((q : k) - ↑q⁻¹) G a * Gt a = 1 ∧
      Gt a * targetFactor ((q : k) - ↑q⁻¹) G a = 1 := by
    let _ := o; exact fun a => ⟨h.target_mul a, h.mul_target a⟩
  let _ := o'
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, hbraid⟩, fun a => ?_, fun a => ?_, fun a => ?_,
    fun a => ?_⟩
  · by_cases hae : a = e
    · have hc : ∀ {r c : Q.I₀} (he : r = c) (P : Matrix (Fin (d r)) (Fin (d c)) B), φ.Moves P →
          φ.Moves (P.submatrix id (Fin.cast (congrArg d he))) := by
        intro r c he P hP
        subst he
        exact hP
      have hc' : ∀ {r c : Q.I₀} (he : r = c) (P : Matrix (Fin (d c)) (Fin (d r)) B), φ.Moves P →
          φ.Moves (P.submatrix (Fin.cast (congrArg d he)) id) := by
        intro r c he P hP
        subst he
        exact hP
      rw [arrowGauge_of_eq φ e (x := .inl a) hae, arrowGauge_of_eq φ e (x := .inr a) hae]
      convert Braiding.MovingMatrices.isLoopPair_gauge hβ (hloop a ha)
        (hc ha _ (hmoves (.inl a) hae)) (hc' ha _ (hmoves (.inr a) hae)) using 1
      · exact gauge_submatrix (S := φ.mat) (S' := φ.matInv) (G (.inl a)) ha
      · exact gauge_submatrix' (S := φ.mat) (S' := φ.matInv) (G (.inr a)) ha
    · rw [arrowGauge_of_ne φ e (x := .inl a) hae, arrowGauge_of_ne φ e (x := .inr a) hae]
      exact hloop a ha
  · by_cases hae : a = e
    · rw [arrowGauge_of_eq φ e (x := .inl a) hae, arrowGauge_of_eq φ e (x := .inr a) hae]
      exact Braiding.MovingMatrices.isEdgePair_gauge hβ ha (hedge a ha) (hmoves (.inl a) hae)
        (hmoves (.inr a) hae)
    · rw [arrowGauge_of_ne φ e (x := .inl a) hae, arrowGauge_of_ne φ e (x := .inr a) hae]
      exact hedge a ha
  · rw [sourceFactor_arrowGauge]; exact endGauge_mul φ e Q.s a (hS a).1
  · rw [sourceFactor_arrowGauge]; exact endGauge_mul φ e Q.s a (hS a).2
  · rw [targetFactor_arrowGauge]; exact endGauge_mul φ e Q.t a (hT a).1
  · rw [targetFactor_arrowGauge]; exact endGauge_mul φ e Q.t a (hT a).2

end Gauge

section Moment

variable [o : LinearOrder Q.I₁]

omit [DecidableEq Q.I₁] in
theorem arrowMoment_mul_inverse (h : IsLocalizedFamily q G Gs Gt) (v : Q.I₀) (f : Q.I₁) :
    arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v f *
        Ring.inverse (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v f) = 1 ∧
      Ring.inverse (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v f) *
        arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v f = 1 := by
  have hu := (isReflection_arrowMoment h v f).2
  exact ⟨Ring.mul_inverse_cancel _ hu, Ring.inverse_mul_cancel _ hu⟩

/-- The moment matrices of one arrow of a family as reflection matrices at the vertices. -/
def momentMatrices (h : IsLocalizedFamily q G Gs Gt) (f : Q.I₁) :
    (stdBraiding B q d).MovingMatrices where
  mat v := arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v f
  matInv v := Ring.inverse (arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v f)
  mat_matInv := fun v => by exact (arrowMoment_mul_inverse h v f).1
  matInv_mat := fun v => by exact (arrowMoment_mul_inverse h v f).2
  reflection v w := by
    have hc := crosses_arrowMoment_arrowMoment h v w f
    set M := arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v f
    set M' := arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt w f
    unfold Crosses Braiding.conj at hc
    simp only [Braiding.symm] at hc
    by_cases hvw : v = w
    · subst hvw
      have e := congrArg (fun Z => (stdBraiding B q d).hom v v * Z * (stdBraiding B q d).hom v v) hc
      simp only [Matrix.mul_assoc, Braiding.hom_inv_cancel, (stdBraiding B q d).inv_hom,
        Matrix.mul_one] at e ⊢
      exact e.symm
    · simp only [stdBraiding_hom_ne q hvw, stdBraiding_hom_ne q (Ne.symm hvw),
        stdBraiding_inv_ne q hvw, stdBraiding_inv_ne q (Ne.symm hvw), Matrix.mul_assoc] at hc ⊢
      exact hc

omit [DecidableEq Q.I₁] in
/-- The entries of the matrices of a smaller arrow pass the moment matrices of a larger one. -/
theorem moves_momentMatrices (h : IsLocalizedFamily q G Gs Gt) {f : Q.I₁} (x : Q.I₁ ⊕ Q.I₁)
    (hx : Sum.elim id id x < f) : (momentMatrices h f).Moves (G x) := fun v => by
  obtain ⟨hS, hT⟩ :=
    isBraidPair_factors_right (G x) (h.braid x (.inl f) hx) (h.braid x (.inr f) hx)
  exact (isBraidPair_iff_passes _ _).1 (isBraidPair_arrowMoment_right hS hT
    (hS.inv_right (h.source_mul f) (h.mul_source f))
    (hT.inv_right (h.target_mul f) (h.mul_target f)) v)

omit [DecidableEq Q.I₁] in
/-- The moment matrices of a smaller arrow pass the matrices of a larger one. -/
theorem braid_momentMatrices (h : IsLocalizedFamily q G Gs Gt) {f : Q.I₁} (y : Q.I₁ ⊕ Q.I₁)
    (hy : f < Sum.elim id id y) (v : Q.I₀) :
    IsBraidPair q d ((momentMatrices h f).mat v) (G y) := by
  obtain ⟨hS, hT⟩ :=
    isBraidPair_factors_left (G y) (h.braid (.inl f) y hy) (h.braid (.inr f) y hy)
  exact isBraidPair_arrowMoment_left hS hT (hS.inv_left (h.source_mul f) (h.mul_source f))
    (hT.inv_left (h.target_mul f) (h.mul_target f)) v

omit [DecidableEq Q.I₁] in
/-- The moment matrices cross the matrices of their arrow. -/
theorem crosses_momentMatrices (h : IsLocalizedFamily q G Gs Gt) {f : Q.I₁} (y : Q.I₁ ⊕ Q.I₁)
    (hy : Sum.elim id id y = f) (v : Q.I₀) : Crosses q ((momentMatrices h f).mat v) (G y) := by
  rcases y with a | a <;> obtain rfl : a = f := hy
  exacts [(crosses_arrowMoment h v a).1, (crosses_arrowMoment h v a).2]

end Moment

section Exchange

variable (o' : LinearOrder Q.I₁) [o : LinearOrder Q.I₁] (h : IsLocalizedFamily q G Gs Gt)
  {e f : Q.I₁}
  (hlt : ∀ a b : Q.I₁, o'.lt a b ↔ Equiv.swap e f a < Equiv.swap e f b)
  (hadj : ∀ g, g ≠ e → g ≠ f → (e < g ↔ f < g))

include h hlt hadj

/-- The braid relations of an exchanged family. -/
theorem braid_exchange {β : Braiding B d} (φ : β.MovingMatrices)
    (he : ∀ y, Sum.elim id id y ≠ e → Sum.elim id id y ≠ f → e < Sum.elim id id y →
      ∀ v, IsBraidPair q d (φ.mat v) (G y) ∧ IsBraidPair q d (φ.matInv v) (G y))
    (he' : ∀ x, Sum.elim id id x ≠ e → Sum.elim id id x ≠ f → Sum.elim id id x < e →
      ∀ v, IsBraidPair q d (G x) (φ.mat v) ∧ IsBraidPair q d (G x) (φ.matInv v))
    (hef : ∀ x y, Sum.elim id id x = e → Sum.elim id id y = f → o'.lt e f →
      IsBraidPair q d (φ.gauge (G x)) (G y))
    (hfe : ∀ x y, Sum.elim id id x = f → Sum.elim id id y = e → o'.lt f e →
      IsBraidPair q d (G x) (φ.gauge (G y))) :
    letI := o'; ∀ x y, Sum.elim id id x < Sum.elim id id y →
      IsBraidPair q d (arrowGauge φ e G x) (arrowGauge φ e G y) := by
  intro x y hxy
  have hxy' := (hlt _ _).1 hxy
  set a := Sum.elim id id x
  set b := Sum.elim id id y
  have hne : a ≠ b := fun E => lt_irrefl _ (E ▸ hxy')
  by_cases ha : a = e <;> by_cases hb : b = e
  · exact absurd (ha.trans hb.symm) hne
  · rw [arrowGauge_of_eq φ e ha, arrowGauge_of_ne φ e hb]
    by_cases hbf : b = f
    · exact hef x y ha hbf (ha ▸ hbf ▸ hxy)
    · rw [ha, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb hbf] at hxy'
      have heb := (hadj b hb hbf).2 hxy'
      exact ((he y hb hbf heb _).1.mul_left (h.braid x y (show a < b by rw [ha]; exact heb))).mul_left
        (he y hb hbf heb _).2
  · rw [arrowGauge_of_ne φ e ha, arrowGauge_of_eq φ e hb]
    by_cases haf : a = f
    · exact hfe x y haf hb (haf ▸ hb ▸ hxy)
    · rw [hb, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha haf] at hxy'
      have hae : a < e := (lt_or_gt_of_ne ha).resolve_right fun hlt' =>
        lt_asymm hxy' ((hadj a ha haf).1 hlt')
      exact ((he' x ha haf hae _).1.mul_right (h.braid x y (show a < b by rw [hb]; exact hae))).mul_right
        (he' x ha haf hae _).2
  · rw [arrowGauge_of_ne φ e ha, arrowGauge_of_ne φ e hb]
    refine h.braid x y ?_
    by_cases haf : a = f
    · have hbf : b ≠ f := fun E => hne (haf.trans E.symm)
      rw [haf, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb hbf] at hxy'
      show a < b
      rw [haf]
      exact (hadj b hb hbf).1 hxy'
    · by_cases hbf : b = f
      · rw [hbf, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne ha haf] at hxy'
        show a < b
        rw [hbf]
        exact (lt_or_gt_of_ne haf).resolve_right fun hlt' =>
          lt_asymm hxy' ((hadj a ha haf).2 hlt')
      · rwa [Equiv.swap_apply_of_ne_of_ne ha haf, Equiv.swap_apply_of_ne_of_ne hb hbf] at hxy'

/-- **Exchanging `e` with the next arrow `f`**: `e` is conjugated by the moment matrices of
`f`. -/
theorem IsLocalizedFamily.exchange (hef : e < f) :
    @IsLocalizedFamily k _ q B _ _ Q _ o' d (QuiverFrobenius.arrowGauge (momentMatrices h f) e G)
      (endGauge (momentMatrices h f) e Q.s Gs) (endGauge (momentMatrices h f) e Q.t Gt) := by
  refine IsLocalizedFamily.arrowGauge _ e o o' (Or.inl rfl) h
    (fun x hx => moves_momentMatrices h x (hx ▸ hef)) (braid_exchange o' h hlt hadj _ ?_ ?_ ?_ ?_)
  · intro y hy hy' hlt' v
    have hb := braid_momentMatrices h y ((hadj _ hy hy').1 hlt') v
    exact ⟨hb, hb.inv_left ((momentMatrices h f).mat_matInv v) ((momentMatrices h f).matInv_mat v)⟩
  · intro x hx hx' hlt' v
    have hb : IsBraidPair q d (G x) ((momentMatrices h f).mat v) :=
      (isBraidPair_iff_passes _ _).2 (moves_momentMatrices h x (hlt'.trans hef) v)
    exact ⟨hb, hb.inv_right ((momentMatrices h f).mat_matInv v) ((momentMatrices h f).matInv_mat v)⟩
  · intro x y hx hy hlt'
    have := (hlt e f).1 hlt'
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact absurd this hef.not_gt
  · intro x y hx hy _
    exact (isBraidPair_iff_passes _ _).2 (Braiding.Passes.flip
      ((momentMatrices h f).passes_gauge (fun v => crosses_momentMatrices h x hx v)
        ((isBraidPair_iff_passes _ _).1 (h.braid y x (by rw [hy, hx]; exact hef)))))

/-- **Exchanging `e` with the preceding arrow `f`**: `e` is conjugated by the inverses of the
moment matrices of `f`. -/
theorem IsLocalizedFamily.exchange' (hfe : f < e) :
    @IsLocalizedFamily k _ q B _ _ Q _ o' d (QuiverFrobenius.arrowGauge (momentMatrices h f).flip e G)
      (endGauge (momentMatrices h f).flip e Q.s Gs)
      (endGauge (momentMatrices h f).flip e Q.t Gt) := by
  set φ := momentMatrices h f
  refine IsLocalizedFamily.arrowGauge _ e o o' (Or.inr rfl) h (fun x hx v => ?_)
    (braid_exchange o' h hlt hadj _ ?_ ?_ ?_ ?_)
  · have hb := (isBraidPair_iff_passes _ _).1
      ((braid_momentMatrices h x (hx ▸ hfe) v).inv_left (φ.mat_matInv v) (φ.matInv_mat v))
    exact Braiding.Passes.flip (β := (stdBraiding B q d).symm) hb
  · intro y hy hy' hlt' v
    have hb := braid_momentMatrices h y (hfe.trans hlt') v
    exact ⟨hb.inv_left (φ.mat_matInv v) (φ.matInv_mat v), hb⟩
  · intro x hx hx' hlt' v
    have hxf : Sum.elim id id x < f := (lt_or_gt_of_ne hx').resolve_right fun h' =>
      lt_asymm hlt' ((hadj _ hx hx').2 h')
    have hb : IsBraidPair q d (G x) (φ.mat v) :=
      (isBraidPair_iff_passes _ _).2 (moves_momentMatrices h x hxf v)
    exact ⟨hb.inv_right (φ.mat_matInv v) (φ.matInv_mat v), hb⟩
  · intro x y hx hy _
    refine (isBraidPair_iff_passes _ _).2 (φ.flip.passes_gauge (fun v => ?_) ?_)
    · have hc : Crosses q (φ.mat v) (G y) := crosses_momentMatrices h y hy v
      unfold Crosses at hc
      show legOne (φ.matInv v) (d (Q.doubledSource y)) * (stdBraiding B q d).symm.conj v (G y) =
        (stdBraiding B q d).conj v (G y) * legOne (φ.matInv v) (d (Q.doubledTarget y))
      calc legOne (φ.matInv v) (d (Q.doubledSource y)) * (stdBraiding B q d).symm.conj v (G y)
          = legOne (φ.matInv v) (d (Q.doubledSource y)) * ((stdBraiding B q d).symm.conj v (G y) *
              legOne (φ.mat v) (d (Q.doubledTarget y))) * legOne (φ.matInv v) (d (Q.doubledTarget y)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, φ.legOne_mat_matInv, Matrix.mul_one]
        _ = _ := by
            rw [← hc, ← Matrix.mul_assoc (legOne _ _), φ.legOne_matInv_mat, Matrix.one_mul]
    · exact Braiding.Passes.flip (β := (stdBraiding B q d).symm)
        ((isBraidPair_iff_passes _ _).1 (h.braid y x (by rw [hy, hx]; exact hfe)))
  · intro x y hx hy hlt'
    have := (hlt f e).1 hlt'
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
    exact absurd this hfe.not_gt

end Exchange

end QuantumGroup.QuiverFrobenius

end
