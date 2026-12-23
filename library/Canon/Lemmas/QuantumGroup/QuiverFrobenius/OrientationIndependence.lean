/-
The localised algebra of a quiver does not depend on the orientation of its arrows.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrientationChange
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.OrderIndependence

/-!
# Independence of the orientation

* `QuantumGroup.QuiverFrobenius.exists_orientationEquiv`: quivers that differ in the orientations
  of their arrows have isomorphic localised algebras, compatibly with the quantum moment maps.

Route: the source quotes the isomorphisms; here a reversed arrow `(X, D)` becomes
`(D, -(1 + c X D)⁻¹ X)`.
-/

noncomputable section

universe u v w

open Matrix SourceTargetQuiver

namespace QuantumGroup.QuiverFrobenius

-- The algebra structure of the quotient needs unfolding.
set_option backward.isDefEq.respectTransparency false

/-- The matrix of an arrow, with its sizes written out. -/
abbrev arrowMat {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} {B : Type*}
    (G : Q.MatrixFamily d B) (e : Q.I₁) : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)

/-- The matrix of a reversed arrow, with its sizes written out. -/
abbrev coarrowMat {Q : SourceTargetQuiver.{u, v}} {d : Q.I₀ → ℕ} {B : Type*}
    (G : Q.MatrixFamily d B) (e : Q.I₁) : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)

variable {k : Type w} [CommRing k] {q : kˣ} {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀]
  {d : Q.I₀ → ℕ} [LinearOrder Q.I₁] {s' t' : Q.I₁ → Q.I₀} (hor : IsReorientation s' t')
  {B : Type*} [Ring B] [Algebra k B]
  {G : Q.MatrixFamily d B} {Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B}
  {Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B} (h : IsLocalizedFamily q G Gs Gt)

include h

/-- Reversed arrows given by `(D, -S X)`. -/
theorem isLocalizedFamily_reorient :
    IsLocalizedFamily q (Q := reoriented Q s' t')
      (reorient (Q := Q) hor G (fun e => G (.inr e)) fun e =>
        -(Gs e * arrowMat G e))
      (reorientSourceInv (Q := Q) hor G Gs ((q : k) - ↑q⁻¹))
      (reorientTargetInv (Q := Q) hor G Gt ((q : k) - ↑q⁻¹)) := by
  refine h.reorient hor ?_ ?_ ?_ ?_ ?_
  all_goals intro e
  · intro hs
    have he := (hor.rev hs).2.2
    have h1 := h.source_mul e
    have h2 := h.mul_source e
    rw [sourceFactor, dif_neg he] at h1 h2
    exact (h.edge e he).reverse h1 h2
  · intro hs
    have he := (hor.rev hs).2.2
    have h1 := h.source_mul e
    have h2 := h.mul_source e
    simp only [sourceFactor, targetFactor, dif_neg he] at h1 h2 ⊢
    set X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
    set D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
    set S := Gs e
    set c : k := (q : k) - ↑q⁻¹
    have hXT : X * (1 + c • (D * X)) = (1 + c • (X * D)) * X := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]
    have hTD : (1 + c • (D * X)) * D = D * (1 + c • (X * D)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]
    constructor
    · rw [Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hXT, ← Matrix.mul_assoc S, h2,
        Matrix.one_mul, add_sub_cancel_right]
    · rw [Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, ← Matrix.mul_assoc _ D, hTD, Matrix.mul_assoc, ← Matrix.mul_assoc _ S, h1,
        Matrix.one_mul, add_sub_cancel_right]
  · intro hs
    have he := (hor.rev hs).2.2
    have h1 := h.source_mul e
    have h2 := h.mul_source e
    simp only [sourceFactor, dif_neg he] at h1 h2 ⊢
    set X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
    set D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
    set S := Gs e
    set c : k := (q : k) - ↑q⁻¹
    have hS : 1 + c • (-(S * X) * D) = S := by
      calc 1 + c • (-(S * X) * D) = S * (1 + c • (X * D)) - c • (S * (X * D)) := by
            rw [h2, Matrix.neg_mul, smul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
        _ = S := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, add_sub_cancel_right]
    rw [hS]
    exact ⟨h2, h1⟩
  · intro f hs hef r c P hX hD
    obtain ⟨hS, -⟩ := isBraidPair_factors_left P hX hD
    exact ⟨hD, isBraidPair_neg_left
      ((hS.inv_left (h.source_mul e) (h.mul_source e)).mul_left hX)⟩
  · intro f hs hef r c P hX hD
    obtain ⟨hS, -⟩ := isBraidPair_factors_right P hX hD
    exact ⟨hD, isBraidPair_neg_right
      ((hS.inv_right (h.source_mul e) (h.mul_source e)).mul_right hX)⟩

/-- Reversed arrows given by `(-U D, X)`. -/
theorem isLocalizedFamily_reorient' :
    IsLocalizedFamily q (Q := reoriented Q s' t')
      (reorient (Q := Q) hor G (fun e =>
        -(Gt e * coarrowMat G e)) fun e => G (.inl e))
      (reorientSourceInv (Q := Q) hor G Gs ((q : k) - ↑q⁻¹))
      (reorientTargetInv (Q := Q) hor G Gt ((q : k) - ↑q⁻¹)) := by
  refine h.reorient hor ?_ ?_ ?_ ?_ ?_
  all_goals intro e
  · intro hs
    have he := (hor.rev hs).2.2
    have h1 := h.target_mul e
    have h2 := h.mul_target e
    rw [targetFactor, dif_neg he] at h1 h2
    exact (h.edge e he).reverse' h1 h2
  · intro hs
    have he := (hor.rev hs).2.2
    have h1 := h.target_mul e
    have h2 := h.mul_target e
    simp only [targetFactor, dif_neg he] at h1 h2 ⊢
    set X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
    set D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
    set U := Gt e
    set c : k := (q : k) - ↑q⁻¹
    have hU : 1 + c • (-(U * D) * X) = U := by
      calc 1 + c • (-(U * D) * X) = U * (1 + c • (D * X)) - c • (U * (D * X)) := by
            rw [h2, Matrix.neg_mul, smul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
        _ = U := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, add_sub_cancel_right]
    rw [hU]
    exact ⟨h2, h1⟩
  · intro hs
    have he := (hor.rev hs).2.2
    have h1 := h.target_mul e
    have h2 := h.mul_target e
    simp only [sourceFactor, targetFactor, dif_neg he] at h1 h2 ⊢
    set X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B := G (.inl e)
    set D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B := G (.inr e)
    set U := Gt e
    set c : k := (q : k) - ↑q⁻¹
    have hXT : X * (1 + c • (D * X)) = (1 + c • (X * D)) * X := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]
    have hTD : (1 + c • (D * X)) * D = D * (1 + c • (X * D)) := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_assoc]
    constructor
    · rw [Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, Matrix.sub_mul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← hTD, ← Matrix.mul_assoc U, h2,
        Matrix.one_mul, add_sub_cancel_right]
    · rw [Matrix.mul_neg, smul_neg, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.mul_one,
        Matrix.mul_smul, ← Matrix.mul_assoc _ X, ← hXT, Matrix.mul_assoc, ← Matrix.mul_assoc _ U,
        h1, Matrix.one_mul, add_sub_cancel_right]
  · intro f hs hef r c P hX hD
    obtain ⟨-, hT⟩ := isBraidPair_factors_left P hX hD
    exact ⟨isBraidPair_neg_left ((hT.inv_left (h.target_mul e) (h.mul_target e)).mul_left hD), hX⟩
  · intro f hs hef r c P hX hD
    obtain ⟨-, hT⟩ := isBraidPair_factors_right P hX hD
    exact ⟨isBraidPair_neg_right ((hT.inv_right (h.target_mul e) (h.mul_target e)).mul_right hD), hX⟩

omit h

omit [LinearOrder Q.I₁] in
/-- Moment matrices are those of the original orientation. -/
theorem arrowMoment_reorient (X' : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) B)
    (D' : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) B)
    (h' : ∀ e, ¬(s' e = Q.s e ∧ t' e = Q.t e) →
      1 + ((q : k) - ↑q⁻¹) • (D' e * X' e) = Gs e) (v : Q.I₀) (e : Q.I₁) :
    arrowMoment (Q := reoriented Q s' t') ((q : k) - ↑q⁻¹) (reorient (Q := Q) hor G X' D')
        (reorientSourceInv (Q := Q) hor G Gs ((q : k) - ↑q⁻¹))
        (reorientTargetInv (Q := Q) hor G Gt ((q : k) - ↑q⁻¹)) v e =
      arrowMoment ((q : k) - ↑q⁻¹) G Gs Gt v e := by
  have ha : ∀ {x y : Q.I₀} (hx : x = y) (hy : y = v) (M : Matrix (Fin (d x)) (Fin (d x)) B),
      atVertexMatrix hy (castMat d hx hx M) = atVertexMatrix (hx.trans hy) M := fun _ _ _ => rfl
  by_cases hs : s' e = Q.s e ∧ t' e = Q.t e
  · unfold arrowMoment
    simp only [sourceFactor_reorient_same hor _ hs, targetFactor_reorient_same hor _ hs,
      reorientSourceInv, reorientTargetInv, dif_pos hs]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals first
      | rfl
      | exact ha _ _ _
      | (exfalso; simp_all)
  · obtain ⟨e1, e2, e3⟩ := hor.rev hs
    unfold arrowMoment
    simp only [sourceFactor_reorient_rev hor _ hs, targetFactor_reorient_rev hor _ hs,
      reorientSourceInv, reorientTargetInv, dif_neg hs, h' e hs]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
    all_goals first
      | rfl
      | exact ha _ _ _
      | (exfalso; simp_all)

open DetLocalizedQuantumQuiverAlgebra

include hor in
/-- **The localised algebra does not depend on the orientation of the arrows, compatibly with the
quantum moment map.** -/
theorem exists_orientationEquiv [Fintype Q.I₁] :
    ∃ φ : DetLocalizedQuantumQuiverAlgebra q (reoriented Q s' t') d ≃ₐ[k]
        DetLocalizedQuantumQuiverAlgebra q Q d,
      ∀ v, (momentMap q (reoriented Q s' t') d v).map φ.toAlgHom = momentMap q Q d v := by
  have hor' : IsReorientation (Q := reoriented Q s' t') Q.s Q.t := fun e =>
    (hor e).imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.2.symm, h.1.symm⟩
  have f := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q) (Q := Q) (d := d)
  have f' := DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen (q := q)
    (Q := reoriented Q s' t') (d := d)
  have g := isLocalizedFamily_reorient hor f
  have g' := isLocalizedFamily_reorient' hor' f'
  let ψ := familyHom g
  let χ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[k]
      DetLocalizedQuantumQuiverAlgebra q (reoriented Q s' t') d := familyHom g'
  have hψ := familyHom_gen g
  have hχ := familyHom_gen g'
  have hGs : ∀ e, (Ring.inverse (sourceFactor ((q : k) - ↑q⁻¹) (gen q Q d) e)).map χ =
      reorientSourceInv (Q := reoriented Q s' t') hor' (gen q (reoriented Q s' t') d)
        (fun e => Ring.inverse
          (sourceFactor ((q : k) - ↑q⁻¹) (gen q (reoriented Q s' t') d) e))
        ((q : k) - ↑q⁻¹) e := fun e => by
    refine left_inv_eq_right_inv ?_ (g'.source_mul e)
    rw [← funext hχ]
    exact (congrArg (fun Z => _ * Z) (map_sourceFactor χ _ (gen q Q d) e).symm).trans
      (by rw [← Matrix.map_mul, f.mul_source, map_one_matrix])
  have hGt : ∀ e, (Ring.inverse (targetFactor ((q : k) - ↑q⁻¹)
        (gen q (reoriented Q s' t') d) e)).map ψ =
      reorientTargetInv (Q := Q) hor (gen q Q d)
        (fun e => Ring.inverse (targetFactor ((q : k) - ↑q⁻¹) (gen q Q d) e))
        ((q : k) - ↑q⁻¹) e := fun e => by
    refine left_inv_eq_right_inv ?_ (g.target_mul e)
    rw [← funext hψ]
    exact (congrArg (fun Z => _ * Z) (map_targetFactor ψ _ _ e).symm).trans
      (by rw [← Matrix.map_mul, f'.mul_target, map_one_matrix])
  have hneg : ∀ {r c : Q.I₀} (M : Matrix (Fin (d r)) (Fin (d c))
      (DetLocalizedQuantumQuiverAlgebra q Q d)), (-M).map χ = -M.map χ := fun M =>
    Matrix.ext fun _ _ => map_neg χ _
  have hneg' : ∀ {r c : Q.I₀} (M : Matrix (Fin (d r)) (Fin (d c))
      (DetLocalizedQuantumQuiverAlgebra q (reoriented Q s' t') d)), (-M).map ψ = -M.map ψ := fun M =>
    Matrix.ext fun _ _ => map_neg ψ _
  have hrev : ∀ {e : Q.I₁}, ¬(s' e = Q.s e ∧ t' e = Q.t e) → ¬(Q.s e = s' e ∧ Q.t e = t' e) :=
    fun h H => h ⟨H.1.symm, H.2.symm⟩
  have hχψ : χ.comp ψ = AlgHom.id k _ := by
    refine DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j => ?_
    suffices H : ((gen q (reoriented Q s' t') d x).map ψ).map χ = gen q (reoriented Q s' t') d x from
      congrFun (congrFun H i) j
    rw [hψ]
    refine (map_reorient hor χ x).trans (reorient_cancel hor hor' (fun y => hχ y) ?_ ?_ x)
    · intro e hs
      rw [hχ, reorient_inr_rev hor' (hrev hs)]
      rfl
    · intro e hs
      have he := (hor'.rev (hrev hs)).2.2
      rw [hneg, Matrix.map_mul, hGs, hχ, reorient_inl_rev hor' (hrev hs), reorientSourceInv,
        dif_neg (hrev hs)]
      erw [castMat_mul]
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, f'.target_mul, Matrix.one_mul]
      ext i j
      exact neg_neg _
  have hψχ : ψ.comp χ = AlgHom.id k _ := by
    refine DetLocalizedQuantumQuiverAlgebra.algHom_ext fun x i j => ?_
    suffices H : ((gen q Q d x).map χ).map ψ = gen q Q d x from congrFun (congrFun H i) j
    rw [hχ]
    refine (map_reorient hor' ψ x).trans
      (reorient_cancel (Q := reoriented Q s' t') (s' := Q.s) (t' := Q.t) hor' hor (fun y => hψ y)
        ?_ ?_ x)
    · intro e hs
      have hs' : ¬(s' e = Q.s e ∧ t' e = Q.t e) := fun H => hs ⟨H.1.symm, H.2.symm⟩
      rw [hneg', Matrix.map_mul, hGt, hψ, reorient_inr_rev hor hs', reorientTargetInv, dif_neg hs']
      erw [castMat_mul]
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, f.source_mul, Matrix.one_mul]
      ext i j
      exact neg_neg _
    · intro e hs
      have hs' : ¬(s' e = Q.s e ∧ t' e = Q.t e) := fun H => hs ⟨H.1.symm, H.2.symm⟩
      rw [hψ, reorient_inl_rev hor hs']
      rfl
  refine ⟨AlgEquiv.ofAlgHom ψ χ hψχ hχψ, fun v => ?_⟩
  simp only [DetLocalizedQuantumQuiverAlgebra.momentMap_eq]
  unfold momentProduct
  rw [← AlgHom.mapMatrix_apply, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  refine (map_arrowMoment_of_map ψ hψ f'.mul_source g.source_mul f'.mul_target g.target_mul v
    e).trans (arrowMoment_reorient hor _ _ (fun e hs => ?_) v e)
  have he := (hor.rev hs).2.2
  have h1 := f.mul_source e
  simp only [sourceFactor, dif_neg he] at h1 ⊢
  set X : Matrix (Fin (d (Q.s e))) (Fin (d (Q.t e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    gen q Q d (.inl e)
  set D : Matrix (Fin (d (Q.t e))) (Fin (d (Q.s e))) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    gen q Q d (.inr e)
  set c : k := (q : k) - ↑q⁻¹
  set S := Ring.inverse (1 + c • (X * D))
  calc 1 + c • (-(S * X) * D) = S * (1 + c • (X * D)) - c • (S * (X * D)) := by
        rw [h1, Matrix.neg_mul, smul_neg, ← sub_eq_add_neg, Matrix.mul_assoc]
    _ = S := by rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, add_sub_cancel_right]

end QuantumGroup.QuiverFrobenius

end
