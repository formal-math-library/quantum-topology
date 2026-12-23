import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CycleBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CycleTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleCutBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SignRoute.CircleSplit
import Mathlib.Algebra.Ring.Prod

/-!
# Cutting the complex off the cores along an auxiliary circle

From a basis of the homology off the cores, arcs that join the first cores to the last, surfaces
and the class of top degree, one of the homology off the cores and a further circle is derived:
an arc from each core to the circle, the surfaces, and a surface bounded by the circle. The
product of the sign of the real torsion with the twisted torsion is the product of that of the
circle and that of the rest.

## Main results

* `Canon.BasedChainComplex.exists_circle_basis_sign_mul_torsion`
* `Canon.BasedChainComplex.exists_homologyBasis_off_circle`
* `Canon.BasedChainComplex.sign_mul_torsion_off_circle`
-/

noncomputable section

open Finset Module Matrix

namespace Canon.BasedChainComplex

variable {σ : Type*} [Fintype σ] {deg : σ → ℕ} {d : σ → σ → ℤ}

/-- The product for a cut of index zero, with names for the complexes over the two fields. -/
private theorem sign_mul_torsion_of_cut {R : Type*} [CommRing R] {C A Q : BasedChainComplex R}
    {F : Type*} [Field F] {f : R →+* ℝ} {g : R →+* F} {CR AR QR : BasedChainComplex ℝ}
    {CF AF QF : BasedChainComplex F} (eC : C.baseChange f = CR) (eA : A.baseChange f = AR)
    (eQ : Q.baseChange f = QR) (eC' : C.baseChange g = CF) (eA' : A.baseChange g = AF)
    (eQ' : Q.baseChange g = QF) (π : ∀ i, Fin (C.rank i) ≃ Fin (A.rank i) ⊕ Fin (Q.rank i))
    {X : ∀ i, Matrix (Fin (A.rank i)) (Fin (Q.rank (i + 1))) R}
    (hπ : ∀ i, (C.differential i).submatrix (π i).symm (π (i + 1)).symm =
      fromBlocks (A.differential i) (X i) 0 (Q.differential i))
    (hCL : C.length ≤ 3) (hAL : A.length ≤ 3) (hQL : Q.length ≤ 3) {hbA : AR.HomologyBasis}
    {hbQ : QR.HomologyBasis} {hbC : CR.HomologyBasis}
    (hpos : 0 < ((extensionSign π 3 : ℤ) : ℝ) * CR.signRefinedTorsion hbC *
      (AR.signRefinedTorsion hbA * QR.signRefinedTorsion hbQ))
    (hA : AF.IsAcyclic) (hQ : QF.IsAcyclic) :
    ∃ h : CF.IsAcyclic, ((SignType.sign (CR.signRefinedTorsion hbC) : ℤ) : F) * h.torsion =
      ((SignType.sign (AR.signRefinedTorsion hbA) : ℤ) : F) * hA.torsion *
        (((SignType.sign (QR.signRefinedTorsion hbQ) : ℤ) : F) * hQ.torsion) := by
  subst eC eA eQ eC' eA' eQ'
  have hC : (C.baseChange g).IsAcyclic :=
    (isAcyclic_iff_of_quotient (C := C.baseChange g) (A := A.baseChange g)
      (B := Q.baseChange g) π (blockForm_baseChange π hπ g) hQ).2 hA
  have key := sign_mul_torsion_of_linkingCut π hπ hCL hAL hQL f g (p := 0)
    (by rw [pow_zero, one_mul]; exact hpos) hA hQ hC
  rw [pow_zero, one_mul] at key
  exact ⟨hC, key⟩

/-- Several cycles, with a name for the complex over the reals. -/
private theorem sign_mul_torsion_of_cycles' {R : Type*} [CommRing R] {C : BasedChainComplex R}
    {F : Type*} [Field F] {ρ : R →+* ℝ} {g : R →+* F} {CR : BasedChainComplex ℝ}
    {CF : BasedChainComplex F} (eR : C.baseChange ρ = CR) (eF : C.baseChange g = CF)
    (hr : ∀ i, 2 ≤ i → C.rank i = 0) (tail : Fin (C.rank 1) ≃ Fin (C.rank 0))
    (σ : Equiv.Perm (Fin (C.rank 1))) {m : ℕ} (c : Fin (C.rank 1) → Fin m)
    (hc : ∀ x y, σ.SameCycle x y ↔ c x = c y) (last : Fin m → Fin (C.rank 1))
    (hlast : ∀ k, c (last k) = k) (a b : Fin (C.rank 1) → R)
    (hd : ∀ v e, C.differential 0 v e =
      (if tail (σ e) = v then b e else 0) - if tail e = v then a e else 0)
    (ε : Fin (C.rank 1) → ℝ) (hε : ∀ e, ε e ≠ 0) (hρa : ∀ e, ρ (a e) = ε e)
    (hρb : ∀ e, ρ (b e) = ε e) (hb : CR.HomologyBasis)
    (hb₀ : ∀ (j : Fin (CR.betti 0)) (k : Fin m), (j : ℕ) = k → hb 0 j = CR.homologyMk 0
      ⟨Pi.single ((finCongr (congrArg (fun D => D.rank 0) eR)) (tail (σ (last k)))) 1, trivial⟩)
    (hb₁ : ∀ (j : Fin (CR.betti 1)) (k : Fin m), (j : ℕ) = k →
      ∃ z : CR.cycles 1, CR.homologyMk 1 z = hb 1 j ∧ ∀ e, (z : CR.Chains 1) e =
        if c ((finCongr (congrArg (fun D => D.rank 1) eR)).symm e) = k then
          (ε ((finCongr (congrArg (fun D => D.rank 1) eR)).symm e))⁻¹ else 0) :
    (CF.IsAcyclic ↔ ∀ k, ∏ e : {e // c e = k}, g (b e) ≠ ∏ e : {e // c e = k}, g (a e)) ∧
      ∀ h : CF.IsAcyclic, ((SignType.sign (CR.signRefinedTorsion hb) : ℤ) : F) * h.torsion =
        (-1) ^ m * ((SignType.sign (∏ e, ε e) : ℤ) : F) *
          (∏ k, (∏ e : {e // c e = k}, g (b e) - ∏ e : {e // c e = k}, g (a e)))⁻¹ := by
  subst eR eF
  exact sign_mul_torsion_of_cycles hr tail σ c hc last hlast a b hd ρ ε hε hρa hρb hb hb₀ hb₁ g

section Circle

variable [DecidableEq σ] {onU : σ → Prop} [DecidablePred onU]

/-- A closed set of faces that form one circle: a vertex and the fundamental cycle are bases of
its homology, and with the twist that gives the edge `e` the values `wt e` at its tail and `wh e`
at its head, the sign of the real torsion times the torsion is `-(∏ wh - ∏ wt)⁻¹`. -/
theorem exists_circle_basis_sign_mul_torsion
    (hA : IsSquareZero (fun s : Subtype onU => deg s) fun r s => (d r s : ℝ))
    (hdeg : ∀ s, onU s → deg s ≤ 1)
    (tail : {s : Subtype onU // deg s = 1} ≃ {s : Subtype onU // deg s = 0})
    (next : Equiv.Perm {s : Subtype onU // deg s = 1}) (hnext : ∀ x y, next.SameCycle x y)
    (e₀ : {s : Subtype onU // deg s = 1}) (ε : {s : Subtype onU // deg s = 1} → ℤˣ)
    (hd : ∀ v e, d v.1.1 e.1.1 =
      (if tail (next e) = v then (ε e : ℤ) else 0) - if tail e = v then (ε e : ℤ) else 0) :
    ∃ (hbA : (offComplex hA).HomologyBasis) (p : (offComplex hA).cycles 0)
      (core : (offComplex hA).cycles 1),
      (offComplex hA).betti 0 = 1 ∧ (offComplex hA).betti 1 = 1 ∧
      (∀ k, (p : (offComplex hA).Chains 0) k =
        if (faceEquiv (fun s : Subtype onU => deg s) 0 k) = tail (next e₀) then 1 else 0) ∧
      (∀ k, (core : (offComplex hA).Chains 1) k =
        ((ε (faceEquiv (fun s : Subtype onU => deg s) 1 k) : ℤ) : ℝ)) ∧
      (∀ j, (offComplex hA).homologyMk 0 p = hbA 0 j) ∧
      (∀ j, (offComplex hA).homologyMk 1 core = hbA 1 j) ∧
      ∀ {F : Type} [Field F] (a : σ → σ → F) (wt wh : {s : Subtype onU // deg s = 1} → F)
        (hAF : IsSquareZero (fun s : Subtype onU => deg s) fun r s => a r s),
        (∀ v e, a v.1.1 e.1.1 = (if tail (next e) = v then ((ε e : ℤ) : F) * wh e else 0) -
          if tail e = v then ((ε e : ℤ) : F) * wt e else 0) →
        ((ofFaces _ _ hAF).IsAcyclic ↔ ∏ e, wh e ≠ ∏ e, wt e) ∧
          ∀ h : (ofFaces _ _ hAF).IsAcyclic,
            ((SignType.sign ((offComplex hA).signRefinedTorsion hbA) : ℤ) : F) * h.torsion =
              -(∏ e, wh e - ∏ e, wt e)⁻¹ := by
  classical
  have hrank : ∀ i, 2 ≤ i → (offComplex hA).rank i = 0 := fun i hi =>
    Fintype.card_eq_zero_iff.2 ⟨fun s => by
      have := hdeg _ s.1.2; have : deg s.1.1 = i := s.2; omega⟩
  let E := faceEquiv (fun s : Subtype onU => deg s) 1
  let V := faceEquiv (fun s : Subtype onU => deg s) 0
  let tl : Fin ((offComplex hA).rank 1) ≃ Fin ((offComplex hA).rank 0) :=
    E.trans (tail.trans V.symm)
  let σU : Equiv.Perm (Fin ((offComplex hA).rank 1)) := E.symm.permCongr next
  have hσU : ∀ x y, σU.SameCycle x y := fun x y => by
    obtain ⟨k, hk⟩ := hnext (E x) (E y)
    refine ⟨k, ?_⟩
    show ((E.symm.permCongrHom next) ^ k) x = y
    rw [← map_zpow]
    show E.symm ((next ^ k) (E x)) = y
    exact (congrArg E.symm hk).trans (E.symm_apply_apply y)
  have hnext' : ∀ e v, tl (σU e) = v ↔ tail (next (E e)) = V v := fun e v => by
    show V.symm (tail (E (E.symm (next (E e))))) = v ↔ _
    erw [Equiv.apply_symm_apply]
    exact Equiv.symm_apply_eq _
  have htail : ∀ e v, tl e = v ↔ tail (E e) = V v := fun e v => Equiv.symm_apply_eq V
  let εR : Fin ((offComplex hA).rank 1) → ℝ := fun e => ((ε (E e) : ℤ) : ℝ)
  have hεR : ∀ e, εR e ≠ 0 := fun e => by
    show ((ε (E e) : ℤ) : ℝ) ≠ 0
    rcases Int.units_eq_one_or (ε (E e)) with h | h <;> simp [h]
  have hdR : ∀ v e, (offComplex hA).differential 0 v e =
      (if tl (σU e) = v then εR e else 0) - if tl e = v then εR e else 0 := fun v e => by
    show ((d (V v).1.1 (E e).1.1 : ℤ) : ℝ) = _
    rw [hd, if_congr (hnext' e v) rfl rfl, if_congr (htail e v) rfl rfl]
    split_ifs <;> simp [εR]
  have hlast : ∀ k : Fin 1, (fun _ : Fin ((offComplex hA).rank 1) => (0 : Fin 1))
      ((fun _ : Fin 1 => E.symm e₀) k) = k := fun k => Subsingleton.elim _ _
  have hc : ∀ x y, σU.SameCycle x y ↔
      (fun _ : Fin ((offComplex hA).rank 1) => (0 : Fin 1)) x =
        (fun _ : Fin ((offComplex hA).rank 1) => (0 : Fin 1)) y :=
    fun x y => iff_of_true (hσU x y) rfl
  obtain ⟨bA₀, bA₁, hbA, hb₀, hb₁⟩ := exists_homologyBasis_of_cycles hrank tl σU
    (fun _ => (0 : Fin 1)) hc (fun _ => E.symm e₀) hlast εR hεR hdR
  obtain ⟨core, hcore, hcoeff⟩ := hb₁ ((0 : Fin 1).cast bA₁.symm) 0 rfl
  refine ⟨hbA, ⟨Pi.single (tl (σU (E.symm e₀))) 1, trivial⟩, core, bA₀, bA₁, fun k => ?_,
    fun k => ?_, fun j => (hb₀ j 0 (by have := j.2; simp; omega)).symm, fun j => ?_, ?_⟩
  · show (Pi.single (tl (σU (E.symm e₀))) 1 : Fin _ → ℝ) k = _
    rw [Pi.single_apply]
    refine if_congr ?_ rfl rfl
    exact eq_comm.trans ((hnext' _ _).trans (by erw [E.apply_symm_apply]; exact eq_comm))
  · rw [hcoeff k, if_pos rfl]
    show (((ε (E k) : ℤ)) : ℝ)⁻¹ = ((ε (E k) : ℤ) : ℝ)
    rcases Int.units_eq_one_or (ε (E k)) with h | h <;> simp [h]
  · exact hcore.trans (congrArg (hbA 1) (Fin.ext (by have := j.2; simp; omega)))
  intro F _ a wt wh hAF ha
  let b : σ → σ → ℝ × F := fun r s => ((d r s : ℝ), a r s)
  have hAP : IsSquareZero (fun s : Subtype onU => deg s) fun r s => b r s := fun r s h =>
    Prod.ext (by simpa [b, Prod.fst_sum] using hA r s h)
        (by simpa [b, Prod.snd_sum] using hAF r s h)
  have hdP : ∀ (v : Fin ((offComplex hA).rank 0)) (e : Fin ((offComplex hA).rank 1)),
      (ofFaces _ _ hAP).differential 0 v e =
      (if tl (σU e) = v then ((εR e, ((ε (E e) : ℤ) : F) * wh (E e)) : ℝ × F) else 0) -
        if tl e = v then ((εR e, ((ε (E e) : ℤ) : F) * wt (E e)) : ℝ × F) else 0 := fun v e => by
    show b (V v).1.1 (E e).1.1 = _
    rw [if_congr (hnext' e v) rfl rfl, if_congr (htail e v) rfl rfl]
    simp only [b, hd, ha]
    split_ifs <;> simp [εR, Prod.ext_iff]
  obtain ⟨hiff, hτ⟩ := sign_mul_torsion_of_cycles' (C := ofFaces _ _ hAP)
    (ρ := RingHom.fst ℝ F) (g := RingHom.snd ℝ F) (CR := offComplex hA)
    (CF := ofFaces _ _ hAF) rfl rfl hrank tl σU
    (fun _ => (0 : Fin 1)) hc (fun _ => E.symm e₀) hlast _ _ hdP εR hεR
    (fun _ => rfl) (fun _ => rfl) hbA hb₀ hb₁
  have hprod : ∀ w : {s : Subtype onU // deg s = 1} → F, ∀ k : Fin 1,
      ∏ e : {e : Fin ((offComplex hA).rank 1) // (0 : Fin 1) = k},
        ((ε (E e.1) : ℤ) : F) * w (E e.1) = (∏ e, ((ε e : ℤ) : F)) * ∏ e, w e := fun w k => by
    rw [← prod_mul_distrib]
    exact Fintype.prod_equiv ((Equiv.subtypeUnivEquiv fun e => Subsingleton.elim _ _).trans E)
      _ _ fun e => rfl
  have hne : (∏ e, ((ε e : ℤ) : F)) ≠ 0 :=
    prod_ne_zero_iff.2 fun e _ => intCast_units_ne_zero _
  have hdiff : ∀ k : Fin 1,
      (∏ e : {e : Fin ((offComplex hA).rank 1) // (0 : Fin 1) = k},
        ((ε (E e.1) : ℤ) : F) * wh (E e.1)) -
        ∏ e : {e : Fin ((offComplex hA).rank 1) // (0 : Fin 1) = k},
          ((ε (E e.1) : ℤ) : F) * wt (E e.1) =
      (∏ e, ((ε e : ℤ) : F)) * (∏ e, wh e - ∏ e, wt e) := fun k => by
    rw [hprod, hprod, mul_sub]
  refine ⟨hiff.trans ?_, fun h => ?_⟩
  · refine ⟨fun h => sub_ne_zero.1 ?_, fun h k => sub_ne_zero.1 ?_⟩
    · exact right_ne_zero_of_mul ((hdiff 0).symm ▸ sub_ne_zero.2 (h 0))
    · exact (hdiff k).trans_ne (mul_ne_zero hne (sub_ne_zero.2 h))
  refine (hτ h).trans ?_
  rw [Fin.prod_univ_one]
  refine (congrArg (fun x => _ * x⁻¹) (hdiff 0)).trans ?_
  rw [mul_inv]
  have key : ((SignType.sign (∏ e, εR e) : ℤ) : F) * (∏ e, ((ε e : ℤ) : F))⁻¹ = 1 := by
    have hu : ∏ e, εR e = (((∏ e, ε e : ℤˣ) : ℤ) : ℝ) := by
      rw [Units.coe_prod, Int.cast_prod]
      exact Fintype.prod_equiv E _ _ fun e => rfl
    have hu' : ∏ e, ((ε e : ℤ) : F) = (((∏ e, ε e : ℤˣ) : ℤ) : F) := by
      rw [Units.coe_prod, Int.cast_prod]
    rw [hu, hu']
    rcases Int.units_eq_one_or (∏ e, ε e) with h | h <;> simp [h]
  refine Eq.trans ?_ (congrArg Neg.neg
    ((congrArg (· * (∏ e, wh e - ∏ e, wt e)⁻¹) key).trans (one_mul _)))
  simp [mul_assoc]
  exact .inl rfl

end Circle

variable {off onU off' : σ → Prop} [DecidablePred off] [DecidablePred onU] [DecidablePred off']

/-- A closed circle off the cores: the arcs that join the first cores to the last, the surfaces
and the class of top degree give arcs from each core to the vertex `p` of the circle, the surfaces
and one surface bounded by its fundamental cycle as bases of the homology off both, and the
sign-refined torsions multiply with the sign of the extension. -/
theorem exists_homologyBasis_off_circle (hU : ∀ s, onU s → off s)
    (hoff' : ∀ s, off' s ↔ off s ∧ ¬onU s) (hclosed : ∀ r s, onU s → d r s ≠ 0 → onU r)
    (hUdeg : ∀ s, onU s → deg s ≤ 1) (hdeg3 : ∀ s, deg s ≤ 3)
    (hdeg : ∀ r s, d r s ≠ 0 → deg s = deg r + 1)
    (hup : ∀ r s, off r → d r s ≠ 0 → off s)
    (hup' : ∀ r s, off' r → d r s ≠ 0 → off' s)
    (hQ : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ))
    (hA : IsSquareZero (fun s : Subtype onU => deg s) fun r s => (d r s : ℝ))
    (hQ' : IsSquareZero (fun s : Subtype off' => deg s) fun r s => (d r s : ℝ))
    (haug : ∀ t, deg t = 1 → ∑ x with deg x = 0, d x t = 0)
    {n : ℕ} (V : Fin (n + 1) → Finset σ) (hV : ∀ b, ∀ x ∈ V b, deg x = 0 ∧ ¬off x)
    (hVcover : ∀ x, deg x = 0 → ¬off x → ∃! b, x ∈ V b)
    (bA₀ : (offComplex hA).betti 0 = 1) (bA₁ : (offComplex hA).betti 1 = 1)
    (hbA : (offComplex hA).HomologyBasis) (p : (offComplex hA).cycles 0)
    (core : (offComplex hA).cycles 1) (hp₁ : ∑ k, (p : (offComplex hA).Chains 0) k = 1)
    (hp : ∀ j, (offComplex hA).homologyMk 0 p = hbA 0 j)
    (hcore : ∀ j, (offComplex hA).homologyMk 1 core = hbA 1 j)
    (hbQ : (offComplex hQ).HomologyBasis) (b₀ : (offComplex hQ).betti 0 = 0)
    (b₁ : (offComplex hQ).betti 1 = n) (b₂ : (offComplex hQ).betti 2 = n + 1)
    (b₃ : (offComplex hQ).betti 3 = 1)
    (arc : Fin n → σ → ℝ) (surface : Fin (n + 1) → σ → ℝ) (μ : σ → ℝ)
    (harc : ∀ a r, off r → deg r = 0 → weightedChain d 1 (arc a) r = 0)
    (hsurface : ∀ a r, off r → deg r = 1 → weightedChain d 1 (surface a) r = 0)
    (hμ : ∀ r, off r → deg r = 2 → weightedChain d 1 μ r = 0)
    (harcClass : ∀ j, (offComplex hQ).homologyMk 1
      ⟨_, offChain_mem_cycles hQ hdeg hup (harc (j.cast b₁))⟩ = hbQ 1 j)
    (hsurfaceClass : ∀ j, (offComplex hQ).homologyMk 2
      ⟨_, offChain_mem_cycles hQ hdeg hup (hsurface (j.cast b₂))⟩ = hbQ 2 j)
    (hμClass : ∀ j, (offComplex hQ).homologyMk 3 ⟨_, offChain_mem_cycles hQ hdeg hup hμ⟩ = hbQ 3 j)
    (hone : ∀ a b, coreSum deg d (V b) (arc a) =
      (if b = a.castSucc then 1 else 0) - if b = Fin.last n then 1 else 0)
    (sU : σ → ℝ) (hsU : ∀ r, off' r → deg r = 1 → weightedChain d 1 sU r = 0)
    (hsUA : offChain hA 1 (weightedChain d 1 sU) = (core : (offComplex hA).Chains 1)) :
    ∃ (b₁' : (offComplex hQ').betti 1 = n + 1) (b₂' : (offComplex hQ').betti 2 = n + 2)
      (hbQ' : (offComplex hQ').HomologyBasis) (arc' : Fin (n + 1) → σ → ℝ)
      (surface' : Fin (n + 2) → σ → ℝ)
      (harc' : ∀ a r, off' r → deg r = 0 → weightedChain d 1 (arc' a) r = 0)
      (hsurface' : ∀ a r, off' r → deg r = 1 → weightedChain d 1 (surface' a) r = 0),
      (offComplex hQ').betti 0 = 0 ∧ (offComplex hQ').betti 3 = 1 ∧
      (∀ j, (offComplex hQ').homologyMk 1
        ⟨_, offChain_mem_cycles hQ' hdeg hup' (harc' (j.cast b₁'))⟩ = hbQ' 1 j) ∧
      (∀ j, (offComplex hQ').homologyMk 2
        ⟨_, offChain_mem_cycles hQ' hdeg hup' (hsurface' (j.cast b₂'))⟩ = hbQ' 2 j) ∧
      (∀ j, (offComplex hQ').homologyMk 3 ⟨_, offChain_mem_cycles hQ' hdeg hup'
        fun r hr hi => hμ r ((hoff' r).1 hr).1 hi⟩ = hbQ' 3 j) ∧
      (∀ a b, coreSum deg d (V b) (arc' a) = if b = a then 1 else 0) ∧
      (∀ a, offChain hA 0 (weightedChain d 1 (arc' a)) = -(p : (offComplex hA).Chains 0)) ∧
      (∀ a : Fin (n + 1), surface' a.castSucc = surface a) ∧
      surface' (Fin.last (n + 1)) = sU ∧
      0 < ((extensionSign (offSplit deg hU hoff') 3 : ℤ) : ℝ) *
        (offComplex hQ).signRefinedTorsion hbQ *
          ((offComplex hA).signRefinedTorsion hbA * (offComplex hQ').signRefinedTorsion hbQ') := by
  classical
  let π : ∀ i, Fin ((offComplex hQ).rank i) ≃
      Fin ((offComplex hA).rank i) ⊕ Fin ((offComplex hQ').rank i) := offSplit deg hU hoff'
  have hclosedR : ∀ r s, onU s → (d r s : ℝ) ≠ 0 → onU r := fun r s hs h =>
    hclosed r s hs fun e => h (by simp [e])
  have hblk := submatrix_offSplit hU hoff' hclosedR hQ hA hQ'
  have hCL : (offComplex hQ).length ≤ 3 := Finset.sup_le fun s _ => hdeg3 _
  have hAL : (offComplex hA).length ≤ 3 := Finset.sup_le fun s _ => hdeg3 _
  have hQL : (offComplex hQ').length ≤ 3 := Finset.sup_le fun s _ => hdeg3 _
  have hArank : ∀ i, 2 ≤ i → (offComplex hA).rank i = 0 := fun i hi =>
    Fintype.card_eq_zero_iff.2 ⟨fun s => by
      have := hUdeg _ s.1.2; have : deg s.1.1 = i := s.2; omega⟩
  have hdQ : ∀ i z, (offComplex hQ).d i (offChain hQ (i + 1) z) =
      offChain hQ i (weightedChain d 1 z) := d_offChain hQ hdeg hup
  -- the chain that begins at the vertex of the circle
  obtain ⟨pf, hpdeg, hpf⟩ := exists_offChain_eq hA (p : (offComplex hA).Chains 0)
  obtain ⟨cf, hcdeg, hcf⟩ := exists_offChain_eq hA (core : (offComplex hA).Chains 1)
  let P : σ → ℝ := fun s => if onU s then pf s else 0
  let K : σ → ℝ := fun s => if onU s then cf s else 0
  have hPincl : subIncl π 0 (p : (offComplex hA).Chains 0) = offChain hQ 0 P := by
    rw [← hpf]; exact subIncl_offChain hU hoff' hQ hA hQ' 0 pf
  have hKincl : subIncl π 1 (core : (offComplex hA).Chains 1) = offChain hQ 1 K := by
    rw [← hcf]; exact subIncl_offChain hU hoff' hQ hA hQ' 1 cf
  have hPsum : ∑ x with deg x = 0 ∧ off x, P x = 1 := by
    rw [← hp₁, ← hpf]
    have hsub : ∑ x with deg x = 0 ∧ off x, P x = ∑ x with deg x = 0 ∧ onU x, pf x := by
      simp only [P]
      rw [← Finset.sum_filter, Finset.filter_filter]
      refine sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hU _ h.2⟩, h.2⟩⟩
    rw [hsub, Finset.sum_subtype _ (p := fun x => deg x = 0 ∧ onU x) (fun x => by simp)]
    refine (Fintype.sum_equiv ((faceEquiv (fun s : Subtype onU => deg s) 0).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter onU fun s => deg s = 0).trans
        (Equiv.subtypeEquivRight fun _ => and_comm))) _ _ fun k => ?_).symm
    rfl
  obtain ⟨c₀, w, hw⟩ := exists_sub_sum_mem_boundaries b₀ hbQ (fun j => (j.cast b₀).elim0)
    (fun j => (j.cast b₀).elim0) (v := -offChain hQ 0 P) trivial
  simp only [univ_eq_empty, sum_empty, sub_zero] at hw
  obtain ⟨wf, hwdeg, rfl⟩ := exists_offChain_eq hQ w
  rw [hdQ, ← map_neg] at hw
  have htotal : ∀ T : σ → ℝ, (∀ s, T s ≠ 0 → deg s = 1) →
      (∑ b, coreSum deg d (V b) T) + ∑ x with deg x = 0 ∧ off x, weightedChain d 1 T x = 0 := by
    intro T hT
    have hx : ∀ x, ∑ t with deg t = 1, (d x t : ℝ) * T t = weightedChain d 1 T x := fun x => by
      rw [weightedChain_one, Finset.sum_filter_of_ne]
      exact fun t _ ht => hT t (right_ne_zero_of_mul ht)
    have hb : ∑ b, coreSum deg d (V b) T =
        ∑ x with deg x = 0 ∧ ¬off x, weightedChain d 1 T x := by
      simp only [coreSum, hx]
      rw [← Finset.sum_biUnion fun b _ b' _ hne => Finset.disjoint_left.2 fun x h h' =>
        hne ((hVcover x (hV b x h).1 (hV b x h).2).unique h h')]
      refine sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨b, h⟩ => hV b x h, fun h => (hVcover x h.1 h.2).exists⟩
    rw [hb, add_comm]
    have hsplit := Finset.sum_filter_add_sum_filter_not (univ.filter fun x => deg x = 0) off
      (weightedChain d 1 T)
    simp only [Finset.filter_filter] at hsplit
    rw [hsplit]
    simp only [← hx]
    rw [sum_comm]
    refine sum_eq_zero fun t ht => ?_
    rw [← sum_mul, ← Int.cast_sum, haug t (mem_filter.1 ht).2, Int.cast_zero, zero_mul]
  let arc1 : Fin n → σ → ℝ := fun a s => if deg s = 1 then arc a s else 0
  have hcoreAdd : ∀ b (T : σ → ℝ) (c : Fin n → ℝ),
      coreSum deg d (V b) (fun s => T s + ∑ a, c a * arc1 a s) =
        coreSum deg d (V b) T + ∑ a, c a * coreSum deg d (V b) (arc a) := fun b T c => by
    rw [coreSum_add]
    congr 1
    simp only [coreSum, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm (s := (univ : Finset (Fin n)))]
    refine sum_congr rfl fun t ht => sum_congr rfl fun a _ => ?_
    simp only [arc1, (mem_filter.1 ht).2, if_true]
    ring
  let L : σ → ℝ := fun s => wf s + ∑ a : Fin n, (-coreSum deg d (V a.castSucc) wf) * arc1 a s
  have harc1 : ∀ a, offChain hQ 1 (arc1 a) = offChain hQ 1 (arc a) := fun a =>
    offChain_eq_of_forall hQ fun s _ hs => if_pos hs
  have hLchain : offChain hQ 1 L = offChain hQ 1 wf +
      ∑ a : Fin n, (-coreSum deg d (V a.castSucc) wf) • offChain hQ 1 (arc a) := by
    rw [show L = wf + ∑ a : Fin n, (-coreSum deg d (V a.castSucc) wf) • arc1 a from
      funext fun s => by simp [L, Finset.sum_apply], map_add, map_sum]
    simp only [map_smul, harc1]
  have hdL : (offComplex hQ).d 0 (offChain hQ 1 L) =
      subIncl π 0 (-(p : (offComplex hA).Chains 0)) := by
    have hz : ∀ a, (offComplex hQ).d 0 (offChain hQ 1 (arc a)) = 0 := fun a =>
      offChain_mem_cycles hQ hdeg hup (harc a)
    rw [hLchain, map_add, map_sum, hdQ, hw, map_neg, map_neg, hPincl]
    simp [hz]
  have hwsum : ∑ b, coreSum deg d (V b) wf = 1 := by
    have h := htotal wf hwdeg
    rw [sum_congr rfl fun x hx => show weightedChain d 1 wf x = -P x from
      eq_of_offChain_eq hQ hw (mem_filter.1 hx).2.2 (mem_filter.1 hx).2.1, sum_neg_distrib,
      hPsum] at h
    linarith
  have hcoreL : ∀ b, coreSum deg d (V b) L = if b = Fin.last n then 1 else 0 := fun b => by
    rw [hcoreAdd]
    simp only [hone]
    cases b using Fin.lastCases with
    | last =>
      have h := hwsum
      rw [Fin.sum_univ_castSucc] at h
      simp only [if_true, fun a : Fin n => (Fin.castSucc_lt_last a).ne', if_false, zero_sub,
        mul_neg, mul_one, neg_neg]
      linarith
    | cast b =>
      simp [(Fin.castSucc_lt_last b).ne, mul_ite, Finset.sum_ite_eq]
  -- the surface bounded by the circle
  have hw₂ : (offComplex hQ).d 1 (offChain hQ 2 sU) =
      subIncl π 1 (core : (offComplex hA).Chains 1) := by
    rw [hdQ, hKincl]
    refine offChain_eq_of_forall hQ fun r hr hi => ?_
    by_cases h : onU r
    · rw [show K r = cf r from if_pos h]
      exact eq_of_offChain_eq hA (hsUA.trans hcf.symm) h hi
    · rw [show K r = 0 from if_neg h]
      exact hsU r ((hoff' r).2 ⟨hr, h⟩) hi
  -- the two theorems on a cut along a circle
  let z : ∀ i, Fin ((offComplex hQ).betti i) → (offComplex hQ).cycles i := fun i => match i with
    | 0 => fun j => (j.cast b₀).elim0
    | 1 => fun j => ⟨_, offChain_mem_cycles hQ hdeg hup (harc (j.cast b₁))⟩
    | 2 => fun j => ⟨_, offChain_mem_cycles hQ hdeg hup (hsurface (j.cast b₂))⟩
    | 3 => fun _ => ⟨_, offChain_mem_cycles hQ hdeg hup hμ⟩
    | i + 4 => fun j => ((j.cast (eq_of_rank_eq_zero
        ((offComplex hQ).rank_eq_zero (i + 4) (by omega))).2.1)).elim0
  have hz : ∀ i j, (offComplex hQ).homologyMk i (z i j) = hbQ i j
    | 0, j => (j.cast b₀).elim0
    | 1, j => harcClass j
    | 2, j => hsurfaceClass j
    | 3, j => hμClass j
    | i + 4, j => ((j.cast (eq_of_rank_eq_zero
        ((offComplex hQ).rank_eq_zero (i + 4) (by omega))).2.1)).elim0
  have hp' : ∀ j, (offComplex hA).homologyMk 0 ⟨(p : (offComplex hA).Chains 0), trivial⟩ =
      hbA 0 j := fun j => hp j
  obtain ⟨b₁', b₂', hbQ', arcC, surfC, μC, b₀', b₃', harcC, hsurfC, hμC, eLast, eArc, eSLast,
      eSurf, eμ⟩ :=
    exists_homologyBasis_of_circleCut π hblk hCL (hArank 2 le_rfl) (hArank 3 (by omega)) hbA hbQ
      (p : (offComplex hA).Chains 0) core bA₀ bA₁ b₀ b₁ b₂ b₃ hp' hcore (offChain hQ 1 L)
      (offChain hQ 2 sU) hdL hw₂ z hz
  have hquot : ∀ i f, quotChain π i (offChain hQ i f) = offChain hQ' i f :=
    quotChain_offChain hU hoff' hQ hA hQ'
  have hsign := signRefinedTorsion_pos_of_circleCut π hblk hCL hAL hQL (hArank 2 le_rfl)
    (hArank 3 (by omega)) hbA hbQ' hbQ (p : (offComplex hA).Chains 0) core arcC surfC μC bA₀ bA₁
    b₀' b₁' b₂' b₃' b₀ b₁ b₂ b₃ hp' hcore harcC hsurfC hμC (offChain hQ 1 L) (offChain hQ 2 sU)
    hdL hw₂ eLast.symm eSLast.symm z hz
    (fun j => by rw [eArc, eLast]; simp) (fun j => by rw [eSurf]; simp) fun j => (eμ j).symm
  let arc' : Fin (n + 1) → σ → ℝ := Fin.snoc (fun a s => L s + arc1 a s) L
  let surface' : Fin (n + 2) → σ → ℝ := Fin.snoc surface sU
  have hC1 : ∀ a, (arcC a : (offComplex hQ').Chains 1) = offChain hQ' 1 (arc' a) := fun a => by
    cases a using Fin.lastCases with
    | last => rw [eLast, hquot]; simp [arc']
    | cast a =>
      rw [eArc]
      show quotChain π 1 (offChain hQ 1 (arc ((a.cast b₁.symm).cast b₁))) +
        quotChain π 1 (offChain hQ 1 L) = _
      simp only [Fin.cast_cast, Fin.cast_eq_self, arc', Fin.snoc_castSucc]
      rw [hquot, hquot, ← map_add]
      exact offChain_eq_of_forall hQ' fun s _ hs => by simp [arc1, hs, add_comm]
  have hC2 : ∀ a, (surfC a : (offComplex hQ').Chains 2) = offChain hQ' 2 (surface' a) := fun a => by
    cases a using Fin.lastCases with
    | last => rw [eSLast, hquot]; simp [surface']
    | cast a =>
      rw [eSurf]
      show quotChain π 2 (offChain hQ 2 (surface ((a.cast b₂.symm).cast b₂))) = _
      rw [hquot]
      simp [surface']
  have hincl : ∀ i (f : σ → ℝ) (u : (offComplex hA).Chains i),
      offChain hQ i f = subIncl π i u → offChain hA i f = u := by
    intro i f u h
    funext k
    have e := congrFun h ((π i).symm (.inl k))
    simp only [subIncl, LinearMap.comp_apply, LinearMap.inl_apply] at e
    rw [joinChain_apply, Equiv.apply_symm_apply] at e
    exact (congrArg f (faceEquiv_offSplit_symm_inl hU hoff' i k).symm).trans e
  have hdarc' : ∀ a, offChain hQ 0 (weightedChain d 1 (arc' a)) =
      subIncl π 0 (-(p : (offComplex hA).Chains 0)) := fun a => by
    rw [← hdQ]
    cases a using Fin.lastCases with
    | last => simpa [arc'] using hdL
    | cast a =>
      rw [show offChain hQ 1 (arc' a.castSucc) = offChain hQ 1 L + offChain hQ 1 (arc a) by
        rw [← harc1, ← map_add]; simp [arc']; rfl, map_add, hdL]
      rw [show (offComplex hQ).d 0 (offChain hQ 1 (arc a)) = 0 from
        offChain_mem_cycles hQ hdeg hup (harc a), add_zero]
  refine ⟨b₁', b₂', hbQ', arc', surface', fun a r hr hi => ?_, fun a r hr hi => ?_, b₀', b₃',
    fun j => (congrArg _ (Subtype.ext (hC1 _).symm)).trans (harcC j),
    fun j => (congrArg _ (Subtype.ext (hC2 _).symm)).trans (hsurfC j),
    fun j => (congrArg _ (Subtype.ext ?_)).trans (hμC j), fun a b => ?_,
    fun a => hincl 0 _ _ (hdarc' a), fun a => by simp [surface'], by simp [surface'], hsign⟩
  · refine eq_of_offChain_eq hQ' (z' := 0) ?_ hr hi
    rw [← d_offChain hQ' hdeg hup', ← hC1, map_zero]
    exact (arcC a).2
  · refine eq_of_offChain_eq hQ' (z' := 0) ?_ hr hi
    rw [← d_offChain hQ' hdeg hup', ← hC2, map_zero]
    exact (surfC a).2
  · exact (hquot 3 μ).symm.trans (eμ ((0 : Fin 1).cast b₃.symm)).symm
  · cases a using Fin.lastCases with
    | last => simpa [arc'] using hcoreL b
    | cast a =>
      simp only [arc', Fin.snoc_castSucc]
      rw [coreSum_add, hcoreL, show coreSum deg d (V b) (arc1 a) = coreSum deg d (V b) (arc a) from
        coreSum_congr fun t ht => .inr (if_pos ht), hone]
      ring

/-- The complex off the cores cut along the circle: over a field the product of the sign of the
real torsion with the torsion is the product of those of the circle and of the rest. -/
theorem sign_mul_torsion_off_circle (hU : ∀ s, onU s → off s)
    (hoff' : ∀ s, off' s ↔ off s ∧ ¬onU s) (hclosed : ∀ r s, onU s → d r s ≠ 0 → onU r)
    (hdeg3 : ∀ s, deg s ≤ 3)
    (hQ : IsSquareZero (fun s : Subtype off => deg s) fun r s => (d r s : ℝ))
    (hA : IsSquareZero (fun s : Subtype onU => deg s) fun r s => (d r s : ℝ))
    (hQ' : IsSquareZero (fun s : Subtype off' => deg s) fun r s => (d r s : ℝ))
    {hbQ : (offComplex hQ).HomologyBasis} {hbA : (offComplex hA).HomologyBasis}
    {hbQ' : (offComplex hQ').HomologyBasis}
    (hpos : 0 < ((extensionSign (offSplit deg hU hoff') 3 : ℤ) : ℝ) *
      (offComplex hQ).signRefinedTorsion hbQ *
        ((offComplex hA).signRefinedTorsion hbA * (offComplex hQ').signRefinedTorsion hbQ'))
    {F : Type*} [Field F] {a : σ → σ → F} (ha : ∀ r s, a r s ≠ 0 → d r s ≠ 0)
    {hQF : IsSquareZero (fun s : Subtype off => deg s) fun r s => a r s}
    {hAF : IsSquareZero (fun s : Subtype onU => deg s) fun r s => a r s}
    {hQ'F : IsSquareZero (fun s : Subtype off' => deg s) fun r s => a r s}
    (hAc : (ofFaces _ _ hAF).IsAcyclic) (hQ'c : (ofFaces _ _ hQ'F).IsAcyclic) :
    ∃ h : (ofFaces _ _ hQF).IsAcyclic,
      ((SignType.sign ((offComplex hQ).signRefinedTorsion hbQ) : ℤ) : F) * h.torsion =
        ((SignType.sign ((offComplex hA).signRefinedTorsion hbA) : ℤ) : F) * hAc.torsion *
          (((SignType.sign ((offComplex hQ').signRefinedTorsion hbQ') : ℤ) : F) *
            hQ'c.torsion) := by
  let b : σ → σ → ℝ × F := fun r s => ((d r s : ℝ), a r s)
  have hb : ∀ (p : σ → Prop) [DecidablePred p],
      IsSquareZero (fun s : Subtype p => deg s) (fun r s => (d r s : ℝ)) →
        IsSquareZero (fun s : Subtype p => deg s) (fun r s => a r s) →
          IsSquareZero (fun s : Subtype p => deg s) fun r s => b r s := fun p _ h h' r s hrs =>
    Prod.ext (by simpa [b, Prod.fst_sum] using h r s hrs)
        (by simpa [b, Prod.snd_sum] using h' r s hrs)
  have hclosed' : ∀ r s, onU s → b r s ≠ 0 → onU r := fun r s hs h => by
    refine hclosed r s hs fun e => h (Prod.ext (by simp [b, e]) ?_)
    exact by_contra fun h' => ha r s h' e
  have hblk := submatrix_offSplit hU hoff' hclosed' (hb off hQ hQF) (hb onU hA hAF)
    (hb off' hQ' hQ'F)
  exact sign_mul_torsion_of_cut (C := ofFaces _ _ (hb off hQ hQF))
    (A := ofFaces _ _ (hb onU hA hAF)) (Q := ofFaces _ _ (hb off' hQ' hQ'F))
    (f := RingHom.fst ℝ F) (g := RingHom.snd ℝ F) rfl rfl rfl rfl rfl rfl
    (offSplit deg hU hoff') hblk (Finset.sup_le fun s _ => hdeg3 _)
    (Finset.sup_le fun s _ => hdeg3 _) (Finset.sup_le fun s _ => hdeg3 _) hpos hAc hQ'c

end Canon.BasedChainComplex

end
