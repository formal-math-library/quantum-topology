import Canon.Lemmas.Soergel.Singular.Hochschild.FreeRight
import Canon.Lemmas.Soergel.Singular.Web.TensorRings
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterPiece
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordStep

/-!
# The complex of a word as a complex of rings of webs

By induction over the letters, the terms of the complex of a coloured braid word are the rings of
the open webs for all levels.

## Main results

* `WebsterWilliamson.exists_isWordTerms`: the isomorphism.
-/

open Soergel Soergel.Singular Soergel.GradedBimoduleComplex Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] [IsDomain k] {n N : ℕ} {μ : Fin n → ℕ} (hN : ∑ a, μ a = N)
  {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

namespace levelWeb

variable (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) (I : Levels (μ ∘ adjSwap n l.1) w)

theorem fromFirst_leftVar (y : ColourVar μ) :
    fromFirst k hN i I (LetterRing.leftVar k μ l.1 i y) = leftVar k hN (.cons i I) y := by
  have h₀ : cableVar k μ hN y ∈
      blockInvariants k ((openWeb (letterStarts μ l.1 i)).edge (0 : Fin 4)) :=
    blockInvariants_mono (fun _ _ h ↦ (intervals_colourStarts_eq_iff hN).1
      (openWeb.edge_zero_eq_iff.1 h)) (blockVar_mem_blockInvariants _ _)
  have h := (agree_firstLetterEquiv k hN i).apply_left (isLetterWeb_letterStarts i) y h₀
  refine (congrArg (fromFirst k hN i I) h.symm).trans
    ((fromFirst_firstLetterEquiv k hN i I _).trans ?_)
  exact (toFirst i I).ringMap_edgeClass (0 : Fin 4) ⟨_, h₀⟩ _

theorem fromRest_rightVar (y : ColourVar (endColours w (μ ∘ adjSwap n l.1))) :
    fromRest k i I (rightVar k (sum_adjSwap μ hN l.1) I y) = rightVar k hN (.cons i I) y := by
  have e : (toRest (N := N) (l := l) i I).edge (Fin.last (2 * w.length + 1)) =
      Fin.last (2 * (w.length + 1) + 1) := Fin.ext (by
    change 2 + (2 * w.length + 1) = 2 * (w.length + 1) + 1
    omega)
  have h : cableVar k _ (sum_endColours _ (sum_adjSwap μ hN l.1) w) y ∈
      blockInvariants k ((levelWeb N _ w I).edge (Fin.last (2 * w.length + 1))) :=
    blockInvariants_mono (fun _ _ ↦ (edge_last_eq_iff (sum_adjSwap μ hN l.1) I).1)
      (blockVar_mem_blockInvariants _ y)
  have h₁ := (toRest i I).ringMap_edgeClass (Fin.last (2 * w.length + 1)) ⟨_, h⟩
    (blockInvariants_mono (Web.Hom.edge_eq _ _) h)
  exact h₁.trans (Web.edgeClass_congr e _ _)

theorem fromFirst_mem {q : ℤ} {z : LetterRing k μ l.1 i} (hz : z ∈ LetterRing.piece k μ l.1 i q) :
    fromFirst k hN i I z ∈ (levelWeb N μ (l :: w) (.cons i I)).ringPiece k q := by
  have h := (agree_firstLetterEquiv k hN i).comp (firstLetterEquiv k hN i).symm.toAlgHom
  have e : (firstLetterEquiv k hN i).symm.toAlgHom.comp (firstLetterEquiv k hN i).toAlgHom =
      .id k _ := AlgHom.ext (firstLetterEquiv k hN i).symm_apply_apply
  rw [e] at h
  exact (toFirst i I).ringMap_mem_ringPiece (h.mem_ringPiece (isLetterWeb_letterStarts i) hz)

end levelWeb

namespace Levels

variable (i : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1)) (I : Levels (μ ∘ adjSwap n l.1) w)

theorem degree_cons : degree (w := l :: w) (.cons i I) = letterDegree l.2 i + I.degree := by
  exact Fin.sum_univ_succ _

theorem shift_cons : shift (w := l :: w) (.cons i I) =
    ((i : ℤ) ^ 2 - μ (lo n l.1) * μ (hi n l.1) - letterDegree l.2 i) + I.shift := by
  rw [shift, degree_cons, sub_add_eq_sub_sub, shift, sub_add_sub_comm, ← sub_add_eq_sub_sub]
  exact congrArg (· - _) (Fin.sum_univ_succ _)

end Levels

section Cons

open levelWeb

variable {e₂ : (braidComplex k (μ ∘ adjSwap n l.1) w).carrier ≃ₗ[k]
  ∀ I, (levelWeb N (μ ∘ adjSwap n l.1) w I).ring k}

theorem exists_cons_equiv (h₂ : IsWordTerms (sum_adjSwap μ hN l.1) e₂) :
    ∃ e : ((letterComplex μ l.1 k l.2).tensor (braidComplex k (μ ∘ adjSwap n l.1) w)).carrier ≃ₗ[k]
      ∀ I, (levelWeb N μ (l :: w) I).ring k, ∀ m m' i I, e (tmul _ _ m m') (.cons i I) =
        fromFirst k hN i I (letterTerms k μ l.1 l.2 m i) * fromRest k i I (e₂ m' I) := by
  let c : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1) × Levels (μ ∘ adjSwap n l.1) w ≃
    Levels μ (l :: w) := Fin.consEquiv fun t ↦ Fin (maxLevel μ (l :: w) t + 1)
  choose E hE hE' using fun x : Fin (min (μ (lo n l.1)) (μ (hi n l.1)) + 1) ×
    Levels (μ ∘ adjSwap n l.1) w ↦ exists_balancedEquiv k hN x.1 x.2
  obtain ⟨E', hE''⟩ := exists_tensor_equiv (M := letterComplex μ l.1 k l.2)
    (N := braidComplex k (μ ∘ adjSwap n l.1) w) (p := Prod.fst) (q := Prod.snd)
    Function.bijective_id (letterTerms k μ l.1 l.2) e₂ (letterTerms_xr l.2) h₂.xl E
  refine ⟨E'.trans (LinearEquiv.piCongrLeft k (fun I ↦ (levelWeb N μ (l :: w) I).ring k) c),
    fun m m' i I ↦ ?_⟩
  refine (Equiv.piCongrLeft_apply_apply (fun I ↦ (levelWeb N μ (l :: w) I).ring k) c _ (i, I)).trans
    ((hE'' m m' (i, I)).trans ?_)
  rw [map_mul, hE, hE']

variable {e : ((letterComplex μ l.1 k l.2).tensor
    (braidComplex k (μ ∘ adjSwap n l.1) w)).carrier ≃ₗ[k] ∀ I, (levelWeb N μ (l :: w) I).ring k}
  (h₂ : IsWordTerms (sum_adjSwap μ hN l.1) e₂) (he : ∀ m m' i I, e (tmul _ _ m m') (.cons i I) =
    fromFirst k hN i I (letterTerms k μ l.1 l.2 m i) * fromRest k i I (e₂ m' I))

include he

theorem cons_equiv_xl (y : ColourVar μ) (m) (I : Levels μ (l :: w)) :
    e (((letterComplex μ l.1 k l.2).tensor (braidComplex k (μ ∘ adjSwap n l.1) w)).xl y m) I =
      leftVar k hN I y * e m I := by
  obtain ⟨i, I, rfl⟩ := I.exists_cons
  induction m using tensor_induction with
  | tmul m m' =>
    rw [tensor_xl_tmul, he, he, letterTerms_xl, map_mul, fromFirst_leftVar, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, mul_add]

include h₂

theorem cons_equiv_xr (y : ColourVar (endColours w (μ ∘ adjSwap n l.1))) (m)
    (I : Levels μ (l :: w)) :
    e (((letterComplex μ l.1 k l.2).tensor (braidComplex k (μ ∘ adjSwap n l.1) w)).xr y m) I =
      rightVar k hN I y * e m I := by
  obtain ⟨i, I, rfl⟩ := I.exists_cons
  induction m using tensor_induction with
  | tmul m m' =>
    rw [tensor_xr_tmul, he, he, h₂.xr, map_mul, fromRest_rightVar, mul_left_comm]
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, Pi.add_apply, mul_add]

theorem cons_equiv_mem {m} {p b : ℤ}
    (hm : m ∈ ((letterComplex μ l.1 k l.2).tensor
      (braidComplex k (μ ∘ adjSwap n l.1) w)).piece p b) (I : Levels μ (l :: w)) :
    (b = I.degree → e m I ∈ (levelWeb N μ (l :: w) I).ringPiece k (p - I.shift)) ∧
      (b ≠ I.degree → e m I = 0) := by
  obtain ⟨i, I, rfl⟩ := I.exists_cons
  let S : Submodule k ((letterComplex μ l.1 k l.2).tensor
      (braidComplex k (μ ∘ adjSwap n l.1) w)).carrier :=
    (if b = (Levels.cons i I).degree then (levelWeb N μ (l :: w) (.cons i I)).ringPiece k
      (p - (Levels.cons i I).shift) else ⊥).comap (LinearMap.proj _ ∘ₗ e.toLinearMap)
  have hS (m) : m ∈ S ↔ e m (.cons i I) ∈ (if b = (Levels.cons i I).degree then
    (levelWeb N μ (l :: w) (.cons i I)).ringPiece k (p - (Levels.cons i I).shift) else ⊥) := .rfl
  suffices h : m ∈ S by
    rw [hS] at h
    refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rwa [if_pos hb] at h
    · rwa [if_neg hb, Submodule.mem_bot] at h
  refine tensor_piece_le _ _ (fun p' b' m m' hm hm' ↦ ?_) hm
  rw [hS, he]
  have h₁ := letterTerms_mem l.2 hm i
  have h₂ := h₂.mem hm' I
  by_cases hb₁ : b' = letterDegree l.2 i
  · by_cases hb₂ : b - b' = I.degree
    · rw [if_pos (by rw [Levels.degree_cons]; omega)]
      refine mem_of_eq (Web.mul_mem_ringPiece (fromFirst_mem hN i I (h₁.1 hb₁))
        ((toRest i I).ringMap_mem_ringPiece (h₂.1 hb₂))) ?_
      rw [Levels.shift_cons]
      ring
    · rw [h₂.2 hb₂, map_zero, mul_zero]
      exact zero_mem _
  · rw [h₁.2 hb₁, map_zero, zero_mul]
    exact zero_mem _

omit he h₂

theorem isWordTerms_cons (h₂ : IsWordTerms (sum_adjSwap μ hN l.1) e₂)
    (he : ∀ m m' i I, e (tmul _ _ m m') (.cons i I) =
      fromFirst k hN i I (letterTerms k μ l.1 l.2 m i) * fromRest k i I (e₂ m' I)) :
    IsWordTerms (w := l :: w) hN e where
  xl := cons_equiv_xl hN he
  xr := cons_equiv_xr hN h₂ he
  mem := cons_equiv_mem hN h₂ he
  levelDiff_apply hf hf' m J := levelDiff_cons hN hf hf' h₂ he m J

end Cons

section Nil

open levelWeb

variable (I : Levels μ ([] : List (Fin (n - 1) × Bool)))

omit [IsDomain k] in
theorem leftVar_eq_rightVar (y : ColourVar μ) : leftVar k hN I y = rightVar k hN I y := by
  let W := levelWeb N μ [] I
  have hy : cableVar k μ hN y ∈ blockInvariants k (W.vertex (0 : Fin 1)) :=
    blockInvariants_mono (fun _ _ h ↦ (edge_zero_eq_iff hN I).1 (openWeb.edge_zero_eq_iff.2 h))
      (blockVar_mem_blockInvariants _ y)
  exact W.edgeClass_left_eq_right (0 : Fin 1) hy

theorem bijective_aeval_leftVar : Function.Bijective
    (MvPolynomial.aeval (leftVar k hN I) : MvPolynomial (ColourVar μ) k →ₐ[k] _) := by
  let W := levelWeb N μ [] I
  constructor
  · obtain ⟨φ, hφ⟩ := W.exists_algHom (B := MvPolynomial (Fin N) k) (fun _ ↦ Subalgebra.val _)
      fun _ _ _ _ _ ↦ rfl
    have h : φ.comp (MvPolynomial.aeval (leftVar k hN I)) = MvPolynomial.aeval (cableVar k μ hN) :=
      MvPolynomial.algHom_ext fun y ↦ (congrArg φ (MvPolynomial.aeval_X _ y)).trans
        ((hφ _ _).trans (MvPolynomial.aeval_X (cableVar k μ hN) y).symm)
    have h' : Function.Injective (φ.comp (MvPolynomial.aeval (leftVar k hN I))) :=
      h ▸ aeval_blockVar_injective _ (card_cableBlock _ hN)
    exact Function.Injective.of_comp (f := φ) h'
  · refine W.mem_of_forall_edgeClass_mem (MvPolynomial.aeval (R := k) (leftVar k hN I)).range
      fun (x : Fin 2) p ↦ ?_
    have key (p : blockInvariants k (W.edge (0 : Fin 2))) :
        W.edgeClass k (0 : Fin 2) p ∈
          (MvPolynomial.aeval (R := k) (leftVar k hN I)).range := by
      obtain ⟨p, hp⟩ := p
      obtain ⟨g, rfl⟩ := exists_aeval_blockVar_eq _ (card_cableBlock _ hN)
        (blockInvariants_mono (fun _ _ h ↦ (edge_zero_eq_iff hN I).2 h) hp)
      exact ⟨g, (Web.edgeClass_aeval _ g _).symm⟩
    match x with
    | 0 => exact key p
    | 1 =>
      have hv : p.1 ∈ blockInvariants k (W.vertex (0 : Fin 1)) :=
        blockInvariants_mono (fun _ _ h ↦ openWeb.edge_last_eq_iff.2 h) p.2
      exact W.edgeClass_left_eq_right (R := k) (0 : Fin 1) hv ▸ key _

theorem exists_nil_equiv : ∃ e : (regularGraded k (colourWeight μ)).carrier ≃ₗ[k]
    ∀ I : Levels μ ([] : List (Fin (n - 1) × Bool)), (levelWeb N μ [] I).ring k,
      ∀ m I, e m I = MvPolynomial.aeval (leftVar k hN I) m := by
  let f : (regularGraded k (colourWeight μ)).carrier →ₗ[k]
      ∀ I : Levels μ ([] : List (Fin (n - 1) × Bool)), (levelWeb N μ [] I).ring k :=
    LinearMap.pi fun I ↦ (MvPolynomial.aeval (leftVar k hN I)).toLinearMap
  have hI (I J : Levels μ ([] : List (Fin (n - 1) × Bool))) : I = J := funext fun t ↦ t.elim0
  refine ⟨.ofBijective f ⟨fun m m' h ↦ ?_, fun u ↦ ?_⟩, fun _ _ ↦ rfl⟩
  · exact (bijective_aeval_leftVar hN fun t ↦ t.elim0).1 (congrFun h _)
  · obtain ⟨m, hm⟩ := (bijective_aeval_leftVar hN fun t ↦ t.elim0).2 (u _)
    exact ⟨m, funext fun I ↦ by
      obtain rfl := hI (fun t ↦ t.elim0) I
      exact hm⟩

theorem aeval_leftVar_mem {m : MvPolynomial (ColourVar μ) k} {p : ℤ}
    (hm : m.IsWeightedHomogeneous (colourWeight μ) p) :
    MvPolynomial.aeval (leftVar k hN I) m ∈ (levelWeb N μ [] I).ringPiece k p := by
  have h {q : MvPolynomial (Fin N) k} (hq : q ∈ blockInvariants k (cableBlock μ hN)) :
      q ∈ blockInvariants k ((levelWeb N μ [] I).edge (0 : Fin 2)) :=
    blockInvariants_mono (fun _ _ ↦ (edge_zero_eq_iff hN I).1) hq
  have hv (y) := h (blockVar_mem_blockInvariants (k := k) (cableBlock μ hN) (μ := μ) y)
  rw [← show _ = MvPolynomial.aeval (leftVar k hN I) m from
    Web.edgeClass_aeval hv m (h (cableVarEquiv μ hN m).2)]
  exact Web.edgeClass_mem_ringPiece (aeval_cableVar_mem μ hN hm)

theorem isWordTerms_nil {e : (regularGraded k (colourWeight μ)).carrier ≃ₗ[k]
    ∀ I : Levels μ ([] : List (Fin (n - 1) × Bool)), (levelWeb N μ [] I).ring k}
    (he : ∀ m I, e m I = MvPolynomial.aeval (leftVar k hN I) m) : IsWordTerms (w := []) hN e where
  xl y (m : MvPolynomial (ColourVar μ) k) I := by
    refine (he (MvPolynomial.X y * m : MvPolynomial (ColourVar μ) k) I).trans ?_
    exact (map_mul _ _ _).trans (congrArg₂ _ (MvPolynomial.aeval_X _ y) (he m I).symm)
  xr y (m : MvPolynomial (ColourVar μ) k) I := by
    refine (he (MvPolynomial.X y * m : MvPolynomial (ColourVar μ) k) I).trans ?_
    exact (map_mul _ _ _).trans (congrArg₂ _ ((MvPolynomial.aeval_X _ y).trans
      (leftVar_eq_rightVar hN I y)) (he m I).symm)
  mem {m p b} hm I := by
    have hd : I.degree = 0 := Finset.sum_eq_zero fun t _ ↦ t.elim0
    have hs : I.shift = 0 := by
      rw [Levels.shift, hd, sub_zero]
      exact Finset.sum_eq_zero fun t _ ↦ t.elim0
    rw [hd, hs, sub_zero]
    by_cases hb : b = 0
    · subst hb
      exact ⟨fun _ ↦ he m I ▸ aeval_leftVar_mem hN I hm, fun h ↦ (h rfl).elim⟩
    · have hp : (regularGraded k (colourWeight μ)).piece p b = ⊥ := if_neg hb
      have hm : m = 0 := (Submodule.mem_bot k).1 (hp.le hm)
      exact ⟨fun h ↦ (hb h).elim, fun _ ↦ (congrArg (e · I) hm).trans (congrFun (map_zero e) I)⟩
  levelDiff_apply hf hf' m J := by
    rw [levelDiff_apply]
    refine (Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun t _ ↦ t.elim0).trans ?_
    exact ((congrArg _ (congrFun (map_zero e) J)).trans (map_zero _)).symm

end Nil

/-- **The complex of a coloured braid word** is the complex of the rings of the open webs. -/
theorem exists_isWordTerms : ∀ {μ : Fin n → ℕ} (hN : ∑ a, μ a = N) (w : List (Fin (n - 1) × Bool)),
    ∃ e : (braidComplex k μ w).carrier ≃ₗ[k] ∀ I : Levels μ w, (levelWeb N μ w I).ring k,
      IsWordTerms hN e
  | _, hN, [] => (exists_nil_equiv hN).imp fun _ ↦ isWordTerms_nil hN
  | μ, hN, l :: w => by
    obtain ⟨e₂, h₂⟩ := exists_isWordTerms (sum_adjSwap μ hN l.1) w
    exact (exists_cons_equiv hN h₂).imp fun _ ↦ isWordTerms_cons hN h₂

end WebsterWilliamson
