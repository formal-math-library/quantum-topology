import Canon.Models.TangleStacking.InterchangeMap
import Canon.Models.TangleStacking.AnnulusClause

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- If a path of `S`-points along a forward path of `S` is the image of a piece of an annulus of
`T` carried by `ρ` onto the annulus `j'` of `S`, the piece of `ρ` is a forward path. -/
theorem forward_piece_of_flag {T S : RibbonTangle Lab} {j : Fin T.annuli} {j' : Fin S.annuli}
    {ρ : Circle × I ≃ₜ Circle × I} {M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hρ : ∀ q, M (T.toFun (.inr (j, q))) = S.toFun (.inr (j', ρ q)))
    {θ : C(I, ℝ)} {s : C(I, I)} {pw : I → I}
    {c' : Fin S.bands ⊕ Fin S.annuli}
    {γ' : I → (Fin S.bands × I × I) ⊕ (Fin S.annuli × Circle × I)} (hγ' : γ' ∈ forwardPaths c')
    (hpt : ∀ v, S.toFun (γ' v) = M (T.toFun (.inr (j, Circle.exp (θ (pw v)), s (pw v))))) :
    ∃ (θ' : C(I, ℝ)) (s' : C(I, I)), Monotone θ' ∧ Monotone s' ∧
      ∀ v, ρ (Circle.exp (θ (pw v)), s (pw v)) = (Circle.exp (θ' v), s' v) := by
  have heq : ∀ v, γ' v = .inr (j', ρ (Circle.exp (θ (pw v)), s (pw v))) := fun v => by
    apply S.isEmbedding.injective
    rw [hpt v, hρ]
  rcases c' with b | j''
  · exfalso
    obtain ⟨t, s'', -, -, rfl⟩ := hγ'
    exact Sum.inl_ne_inr (heq 0)
  · obtain ⟨θ', s', hθ', hs'', rfl⟩ := hγ'
    refine ⟨θ', s', hθ', hs'', fun v => ?_⟩
    have := heq v
    simp only [Sum.inr.injEq, Prod.mk.injEq] at this
    exact this.2.symm

/-- Below the middle zone the level map carries a point of the lower factor, placed through the
stacking, to the point placed by the horizontal map of the juxtaposition. -/
theorem levelMap_lowPlace_exact {T T' TT : RibbonTangle Lab} {P f τ φ : ℝ × ℝ → ℝ} {η : ℝ}
    (hTT : T.IsStacking T' TT)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      τ ((TT.toFun X).1, (TT.toFun X).2.2))
    (hτ : ∀ x h, h ≤ 1 / 2 - 2 * η → τ (x, h) = f (x, 2 * h))
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (hW : (T.toFun W).2.2 / 2 ≤ 1 / 2 - 2 * η) :
    levelMap φ (lowPlace (fun q => P (q.1, q.2 / 2)) (T.toFun W)) = lowPlace f (T.toFun W) := by
  obtain ⟨X, hX, -⟩ := exists_labelled_of_placed
    (m := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2 / 2)) (fun q hq => hTT.1 (Or.inl hq)) W
  have e := eTT X
  rw [hX] at e
  simp only [lowPlace, levelMap]
  rw [e, hτ _ _ hW, show 2 * ((T.toFun W).2.2 / 2) = (T.toFun W).2.2 by ring]

/-- Above the middle zone the level map carries a point of the upper factor, placed through the
stacking, to the point placed by the horizontal map of the juxtaposition. -/
theorem levelMap_highPlace_exact {T T' TT : RibbonTangle Lab} {P f τ φ : ℝ × ℝ → ℝ} {η : ℝ}
    (hTT : T'.IsStacking T TT)
    (eTT : ∀ X, φ (P ((TT.toFun X).1, (TT.toFun X).2.2), (TT.toFun X).2.2) =
      τ ((TT.toFun X).1, (TT.toFun X).2.2))
    (hτ : ∀ x h, 1 / 2 + 2 * η ≤ h → τ (x, h) = f (x, 2 * h - 1))
    (W : (Fin T.bands × I × I) ⊕ (Fin T.annuli × Circle × I))
    (hW : 1 / 2 + 2 * η ≤ (1 + (T.toFun W).2.2) / 2) :
    levelMap φ (highPlace (fun q => P (q.1, (1 + q.2) / 2)) (T.toFun W)) =
      highPlace f (T.toFun W) := by
  obtain ⟨X, hX, -⟩ := exists_labelled_of_placed
    (m := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, (1 + p.2.2) / 2)) (fun q hq => hTT.1 (Or.inr hq)) W
  have e := eTT X
  rw [hX] at e
  simp only [highPlace, levelMap]
  rw [e, hτ _ _ hW, show 2 * ((1 + (T.toFun W).2.2) / 2) - 1 = (T.toFun W).2.2 by ring]

/-- The annulus clause for an annulus of `R` that stays outside the middle zone: the level map of
the interchange law carries its forward paths, piece by piece, to forward paths of `L`. -/
theorem interchange_annulus_clause_outside {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' F₁ F₂ φ : ℝ × ℝ → ℝ} {η n : ℝ} (hη : 0 < η)
    (hABa : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hA'B'a : A'B'.IsAssembledFrom ((flagMap (fun p => (f₁' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A'.flagsOf c) ∪ (flagMap (fun p => (f₂' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B'.flagsOf c)))
    (hL : AB.IsStacking A'B' L) (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hRa : R.IsAssembledFrom ((flagMap (fun p => (F₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, AA'.flagsOf c) ∪ (flagMap (fun p => (F₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, BB'.flagsOf c)))
    (eA : ∀ x, φ (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) =
      seamBlend f₁ f₁' 0 η ((AA'.toFun x).1, (AA'.toFun x).2.2))
    (eB : ∀ y, φ (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) =
      seamBlend f₂ f₂' n η ((BB'.toFun y).1, (BB'.toFun y).2.2))
    (j : Fin R.annuli) (j' : Fin L.annuli) (ρ : Circle × I ≃ₜ Circle × I)
    (hρ : ∀ q, levelMap φ (R.toFun (.inr (j, q))) = L.toFun (.inr (j', ρ q)))
    (hout : ∀ q, (R.toFun (.inr (j, q))).2.2 < 1 / 2 - 2 * η ∨
      1 / 2 + 2 * η < (R.toFun (.inr (j, q))).2.2) :
    AnnulusClause ρ := by
  have hLG := isAssembledFrom_of_isStacking_juxt hABa hA'B'a hL
  have hRG := isAssembledFrom_of_isJuxt_stack hAA' hBB' hRa
  suffices hpf : PiecewiseForward ρ from hpf.annulus_clause
  intro θ s hθ hs
  set γ : I → (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I) :=
    fun v => .inr (j, Circle.exp (θ v), s v) with hγ
  have hq : (R.toFun ∘ γ, R.label (.inr j)) ∈ ⋃ c, R.flagsOf c :=
    mem_iUnion.2 ⟨.inr j, γ, ⟨θ, s, hθ, hs, rfl⟩, rfl⟩
  obtain ⟨m, u, hu, h0, h1, hp⟩ := hRG.2 _ hq
  refine ⟨m, u, hu, h0, h1, fun i => ?_⟩
  set pw := pieceParam (u i.castSucc) (u i.succ) with hpw
  have hRγ : ∀ v, R.toFun (.inr (j, Circle.exp (θ (pw v)), s (pw v))) = R.toFun (γ (pw v)) :=
    fun v => rfl
  rcases hp i with (h | h) | (h | h)
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, lowPlace (fun q => F₁ (q.1, q.2 / 2)) (A.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inl (Or.inl ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    refine forward_piece_of_flag (M := levelMap φ) hρ hγ' (fun v => ?_)
    have e'v : L.toFun (γ' v) = lowPlace f₁ (A.toFun (γ₀ v)) :=
      (congrFun (congrArg Prod.fst e') v).symm
    have hh := hout (Circle.exp (θ (pw v)), s (pw v))
    rw [hRγ, ← he v] at hh
    simp only [lowPlace] at hh
    have hA1 := (A.mem_Icc (γ₀ v)).2
    rw [e'v, hRγ, ← he v, levelMap_lowPlace_exact hAA' eA
      (fun x h hh' => seamBlend_of_le f₁ f₁' 0 hη hh' x) (γ₀ v)
      (by rcases hh with hh | hh <;> linarith)]
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, lowPlace (fun q => F₂ (q.1, q.2 / 2)) (B.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inl (Or.inr ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    refine forward_piece_of_flag (M := levelMap φ) hρ hγ' (fun v => ?_)
    have e'v : L.toFun (γ' v) = lowPlace f₂ (B.toFun (γ₀ v)) :=
      (congrFun (congrArg Prod.fst e') v).symm
    have hh := hout (Circle.exp (θ (pw v)), s (pw v))
    rw [hRγ, ← he v] at hh
    simp only [lowPlace] at hh
    have hB1 := (B.mem_Icc (γ₀ v)).2
    rw [e'v, hRγ, ← he v, levelMap_lowPlace_exact hBB' eB
      (fun x h hh' => seamBlend_of_le f₂ f₂' n hη hh' x) (γ₀ v)
      (by rcases hh with hh | hh <;> linarith)]
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, highPlace (fun q => F₁ (q.1, (1 + q.2) / 2)) (A'.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inr (Or.inl ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    refine forward_piece_of_flag (M := levelMap φ) hρ hγ' (fun v => ?_)
    have e'v : L.toFun (γ' v) = highPlace f₁' (A'.toFun (γ₀ v)) :=
      (congrFun (congrArg Prod.fst e') v).symm
    have hh := hout (Circle.exp (θ (pw v)), s (pw v))
    rw [hRγ, ← he v] at hh
    simp only [highPlace] at hh
    have hA0 := (A'.mem_Icc (γ₀ v)).1
    rw [e'v, hRγ, ← he v, levelMap_highPlace_exact hAA' eA
      (fun x h hh' => seamBlend_of_ge f₁ f₁' 0 hη hh' x) (γ₀ v)
      (by rcases hh with hh | hh <;> linarith)]
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, highPlace (fun q => F₂ (q.1, (1 + q.2) / 2)) (B'.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inr (Or.inr ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    refine forward_piece_of_flag (M := levelMap φ) hρ hγ' (fun v => ?_)
    have e'v : L.toFun (γ' v) = highPlace f₂' (B'.toFun (γ₀ v)) :=
      (congrFun (congrArg Prod.fst e') v).symm
    have hh := hout (Circle.exp (θ (pw v)), s (pw v))
    rw [hRγ, ← he v] at hh
    simp only [highPlace] at hh
    have hB0 := (B'.mem_Icc (γ₀ v)).1
    rw [e'v, hRγ, ← he v, levelMap_highPlace_exact hBB' eB
      (fun x h hh' => seamBlend_of_ge f₂ f₂' n hη hh' x) (γ₀ v)
      (by rcases hh with hh | hh <;> linarith)]

end TangleStacking
