import Canon.Lemmas.Quasicategory.ChainColimit
import Canon.Lemmas.Quasicategory.OverUnder

/-!
# Comma objects over the finite chains `Δ[n]`

For maps `p : E ⟶ Δ[n]` and `q : F ⟶ Δ[n]`, the vertices of the comma object `SSet.comma p q` are
the pairs of a vertex `e` of `E` and a vertex `g` of `F` with `p e ≤ q g`.  For a map
`f : D' ⟶ Δ[n]` and a vertex `d`, the tautological cocone on the diagram `(x, f x → d) ↦ f x` is
a colimit cocone exactly when `d` is the supremum of the vertices `f x ≤ d`.

## Main results

* `SSet.ChainComma.comma_le`, `SSet.ChainComma.exists_comma_vertex`: the vertices of a comma
  object over `Δ[n]`.
* `SSet.ChainComma.exists_cocone_comma_iff`: density at a vertex `d` as a supremum.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

namespace ChainComma

open InitialVertex ChainColimit

section Vertices

variable {n : ℕ} {E F : SSet.{u}} (p : E ⟶ Δ[n]) (q : F ⟶ Δ[n])

/-- The arrow of a vertex of a comma object starts at the image of its first component. -/
lemma ev_toArrow_zero (k : (comma p q) _⦋0⦌) :
    ((ihom.ev Δ[1]).app Δ[n]).app _ (V 0, (comma.toArrow p q).app _ k) =
      p.app _ ((comma.toProd p q).app _ k).1 := by
  have h := pullback.condition (f := lift ((Δ[n] : SSet.{u}).evVertex 0)
    ((Δ[n] : SSet.{u}).evVertex 1)) (g := (p ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero) ⊗ₘ
      (q ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero)) =≫ fst _ _
  simp only [Category.assoc, lift_fst, tensorHom_fst] at h
  exact (ev_evVertex Δ[n] 0 (stdSimplex.obj₀Equiv.symm 0) _).symm.trans
    ((congrArg (fun χ ↦ ((ihom.ev Δ[0]).app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, χ.app (op ⦋0⦌) k)) h).trans (ev_toEHom Δ[n] _ _))

/-- The arrow of a vertex of a comma object ends at the image of its second component. -/
lemma ev_toArrow_one (k : (comma p q) _⦋0⦌) :
    ((ihom.ev Δ[1]).app Δ[n]).app _ (V 1, (comma.toArrow p q).app _ k) =
      q.app _ ((comma.toProd p q).app _ k).2 := by
  have h := pullback.condition (f := lift ((Δ[n] : SSet.{u}).evVertex 0)
    ((Δ[n] : SSet.{u}).evVertex 1)) (g := (p ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero) ⊗ₘ
      (q ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero)) =≫ snd _ _
  simp only [Category.assoc, lift_snd, tensorHom_snd] at h
  exact (ev_evVertex Δ[n] 1 (stdSimplex.obj₀Equiv.symm 0) _).symm.trans
    ((congrArg (fun χ ↦ ((ihom.ev Δ[0]).app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0, χ.app (op ⦋0⦌) k)) h).trans (ev_toEHom Δ[n] _ _))

/-- The two components of a vertex of a comma object over `Δ[n]` have images in order. -/
theorem comma_le (k : (comma p q) _⦋0⦌) :
    stdSimplex.obj₀Equiv (p.app _ ((comma.toProd p q).app _ k).1) ≤
      stdSimplex.obj₀Equiv (q.app _ ((comma.toProd p q).app _ k).2) := by
  have h := arrow_le ((comma.toArrow p q).app _ k)
  rwa [ev_toArrow_zero, ev_toArrow_one] at h

/-- Two vertices with images in order are the components of a vertex of the comma object. -/
theorem exists_comma_vertex (e : E _⦋0⦌) (g : F _⦋0⦌)
    (h : stdSimplex.obj₀Equiv (p.app _ e) ≤ stdSimplex.obj₀Equiv (q.app _ g)) :
    ∃ k : (comma p q) _⦋0⦌, (comma.toProd p q).app _ k = (e, g) := by
  let a : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj Δ[n] :=
    curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm (stdSimplex.edge n _ _ h))
  have ha : ∀ (i : Fin 2) (t : (Δ[0] : SSet.{u}) _⦋0⦌),
      ((ihom.ev Δ[1]).app Δ[n]).app _ (V i, a.app _ t) =
        (yonedaEquiv.symm (stdSimplex.edge n _ _ h)).app _ (V i) := fun i t ↦
    ev_curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm (stdSimplex.edge n _ _ h)) (V i) t
  have e0 : (yonedaEquiv.symm (stdSimplex.edge n _ _ h)).app _ (V 0) = p.app _ e := by
    refine stdSimplex.obj₀Equiv.injective ?_
    rfl
  have e1 : (yonedaEquiv.symm (stdSimplex.edge n _ _ h)).app _ (V 1) = q.app _ g := by
    refine stdSimplex.obj₀Equiv.injective ?_
    rfl
  have cond : a ≫ lift ((Δ[n] : SSet.{u}).evVertex 0) ((Δ[n] : SSet.{u}).evVertex 1) =
      lift (const e) (const g) ≫ ((p ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero) ⊗ₘ
        (q ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, lift_fst_assoc]
      refine OverUnder.hom_ext_ihom (𝟙 (Δ[n] : SSet.{u})) fun x t ↦ ?_
      refine (ev_evVertex Δ[n] 0 x (a.app _ t)).trans (((ha 0 t).trans e0).trans ?_)
      exact ((ev_toEHom Δ[n] x _).trans
        (congrArg (fun z ↦ p.app (op ⦋0⦌) z) (const_app_zero e t))).symm
    · simp only [Category.assoc, tensorHom_snd, lift_snd_assoc]
      refine OverUnder.hom_ext_ihom (𝟙 (Δ[n] : SSet.{u})) fun x t ↦ ?_
      refine (ev_evVertex Δ[n] 1 x (a.app _ t)).trans (((ha 1 t).trans e1).trans ?_)
      exact ((ev_toEHom Δ[n] x _).trans
        (congrArg (fun z ↦ q.app (op ⦋0⦌) z) (const_app_zero g t))).symm
  refine ⟨(pullback.lift a (lift (const e) (const g)) cond).app _ (stdSimplex.obj₀Equiv.symm 0),
    ?_⟩
  have hs : pullback.lift a (lift (const e) (const g)) cond ≫ comma.toProd p q =
      lift (const e) (const g) := pullback.lift_snd _ _ _
  have hv : (lift (const e) (const g) : (Δ[0] : SSet.{u}) ⟶ E ⊗ F).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = ((e, g) : E _⦋0⦌ × F _⦋0⦌) :=
    Prod.ext (const_app_zero e (stdSimplex.obj₀Equiv.symm 0))
      (const_app_zero g (stdSimplex.obj₀Equiv.symm 0))
  exact (congrArg (fun χ ↦ χ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hs).trans hv

end Vertices

section Density

variable {n : ℕ} {D' : SSet.{u}} (f : D' ⟶ Δ[n]) (d : (Δ[n] : SSet.{u}) _⦋0⦌)

/-- The vertices of the diagram `(x, f x → d) ↦ f x` are the vertices `f x ≤ d`. -/
theorem range_comma_diagram :
    (Set.range fun k : (comma f (yonedaEquiv.symm d)) _⦋0⦌ ↦ stdSimplex.obj₀Equiv
      (((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f).app _ k)) =
      {y | y ≤ stdSimplex.obj₀Equiv d ∧ ∃ x : D' _⦋0⦌, stdSimplex.obj₀Equiv (f.app _ x) = y} := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨?_, _, rfl⟩
    have h := comma_le f (yonedaEquiv.symm d) k
    rwa [InitialVertex.yonedaEquiv_symm_app] at h
  · rintro ⟨hy, x, rfl⟩
    obtain ⟨k, hk⟩ := exists_comma_vertex f (yonedaEquiv.symm d) x (stdSimplex.obj₀Equiv.symm 0)
      (by rwa [InitialVertex.yonedaEquiv_symm_app])
    exact ⟨k, congrArg (fun z ↦ stdSimplex.obj₀Equiv (f.app (op ⦋0⦌) z.1)) hk⟩

/-- A cocone with apex `d` on the diagram `(x, f x → d) ↦ f x` has the tautological legs. -/
theorem coconeLegs_eq_of_coconeApex_eq
    (c : (coconeSpace ((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f)) _⦋0⦌)
    (hc : coconeApex c = d) :
    coconeLegs c =
      yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow f (yonedaEquiv.symm d))) := by
  refine vertex_ext_ihom_ihom fun a k ↦ ?_
  have hr : ((ihom.ev Δ[1]).app (Δ[n] : SSet.{u})).app _ (a,
      ((ihom.ev (comma f (yonedaEquiv.symm d))).app ((ihom Δ[1]).obj (Δ[n] : SSet.{u}))).app _
        (k, yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow f (yonedaEquiv.symm d))))) =
        ((ihom.ev Δ[1]).app (Δ[n] : SSet.{u})).app _
          (a, (comma.toArrow f (yonedaEquiv.symm d)).app _ k) :=
    congrArg (fun z ↦ ((ihom.ev Δ[1]).app (Δ[n] : SSet.{u})).app (op ⦋0⦌) (a, z))
      (ev_diagramVertex (comma.toArrow f (yonedaEquiv.symm d)) k)
  refine Eq.trans ?_ hr.symm
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases i
  · exact (ev₂_legs_zero _ c k).trans (ev_toArrow_zero f (yonedaEquiv.symm d) k).symm
  · exact ((ev₂_legs_one _ c k).trans hc).trans
      ((ev_toArrow_one f (yonedaEquiv.symm d) k).trans
        (InitialVertex.yonedaEquiv_symm_app d _)).symm

/-- The diagram `(x, f x → d) ↦ f x` has a cocone with apex `d` and the tautological legs. -/
theorem exists_cocone_comma :
    ∃ c : (coconeSpace ((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f)) _⦋0⦌,
      coconeApex c = d ∧ coconeLegs c =
        yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow f (yonedaEquiv.symm d))) := by
  obtain ⟨c, hc⟩ := (exists_coconeApex_eq_iff
    ((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f) d).2 fun k ↦ by
      have h := comma_le f (yonedaEquiv.symm d) k
      rwa [InitialVertex.yonedaEquiv_symm_app] at h
  exact ⟨c, hc, coconeLegs_eq_of_coconeApex_eq f d c hc⟩

/-- The tautological cocone with apex `d` on the diagram `(x, f x → d) ↦ f x` is a colimit cocone
exactly when `d` is the least upper bound of the vertices `f x ≤ d`. -/
theorem exists_cocone_comma_iff :
    (∃ c : (coconeSpace ((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f)) _⦋0⦌,
      coconeApex c = d ∧ coconeLegs c =
        yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow f (yonedaEquiv.symm d))) ∧
          IsColimitCocone c) ↔
      IsLUB {y | y ≤ stdSimplex.obj₀Equiv d ∧
        ∃ x : D' _⦋0⦌, stdSimplex.obj₀Equiv (f.app _ x) = y} (stdSimplex.obj₀Equiv d) := by
  rw [← range_comma_diagram]
  constructor
  · rintro ⟨c, h1, -, h3⟩
    have h := (isColimitCocone_iff_isLUB _ c).1 h3
    rwa [h1] at h
  · intro h
    obtain ⟨c, h1, h2⟩ := exists_cocone_comma f d
    exact ⟨c, h1, h2, (isColimitCocone_iff_isLUB _ c).2 (by rw [h1]; exact h)⟩

end Density

end ChainComma

end SSet
