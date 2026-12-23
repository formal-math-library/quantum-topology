import Canon.Models.FinalPoint.Tail

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  SimplicialCategory

noncomputable section

namespace SSet

open SSet

/-- The evaluation `ev_i : S^{Δ¹} ⟶ S` at the vertex `i` of `Δ¹`. -/
abbrev evAt (i : Fin 2) : (ihom Δ[1]).obj Spc.{u} ⟶ Spc.{u} :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app Spc.{u}

/-- The map `Δⁿ ⟶ S^{Δ¹}` of an `n`-simplex of `Map_S(x, y)`. -/
abbrev curryMap {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌) :
    Δ[n] ⟶ (ihom Δ[1]).obj Spc.{u} :=
  yonedaEquiv.symm a ≫ pullback.fst _ _

/-- The first legs of a pullback of `lift f₁ f₂` along `lift g₁ g₂` agree. -/
theorem pullback_lift_fst {E A B C D : SSet.{u}} (f₁ : A ⟶ B) (f₂ : A ⟶ C) (g₁ : D ⟶ B)
    (g₂ : D ⟶ C) (P : E ⟶ pullback (lift f₁ f₂) (lift g₁ g₂)) :
    P ≫ pullback.fst _ _ ≫ f₁ = P ≫ pullback.snd _ _ ≫ g₁ := by
  have h := (P ≫= pullback.condition) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact h

/-- The second legs of a pullback of `lift f₁ f₂` along `lift g₁ g₂` agree. -/
theorem pullback_lift_snd {E A B C D : SSet.{u}} (f₁ : A ⟶ B) (f₂ : A ⟶ C) (g₁ : D ⟶ B)
    (g₂ : D ⟶ C) (P : E ⟶ pullback (lift f₁ f₂) (lift g₁ g₂)) :
    P ≫ pullback.fst _ _ ≫ f₂ = P ≫ pullback.snd _ _ ≫ g₂ := by
  have h := (P ≫= pullback.condition) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact h

/-- The pullback square of `Map_S(x, y)`: the `0`-end of a simplex is `x`. -/
theorem curryMap_ev_zero {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌) :
    curryMap a ≫ evAt 0 = const x :=
  (Category.assoc _ _ _).trans (pullback_lift_fst _ _ _ _ (yonedaEquiv.symm a))

/-- The pullback square of `Map_S(x, y)`: the `1`-end of a simplex is `y`. -/
theorem curryMap_ev_one {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌) :
    curryMap a ≫ evAt 1 = const y :=
  (Category.assoc _ _ _).trans (pullback_lift_snd _ _ _ _ (yonedaEquiv.symm a))

/-- On a simplex `(s, e)` with `s` constant at `i`, the uncurried map is `ev_i` of the curried
one. -/
theorem uncurryVal_of_const {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌)
    {m : ℕ} (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (i : Fin 2) (hq : ∀ j, sVal q j = i) :
    uncurryVal a q = (evAt i).app _ ((curryMap a).app _ q.2) := by
  have h1 : q.1 = (const (stdSimplex.obj₀Equiv.symm i) : Δ[n] ⟶ Δ[1]).app _ q.2 :=
    DFunLike.ext (F := Δ[1] _⦋m⦌) _ _ fun j => hq j
  unfold uncurryVal
  rw [MonoidalClosed.uncurry_eq]
  change ((ihom.ev Δ[1]).app Spc.{u}).app _ ((Δ[1] ◁ curryMap a).app _ q) =
    ((ihom.ev Δ[1]).app Spc.{u}).app _ ((lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)).app _
      ((curryMap a).app _ q.2))
  congr 1
  exact Prod.ext h1 rfl

/-- On a simplex `(s, e)` with `s ≡ 0`, the uncurried map is `x`, degenerated. -/
theorem uncurryVal_of_zero {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌)
    {m : ℕ} (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (hq : ∀ j, sVal q j = 0) :
    uncurryVal a q = Spc.{u}.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x := by
  rw [uncurryVal_of_const a q 0 hq]
  exact congrArg (fun φ => φ.app _ q.2) (curryMap_ev_zero a)

/-- On a simplex `(s, e)` with `s ≡ 1`, the uncurried map is `y`, degenerated. -/
theorem uncurryVal_of_one {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌)
    {m : ℕ} (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) (hq : ∀ j, sVal q j = 1) :
    uncurryVal a q = Spc.{u}.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op y := by
  rw [uncurryVal_of_const a q 1 hq]
  exact congrArg (fun φ => φ.app _ q.2) (curryMap_ev_one a)

/-- `uncurryVal` is natural in the simplex of `Δ¹ ⊗ Δⁿ`. -/
theorem uncurryVal_map {x y : Spc.{u} _⦋0⦌} {n : ℕ} (a : (homSpace Spc.{u} x y) _⦋n⦌)
    {m m' : ℕ} (f : ⦋m'⦌ ⟶ ⦋m⦌) (q : (Δ[1] ⊗ Δ[n] : SSet.{u + 1}) _⦋m⦌) :
    uncurryVal a ((Δ[1] ⊗ Δ[n] : SSet.{u + 1}).map f.op q) = Spc.{u}.map f.op (uncurryVal a q) :=
  congrArg (fun φ => φ q) ((MonoidalClosed.uncurry (curryMap a)).naturality f.op)

/-- P1 PROVED: a simplex of `Map_S(x, y)` is determined by its uncurried map. -/
theorem homSpaceSimplexExt : HomSpaceSimplexExt.{u} := by
  intro x y n a b h
  apply yonedaEquiv.symm.injective
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply MonoidalClosed.uncurry_injective
  ext ⟨k⟩ q
  induction k using SimplexCategory.rec with
  | _ m => exact h m q

/-- P2 PROVED, the `1`-end. -/
theorem homSpaceTailObj : HomSpaceTailObj.{u} := by
  intro x y n a m q j hj
  have e := uncurryVal_map a (SimplexCategory.const ⦋0⦌ ⦋m⦌ j) q
  rw [uncurryVal_of_one a _ fun i => by
    have : i = 0 := Fin.fin_one_eq_zero i
    subst this
    exact hj] at e
  exact (congrArg (fun A => A.obj ⟨⟨0⟩⟩) e).symm

/-- P2 PROVED, the `0`-end. -/
theorem homSpaceHeadFace : HomSpaceHeadFace.{u} := by
  intro x y n a m q k' h hs
  rw [← uncurryVal_map, uncurryVal_of_zero a _ fun j => hs (Fin.castLE (Nat.succ_le_succ h) j)
    (show j.val ≤ k' from Nat.lt_succ_iff.mp j.isLt)]
  rfl

/-- H3 PROVED: `Map_S(w, Δ⁰)` has at most one simplex in each degree. -/
theorem homSpacePointSubsingleton : HomSpacePointSubsingleton.{u} :=
  homSpacePointSubsingleton_of tailExt homSpaceSimplexExt homSpaceTailObj homSpaceHeadFace

end SSet
