import Canon.Lemmas.Quasicategory.InitialVertex
import Canon.Lemmas.SSet.ConeSpaceInitial
import Canon.Lemmas.SSet.MappingSpaceVertex
import Mathlib.Data.Fintype.Order

/-!
# Colimits in the finite chains `Δ[n]`

The standard simplex `Δ[n]` is the nerve of the chain `0 < 1 < ⋯ < n`.  A cocone on a diagram
`q : K ⟶ Δ[n]` is determined by its apex, a vertex above all the vertices of the diagram, and it
is a colimit cocone exactly when its apex is their supremum.  So every diagram in `Δ[n]` has a
colimit, and a map `F : Δ[n] ⟶ Δ[m]` carries a colimit cocone to a colimit cocone exactly when it
carries that supremum to the supremum of the image.

## Main results

* `SSet.ChainColimit.exists_coconeApex_eq_iff`: the apexes of the cocones on `q`.
* `SSet.ChainColimit.isColimitCocone_iff_isLUB`: colimit cocones are the least upper bounds.
* `SSet.ChainColimit.exists_isColimitCocone`: every diagram in `Δ[n]` has a colimit.
* `SSet.ChainColimit.mapsToColimit_iff_isLUB`: when a map of chains carries a cocone to a colimit
  cocone.
* `SSet.ChainColimit.le_of_isColimitCocone_of_isInitial`: a colimit of a diagram of initial shape
  in the nerve of a preorder is a least element.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

namespace ChainColimit

open InitialVertex

section Maps

variable {n : ℕ}

/-- The vertex `i` of `Δ[n]`. -/
abbrev W (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The map `Δ[1] × Δ[n] ⟶ Δ[n]` that is constant at the least vertex on `{0} × Δ[n]` and the
identity on `{1} × Δ[n]`. -/
def gate (n : ℕ) : (Δ[1] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ if (stdSimplex.objEquiv x.1).toOrderHom i = 0 then 0
      else (stdSimplex.objEquiv x.2).toOrderHom i, fun i j hij ↦ by
        by_cases hj : (stdSimplex.objEquiv x.1).toOrderHom j = 0
        · have hi : (stdSimplex.objEquiv x.1).toOrderHom i = 0 :=
            le_antisymm (hj ▸ (stdSimplex.objEquiv x.1).toOrderHom.monotone hij) (Fin.zero_le _)
          simp only [hi, hj, if_true, le_refl]
        · simp only [hj, if_false]
          split_ifs
          · exact Fin.zero_le _
          · exact (stdSimplex.objEquiv x.2).toOrderHom.monotone hij⟩)
  naturality _ _ _ := rfl

lemma gate_zero (x : (Δ[n] : SSet.{u}) _⦋0⦌) : (gate n).app _ (V 0, x) = W 0 := by
  ext i
  fin_cases i
  rfl

lemma gate_one (x : (Δ[n] : SSet.{u}) _⦋0⦌) : (gate n).app _ (V 1, x) = x := by
  ext i
  fin_cases i
  rfl

/-- The map `Δ[n] × Δ[n] ⟶ Δ[n]` taking two vertices to the greater. -/
def supMap (n : ℕ) : (Δ[n] ⊗ Δ[n] : SSet.{u}) ⟶ Δ[n] where
  app _ := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ max ((stdSimplex.objEquiv x.1).toOrderHom i) ((stdSimplex.objEquiv x.2).toOrderHom i),
      fun _ _ hij ↦ max_le_max ((stdSimplex.objEquiv x.1).toOrderHom.monotone hij)
        ((stdSimplex.objEquiv x.2).toOrderHom.monotone hij)⟩)
  naturality _ _ _ := rfl

lemma obj₀Equiv_supMap (x y : (Δ[n] : SSet.{u}) _⦋0⦌) :
    stdSimplex.obj₀Equiv ((supMap n).app _ (x, y)) =
      max (stdSimplex.obj₀Equiv x) (stdSimplex.obj₀Equiv y) :=
  rfl

lemma supMap_eq_right {x y : (Δ[n] : SSet.{u}) _⦋0⦌}
    (h : stdSimplex.obj₀Equiv x ≤ stdSimplex.obj₀Equiv y) : (supMap n).app _ (x, y) = y :=
  stdSimplex.obj₀Equiv.injective ((obj₀Equiv_supMap x y).trans (max_eq_right h))

lemma supMap_eq_left {x y : (Δ[n] : SSet.{u}) _⦋0⦌}
    (h : stdSimplex.obj₀Equiv y ≤ stdSimplex.obj₀Equiv x) : (supMap n).app _ (x, y) = x :=
  stdSimplex.obj₀Equiv.injective ((obj₀Equiv_supMap x y).trans (max_eq_left h))

lemma obj₀Equiv_W_zero : stdSimplex.obj₀Equiv (W 0 : (Δ[n] : SSet.{u}) _⦋0⦌) = 0 :=
  Equiv.apply_symm_apply _ _

end Maps

section Legs

variable {K X : SSet.{u}}

/-- The legs of a cocone start at the vertices of the diagram. -/
lemma ev₂_legs_zero (q : K ⟶ X) (w : (coconeSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    ev₂ (pullback.fst _ _ : coconeSpace q ⟶ (ihom K).obj ((ihom Δ[1]).obj X)) (V 0) k w =
      q.app _ k := by
  have h := pullback.condition (f := lift ((ihom K).map (X.evVertex 0))
    ((ihom K).map (X.evVertex 1))) (g := lift (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)))
      (curry (snd K X ≫ X.toEHomStdSimplexZero))) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact (ev₂_comp_evVertex X (pullback.fst _ _ : coconeSpace q ⟶ _) 0 (stdSimplex.obj₀Equiv.symm 0)
    k w).symm.trans ((congrArg (fun χ ↦ ev₂ χ (stdSimplex.obj₀Equiv.symm 0) k w) h).trans
      (ev₂_const_diagramVertex q _ k _))

/-- The legs of a cocone end at its apex. -/
lemma ev₂_legs_one (q : K ⟶ X) (w : (coconeSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    ev₂ (pullback.fst _ _ : coconeSpace q ⟶ (ihom K).obj ((ihom Δ[1]).obj X)) (V 1) k w =
      coconeApex w := by
  have h := pullback.condition (f := lift ((ihom K).map (X.evVertex 0))
    ((ihom K).map (X.evVertex 1))) (g := lift (const (diagramVertex (q ≫ X.toEHomStdSimplexZero)))
      (curry (snd K X ≫ X.toEHomStdSimplexZero))) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact (ev₂_comp_evVertex X (pullback.fst _ _ : coconeSpace q ⟶ _) 1 (stdSimplex.obj₀Equiv.symm 0)
    k w).symm.trans ((congrArg (fun χ ↦ ev₂ χ (stdSimplex.obj₀Equiv.symm 0) k w) h).trans
      (ev₂_curry_snd_toEHom K X _ k _))

end Legs

section Cocones

variable {n : ℕ} {K : SSet.{u}}

/-- The two ends of an arrow of `Δ[n]` are in order. -/
lemma arrow_le (g : ((ihom Δ[1]).obj (Δ[n] : SSet.{u})) _⦋0⦌) :
    stdSimplex.obj₀Equiv (((ihom.ev Δ[1]).app Δ[n]).app _ (V 0, g)) ≤
      stdSimplex.obj₀Equiv (((ihom.ev Δ[1]).app Δ[n]).app _ (V 1, g)) := by
  let k : (Δ[1] : SSet.{u}) ⟶ Δ[n] := lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry (yonedaEquiv.symm g)
  have hk : ∀ i : Fin 2, k.app _ (V i) = ((ihom.ev Δ[1]).app Δ[n]).app _ (V i, g) := fun i ↦ by
    have h2 : (uncurry (yonedaEquiv.symm g)).app (op ⦋0⦌)
        ((V i, (stdSimplex.isTerminalObj₀.from Δ[1]).app _ (V i)) :
          (Δ[1] : SSet.{u}) _⦋0⦌ × (Δ[0] : SSet.{u}) _⦋0⦌) =
          ((ihom.ev Δ[1]).app Δ[n]).app _ (V i, (yonedaEquiv.symm g).app _
            ((stdSimplex.isTerminalObj₀.from Δ[1]).app _ (V i))) := by
      rw [uncurry_eq]
      rfl
    exact h2.trans (congrArg (fun t ↦ ((ihom.ev Δ[1]).app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
      (V i, t)) (InitialVertex.yonedaEquiv_symm_app g _))
  have h := stdSimplex.obj₀Equiv_app_le k
  rwa [hk 0, hk 1] at h

/-- The apex of a cocone in `Δ[n]` lies above every vertex of the diagram. -/
lemma le_coconeApex (q : K ⟶ Δ[n]) (w : (coconeSpace q) _⦋0⦌) (k : K _⦋0⦌) :
    stdSimplex.obj₀Equiv (q.app _ k) ≤ stdSimplex.obj₀Equiv (coconeApex w) := by
  have h : stdSimplex.obj₀Equiv (ev₂ (pullback.fst _ _ : coconeSpace q ⟶
      (ihom K).obj ((ihom Δ[1]).obj (Δ[n] : SSet.{u}))) (V 0) k w) ≤
        stdSimplex.obj₀Equiv (ev₂ (pullback.fst _ _ : coconeSpace q ⟶
          (ihom K).obj ((ihom Δ[1]).obj (Δ[n] : SSet.{u}))) (V 1) k w) := arrow_le _
  rwa [ev₂_legs_zero, ev₂_legs_one] at h

/-- The apex map of the cocones on a diagram in `Δ[n]` is a monomorphism. -/
lemma mono_snd (q : K ⟶ Δ[n]) : Mono (pullback.snd _ _ : coconeSpace q ⟶ Δ[n]) := by
  have := mono_lift_evVertex (𝟙 (Δ[n] : SSet.{u})) K
  infer_instance

/-- A cocone on a diagram in `Δ[n]` is determined by its apex. -/
lemma coconeApex_injective (q : K ⟶ Δ[n]) :
    Function.Injective (coconeApex : (coconeSpace q) _⦋0⦌ → (Δ[n] : SSet.{u}) _⦋0⦌) := by
  have := mono_snd q
  exact app_injective_of_mono (pullback.snd _ _ : coconeSpace q ⟶ Δ[n])

section Lift

variable {Y : SSet.{u}} (q : K ⟶ Δ[n]) (a : Y ⟶ Δ[n])

/-- The family of arrows from the vertices of the diagram `q` to the vertices `a y`, or to
the greater of the two. -/
noncomputable def legsOf : Y ⟶ (ihom K).obj ((ihom Δ[1]).obj (Δ[n] : SSet.{u})) :=
  curry (curry (lift (snd _ _ ≫ fst _ _ ≫ q)
    (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ a) ≫ gate n) ≫ supMap n))

lemma ev₂_legsOf (t : (Δ[1] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌) (y : Y _⦋0⦌) :
    ev₂ (legsOf q a) t k y =
      (supMap n).app _ (q.app _ k, (gate n).app _ (t, a.app _ y)) :=
  (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (Δ[n] : SSet.{u})).app (op ⦋0⦌) (t, z))
    (ev_curry (curry (lift (snd _ _ ≫ fst _ _ ≫ q)
      (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ a) ≫ gate n) ≫ supMap n)) k y)).trans
    ((ev_curry (lift (snd _ _ ≫ fst _ _ ≫ q)
      (lift (fst _ _) (snd _ _ ≫ snd _ _ ≫ a) ≫ gate n) ≫ supMap n) t (k, y)).trans rfl)

variable (ha : ∀ (y : Y _⦋0⦌) (k : K _⦋0⦌),
  stdSimplex.obj₀Equiv (q.app _ k) ≤ stdSimplex.obj₀Equiv (a.app _ y))

include ha in
lemma legsOf_condition :
    legsOf q a ≫ lift ((ihom K).map ((Δ[n] : SSet.{u}).evVertex 0))
        ((ihom K).map ((Δ[n] : SSet.{u}).evVertex 1)) =
      a ≫ lift (const (diagramVertex (q ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero)))
        (curry (snd K Δ[n] ≫ (Δ[n] : SSet.{u}).toEHomStdSimplexZero)) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
    refine hom_ext_ihom_ihom (𝟙 (Δ[n] : SSet.{u})) fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ (legsOf q a) 0 p k y).trans ((ev₂_legsOf q a _ k y).trans ?_)
    rw [gate_zero, supMap_eq_left (by rw [obj₀Equiv_W_zero]; exact Fin.zero_le _)]
    exact (ev₂_const_diagramVertex q p k (a.app _ y)).symm
  · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
    refine hom_ext_ihom_ihom (𝟙 (Δ[n] : SSet.{u})) fun p k y ↦ ?_
    refine (ev₂_comp_evVertex _ (legsOf q a) 1 p k y).trans ((ev₂_legsOf q a _ k y).trans ?_)
    rw [gate_one, supMap_eq_right (ha y k)]
    exact (ev₂_curry_snd_toEHom K _ p k (a.app _ y)).symm

/-- The family of cocones on `q` with apexes the vertices `a y`, all above the diagram. -/
noncomputable def coconeLift : Y ⟶ coconeSpace q :=
  pullback.lift (legsOf q a) a (legsOf_condition q a ha)

lemma coconeLift_snd : coconeLift q a ha ≫ pullback.snd _ _ = a :=
  pullback.lift_snd _ _ _

lemma coconeApex_coconeLift (y : Y _⦋0⦌) :
    coconeApex ((coconeLift q a ha).app _ y) = a.app _ y :=
  congrArg (fun e ↦ e.app (op ⦋0⦌) y) (coconeLift_snd q a ha)

end Lift

/-- The apexes of the cocones on a diagram in `Δ[n]` are the vertices above all vertices of the
diagram. -/
theorem exists_coconeApex_eq_iff (q : K ⟶ Δ[n]) (x : (Δ[n] : SSet.{u}) _⦋0⦌) :
    (∃ w : (coconeSpace q) _⦋0⦌, coconeApex w = x) ↔
      ∀ k : K _⦋0⦌, stdSimplex.obj₀Equiv (q.app _ k) ≤ stdSimplex.obj₀Equiv x := by
  constructor
  · rintro ⟨w, rfl⟩ k
    exact le_coconeApex q w k
  · intro h
    have ha : ∀ (y : (Δ[0] : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌), stdSimplex.obj₀Equiv (q.app _ k) ≤
        stdSimplex.obj₀Equiv ((const x : (Δ[0] : SSet.{u}) ⟶ Δ[n]).app _ y) := fun y k ↦ by
      rw [const_app_zero]
      exact h k
    exact ⟨(coconeLift q (const x) ha).app _ (stdSimplex.obj₀Equiv.symm 0),
      (coconeApex_coconeLift q (const x) ha _).trans (const_app_zero _ _)⟩

/-- The two ends of an edge of `Δ[n]` are in order. -/
lemma edge_le {x y : (Δ[n] : SSet.{u}) _⦋0⦌} (e : Edge x y) :
    stdSimplex.obj₀Equiv x ≤ stdSimplex.obj₀Equiv y := by
  have h := stdSimplex.obj₀Equiv_app_le (yonedaEquiv.symm e.edge)
  rwa [Edge.yonedaEquiv_symm_app_zero, Edge.yonedaEquiv_symm_app_one] at h

/-- A colimit cocone in `Δ[n]` has the least apex. -/
lemma coconeApex_le_of_isColimitCocone {q : K ⟶ Δ[n]} {c : (coconeSpace q) _⦋0⦌}
    (hc : IsColimitCocone c) (w : (coconeSpace q) _⦋0⦌) :
    stdSimplex.obj₀Equiv (coconeApex c) ≤ stdSimplex.obj₀Equiv (coconeApex w) := by
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hc w)
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ v
  exact edge_le (e.map (pullback.snd _ _ : coconeSpace q ⟶ Δ[n]))

/-- A cocone in `Δ[n]` with the least apex is a colimit cocone: the cocones contract onto it. -/
lemma isColimitCocone_of_coconeApex_le {q : K ⟶ Δ[n]} {c : (coconeSpace q) _⦋0⦌}
    (h : ∀ w : (coconeSpace q) _⦋0⦌,
      stdSimplex.obj₀Equiv (coconeApex c) ≤ stdSimplex.obj₀Equiv (coconeApex w)) :
    IsColimitCocone c := by
  have := mono_snd q
  let a : Δ[1] ⊗ coconeSpace q ⟶ Δ[n] :=
    lift (lift (fst _ _) (snd _ _ ≫ pullback.snd _ _) ≫ gate n) (const (coconeApex c)) ≫ supMap n
  have e : ∀ (t : (Δ[1] : SSet.{u}) _⦋0⦌) (w : (coconeSpace q) _⦋0⦌),
      a.app _ (t, w) = (supMap n).app _ ((gate n).app _ (t, coconeApex w), coconeApex c) :=
    fun t w ↦ congrArg (fun z ↦ (supMap n).app (op ⦋0⦌) ((gate n).app _ (t, coconeApex w), z))
      (const_app_zero (X := Δ[1] ⊗ coconeSpace q) (coconeApex c) (t, w))
  have a0 : ∀ w : (coconeSpace q) _⦋0⦌, a.app _ (V 0, w) = coconeApex c := fun w ↦ by
    rw [e, gate_zero, supMap_eq_right (by rw [obj₀Equiv_W_zero]; exact Fin.zero_le _)]
  have a1 : ∀ w : (coconeSpace q) _⦋0⦌, a.app _ (V 1, w) = coconeApex w := fun w ↦ by
    rw [e, gate_one, supMap_eq_left (h w)]
  have ha : ∀ (y : (Δ[1] ⊗ coconeSpace q : SSet.{u}) _⦋0⦌) (k : K _⦋0⦌),
      stdSimplex.obj₀Equiv (q.app _ k) ≤ stdSimplex.obj₀Equiv (a.app _ y) := by
    rintro ⟨t, w⟩ k
    rw [e, obj₀Equiv_supMap]
    exact (le_coconeApex q c k).trans (le_max_right _ _)
  refine isHomInitial_of_contraction (H := coconeLift q a ha)
    (pullback.snd _ _ : coconeSpace q ⟶ Δ[n]) (fun w ↦ ?_) (fun w ↦ ?_)
  · exact coconeApex_injective q ((coconeApex_coconeLift q a ha _).trans (a0 w))
  · exact coconeApex_injective q ((coconeApex_coconeLift q a ha _).trans (a1 w))

/-- In the chain `Δ[n]`, a cocone is a colimit cocone exactly when its apex is the least upper
bound of the vertices of the diagram. -/
theorem isColimitCocone_iff_isLUB (q : K ⟶ Δ[n]) (c : (coconeSpace q) _⦋0⦌) :
    IsColimitCocone c ↔
      IsLUB (Set.range fun k : K _⦋0⦌ ↦ stdSimplex.obj₀Equiv (q.app _ k))
        (stdSimplex.obj₀Equiv (coconeApex c)) := by
  constructor
  · intro hc
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact le_coconeApex q c k
    · obtain ⟨w, hw⟩ := (exists_coconeApex_eq_iff q (W b)).2 fun k ↦ by
        rw [Equiv.apply_symm_apply]
        exact hb ⟨k, rfl⟩
      have hcw := coconeApex_le_of_isColimitCocone hc w
      rwa [hw, Equiv.apply_symm_apply] at hcw
  · intro h
    refine isColimitCocone_of_coconeApex_le fun w ↦ h.2 ?_
    rintro _ ⟨k, rfl⟩
    exact le_coconeApex q w k

/-- Every diagram in the chain `Δ[n]` has a colimit. -/
theorem exists_isColimitCocone (q : K ⟶ Δ[n]) :
    ∃ c : (coconeSpace q) _⦋0⦌, IsColimitCocone c := by
  have hS := isLUB_sSup (Set.range fun k : K _⦋0⦌ ↦ stdSimplex.obj₀Equiv (q.app _ k))
  obtain ⟨c, hc⟩ := (exists_coconeApex_eq_iff q
    (W (sSup (Set.range fun k : K _⦋0⦌ ↦ stdSimplex.obj₀Equiv (q.app _ k))))).2 fun k ↦ by
      rw [Equiv.apply_symm_apply]
      exact hS.1 ⟨k, rfl⟩
  refine ⟨c, (isColimitCocone_iff_isLUB q c).2 ?_⟩
  rw [hc, Equiv.apply_symm_apply]
  exact hS

end Cocones

section Preserve

variable {n m : ℕ} {K : SSet.{u}}

/-- A map of chains is monotone on vertices. -/
lemma monotone_app (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) {x y : (Δ[n] : SSet.{u}) _⦋0⦌}
    (h : stdSimplex.obj₀Equiv x ≤ stdSimplex.obj₀Equiv y) :
    stdSimplex.obj₀Equiv (F.app _ x) ≤ stdSimplex.obj₀Equiv (F.app _ y) := by
  have e0 : (yonedaEquiv.symm (stdSimplex.edge n _ _ h)).app _ (V 0) = x := by
    refine stdSimplex.obj₀Equiv.injective ?_
    rfl
  have e1 : (yonedaEquiv.symm (stdSimplex.edge n _ _ h)).app _ (V 1) = y := by
    refine stdSimplex.obj₀Equiv.injective ?_
    rfl
  have hF := stdSimplex.obj₀Equiv_app_le (yonedaEquiv.symm (stdSimplex.edge n _ _ h) ≫ F)
  have c0 : (yonedaEquiv.symm (stdSimplex.edge n _ _ h) ≫ F).app _ (V 0) = F.app _ x :=
    congrArg (fun z ↦ F.app (op ⦋0⦌) z) e0
  have c1 : (yonedaEquiv.symm (stdSimplex.edge n _ _ h) ≫ F).app _ (V 1) = F.app _ y :=
    congrArg (fun z ↦ F.app (op ⦋0⦌) z) e1
  rwa [c0, c1] at hF

/-- Two vertices of `((Δ[m])^A)^K` with the same values are equal. -/
lemma vertex_ext_ihom_ihom {A : SSet.{u}}
    {v v' : ((ihom K).obj ((ihom A).obj (Δ[m] : SSet.{u}))) _⦋0⦌}
    (h : ∀ (a : A _⦋0⦌) (k : K _⦋0⦌),
      ((ihom.ev A).app Δ[m]).app _ (a, ((ihom.ev K).app _).app _ (k, v)) =
        ((ihom.ev A).app Δ[m]).app _ (a, ((ihom.ev K).app _).app _ (k, v'))) : v = v' := by
  refine yonedaEquiv.symm.injective (hom_ext_ihom_ihom (𝟙 (Δ[m] : SSet.{u})) fun a k t ↦ ?_)
  rw [InitialVertex.yonedaEquiv_symm_app, InitialVertex.yonedaEquiv_symm_app]
  exact h a k

/-- A map of chains carries a cocone to a colimit cocone exactly when the image of its apex is
the least upper bound of the image of the diagram. -/
theorem mapsToColimit_iff_isLUB (F : (Δ[n] : SSet.{u}) ⟶ Δ[m]) (q : K ⟶ Δ[n])
    (c : (coconeSpace q) _⦋0⦌) :
    MapsToColimit F c ↔
      IsLUB (Set.range fun k : K _⦋0⦌ ↦ stdSimplex.obj₀Equiv ((q ≫ F).app _ k))
        (stdSimplex.obj₀Equiv (F.app _ (coconeApex c))) := by
  constructor
  · rintro ⟨c', h1, -, h3⟩
    rw [← h1]
    exact (isColimitCocone_iff_isLUB (q ≫ F) c').1 h3
  · intro h
    obtain ⟨c', hc'⟩ := (exists_coconeApex_eq_iff (q ≫ F) (F.app _ (coconeApex c))).2
      fun k ↦ h.1 ⟨k, rfl⟩
    refine ⟨c', hc', vertex_ext_ihom_ihom fun a k ↦ ?_,
      (isColimitCocone_iff_isLUB (q ≫ F) c').2 (by rw [hc']; exact h)⟩
    have hr : ((ihom.ev Δ[1]).app (Δ[m] : SSet.{u})).app _ (a,
        ((ihom.ev K).app _).app _ (k, ((ihom K).map ((ihom Δ[1]).map F)).app _ (coconeLegs c))) =
          F.app _ (ev₂ (pullback.fst _ _ : coconeSpace q ⟶
            (ihom K).obj ((ihom Δ[1]).obj (Δ[n] : SSet.{u}))) a k c) :=
      (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (Δ[m] : SSet.{u})).app (op ⦋0⦌) (a, z))
        (ev_ihom_map K ((ihom Δ[1]).map F) k (coconeLegs c))).trans (ev_ihom_map Δ[1] F a _)
    refine Eq.trans ?_ hr.symm
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact (ev₂_legs_zero (q ≫ F) c' k).trans
        (congrArg (fun z ↦ F.app (op ⦋0⦌) z) (ev₂_legs_zero q c k)).symm
    · exact ((ev₂_legs_one (q ≫ F) c' k).trans hc').trans
        (congrArg (fun z ↦ F.app (op ⦋0⦌) z) (ev₂_legs_one q c k)).symm

/-- A map of chains preserves the colimits of diagrams of non-empty shape: the supremum of a
non-empty finite set is attained. -/
theorem mapsToColimit_of_nonempty [Nonempty (K _⦋0⦌)] (F : (Δ[n] : SSet.{u}) ⟶ Δ[m])
    {q : K ⟶ Δ[n]} {c : (coconeSpace q) _⦋0⦌} (hc : IsColimitCocone c) : MapsToColimit F c := by
  have hS := (isColimitCocone_iff_isLUB q c).1 hc
  obtain ⟨k₀, hk₀⟩ : stdSimplex.obj₀Equiv (coconeApex c) ∈
      Set.range fun k : K _⦋0⦌ ↦ stdSimplex.obj₀Equiv (q.app _ k) := by
    rw [← hS.csSup_eq (Set.range_nonempty _)]
    exact (Set.range_nonempty _).csSup_mem (Set.toFinite _)
  have hk : q.app _ k₀ = coconeApex c := stdSimplex.obj₀Equiv.injective hk₀
  refine (mapsToColimit_iff_isLUB F q c).2 ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact monotone_app F (le_coconeApex q c k)
  · rw [← hk]
    exact hb ⟨k₀, rfl⟩

/-- A map of chains preserves the colimit of a diagram of empty shape, the least vertex, exactly
when it preserves the least vertex. -/
theorem mapsToColimit_iff_of_isEmpty [IsEmpty (K _⦋0⦌)] (F : (Δ[n] : SSet.{u}) ⟶ Δ[m])
    {q : K ⟶ Δ[n]} {c : (coconeSpace q) _⦋0⦌} (hc : IsColimitCocone c) :
    MapsToColimit F c ↔ F.app _ (W 0) = W 0 := by
  have hS := (isColimitCocone_iff_isLUB q c).1 hc
  rw [Set.range_eq_empty, isLUB_empty_iff] at hS
  have hc0 : coconeApex c = W 0 :=
    stdSimplex.obj₀Equiv.injective ((hS.eq_bot).trans obj₀Equiv_W_zero.{u}.symm)
  rw [mapsToColimit_iff_isLUB, Set.range_eq_empty, isLUB_empty_iff, hc0]
  constructor
  · intro h
    exact stdSimplex.obj₀Equiv.injective (h.eq_bot.trans obj₀Equiv_W_zero.{u}.symm)
  · intro h
    rw [h, obj₀Equiv_W_zero]
    exact isBot_bot

end Preserve

section Initial

variable {K X : SSet.{u}}

/-- Over a diagram of initial shape, the apex map of the cocone space is an isomorphism. -/
theorem isIso_coconeSpace_snd_of_isInitial (hK : IsInitial K) (p : K ⟶ X) :
    IsIso (pullback.snd _ _ : coconeSpace p ⟶ X) := by
  have : IsIso (lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1))) :=
    isIso_of_isTerminal (isTerminalIhomOfIsInitial hK _)
      (IsTerminal.ofUniqueHom
        (fun T ↦ lift ((isTerminalIhomOfIsInitial hK _).from T)
          ((isTerminalIhomOfIsInitial hK _).from T))
        fun _ _ ↦ CartesianMonoidalCategory.hom_ext _ _
          ((isTerminalIhomOfIsInitial hK _).hom_ext _ _)
          ((isTerminalIhomOfIsInitial hK _).hom_ext _ _)) _
  infer_instance

/-- Over a diagram of initial shape, every vertex is the apex of a cocone. -/
theorem exists_coconeApex_eq_of_isInitial (hK : IsInitial K) (p : K ⟶ X) (x : X _⦋0⦌) :
    ∃ c : (coconeSpace p) _⦋0⦌, coconeApex c = x := by
  have := isIso_coconeSpace_snd_of_isInitial hK p
  exact ⟨(inv (pullback.snd _ _ : coconeSpace p ⟶ X)).app _ x,
    congrArg (fun e ↦ e.app (op ⦋0⦌) x) (IsIso.inv_hom_id (pullback.snd _ _ : coconeSpace p ⟶ X))⟩

/-- In the nerve of a preorder, the apex of a colimit cocone on a diagram of initial shape is a
least element. -/
theorem le_of_isColimitCocone_of_isInitial {P : Type u} [Preorder P] (hK : IsInitial K)
    {q : K ⟶ nerve P} {c : (coconeSpace q) _⦋0⦌} (hc : IsColimitCocone c) (b : P) :
    nerveEquiv (coconeApex c) ≤ b := by
  have key : ∀ x y : (nerve P) _⦋0⦌, ((Δ[0] : SSet.{u}) ⟶ homSpace (nerve P) x y) →
      nerveEquiv x ≤ nerveEquiv y := fun x y v ↦ by
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact le_of_hom_homSpace_nerve v
  obtain ⟨w, hw⟩ := exists_coconeApex_eq_of_isInitial hK q (nerveEquiv.symm b)
  obtain ⟨v⟩ := nonempty_hom_of_trivialFibrations_toUnit (hc w)
  have h := key _ _ (v ≫ homSpaceCongrHom (pullback.snd _ _ : coconeSpace q ⟶ nerve P) c w)
  have hw' : (pullback.snd _ _ : coconeSpace q ⟶ nerve P).app _ w = nerveEquiv.symm b := hw
  rwa [hw', Equiv.apply_symm_apply] at h

/-- In the nerve of a preorder, a terminal vertex is a greatest element. -/
theorem le_of_isHomTerminal_nerve {P : Type u} [Preorder P] {x : (nerve P) _⦋0⦌}
    (h : IsHomTerminal (nerve P) x) (b : P) : b ≤ nerveEquiv x := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact (trivialFibrations_toUnit_homSpace_nerve_iff b a).1 (h (nerveEquiv.symm b))

/-- The empty subcomplex has no vertices. -/
theorem isEmpty_bot_obj (X : SSet.{u}) : IsEmpty (((⊥ : X.Subcomplex) : SSet.{u}) _⦋0⦌) :=
  ⟨fun x ↦ x.2⟩

end Initial

section Largest

variable {X : SSet.{u}} (R : X _⦋0⦌ → Prop)

/-- A simplex lies in the largest subcomplex with all vertices in `R` exactly when its vertices are
in `R`. -/
theorem mem_sSup_vertices_iff {d : ℕ} (s : X _⦋d⦌) :
    s ∈ (sSup {A : X.Subcomplex | ∀ v ∈ A.obj (op ⦋0⦌), R v}).obj (op ⦋d⦌) ↔
      ∀ f : ⦋0⦌ ⟶ ⦋d⦌, R (X.map f.op s) := by
  constructor
  · intro hs f
    rw [Subfunctor.sSup_obj] at hs
    obtain ⟨_, ⟨A, hA, rfl⟩, hsA⟩ := hs
    exact hA _ (A.map f.op hsA)
  · intro h
    have hA : Subcomplex.ofSimplex s ∈ {A : X.Subcomplex | ∀ v ∈ A.obj (op ⦋0⦌), R v} := by
      intro v hv
      obtain ⟨f, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff s v).1 hv
      exact h f
    exact (le_sSup hA) _ (Subcomplex.mem_ofSimplex_obj s)

/-- A vertex lies in the largest subcomplex with all vertices in `R` exactly when it is in `R`. -/
theorem mem_sSup_vertices_zero_iff (v : X _⦋0⦌) :
    v ∈ (sSup {A : X.Subcomplex | ∀ v ∈ A.obj (op ⦋0⦌), R v}).obj (op ⦋0⦌) ↔ R v := by
  rw [mem_sSup_vertices_iff]
  constructor
  · intro h
    have h1 := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h1
  · intro h f
    rw [Subsingleton.elim f (𝟙 _), op_id, Functor.map_id_apply]
    exact h

end Largest

/-- The chain `Δ[n]`, the nerve of a linear order, is a quasicategory. -/
theorem quasicategory_stdSimplex (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ (stdSimplex.isoNerve.{u} n).hom) h0 hn
    exact ⟨σ ≫ (stdSimplex.isoNerve.{u} n).inv, by
      rw [← Category.assoc, ← hσ, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩

end ChainColimit

end SSet
