import Canon.Lemmas.Quasicategory.ArrowEval
import Canon.Lemmas.Quasicategory.InitialVertex

/-!
# Two-sided fibres of arrows of diagrams

For simplicial sets `I` and `C`, the arrows of diagrams are the maps `Δ[1] ⊗ I ⟶ C`, the vertices
of the function complex `(ihom (Δ[1] ⊗ I)).obj C`.  Restricting to the two ends `{0} × I` and
`{1} × I` maps it to two copies of `(ihom I).obj C`; the fibre product with a pair of maps
`l, r : C ⟶ (ihom I).obj C` consists of the objects `c` of `C` with an arrow of diagrams between
`l c` and `r c`.

For `I = Δ[0]` and `C = Δ[n]` the vertices of such a fibre product are classified: an arrow of
`Δ[n]` is a pair of vertices `φ 0 ≤ φ 1`.

## Main results

* `SSet.OverUnder.ev_restr`, `SSet.OverUnder.ev_constMap`, `SSet.OverUnder.ev_pointMap`: the
  values of the restriction to an end, of a constant diagram and of the constant map at a
  diagram.
* `SSet.OverUnder.constArrow_comp_restr`: the ends of the arrow between constant diagrams given
  by an edge.
* `SSet.OverUnder.isIso_constMap_point`: `C` is the complex of diagrams of shape `Δ[0]` in `C`.
* `SSet.OverUnder.mem_range_snd_iff`: the objects of a fibre product over `Δ[n]` with `I = Δ[0]`.
* `SSet.OverUnder.snd_injective`: such an object carries one arrow if the two legs restrict to
  different ends.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

namespace OverUnder

open InitialVertex

section Maps

/-- Restriction of arrows of diagrams `Δ[1] ⊗ I ⟶ C` to the end `{i} × I`. -/
noncomputable abbrev restr (I C : SSet.{u}) (i : Fin 2) :
    (ihom (Δ[1] ⊗ I)).obj C ⟶ (ihom I).obj C :=
  (MonoidalClosed.pre (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 I))).app C

/-- The constant diagrams of shape `I` in `C`. -/
noncomputable abbrev constMap (I C : SSet.{u}) : C ⟶ (ihom I).obj C :=
  MonoidalClosed.curry (snd I C)

/-- The constant map at the diagram `F`. -/
noncomputable abbrev pointMap {I C : SSet.{u}} (F : I ⟶ C) : C ⟶ (ihom I).obj C :=
  MonoidalClosed.curry (fst I C ≫ F)

/-- Evaluation after restriction along `f` is evaluation at the image under `f`. -/
lemma ev_pre {A B : SSet.{u}} (f : B ⟶ A) (X : SSet.{u}) (b : B _⦋0⦌)
    (g : ((ihom A).obj X) _⦋0⦌) :
    ((ihom.ev B).app X).app _ (b, ((MonoidalClosed.pre f).app X).app _ g) =
      ((ihom.ev A).app X).app _ (f.app _ b, g) :=
  congrArg (fun w ↦ w.app (op ⦋0⦌) (b, g)) (MonoidalClosed.id_tensor_pre_app_comp_ev f X)

/-- Maps into a function complex `X^A`, for `X` embedded in `Δ[n]`, agreeing on all vertices are
equal. -/
lemma hom_ext_ihom {T A X : SSet.{u}} {n : ℕ} (m : X ⟶ Δ[n]) [Mono m]
    {f g : T ⟶ (ihom A).obj X}
    (h : ∀ (a : A _⦋0⦌) (t : T _⦋0⦌),
      ((ihom.ev A).app X).app _ (a, f.app _ t) = ((ihom.ev A).app X).app _ (a, g.app _ t)) :
    f = g := by
  apply uncurry_injective
  rw [← cancel_mono m]
  apply hom_ext_stdSimplex
  rintro ⟨a, t⟩
  have e : ∀ k : T ⟶ (ihom A).obj X, (uncurry k ≫ m).app (op ⦋0⦌) (a, t) =
      m.app _ (((ihom.ev A).app X).app _ (a, k.app _ t)) := fun k ↦ by
    rw [uncurry_eq]
    rfl
  rw [e, e, h a t]

/-- The value at `x` of the restriction of an arrow of diagrams to the end `i` is its value at
`(i, x)`. -/
lemma ev_restr (I C : SSet.{u}) (i : Fin 2) (x : I _⦋0⦌)
    (g : ((ihom (Δ[1] ⊗ I)).obj C) _⦋0⦌) :
    ((ihom.ev I).app C).app _ (x, (restr I C i).app _ g) =
      ((ihom.ev (Δ[1] ⊗ I)).app C).app _ ((V i, x), g) := by
  refine (ev_pre _ C x g).trans ?_
  have h : (lift (const (V i)) (𝟙 I)).app (op ⦋0⦌) x = ((V i, x) : Δ[1] _⦋0⦌ × I _⦋0⦌) :=
    Prod.ext (const_app_zero (V i) x) rfl
  exact congrArg (fun w ↦ ((ihom.ev (Δ[1] ⊗ I)).app C).app (op ⦋0⦌) (w, g)) h

/-- The constant diagram at `c` takes the value `c`. -/
lemma ev_constMap (I : SSet.{u}) {C : SSet.{u}} (x : I _⦋0⦌) (c : C _⦋0⦌) :
    ((ihom.ev I).app C).app _ (x, (constMap I C).app _ c) = c :=
  ev_curry (snd I C) x c

/-- The constant map at the diagram `F` takes the values of `F`. -/
lemma ev_pointMap {I C : SSet.{u}} (F : I ⟶ C) (x : I _⦋0⦌) (c : C _⦋0⦌) :
    ((ihom.ev I).app C).app _ (x, (pointMap F).app _ c) = F.app _ x :=
  ev_curry (fst I C ≫ F) x c

/-- Restricting a family of arrows of diagrams to the end `i`. -/
lemma curry_comp_restr {I C T : SSet.{u}} (h : (Δ[1] ⊗ I) ⊗ T ⟶ C) (i : Fin 2) :
    MonoidalClosed.curry h ≫ restr I C i =
      MonoidalClosed.curry (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 I) ▷ T ≫ h) :=
  MonoidalClosed.curry_pre_app _ h

/-- An edge `e` of `C` gives an arrow between constant diagrams; its end `i` is the constant
diagram at the vertex `i` of `e`. -/
lemma constArrow_comp_restr (I : SSet.{u}) {C : SSet.{u}} (e : Δ[1] ⟶ C) (i : Fin 2) :
    MonoidalClosed.curry (fst (Δ[1] ⊗ I) Δ[0] ≫ fst Δ[1] I ≫ e) ≫ restr I C i =
      const (e.app _ (V i)) ≫ constMap I C := by
  rw [curry_comp_restr, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, comp_const,
    whiskerRight_fst_assoc, lift_fst_assoc, const_comp, comp_const]

/-- Restricting the constant diagrams along a map of shapes. -/
lemma constMap_comp_pre {I J : SSet.{u}} (C : SSet.{u}) (g : J ⟶ I) :
    constMap I C ≫ (MonoidalClosed.pre g).app C = constMap J C := by
  rw [MonoidalClosed.curry_pre_app, whiskerRight_snd]

/-- The vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- `C` is the complex of diagrams of shape `Δ[0]` in `C`. -/
theorem isIso_constMap_point (C : SSet.{u}) : IsIso (constMap Δ[0] C) := by
  refine ⟨lift (const pt) (𝟙 _) ≫ (ihom.ev Δ[0]).app C, ?_, ?_⟩
  · change MonoidalClosed.curry (snd Δ[0] C) ≫ lift (const pt) (𝟙 _) ≫ (ihom.ev Δ[0]).app C = 𝟙 C
    rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
      ← Category.id_comp (MonoidalClosed.curry (snd Δ[0] C)), ← lift_whiskerLeft, Category.assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    exact lift_snd _ _
  · change (lift (const pt) (𝟙 _) ≫ (ihom.ev Δ[0]).app C) ≫ MonoidalClosed.curry (snd Δ[0] C) = 𝟙 _
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
      MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc]
    have h : snd Δ[0] ((ihom Δ[0]).obj C) ≫ lift (const pt) (𝟙 _) = 𝟙 _ :=
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
    rw [h, Category.id_comp]

/-- The identity of `Δ[1]` is not a constant diagram. -/
theorem not_isIso_constMap_interval :
    ¬ IsIso (constMap (Δ[1] : SSet.{u}) Δ[1]) := fun h ↦ by
  let w : ((ihom Δ[1]).obj (Δ[1] : SSet.{u})) _⦋0⦌ :=
    (MonoidalClosed.curry (fst Δ[1] Δ[0])).app _ pt
  have hw : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, ((ihom.ev Δ[1]).app Δ[1]).app _ (x, w) = x :=
    fun x ↦ ev_curry (fst Δ[1] Δ[0]) x pt
  have hc : (constMap (Δ[1] : SSet.{u}) Δ[1]).app _
      ((inv (constMap (Δ[1] : SSet.{u}) Δ[1])).app _ w) = w :=
    congrArg (fun k ↦ k.app (op ⦋0⦌) w) (IsIso.inv_hom_id (constMap (Δ[1] : SSet.{u}) Δ[1]))
  have h0 := (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (Δ[1] : SSet.{u})).app (op ⦋0⦌) (V 0, z))
    hc).symm.trans (ev_constMap Δ[1] (V 0) _)
  have h1 := (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (Δ[1] : SSet.{u})).app (op ⦋0⦌) (V 1, z))
    hc).symm.trans (ev_constMap Δ[1] (V 1) _)
  have h01 : (V 0 : (Δ[1] : SSet.{u}) _⦋0⦌) = V 1 :=
    (hw (V 0)).symm.trans (h0.trans (h1.symm.trans (hw (V 1))))
  exact absurd (stdSimplex.obj₀Equiv.symm.injective h01) (by decide)

end Maps

section Classification

/-- The fibre product of the restrictions to the ends `e₀`, `e₁` with the pair `(l, r)`: the
objects `c` of `C` with an arrow of diagrams whose end `e₀` is `l c` and whose end `e₁` is
`r c`. -/
noncomputable abbrev fibre (I C : SSet.{u}) (e₀ e₁ : Fin 2) (l r : C ⟶ (ihom I).obj C) :
    SSet.{u} :=
  pullback (lift (restr I C e₀) (restr I C e₁)) (lift l r)

variable {n : ℕ} {e₀ e₁ : Fin 2} {l r : (Δ[n] : SSet.{u}) ⟶ (ihom Δ[0]).obj Δ[n]}

/-- The vertex `i` of `Δ[n]`. -/
abbrev W (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- The object of a vertex of a fibre product. -/
noncomputable abbrev objOf (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  (pullback.snd (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁)) (lift l r)).app _ v

/-- The arrow of a vertex of a fibre product. -/
noncomputable abbrev arrowOf (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) :
    ((ihom (Δ[1] ⊗ Δ[0])).obj (Δ[n] : SSet.{u})) _⦋0⦌ :=
  (pullback.fst (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁)) (lift l r)).app _ v

/-- The value at the end `i` of the arrow of a vertex of a fibre product. -/
noncomputable def endOf (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) (i : Fin 2) :
    (Δ[n] : SSet.{u}) _⦋0⦌ :=
  ((ihom.ev (Δ[1] ⊗ Δ[0])).app Δ[n]).app _ ((V i, pt), arrowOf v)

/-- Every vertex of `Δ[0]` is the vertex `pt`. -/
lemma eq_pt (x : (Δ[0] : SSet.{u}) _⦋0⦌) : x = pt :=
  stdSimplex.obj₀Equiv.injective (Fin.ext (by
    have h₁ := (stdSimplex.obj₀Equiv x).isLt
    have h₂ := (stdSimplex.obj₀Equiv (pt : (Δ[0] : SSet.{u}) _⦋0⦌)).isLt
    omega))

/-- The end `e₀` of the arrow of a vertex of the fibre product is the value of `l` at the object of
that vertex. -/
lemma restr_arrowOf_left (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) :
    (restr Δ[0] Δ[n] e₀).app _ (arrowOf v) = l.app _ (objOf v) := by
  have h := pullback.condition (f := lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
    (g := lift l r) =≫ fst _ _
  simp only [Category.assoc, lift_fst] at h
  exact congrArg (fun k ↦ k.app (op ⦋0⦌) v) h

/-- The end `e₁` of the arrow of a vertex of the fibre product is the value of `r` at the object of
that vertex. -/
lemma restr_arrowOf_right (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) :
    (restr Δ[0] Δ[n] e₁).app _ (arrowOf v) = r.app _ (objOf v) := by
  have h := pullback.condition (f := lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
    (g := lift l r) =≫ snd _ _
  simp only [Category.assoc, lift_snd] at h
  exact congrArg (fun k ↦ k.app (op ⦋0⦌) v) h

/-- The end `e₀` of the arrow of a vertex is the value of `l` at its object. -/
lemma ev_left (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((ihom.ev Δ[0]).app Δ[n]).app _ (x, l.app _ (objOf v)) = endOf v e₀ := by
  rw [eq_pt x, ← restr_arrowOf_left v]
  exact ev_restr Δ[0] Δ[n] e₀ pt (arrowOf v)

/-- The end `e₁` of the arrow of a vertex is the value of `r` at its object. -/
lemma ev_right (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((ihom.ev Δ[0]).app Δ[n]).app _ (x, r.app _ (objOf v)) = endOf v e₁ := by
  rw [eq_pt x, ← restr_arrowOf_right v]
  exact ev_restr Δ[0] Δ[n] e₁ pt (arrowOf v)

/-- The arrow of a vertex goes up. -/
lemma endOf_le (v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) :
    stdSimplex.obj₀Equiv (endOf v 0) ≤ stdSimplex.obj₀Equiv (endOf v 1) := by
  let k : (Δ[1] : SSet.{u}) ⟶ Δ[n] := lift (lift (𝟙 Δ[1]) (const pt)) (const pt) ≫
    MonoidalClosed.uncurry (yonedaEquiv.symm (arrowOf v))
  have hk : ∀ i : Fin 2, k.app _ (V i) = endOf v i := fun i ↦ by
    have h1 : (lift (lift (𝟙 Δ[1]) (const pt)) (const pt)).app (op ⦋0⦌) (V i) =
        (((V i, pt), pt) : (Δ[1] _⦋0⦌ × Δ[0] _⦋0⦌) × Δ[0] _⦋0⦌) :=
      Prod.ext (Prod.ext rfl (const_app_zero pt (V i))) (const_app_zero pt (V i))
    have h2 : (MonoidalClosed.uncurry (yonedaEquiv.symm (arrowOf v))).app (op ⦋0⦌)
        (((V i, pt), pt) : (Δ[1] _⦋0⦌ × Δ[0] _⦋0⦌) × Δ[0] _⦋0⦌) =
          ((ihom.ev (Δ[1] ⊗ Δ[0])).app Δ[n]).app _
            ((V i, pt), (yonedaEquiv.symm (arrowOf v)).app _ pt) := by
      rw [MonoidalClosed.uncurry_eq]
      rfl
    exact (congrArg (fun t ↦ (MonoidalClosed.uncurry (yonedaEquiv.symm (arrowOf v))).app
      (op ⦋0⦌) t) h1).trans (h2.trans (congrArg (fun t ↦ ((ihom.ev (Δ[1] ⊗ Δ[0])).app
        (Δ[n] : SSet.{u})).app (op ⦋0⦌) ((V i, pt), t))
          (InitialVertex.yonedaEquiv_symm_app (arrowOf v) pt)))
  refine stdSimplex.le_of_const_comp k ?_ ?_
  · rw [const_comp, hk 0, Equiv.symm_apply_apply]
  · rw [const_comp, hk 1, Equiv.symm_apply_apply]

/-- A vertex of a fibre product is determined by its object and the two ends of its arrow. -/
lemma vertex_ext (v w : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌) (hs : objOf v = objOf w)
    (he : ∀ i, endOf v i = endOf w i) : v = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · refine hom_ext_ihom (𝟙 _) fun a t ↦ ?_
    obtain ⟨a₁, a₂⟩ := a
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a₁
    rw [eq_pt a₂]
    have e : ∀ z : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌,
        ((ihom.ev (Δ[1] ⊗ Δ[0])).app (Δ[n] : SSet.{u})).app _ ((V i, pt),
          (yonedaEquiv.symm z ≫ pullback.fst (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
            (lift l r)).app (op ⦋0⦌) t) = endOf z i := fun z ↦
      congrArg (fun y ↦ ((ihom.ev (Δ[1] ⊗ Δ[0])).app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
        ((V i, pt), (pullback.fst (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
          (lift l r)).app (op ⦋0⦌) y)) (InitialVertex.yonedaEquiv_symm_app z t)
    exact (e v).trans ((he i).trans (e w).symm)
  · refine hom_ext_stdSimplex fun t ↦ ?_
    have e : ∀ z : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌,
        (yonedaEquiv.symm z ≫ pullback.snd (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
          (lift l r)).app (op ⦋0⦌) t = objOf z := fun z ↦
      congrArg (fun y ↦ (pullback.snd (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
        (lift l r)).app (op ⦋0⦌) y) (InitialVertex.yonedaEquiv_symm_app z t)
    exact (e v).trans (hs.trans (e w).symm)

/-- The edge of `Δ[n]` from `φ 0` to `φ 1`, as a map `Δ[1] ⟶ Δ[n]`. -/
noncomputable def edgeMap (φ : Fin 2 → Fin (n + 1)) (hφ : φ 0 ≤ φ 1) :
    (Δ[1] : SSet.{u}) ⟶ Δ[n] :=
  yonedaEquiv.symm (stdSimplex.edge n (φ 0) (φ 1) hφ)

/-- The edge map of `φ` sends the vertex `i` of `Δ[1]` to the vertex `φ i` of `Δ[n]`. -/
lemma edgeMap_app (φ : Fin 2 → Fin (n + 1)) (hφ : φ 0 ≤ φ 1) (i : Fin 2) :
    (edgeMap.{u} φ hφ).app _ (V i) = W (φ i) := by
  fin_cases i
  · ext j; fin_cases j; rfl
  · ext j; fin_cases j; rfl

/-- Each object with an arrow between the prescribed ends is the object of a vertex. -/
lemma exists_vertex (c : (Δ[n] : SSet.{u}) _⦋0⦌) (φ : Fin 2 → Fin (n + 1)) (hφ : φ 0 ≤ φ 1)
    (h₀ : ∀ x : (Δ[0] : SSet.{u}) _⦋0⦌,
      ((ihom.ev Δ[0]).app Δ[n]).app _ (x, l.app _ c) = W (φ e₀))
    (h₁ : ∀ x : (Δ[0] : SSet.{u}) _⦋0⦌,
      ((ihom.ev Δ[0]).app Δ[n]).app _ (x, r.app _ c) = W (φ e₁)) :
    ∃ v : (fibre Δ[0] Δ[n] e₀ e₁ l r) _⦋0⦌, objOf v = c ∧ ∀ i, endOf v i = W (φ i) := by
  let a : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] ⊗ Δ[0])).obj Δ[n] :=
    MonoidalClosed.curry (fst (Δ[1] ⊗ Δ[0]) Δ[0] ≫ fst Δ[1] Δ[0] ≫ edgeMap φ hφ)
  have ha : ∀ (i : Fin 2) (x t : (Δ[0] : SSet.{u}) _⦋0⦌),
      ((ihom.ev (Δ[1] ⊗ Δ[0])).app (Δ[n] : SSet.{u})).app _ ((V i, x), a.app _ t) = W (φ i) :=
    fun i x t ↦ (ev_curry (fst (Δ[1] ⊗ Δ[0]) Δ[0] ≫ fst Δ[1] Δ[0] ≫ edgeMap φ hφ)
      ((V i, x) : Δ[1] _⦋0⦌ × Δ[0] _⦋0⦌) t).trans (edgeMap_app φ hφ i)
  have cond : a ≫ lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁) =
      (const c : (Δ[0] : SSet.{u}) ⟶ Δ[n]) ≫ lift l r := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst]
      refine hom_ext_ihom (𝟙 _) fun x t ↦ ?_
      refine ((ev_restr Δ[0] Δ[n] e₀ x (a.app _ t)).trans (ha e₀ x t)).trans ?_
      exact ((congrArg (fun z ↦ ((ihom.ev Δ[0]).app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
        (x, l.app (op ⦋0⦌) z)) (const_app_zero c t)).trans (h₀ x)).symm
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd]
      refine hom_ext_ihom (𝟙 _) fun x t ↦ ?_
      refine ((ev_restr Δ[0] Δ[n] e₁ x (a.app _ t)).trans (ha e₁ x t)).trans ?_
      exact ((congrArg (fun z ↦ ((ihom.ev Δ[0]).app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
        (x, r.app (op ⦋0⦌) z)) (const_app_zero c t)).trans (h₁ x)).symm
  refine ⟨yonedaEquiv (pullback.lift a (const c) cond), ?_, fun i ↦ ?_⟩
  · exact (yonedaEquiv_comp (pullback.lift a (const c) cond) (pullback.snd _ _)).symm.trans
      ((congrArg yonedaEquiv (pullback.lift_snd a (const c) cond)).trans (yonedaEquiv_const c))
  · have hf : arrowOf (yonedaEquiv (pullback.lift a (const c) cond)) = yonedaEquiv a :=
      (yonedaEquiv_comp (pullback.lift a (const c) cond) (pullback.fst _ _)).symm.trans
        (congrArg yonedaEquiv (pullback.lift_fst a (const c) cond))
    exact (congrArg (fun z ↦ ((ihom.ev (Δ[1] ⊗ Δ[0])).app (Δ[n] : SSet.{u})).app (op ⦋0⦌)
      ((V i, pt), z)) hf).trans (ha i pt _)

/-- The objects of a fibre product over `Δ[n]`, for legs `l`, `r` with values `L`, `R`: the
vertices `c` with an arrow `φ 0 ≤ φ 1` of `Δ[n]` whose end `e₀` is `L c` and whose end `e₁` is
`R c`. -/
theorem mem_range_snd_iff (L R : (Δ[n] : SSet.{u}) _⦋0⦌ → Fin (n + 1))
    (hl : ∀ (c : (Δ[n] : SSet.{u}) _⦋0⦌) (x : (Δ[0] : SSet.{u}) _⦋0⦌),
      ((ihom.ev Δ[0]).app Δ[n]).app _ (x, l.app _ c) = W (L c))
    (hr : ∀ (c : (Δ[n] : SSet.{u}) _⦋0⦌) (x : (Δ[0] : SSet.{u}) _⦋0⦌),
      ((ihom.ev Δ[0]).app Δ[n]).app _ (x, r.app _ c) = W (R c))
    (c : (Δ[n] : SSet.{u}) _⦋0⦌) :
    c ∈ Set.range ((pullback.snd (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
        (lift l r)).app (op ⦋0⦌)) ↔
      ∃ φ : Fin 2 → Fin (n + 1), φ 0 ≤ φ 1 ∧ φ e₀ = L c ∧ φ e₁ = R c := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨fun i ↦ stdSimplex.obj₀Equiv (endOf v i), endOf_le v, ?_, ?_⟩
    · exact (congrArg stdSimplex.obj₀Equiv ((ev_left v pt).symm.trans (hl _ pt))).trans
        (Equiv.apply_symm_apply _ _)
    · exact (congrArg stdSimplex.obj₀Equiv ((ev_right v pt).symm.trans (hr _ pt))).trans
        (Equiv.apply_symm_apply _ _)
  · rintro ⟨φ, hφ, h₀, h₁⟩
    obtain ⟨v, hv, -⟩ := exists_vertex (e₀ := e₀) (e₁ := e₁) (l := l) (r := r) c φ hφ
      (fun x ↦ (hl c x).trans (congrArg W h₀.symm)) (fun x ↦ (hr c x).trans (congrArg W h₁.symm))
    exact ⟨v, hv⟩

/-- If the two legs restrict to different ends, an object carries at most one arrow: the
projection of the fibre product to `Δ[n]` is injective on vertices. -/
theorem snd_injective (h : e₀ ≠ e₁) :
    Function.Injective ((pullback.snd (lift (restr Δ[0] Δ[n] e₀) (restr Δ[0] Δ[n] e₁))
      (lift l r)).app (op ⦋0⦌)) := fun v w hs ↦ by
  have key : ∀ a b : Fin 2, a ≠ b → ∀ i : Fin 2, i = a ∨ i = b := by decide
  refine vertex_ext v w hs fun i ↦ ?_
  rcases key e₀ e₁ h i with rfl | rfl
  · exact (ev_left v pt).symm.trans ((congrArg (fun z ↦ ((ihom.ev Δ[0]).app
      (Δ[n] : SSet.{u})).app (op ⦋0⦌) (pt, l.app (op ⦋0⦌) z)) hs).trans (ev_left w pt))
  · exact (ev_right v pt).symm.trans ((congrArg (fun z ↦ ((ihom.ev Δ[0]).app
      (Δ[n] : SSet.{u})).app (op ⦋0⦌) (pt, r.app (op ⦋0⦌) z)) hs).trans (ev_right w pt))

/-- The values of the constant diagrams of shape `Δ[0]` in `Δ[n]`. -/
lemma constMap_spec (c : (Δ[n] : SSet.{u}) _⦋0⦌) (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((ihom.ev Δ[0]).app Δ[n]).app _ (x, (constMap Δ[0] Δ[n]).app _ c) =
      W (stdSimplex.obj₀Equiv c) :=
  (ev_constMap Δ[0] x c).trans (Equiv.symm_apply_apply _ _).symm

/-- The values of the constant map at the vertex `j` of `Δ[n]`. -/
lemma pointMap_spec (j : Fin (n + 1)) (c : (Δ[n] : SSet.{u}) _⦋0⦌)
    (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
    ((ihom.ev Δ[0]).app Δ[n]).app _
      (x, (pointMap (const (W j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])).app _ c) = W j :=
  (ev_pointMap _ x c).trans (const_app_zero _ x)

/-- The objects over the vertex `j` of `Δ[n]`: the vertices `c ≤ j`. -/
theorem range_snd_over (j : Fin (n + 1)) :
    Set.range ((pullback.snd (lift (restr Δ[0] Δ[n] 0) (restr Δ[0] Δ[n] 1))
        (lift (constMap Δ[0] Δ[n]) (pointMap (const (W j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])))).app
          (op ⦋0⦌)) = {c | stdSimplex.obj₀Equiv c ≤ j} := by
  ext c
  rw [mem_range_snd_iff (fun c ↦ stdSimplex.obj₀Equiv c) (fun _ ↦ j) constMap_spec
    (pointMap_spec j)]
  constructor
  · rintro ⟨φ, hφ, h₀, h₁⟩
    exact (h₀.symm.le.trans hφ).trans h₁.le
  · intro hc
    exact ⟨![stdSimplex.obj₀Equiv c, j], hc, rfl, rfl⟩

/-- The objects under the vertex `j` of `Δ[n]`: the vertices `c ≥ j`. -/
theorem range_snd_under (j : Fin (n + 1)) :
    Set.range ((pullback.snd (lift (restr Δ[0] Δ[n] 0) (restr Δ[0] Δ[n] 1))
        (lift (pointMap (const (W j) : (Δ[0] : SSet.{u}) ⟶ Δ[n])) (constMap Δ[0] Δ[n]))).app
          (op ⦋0⦌)) = {c | j ≤ stdSimplex.obj₀Equiv c} := by
  ext c
  rw [mem_range_snd_iff (fun _ ↦ j) (fun c ↦ stdSimplex.obj₀Equiv c) (pointMap_spec j)
    constMap_spec]
  constructor
  · rintro ⟨φ, hφ, h₀, h₁⟩
    exact (h₀.symm.le.trans hφ).trans h₁.le
  · intro hc
    exact ⟨![j, stdSimplex.obj₀Equiv c], hc, rfl, rfl⟩

end Classification

section ConeForm

/-- The constant map at a diagram is the constant diagram at `F` pulled back to the point. -/
lemma comp_pointMap {I C T : SSet.{u}} (F : I ⟶ C) (t : T ⟶ C) :
    t ≫ pointMap F = MonoidalClosed.curry (fst I T ≫ F) := by
  rw [← MonoidalClosed.curry_natural_left, whiskerLeft_fst_assoc]

/-- The constant map at a diagram `F` factors through the point `{F}`. -/
lemma from_comp_curry {I C : SSet.{u}} (F : I ⟶ C) (T : SSet.{u}) :
    stdSimplex.isTerminalObj₀.from T ≫ MonoidalClosed.curry (fst I Δ[0] ≫ F) =
      MonoidalClosed.curry (fst I T ≫ F) := by
  rw [← MonoidalClosed.curry_natural_left, whiskerLeft_fst_assoc]

/-- The constant map at the vertex of a map from the point. -/
lemma const_yonedaEquiv {X : SSet.{u}} (Y : SSet.{u}) (g : Δ[0] ⟶ X) :
    (const (yonedaEquiv g) : Y ⟶ X) = stdSimplex.isTerminalObj₀.from Y ≫ g := by
  rw [← comp_const (stdSimplex.isTerminalObj₀.from Y), ← yonedaEquiv_symm_zero,
    Equiv.symm_apply_apply]

/-- Evaluation of arrows of `X` at the vertex `i` is restriction along that vertex. -/
lemma evVertex_eq_pre (X : SSet.{u}) (i : Fin 2) :
    X.evVertex i = (MonoidalClosed.pre
      (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app X := by
  apply MonoidalClosed.uncurry_injective
  refine (MonoidalClosed.uncurry_eq _).trans
    (Eq.trans ?_ (MonoidalClosed.uncurry_pre _ X).symm)
  ext n ⟨a, g⟩
  rfl

variable (I C : SSet.{u})

/-- The currying map from arrows of diagrams `Δ[1] ⊗ I ⟶ C` to diagrams of arrows
`I ⟶ C^{Δ[1]}`. -/
noncomputable def curryArrow :
    (ihom (Δ[1] ⊗ I)).obj C ⟶ (ihom I).obj ((ihom Δ[1]).obj C) :=
  MonoidalClosed.curry (MonoidalClosed.curry
    ((α_ Δ[1] I _).inv ≫ (ihom.ev (Δ[1] ⊗ I)).app C))

/-- A map `g` into the arrows of diagrams followed by the currying map `curryArrow I C` is the map
obtained by currying twice the uncurried map of `g` composed with the inverse associator. -/
lemma comp_curryArrow {T : SSet.{u}} (g : T ⟶ (ihom (Δ[1] ⊗ I)).obj C) :
    g ≫ curryArrow I C = MonoidalClosed.curry (MonoidalClosed.curry
      ((α_ Δ[1] I T).inv ≫ MonoidalClosed.uncurry g)) := by
  unfold curryArrow
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
    associator_inv_naturality_right_assoc, MonoidalClosed.uncurry_eq]

/-- Currying identifies arrows of diagrams with diagrams of arrows. -/
theorem isIso_curryArrow : IsIso (curryArrow I C) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  constructor
  · intro g g' h
    have h' : g ≫ curryArrow I C = g' ≫ curryArrow I C := h
    rw [comp_curryArrow, comp_curryArrow] at h'
    exact MonoidalClosed.uncurry_injective ((cancel_epi _).1
      (MonoidalClosed.curry_injective (MonoidalClosed.curry_injective h')))
  · intro k
    refine ⟨MonoidalClosed.curry ((α_ Δ[1] I T).hom ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry k)), ?_⟩
    change MonoidalClosed.curry ((α_ Δ[1] I T).hom ≫
      MonoidalClosed.uncurry (MonoidalClosed.uncurry k)) ≫ curryArrow I C = k
    rw [comp_curryArrow, MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc,
      MonoidalClosed.curry_uncurry, MonoidalClosed.curry_uncurry]

/-- Restricting arrows of diagrams to the end `i` and then taking constant diagrams of shape `Δ[0]`
objectwise agrees with the currying map followed by the objectwise restriction of arrows along the
vertex `i` of `Δ[1]`. -/
lemma restr_comp_map_aux (i : Fin 2) :
    restr I C i ≫ (ihom I).map (MonoidalClosed.curry (snd Δ[0] C)) =
      curryArrow I C ≫ (ihom I).map ((MonoidalClosed.pre
        (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app C) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd,
    MonoidalClosed.uncurry_pre]
  unfold curryArrow
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.curry_pre_app, MonoidalClosed.uncurry_curry,
    ← Category.assoc, ← Category.assoc]
  congr 1

/-- Currying carries the restriction to the end `i` to evaluation of arrows at the vertex
`i`. -/
lemma restr_comp_map (i : Fin 2) :
    restr I C i ≫ (ihom I).map C.toEHomStdSimplexZero =
      curryArrow I C ≫ (ihom I).map (C.evVertex i) := by
  rw [evVertex_eq_pre]
  exact restr_comp_map_aux I C i

/-- The fibre product of the restrictions to the two ends with a pair `(l, r)` is the fibre
product of the evaluations of diagrams of arrows at the two vertices with the same pair, over
`C`. -/
theorem exists_iso_coneForm {I C : SSet.{u}} {l r : C ⟶ (ihom I).obj C}
    {l' r' : C ⟶ (ihom I).obj ((ihom Δ[0]).obj C)}
    (hl : l ≫ (ihom I).map C.toEHomStdSimplexZero = l')
    (hr : r ≫ (ihom I).map C.toEHomStdSimplexZero = r') :
    ∃ e : pullback (lift (restr I C 0) (restr I C 1)) (lift l r) ≅
        pullback (lift ((ihom I).map (C.evVertex 0)) ((ihom I).map (C.evVertex 1))) (lift l' r'),
      e.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst hl hr
  have : IsIso (curryArrow I C) := isIso_curryArrow I C
  have h₀ : IsIso C.toEHomStdSimplexZero := isIso_constMap_point C
  have h₁ : IsIso ((ihom I).map C.toEHomStdSimplexZero) := Functor.map_isIso _ _
  have h₂ : IsIso ((ihom I).map C.toEHomStdSimplexZero ⊗ₘ (ihom I).map C.toEHomStdSimplexZero) :=
    inferInstance
  have eq₁ : lift (restr I C 0) (restr I C 1) ≫
      ((ihom I).map C.toEHomStdSimplexZero ⊗ₘ (ihom I).map C.toEHomStdSimplexZero) =
        curryArrow I C ≫ lift ((ihom I).map (C.evVertex 0)) ((ihom I).map (C.evVertex 1)) := by
    rw [lift_map, comp_lift, restr_comp_map, restr_comp_map]
  have eq₂ : lift l r ≫
      ((ihom I).map C.toEHomStdSimplexZero ⊗ₘ (ihom I).map C.toEHomStdSimplexZero) =
        𝟙 C ≫ lift (l ≫ (ihom I).map C.toEHomStdSimplexZero)
          (r ≫ (ihom I).map C.toEHomStdSimplexZero) := by
    rw [lift_map, Category.id_comp]
  have h₃ := pullback.map_isIso _ _ _ _ (curryArrow I C) (𝟙 C)
    ((ihom I).map C.toEHomStdSimplexZero ⊗ₘ (ihom I).map C.toEHomStdSimplexZero) eq₁ eq₂
  exact ⟨@asIso _ _ _ _ _ h₃, (pullback.lift_snd _ _ _).trans (Category.comp_id _)⟩

/-- The constant diagrams, as diagrams of points of `C`. -/
lemma constMap_comp_map :
    constMap I C ≫ (ihom I).map C.toEHomStdSimplexZero =
      MonoidalClosed.curry (snd I C ≫ C.toEHomStdSimplexZero) :=
  (MonoidalClosed.curry_natural_right _ _).symm

/-- The constant map at a diagram `F`, as a diagram of points of `C`. -/
lemma pointMap_comp_map {I C : SSet.{u}} (F : I ⟶ C) :
    pointMap F ≫ (ihom I).map C.toEHomStdSimplexZero =
      const (diagramVertex (F ≫ C.toEHomStdSimplexZero)) := by
  rw [← MonoidalClosed.curry_natural_right, Category.assoc]
  unfold diagramVertex
  rw [const_yonedaEquiv, from_comp_curry]

end ConeForm

end OverUnder

end SSet
