import Canon.Models.CoherentNerve.OpenBoxMap
import Canon.Models.CoherentNerve.Objects

universe v u

namespace Canon.Models.CoherentNerve

open CategoryTheory SimplicialCategory SSet MonoidalCategory Simplicial

variable {n : ℕ}

/-- The identification `sHom X Y = sHom X' Y'` for `X = X'` and `Y = Y'`. -/
def sHomCast {D : Type u} [Category.{v} D] [SimplicialCategory D] {X X' Y Y' : D} (e₁ : X = X')
    (e₂ : Y = Y') : sHom X Y ⟶ sHom X' Y' :=
  eqToHom (by rw [e₁, e₂])

/-- The pullback along the face `δ j` of a path of `[n + 2]` from `a` to `b`: a path of
`[n + 1]` from `a'` to `b'`, where `j.succAbove a' = a` and `j.succAbove b' = b`. -/
def facePath {N : ℕ} (j : Fin (N + 1)) {a' b' : Fin N} {a b : Fin (N + 1)}
    (ha : j.succAbove a' = a) (hb : j.succAbove b' = b)
    (p : SimplicialThickening.Path (ULift.up.{v} a) (ULift.up b)) :
    SimplicialThickening.Path (ULift.up.{v} a') (ULift.up b') where
  I := {k | ULift.up (j.succAbove k.down) ∈ p.I}
  left := by
    subst ha
    exact p.left
  right := by
    subst hb
    exact p.right
  left_le k hk := by
    subst ha
    exact Fin.succAbove_le_succAbove_iff.1 (p.left_le _ hk)
  le_right k hk := by
    subst hb
    exact Fin.succAbove_le_succAbove_iff.1 (p.le_right _ hk)

/-- Pulling paths back along the face `δ j`, as a functor. -/
def facePathFunctor {N : ℕ} (j : Fin (N + 1)) {a' b' : Fin N} {a b : Fin (N + 1)}
    (ha : j.succAbove a' = a) (hb : j.succAbove b' = b) :
    (SimplicialThickening.mk (ULift.up.{v} a) ⟶ SimplicialThickening.mk (ULift.up b)) ⥤
      (SimplicialThickening.mk (ULift.up.{v} a') ⟶ SimplicialThickening.mk (ULift.up b')) where
  obj := facePath j ha hb
  map φ := InducedCategory.homMk (homOfLE fun _ hk => φ.hom.1.1 hk)

/-- Pulling chains of paths back along the face `δ j`: `Map(a, b) ⟶ Map(a', b')`. -/
def faceNerve {N : ℕ} (j : Fin (N + 1)) {a' b' : Fin N} {a b : Fin (N + 1)}
    (ha : j.succAbove a' = a) (hb : j.succAbove b' = b) :
    sHom (SimplicialThickening.mk (ULift.up.{v} a)) (SimplicialThickening.mk (ULift.up b)) ⟶
      sHom (SimplicialThickening.mk (ULift.up.{v} a')) (SimplicialThickening.mk (ULift.up b')) :=
  nerveMap (facePathFunctor j ha hb)

/-- `sHomCast` in a simplicial thickening does not change the paths of a chain. -/
lemma sHomCast_obj_I {J : Type v} [LinearOrder J] {X X' Y Y' : SimplicialThickening J}
    (e₁ : X = X') (e₂ : Y = Y') {m : ℕ} (w : sHom X Y _⦋m⦌) (k : Fin (m + 1)) :
    (((sHomCast e₁ e₂).app _ w).obj k).I = (w.obj k).I := by
  subst e₁ e₂
  rfl

/-- Pulling a chain that avoids `j` back along `δ j` and pushing it forward gives it back. -/
lemma push_faceNerve {N : ℕ} (j : Fin (N + 2)) {a' b' : Fin (N + 1)} {a b : Fin (N + 2)}
    (ha : j.succAbove a' = a) (hb : j.succAbove b' = b) {m : ℕ}
    (y : sHom (SimplicialThickening.mk (ULift.up.{v} a)) (SimplicialThickening.mk (ULift.up b))
      _⦋m⦌) (hy : ULift.up j ∉ (y.obj (Fin.last m)).I) :
    (sHomCast (congrArg (fun t => SimplicialThickening.mk (ULift.up t)) ha)
      (congrArg (fun t => SimplicialThickening.mk (ULift.up t)) hb)).app _
      (((SimplicialThickening.functor (SimplexCategory.δ j).toOrderHom.uliftMap).map
        (SimplicialThickening.mk (ULift.up a')) (SimplicialThickening.mk (ULift.up b'))).app _
          ((faceNerve j ha hb).app _ y)) = y := by
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  refine (sHomCast_obj_I (m := m) _ _ _ k).trans ?_
  apply Set.image_preimage_eq_of_subset
  intro t ht
  have htj : t.down ≠ j := fun e =>
    hy (e ▸ (y.map (homOfLE (Fin.le_last k))).hom.1.1 ht)
  obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq htj
  exact ⟨ULift.up s, congrArg ULift.up hs⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- `sHomCast` commutes with composition, on simplices. -/
lemma sHomCast_app_eComp {X X' Y Y' Z Z' : C} (e₁ : X = X') (e₂ : Y = Y') (e₃ : Z = Z')
    {m : ℕ} (p : sHom X Y _⦋m⦌) (q : sHom Y Z _⦋m⦌) :
    (sHomCast e₁ e₃).app _ ((eComp SSet X Y Z).app _ (p, q)) =
      (eComp SSet X' Y' Z').app _ ((sHomCast e₁ e₂).app _ p, (sHomCast e₂ e₃).app _ q) := by
  subst e₁ e₂ e₃
  rfl

/-- Two `sHomCast`s in a row are one. -/
lemma sHomCast_app_sHomCast {X X' X'' Y Y' Y'' : C} (e₁ : X = X') (e₂ : Y = Y') (e₃ : X' = X'')
    (e₄ : Y' = Y'') {m : ℕ} (w : sHom X Y _⦋m⦌) :
    (sHomCast e₃ e₄).app _ ((sHomCast e₁ e₂).app _ w) =
      (sHomCast (e₁.trans e₃) (e₂.trans e₄)).app _ w := by
  subst e₁ e₂ e₃ e₄
  rfl

/-- A simplicial functor commutes with `sHomCast`. -/
lemma enrichedFunctor_map_sHomCast {D : Type v} [Category.{v} D] [SimplicialCategory D]
    (G : EnrichedFunctor SSet.{v} D C) {X X' Y Y' : D} (e₁ : X = X') (e₂ : Y = Y') {m : ℕ}
    (w : sHom X Y _⦋m⦌) :
    (G.map X' Y').app _ ((sHomCast e₁ e₂).app _ w) =
      (sHomCast (congrArg G.obj e₁) (congrArg G.obj e₂)).app _ ((G.map X Y).app _ w) := by
  subst e₁ e₂
  rfl

/-- Equal simplicial functors have the same maps, up to `sHomCast`. -/
lemma enrichedFunctor_map_app_of_eq {D : Type v} [Category.{v} D] [SimplicialCategory D]
    {G₁ G₂ : EnrichedFunctor SSet.{v} D C} (h : G₁ = G₂) (X Y : D) {m : ℕ}
    (w : sHom X Y _⦋m⦌) :
    (G₂.map X Y).app _ w = (sHomCast (congrArg (fun G => G.obj X) h)
      (congrArg (fun G => G.obj Y) h)).app _ ((G₁.map X Y).app _ w) := by
  subst h
  rfl

/-- `EnrichedFunctor.map_comp` on simplices. -/
lemma enrichedFunctor_map_comp_apply {D : Type*} [EnrichedCategory SSet.{v} D]
    (G : EnrichedFunctor SSet.{v} D C) (X Y Z : D) {m : ℕ} (p : (X ⟶[SSet] Y) _⦋m⦌)
    (q : (Y ⟶[SSet] Z) _⦋m⦌) :
    (G.map X Z).app _ ((eComp SSet X Y Z).app _ (p, q)) =
      (eComp SSet (G.obj X) (G.obj Y) (G.obj Z)).app _
        ((G.map X Y).app _ p, (G.map Y Z).app _ q) := by
  have := congrArg (fun φ => φ.app (Opposite.op ⦋m⦌) (p, q)) (G.map_comp X Y Z)
  exact this

variable {i : Fin (n + 3)}

/-- The horn maps agree with every face `j ≠ i` of the horn on the chains that avoid `j`: on
such a chain in `Map(a, b)` (`a = δ j a'`, `b = δ j b'`), `map a b` is `F j` on the pulled-back
chain. For `j ∉ [a, b]` these are all chains; for `a < j < b`, the chains in the face `{j ∉ S}`
of the cube `Map(a, b)`. -/
def MapsOfFaces (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
    (o : Fin (n + 3) → C)
    (hobj : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
      (F j hj).obj (SimplicialThickening.mk (ULift.up k)) = o (j.succAbove k))
    (map : ∀ a b : Fin (n + 3), ¬ (a = 0 ∧ b = Fin.last (n + 2)) →
      (sHom (thickVertex.{v} a) (thickVertex b) ⟶ sHom (o a) (o b))) : Prop :=
  ∀ (j : Fin (n + 3)) (hj : j ≠ i) (a' b' : Fin (n + 2)) (a b : Fin (n + 3))
    (ha : j.succAbove a' = a) (hb : j.succAbove b' = b) (h : ¬ (a = 0 ∧ b = Fin.last (n + 2)))
    (m : ℕ) (x : sHom (thickVertex.{v} a) (thickVertex b) _⦋m⦌),
    ULift.up j ∉ (x.obj (Fin.last m)).I →
      (map a b h).app _ x = (sHomCast ((hobj j hj a').trans (congrArg o ha))
        ((hobj j hj b').trans (congrArg o hb))).app _
          (((F j hj).map _ _).app _ ((faceNerve j ha hb).app _ x))

/-- The map on the face `{b ∉ S}` of `Map(0, n + 2)` given by the face `b` of the horn. -/
noncomputable def faceMapOfHorn (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
    (o : Fin (n + 3) → C)
    (hobj : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
      (F j hj).obj (SimplicialThickening.mk (ULift.up k)) = o (j.succAbove k))
    (b : Fin (n + 3)) (hb : b ≠ i) (hb0 : 0 < b) (hbn : b < Fin.last (n + 2)) :
    (faceOut.{v} b : SSet.{v}) ⟶ sHom (o 0) (o (Fin.last (n + 2))) :=
  (faceOut b).ι ≫ faceNerve b (Fin.succAbove_ne_zero_zero hb0.ne')
    (Fin.succAbove_ne_last_last hbn.ne) ≫ (F b hb).map _ _ ≫
    sHomCast ((hobj b hb 0).trans (congrArg o (Fin.succAbove_ne_zero_zero hb0.ne')))
      ((hobj b hb _).trans (congrArg o (Fin.succAbove_ne_last_last hbn.ne)))

/-- Pulling back along `δ b` the part up to `δ b c'` of a chain is the part up to `c'` of the
pulled-back chain. -/
lemma faceNerve_chainBefore (b : Fin (n + 3)) (c' : Fin (n + 2)) (hb0 : b.succAbove 0 = 0)
    (hbn : b.succAbove (Fin.last (n + 1)) = Fin.last (n + 2)) {m : ℕ}
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : ULift.up (b.succAbove c') ∈ (x.obj 0).I) :
    (faceNerve b hb0 rfl).app _ (chainBefore (thickVertex (b.succAbove c')) x hx) =
      chainBefore (SimplicialThickening.mk (ULift.up c'))
        ((faceNerve b hb0 hbn).app _ x) hx := by
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  ext t
  exact and_congr_right fun _ => Fin.succAbove_le_succAbove_iff

/-- Pulling back along `δ b` the part from `δ b c'` on of a chain is the part from `c'` on of
the pulled-back chain. -/
lemma faceNerve_chainAfter (b : Fin (n + 3)) (c' : Fin (n + 2)) (hb0 : b.succAbove 0 = 0)
    (hbn : b.succAbove (Fin.last (n + 1)) = Fin.last (n + 2)) {m : ℕ}
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : ULift.up (b.succAbove c') ∈ (x.obj 0).I) :
    (faceNerve b rfl hbn).app _ (chainAfter (thickVertex (b.succAbove c')) x hx) =
      chainAfter (SimplicialThickening.mk (ULift.up c'))
        ((faceNerve b hb0 hbn).app _ x) hx := by
  refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
    (fun _ _ _ => pathHom_ext _ _)
  ext t
  exact and_congr_right fun _ => Fin.succAbove_le_succAbove_iff

/-- On chains avoiding `b` and passing through an inner `c ≠ b`, the map of the face `b` of the
horn is composition through `c` of the horn maps: the field `BoxData.faceMap_through`. -/
theorem faceMapOfHorn_through (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
    (o : Fin (n + 3) → C)
    (hobj : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
      (F j hj).obj (SimplicialThickening.mk (ULift.up k)) = o (j.succAbove k))
    (map : ∀ a b : Fin (n + 3), ¬ (a = 0 ∧ b = Fin.last (n + 2)) →
      (sHom (thickVertex.{v} a) (thickVertex b) ⟶ sHom (o a) (o b)))
    (hM : MapsOfFaces F o hobj map)
    (b c : Fin (n + 3)) (hb : b ≠ i) (hb0 : 0 < b) (hbn : b < Fin.last (n + 2)) (hc0 : 0 < c)
    (hcn : c < Fin.last (n + 2)) (hbc : b ≠ c) (m : ℕ)
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : x ∈ (faceOut b).obj _) (hx' : x ∈ (faceIn c).obj _) :
    (faceMapOfHorn F o hobj b hb hb0 hbn).app _ ⟨x, hx⟩ =
      (throughMap (thick0 (n + 2)) (thickVertex c) (thickLast (n + 2))
        (map 0 c (not_zero_last_of_lt 0 hcn))
        (map c (Fin.last (n + 2)) (not_zero_last_of_pos _ hc0))).app _ ⟨x, hx'⟩ := by
  obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hbc)
  have h0 := Fin.succAbove_ne_zero_zero hb0.ne'
  have hL := Fin.succAbove_ne_last_last hbn.ne
  have h₁ := hM b hb 0 c' 0 (b.succAbove c') h0 rfl (not_zero_last_of_lt 0 hcn) m
    (chainBefore (thickVertex (b.succAbove c')) x hx') (fun h => hx h.1)
  have h₂ := hM b hb c' (Fin.last (n + 1)) (b.succAbove c') (Fin.last (n + 2)) rfl hL
    (not_zero_last_of_pos _ hc0) m (chainAfter (thickVertex (b.succAbove c')) x hx')
    (fun h => hx h.1)
  rw [faceNerve_chainBefore b c' h0 hL x hx'] at h₁
  rw [faceNerve_chainAfter b c' h0 hL x hx'] at h₂
  have hyy := eComp_chainBefore_chainAfter (m := m) (SimplicialThickening.mk (ULift.up c'))
    ((faceNerve b h0 hL).app _ x) hx'
  have e₀ := (hobj b hb 0).trans (congrArg o h0)
  have e₂ := (hobj b hb _).trans (congrArg o hL)
  refine (congrArg (fun w => (sHomCast e₀ e₂).app _ (((F b hb).map _ _).app _ w))
    hyy.symm).trans ?_
  refine (congrArg (fun w => (sHomCast e₀ e₂).app _ w)
    (enrichedFunctor_map_comp_apply (F b hb) _ _ _ _ _)).trans ?_
  refine (sHomCast_app_eComp e₀ (hobj b hb c') e₂ _ _).trans ?_
  exact congrArg (fun w => (eComp SSet _ _ _).app _ w) (Prod.ext h₁.symm h₂.symm)

/-- The two ways around the codimension-two face `δ b ∘ δ (b' - 1) = δ b' ∘ δ b` (`b < b'`), on
vertices. -/
lemma succAbove_pred_castPred {b b' : Fin (n + 3)} (hbb' : b < b') (t : Fin (n + 1)) :
    b.succAbove ((b'.pred (Fin.ne_zero_of_lt hbb')).succAbove t) =
      b'.succAbove ((b.castPred (Fin.ne_last_of_lt hbb')).succAbove t) := by
  have H : b.castPred (Fin.ne_last_of_lt hbb') ≤ b'.pred (Fin.ne_zero_of_lt hbb') := by
    rw [Fin.le_iff_val_le_val, Fin.coe_castPred, Fin.val_pred]
    have := Fin.lt_def.1 hbb'
    omega
  have h := SimplexCategory.δ_comp_δ H
  rw [Fin.succ_pred, Fin.castSucc_castPred] at h
  exact (congrArg (fun f => f.toOrderHom t) h).symm

/-- On chains avoiding `b < b'`, the maps of the faces `b` and `b'` of a compatible horn agree:
they are both the common face `δ b ∘ δ (b' - 1)` followed by the simplicial functor there
(`facesAgree`). The field `BoxData.faceMap_agree`, for `b < b'`. -/
theorem faceMapOfHorn_agree_of_lt
    (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌)
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (o : Fin (n + 3) → C)
    (hobj : ∀ (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)),
      (F j hj).obj (SimplicialThickening.mk (ULift.up k)) = o (j.succAbove k))
    (b b' : Fin (n + 3)) (hb : b ≠ i) (hb0 : 0 < b) (hbn : b < Fin.last (n + 2)) (hb' : b' ≠ i)
    (hb0' : 0 < b') (hbn' : b' < Fin.last (n + 2)) (hbb' : b < b') (m : ℕ)
    (x : (sHom (thick0.{v} (n + 2)) (thickLast (n + 2))) _⦋m⦌)
    (hx : x ∈ (faceOut b).obj _) (hx' : x ∈ (faceOut b').obj _) :
    (faceMapOfHorn F o hobj b hb hb0 hbn).app _ ⟨x, hx⟩ =
      (faceMapOfHorn F o hobj b' hb' hb0' hbn').app _ ⟨x, hx'⟩ := by
  have hbv := Fin.lt_def.1 hbb'
  have hb0v := Fin.lt_def.1 hb0
  have hbnv := Fin.lt_def.1 hbn'
  simp only [Fin.val_zero, Fin.val_last] at hb0v hbnv
  have hq0 : b'.pred (Fin.ne_zero_of_lt hbb') ≠ 0 := by
    rw [Ne, Fin.ext_iff, Fin.val_pred, Fin.val_zero]
    omega
  have hqL : b'.pred (Fin.ne_zero_of_lt hbb') ≠ Fin.last (n + 1) := by
    rw [Ne, Fin.ext_iff, Fin.val_pred, Fin.val_last]
    omega
  have hr0 : b.castPred (Fin.ne_last_of_lt hbb') ≠ 0 := by
    rw [Ne, Fin.ext_iff, Fin.coe_castPred, Fin.val_zero]
    omega
  have hrL : b.castPred (Fin.ne_last_of_lt hbb') ≠ Fin.last (n + 1) := by
    rw [Ne, Fin.ext_iff, Fin.coe_castPred, Fin.val_last]
    omega
  have h0 := Fin.succAbove_ne_zero_zero hb0.ne'
  have hL := Fin.succAbove_ne_last_last hbn.ne
  have h0' := Fin.succAbove_ne_zero_zero hb0'.ne'
  have hL' := Fin.succAbove_ne_last_last hbn'.ne
  have hq0' := Fin.succAbove_ne_zero_zero hq0
  have hqL' := Fin.succAbove_ne_last_last hqL
  have hr0' := Fin.succAbove_ne_zero_zero hr0
  have hrL' := Fin.succAbove_ne_last_last hrL
  have hy : ULift.up (b'.pred (Fin.ne_zero_of_lt hbb')) ∉
      (((faceNerve b h0 hL).app _ x).obj (Fin.last m)).I := by
    change ULift.up (b.succAbove (b'.pred (Fin.ne_zero_of_lt hbb'))) ∉ (x.obj (Fin.last m)).I
    rw [Fin.succAbove_pred_of_lt _ _ hbb']
    exact hx'
  have hy' : ULift.up (b.castPred (Fin.ne_last_of_lt hbb')) ∉
      (((faceNerve b' h0' hL').app _ x).obj (Fin.last m)).I := by
    change ULift.up (b'.succAbove (b.castPred (Fin.ne_last_of_lt hbb'))) ∉ (x.obj (Fin.last m)).I
    rw [Fin.succAbove_castPred_of_lt _ _ hbb']
    exact hx
  have hz : (faceNerve (b'.pred (Fin.ne_zero_of_lt hbb')) hq0' hqL').app _
        ((faceNerve b h0 hL).app _ x) =
      (faceNerve (b.castPred (Fin.ne_last_of_lt hbb')) hr0' hrL').app _
        ((faceNerve b' h0' hL').app _ x) := by
    refine CategoryTheory.Functor.ext (fun k => SimplicialThickening.Path.ext ?_)
      (fun _ _ _ => pathHom_ext _ _)
    ext t
    exact Iff.of_eq (congrArg (fun s => ULift.up s ∈ (x.obj k).I)
      (succAbove_pred_castPred hbb' t.down))
  have hl := (congrArg (fun w => (sHomCast ((hobj b hb 0).trans (congrArg o h0))
      ((hobj b hb _).trans (congrArg o hL))).app _ (((F b hb).map _ _).app _ w))
      (push_faceNerve (b'.pred (Fin.ne_zero_of_lt hbb')) hq0' hqL' _ hy).symm).trans
    ((congrArg (fun w => (sHomCast ((hobj b hb 0).trans (congrArg o h0))
      ((hobj b hb _).trans (congrArg o hL))).app _ w)
      (enrichedFunctor_map_sHomCast (F b hb) _ _ _)).trans (sHomCast_app_sHomCast _ _ _ _ _))
  have hr := (congrArg (fun w => (sHomCast ((hobj b' hb' 0).trans (congrArg o h0'))
      ((hobj b' hb' _).trans (congrArg o hL'))).app _ (((F b' hb').map _ _).app _ w))
      (push_faceNerve (b.castPred (Fin.ne_last_of_lt hbb')) hr0' hrL' _ hy').symm).trans
    ((congrArg (fun w => (sHomCast ((hobj b' hb' 0).trans (congrArg o h0'))
      ((hobj b' hb' _).trans (congrArg o hL'))).app _ w)
      (enrichedFunctor_map_sHomCast (F b' hb') _ _ _)).trans (sHomCast_app_sHomCast _ _ _ _ _))
  refine hl.trans (Eq.trans ?_ hr.symm)
  rw [← hz]
  have key := enrichedFunctor_map_app_of_eq (facesAgree C F hF b b' hb hb' hbb')
    (SimplicialThickening.mk (ULift.up.{v} (0 : Fin (n + 1))))
    (SimplicialThickening.mk (ULift.up.{v} (Fin.last n)))
    ((faceNerve (b'.pred (Fin.ne_zero_of_lt hbb')) hq0' hqL').app _ ((faceNerve b h0 hL).app _ x))
  refine Eq.trans ?_ (congrArg (fun w => (sHomCast _ _).app _ w) key).symm
  exact (sHomCast_app_sHomCast _ _ _ _ _).symm

/-- The horn maps of a horn `F`: the objects `obj` (`exists_hornObj`), the maps on every
mapping space other than `Map(0, n + 2)`, compatible with composition and with every face of the
horn (`MapsOfFaces`). -/
structure HornMaps (F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌) where
  /-- The objects: the vertex `a` goes to `obj a`. -/
  obj : Fin (n + 3) → C
  obj_eq (j : Fin (n + 3)) (hj : j ≠ i) (k : Fin (n + 2)) :
    (F j hj).obj (SimplicialThickening.mk (ULift.up k)) = obj (j.succAbove k)
  /-- The maps on the mapping spaces other than `Map(0, n + 2)`. -/
  map (a b : Fin (n + 3)) : ¬ (a = 0 ∧ b = Fin.last (n + 2)) →
    (sHom (thickVertex.{v} a) (thickVertex b) ⟶ sHom (obj a) (obj b))
  map_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (h₁ h₂ h₃) :
    eComp SSet (thickVertex.{v} a) (thickVertex b) (thickVertex c) ≫ map a c h₃ =
      (map a b h₁ ⊗ₘ map b c h₂) ≫ eComp SSet (obj a) (obj b) (obj c)
  map_eq : MapsOfFaces F obj obj_eq map

/-- The data of the map on the open box, from a compatible horn and its horn maps. -/
noncomputable def HornMaps.boxData {F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌}
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (M : HornMaps F) :
    BoxData C n i where
  obj := M.obj
  map := M.map
  map_comp := M.map_comp
  faceMap := faceMapOfHorn F M.obj M.obj_eq
  faceMap_agree b b' hb hb0 hbn hb' hb0' hbn' m x hx hx' := by
    rcases lt_trichotomy b b' with h | rfl | h
    · exact faceMapOfHorn_agree_of_lt F hF M.obj M.obj_eq b b' hb hb0 hbn hb' hb0' hbn' h m x
        hx hx'
    · rfl
    · exact (faceMapOfHorn_agree_of_lt F hF M.obj M.obj_eq b' b hb' hb0' hbn' hb hb0 hbn h m x
        hx' hx).symm
  faceMap_through b c hb hb0 hbn hc0 hcn hbc m x hx hx' :=
    faceMapOfHorn_through F M.obj M.obj_eq M.map M.map_eq b c hb hb0 hbn hc0 hcn hbc m x hx hx'

/-- The map `Map_{ℭ[Λⁿᵢ]}(0, n) ⟶ Map_C(F 0, F n)` on the open box of a compatible inner horn
(HTT 1.1.5.10), given the horn maps. -/
noncomputable abbrev HornMaps.openBoxMap
    {F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌}
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (M : HornMaps F)
    (h0 : 0 < i) (hn : i < Fin.last (n + 2)) :
    (thickeningOpenBox.{v} i h0 hn : SSet.{v}) ⟶
      sHom (M.obj 0) (M.obj (Fin.last (n + 2))) :=
  (M.boxData hF).openBoxMap h0 hn

/-- The map on the open box extends to all of `Map(0, n + 2)` when the target is a Kan complex:
the extension step of HTT 1.1.5.10. -/
theorem HornMaps.exists_extension
    {F : ∀ j : Fin (n + 3), j ≠ i → (SimplicialNerve C) _⦋n + 1⦌}
    (hF : horn.IsCompatible (fun j hj => yonedaEquiv.symm (F j hj))) (M : HornMaps F)
    (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    [KanComplex (sHom (M.obj 0) (M.obj (Fin.last (n + 2))))] :
    ∃ g : sHom (thick0.{v} (n + 2)) (thickLast (n + 2)) ⟶
        sHom (M.obj 0) (M.obj (Fin.last (n + 2))),
      (thickeningOpenBox i h0 hn).ι ≫ g = M.openBoxMap hF h0 hn :=
  exists_extension_thickeningOpenBox i h0 hn _

end Canon.Models.CoherentNerve
