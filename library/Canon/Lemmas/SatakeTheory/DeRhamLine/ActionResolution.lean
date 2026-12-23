import Canon.Lemmas.DerivedGeometry.DG.ConnectionLifts
import Canon.Lemmas.SatakeTheory.DeRhamLine.ActionBase
import Canon.Lemmas.SatakeTheory.DeRhamLine.LayersComp

/-!
# Complexes with an action as modules with connection

Let `x` and `y` be elements of an algebra `A` over a field with `y x = x y + 1`, and `t` a
coordinate for a derivation `δ` of `R`.  A complex of `A`-modules `M` gives the cone of
`t ⊗ 1 - 1 ⊗ x` on `R ⊗ M` with the connection `δ ⊗ 1 + 1 ⊗ y`, and a complex of vector spaces its
constant connection.  This is functorial for the multilinear maps of the action.

## Main definitions

* `SatakeTheory.ActionEntry.resolved ht hxy e`: the module with connection of a member;
* `SatakeTheory.ActionTuple.resolution ht hxy`: the functor of tuples.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {A : Type u} [Ring A] [Algebra k A] {R : CommDGAlgCat.{u} k}
  {δ : DGDerivation R} {t : R.obj.carrier} (ht : DGDerivation.IsCoordinate δ t) {x y : A}
  (hxy : y * x = x * y + 1)

namespace ActionEntry

/-- The module with connection of a member of a tuple. -/
def resolved : ActionEntry k A → ConnectionModule δ
  | .inl V => constantConnection δ V
  | .inr K => ConnectionModule.cone (ConnectionModule.coordinateMap ht (operator_comm hxy K))

/-- It consists of one or two copies of the base change. -/
def layers : ∀ e : ActionEntry k A,
    Layers (ConnectionModule.extended R e.underlying) (resolved ht hxy e).toSemifree.toDGModule
  | .inl _ => Layers.refl _
  | .inr K => Layers.cone (ConnectionModule.toDGModuleHom
      (ConnectionModule.coordinateMap ht (operator_comm hxy K)))

variable {e : ActionEntry k A}

theorem layers_snd_of_left (h : e.isRight = false) : (layers ht hxy e).snd = 0 := by
  match e with
  | .inl _ => rfl
  | .inr _ => exact absurd h (by simp)

theorem layers_inr_of_left (h : e.isRight = false) : (layers ht hxy e).inr = 0 := by
  match e with
  | .inl _ => rfl
  | .inr _ => exact absurd h (by simp)

theorem layers_snd_inr (h : e.isRight) (u : (ConnectionModule.extended R e.underlying).carrier) :
    (layers ht hxy e).snd ((layers ht hxy e).inr u) = u := by
  match e with
  | .inl _ => exact absurd h (by simp)
  | .inr K => exact Layers.coneSnd_conePart _ _ _

theorem layers_map (h : e.isRight) (u : (ConnectionModule.extended R e.underlying).carrier) :
    (layers ht hxy e).map.toLinearMap u =
      t • u - (ConnectionModule.extendedHom R (operator x e)).toLinearMap u := by
  match e with
  | .inl _ => exact absurd h (by simp)
  | .inr _ => rfl

variable (e)

/-- The connection on the first part. -/
theorem layers_fst_del (u : (resolved ht hxy e).toSemifree.toDGModule.carrier) :
    (layers ht hxy e).fst ((resolved ht hxy e).del u) =
      (ConnectionModule.ofOperator δ (derivation y e)).del ((layers ht hxy e).fst u) := by
  match e with
  | .inl V => exact (ConnectionModule.ofOperator_zero_del δ u).symm
  | .inr K => exact SemifreeModule.coneTargetPart_conePair _ _

/-- The connection on the shifted part. -/
theorem layers_snd_del (u : (resolved ht hxy e).toSemifree.toDGModule.carrier) :
    (layers ht hxy e).snd ((resolved ht hxy e).del u) =
      (ConnectionModule.ofOperator δ (derivation y e)).del ((layers ht hxy e).snd u) := by
  match e with
  | .inl V => exact (map_zero (ConnectionModule.ofOperator δ (0 : V.toDGModule ⟶ _)).del).symm
  | .inr K => exact SemifreeModule.coneSourcePart_conePair _ _

/-- The connection of an element of the first part. -/
theorem layers_inl_del (u : (ConnectionModule.extended R e.underlying).carrier) :
    (resolved ht hxy e).del ((layers ht hxy e).inl u) =
      (layers ht hxy e).inl ((ConnectionModule.ofOperator δ (derivation y e)).del u) := by
  match e with
  | .inl V => exact (ConnectionModule.ofOperator_zero_del δ u).symm
  | .inr K =>
    let P := ConnectionModule.ofOperator δ (operator (k := k) y (.inr K))
    exact (ConnectionModule.coneDel_pair P u 0).trans
      (congrArg (ConnectionModule.pair P _) (map_zero (ConnectionModule.combDel P)))

/-- The connection of an element of the shifted part. -/
theorem layers_inr_del (u : (ConnectionModule.extended R e.underlying).carrier) :
    (resolved ht hxy e).del ((layers ht hxy e).inr u) =
      (layers ht hxy e).inr ((ConnectionModule.ofOperator δ (derivation y e)).del u) := by
  match e with
  | .inl V => exact map_zero (constantConnection δ V).del
  | .inr K =>
    let P := ConnectionModule.ofOperator δ (operator (k := k) y (.inr K))
    exact (ConnectionModule.coneDel_pair P 0 u).trans
      (congrArg (ConnectionModule.pair P · _) (map_zero (ConnectionModule.combDel P)))

end ActionEntry

namespace ActionTuple

/-- The modules with connection of the members of a tuple. -/
abbrev resolvedTuple (X : ActionTuple k A) : ConnectionTuples δ :=
  ⟨X.index, fun a => (X.obj a).resolved ht hxy⟩

variable {X Y Z : ActionTuple k A}

/-- A map of tuples of connections that is given by a map of the base changes, applied to both
parts. -/
structure IsConeMap
    (G : baseChangeTuple R ((toComplexes k A).obj X) ⟶ baseChangeTuple R ((toComplexes k A).obj Y))
    (H : resolvedTuple ht hxy X ⟶ resolvedTuple ht hxy Y) : Prop where
  indexHom : H.1.1.indexHom = G.1.indexHom
  maps : ∀ (j : Fin Y.index.card) z, (H.1.1.maps j).toFun z =
    Layers.coneValue (fun a => (X.obj a).layers ht hxy) ((Y.obj j).layers ht hxy)
      (fibre G.1.indexHom j) (G.1.maps j).toFun z

section Exists

variable {α : X.index ⟶ Y.index} {j : Fin Y.index.card}
  (g : MultilinearMap (𝟙 R.obj) (fun a => ConnectionModule.extended R (X.obj a).underlying)
    (fibre α j) (ConnectionModule.extended R (Y.obj j).underlying))
  (hop : ∀ z, g.toFun (fun a => applyHomog
      (ConnectionModule.extendedHom R ((X.obj a).operator x)) (z a)) =
    (ConnectionModule.extendedHom R ((Y.obj j).operator x)).toLinearMap (g.toFun z))
  {b : Fin X.index.card} (hb : b ∈ fibre α j)

include hop hb in
/-- The coordinates minus the action, applied to the only input that is a complex of `A`-modules. -/
theorem toFun_slot_layers_map (h : ∀ a ∈ fibre α j, a ≠ b → (X.obj a).isRight = false)
    (hX : (X.obj b).isRight) (hY : (Y.obj j).isRight)
    (z : ∀ a, (ConnectionModule.extended R (X.obj a).underlying).Homog) :
    g.toFun (DGModule.slot z b (applyHomog ((X.obj b).layers ht hxy).map (z b))) =
      ((Y.obj j).layers ht hxy).map.toLinearMap (g.toFun z) := by
  let n := (z b).degree
  have h₁ : t • (z b).val ∈ (ConnectionModule.extended R (X.obj b).underlying).deg n :=
    (ht.mul _).map_mem (z b).mem
  have h₂ := (ConnectionModule.extendedHom R ((X.obj b).operator x)).map_mem (z b).mem
  have e₁ : g.toFun (DGModule.slot z b ⟨n, _, h₁⟩) = t • g.toFun z := by
    refine Eq.trans ?_ ((g.map_smul' hb z t ht.mem).trans ?_)
    · exact congrArg (fun w => g.toFun (DGModule.slot z b w))
        (DGModule.Homog.ext (zero_add _).symm rfl)
    · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      rfl
  have e₂ : g.toFun (DGModule.slot z b ⟨n, _, h₂⟩) =
      (ConnectionModule.extendedHom R ((Y.obj j).operator x)).toLinearMap (g.toFun z) := by
    refine Eq.trans (g.congr' fun a ha => ?_) (hop z)
    rcases eq_or_ne a b with rfl | hab
    · exact Function.update_self (β := fun a =>
        (ConnectionModule.extended R (X.obj a).underlying).Homog) a _ z
    · rw [ActionEntry.operator_of_left x (h a ha hab), ConnectionModule.extendedHom_id]
      exact Function.update_of_ne (β := fun a =>
        (ConnectionModule.extended R (X.obj a).underlying).Homog) hab _ z
  refine Eq.trans ?_ (((g.inSlot hb z n).map_sub ⟨_, h₁⟩ ⟨_, h₂⟩).trans
    ((congrArg₂ (· - ·) e₁ e₂).trans (ActionEntry.layers_map ht hxy hY _).symm))
  exact congrArg (fun w => g.toFun (DGModule.slot z b w))
    (DGModule.Homog.ext rfl (ActionEntry.layers_map ht hxy hX _))

end Exists

/-- **The maps of an action extend** to the modules with connection. -/
theorem exists_isConeMap (F : X ⟶ Y) : ∃ H, IsConeMap ht hxy ((extension δ).map F) H := by
  have hop := extension_map_operator δ F x
  have hhor := isHorizontal_extension δ F y
  have hfib : ∀ j : Fin Y.index.card,
      fibre ((extension δ).map F).1.indexHom j = fibre F.1.indexHom j := fun j =>
    congrArg (fun α : X.index ⟶ Y.index => fibre α j)
      ((extension_map_indexHom δ F).trans (toComplexes_map_indexHom F))
  generalize (extension δ).map F = G at hop hhor hfib ⊢
  obtain ⟨⟨φ, α, g⟩, hφ⟩ := G
  obtain rfl : φ = 𝟙 R := hφ
  let g' : ∀ j : Fin Y.index.card, MultilinearMap (𝟙 R.obj)
    (fun a => ConnectionModule.extended R (X.obj a).underlying) (fibre α j)
      (ConnectionModule.extended R (Y.obj j).underlying) := g
  have hS : ∀ j : Fin Y.index.card, ∀ a ∈ fibre α j, ∀ b ∈ fibre α j, a ≠ b →
      ((X.obj a).layers ht hxy).snd = 0 ∨ ((X.obj b).layers ht hxy).snd = 0 :=
    fun j a ha b hb hab => (isRight_or F (hfib j ▸ ha) (hfib j ▸ hb) hab).imp
      (ActionEntry.layers_snd_of_left ht hxy) (ActionEntry.layers_snd_of_left ht hxy)
  have hψ : ∀ j : Fin Y.index.card, ∀ b ∈ fibre α j, ((X.obj b).layers ht hxy).snd = 0 ∨
      ∀ z : ∀ a, (ConnectionModule.extended R (X.obj a).underlying).Homog,
        (g' j).toFun (DGModule.slot z b ⟨(z b).degree,
          ((X.obj b).layers ht hxy).map.toLinearMap (z b).val,
          ((X.obj b).layers ht hxy).map.map_mem (z b).mem⟩) =
        ((Y.obj j).layers ht hxy).map.toLinearMap ((g' j).toFun z) := fun j b hb => by
    by_cases hX : (X.obj b).isRight
    · refine Or.inr (toFun_slot_layers_map ht hxy (g' j) (hop j) hb (fun a ha hab => ?_) hX ?_)
      · exact (isRight_or F (hfib j ▸ ha) (hfib j ▸ hb) hab).resolve_right (by rw [hX]; decide)
      · by_contra hY
        have h := isRight_of_left F (Bool.eq_false_of_not_eq_true hY) (hfib j ▸ hb)
        exact absurd (hX.symm.trans h) (by decide)
    · exact Or.inl (ActionEntry.layers_snd_of_left ht hxy (Bool.eq_false_of_not_eq_true hX))
  choose h hh using fun j => Layers.exists_multilinearMap (fun a => (X.obj a).layers ht hxy)
    ((Y.obj j).layers ht hxy) (g' j) (hS j) (hψ j)
  refine ⟨ConnectionTuples.homMk (X := resolvedTuple ht hxy X) (Y := resolvedTuple ht hxy Y) α h
    fun j z => ?_, rfl, hh⟩
  simp only [hh]
  exact Layers.coneValue_derive (fun a => (X.obj a).layers ht hxy) ((Y.obj j).layers ht hxy)
    (DP := fun a => (ConnectionModule.ofOperator δ ((X.obj a).derivation y)).del)
    (DQ := fun a => ((X.obj a).resolved ht hxy).del)
    (DY := (ConnectionModule.ofOperator δ ((Y.obj j).derivation y)).del)
    (fun a => (ConnectionModule.ofOperator δ ((X.obj a).derivation y)).del_mem)
    (fun a => ((X.obj a).resolved ht hxy).del_mem)
    (fun a => (X.obj a).layers_fst_del ht hxy) (fun a => (X.obj a).layers_snd_del ht hxy)
    ((Y.obj j).layers_inl_del ht hxy) ((Y.obj j).layers_inr_del ht hxy) (hhor j) z

variable {ht hxy}

/-- The map between the modules with connection is determined. -/
theorem IsConeMap.unique
    {G : baseChangeTuple R ((toComplexes k A).obj X) ⟶ baseChangeTuple R ((toComplexes k A).obj Y)}
    {H H' : resolvedTuple ht hxy X ⟶ resolvedTuple ht hxy Y} (h : IsConeMap ht hxy G H)
    (h' : IsConeMap ht hxy G H') : H = H' := by
  obtain ⟨α, f, hf, rfl⟩ := ConnectionTuples.exists_eq_homMk H
  obtain ⟨α', f', hf', rfl⟩ := ConnectionTuples.exists_eq_homMk H'
  obtain rfl : α = α' := h.indexHom.trans h'.indexHom.symm
  obtain rfl : f = f' := funext fun j =>
    DerivedGeometry.MultilinearMap.ext fun z => (h.maps j z).trans (h'.maps j z).symm
  rfl

/-- The identity. -/
theorem isConeMap_id (X : ActionTuple k A) :
    IsConeMap ht hxy (𝟙 (baseChangeTuple R ((toComplexes k A).obj X)))
      (𝟙 (resolvedTuple ht hxy X)) := by
  refine ⟨rfl, fun j z => ?_⟩
  have h0 : ∀ d : Fin X.index.card → ℤ, before ({j} : Finset (Fin X.index.card)) j d = 0 :=
    fun d => by simp [before]
  have h1 : (Layers.sndTuple (fun a => (X.obj a).layers ht hxy) z j j).val =
      ((X.obj j).layers ht hxy).snd (z j).val :=
    congrArg DGModule.Homog.val (Function.update_self (β := fun a =>
      (ConnectionModule.extended R (X.obj a).underlying).Homog) j _ _)
  have h2 : ∀ S : Finset (Fin X.index.card), S = {j} →
      Layers.sndSum (Y := ConnectionModule.extended R (X.obj j).underlying)
        (fun a => (X.obj a).layers ht hxy) S (fun w => (w j).val) z =
          ((X.obj j).layers ht hxy).snd (z j).val := by
    rintro S rfl
    refine (Finset.sum_singleton _ _).trans ?_
    rw [h0, Int.negOnePow_zero, Units.val_one, one_smul]
    exact h1
  exact (((X.obj j).layers ht hxy).inl_add_inr (z j).val).symm.trans
    (congrArg (((X.obj j).layers ht hxy).inl _ + ((X.obj j).layers ht hxy).inr ·)
      (h2 _ (ModuleTuple.fibre_id j)).symm)

/-- Composites. -/
theorem IsConeMap.comp
    {G : baseChangeTuple R ((toComplexes k A).obj X) ⟶ baseChangeTuple R ((toComplexes k A).obj Y)}
    {G' : baseChangeTuple R ((toComplexes k A).obj Y) ⟶ baseChangeTuple R ((toComplexes k A).obj Z)}
    (hG : ∀ j : Fin Y.index.card, (Y.obj j).isRight = false → ∀ a ∈ fibre G.1.indexHom j,
      (X.obj a).isRight = false)
    {H : resolvedTuple ht hxy X ⟶ resolvedTuple ht hxy Y}
    {H' : resolvedTuple ht hxy Y ⟶ resolvedTuple ht hxy Z} (h : IsConeMap ht hxy G H)
    (h' : IsConeMap ht hxy G' H') : IsConeMap ht hxy (G ≫ G') (H ≫ H') := by
  obtain ⟨⟨φ, α, g⟩, hφ⟩ := G
  obtain rfl : φ = 𝟙 R := hφ
  obtain ⟨⟨φ', β, g'⟩, hφ'⟩ := G'
  obtain rfl : φ' = 𝟙 R := hφ'
  obtain ⟨α', f, hf, rfl⟩ := ConnectionTuples.exists_eq_homMk H
  obtain rfl : α = α' := h.indexHom.symm
  obtain ⟨β', f', hf', rfl⟩ := ConnectionTuples.exists_eq_homMk H'
  obtain rfl : β = β' := h'.indexHom.symm
  refine ⟨rfl, fun l z => ?_⟩
  let g₁ : ∀ j : Fin Y.index.card, MultilinearMap (𝟙 R.obj)
    (fun a => ConnectionModule.extended R (X.obj a).underlying) (fibre α j)
      (ConnectionModule.extended R (Y.obj j).underlying) := g
  let g₂ : ∀ l : Fin Z.index.card, MultilinearMap (𝟙 R.obj)
    (fun j => ConnectionModule.extended R (Y.obj j).underlying) (fibre β l)
      (ConnectionModule.extended R (Z.obj l).underlying) := g'
  have hf' : (f' l).toFun = Layers.coneValue (fun j => (Y.obj j).layers ht hxy)
      ((Z.obj l).layers ht hxy) (fibre β l) (g₂ l).toFun := funext (h'.maps l)
  refine (congrArg (fun q => regroupValue f q (fibre (α ≫ β : X.index ⟶ Z.index) l) z) hf').trans
    (Layers.regroupValue_coneValue (fun a => (X.obj a).layers ht hxy)
      (fun j => (Y.obj j).layers ht hxy) ((Z.obj l).layers ht hxy) g₁ f
      (isPreimage_fibre α β l) (g₂ l).isGradedMultilinear h.maps (fun j _ w => ?_) z)
  by_cases hY : (Y.obj j).isRight
  · exact ActionEntry.layers_snd_inr ht hxy hY _
  · have h0 : Layers.sndSum (fun a => (X.obj a).layers ht hxy) (fibre α j) (g₁ j).toFun w = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      have hX := hG j (Bool.eq_false_of_not_eq_true hY) a ha
      have hz : ((X.obj a).layers ht hxy).snd (w a).val = 0 := by
        rw [ActionEntry.layers_snd_of_left ht hxy hX]
        rfl
      exact (congrArg _ (Layers.slot_zero (g₁ j) ha _ _ hz)).trans (smul_zero _)
    let L := (Y.obj j).layers ht hxy
    have h1 : L.snd (L.inr 0) = 0 := by rw [map_zero, map_zero]
    exact (congrArg (fun v => L.snd (L.inr v)) h0).trans (h1.trans h0.symm)

variable (ht hxy)

/-- **The modules with connection of a complex with an action**, as a functor of tuples. -/
def resolution : ActionTuple k A ⥤ ConnectionTuples δ where
  obj := resolvedTuple ht hxy
  map F := (exists_isConeMap ht hxy F).choose
  map_id X := (exists_isConeMap ht hxy (𝟙 X)).choose_spec.unique
    (((extension δ).map_id X).symm ▸ isConeMap_id X)
  map_comp {X Y Z} F G := by
    refine (exists_isConeMap ht hxy (F ≫ G)).choose_spec.unique ?_
    rw [(extension δ).map_comp F G]
    refine IsConeMap.comp (fun j hj a ha => isRight_of_left F hj ?_)
      (exists_isConeMap ht hxy F).choose_spec (exists_isConeMap ht hxy G).choose_spec
    exact congrArg (fun α : X.index ⟶ Y.index => fibre α j)
      ((extension_map_indexHom δ F).trans (toComplexes_map_indexHom F)) ▸ ha

theorem isConeMap_resolution (F : X ⟶ Y) :
    IsConeMap ht hxy ((extension δ).map F) ((resolution ht hxy).map F) :=
  (exists_isConeMap ht hxy F).choose_spec

end ActionTuple

end SatakeTheory
