import Canon.Lemmas.CombinatorialMap.Components
import Canon.Lemmas.CombinatorialMap.Orientation
import Canon.Lemmas.CombinatorialMap.VertexInsertion
import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Reindex
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.StringNet.SplitEdgeSite
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The graph with a vertex in the middle of every edge

A new vertex of valency two in the middle of every edge of a combinatorial map cuts the edge into
its two halves. So the edges of the new map are the darts of the given one.

## Main definitions

* `Supplements.LevinWen.halved`: the map with the new vertices.

## Main results

* `Supplements.LevinWen.vertexWord_halved_inl`: the words at the old vertices do not change.
* `Supplements.LevinWen.finrank_vertexWord_halved_inr`: at a new vertex two equal labels leave a
  line of morphisms.
-/

universe v u t

open CombinatorialMapB CategoryTheory MonoidalCategory Autonomous TensorCat StringNet

namespace Supplements.LevinWen

variable {D V E F : Type t} [Finite D] (Γ : CombinatorialMapB D V E F)

/-- The map `Γ` with a new vertex in the middle of every edge. The half of an edge that starts with
the dart `h` is an edge of the new map. It has the dart `Sum.inl h`, which starts where `h` does,
and the dart `Sum.inr h`, which starts in the middle. -/
def halved : CombinatorialMapB (D ⊕ D) (V ⊕ E) D F where
  rot := Equiv.Perm.sumCongr Γ.rot Γ.flip
  flip := Equiv.sumComm D D
  vert := Sum.map Γ.vert Γ.edge
  edge := Sum.elim id id
  face := Sum.elim Γ.face fun h => Γ.face (Γ.flip h)
  flip_flip := by rintro (h | h) <;> rfl
  flip_ne := by rintro (h | h) <;> nofun
  vert_surjective := Γ.vert_surjective.sumMap Γ.edge_surjective
  edge_surjective h := ⟨Sum.inl h, rfl⟩
  face_surjective p := by
    obtain ⟨h, rfl⟩ := Γ.face_surjective p
    exact ⟨Sum.inl h, rfl⟩
  vert_eq_iff := by
    rintro (x | x) (y | y) <;>
      simp [sameCycle_sumCongr, Γ.vert_eq_iff, Γ.edge_eq_iff,
        sameCycle_iff_eq_or_eq_apply Γ.flip_flip]
  edge_eq_iff := by rintro (x | x) (y | y) <;> simp [eq_comm]
  face_eq_iff := by
    let φ := (Equiv.Perm.sumCongr Γ.rot Γ.flip)⁻¹ * Equiv.sumComm D D
    have hflip : ∀ h, Γ.flip⁻¹ h = Γ.flip h := fun h =>
      Equiv.Perm.inv_eq_iff_eq.2 (Γ.flip_flip h).symm
    have hl : ∀ h, φ (Sum.inl h) = Sum.inr (Γ.flip h) := fun h => congrArg Sum.inr (hflip h)
    have hr : ∀ h, φ (Sum.inr h) = Sum.inl (Γ.rot⁻¹ h) := fun h => rfl
    have hface : ∀ h, Γ.face (Γ.rot⁻¹ h) = Γ.face (Γ.flip h) := fun h =>
      ((Γ.face_eq_iff _ _).2 ⟨1, by simp [Γ.flip_flip]⟩).symm
    have key : ∀ x y, Γ.face x = Γ.face y → φ.SameCycle (Sum.inl x) (Sum.inl y) := by
      intro x y h
      refine Eq.mpr (congrFun (eq_of_sameCycle (o := fun x => φ.SameCycle (Sum.inl x))
        (fun d => funext fun z => propext ?_) ((Γ.face_eq_iff x y).1 h)) (Sum.inl y)) (.refl _ _)
      have h2 : φ (φ (Sum.inl d)) = Sum.inl ((Γ.rot⁻¹ * Γ.flip) d) := by rw [hl, hr]; rfl
      rw [← h2, Equiv.Perm.sameCycle_apply_left, Equiv.Perm.sameCycle_apply_left]
    have hinl : ∀ d, ∃ h, φ.SameCycle d (Sum.inl h) ∧
        Sum.elim Γ.face (fun h => Γ.face (Γ.flip h)) d = Γ.face h := by
      rintro (h | h)
      · exact ⟨h, .refl _ _, rfl⟩
      · exact ⟨Γ.rot⁻¹ h, ⟨1, by rw [zpow_one, hr]⟩, (hface h).symm⟩
    intro d d'
    refine ⟨fun h => ?_, fun h => eq_of_sameCycle (θ := φ) ?_ h⟩
    · obtain ⟨x, hx, hx'⟩ := hinl d
      obtain ⟨y, hy, hy'⟩ := hinl d'
      exact hx.trans ((key x y (hx'.symm.trans (h.trans hy'))).trans hy.symm)
    · rintro (h | h)
      · rw [hl]
        exact congrArg Γ.face (Γ.flip_flip h)
      · exact hface h

/-- The positive dart of an edge is positive and belongs to the edge. -/
theorem posDart_spec (o : Orientation Γ) (e : E) :
    o.1 (posDart Γ o e) = true ∧ Γ.edge (posDart Γ o e) = e := by
  obtain ⟨d, rfl⟩ := Γ.edge_surjective e
  cases h : o.1 d with
  | true => exact (posDart_edge_of_pos Γ o h).symm ▸ ⟨h, rfl⟩
  | false =>
    exact (posDart_edge_of_neg Γ o h).symm ▸ ⟨(o.2 d).trans (congrArg not h), Γ.edge_flip_eq d⟩

variable {Γ} (o : Orientation Γ.dual) (first : {a : V → D // ∀ v, Γ.vert (a v) = v})

/-- The halves of an edge are oriented like the edge. -/
def halvedOrientation : Orientation (halved Γ).dual :=
  ⟨Sum.elim o.1 fun h => !o.1 h, by rintro (h | h) <;> simp [dual, halved]⟩

/-- The first dart of an old vertex is the old one, and that of a new vertex belongs to the half of
the edge that starts with the positive dart. -/
noncomputable def halvedFirst : {a : V ⊕ E → D ⊕ D // ∀ v, (halved Γ).vert (a v) = v} :=
  ⟨Sum.map first.1 (posDart Γ.dual o), by
    rintro (v | e)
    · exact congrArg Sum.inl (first.2 v)
    · exact congrArg Sum.inr (posDart_spec Γ.dual o e).2⟩

/-- A dart of the halved map at an old vertex is a dart there. -/
def oldDart (v : V) : {h : D ⊕ D // (halved Γ).vert h = Sum.inl v} → {h : D // Γ.vert h = v}
  | ⟨Sum.inl h, hv⟩ => ⟨h, Sum.inl.inj hv⟩
  | ⟨Sum.inr _, hv⟩ => (Sum.inr_ne_inl hv).elim

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C]

omit [Linear ℂ C] in
/-- The word of an old vertex does not change. -/
theorem vertexWord_halved_inl (v : V) (x : {h : D // Γ.vert h = v} → SimpleClass C) :
    vertexWord C (halved Γ) (halvedOrientation o) (halvedFirst o first) (Sum.inl v)
      (x ∘ oldDart v) = vertexWord C Γ o first v x := by
  let φ : D → D ⊕ D := fun d => Sum.inr (Γ.flip d)
  have hbase : ∀ v, Γ.dual.face (Γ.flip (first.1 v)) = v := fun v =>
    (congrArg Γ.vert (Γ.flip_flip (first.1 v))).trans (first.2 v)
  have hnext : ∀ d, φ ((Γ.dual.rot⁻¹ * Γ.dual.flip) d) =
      ((halved Γ).dual.rot⁻¹ * (halved Γ).dual.flip) (φ d) := fun d =>
    congrArg Sum.inr (Γ.flip.apply_symm_apply _)
  have hfirst : φ (Γ.flip (first.1 v)) = (halved Γ).flip ((halvedFirst o first).1 (Sum.inl v)) :=
    congrArg Sum.inr (Γ.flip_flip _)
  have hn := FurtherTheory.StringNet.minimalPeriod_rename (M := Γ.dual) (M' := (halved Γ).dual)
    (base := fun v => Γ.flip (first.1 v))
    (base' := fun v => (halved Γ).flip ((halvedFirst o first).1 v)) (f := v) (f' := Sum.inl v) hbase
    (fun d _ => hnext d) (fun d d' _ _ h => Γ.flip.injective (Sum.inr_injective h)) hfirst
  unfold vertexWord walk
  rw [hn, ← hfirst]
  refine (FurtherTheory.StringNet.listObj_iterate_eq (p := fun _ => True) (fun _ _ => trivial)
    (fun d _ => hnext d) (fun d _ => ?_) _ trivial).symm
  by_cases h : Γ.vert (Γ.flip d) = v
  · refine (dif_pos h).trans (Eq.trans ?_ (dif_pos (congrArg Sum.inl h)).symm)
    have ho : (halvedOrientation o).1 (φ d) = o.1 d :=
      (congrArg not (o.2 d)).trans (Bool.not_not _)
    rw [ho]
    rfl
  · rw [dif_neg h, dif_neg fun h' : (halved Γ).vert ((halved Γ).flip (φ d)) = Sum.inl v =>
      h (Sum.inl_injective h')]

omit [Linear ℂ C] in
/-- At a new vertex the word is the product of the label of one half and the dual of that of the
other. -/
theorem exists_vertexWord_halved_inr (e : E)
    (x : {h : D ⊕ D // (halved Γ).vert h = Sum.inr e} → SimpleClass C) :
    ∃ h h', (∀ d, d = h ∨ d = h') ∧ vertexWord C (halved Γ) (halvedOrientation o)
      (halvedFirst o first) (Sum.inr e) x = (x h).out ⊗ ((x h').outᘁ ⊗ 𝟙_ C) := by
  let p := posDart Γ.dual o e
  obtain ⟨hp, he⟩ : o.1 p = true ∧ Γ.edge p = e := posDart_spec Γ.dual o e
  have he' : Γ.edge (Γ.flip p) = e := (Γ.edge_flip_eq p).trans he
  have hwalk : walk (halved Γ).dual ((halved Γ).flip ((halvedFirst o first).1 (Sum.inr e))) =
      [Sum.inl p, Sum.inl (Γ.flip p)] := by
    have hn : Function.minimalPeriod ((halved Γ).dual.rot⁻¹ * (halved Γ).dual.flip) (Sum.inl p) =
        2 := Function.minimalPeriod_eq_prime (congrArg Sum.inl (Γ.flip_flip p))
          fun h => Γ.flip_ne p (Sum.inl_injective h)
    change List.iterate _ (Sum.inl p) (Function.minimalPeriod _ (Sum.inl p)) = _
    rw [hn]
    rfl
  refine ⟨⟨Sum.inr p, congrArg Sum.inr he⟩, ⟨Sum.inr (Γ.flip p), congrArg Sum.inr he'⟩, ?_, ?_⟩
  · rintro ⟨d | d, hd⟩
    · cases hd
    · exact ((Γ.edge_eq_iff p d).1 (he.trans (Sum.inr_injective hd).symm)).imp
        (fun h => Subtype.ext (congrArg Sum.inr h)) fun h => Subtype.ext (congrArg Sum.inr h)
  · unfold vertexWord
    rw [hwalk]
    exact congrArg₂ (fun X Y => X ⊗ (Y ⊗ 𝟙_ C))
      ((dif_pos (congrArg Sum.inr he)).trans (congrArg (fun b => signed b _) hp))
      ((dif_pos (congrArg Sum.inr he')).trans
        (congrArg (fun b => signed b _) ((o.2 p).trans (congrArg not hp))))

/-- At a new vertex the space of morphisms for two equal labels is a line. -/
theorem finrank_vertexWord_halved_inr [IsFusion ℂ C] (e : E) (a : SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ vertexWord C (halved Γ) (halvedOrientation o)
      (halvedFirst o first) (Sum.inr e) fun _ => a) = 1 := by
  obtain ⟨h, h', -, hword⟩ := exists_vertexWord_halved_inr o first e fun _ => a
  rw [hword]
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  exact (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso a.out (ρ_ _))).finrank_eq.trans
    (finrank_unit_hom_tensor_dual (k := ℂ) a.out a.outᘁ)

/-- At a new vertex only two equal labels leave a morphism. -/
theorem eq_of_finrank_vertexWord_halved_inr_pos [IsFusion ℂ C] {e : E}
    {x : {h : D ⊕ D // (halved Γ).vert h = Sum.inr e} → SimpleClass C}
    (hx : 0 < Module.finrank ℂ (𝟙_ C ⟶ vertexWord C (halved Γ) (halvedOrientation o)
      (halvedFirst o first) (Sum.inr e) x)) (d d') : x d = x d' := by
  obtain ⟨h, h', hd, hword⟩ := exists_vertexWord_halved_inr o first e x
  have key : x h = x h' := by
    by_contra hne
    have := IsLocallyFinite.hasKernels ℂ C
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
    have : Subsingleton ((x h').out ⟶ (x h).out) := SimpleClass.homOrthogonal_out (Ne.symm hne)
    rw [hword, ← ((Linear.homCongr ℂ (λ_ (x h').out).symm (Iso.refl _)).trans
      ((Semisimple.tensorRightHomLinearEquiv (𝟙_ C) (x h').out ((x h').outᘁ) (x h).out).trans
        (Linear.homCongr ℂ (Iso.refl _) (whiskerLeftIso _ (ρ_ _).symm)))).finrank_eq,
      Module.finrank_zero_of_subsingleton] at hx
    exact hx.false
  rcases hd d with rfl | rfl <;> rcases hd d' with rfl | rfl
  exacts [rfl, key, key.symm, rfl]

end Supplements.LevinWen
