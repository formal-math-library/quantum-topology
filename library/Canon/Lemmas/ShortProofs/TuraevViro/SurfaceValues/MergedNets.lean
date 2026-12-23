/-
Fixed coloured graphs with a band of 2-cells merged, naturally in the colours of the discs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandCombinatorics
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.NetEquivalence

/-!
# Merging a band, naturally in the colours of the discs

Erasing an edge between two ordinary 2-cells identifies the fixed coloured graphs naturally in
the colours of the discs.  So the band of a merge plan may be merged into one 2-cell without
changing the values of a decomposition as functors of these colours.

## Main results

* `ShortProofs.TuraevViroExtended.naturallyEquivalentNets_eraseEdge`: one edge.
* `ShortProofs.TuraevViroExtended.exists_merged_naturallyEquivalentNets`: a band.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision

universe w v u t s

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'}
  {o : Orientation M} {o' : Orientation M'} {base : F → D} {base' : F' → D'}

/-- The fixed graphs for equal boundary values. -/
def castNets {Y Y' : F → Option (Center C)} (h : Y = Y') :
    fixedNets k M o base Y ≃ₗ[k] fixedNets k M o base Y' :=
  h ▸ LinearEquiv.refl k _

omit [IsAlgClosed k] [IsSpherical C] [IsFusion k C] in
/-- The passage to equal boundary values composes the vertices with the identifications. -/
theorem coe_castNets {Y Y' : F → Option (Center C)} (h : Y = Y')
    (x : fixedNets k M o base Y) : (castNets h x).1 =
      extendedPrecomp (fun f => eqToHom (congrArg discSource (congrFun h f).symm)) x.1 := by
  subst h
  exact (LinearMap.congr_fun extendedPrecomp_id x.1).symm

omit [IsAlgClosed k] [IsSpherical C] in
/-- **The erasure of an edge between ordinary 2-cells is a natural identification.** -/
theorem naturallyEquivalentNets_eraseEdge {ι : D' → D} {d : D}
    (hc : EraseCompatible M M' ι d o o' base base') {S : Set F} (h₁ : M.face d ∈ S)
    (h₂ : M.face (M.flip d) ∈ S) {ψ : F' → F} (hψ : ∀ f', hc.1.faceMap (ψ f') = f') :
    NaturallyEquivalentNets k C M o base M' o' base' ψ S := by
  have hoff : ∀ f, f ∉ S → ψ (hc.1.faceMap f) = f := fun f hf =>
    ((hc.1.faceMap_eq_iff _ _).1 (hψ (hc.1.faceMap f))).resolve_right fun h =>
      hf (h.2.elim (fun e => e ▸ h₁) fun e => e ▸ h₂)
  have hmem : ∀ f, f ∈ S → ψ (hc.1.faceMap f) ∈ S := fun f hf => by
    rcases (hc.1.faceMap_eq_iff _ _).1 (hψ (hc.1.faceMap f)) with e | ⟨e | e, -⟩ <;> rw [e]
    exacts [hf, h₁, h₂]
  have hcast : ∀ Y : F → Option (Center C), (∀ f, Y f = none ↔ f ∈ S) →
      Y = fun f => Y (ψ (hc.1.faceMap f)) := fun Y hY => funext fun f => by
    by_cases hf : f ∈ S
    · rw [(hY f).2 hf, (hY _).2 (hmem f hf)]
    · rw [hoff f hf]
  have hnone : ∀ Y : F → Option (Center C), (∀ f, Y f = none ↔ f ∈ S) →
      Y (ψ (hc.1.faceMap (M.face d))) = none := fun Y hY => (hY _).2 (hmem _ h₁)
  refine ⟨fun Y hY => (castNets (hcast Y hY)).trans
    (((eraseEdgeNetEquiv k hc (Y' := fun f' => Y (ψ f')) (hnone Y hY)).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (map_fixedNets_of_equiv k _ hc.1.vertEquiv fun p X => ?_))),
    fun Y₁ Y₂ e₁ e₂ g hg hS x => ?_⟩
  · refine (eraseEdgeNetEquiv_comp_loops k hc (hnone Y hY) (loopAt (hc.1.vertEquiv p) X)).trans ?_
    congr 2
    funext v
    by_cases hv : v = p
    · subst hv
      rw [loopAt_of_eq rfl, loopAt_of_eq rfl]
    · rw [loopAt_of_ne (fun h => hv (hc.1.vertEquiv.injective h)), loopAt_of_ne hv]
  show extendedEraseEdgeNet k hc _ (castNets _ _).1 =
    extendedPrecomp _ (extendedEraseEdgeNet k hc _ (castNets _ _).1)
  rw [coe_castNets, coe_castNets]
  refine Eq.trans ?_ (LinearMap.congr_fun (extendedEraseEdgeNet_comp_extendedPrecomp k hc
    (hnone Y₁ e₁) (hnone Y₂ e₂) (fun f' => g (ψ f')) fun f' => hS (ψ f')) _)
  refine congrArg (extendedEraseEdgeNet k hc _) ?_
  refine (LinearMap.congr_fun (extendedPrecomp_comp _ g) x.1).trans
    ((congrArg (fun m => extendedPrecomp m x.1) (funext fun f => ?_)).trans
      (LinearMap.congr_fun (extendedPrecomp_comp _ _) x.1).symm)
  by_cases hf : f ∈ S
  · rw [hS f ((e₁ f).2 hf) ((e₂ f).2 hf),
      hS _ ((e₁ _).2 (hmem f hf)) ((e₂ _).2 (hmem f hf)), eqToHom_trans, eqToHom_trans]
  · have key : ∀ {a b : F} (e : a = b) (q₁ : discSource (Y₁ a) = discSource (Y₁ b))
        (q₂ : discSource (Y₂ a) = discSource (Y₂ b)),
        eqToHom q₂ ≫ g b = g a ≫ eqToHom q₁ := by
      intro a b e q₁ q₂
      subst e
      simp
    exact key (hoff f hf) _ _

variable {α : Type t} {J : Type s} {word : J → List α} {emb : α → D} {cell : J → F}

omit [IsAlgClosed k] [IsSpherical C] in
/-- **A band is merged naturally in the colours of the discs**, when its 2-cells are ordinary. -/
theorem exists_merged_naturallyEquivalentNets {L : List α} {P : MergePlan word L}
    (hP : P.IsBand M base emb cell) (hbase : ∀ f, M.face (base f) = f) {S : Set F}
    (hS : ∀ i ∈ P.faces, cell i ∈ S) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (ι₁ : D₁ → D) (f₁ : F₁) (keep₁ : F₁ → F)
      (em₁ : E₁ → E) (φ : F₁ → F),
      P.IsMerged M base emb cell M₁ base₁ ι₁ f₁ keep₁ em₁ ∧
        (∀ x y, M₁.vert x = M₁.vert y ↔ M.vert (ι₁ x) = M.vert (ι₁ y)) ∧
        (∀ x, o₁.1 x = o.1 (ι₁ x)) ∧ φ f₁ ∈ S ∧ (∀ f, f ≠ f₁ → φ f = keep₁ f) ∧
        NaturallyEquivalentNets k C M o base M₁ o₁ base₁ φ S := by
  induction P with
  | start j =>
    refine ⟨D, V, E, F, ‹_›, M, o, base, id, cell j, id, id, id, ?_, fun _ _ => Iff.rfl,
      fun _ => rfl, hS j (List.mem_singleton_self j), fun _ _ => rfl,
      naturallyEquivalentNets_reorient o S⟩
    exact
      { injective := Function.injective_id
        range_eq := by simp [MergePlan.spokes]
        flip_apply := fun _ => rfl
        edge_apply := fun _ => rfl
        face_base := hbase
        walk_merged := by rw [List.map_id]; exact (hP.walk_eq j).symm
        walk_kept := fun f _ => List.map_id _
        keep_ne := fun f hf i hi => by
          rw [List.mem_singleton.1 hi]
          exact hf }
  | turn L₁ L₂ P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, ι₁, f₁, keep₁, em₁, φ, h₁, hv, ho, hφ, hk, hN⟩ :=
      ih hP.of_turn hS
    obtain ⟨b, hb, hb'⟩ := h₁.exists_rotate (Q := P.turn L₁ L₂) rfl rfl
    refine ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, b, ι₁, f₁, keep₁, em₁, φ, hb, hv, ho, hφ, hk, ?_⟩
    exact hN.trans (naturallyEquivalentNets_rebase (φ ⁻¹' S)
      (fun f => (h₁.face_base f).trans (hb.face_base f).symm)
      fun f hf => (hb' f fun e => hf (by rw [e]; exact hφ)).symm)
  | merge j R₁ b R₂ hw P ih =>
    obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, ι₁, f₁, keep₁, em₁, φ, h₁, hv, ho, hφ, hk, hN⟩ :=
      ih hP.of_merge fun i hi => hS i (List.mem_cons_of_mem _ hi)
    obtain ⟨D₂, V₂, E₂, F₂, _, M₂, base₂', ι₂, f₂, keep₂, em₂, h₂, hv₂⟩ :=
      h₁.exists_merge hbase hP hv
    let o₂ : Orientation M₂ :=
      ⟨fun x => o.1 (ι₂ x), fun x => (congrArg o.1 (h₂.flip_apply x)).trans (o.2 _)⟩
    obtain ⟨ι', base₂, hc, -, hb₂, hnew, hold, -⟩ :=
      h₁.exists_eraseCompatible hbase hP hv h₂ ho (o' := o₂) fun _ => rfl
    obtain ⟨-, -, hne, hkeep, -⟩ := h₁.next_spoke hbase hP hv
    have hf₁ : M₁.face (base₁ f₁) ∈ φ ⁻¹' S := by rw [h₁.face_base]; exact hφ
    have hg₂ : M₁.face (M₁.flip (base₁ f₁)) ∈ φ ⁻¹' S := by
      rw [Set.mem_preimage, hk _ hne, hkeep]
      exact hS j List.mem_cons_self
    have hψ₂ : M₁.face (ι' (base₂' f₂)) = f₁ := by
      rw [hnew]
      exact ((M₁.face_eq_iff _ _).2 ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_def,
        Equiv.symm_apply_apply]⟩).trans (h₁.face_base f₁)
    refine ⟨D₂, V₂, E₂, F₂, ‹_›, M₂, o₂, base₂', ι₂, f₂, keep₂, em₂,
      fun f => φ (M₁.face (ι' (base₂' f))), h₂, hv₂, fun _ => rfl, ?_, fun f hf => ?_, ?_⟩
    · show φ (M₁.face (ι' (base₂' f₂))) ∈ S
      rw [hψ₂]
      exact hφ
    · exact (hk _ (hold f hf).2.1).trans (hold f hf).1
    · have h := hN.trans ((naturallyEquivalentNets_rebase (k := k) (C := C) (o := o₁)
        (base₁ := base₂) (φ ⁻¹' S) (fun g => (h₁.face_base g).trans (hc.face_base g).symm)
        fun g hg => (hb₂ g fun e => hg (by rw [e]; exact hg₂)).symm).trans
        (naturallyEquivalentNets_eraseEdge hc hf₁ hg₂ hc.faceMap_face_base'))
      exact h

end ShortProofs.TuraevViroExtended
