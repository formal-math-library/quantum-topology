/-
Evaluations on a tree at a 2-cell with two sides.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.DigonEvaluation

/-!
# Trees beside a 2-cell with two sides

When two edges bound a 2-cell by themselves and each of the two erasures is a tree sphere of one
shape read from corresponding sides, the evaluations of the two erasures agree.

## Main results

* `exists_evalTree_digon`: the statement.
-/

universe w v u' t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open TuraevViro.Excision (CellRelabel)

variable {k : Type w} [Field k] {C : Type u'} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]

omit [Preadditive C] [MonoidalPreadditive C] [RigidCategory C] [PivotalCategoryB C] in
/-- In a tree sphere a cell off the root has one side. -/
theorem IsTreeSphere.eq_base_of_ne {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
    {base : F → D} {Y : F → Option (Center C)} {f₀ : F} {T : TreeShape}
    (h : IsTreeSphere M base Y f₀ T) {f : F} (hf : f ≠ f₀) {x : D} (hx : M.face x = f) :
    x = base f := by
  obtain ⟨i, hi, e⟩ := h.covered f hf
  have hw := h.disc i hi
  rw [e] at hw
  have h₁ : x ∈ walk M (base f) := (mem_walk_iff M _ _).2 (by rw [hx, h.face_base])
  have h₂ : base f ∈ walk M (base f) := (mem_walk_iff M _ _).2 rfl
  rw [hw, List.mem_singleton] at h₁ h₂
  rw [h₁, h₂]

variable {D V E F D₀ V₀ E₀ F₀ D₂ V₂ E₂ F₂ : Type t} [Finite D] [Finite D₀] [Finite D₂]
  {K : CombinatorialMapB D V E F} {K₀ : CombinatorialMapB D₀ V₀ E₀ F₀}
  {K₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {i₀ : D₀ → D} {i₂ : D₂ → D} {L Q : D}
  {sK : Orientation K} {o₀ : Orientation K₀} {o₂ : Orientation K₂} {g gB : F → D}
  {g₀ c₁ : F₀ → D₀} {g₂ c₂ : F₂ → D₂} {U : F → Option (Center C)} {U₀ : F₀ → Option (Center C)}
  {U₂ : F₂ → Option (Center C)} {f₀ : F₀} {f₂ : F₂} {T : TreeShape}

open Classical in
/-- **The evaluations at a 2-cell with two sides agree.** -/
theorem exists_evalTree_digon (hc₀ : EraseCompatible K K₀ i₀ (K.flip L) sK o₀ g g₀)
    (hn₀ : U₀ (hc₀.1.faceMap (K.face (K.flip L))) = none)
    (hU₀ : ∀ f, U₀ (hc₀.1.faceMap f) = U f)
    (hf₁ : hc₀.1.faceMap (K.face (K.flip L)) = f₀)
    (hc₂ : EraseCompatible K K₂ i₂ Q sK o₂ gB g₂)
    (hn₂ : U₂ (hc₂.1.faceMap (K.face Q)) = none) (hU₂ : ∀ f, U₂ (hc₂.1.faceMap f) = U f)
    (hf₂ : hc₂.1.faceMap (K.face Q) = f₂)
    (hgB : ∀ f, K.face (g f) = K.face (gB f)) (hgY : ∀ f, U f ≠ none → g f = gB f)
    (hoff : ∀ f, f ≠ K.face Q → f ≠ K.face (K.flip Q) → g f = gB f)
    (hΔ : walk K (K.flip L) = [K.flip L, Q]) (hs : sK.1 L = sK.1 Q)
    (hface : K.face (K.flip Q) = K.face L)
    (g₁T : IsTreeSphere K₀ c₁ U₀ f₀ T)
    (hc₁ : ∀ f, K₀.face (g₀ f) = K₀.face (c₁ f)) (hcY₁ : ∀ f, U₀ f ≠ none → g₀ f = c₁ f)
    (g₂T : IsTreeSphere K₂ c₂ U₂ f₂ T)
    (hc₂' : ∀ f, K₂.face (g₂ f) = K₂.face (c₂ f)) (hcY₂ : ∀ f, U₂ f ≠ none → g₂ f = c₂ f)
    (hroot : i₂ (c₂ f₂) = if i₀ (c₁ f₀) = Q then L
      else if i₀ (c₁ f₀) = K.flip Q then K.flip L else i₀ (c₁ f₀)) :
    ∃ e : treeBlock K₂ c₂ U₂ f₂ T = treeBlock K₀ c₁ U₀ f₀ T,
      ∀ x : extendedSpace k C K sK g U,
        evalTree k o₀ g₁T (extendedRebase k o₀ hc₁ hcY₁ (extendedEraseEdgeNet k hc₀ hn₀
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₀ f))) x))) =
          evalTree k o₂ g₂T (extendedRebase k o₂ hc₂' hcY₂ (extendedEraseEdgeNet k hc₂ hn₂
            (extendedPrecomp (fun f => eqToHom (congrArg discSource (hU₂ f)))
              (extendedRebase k sK hgB hgY x)))) ≫ eqToHom (congrArg (·.1) e) := by
  obtain ⟨R, hR⟩ := exists_cellRelabel_digon hc₀.1 hc₂.1 hΔ
  obtain ⟨hfm, hZ, ho, hold⟩ := cells_digon hc₀ hc₂ hΔ hs hface hU₀ hU₂ hoff R hR
  have hQ : K.face Q = K.face (K.flip L) := (mem_walk_iff K _ _).1 (by rw [hΔ]; simp)
  have hRf : R.face f₀ = f₂ := by
    rw [← hf₁, hfm, ← hf₂]
    exact congrArg hc₂.1.faceMap hQ.symm
  have hb : ∀ f, R.dart (g₀ f) = R.dart (g₀ (R.face.symm (R.face f))) := fun f => by
    rw [Equiv.symm_apply_apply]
  have h' : ∀ f, K₂.face (g₂ f) = K₂.face (R.dart (g₀ (R.face.symm f))) := fun f => by
    rw [hc₂.2.2.2.2.1, ← R.map_face, hc₀.2.2.2.2.1, Equiv.apply_symm_apply]
  have hY' : ∀ f, U₂ f ≠ none → g₂ f = R.dart (g₀ (R.face.symm f)) := fun f hf =>
    hold f fun e => hf (by rw [e, hn₂])
  have hcR : ∀ f, R.dart (c₁ f) = c₂ (R.face f) := fun f => by
    by_cases e : f = f₀
    · rw [e, hRf]
      exact hc₂.1.injective ((hR _).trans hroot.symm)
    · exact g₂T.eq_base_of_ne (fun h => e (R.face.injective (h.trans hRf.symm)))
        (by rw [← R.map_face, g₁T.face_base])
  refine ⟨treeBlock_relabel R hcR hZ hRf, fun x => ?_⟩
  rw [evalTree_relabelNet R hZ ho hcR g₁T g₂T hRf]
  refine congrArg (fun z => evalTree k o₂ g₂T z ≫ _) ?_
  rw [relabelNet_extendedRebase R hZ ho hb hcR hc₁ hcY₁
    (fun f => ((R.map_face _).symm.trans (congrArg R.face ((hc₁ _).trans (g₁T.face_base _)))).trans
      ((Equiv.apply_symm_apply R.face f).trans (g₂T.face_base f).symm))
    (fun f hf => by rw [hcY₁ _ (fun h => hf (by rw [← R.face.apply_symm_apply f, ← hZ, h])), hcR,
      Equiv.apply_symm_apply]),
    ← rebase_erase_eq_relabelNet_of_digon hc₀ hn₀ hU₀ hc₂ hn₂ hU₂ hgB hgY R h' hY' hZ ho k hΔ hs
      hface hoff hR hb x, extendedRebase_trans]

end ShortProofs.TuraevViroExtended
