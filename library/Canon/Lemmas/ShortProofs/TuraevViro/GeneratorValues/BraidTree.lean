/-
The two trees of two edges to one branch on either side of its neighbour.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BraidWords

/-!
# The two trees of a braiding

A decomposition has an ordinary 2-cell that runs from `K` around the branch `b` to `L'` and
through `a`, and one that runs from `K'` through the edge `E` with the branch `c` to `L`: the
edges `K` and `L` reach `b` on either side of `c`.  Erasing the edge of `L` leaves a tree sphere
with the branches in the order `b`, `c`, `a`, erasing the edge of `K` one with the order `c`, `b`,
`a`.  The evaluations on the two trees differ by the braiding of the Drinfeld centre.

## Main results

* `walks_braid`: the sides of the two 2-cells.
* `evalGraph_crossed`, `evalGraph_uncrossed`: the two evaluations.
* `evalGraph_braid`: they differ by the braiding.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape

/-- A segment along a successor and what follows it, from a list of the darts. -/
theorem iterate_segment {ι : Type t} {σ s : ι → ι} {x y z : ι} {n m : ℕ} {W : List ι}
    (h : List.iterate σ x (n + (m + 1)) = List.iterate s y n ++ z :: W) :
    (∀ i < n, σ^[i] x = s^[i] y) ∧ σ^[n] x = z ∧ List.iterate σ (σ z) m = W := by
  rw [List.iterate_add] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  change σ^[n] x :: List.iterate σ (σ (σ^[n] x)) m = z :: _ at h₂
  obtain ⟨h₃, h₄⟩ := List.cons.inj h₂
  rw [h₃] at h₄
  exact ⟨fun i hi => iterate_eq_of_list_eq h₁ hi, h₃, h₄⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {X : E → C} {b c a : TreeShape} {K L U : D}

omit [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] in
/-- The sides of the 2-cell in front of the two edges and of the one behind them. -/
theorem walks_braid
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) K = b.len (a.len 0 + 1) + 1)
    (hL : b.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) = M.flip L)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip K) = c.len 2 + 2)
    (hU : (M.rot⁻¹ * M.flip) (M.flip K) = U)
    (hU' : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) = M.flip U)
    (hl : (M.rot⁻¹ * M.flip) (M.flip U) = L) :
    let s := ⇑(M.rot⁻¹ * M.flip)
    let Lb := List.iterate s (s K) (b.len 0)
    let Lc := List.iterate s (s U) (c.len 0)
    let La := List.iterate s (s (M.flip L)) (a.len 0)
    walk M K = K :: (Lb ++ M.flip L :: La) ∧
      List.iterate s (s K) (b.len (a.len 0 + 1)) = Lb ++ M.flip L :: La ∧
      walk M (M.flip L) = M.flip L :: (La ++ K :: Lb) ∧
      walk M (M.flip K) = M.flip K :: (U :: (Lc ++ [M.flip U]) ++ [L]) ∧
      walk M L = L :: M.flip K :: U :: (Lc ++ [M.flip U]) ∧ s L = M.flip K := by
  intro s Lb Lc La
  have hper : ∀ (m : ℕ) (x : D), Function.minimalPeriod s (s^[m] x) = Function.minimalPeriod s x :=
    fun m x => Function.minimalPeriod_apply_iterate
      ((M.rot⁻¹ * M.flip).injective.mem_periodicPts x) m
  have hW : List.iterate s (s K) (b.len (a.len 0 + 1)) = Lb ++ M.flip L :: La := by
    rw [b.iterate_branch, hL]
  have hsL' : s^[b.len 0 + 1] K = M.flip L :=
    (Function.iterate_succ_apply s _ K).trans ((b.iterate_len s 0 (s K)).trans hL)
  have hsK : s^[a.len 0] (s (M.flip L)) = K := by
    have h := Function.iterate_minimalPeriod (f := s) (x := K)
    rw [hn, b.len_eq_add, show b.len 0 + (a.len 0 + 1) + 1 = a.len 0 + 1 + (b.len 0 + 1) by omega,
      Function.iterate_add_apply, hsL', Function.iterate_succ_apply] at h
    exact h
  have hWc : List.iterate s (s U) (c.len 2) = Lc ++ [M.flip U, L] := by
    rw [c.iterate_branch 1, hU']
    exact congrArg (fun x => Lc ++ [M.flip U, x]) hl
  have hsU' : s^[c.len 0] (s U) = M.flip U := (c.iterate_len s 0 (s U)).trans hU'
  have hsl : s^[c.len 1 + 2] (M.flip K) = L := by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      show s (M.flip K) = U from hU, c.len_eq_add 1,
      Nat.add_comm (c.len 0), Function.iterate_add_apply, hsU']
    exact hl
  have hsLK : s L = M.flip K := by
    have h := Function.iterate_minimalPeriod (f := s) (x := M.flip K)
    rw [hm, c.len_eq_add 2, show c.len 0 + 2 + 2 = c.len 1 + 2 + 1 by rw [c.len_eq_add 1],
      Function.iterate_succ_apply', hsl] at h
    exact h
  refine ⟨?_, hW, ?_, ?_, ?_, hsLK⟩
  · rw [walk, hn]
    exact congrArg (K :: ·) hW
  · rw [walk, ← hsL', hper, hn, hsL', b.len_eq_add,
      show b.len 0 + (a.len 0 + 1) + 1 = (a.len 0 + (b.len 0 + 1)) + 1 by omega]
    change M.flip L :: List.iterate s (s (M.flip L)) _ = _
    rw [List.iterate_add, hsK]
    rfl
  · rw [walk, hm]
    change M.flip K :: s (M.flip K) :: List.iterate s (s (s (M.flip K))) (c.len 2) = _
    rw [show s (M.flip K) = U from hU, hWc]
    simp
  · rw [walk, ← hsl, hper, hm, hsl, c.len_eq_add 2,
      show c.len 0 + 2 + 2 = (c.len 0 + 1) + 1 + 1 + 1 by omega]
    change L :: s L :: s (s L) :: List.iterate s (s (s (s L))) (c.len 0 + 1) = _
    rw [hsLK, show s (M.flip K) = U from hU, List.iterate_add, hsU']
    rfl

variable {base : F → D} {Y : F → Option (Center C)}
  {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}

/-- **The tree with the branches crossed.** -/
theorem evalGraph_crossed {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {ι : D' → D} {o' : Orientation M'} {base' : F' → D'} {Y' : F' → Option (Center C)} {f₂ : F'}
    (hc : EraseCompatible M M' ι (M.flip K) o o' base base')
    (hY : Y' (hc.1.faceMap (M.face (M.flip K))) = none) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (h : IsTreeSphere M' base' Y' f₂ (spike c (spike b a)))
    (hf : hc.1.faceMap (M.face (M.flip K)) = f₂)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) K = b.len (a.len 0 + 1) + 1)
    (hL : b.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) = M.flip L)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip K) = c.len 2 + 2)
    (hU : (M.rot⁻¹ * M.flip) (M.flip K) = U)
    (hU' : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) = M.flip U)
    (hl : (M.rot⁻¹ * M.flip) (M.flip U) = L)
    (φ : 𝟙_ C ⟶ listObj (leg M o X) (K :: (List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) K) (b.len 0) ++ M.flip L :: List.iterate (⇑(M.rot⁻¹ * M.flip))
        ((M.rot⁻¹ * M.flip) (M.flip L)) (a.len 0))))
    {pφ : boundaryWord M o base X (M.face K) = _}
    (hφ : hollowVertex Y ψ (M.face K) ≫ eqToHom pφ = φ)
    (δ : 𝟙_ C ⟶ listObj (leg M o X) (M.flip K :: (U :: (List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) U) (c.len 0) ++ [M.flip U]) ++ [L])))
    {pδ : boundaryWord M o base X (M.face (M.flip K)) = _}
    (hδ : hollowVertex Y ψ (M.face (M.flip K)) ≫ eqToHom pδ = δ)
    (hw : (U :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) (c.len 0) ++
          [M.flip U]) ++ [L]) ++
        (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) (b.len 0) ++ M.flip L ::
          List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) (a.len 0)) =
      U :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) (c.len 0) ++
        M.flip U :: L :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) (b.len 0) ++
          M.flip L :: List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L))
            (a.len 0)))) :
    ∃ hb : c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) U) ⊗
        (b.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) K) ⊗
        a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip L))) = treeBlock M' base' Y' f₂ (spike c (spike b a)),
      evalGraph o' h (fun e => X (hc.1.edgeMap e))
          (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X (M.flip K))
            fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f) =
        (φ ≫ contractLeg (pairTo o X K (M.flip K)) δ ▷ _ ≫
            (appIso (leg M o X) (U :: (_ ++ [M.flip U]) ++ [L]) _).inv) ≫
          (castIso (leg M o X) hw).hom ≫ leg M o X U ◁ ((appIso (leg M o X) _ _).hom ≫
            listObj (leg M o X) (List.iterate (⇑(M.rot⁻¹ * M.flip))
                ((M.rot⁻¹ * M.flip) U) (c.len 0)) ◁ leg M o X (M.flip U) ◁ leg M o X L ◁
              (appIso (leg M o X) _ _).hom) ≫
          besideValue (leg M o X) (⇑(M.rot⁻¹ * M.flip))
            (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X)
            c b a U ((M.rot⁻¹ * M.flip) U) (M.flip U) L ((M.rot⁻¹ * M.flip) K) (M.flip L)
            ((M.rot⁻¹ * M.flip) (M.flip L)) ≫ eqToHom (congrArg (·.1) hb) := by
  revert φ pφ hφ δ pδ hδ hw
  obtain ⟨hwK, hW, -, hwk, -, -⟩ := walks_braid hn hL hm hU hU' hl
  set A := leg M o X
  set s := ⇑(M.rot⁻¹ * M.flip)
  set Lb := List.iterate s (s K) (b.len 0)
  set Lc := List.iterate s (s U) (c.len 0) with hLc
  set La := List.iterate s (s (M.flip L)) (a.len 0)
  intro φ pφ hφ δ pδ hδ hw
  have hx : ι (base' f₂) = (M.rot⁻¹ * M.flip) (M.flip K) := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M (M.flip K)).tail ++ (walk M (M.flip (M.flip K))).tail =
      U :: (Lc ++ M.flip U :: L :: (Lb ++ M.flip L :: La)) := by
    rw [hwk, M.flip_flip, hwK]
    simp
  have hN : ((walk M (M.flip K)).tail ++ (walk M (M.flip (M.flip K))).tail).length =
      c.len 0 + (b.len (a.len 0 + 1) + 1 + 1) + 1 := by
    rw [hT, ← hW, hLc]
    simp
  obtain ⟨hl₂, -⟩ := EraseCompatible.iterate_new_eq hc f₂ hx hσ hN
  rw [hT, show (M.rot⁻¹ * M.flip) (M.flip K) = U from hU] at hl₂
  change U :: List.iterate σ (σ U) (c.len 0 + (b.len (a.len 0 + 1) + 1 + 1)) =
    U :: (Lc ++ _) at hl₂
  obtain ⟨hsc, hcl, hrest⟩ := iterate_segment (List.cons.inj hl₂).2
  change σ (M.flip U) :: List.iterate σ (σ (σ (M.flip U))) (b.len (a.len 0 + 1)) = L :: _ at hrest
  obtain ⟨hσu, hrest⟩ := List.cons.inj hrest
  rw [hσu, ← hW] at hrest
  have hσL : σ L = s K := iterate_eq_of_list_eq hrest (m := 0) (by rw [b.len_eq_add]; omega)
  rw [hσL] at hrest
  obtain ⟨hsb, hbl, hsa⟩ := b.branch_steps (σ := σ) (s := s) (n := a.len 0)
    (fun i hi => iterate_eq_of_list_eq hrest hi)
  rw [hL] at hbl hsa
  rw [hbl] at hsa
  obtain ⟨hlw, hb, hval⟩ := TreeShape.value_beside (A := A) σ s
    (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X) c b a
    ((c.iterate_len σ 0 (σ U)).symm.trans hcl) hσu hσL hbl hsc hsb hsa
  have hb₁ := hx.trans hU
  obtain ⟨hl₀, hb₀, heval⟩ := evalGraph_erase hc hY h hf X
    (fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f)
    (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X (M.flip K))
      fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f)
    (fun f _ e => by rw [eqToHom_refl, Category.comp_id])
    Y hY' ψ (fun f _ _ => ⟨rfl, by rw [eqToHom_refl, Category.comp_id]⟩) σ hσ
  have hb' : (spike c (spike b a)).block σ (fun i => treeColour (Y (M.face (M.flip i))))
      (ι (base' f₂)) =
    (spike c (spike b a)).block σ (fun i => treeColour (Y (M.face (M.flip i)))) U :=
    congrArg _ hb₁
  refine ⟨hb.trans (hb'.symm.trans hb₀), heval.trans ?_⟩
  have hval' : ∀ (i : D) (hi : i = U) {W : C}
      (q : W = listObj A (List.iterate σ i ((spike c (spike b a)).len 0)))
      {Z : C} (q' : ((spike c (spike b a)).block σ (fun i => treeColour (Y (M.face (M.flip i))))
        i).1 = Z) (q'' : ((spike c (spike b a)).block σ
          (fun i => treeColour (Y (M.face (M.flip i)))) U).1 = Z),
      eqToHom q ≫ ((spike c (spike b a)).value σ (fun i => treeColour (Y (M.face (M.flip i))))
          (leafMate M o base Y X ψ) (pairTo o X) 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q' =
        eqToHom (q.trans (by rw [hi])) ≫
          ((spike c (spike b a)).value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o base Y X ψ) (pairTo o X) 0 U (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q'' := by
    intro i hi W q Z q' q''
    subst hi
    rfl
  refine (congrArg (fun m => _ ≫ _ ≫ m) (hval' _ hb₁ hl₀ _
    (congrArg (·.1) (hb'.symm.trans hb₀)))).trans ?_
  rw [hval]
  rw [extendedEraseVertex_eq_contract hc hY hY' ψ hx (u := M.flip K) (v := K) rfl (M.flip_flip K)
    (K₁ := U :: (Lc ++ [M.flip U]) ++ [L]) (K₂ := Lb ++ M.flip L :: La)
    (by rw [hwk]; rfl) (by rw [M.flip_flip, hwK]; rfl)
    (ev := pairTo o X K (M.flip K))
    (p := congrArg (fun d => leg M o X d ⊗ leg M o X (M.flip K)) (M.flip_flip K))
    (by rw [pairTo, dif_pos (M.flip_flip K).symm, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp])
    hδ (p₂ := (congrArg (boundaryWord M o base X)
      (congrArg M.face (M.flip_flip K))).trans pφ)
    (φ₂ := φ) ?_]
  · simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)
  · have key : ∀ (g g' : F) (he : g = g') {Z : C} (q : boundaryWord M o base X g = Z)
        (q' : boundaryWord M o base X g' = Z),
        hollowVertex Y ψ g ≫ eqToHom q = hollowVertex Y ψ g' ≫ eqToHom q' := by
      intro g g' he Z q q'
      subst he
      rfl
    rw [← hφ]
    exact key _ _ (congrArg M.face (M.flip_flip K)) _ _

/-- **The tree with the branches uncrossed.** -/
theorem evalGraph_uncrossed {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {ι : D' → D} {o' : Orientation M'} {baseB : F → D} {base' base'' : F' → D'}
    {Y' : F' → Option (Center C)} {f₁ : F'}
    (hc : EraseCompatible M M' ι L o o' baseB base')
    (hY : Y' (hc.1.faceMap (M.face L)) = none) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (h : IsTreeSphere M' base'' Y' f₁ (spike b (spike c a)))
    (hf : hc.1.faceMap (M.face L) = f₁) (hK : ι (base'' f₁) = K)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hb' : ∀ f, M'.face (base' f) = M'.face (base'' f))
    (hbY' : ∀ f, Y' f ≠ none → base' f = base'' f)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) K = b.len (a.len 0 + 1) + 1)
    (hL : b.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) = M.flip L)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip K) = c.len 2 + 2)
    (hU : (M.rot⁻¹ * M.flip) (M.flip K) = U)
    (hU' : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) = M.flip U)
    (hl : (M.rot⁻¹ * M.flip) (M.flip U) = L)
    (hbk : base (M.face (M.flip K)) = M.flip K) (hbK : base (M.face K) = K)
    (φ : 𝟙_ C ⟶ listObj (leg M o X) (K :: (List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) K) (b.len 0) ++ M.flip L :: List.iterate (⇑(M.rot⁻¹ * M.flip))
        ((M.rot⁻¹ * M.flip) (M.flip L)) (a.len 0))))
    {pφ : boundaryWord M o base X (M.face K) = _}
    (hφ : hollowVertex Y ψ (M.face K) ≫ eqToHom pφ = φ)
    (δ : 𝟙_ C ⟶ listObj (leg M o X) (M.flip K :: (U :: (List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) U) (c.len 0) ++ [M.flip U]) ++ [L])))
    {pδ : boundaryWord M o base X (M.face (M.flip K)) = _}
    (hδ : hollowVertex Y ψ (M.face (M.flip K)) ≫ eqToHom pδ = δ)
    (hw : (K :: List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) (b.len 0)) ++
        ((M.flip K :: U :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) (c.len 0) ++
            [M.flip U])) ++
          List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) (a.len 0)) =
      K :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) (b.len 0) ++ M.flip K ::
        U :: (List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) (c.len 0) ++ M.flip U ::
          List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) (a.len 0)))) :
    ∃ hb : b.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) K) ⊗
        (c.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) U) ⊗
        a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip L))) = treeBlock M' base'' Y' f₁ (spike b (spike c a)),
      evalGraph o' h (fun e => X (hc.1.edgeMap e))
          (fun f => discTurn M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f) (Y' f) (hbY' f)
            (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X L)
              (fun f => eqToHom (congrArg discSource (hY' f)) ≫
                discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) f)) =
        (φ ≫ (appIso (leg M o X) (K :: _) _).hom ≫
            listObj (leg M o X) (K :: List.iterate (⇑(M.rot⁻¹ * M.flip))
              ((M.rot⁻¹ * M.flip) K) (b.len 0)) ◁
              (contractLeg (bentPairing (pairTo o X L (M.flip L)))
                  (turnList (leg M o X) (K' := L :: M.flip K :: U :: (_ ++ [M.flip U]))
                    (M.flip K :: U :: (_ ++ [M.flip U])) [L] rfl rfl δ) ▷ _ ≫
                (appIso (leg M o X) (M.flip K :: U :: (_ ++ [M.flip U])) _).inv) ≫
            (appIso (leg M o X) (K :: _) _).inv) ≫
          (castIso (leg M o X) hw).hom ≫ leg M o X K ◁ ((appIso (leg M o X) _ _).hom ≫
            listObj (leg M o X) (List.iterate (⇑(M.rot⁻¹ * M.flip))
                ((M.rot⁻¹ * M.flip) K) (b.len 0)) ◁ leg M o X (M.flip K) ◁ leg M o X U ◁
              (appIso (leg M o X) _ _).hom) ≫
          besideValue (leg M o X) (⇑(M.rot⁻¹ * M.flip))
            (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X)
            b c a K ((M.rot⁻¹ * M.flip) K) (M.flip K) U ((M.rot⁻¹ * M.flip) U) (M.flip U)
            ((M.rot⁻¹ * M.flip) (M.flip L)) ≫ eqToHom (congrArg (·.1) hb) := by
  revert δ pδ hδ φ pφ hφ hw
  obtain ⟨hwK, -, hwl, hwk, hwL, hsLK⟩ := walks_braid hn hL hm hU hU' hl
  set s := ⇑(M.rot⁻¹ * M.flip)
  set A := leg M o X
  set Lb := List.iterate s (s K) (b.len 0) with hLb
  set Lc := List.iterate s (s U) (c.len 0) with hLc
  set La := List.iterate s (s (M.flip L)) (a.len 0) with hLa
  set SW := U :: (Lc ++ [M.flip U]) with hSW
  intro φ pφ hφ δ pδ hδ hw
  replace hsLK : s L = M.flip K := hsLK
  have hx : ι (base' f₁) = (M.rot⁻¹ * M.flip) L := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M L).tail ++ (walk M (M.flip L)).tail =
      (M.flip K :: U :: (Lc ++ [M.flip U])) ++ (La ++ K :: Lb) := by
    rw [hwL, hwl]
    rfl
  have hN : ((walk M L).tail ++ (walk M (M.flip L)).tail).length =
      c.len 0 + (a.len 0 + (b.len 0 + 1) + 1) + 1 + 1 := by
    rw [hT, hLa, hLb, hLc]
    simp
  obtain ⟨hl₁, hwrap⟩ := EraseCompatible.iterate_new_eq hc f₁ hx hσ hN
  rw [hT, show (M.rot⁻¹ * M.flip) L = M.flip K from hsLK] at hl₁
  rw [show (M.rot⁻¹ * M.flip) L = M.flip K from hsLK] at hwrap
  change M.flip K :: σ (M.flip K) :: List.iterate σ (σ (σ (M.flip K))) _ =
    M.flip K :: U :: ((Lc ++ [M.flip U]) ++ (La ++ K :: Lb)) at hl₁
  obtain ⟨-, hl₁⟩ := List.cons.inj hl₁
  obtain ⟨hσk, hl₁⟩ := List.cons.inj hl₁
  rw [hσk, List.append_assoc] at hl₁
  obtain ⟨hsc, hcl, hrest⟩ := iterate_segment (m := a.len 0 + (b.len 0 + 1)) hl₁
  obtain ⟨hsa, hK', hlb⟩ := iterate_segment (m := b.len 0) hrest
  have hsb : ∀ m < b.len 0, σ^[m] (σ K) = s^[m] (s K) := fun m hm' =>
    iterate_eq_of_list_eq hlb hm'
  have hl' : b.last σ (σ K) = M.flip K := by
    rw [show c.len 0 + (a.len 0 + (b.len 0 + 1) + 1) + 1 + 1 =
      (b.len 0 + 1) + (a.len 0 + ((c.len 0 + 1 + 1) + 1)) by omega,
      Function.iterate_add_apply σ (b.len 0 + 1), Function.iterate_add_apply σ (a.len 0),
      Function.iterate_succ_apply' σ (c.len 0 + 1 + 1), Function.iterate_succ_apply σ (c.len 0 + 1),
      hσk, Function.iterate_succ_apply σ (c.len 0), hcl, hK',
      Function.iterate_succ_apply σ (b.len 0), b.iterate_len] at hwrap
    exact hwrap
  have hσU : σ U = s U := by
    rcases Nat.eq_zero_or_pos (c.len 0) with h0 | h0
    · rw [h0] at hcl
      have := (c.iterate_len s 0 (s U)).trans hU'
      rw [h0] at this
      exact hcl.trans this.symm
    · exact hsc 0 h0
  have hcl' : c.last σ (s U) = M.flip U :=
    (congrArg (c.last σ) hσU.symm).trans ((c.iterate_len σ 0 (σ U)).symm.trans hcl)
  obtain ⟨hlw, hb, hval⟩ := TreeShape.value_beside (A := A) σ s
    (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X) b c a
    hl' hσk hσU hcl' hsb (fun m hm' => by rw [← hsc m hm', hσU]) hsa
  obtain ⟨hl₀, hb₀, heval⟩ := evalGraph_erase hc hY h hf X
    (fun f => eqToHom (congrArg discSource (hY' f)) ≫
      discTurn M A (hB f) (Y f) (hBY f) (ψ f))
    (fun f => discTurn M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f) (Y' f) (hbY' f)
      (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X L)
        (fun f => eqToHom (congrArg discSource (hY' f)) ≫
          discTurn M A (hB f) (Y f) (hBY f) (ψ f)) f))
    (fun f _ e => discTurn_of_side_eq _ e _ _ _ _)
    Y hY' ψ (fun f h₁ h₂ => ⟨hoff f h₁ h₂, congrArg (_ ≫ ·)
      (discTurn_of_side_eq _ (hoff f h₁ h₂) _ _ _ _)⟩) σ hσ
  have hb₂ : (spike b (spike c a)).block σ (fun i => treeColour (Y (M.face (M.flip i))))
      (ι (base'' f₁)) =
    (spike b (spike c a)).block σ (fun i => treeColour (Y (M.face (M.flip i)))) K :=
    congrArg _ hK
  refine ⟨hb.trans (hb₂.symm.trans hb₀), heval.trans ?_⟩
  have hval' : ∀ (i : D) (hi : i = K) {W : C}
      (q : W = listObj A (List.iterate σ i ((spike b (spike c a)).len 0)))
      {Z : C} (q' : ((spike b (spike c a)).block σ (fun i => treeColour (Y (M.face (M.flip i))))
        i).1 = Z) (q'' : ((spike b (spike c a)).block σ
          (fun i => treeColour (Y (M.face (M.flip i)))) K).1 = Z),
      eqToHom q ≫ ((spike b (spike c a)).value σ (fun i => treeColour (Y (M.face (M.flip i))))
          (leafMate M o base Y X ψ) (pairTo o X) 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q' =
        eqToHom (q.trans (by rw [hi])) ≫
          ((spike b (spike c a)).value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o base Y X ψ) (pairTo o X) 0 K (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q'' := by
    intro i hi W q Z q' q''
    subst hi
    rfl
  refine (congrArg (fun m => _ ≫ _ ≫ m) (hval' _ hK hl₀ _
    (congrArg (·.1) (hb₂.symm.trans hb₀)))).trans ?_
  rw [hval]
  have hgl : M.face (M.flip L) = M.face K := (mem_walk_iff M _ _).1 (by rw [hwK]; simp)
  have hgL : M.face L = M.face (M.flip K) := (mem_walk_iff M _ _).1 (by rw [hwk]; simp)
  have hLnone : Y (M.face L) = none := by rw [← hY', hY]
  have hlnone : Y (M.face (M.flip L)) = none := by rw [← hY', hc.faceMap_face_flip, hY]
  have key : ∀ (g g' : F) (_ : g = g') {Z : C} (q : boundaryWord M o base X g = Z)
      (q' : boundaryWord M o base X g' = Z),
      hollowVertex Y ψ g ≫ eqToHom q = hollowVertex Y ψ g' ≫ eqToHom q' := by
    intro g g' he Z q q'
    subst he
    rfl
  have hφ₂ := hollowVertex_discTurn (o := o) (X := X) (ψ := ψ) hB hBY hlnone
    (show walk M (base (M.face (M.flip L))) = (K :: Lb) ++ (M.flip L :: La) by
      rw [hgl, hbK, hwK]; rfl)
    (show walk M (baseB (M.face (M.flip L))) = (M.flip L :: La) ++ (K :: Lb) by
      rw [hc.2.2.2.1, hwl]; rfl)
    φ (p := (congrArg (boundaryWord M o base X) hgl).trans pφ)
    ((key _ _ hgl _ pφ).trans hφ)
  have hχ₂ := hollowVertex_discTurn (o := o) (X := X) (ψ := ψ) hB hBY hLnone
    (show walk M (base (M.face L)) = (M.flip K :: U :: (Lc ++ [M.flip U])) ++ [L] by
      rw [hgL, hbk, hwk]; rfl)
    (show walk M (baseB (M.face L)) = [L] ++ (M.flip K :: U :: (Lc ++ [M.flip U])) by
      rw [hc.2.2.1, hwL]; rfl)
    δ (p := (congrArg (boundaryWord M o base X) hgL).trans pδ)
    ((key _ _ hgL _ pδ).trans hδ)
  rw [discTurn_of_eq_none _ _ h.ordinary,
    extendedEraseVertex_eq_contract hc hY hY' (fun f => discTurn M A (hB f) (Y f) (hBY f) (ψ f))
      hx (u := L) (v := M.flip L) rfl rfl (K₁ := M.flip K :: U :: (Lc ++ [M.flip U]))
      (K₂ := La ++ K :: Lb)
      (by rw [hwL]; rfl) (by rw [hwl]; rfl) (ev := bentPairing (pairTo o X L (M.flip L))) (p := rfl)
      (by rw [eqToHom_refl, Category.id_comp]; exact legPairing_eq_bentPairing X L)
      hχ₂ hφ₂, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  set θ := contractLeg (bentPairing (pairTo o X L (M.flip L)))
    (turnList A (K' := L :: M.flip K :: SW) (M.flip K :: SW) [L] rfl rfl δ)
  have hins : turnList A (K :: Lb) (M.flip L :: La) rfl rfl φ ≫ θ ▷ listObj A (La ++ K :: Lb) ≫
      (appIso A (M.flip K :: SW) (La ++ K :: Lb)).inv =
      turnList A (K :: Lb) (M.flip L :: La) rfl rfl φ ≫
        (appIso A (M.flip L :: La) (K :: Lb)).hom ≫
          (θ ▷ listObj A La ≫ (appIso A (M.flip K :: SW) La).inv) ▷ listObj A (K :: Lb) ≫
            (appIso A ((M.flip K :: SW) ++ La) (K :: Lb)).inv ≫
              (castIso A (List.append_assoc (M.flip K :: SW) La (K :: Lb))).hom :=
    congrArg (_ ≫ ·) (appIso_inv_whiskerRight A (M.flip L) (M.flip K :: SW) La (K :: Lb) θ)
  rw [hins]
  have hwalk' : (walk M' (base'' f₁)).map ι = (K :: Lb) ++ ((M.flip K :: SW) ++ La) := by
    rw [h.word_eq, TreeShape.map_iterate _ σ ι (i := base'' f₁) (i' := K) fun m _ =>
      (Function.Semiconj.iterate_right (fun y => (hσ y).symm) m _).trans
        (congrArg σ^[m] hK), hlw]
    exact hw.symm
  have hwalk : (walk M' (base' f₁)).map ι = ((M.flip K :: SW) ++ La) ++ (K :: Lb) := by
    rw [hc.map_walk_new f₁ hx, hT, List.append_assoc]
  have hturn : ∀ {W : C} (χ'' : 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (hc.1.edgeMap e)) f₁)
      (χ' : 𝟙_ C ⟶ listObj A (((M.flip K :: SW) ++ La) ++ (K :: Lb))) (p q)
      (g : listObj A (K :: (Lb ++ M.flip K :: U :: (Lc ++ M.flip U :: La))) ⟶ W)
      (_ : χ'' = χ' ≫ eqToHom p),
      turnWalk M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f₁) χ'' ≫ eqToHom q ≫ g =
        turnList A ((M.flip K :: SW) ++ La) (K :: Lb) rfl rfl χ' ≫ (castIso A hw).hom ≫ g :=
      fun χ'' χ' p q g hχ => by
    rw [hχ, TuraevViro.Excision.turnWalk_of_map (α := D) (emb := id) (A := A) (B := A) (ι₁ := ι)
      hc.1.injective (fun _ => rfl)
      (fun x => leg_map hc.2.1 (fun y => congrArg X (hc.1.edgeMap_edge y)) x) (hb' f₁)
      (e := rfl) (e' := rfl) (by rw [hwalk, List.map_id]) (by rw [hwalk', List.map_id])
      χ' p ((congrArg (listObj A) hw).trans q.symm), Category.assoc, eqToHom_trans_assoc,
      castIso, eqToIso.hom]
  simp only [Category.assoc, castIso, eqToIso.hom, eqToHom_trans, eqToHom_trans_assoc]
  refine (congrArg (eqToHom _ ≫ ·) (hturn _
    (turnList A (K :: Lb) (M.flip L :: La) rfl rfl φ ≫
      (appIso A (M.flip L :: La) (K :: Lb)).hom ≫
      (θ ▷ listObj A La ≫ (appIso A (M.flip K :: SW) La).inv) ▷ listObj A (K :: Lb) ≫
        (appIso A ((M.flip K :: SW) ++ La) (K :: Lb)).inv) ?_ _ _ ?_)).trans ?_
  · exact ((congrArg (listObj A) (List.append_assoc (M.flip K :: SW) La (K :: Lb))).trans
      (congrArg (listObj A) hT).symm).trans
        (hc.listObj_new (fun b e => signed b (X e)) f₁ hx).symm
  · simp only [Category.assoc]
  · rw [turnList_comp_turnList]
    simp only [castIso, eqToIso.hom, Category.assoc]
    exact (congrArg (· ≫ _) (eqToHom_refl _ _)).trans (Category.id_comp _)

/-- **The evaluations on the two trees differ by the braiding.** -/
theorem evalGraph_braid {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {baseB : F → D}
    {base₁ base₁' : F₁ → D₁} {Y₁ : F₁ → Option (Center C)} {f₁ : F₁}
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D} {o₂ : Orientation M₂} {base₂ : F₂ → D₂}
    {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ L o o₁ baseB base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face L)) = none) (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f)
    (h₁ : IsTreeSphere M₁ base₁' Y₁ f₁ (spike b (spike c a)))
    (hf₁ : hc₁.1.faceMap (M.face L) = f₁) (hK : ι₁ (base₁' f₁) = K)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hb' : ∀ f, M₁.face (base₁ f) = M₁.face (base₁' f))
    (hbY' : ∀ f, Y₁ f ≠ none → base₁ f = base₁' f)
    (hc₂ : EraseCompatible M M₂ ι₂ (M.flip K) o o₂ base base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face (M.flip K))) = none)
    (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂ Y₂ f₂ (spike c (spike b a)))
    (hf₂ : hc₂.1.faceMap (M.face (M.flip K)) = f₂)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) K = b.len (a.len 0 + 1) + 1)
    (hL : b.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) K) = M.flip L)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip K) = c.len 2 + 2)
    (hU : (M.rot⁻¹ * M.flip) (M.flip K) = U)
    (hU' : c.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) U) = M.flip U)
    (hl : (M.rot⁻¹ * M.flip) (M.flip U) = L) :
    let z : D → Center C := fun i => treeColour (Y (M.face (M.flip i)))
    let B := b.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) K)
    let S := c.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) U)
    let A := a.block (⇑(M.rot⁻¹ * M.flip)) z ((M.rot⁻¹ * M.flip) (M.flip L))
    ∃ (e₁ : treeBlock M₁ base₁' Y₁ f₁ (spike b (spike c a)) = B ⊗ (S ⊗ A))
      (e₂ : S ⊗ (B ⊗ A) = treeBlock M₂ base₂ Y₂ f₂ (spike c (spike b a))),
      evalGraph o₂ h₂ (fun e => X (hc₂.1.edgeMap e))
          (extendedEraseVertex hc₂ hn₂ (fun b e => signed b (X e)) (legPairing o X (M.flip K))
            fun f => eqToHom (congrArg discSource (hY₂ f)) ≫ ψ f) =
        evalGraph o₁ h₁ (fun e => X (hc₁.1.edgeMap e))
            (fun f => discTurn M₁ (leg M₁ o₁ fun e => X (hc₁.1.edgeMap e)) (hb' f) (Y₁ f) (hbY' f)
              (extendedEraseVertex hc₁ hn₁ (fun b e => signed b (X e)) (legPairing o X L)
                (fun f => eqToHom (congrArg discSource (hY₁ f)) ≫
                  discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) f)) ≫
          (eqToHom e₁ ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom e₂).f := by
  intro z B S A
  have hbk : base (M.face (M.flip K)) = M.flip K := hc₂.2.2.1
  have hbK : base (M.face K) = K := by
    have := hc₂.2.2.2.1
    rwa [M.flip_flip] at this
  obtain ⟨hwK, -, -, hwk, -, -⟩ := walks_braid hn hL hm hU hU' hl
  set φ := hollowVertex Y ψ (M.face K) ≫
    eqToHom (congrArg (listObj (leg M o X)) ((congrArg (walk M) hbK).trans hwK)) with hφ
  set δ := hollowVertex Y ψ (M.face (M.flip K)) ≫
    eqToHom (congrArg (listObj (leg M o X)) ((congrArg (walk M) hbk).trans hwk)) with hδ
  obtain ⟨e₂, he₂⟩ := evalGraph_crossed hc₂ hn₂ hY₂ h₂ hf₂ hn hL hm hU hU' hl φ hφ.symm δ hδ.symm
    (by simp)
  obtain ⟨e₁, he₁⟩ := evalGraph_uncrossed hc₁ hn₁ hY₁ h₁ hf₁ hK hB hBY hoff hb' hbY' hn hL hm hU
    hU' hl hbk hbK φ hφ.symm δ hδ.symm (by simp)
  refine ⟨e₁.symm, e₂, ?_⟩
  have key := merged_braid (leg M o X) (⇑(M.rot⁻¹ * M.flip)) z (leafMate M o base Y X ψ)
    (pairTo o X) b c a K (M.flip K) L (M.flip L) U (M.flip U) ((M.rot⁻¹ * M.flip) K)
    ((M.rot⁻¹ * M.flip) U) ((M.rot⁻¹ * M.flip) (M.flip L)) φ δ (by simp) (by simp)
  rw [he₁, he₂]
  have hg : ∀ {S₁ S₂ : Center C} (p : S₁ = B ⊗ (S ⊗ A)) (q : S ⊗ (B ⊗ A) = S₂),
      (eqToHom p ≫ (α_ B S A).inv ≫ (β_ B S).hom ▷ A ≫ (α_ S B A).hom ≫ eqToHom q).f =
        eqToHom (congrArg (·.1) p) ≫ ((α_ B.1 S.1 A.1).inv ≫ (B.2.β S.1).hom ▷ A.1 ≫
          (α_ S.1 B.1 A.1).hom) ≫ eqToHom (congrArg (·.1) q) := by
    intro S₁ S₂ p q
    subst p q
    simp [Center.comp_f]
    exact (Category.id_comp _).symm
  have hfin : ∀ {W₀ W₁ W₂ W₃ V₁ V₂ V₃ Y₀ Y' Z₀ Z' : C} (l₀ : W₀ ⟶ W₁) (l₁ : W₁ ⟶ W₂)
      (l₂ : W₂ ⟶ W₃) (l₃ : W₃ ⟶ Z₀) (r₀ : W₀ ⟶ V₁) (r₁ : V₁ ⟶ V₂) (r₂ : V₂ ⟶ V₃) (r₃ : V₃ ⟶ Y₀)
      (g : Y₀ ⟶ Z₀) (p : Y₀ = Y') (p' : Y' = Y₀) (q : Z₀ = Z'),
      l₀ ≫ l₁ ≫ l₂ ≫ l₃ = (r₀ ≫ r₁ ≫ r₂ ≫ r₃) ≫ g →
        l₀ ≫ l₁ ≫ l₂ ≫ l₃ ≫ eqToHom q =
          (r₀ ≫ r₁ ≫ r₂ ≫ r₃ ≫ eqToHom p) ≫ eqToHom p' ≫ g ≫ eqToHom q := by
    intro W₀ W₁ W₂ W₃ V₁ V₂ V₃ Y₀ Y' Z₀ Z' l₀ l₁ l₂ l₃ r₀ r₁ r₂ r₃ g p p' q h
    subst p q
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact h
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hg e₁.symm e₂).symm)
  exact hfin _ _ _ _ _ _ _ _ _ _ _ _ key

end ShortProofs.TuraevViroExtended
