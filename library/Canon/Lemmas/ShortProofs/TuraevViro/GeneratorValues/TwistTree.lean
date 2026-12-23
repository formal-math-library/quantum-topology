/-
The two trees of an edge wound once more around a branch and the evaluation of string nets.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorTree
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TwistWords
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeIso

/-!
# The two trees of a twist

A decomposition has an ordinary 2-cell that runs from `L` around the branch `a` to `Q'` and one
that runs from `L'` around the branch `r` to `Q`, so the edge of `Q` is the edge of `L` wound
once more around `a`.  Erasing either edge leaves a tree sphere with one edge around `a`.  The
evaluations on the two trees differ by the inverse twist of the branch.

## Main results

* `evalGraph_straight`, `evalGraph_wound`: the two evaluations.
* `evalGraph_twist`: they differ by the inverse twist.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet TreeShape
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

/-- Two segments along a successor, from a list of the darts. -/
theorem iterate_segments {ι : Type t} {σ s : ι → ι} {x y z w : ι} {n m : ℕ}
    (h : List.iterate σ x (n + (m + 1)) = List.iterate s y n ++ z :: List.iterate s w m) :
    (∀ i < n, σ^[i] x = s^[i] y) ∧ σ^[n] x = z ∧ ∀ i < m, σ^[i] (σ z) = s^[i] w := by
  rw [List.iterate_add] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  change σ^[n] x :: List.iterate σ (σ (σ^[n] x)) m = z :: _ at h₂
  obtain ⟨h₃, h₄⟩ := List.cons.inj h₂
  rw [h₃] at h₄
  exact ⟨fun i hi => iterate_eq_of_list_eq h₁ hi, h₃, fun i hi => iterate_eq_of_list_eq h₄ hi⟩

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RigidCategory C]
  [PivotalCategoryB C] {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {o : Orientation M} {X : E → C} {a r : TreeShape} {L Q : D}

/-- The sides of a 2-cell that runs from a dart around a branch to the last side. -/
theorem walk_of_branch {T : TreeShape} {d e : D}
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d = T.len 1 + 1)
    (he : T.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) = e) :
    walk M d = (d :: List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) (T.len 0)) ++ [e] ∧
      (M.rot⁻¹ * M.flip) e = d ∧
      walk M e = e :: d :: List.iterate (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) d) (T.len 0) := by
  set s := ⇑(M.rot⁻¹ * M.flip)
  have h₁ : List.iterate s (s d) (T.len 1) = List.iterate s (s d) (T.len 0) ++ [e] := by
    rw [T.iterate_branch 0, he]
    rfl
  have hse : s^[T.len 0 + 1] d = e :=
    (Function.iterate_succ_apply s _ d).trans ((T.iterate_len s 0 (s d)).trans he)
  have hed : s e = d := by
    rw [← hse, ← Function.iterate_succ_apply' s]
    have := Function.iterate_minimalPeriod (f := s) (x := d)
    rwa [hn, T.len_eq_add 1] at this
  refine ⟨?_, hed, ?_⟩
  · rw [walk, hn]
    exact congrArg (d :: ·) h₁
  · have hp : Function.minimalPeriod s e = T.len 1 + 1 := by
      rw [← hse, Function.minimalPeriod_apply_iterate
        ((M.rot⁻¹ * M.flip).injective.mem_periodicPts d), hn]
    rw [walk, hp, T.len_eq_add 1]
    change e :: List.iterate s (s e) (T.len 0 + 1) = _
    rw [hed]
    rfl

variable {base : F → D} {Y : F → Option (Center C)}
  {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base X f}

/-- **The tree with the straight edge.** -/
theorem evalGraph_straight {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {ι : D' → D} {o' : Orientation M'} {baseB : F → D} {base' : F' → D'}
    {Y' : F' → Option (Center C)} {f₁ : F'}
    (hc : EraseCompatible M M' ι (M.flip Q) o o' baseB base')
    (hY : Y' (hc.1.faceMap (M.face (M.flip Q))) = none) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (h : IsTreeSphere M' base' Y' f₁ (spike a r))
    (hf : hc.1.faceMap (M.face (M.flip Q)) = f₁)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len 1 + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip L) = r.len 1 + 1)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) = Q)
    (hbL : base (M.face L) = L) (hbl : base (M.face (M.flip L)) = M.flip L)
    (φ : 𝟙_ C ⟶ listObj (leg M o X) ((L :: List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) L) (a.len 0)) ++ [M.flip Q]))
    {pφ : boundaryWord M o base X (M.face L) = _}
    (hφ : hollowVertex Y ψ (M.face L) ≫ eqToHom pφ = φ)
    (δ : 𝟙_ C ⟶ listObj (leg M o X) ((M.flip L :: List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) (M.flip L)) (r.len 0)) ++ [Q]))
    {pδ : boundaryWord M o base X (M.face (M.flip L)) = _}
    (hδ : hollowVertex Y ψ (M.face (M.flip L)) ≫ eqToHom pδ = δ) :
    ∃ hb : a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) L) ⊗
        r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip L)) = treeBlock M' base' Y' f₁ (spike a r),
      evalGraph o' h (fun e => X (hc.1.edgeMap e))
          (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X (M.flip Q))
            fun f => eqToHom (congrArg discSource (hY' f)) ≫
              discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) =
        ((turnList (leg M o X) (K' := Q :: M.flip L :: _) (M.flip L :: _) [Q] rfl rfl δ ≫
            contractLeg (pairTo o X Q (M.flip Q))
              (turnList (leg M o X) (K' := M.flip Q :: L :: _) (L :: _) [M.flip Q] rfl rfl φ) ▷ _ ≫
            (appIso (leg M o X) (L :: _) (M.flip L :: _)).inv) ≫
          leg M o X L ◁ ((appIso (leg M o X) _ _).hom ≫
            ((a.value (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
                (leafMate M o base Y X ψ) (pairTo o X) 0 ((M.rot⁻¹ * M.flip) L) (G := 𝟙_ C)
                (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ leg M o X (M.flip L) ◁
              (r.value (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
                (leafMate M o base Y X ψ) (pairTo o X) 0 ((M.rot⁻¹ * M.flip) (M.flip L))
                (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom))) ≫
          crossPair _ (pairTo o X L (M.flip L)) _) ≫ eqToHom (congrArg (·.1) hb) := by
  revert φ pφ hφ δ pδ hδ
  obtain ⟨hwL, hqL, hwq⟩ := walk_of_branch hn hQ
  obtain ⟨hwl, -, hwQ⟩ := walk_of_branch hm hP
  set A := leg M o X
  set s := ⇑(M.rot⁻¹ * M.flip)
  set La := List.iterate s (s L) (a.len 0) with hLa
  set Lr := List.iterate s (s (M.flip L)) (r.len 0) with hLr
  intro φ pφ hφ δ pδ hδ
  have hx : ι (base' f₁) = (M.rot⁻¹ * M.flip) (M.flip Q) := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M (M.flip Q)).tail ++ (walk M (M.flip (M.flip Q))).tail =
      L :: (La ++ M.flip L :: Lr) := by
    rw [hwq, M.flip_flip, hwQ]
    rfl
  have hN : ((walk M (M.flip Q)).tail ++ (walk M (M.flip (M.flip Q))).tail).length =
      a.len 0 + (r.len 0 + 1) + 1 := by
    rw [hT, hLa, hLr]
    simp
  obtain ⟨hl₁, -⟩ := EraseCompatible.iterate_new_eq hc f₁ hx hσ hN
  rw [hT, show (M.rot⁻¹ * M.flip) (M.flip Q) = L from hqL] at hl₁
  change L :: List.iterate σ (σ L) (a.len 0 + (r.len 0 + 1)) = L :: (La ++ _) at hl₁
  obtain ⟨hsa, hl, hsr⟩ := iterate_segments (List.cons.inj hl₁).2
  obtain ⟨hw, hb, hval⟩ := TreeShape.value_spike_branches A σ s
    (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X) a r
    ((a.iterate_len σ 0 (σ L)).symm.trans hl) hsa hsr
  have hgL : M.face (M.flip Q) = M.face L := (mem_walk_iff M _ _).1 (by rw [hwL]; simp)
  have hgl : M.face Q = M.face (M.flip L) := (mem_walk_iff M _ _).1 (by rw [hwl]; simp)
  obtain ⟨hl₀, hb₀, heval⟩ := evalGraph_erase hc hY h hf X
    (fun f => eqToHom (congrArg discSource (hY' f)) ≫ discTurn M A (hB f) (Y f) (hBY f) (ψ f))
    (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X (M.flip Q))
      fun f => eqToHom (congrArg discSource (hY' f)) ≫ discTurn M A (hB f) (Y f) (hBY f) (ψ f))
    (fun f _ e => by rw [eqToHom_refl, Category.comp_id])
    Y hY' ψ (fun f h₁ h₂ => by
      rw [hgL] at h₁
      rw [M.flip_flip, hgl] at h₂
      exact ⟨hoff f h₁ h₂,
        congrArg (_ ≫ ·) (discTurn_of_side_eq _ (hoff f h₁ h₂) _ _ _ _)⟩) σ hσ
  have hb₁ := hx.trans hqL
  have hb' : (spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) (ι (base' f₁)) =
      (spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) L :=
    congrArg _ hb₁
  refine ⟨hb.trans (hb'.symm.trans hb₀), heval.trans ?_⟩
  have hval' : ∀ (i : D) (hi : i = L) {W : C}
      (q : W = listObj A (List.iterate σ i ((spike a r).len 0)))
      {Z : C} (q' : ((spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) i).1 = Z)
      (q'' : ((spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) L).1 = Z),
      eqToHom q ≫ ((spike a r).value σ (fun i => treeColour (Y (M.face (M.flip i))))
          (leafMate M o base Y X ψ) (pairTo o X) 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q' =
        eqToHom (q.trans (by rw [hi])) ≫
          ((spike a r).value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o base Y X ψ) (pairTo o X) 0 L (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q'' := by
    intro i hi W q Z q' q''
    subst hi
    rfl
  refine (congrArg (fun m => _ ≫ _ ≫ m) (hval' _ hb₁ hl₀ _
    (congrArg (·.1) (hb'.symm.trans hb₀)))).trans ?_
  rw [hval]
  have hLnone : Y (M.face (M.flip Q)) = none := by rw [← hY', hY]
  have hlnone : Y (M.face Q) = none := by
    rw [← hY', (congrArg (fun d => hc.1.faceMap (M.face d)) (M.flip_flip Q)).symm.trans
      hc.faceMap_face_flip, hY]
  have key : ∀ (g g' : F) (_ : g = g') {Z : C} (q : boundaryWord M o base X g = Z)
      (q' : boundaryWord M o base X g' = Z),
      hollowVertex Y ψ g ≫ eqToHom q = hollowVertex Y ψ g' ≫ eqToHom q' := by
    intro g g' he Z q q'
    subst he
    rfl
  have hbB : baseB (M.face (M.flip Q)) = M.flip Q := hc.2.2.1
  have hbB' : baseB (M.face Q) = Q := by
    have := hc.2.2.2.1
    rwa [M.flip_flip] at this
  have hφ₁ := hollowVertex_discTurn (o := o) (X := X) (ψ := ψ) hB hBY hLnone
    (show walk M (base (M.face (M.flip Q))) = (L :: La) ++ [M.flip Q] by rw [hgL, hbL, hwL])
    (show walk M (baseB (M.face (M.flip Q))) = [M.flip Q] ++ (L :: La) by rw [hbB, hwq]; rfl)
    φ (p := (congrArg (boundaryWord M o base X) hgL).trans pφ) ((key _ _ hgL _ pφ).trans hφ)
  have hφ₂ := hollowVertex_discTurn (o := o) (X := X) (ψ := ψ) hB hBY hlnone
    (show walk M (base (M.face Q)) = (M.flip L :: Lr) ++ [Q] by rw [hgl, hbl, hwl])
    (show walk M (baseB (M.face Q)) = [Q] ++ (M.flip L :: Lr) by rw [hbB', hwQ]; rfl)
    δ (p := (congrArg (boundaryWord M o base X) hgl).trans pδ) ((key _ _ hgl _ pδ).trans hδ)
  have key' : ∀ (g g' : F) (_ : g = g') {Z : C} (q : boundaryWord M o baseB X g = Z)
      (q' : boundaryWord M o baseB X g' = Z),
      hollowVertex Y (fun f => discTurn M A (hB f) (Y f) (hBY f) (ψ f)) g ≫ eqToHom q =
        hollowVertex Y (fun f => discTurn M A (hB f) (Y f) (hBY f) (ψ f)) g' ≫ eqToHom q' := by
    intro g g' he Z q q'
    subst he
    rfl
  rw [extendedEraseVertex_eq_contract hc hY hY' (fun f => discTurn M A (hB f) (Y f) (hBY f) (ψ f))
    hx (u := M.flip Q) (v := Q) rfl (M.flip_flip Q) (K₁ := L :: La) (K₂ := M.flip L :: Lr)
    (by rw [hwq]; rfl) (by rw [M.flip_flip, hwQ]; rfl) (ev := pairTo o X Q (M.flip Q))
    (p := congrArg (fun d => leg M o X d ⊗ leg M o X (M.flip Q)) (M.flip_flip Q))
    (by rw [pairTo, dif_pos (M.flip_flip Q).symm, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp])
    hφ₁ (p₂ := (congrArg (boundaryWord M o baseB X) (congrArg M.face (M.flip_flip Q))).trans
      (congrArg (listObj A) ((congrArg (walk M) hbB').trans hwQ)))
    ((key' _ _ (congrArg M.face (M.flip_flip Q)) _ _).trans hφ₂)]
  simp only [castIso, eqToIso.hom, Category.assoc, eqToHom_trans_assoc]
  refine (congrArg (· ≫ _) (eqToHom_refl _ _)).trans ((Category.id_comp _).trans ?_)
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_))
  refine (congrArg (· ≫ _) (eqToHom_refl _ _)).trans ((Category.id_comp _).trans ?_)
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (eqToHom_trans _ _))

/-- **The tree with the wound edge.** -/
theorem evalGraph_wound {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {ι : D' → D} {o' : Orientation M'} {base' base'' : F' → D'}
    {Y' : F' → Option (Center C)} {f₂ : F'}
    (hc : EraseCompatible M M' ι L o o' base base')
    (hY : Y' (hc.1.faceMap (M.face L)) = none) (hY' : ∀ f, Y' (hc.1.faceMap f) = Y f)
    (h : IsTreeSphere M' base'' Y' f₂ (spike a r))
    (hf : hc.1.faceMap (M.face L) = f₂) (hQ' : ι (base'' f₂) = Q)
    (hb' : ∀ f, M'.face (base' f) = M'.face (base'' f))
    (hbY' : ∀ f, Y' f ≠ none → base' f = base'' f)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len 1 + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip L) = r.len 1 + 1)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) = Q)
    (φ : 𝟙_ C ⟶ listObj (leg M o X) ((L :: List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) L) (a.len 0)) ++ [M.flip Q]))
    {pφ : boundaryWord M o base X (M.face L) = _}
    (hφ : hollowVertex Y ψ (M.face L) ≫ eqToHom pφ = φ)
    (δ : 𝟙_ C ⟶ listObj (leg M o X) ((M.flip L :: List.iterate (⇑(M.rot⁻¹ * M.flip))
      ((M.rot⁻¹ * M.flip) (M.flip L)) (r.len 0)) ++ [Q]))
    {pδ : boundaryWord M o base X (M.face (M.flip L)) = _}
    (hδ : hollowVertex Y ψ (M.face (M.flip L)) ≫ eqToHom pδ = δ) :
    ∃ hb : a.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) L) ⊗
        r.block (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
          ((M.rot⁻¹ * M.flip) (M.flip L)) = treeBlock M' base'' Y' f₂ (spike a r),
      evalGraph o' h (fun e => X (hc.1.edgeMap e))
          (fun f => discTurn M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f) (Y' f) (hbY' f)
            (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X L)
              (fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f) f)) =
        (turnList (leg M o X) ((_ ++ [M.flip Q]) ++ _) [Q] (by simp [List.append_assoc]) rfl
            (δ ≫ contractLeg (bentPairing (pairTo o X L (M.flip L))) φ ▷ _ ≫
              (appIso (leg M o X) (_ ++ [M.flip Q]) (_ ++ [Q])).inv) ≫
          leg M o X Q ◁ ((castIso (leg M o X) (List.append_assoc _ [M.flip Q] _)).hom ≫
            (appIso (leg M o X) _ (M.flip Q :: _)).hom ≫
            ((a.value (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
                (leafMate M o base Y X ψ) (pairTo o X) 0 ((M.rot⁻¹ * M.flip) L) (G := 𝟙_ C)
                (𝟙 _) ≫ (ρ_ _).hom) ⊗ₘ leg M o X (M.flip Q) ◁
              (r.value (⇑(M.rot⁻¹ * M.flip)) (fun i => treeColour (Y (M.face (M.flip i))))
                (leafMate M o base Y X ψ) (pairTo o X) 0 ((M.rot⁻¹ * M.flip) (M.flip L))
                (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom))) ≫
          crossPair _ (pairTo o X Q (M.flip Q)) _) ≫ eqToHom (congrArg (·.1) hb) := by
  revert φ pφ hφ δ pδ hδ
  obtain ⟨hwL, -, -⟩ := walk_of_branch hn hQ
  obtain ⟨hwl, hQl, -⟩ := walk_of_branch hm hP
  set A := leg M o X
  set s := ⇑(M.rot⁻¹ * M.flip)
  set La := List.iterate s (s L) (a.len 0) with hLa
  set Lr := List.iterate s (s (M.flip L)) (r.len 0) with hLr
  intro φ pφ hφ δ pδ hδ
  have hx : ι (base' f₂) = (M.rot⁻¹ * M.flip) L := hf ▸ hc.new_faceMap
  obtain ⟨σ, hσ⟩ : ∃ σ : D → D, ∀ x, σ (ι x) = ι ((M'.rot⁻¹ * M'.flip) x) :=
    ⟨Function.extend ι (fun x => ι ((M'.rot⁻¹ * M'.flip) x)) id,
      fun x => hc.1.injective.extend_apply _ _ x⟩
  have hT : (walk M L).tail ++ (walk M (M.flip L)).tail = (La ++ [M.flip Q]) ++ (Lr ++ [Q]) := by
    rw [hwL, hwl]
    rfl
  have hr₁ : List.iterate s (s (M.flip L)) (r.len 0 + 1) = Lr ++ [Q] := by
    rw [List.iterate_add, r.iterate_len s 0, hLr]
    exact congrArg (_ ++ [·]) hP
  have hN : ((walk M L).tail ++ (walk M (M.flip L)).tail).length =
      a.len 0 + (r.len 0 + 1 + 1) := by
    rw [hT, hLa, hLr]
    simp
  obtain ⟨hl₂, hwrap⟩ := EraseCompatible.iterate_new_eq hc f₂ hx hσ hN
  rw [hT, List.append_assoc, ← hr₁] at hl₂
  change List.iterate σ (s L) _ = List.iterate s (s L) (a.len 0) ++ M.flip Q :: _ at hl₂
  change σ^[_] (s L) = s L at hwrap
  obtain ⟨hsa, hl, hsr'⟩ := iterate_segments hl₂
  have hσQ : σ Q = s L := by
    have hlast : σ^[r.len 0] (σ (M.flip Q)) = Q := by
      rw [hsr' _ (Nat.lt_succ_self _), r.iterate_len s 0]
      exact hP
    rw [show a.len 0 + (r.len 0 + 1 + 1) = r.len 0 + 1 + 1 + a.len 0 by omega,
      Function.iterate_add_apply, hl, Function.iterate_succ_apply', Function.iterate_succ_apply,
      hlast] at hwrap
    exact hwrap
  have hsa' : ∀ m < a.len 0, σ^[m] (σ Q) = s^[m] (s L) := fun m hm => by
    rw [hσQ]
    exact hsa m hm
  obtain ⟨hw, hb, hval⟩ := TreeShape.value_spike_branches A σ s
    (fun i => treeColour (Y (M.face (M.flip i)))) (leafMate M o base Y X ψ) (pairTo o X) a r
    (show a.last σ (σ Q) = M.flip Q by rw [hσQ]; exact (a.iterate_len σ 0 (s L)).symm.trans hl)
    hsa' (fun m hm => hsr' m (Nat.lt_succ_of_lt hm))
  obtain ⟨hl₀, hb₀, heval⟩ := evalGraph_erase hc hY h hf X
    (fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f)
    (fun f => discTurn M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f) (Y' f) (hbY' f)
      (extendedEraseVertex hc hY (fun b e => signed b (X e)) (legPairing o X L)
        (fun f => eqToHom (congrArg discSource (hY' f)) ≫ ψ f) f))
    (fun f _ e => discTurn_of_side_eq _ e _ _ _ _)
    Y hY' ψ (fun f _ _ => ⟨rfl, by rw [eqToHom_refl, Category.comp_id]⟩) σ hσ
  have hb₂ : (spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) (ι (base'' f₂)) =
      (spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) Q :=
    congrArg _ hQ'
  refine ⟨hb.trans (hb₂.symm.trans hb₀), heval.trans ?_⟩
  have hval' : ∀ (i : D) (hi : i = Q) {W : C}
      (q : W = listObj A (List.iterate σ i ((spike a r).len 0)))
      {Z : C} (q' : ((spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) i).1 = Z)
      (q'' : ((spike a r).block σ (fun i => treeColour (Y (M.face (M.flip i)))) Q).1 = Z),
      eqToHom q ≫ ((spike a r).value σ (fun i => treeColour (Y (M.face (M.flip i))))
          (leafMate M o base Y X ψ) (pairTo o X) 0 i (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q' =
        eqToHom (q.trans (by rw [hi])) ≫
          ((spike a r).value σ (fun i => treeColour (Y (M.face (M.flip i))))
            (leafMate M o base Y X ψ) (pairTo o X) 0 Q (G := 𝟙_ C) (𝟙 _) ≫ (ρ_ _).hom) ≫
          eqToHom q'' := by
    intro i hi W q Z q' q''
    subst hi
    rfl
  refine (congrArg (fun m => _ ≫ _ ≫ m) (hval' _ hQ' hl₀ _
    (congrArg (·.1) (hb₂.symm.trans hb₀)))).trans ?_
  rw [hval]
  have hφ₁ : hollowVertex Y ψ (M.face L) ≫ eqToHom pφ = φ := hφ
  rw [discTurn_of_eq_none _ _ h.ordinary,
    extendedEraseVertex_eq_contract hc hY hY' ψ hx (u := L) (v := M.flip L) rfl rfl
      (K₁ := La ++ [M.flip Q]) (K₂ := Lr ++ [Q]) (by rw [hwL]; rfl) (by rw [hwl]; rfl)
      (ev := bentPairing (pairTo o X L (M.flip L))) (p := rfl)
      (by rw [eqToHom_refl, Category.id_comp]; exact legPairing_eq_bentPairing X L)
      hφ₁ hδ, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  set θ := contractLeg (bentPairing (pairTo o X L (M.flip L))) φ
  set e₁ : (La ++ [M.flip Q]) ++ (Lr ++ [Q]) = ((La ++ [M.flip Q]) ++ Lr) ++ [Q] :=
    (List.append_assoc _ _ _).symm
  have hwalk' : (walk M' (base'' f₂)).map ι = [Q] ++ ((La ++ [M.flip Q]) ++ Lr) := by
    rw [h.word_eq, TreeShape.map_iterate _ σ ι (i := base'' f₂) (i' := Q) fun m _ =>
      (Function.Semiconj.iterate_right (fun y => (hσ y).symm) m _).trans
        (congrArg σ^[m] hQ'), hw]
    exact congrArg (Q :: ·) (List.append_assoc _ [M.flip Q] _).symm
  have hwalk : (walk M' (base' f₂)).map ι = ((La ++ [M.flip Q]) ++ Lr) ++ [Q] := by
    rw [hc.map_walk_new f₂ hx, hT, e₁]
  have hturn : ∀ {W : C} (χ'' : 𝟙_ C ⟶ boundaryWord M' o' base' (fun e => X (hc.1.edgeMap e)) f₂)
      (χ' : 𝟙_ C ⟶ listObj A ((La ++ [M.flip Q]) ++ (Lr ++ [Q]))) (p q)
      (g : listObj A (Q :: (La ++ M.flip Q :: Lr)) ⟶ W) (_ : χ'' = χ' ≫ eqToHom p),
      turnWalk M' (leg M' o' fun e => X (hc.1.edgeMap e)) (hb' f₂) χ'' ≫ eqToHom q ≫ g =
        turnList A ((La ++ [M.flip Q]) ++ Lr) [Q] e₁ rfl χ' ≫
          A Q ◁ (castIso A (List.append_assoc La [M.flip Q] Lr)).hom ≫ g :=
      fun χ'' χ' p q g hχ => by
    rw [hχ, TuraevViro.Excision.turnWalk_of_map (α := D) (emb := id) (A := A) (B := A) (ι₁ := ι)
      hc.1.injective (fun _ => rfl)
      (fun x => leg_map hc.2.1 (fun y => congrArg X (hc.1.edgeMap_edge y)) x) (hb' f₂)
      (e := e₁) (e' := rfl) (by rw [hwalk, List.map_id, ← e₁]) (by rw [hwalk', List.map_id])
      χ' p ((congrArg (listObj A) (congrArg (Q :: ·) (List.append_assoc La [M.flip Q] Lr))).trans
        q.symm), Category.assoc, eqToHom_trans_assoc, castIso, eqToIso.hom, whiskerLeft_eqToHom]
  simp only [Category.assoc, castIso, eqToIso.hom, eqToHom_trans_assoc]
  refine (congrArg (eqToHom _ ≫ ·) (hturn _
    (δ ≫ θ ▷ listObj A (Lr ++ [Q]) ≫ (appIso A (La ++ [M.flip Q]) (Lr ++ [Q])).inv) ?_ _ _
      ?_)).trans ?_
  · exact (congrArg (listObj A) hT).symm.trans
      (hc.listObj_new (fun b e => signed b (X e)) f₂ hx).symm
  · simp only [Category.assoc]
    rfl
  · refine (congrArg (· ≫ _) (eqToHom_refl _ _)).trans ((Category.id_comp _).trans ?_)
    simp only [castIso, eqToIso.hom, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
    exact congrArg (_ ≫ ·) (eqToHom_trans _ _)

/-- **The two evaluations differ by the inverse twist of the branch.** -/
theorem evalGraph_twist
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {ι₁ : D₁ → D} {o₁ : Orientation M₁} {baseB : F → D}
    {base₁ : F₁ → D₁} {Y₁ : F₁ → Option (Center C)} {f₁ : F₁}
    {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {ι₂ : D₂ → D} {o₂ : Orientation M₂}
    {base₂ base₂' : F₂ → D₂} {Y₂ : F₂ → Option (Center C)} {f₂ : F₂}
    (hc₁ : EraseCompatible M M₁ ι₁ (M.flip Q) o o₁ baseB base₁)
    (hn₁ : Y₁ (hc₁.1.faceMap (M.face (M.flip Q))) = none)
    (hY₁ : ∀ f, Y₁ (hc₁.1.faceMap f) = Y f) (h₁ : IsTreeSphere M₁ base₁ Y₁ f₁ (spike a r))
    (hf₁ : hc₁.1.faceMap (M.face (M.flip Q)) = f₁)
    (hB : ∀ f, M.face (base f) = M.face (baseB f))
    (hBY : ∀ f, Y f ≠ none → base f = baseB f)
    (hoff : ∀ f, f ≠ M.face L → f ≠ M.face (M.flip L) → base f = baseB f)
    (hc₂ : EraseCompatible M M₂ ι₂ L o o₂ base base₂)
    (hn₂ : Y₂ (hc₂.1.faceMap (M.face L)) = none) (hY₂ : ∀ f, Y₂ (hc₂.1.faceMap f) = Y f)
    (h₂ : IsTreeSphere M₂ base₂' Y₂ f₂ (spike a r))
    (hf₂ : hc₂.1.faceMap (M.face L) = f₂) (hQ' : ι₂ (base₂' f₂) = Q)
    (hb' : ∀ f, M₂.face (base₂ f) = M₂.face (base₂' f))
    (hbY' : ∀ f, Y₂ f ≠ none → base₂ f = base₂' f)
    (hn : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) L = a.len 1 + 1)
    (hQ : a.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) L) = M.flip Q)
    (hm : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (M.flip L) = r.len 1 + 1)
    (hP : r.last (⇑(M.rot⁻¹ * M.flip)) ((M.rot⁻¹ * M.flip) (M.flip L)) = Q) :
    let A : DrinfeldCenter C := a.block (⇑(M.rot⁻¹ * M.flip))
      (fun i => treeColour (Y (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) L)
    let R : DrinfeldCenter C := r.block (⇑(M.rot⁻¹ * M.flip))
      (fun i => treeColour (Y (M.face (M.flip i)))) ((M.rot⁻¹ * M.flip) (M.flip L))
    ∃ (e₁ : treeObject M₁ base₁ Y₁ f₁ (spike a r) = A ⊗ R)
      (e₂ : A ⊗ R = treeObject M₂ base₂' Y₂ f₂ (spike a r)),
      evalGraph o₂ h₂ (fun e => X (hc₂.1.edgeMap e))
          (fun f => discTurn M₂ (leg M₂ o₂ fun e => X (hc₂.1.edgeMap e)) (hb' f) (Y₂ f) (hbY' f)
            (extendedEraseVertex hc₂ hn₂ (fun b e => signed b (X e)) (legPairing o X L)
              (fun f => eqToHom (congrArg discSource (hY₂ f)) ≫ ψ f) f)) =
        evalGraph o₁ h₁ (fun e => X (hc₁.1.edgeMap e))
            (extendedEraseVertex hc₁ hn₁ (fun b e => signed b (X e)) (legPairing o X (M.flip Q))
              fun f => eqToHom (congrArg discSource (hY₁ f)) ≫
                discTurn M (leg M o X) (hB f) (Y f) (hBY f) (ψ f)) ≫
          (DrinfeldCenter.forget C).map (eqToHom e₁ ≫
            (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A ▷ R ≫
              eqToHom e₂) := by
  intro A R
  have hbL : base (M.face L) = L := hc₂.2.2.1
  have hbl : base (M.face (M.flip L)) = M.flip L := hc₂.2.2.2.1
  obtain ⟨hwL, -, -⟩ := walk_of_branch hn hQ
  obtain ⟨hwl, -, -⟩ := walk_of_branch hm hP
  set φ := hollowVertex Y ψ (M.face L) ≫
    eqToHom (congrArg (listObj (leg M o X)) ((congrArg (walk M) hbL).trans hwL)) with hφ
  set δ := hollowVertex Y ψ (M.face (M.flip L)) ≫
    eqToHom (congrArg (listObj (leg M o X)) ((congrArg (walk M) hbl).trans hwl)) with hδ
  obtain ⟨e₁, he₁⟩ := evalGraph_straight hc₁ hn₁ hY₁ h₁ hf₁ hB hBY hoff hn hQ hm hP hbL hbl
    φ hφ.symm δ hδ.symm
  obtain ⟨e₂, he₂⟩ := evalGraph_wound hc₂ hn₂ hY₂ h₂ hf₂ hQ' hb' hbY' hn hQ hm hP
    φ hφ.symm δ hδ.symm
  refine ⟨e₁.symm, e₂, ?_⟩
  rw [he₁, he₂]
  have hmap : ∀ {S T : DrinfeldCenter C} (p : S = A ⊗ R) (q : A ⊗ R = T),
      (DrinfeldCenter.forget C).map (eqToHom p ≫
          (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A ▷ R ≫
            eqToHom q) =
        eqToHom (congrArg (DrinfeldCenter.forget C).obj p) ≫ (DrinfeldCenter.forget C).map
          ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app A) ▷
            (DrinfeldCenter.forget C).obj R ≫
          eqToHom (congrArg (DrinfeldCenter.forget C).obj q) := by
    intro S T p q
    subst p q
    refine (congrArg (DrinfeldCenter.forget C).map
      ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (hmap (S := treeObject M₁ base₁ Y₁ f₁ (spike a r))
    (T := treeObject M₂ base₂' Y₂ f₂ (spike a r)) e₁.symm e₂).symm)
  refine (congrArg (· ≫ _) (merged_wound (leg M o X) _ _ _ _ _ (pairTo o X L (M.flip L))
    (pairTo o X Q (M.flip Q)) φ δ _ _)).trans ?_
  refine (congrArg (· ≫ _) (turnEquiv_comp_halfBraiding hθ A _ _)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (eqToHom_refl _ _).symm).trans
    (eqToHom_trans_assoc _ _ _).symm)

end ShortProofs.TuraevViroExtended
