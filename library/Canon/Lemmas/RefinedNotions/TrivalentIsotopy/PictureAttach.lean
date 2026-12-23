/-
A node of a planar picture attached to neighbouring legs.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Contract
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Node

/-!
# Nodes attached to the legs of a planar picture

A planar picture is continued upwards by a node: some neighbouring ends of the node are joined to
neighbouring legs of the picture, and its other ends take their place. The value is continued by the
value of the node, read as a morphism from the joined legs to the new ones.

## Main result

* `RefinedNotions.TrivalentIsotopy.isPicture_attach`: a picture with a node attached to its legs.
-/

namespace RefinedNotions.TrivalentIsotopy

open CategoryTheory MonoidalCategory Autonomous BordismPresentation.StringNets
open BordismPresentation.StringNets.LetterPairing

universe w v u z t

variable {ι : Type w} {κ : Type z} {ν : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {o : ι → C} {flip : ι → ι} {P : LetterPairing o flip}

/-- New strands on the right of a word that are joined to a value together with the word: the value
as a morphism. -/
theorem cup_comp_close (hP : P.IsCyclic) {X X' G G' K : List ι} (hG : G = revFlip flip X ++ X')
    (hG' : G' = X' ++ revFlip flip X) (h : X = X ++ ([] ++ []))
    (h' : K = X ++ ((revFlip flip X' ++ X') ++ [])) (k : K = [] ++ (revFlip flip G' ++ X'))
    (k' : X' = [] ++ ([] ++ X')) (g : listObj o [] ⟶ listObj o G) :
    inWord X [] h h' (P.cup X') ≫
        inWord [] X' k k' (P.close G' rfl (P.turn (revFlip flip X) X' hG hG' g)) =
      P.bend X hG g := by
  have e : revFlip flip G' = X ++ revFlip flip X' := by simp [hG', P.revFlip_revFlip']
  have ht := hP (revFlip flip X) X' hG hG' g
  rw [turn] at ht
  rw [close, P.bend_congr e _ (by simp [hG', P.revFlip_revFlip']),
    P.bend_append _ (by simp [hG', P.revFlip_revFlip']) (by simp) (by simp) (by simp) (by simp),
    P.bend_target (show revFlip flip X ++ [] = revFlip flip X by simp) _
      (by simp [hG', P.revFlip_revFlip'])]
  simp only [inWord_of_comp, inWord_nest, inWord_castIso, Category.assoc, castIso_comp_inWord_assoc,
    castIso_comp_inWord]
  conv_rhs => rw [← ht, bend]
  simp only [inWord_of_comp, inWord_nest, Category.assoc]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _ (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _))) <;>
      simp [h', hG]

variable {N : ν → List (ι × κ)} {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)}
  {s : Multiset ν}

/-- A value transported to an equal word and bent. -/
theorem close_castIso {X X' : List ι} (e : X = X') (g : listObj o [] ⟶ listObj o X) :
    P.close X rfl g = (castIso o (congrArg (revFlip flip) e)).hom ≫
      P.close X' rfl (g ≫ (castIso o e).hom) := by
  subst e
  simp

/-- A node joined with neighbouring ends to neighbouring legs, its other ends taking their
place. -/
theorem isPicture_attach (hP : P.IsCyclic) {v : ν} {A B M M' U V : List (ι × κ)} {L L' : List ι}
    {c : listObj o [] ⟶ listObj o L} (e : N v = U ++ V) (e' : V ++ U = revKeyed flip M ++ M')
    (hF : P.IsPicture N f s (A ++ (M ++ B)) L c) (hM : (M'.map Prod.snd).Nodup)
    (hd : ∀ k ∈ M'.map Prod.snd, k ∉ pictureKeys N s (A ++ (M ++ B)))
    (h : L = A.map Prod.fst ++ (M.map Prod.fst ++ B.map Prod.fst))
    (h' : L' = A.map Prod.fst ++ (M'.map Prod.fst ++ B.map Prod.fst))
    (g : (V ++ U).map Prod.fst = revFlip flip (M.map Prod.fst) ++ M'.map Prod.fst) :
    P.IsPicture N f (v ::ₘ s) (A ++ (M' ++ B)) L' (c ≫ inWord (A.map Prod.fst) (B.map Prod.fst) h h'
      (P.bend (M.map Prod.fst) g (P.turnNode N f e))) := by
  -- the node from the first of its new ends on
  obtain ⟨U', V', e₁, k, hk, ht⟩ := IsTurnedNode.exists_turnNode (P := P) (N := fun _ : Unit =>
    V ++ U) (N' := N) (f := fun _ => P.turnNode N f e) (f' := f) (σ := id) (v := ()) (v' := v) hP
      ⟨U, V, e, rfl, by simp [mapKeys], by simp⟩ e'
  have hk : V' ++ U' = M' ++ revKeyed flip M := by simpa [mapKeys] using hk
  have e₂ : revKeyed flip (V' ++ U') = M ++ revKeyed flip M' := by
    rw [hk, revKeyed_append, revKeyed_revKeyed P]
  have h1 := (hF.congr (l' := (A ++ M) ++ B) rfl (by simp) rfl rfl).insertAt
    (L' := (A ++ ((M ++ revKeyed flip M') ++ (M' ++ B))).map Prod.fst) hP
    (IsPicture.arcs (P := P) (N := N) (f := f) hP M' hM) (Multiset.disjoint_right.2 fun {k} hk => by
      rw [List.append_assoc]
      exact hd k (by simpa [pictureKeys] using hk)) (by simpa using h) (by simp)
  have h2 := (h1.congr (t := s) (l' := A ++ (revKeyed flip (V' ++ U') ++ (M' ++ B)))
    (by simp) (by simp [e₂]) rfl rfl).joinAt (L' := L') hP e₁
      (by rw [← map_fst_revKeyed, e₂]; simp) (by simpa using h')
  refine h2.congr rfl rfl rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id, Category.assoc]
  have key := cup_comp_close hP (X := M.map Prod.fst) (X' := M'.map Prod.fst)
    (G' := (M' ++ revKeyed flip M).map Prod.fst)
    (K := M.map Prod.fst ++ ((revFlip flip (M'.map Prod.fst) ++ M'.map Prod.fst) ++ [])) g (by simp)
    (by simp) rfl (by simp [P.revFlip_revFlip']) (by simp) (P.turnNode N f e)
  rw [← key, inWord_of_comp, inWord_nest, inWord_nest]
  congr 1
  rw [close_castIso k, ht, turnNode, P.turn_congr (map_fst_revKeyed _ _) rfl _ _ g (by simp)]
  simp only [inWord_of_comp, inWord_castIso, castIso_comp_inWord]
  refine eq_of_heq (inWord_comp_heq _ _ ?_ ?_ ?_ ?_ ?_ _ _ _ _ _
    (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _)) <;> simp [h']

end RefinedNotions.TrivalentIsotopy
