/-
The associator beside a prefix, read in the row of the colours of the leaves.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeFlat

/-!
# A slide in a row

A shape whose leaves have the same colours in the same order has the same product, and the same
passage to the row.  So the associator between the products of two shapes that differ by a slide
is the identity of the row.

## Main results

* `TreeShape.flatIso_of_row`: shapes over two words with one row.
* `TreeShape.flatIso_slide`: **the slide in a row.**
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Autonomous StringNet

namespace TreeShape

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι ι' : Type t}

/-- The number of leaves depends on the shape alone. -/
theorem length_leaves_eq (s : ι → ι) (s' : ι' → ι') : ∀ (T : TreeShape) (i : ι) (i' : ι'),
    (T.leaves s i).length = (T.leaves s' i').length
  | nil, _, _ => rfl
  | leaf r, _, _ => congrArg (· + 1) (length_leaves_eq s s' r _ _)
  | spike a r, _, _ => by
    simp only [leaves, List.length_append]
    rw [length_leaves_eq s s' a, length_leaves_eq s s' r]

variable {s : ι → ι} {s' : ι' → ι'} {z : ι → Center C} {z' : ι' → Center C}

/-- Two halves of equal rows are equal. -/
theorem row_split {a a' b b' : TreeShape} (ha : a = a') (hb : b = b') {i j : ι} {i' j' : ι'}
    (h : (a.leaves s i ++ b.leaves s j).map z = (a'.leaves s' i' ++ b'.leaves s' j').map z') :
    (a.leaves s i).map z = (a'.leaves s' i').map z' ∧
      (b.leaves s j).map z = (b'.leaves s' j').map z' := by
  subst ha hb
  rw [List.map_append, List.map_append] at h
  exact List.append_inj h (by simp only [List.length_map, length_leaves_eq s s' a i i'])

/-- **One shape over two words with one row** has one product and one passage to the row. -/
theorem flatIso_of_row : ∀ (T : TreeShape) (i : ι) (i' : ι'),
    (h : (T.leaves s i).map z = (T.leaves s' i').map z') →
    ∃ e : T.block s z i = T.block s' z' i', eqToHom e ≫ (flatIso s' z' T i').hom =
      (flatIso s z T i).hom ≫ eqToHom (congrArg (listObj id) h)
  | nil, _, _, _ => ⟨rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  | leaf r, i, i', h => by
    obtain ⟨h₀, h₁⟩ := List.cons.inj (show z i :: (r.leaves s (s i)).map z =
      z' i' :: (r.leaves s' (s' i')).map z' from h)
    obtain ⟨e, he⟩ := flatIso_of_row r _ _ h₁
    have key : ∀ {w w' X X' P P' : Center C} {f : X ⟶ P} {f' : X' ⟶ P'} (hw : w = w')
        {hX : X = X'} {hP : P = P'} (e : w ⊗ X = w' ⊗ X') (e' : w ⊗ P = w' ⊗ P'),
        eqToHom hX ≫ f' = f ≫ eqToHom hP → eqToHom e ≫ w' ◁ f' = w ◁ f ≫ eqToHom e' := by
      intro w w' X X' P P' f f' hw hX hP e e' hf
      subst hw hX hP
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf ⊢
      rw [hf]
    exact ⟨congrArg₂ (· ⊗ ·) h₀ e, key h₀ _ _ he⟩
  | spike a r, i, i', h => by
    obtain ⟨ha, hr⟩ := row_split rfl rfl h
    obtain ⟨ea, hea⟩ := flatIso_of_row a _ _ ha
    obtain ⟨er, her⟩ := flatIso_of_row r _ _ hr
    refine ⟨congrArg₂ (· ⊗ ·) ea er, ?_⟩
    have key : ∀ {X X' Y Y' : Center C} {L L' K K' N N' : List (Center C)}
        {f : X ⟶ listObj id L} {f' : X' ⟶ listObj id L'} {g : Y ⟶ listObj id K}
        {g' : Y' ⟶ listObj id K'} (hX : X = X') (hY : Y = Y') (hL : L = L') (hK : K = K')
        (hN : L ++ K = N) (hN' : L' ++ K' = N') (e : X ⊗ Y = X' ⊗ Y')
        (e' : listObj id N = listObj id N'),
        eqToHom hX ≫ f' = f ≫ eqToHom (congrArg (listObj id) hL) →
        eqToHom hY ≫ g' = g ≫ eqToHom (congrArg (listObj id) hK) →
        eqToHom e ≫ (f' ⊗ₘ g') ≫ (appIso id L' K').inv ≫ eqToHom (congrArg (listObj id) hN') =
          ((f ⊗ₘ g) ≫ (appIso id L K).inv ≫ eqToHom (congrArg (listObj id) hN)) ≫
            eqToHom e' := by
      intro X X' Y Y' L L' K K' N N' f f' g g' hX hY hL hK hN hN' e e' hf hg
      subst hX hY hL hK hN hN'
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg ⊢
      rw [hf, hg]
    exact key ea er ha hr List.map_append.symm List.map_append.symm _ _ hea her

/-- **The slide in a row**: the associator of two slid shapes below a prefix is the identity of the
row of the colours of their leaves. -/
theorem flatIso_slide {q a r c : TreeShape} {b : ι} {b' : ι'}
    (h : ((q.append (spike (spike a r) c)).leaves s b).map z =
      ((q.append (spike a (spike r c))).leaves s' b').map z')
    (e : q.block s z b ⊗ (a.block s z (s (s (q.last s b))) ⊗
        (r.block s z (s (a.last s (s (s (q.last s b))))) ⊗
          c.block s z (s (r.last s (s (a.last s (s (s (q.last s b))))))))) =
      q.block s' z' b' ⊗ (spike a (spike r c)).block s' z' (q.last s' b')) :
    ((appendIso s z q (spike (spike a r) c) b).hom ≫ q.block s z b ◁ (α_ _ _ _).hom ≫ eqToHom e ≫
        (appendIso s' z' q (spike a (spike r c)) b').inv) ≫
        (flatIso s' z' (q.append (spike a (spike r c))) b').hom =
      (flatIso s z (q.append (spike (spike a r) c)) b).hom ≫
        eqToHom (congrArg (listObj id) h) := by
  set p := q.last s b
  set p' := q.last s' b'
  set pr := s (a.last s (s (s p)))
  set pr' := s' (s' (a.last s' (s' p')))
  set pc := s (r.last s pr)
  set pc' := s' (r.last s' pr')
  have h' := h
  rw [leaves_append, leaves_append] at h'
  obtain ⟨hq, hrest⟩ : (q.leaves s b).map z = (q.leaves s' b').map z' ∧
      ((spike (spike a r) c).leaves s p).map z =
        ((spike a (spike r c)).leaves s' p').map z' := by
    rw [List.map_append, List.map_append] at h'
    exact List.append_inj h' (by simp only [List.length_map, length_leaves_eq s s' q b b'])
  obtain ⟨ha, hr, hc⟩ : (a.leaves s (s (s p))).map z = (a.leaves s' (s' p')).map z' ∧
      (r.leaves s pr).map z = (r.leaves s' pr').map z' ∧
      (c.leaves s pc).map z = (c.leaves s' pc').map z' := by
    have e' : ((a.leaves s (s (s p))).map z ++ (r.leaves s pr).map z) ++ (c.leaves s pc).map z =
        (a.leaves s' (s' p')).map z' ++ ((r.leaves s' pr').map z' ++ (c.leaves s' pc').map z') := by
      simp only [← List.map_append]
      exact hrest
    rw [List.append_assoc] at e'
    obtain ⟨ha, e''⟩ := List.append_inj e'
      (by simp only [List.length_map, length_leaves_eq s s' a (s (s p)) (s' p')])
    obtain ⟨hr, hc⟩ := List.append_inj e''
      (by simp only [List.length_map, length_leaves_eq s s' r pr pr'])
    exact ⟨ha, hr, hc⟩
  obtain ⟨eq, heq⟩ := flatIso_of_row q b b' hq
  obtain ⟨ea, hea⟩ := flatIso_of_row a (s (s p)) (s' p') ha
  obtain ⟨er, her⟩ := flatIso_of_row r pr pr' hr
  obtain ⟨ec, hec⟩ := flatIso_of_row c pc pc' hc
  have key : ∀ {X₁ X₂ Q Q' A A' R R' K K' : Center C}
      {Lq Lq' La La' Lr Lr' Lc Lc' L₁ L₂ N₁ N₁' N₂ N₂' : List (Center C)}
      (κ₁ : X₁ ≅ Q ⊗ ((A ⊗ R) ⊗ K)) (κ₂ : X₂ ≅ Q' ⊗ (A' ⊗ (R' ⊗ K')))
      (F₁ : X₁ ⟶ listObj id L₁) (F₂ : X₂ ⟶ listObj id L₂)
      (fq : Q ⟶ listObj id Lq) (fq' : Q' ⟶ listObj id Lq')
      (fa : A ⟶ listObj id La) (fa' : A' ⟶ listObj id La')
      (fr : R ⟶ listObj id Lr) (fr' : R' ⟶ listObj id Lr')
      (fc : K ⟶ listObj id Lc) (fc' : K' ⟶ listObj id Lc')
      (hQ : Q = Q') (hA : A = A') (hR : R = R') (hK : K = K')
      (lq : Lq = Lq') (la : La = La') (lr : Lr = Lr') (lc : Lc = Lc')
      (hN₁' : La ++ Lr = N₁') (hN₁ : N₁' ++ Lc = N₁) (hL₁ : L₁ = Lq ++ N₁)
      (hN₂' : Lr' ++ Lc' = N₂') (hN₂ : La' ++ N₂' = N₂) (hL₂ : L₂ = Lq' ++ N₂)
      (hL : L₁ = L₂) (e : Q ⊗ (A ⊗ (R ⊗ K)) = Q' ⊗ (A' ⊗ (R' ⊗ K'))),
      eqToHom hQ ≫ fq' = fq ≫ eqToHom (congrArg (listObj id) lq) →
      eqToHom hA ≫ fa' = fa ≫ eqToHom (congrArg (listObj id) la) →
      eqToHom hR ≫ fr' = fr ≫ eqToHom (congrArg (listObj id) lr) →
      eqToHom hK ≫ fc' = fc ≫ eqToHom (congrArg (listObj id) lc) →
      κ₁.hom ≫ (fq ⊗ₘ ((((fa ⊗ₘ fr) ≫ (appIso id La Lr).inv ≫
          eqToHom (congrArg (listObj id) hN₁')) ⊗ₘ fc) ≫ (appIso id N₁' Lc).inv ≫
          eqToHom (congrArg (listObj id) hN₁))) ≫ (appIso id Lq N₁).inv =
        F₁ ≫ eqToHom (congrArg (listObj id) hL₁) →
      κ₂.hom ≫ (fq' ⊗ₘ ((fa' ⊗ₘ ((fr' ⊗ₘ fc') ≫ (appIso id Lr' Lc').inv ≫
          eqToHom (congrArg (listObj id) hN₂'))) ≫ (appIso id La' N₂').inv ≫
          eqToHom (congrArg (listObj id) hN₂))) ≫ (appIso id Lq' N₂).inv =
        F₂ ≫ eqToHom (congrArg (listObj id) hL₂) →
      (κ₁.hom ≫ Q ◁ (α_ A R K).hom ≫ eqToHom e ≫ κ₂.inv) ≫ F₂ =
        F₁ ≫ eqToHom (congrArg (listObj id) hL) := by
    intro X₁ X₂ Q Q' A A' R R' K K' Lq Lq' La La' Lr Lr' Lc Lc' L₁ L₂ N₁ N₁' N₂ N₂' κ₁ κ₂ F₁ F₂
      fq fq' fa fa' fr fr' fc fc' hQ hA hR hK lq la lr lc hN₁' hN₁ hL₁ hN₂' hN₂ hL₂ hL e
      gq ga gr gc h₁ h₂
    subst hQ hA hR hK lq la lr lc hN₁' hN₁ hL₁ hN₂' hN₂ hL₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at gq ga gr gc h₁ h₂ ⊢
    subst gq ga gr gc
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    refine (congrArg (κ₁.hom ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, flatIso_assoc]
    rw [← Category.assoc _ _ (eqToHom _), ← Category.comp_id fq', ← tensorHom_comp_tensorHom,
      Category.comp_id, id_tensorHom, Category.assoc, Category.assoc]
    refine congrArg ((fq' ⊗ₘ _) ≫ ·) ?_
    have move : ∀ {P P' : List (Center C)} (hp : P = P') (hp' : Lq ++ P = Lq ++ P'),
        listObj id Lq ◁ eqToHom (congrArg (listObj id) hp) ≫ (appIso id Lq P').inv =
          (appIso id Lq P).inv ≫ eqToHom (congrArg (listObj id) hp') := by
      rintro P _ rfl hp'
      simp
    exact move (List.append_assoc La Lr Lc) hL
  refine key (appendIso s z q (spike (spike a r) c) b) (appendIso s' z' q (spike a (spike r c)) b')
    _ _ (flatIso s z q b).hom (flatIso s' z' q b').hom (flatIso s z a _).hom
    (flatIso s' z' a _).hom (flatIso s z r _).hom (flatIso s' z' r _).hom (flatIso s z c _).hom
    (flatIso s' z' c _).hom eq ea er ec hq ha hr hc List.map_append.symm List.map_append.symm
    (by rw [leaves_append, List.map_append]; rfl) List.map_append.symm List.map_append.symm
    (by rw [leaves_append, List.map_append]; rfl) h e heq hea her hec ?_ ?_
  · exact flatIso_append q (spike (spike a r) c) b
  · exact flatIso_append q (spike a (spike r c)) b'

end TreeShape

end ShortProofs.TuraevViroExtended
