import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Mate

/-!
# Turned 2-arrows

A combination from `P A` to `B P'` has a turn from `A N'` to `N B` when `N` and `N'` are right duals
of `P` and `P'`. Turns compose in both directions, and mates of arrows of the turned strands slide
through them to these arrows.

## Main definitions

* `Canon.TwoPresentation.turn`: the turn of a combination.

## Main statements

* `Canon.TwoPresentation.turn_comp_horizontal`, `Canon.TwoPresentation.turn_comp_vertical`: turns of
  composites.
* `Canon.TwoPresentation.mateBetween_mul_turn`, `Canon.TwoPresentation.turn_mul_mateBetween`: mates
  next to a turn.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

open GradedTwoQuiver

variable {lam : X} {A A' B B' C P P' P'' N N' N'' O O' M M' : List L}
  {u u' u'' c c' c'' v d d' v' a b f g : S.quiver.DiagramAlgebra k}

/-- The turn of a combination from `P A` to `B P'`, from `A N'` to `N B`. -/
def turn (A B N N' : List L) (u c' f : S.quiver.DiagramAlgebra k) :
    S.quiver.DiagramAlgebra k :=
  S.quiver.whisker k [] (A ++ N') u * S.quiver.whisker k N N' f *
    S.quiver.whisker k (N ++ B) [] c'

/-- Congruent combinations have congruent turns. -/
lemma turn_congr (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (hfg : S.Congr (lam + S.quiver.pathWeight N') (P ++ A) (B ++ P') f g) :
    S.Congr lam (A ++ N') (N ++ B) (turn A B N N' u c' f) (turn A B N N' u c' g) := by
  refine Congr.mul_right (y := N ++ (B ++ P') ++ N') (Congr.mul_left (y := N ++ (P ++ A) ++ N') ?_
    (hfg.whisker N N')) ?_
  · simpa using whisker_mem_diagrams [] (A ++ N') h.unit_mem
  · simpa using whisker_mem_diagrams (N ++ B) [] h'.counit_mem

/-- An arrow above a turn moves inside it. -/
theorem whisker_mul_turn (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (hf : f ∈ S.quiver.diagrams k (P ++ A) (B ++ P')) (ha : a ∈ S.quiver.diagrams k A' A) :
    S.Congr lam (A' ++ N') (N ++ B) (S.quiver.whisker k [] N' a * turn A B N N' u c' f)
      (turn A' B N N' u c' (S.quiver.whisker k P [] a * f)) := by
  have s : S.Congr lam (A' ++ N') (N ++ P ++ A ++ N')
      (S.quiver.whisker k [] (A' ++ N') u * S.quiver.whisker k (N ++ P) N' a)
      (S.quiver.whisker k [] N' a * S.quiver.whisker k [] (A ++ N') u) := by
    simpa using slide (S := S) (lam := lam) (u := []) (m := []) (v := N') h.unit_mem ha
  have hr : S.quiver.whisker k N N' f * S.quiver.whisker k (N ++ B) [] c' ∈ S.quiver.diagrams k
      (N ++ P ++ A ++ N') (N ++ B) :=
    mul_mem_diagrams (y := N ++ B ++ P' ++ N') (by simpa using whisker_mem_diagrams N N' hf)
      (by simpa using whisker_mem_diagrams (N ++ B) [] h'.counit_mem)
  exact (Congr.of_eq (by simp [turn, mul_assoc])).trans
    ((s.symm.mul_right hr).trans (Congr.of_eq (by simp [turn, mul_assoc, whisker_whisker])))

/-- An arrow below a turn moves inside it. -/
theorem turn_mul_whisker (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (hf : f ∈ S.quiver.diagrams k (P ++ A) (B ++ P')) (hb : b ∈ S.quiver.diagrams k B B') :
    S.Congr lam (A ++ N') (N ++ B') (turn A B N N' u c' f * S.quiver.whisker k N [] b)
      (turn A B' N N' u c' (f * S.quiver.whisker k [] P' b)) := by
  have s : S.Congr lam (N ++ B ++ P' ++ N') (N ++ B')
      (S.quiver.whisker k N (P' ++ N') b * S.quiver.whisker k (N ++ B') [] c')
      (S.quiver.whisker k (N ++ B) [] c' * S.quiver.whisker k N [] b) := by
    simpa using slide (S := S) (lam := lam) (u := N) (m := []) (v := []) hb h'.counit_mem
  have hl : S.quiver.whisker k [] (A ++ N') u * S.quiver.whisker k N N' f ∈
      S.quiver.diagrams k (A ++ N') (N ++ B ++ P' ++ N') :=
    mul_mem_diagrams (y := N ++ P ++ A ++ N')
      (by simpa using whisker_mem_diagrams [] (A ++ N') h.unit_mem)
      (by simpa using whisker_mem_diagrams N N' hf)
  exact (Congr.of_eq (by simp [turn, mul_assoc])).trans
    ((Congr.mul_left hl s.symm).trans
      (Congr.of_eq (by simp [turn, mul_assoc, whisker_whisker])))

/-- A mate followed by a counit. -/
lemma whisker_mateBetween_mul_counit (h : S.IsDualPair P N u c)
    (h'' : S.IsDualPair P'' N'' u'' c'') (hg : g ∈ S.quiver.diagrams k P P'') :
    S.Congr lam (P ++ N'') [] (S.quiver.whisker k P [] (mateBetween N N'' u c'' g) * c)
        (S.quiver.whisker k [] N'' g * c'') := by
  set G := S.quiver.whisker k [] N'' g * c'' with hG
  have hGm : G ∈ S.quiver.diagrams k (P ++ N'') [] :=
    mul_mem_diagrams (by simpa using whisker_mem_diagrams [] N'' hg) h''.counit_mem
  have s : S.Congr lam (P ++ N ++ P ++ N'') [] (S.quiver.whisker k (P ++ N) [] G * c)
      (S.quiver.whisker k [] (P ++ N'') c * G) := by
    simpa using
      (slide (S := S) (lam := lam) (u := []) (m := []) (v := []) h.counit_mem hGm).symm
  have hu : S.quiver.whisker k P N'' u ∈ S.quiver.diagrams k (P ++ N'') (P ++ N ++ P ++ N'') := by
    simpa using whisker_mem_diagrams P N'' h.unit_mem
  have hz : S.Congr lam (P ++ N'') (P ++ N'')
      (S.quiver.whisker k P N'' u * S.quiver.whisker k [] (P ++ N'') c) 1 := by
    simpa [whisker_whisker] using
      (h.zigzag_left (lam + S.quiver.pathWeight N'')).whisker [] N''
  exact (Congr.of_eq (by simp [mateBetween, hG, mul_assoc, whisker_whisker])).trans
    ((Congr.mul_left hu s).trans ((Congr.of_eq (mul_assoc _ _ _).symm).trans
      ((hz.mul_right hGm).trans (Congr.of_eq (one_mul _)))))

/-- A unit followed by a mate. -/
lemma unit_mul_whisker_mateBetween (h : S.IsDualPair P N u c)
    (h'' : S.IsDualPair P'' N'' u'' c'') (hg : g ∈ S.quiver.diagrams k P'' P) :
    S.Congr lam [] (N'' ++ P) (u * S.quiver.whisker k [] P (mateBetween N'' N u'' c g))
        (u'' * S.quiver.whisker k N'' [] g) := by
  set F := u'' * S.quiver.whisker k N'' [] g with hF
  have hFm : F ∈ S.quiver.diagrams k [] (N'' ++ P) :=
    mul_mem_diagrams h''.unit_mem (by simpa using whisker_mem_diagrams N'' [] hg)
  have s : S.Congr lam [] (N'' ++ P ++ N ++ P) (u * S.quiver.whisker k [] (N ++ P) F)
      (F * S.quiver.whisker k (N'' ++ P) [] u) := by
    simpa using
      (slide (S := S) (lam := lam) (u := []) (m := []) (v := []) hFm h.unit_mem).symm
  have hc : S.quiver.whisker k N'' P c ∈ S.quiver.diagrams k (N'' ++ P ++ N ++ P) (N'' ++ P) := by
    simpa using whisker_mem_diagrams N'' P h.counit_mem
  have hz : S.Congr lam (N'' ++ P) (N'' ++ P)
      (S.quiver.whisker k (N'' ++ P) [] u * S.quiver.whisker k N'' P c) 1 := by
    simpa [whisker_whisker] using (h.zigzag_left (lam + S.quiver.pathWeight [])).whisker N'' []
  exact (Congr.of_eq (by simp [mateBetween, hF, mul_assoc, whisker_whisker])).trans
    ((s.mul_right hc).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
      ((Congr.mul_left hFm hz).trans (Congr.of_eq (mul_one _)))))

/-- A mate above a turn moves inside it. -/
theorem mateBetween_mul_turn (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (h'' : S.IsDualPair P'' N'' u'' c'') (hf : f ∈ S.quiver.diagrams k (P ++ A) (B ++ P'))
    (hg : g ∈ S.quiver.diagrams k P' P'') :
    S.Congr lam (A ++ N'') (N ++ B)
      (S.quiver.whisker k A [] (mateBetween N' N'' u' c'' g) * turn A B N N' u c' f)
      (turn A B N N'' u c'' (f * S.quiver.whisker k B [] g)) := by
  set F := S.quiver.whisker k [] A u * S.quiver.whisker k N [] f with hF
  have hFm : F ∈ S.quiver.diagrams k A (N ++ B ++ P') :=
    mul_mem_diagrams (y := N ++ P ++ A) (by simpa using whisker_mem_diagrams [] A h.unit_mem)
      (by simpa using whisker_mem_diagrams N [] hf)
  have hm := mateBetween_mem h' h'' hg
  have s : S.Congr lam (A ++ N'') (N ++ B ++ P' ++ N')
      (S.quiver.whisker k A [] (mateBetween N' N'' u' c'' g) * S.quiver.whisker k [] N' F)
      (S.quiver.whisker k [] N'' F *
        S.quiver.whisker k (N ++ B ++ P') [] (mateBetween N' N'' u' c'' g)) := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := []) (v := []) hFm hm).symm
  have hc : S.quiver.whisker k (N ++ B) [] c' ∈ S.quiver.diagrams k (N ++ B ++ P' ++ N')
      (N ++ B) := by
    simpa using whisker_mem_diagrams (N ++ B) [] h'.counit_mem
  have t : S.Congr lam (N ++ B ++ P' ++ N'') (N ++ B)
      (S.quiver.whisker k (N ++ B) [] (S.quiver.whisker k P' [] (mateBetween N' N'' u' c'' g) * c'))
      (S.quiver.whisker k (N ++ B) [] (S.quiver.whisker k [] N'' g * c'')) := by
    simpa using (whisker_mateBetween_mul_counit (lam := lam + S.quiver.pathWeight []) h' h''
      hg).whisker (N ++ B) []
  have hF'' : S.quiver.whisker k [] N'' F ∈ S.quiver.diagrams k (A ++ N'')
      (N ++ B ++ P' ++ N'') := by
    simpa using whisker_mem_diagrams [] N'' hFm
  exact (Congr.of_eq (by simp [turn, hF, mul_assoc, whisker_whisker])).trans
    ((s.mul_right hc).trans ((Congr.of_eq (by simp [mul_assoc, whisker_whisker])).trans
      ((Congr.mul_left hF'' t).trans
        (Congr.of_eq (by simp [turn, hF, mul_assoc, whisker_whisker])))))

/-- A mate below a turn moves inside it. -/
theorem turn_mul_mateBetween (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (h'' : S.IsDualPair P'' N'' u'' c'') (hf : f ∈ S.quiver.diagrams k (P ++ A) (B ++ P'))
    (hg : g ∈ S.quiver.diagrams k P'' P) :
    S.Congr lam (A ++ N') (N'' ++ B)
      (turn A B N N' u c' f * S.quiver.whisker k [] B (mateBetween N'' N u'' c g))
      (turn A B N'' N' u'' c' (S.quiver.whisker k [] A g * f)) := by
  set G := S.quiver.whisker k [] N' f * S.quiver.whisker k B [] c' with hG
  have hGm : G ∈ S.quiver.diagrams k (P ++ A ++ N') B :=
    mul_mem_diagrams (y := B ++ P' ++ N') (by simpa using whisker_mem_diagrams [] N' hf)
      (by simpa using whisker_mem_diagrams B [] h'.counit_mem)
  have hm := mateBetween_mem h'' h hg
  have s : S.Congr lam (N ++ P ++ A ++ N') (N'' ++ B)
      (S.quiver.whisker k N [] G * S.quiver.whisker k [] B (mateBetween N'' N u'' c g))
      (S.quiver.whisker k [] (P ++ A ++ N')
        (mateBetween N'' N u'' c g) * S.quiver.whisker k N'' [] G) := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := []) (v := []) hm hGm).symm
  have hu : S.quiver.whisker k [] (A ++ N') u ∈ S.quiver.diagrams k (A ++ N')
      (N ++ P ++ A ++ N') := by
    simpa using whisker_mem_diagrams [] (A ++ N') h.unit_mem
  have t : S.Congr lam (A ++ N') (N'' ++ P ++ A ++ N')
      (S.quiver.whisker k [] (A ++ N') (u * S.quiver.whisker k [] P (mateBetween N'' N u'' c g)))
      (S.quiver.whisker k [] (A ++ N') (u'' * S.quiver.whisker k N'' [] g)) := by
    simpa using (unit_mul_whisker_mateBetween
      (lam := lam + S.quiver.pathWeight (A ++ N')) h h'' hg).whisker [] (A ++ N')
  have hG'' : S.quiver.whisker k N'' [] G ∈ S.quiver.diagrams k (N'' ++ P ++ A ++ N')
      (N'' ++ B) := by
    simpa using whisker_mem_diagrams N'' [] hGm
  exact (Congr.of_eq (by simp [turn, hG, mul_assoc, whisker_whisker])).trans
    ((Congr.mul_left hu s).trans ((Congr.of_eq (by simp [mul_assoc, whisker_whisker])).trans
      ((t.mul_right hG'').trans
        (Congr.of_eq (by simp [turn, hG, mul_assoc, whisker_whisker])))))

/-- Two turns side by side are the turn of a composite. -/
theorem turn_comp_horizontal (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (h'' : S.IsDualPair P'' N'' u'' c'') (hf : f ∈ S.quiver.diagrams k (P ++ A) (B ++ P'))
    (hg : g ∈ S.quiver.diagrams k (P' ++ A') (B' ++ P'')) :
    S.Congr lam (A ++ A' ++ N'') (N ++ B ++ B')
      (S.quiver.whisker k A [] (turn A' B' N' N'' u' c'' g) *
        S.quiver.whisker k [] B' (turn A B N N' u c' f))
      (turn (A ++ A') (B ++ B') N N'' u c'' (S.quiver.whisker k [] A' f *
        S.quiver.whisker k B [] g)) := by
  set F := S.quiver.whisker k [] A u * S.quiver.whisker k N [] f with hF
  set G := S.quiver.whisker k [] N'' g * S.quiver.whisker k B' [] c'' with hG
  have hFm : F ∈ S.quiver.diagrams k A (N ++ B ++ P') :=
    mul_mem_diagrams (y := N ++ P ++ A) (by simpa using whisker_mem_diagrams [] A h.unit_mem)
      (by simpa using whisker_mem_diagrams N [] hf)
  have hGm : G ∈ S.quiver.diagrams k (P' ++ A' ++ N'') B' :=
    mul_mem_diagrams (y := B' ++ P'' ++ N'') (by simpa using whisker_mem_diagrams [] N'' hg)
      (by simpa using whisker_mem_diagrams B' [] h''.counit_mem)
  have s₁ : S.Congr lam (A ++ N' ++ P' ++ A' ++ N'') (N ++ B ++ P' ++ N' ++ B')
      (S.quiver.whisker k (A ++ N') [] G * S.quiver.whisker k [] (N' ++ B') F)
      (S.quiver.whisker k [] (N' ++ P' ++ A' ++ N'') F *
        S.quiver.whisker k (N ++ B ++ P' ++ N') [] G) := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := N') (v := []) hFm hGm).symm
  have s₂ : S.Congr lam (A ++ A' ++ N'') (N ++ B ++ P' ++ N' ++ P' ++ A' ++ N'')
      (S.quiver.whisker k A (A' ++ N'') u' * S.quiver.whisker k [] (N' ++ P' ++ A' ++ N'') F)
      (S.quiver.whisker k [] (A' ++ N'') F * S.quiver.whisker k (N ++ B ++ P') (A' ++ N'') u') := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := []) (v := A' ++ N'') hFm
      h'.unit_mem).symm
  have s₃ : S.Congr lam (N ++ B ++ P' ++ N' ++ P' ++ A' ++ N'') (N ++ B ++ B')
      (S.quiver.whisker k (N ++ B ++ P' ++ N') [] G * S.quiver.whisker k (N ++ B) B' c')
      (S.quiver.whisker k (N ++ B) (P' ++ A' ++ N'') c' * S.quiver.whisker k (N ++ B) [] G) := by
    simpa using (slide (S := S) (lam := lam) (u := N ++ B) (m := []) (v := []) h'.counit_mem
      hGm).symm
  have z : S.Congr lam (N ++ B ++ P' ++ A' ++ N'') (N ++ B ++ P' ++ A' ++ N'')
      (S.quiver.whisker k (N ++ B ++ P') (A' ++ N'') u' * S.quiver.whisker k (N ++ B)
        (P' ++ A' ++ N'') c') 1 := by
    simpa [whisker_whisker] using
      (h'.zigzag_left (lam + S.quiver.pathWeight (A' ++ N''))).whisker (N ++ B) (A' ++ N'')
  have hu : S.quiver.whisker k A (A' ++ N'') u' ∈
      S.quiver.diagrams k (A ++ A' ++ N'') (A ++ N' ++ P' ++ A' ++ N'') := by
    simpa using whisker_mem_diagrams A (A' ++ N'') h'.unit_mem
  have hc : S.quiver.whisker k (N ++ B) B' c' ∈
      S.quiver.diagrams k (N ++ B ++ P' ++ N' ++ B') (N ++ B ++ B') := by
    simpa using whisker_mem_diagrams (N ++ B) B' h'.counit_mem
  have hF' : S.quiver.whisker k [] (A' ++ N'') F ∈
      S.quiver.diagrams k (A ++ A' ++ N'') (N ++ B ++ P' ++ A' ++ N'') := by
    simpa using whisker_mem_diagrams [] (A' ++ N'') hFm
  have hu' : S.quiver.whisker k (N ++ B ++ P') (A' ++ N'') u' ∈
      S.quiver.diagrams k (N ++ B ++ P' ++ A' ++ N'')
        (N ++ B ++ P' ++ N' ++ P' ++ A' ++ N'') := by
    simpa using whisker_mem_diagrams (N ++ B ++ P') (A' ++ N'') h'.unit_mem
  have hG₁ : S.quiver.whisker k (N ++ B ++ P' ++ N') [] G ∈
      S.quiver.diagrams k (N ++ B ++ P' ++ N' ++ P' ++ A' ++ N'')
        (N ++ B ++ P' ++ N' ++ B') := by
    simpa using whisker_mem_diagrams (N ++ B ++ P' ++ N') [] hGm
  have hG₂ : S.quiver.whisker k (N ++ B) [] G ∈
      S.quiver.diagrams k (N ++ B ++ P' ++ A' ++ N'') (N ++ B ++ B') := by
    simpa using whisker_mem_diagrams (N ++ B) [] hGm
  exact (Congr.of_eq (by simp [turn, hF, hG, mul_assoc, whisker_whisker])).trans
    (((Congr.mul_left hu s₁).mul_right hc).trans
      ((Congr.of_eq (by simp [mul_assoc])).trans
        (((s₂.mul_right hG₁).mul_right hc).trans
          ((Congr.of_eq (by simp [mul_assoc])).trans
            ((Congr.mul_left hF' (Congr.mul_left hu' s₃)).trans
              ((Congr.of_eq (by simp [mul_assoc])).trans
                ((Congr.mul_left hF' (z.mul_right hG₂)).trans
                  (Congr.of_eq (by simp [turn, hF, hG, mul_assoc, whisker_whisker])))))))))

/-- Two turns above one another are the turn along the composite dual pair. -/
theorem turn_comp_vertical (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (k₁ : S.IsDualPair O M v d) (k₂ : S.IsDualPair O' M' v' d')
    (hf : f ∈ S.quiver.diagrams k (P ++ A) (B ++ P'))
    (hg : g ∈ S.quiver.diagrams k (O ++ B) (C ++ O')) :
    S.Congr lam (A ++ N' ++ M') (N ++ M ++ C)
      (S.quiver.whisker k [] M' (turn A B N N' u c' f) *
        S.quiver.whisker k N [] (turn B C M M' v d' g))
      (turn A C (N ++ M) (N' ++ M') (u * S.quiver.whisker k N P v)
        (S.quiver.whisker k O' M' c' * d')
        (S.quiver.whisker k O [] f * S.quiver.whisker k [] P' g)) := by
  set F := S.quiver.whisker k [] N' f * S.quiver.whisker k B [] c' with hF
  set mu := lam + S.quiver.pathWeight M'
  have hFm : F ∈ S.quiver.diagrams k (P ++ A ++ N') B :=
    mul_mem_diagrams (y := B ++ P' ++ N') (by simpa using whisker_mem_diagrams [] N' hf)
      (by simpa using whisker_mem_diagrams B [] h'.counit_mem)
  have hgM : S.quiver.whisker k M [] g ∈ S.quiver.diagrams k (M ++ O ++ B) (M ++ C ++ O') := by
    simpa using whisker_mem_diagrams M [] hg
  have s₁ : S.Congr mu (P ++ A ++ N') (M ++ O ++ B) (F * S.quiver.whisker k [] B v)
      (S.quiver.whisker k [] (P ++ A ++ N') v * S.quiver.whisker k (M ++ O) [] F) := by
    simpa using (slide (S := S) (lam := mu) (u := []) (m := []) (v := []) k₁.unit_mem hFm).symm
  have s₂ : S.Congr (mu + S.quiver.pathWeight []) (O ++ B ++ P' ++ N') (C ++ O')
      (S.quiver.whisker k (O ++ B) [] c' * g)
      (S.quiver.whisker k [] (P' ++ N') g * S.quiver.whisker k (C ++ O') [] c') := by
    simpa using (slide (S := S) (lam := mu + S.quiver.pathWeight []) (u := []) (m := []) (v := [])
      hg h'.counit_mem).symm
  have hv : S.quiver.whisker k [] (P ++ A ++ N') v ∈
      S.quiver.diagrams k (P ++ A ++ N') (M ++ O ++ P ++ A ++ N') := by
    simpa using whisker_mem_diagrams [] (P ++ A ++ N') k₁.unit_mem
  have hfO : S.quiver.whisker k O N' f ∈ S.quiver.diagrams k (O ++ P ++ A ++ N')
      (O ++ B ++ P' ++ N') := by
    simpa using whisker_mem_diagrams O N' hf
  have t : S.Congr mu (P ++ A ++ N') (M ++ C ++ O')
      (F * S.quiver.whisker k [] B v * S.quiver.whisker k M [] g)
      (S.quiver.whisker k [] (P ++ A ++ N') v *
        S.quiver.whisker k M []
            (S.quiver.whisker k O N' f *
              (S.quiver.whisker k [] (P' ++ N') g * S.quiver.whisker k (C ++ O') [] c'))) := by
    refine (s₁.mul_right hgM).trans ((Congr.of_eq (mul_assoc _ _ _)).trans
      (Congr.mul_left hv ?_))
    have := (Congr.mul_left hfO s₂).whisker M []
    simpa [hF, mul_assoc, whisker_whisker] using this
  have hu : S.quiver.whisker k [] (A ++ N' ++ M') u ∈
      S.quiver.diagrams k (A ++ N' ++ M') (N ++ P ++ A ++ N' ++ M') := by
    simpa using whisker_mem_diagrams [] (A ++ N' ++ M') h.unit_mem
  have hd : S.quiver.whisker k (N ++ M ++ C) [] d' ∈
      S.quiver.diagrams k (N ++ M ++ C ++ O' ++ M') (N ++ M ++ C) := by
    simpa using whisker_mem_diagrams (N ++ M ++ C) [] k₂.counit_mem
  have t' : S.Congr lam (N ++ P ++ A ++ N' ++ M') (N ++ M ++ C ++ O' ++ M')
      (S.quiver.whisker k N M' (F * S.quiver.whisker k [] B v * S.quiver.whisker k M [] g))
      (S.quiver.whisker k N M' (S.quiver.whisker k [] (P ++ A ++ N') v *
        S.quiver.whisker k M []
            (S.quiver.whisker k O N' f *
              (S.quiver.whisker k [] (P' ++ N') g * S.quiver.whisker k (C ++ O') [] c')))) := by
    simpa using t.whisker N M'
  exact (Congr.of_eq (by simp [turn, hF, mul_assoc, whisker_whisker])).trans
    (((Congr.mul_left hu t').mul_right hd).trans
      (Congr.of_eq (by simp [turn, mul_assoc, whisker_whisker])))

end TwoPresentation

end Canon

end
