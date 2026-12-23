import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams

/-!
# Mates of 2-arrows between different paths

A combination of diagrams between two paths with right duals has a mate between the duals, in the
opposite direction. Taking mates respects the relations, reverses products and moves strands added
on one side to the other side.

## Main statements

* `Canon.TwoPresentation.mateBetween_mul`: mates reverse products.
* `Canon.TwoPresentation.mateBetween_whisker_right`, `mateBetween_whisker_left`: added strands.
* `Canon.TwoPresentation.mateBetween_comate`: the mate undoes the mate on the other side.
-/

noncomputable section

namespace Canon

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ}

namespace TwoPresentation

open GradedTwoQuiver

variable {lam : X} {P P' P'' N N' N'' : List L}
  {u u' u'' c c' c'' a b : S.quiver.DiagramAlgebra k}

/-- The mate of a combination from `P` to `P'`, from the dual `N'` to the dual `N`. -/
def mateBetween (N N' : List L) (u c' a : S.quiver.DiagramAlgebra k) :
    S.quiver.DiagramAlgebra k :=
  S.quiver.whisker k [] N' u * S.quiver.whisker k N N' a * S.quiver.whisker k N [] c'

lemma mateBetween_mem (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (ha : a ∈ S.quiver.diagrams k P P') :
    mateBetween N N' u c' a ∈ S.quiver.diagrams k N' N := by
  refine mul_mem_diagrams (y := N ++ P' ++ N') (mul_mem_diagrams (y := N ++ P ++ N') ?_ ?_) ?_
  · simpa using whisker_mem_diagrams [] N' h.unit_mem
  · exact whisker_mem_diagrams N N' ha
  · simpa using whisker_mem_diagrams N [] h'.counit_mem

lemma mateBetween_congr (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (hab : S.Congr (lam + S.quiver.pathWeight N') P P' a b) :
    S.Congr lam N' N (mateBetween N N' u c' a) (mateBetween N N' u c' b) := by
  refine Congr.mul_right (y := N ++ P' ++ N') (Congr.mul_left (y := N ++ P ++ N') ?_
    (hab.whisker N N')) ?_
  · simpa using whisker_mem_diagrams [] N' h.unit_mem
  · simpa using whisker_mem_diagrams N [] h'.counit_mem

/-- The mate of an identity is an identity. -/
lemma mateBetween_one (h : S.IsDualPair P N u c) :
    S.Congr lam N N (mateBetween N N u c 1) 1 := by
  simpa [mateBetween] using h.zigzag_right lam

/-- Mates reverse products. -/
theorem mateBetween_mul (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (h'' : S.IsDualPair P'' N'' u'' c'') (ha : a ∈ S.quiver.diagrams k P P')
    (hb : b ∈ S.quiver.diagrams k P' P'') :
    S.Congr lam N'' N (mateBetween N' N'' u' c'' b * mateBetween N N' u c' a)
      (mateBetween N N'' u c'' (a * b)) := by
  set f := u * S.quiver.whisker k N [] a with hf
  set g := S.quiver.whisker k [] N'' b * c'' with hg
  have hfm : f ∈ S.quiver.diagrams k [] (N ++ P') :=
    mul_mem_diagrams h.unit_mem (by simpa using whisker_mem_diagrams N [] ha)
  have hgm : g ∈ S.quiver.diagrams k (P' ++ N'') [] :=
    mul_mem_diagrams (by simpa using whisker_mem_diagrams [] N'' hb) h''.counit_mem
  have huN : S.quiver.whisker k [] N'' u' ∈ S.quiver.diagrams k N'' (N' ++ P' ++ N'') := by
    simpa using whisker_mem_diagrams [] N'' h'.unit_mem
  have hNc : S.quiver.whisker k N [] c' ∈ S.quiver.diagrams k (N ++ P' ++ N') N := by
    simpa using whisker_mem_diagrams N [] h'.counit_mem
  have hfN : S.quiver.whisker k [] N'' f ∈ S.quiver.diagrams k N'' (N ++ P' ++ N'') := by
    simpa using whisker_mem_diagrams [] N'' hfm
  have hNg : S.quiver.whisker k N [] g ∈ S.quiver.diagrams k (N ++ P' ++ N'') N := by
    simpa using whisker_mem_diagrams N [] hgm
  have s₁ : S.Congr lam (N' ++ P' ++ N'') (N ++ P' ++ N')
      (S.quiver.whisker k N' [] g * S.quiver.whisker k [] N' f)
      (S.quiver.whisker k [] (N' ++ P' ++ N'') f * S.quiver.whisker k (N ++ P' ++ N') [] g) := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := N') (v := []) hfm hgm).symm
  have s₂ : S.Congr lam N'' (N ++ P' ++ N' ++ P' ++ N'')
      (S.quiver.whisker k [] N'' u' * S.quiver.whisker k [] (N' ++ P' ++ N'') f)
      (S.quiver.whisker k [] N'' f * S.quiver.whisker k (N ++ P') N'' u') := by
    simpa using (slide (S := S) (lam := lam) (u := []) (m := []) (v := N'') hfm h'.unit_mem).symm
  have s₃ : S.Congr lam (N ++ P' ++ N' ++ P' ++ N'') N
      (S.quiver.whisker k (N ++ P' ++ N') [] g * S.quiver.whisker k N [] c')
      (S.quiver.whisker k N (P' ++ N'') c' * S.quiver.whisker k N [] g) := by
    simpa using (slide (S := S) (lam := lam) (u := N) (m := []) (v := []) h'.counit_mem hgm).symm
  have hz : S.Congr lam (N ++ P' ++ N'') (N ++ P' ++ N'')
      (S.quiver.whisker k (N ++ P') N'' u' * S.quiver.whisker k N (P' ++ N'') c') 1 := by
    simpa [whisker_whisker] using (h'.zigzag_left (lam + S.quiver.pathWeight N'')).whisker N N''
  have hw : S.quiver.whisker k (N ++ P' ++ N') [] g ∈
      S.quiver.diagrams k (N ++ P' ++ N' ++ P' ++ N'') (N ++ P' ++ N') := by
    simpa using whisker_mem_diagrams (N ++ P' ++ N') [] hgm
  have e₁ : mateBetween N' N'' u' c'' b * mateBetween N N' u c' a = S.quiver.whisker k [] N'' u' *
      ((S.quiver.whisker k N' [] g * S.quiver.whisker k [] N' f) *
        S.quiver.whisker k N [] c') := by
    simp [mateBetween, hf, hg, mul_assoc, whisker_whisker]
  have e₂ : mateBetween N N'' u c'' (a * b) =
      S.quiver.whisker k [] N'' f * S.quiver.whisker k N [] g := by
    simp [mateBetween, hf, hg, mul_assoc, whisker_whisker]
  rw [e₁, e₂]
  refine (Congr.mul_left huN (s₁.mul_right hNc)).trans ((Congr.of_eq (mul_assoc _ _ _).symm).trans
    (((Congr.of_eq (mul_assoc _ _ _).symm).trans (s₂.mul_right hw)).mul_right hNc |>.trans ?_))
  refine (Congr.of_eq (mul_assoc _ _ _)).trans ((Congr.mul_left (y := N ++ P' ++ N' ++ P' ++ N'') ?_
    s₃).trans ?_)
  · exact mul_mem_diagrams hfN (by simpa using whisker_mem_diagrams (N ++ P') N'' h'.unit_mem)
  · have := (Congr.mul_left hfN hz).mul_right hNg
    simpa [mul_assoc] using this

/-- The mate undoes the mate taken on the other side with the same units and counits. -/
theorem mateBetween_comate (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (ha : a ∈ S.quiver.diagrams k N N') :
    S.Congr lam N N'
      (mateBetween N' N u' c (S.quiver.whisker k P' [] u * S.quiver.whisker k P' P a *
        S.quiver.whisker k [] P c')) a := by
  have hu' : S.quiver.whisker k [] N u' ∈ S.quiver.diagrams k N (N' ++ P' ++ N) := by
    simpa using whisker_mem_diagrams [] N h'.unit_mem
  have hc' : S.quiver.whisker k N' [] c' ∈ S.quiver.diagrams k (N' ++ P' ++ N') N' := by
    simpa using whisker_mem_diagrams N' [] h'.counit_mem
  have hu : S.quiver.whisker k (N' ++ P') N u * S.quiver.whisker k (N' ++ P') (P ++ N) a ∈
      S.quiver.diagrams k (N' ++ P' ++ N) (N' ++ P' ++ N' ++ P ++ N) := by
    refine mul_mem_diagrams (y := N' ++ P' ++ N ++ P ++ N) ?_ ?_
    · simpa using whisker_mem_diagrams (N' ++ P') N h.unit_mem
    · simpa using whisker_mem_diagrams (N' ++ P') (P ++ N) ha
  have s₁ : S.Congr lam (N' ++ P' ++ N' ++ P ++ N) N'
      (S.quiver.whisker k N' (P ++ N) c' * S.quiver.whisker k N' [] c)
      (S.quiver.whisker k (N' ++ P' ++ N') [] c * S.quiver.whisker k N' [] c') := by
    simpa using slide (S := S) (lam := lam) (u := N') (m := []) (v := []) h'.counit_mem h.counit_mem
  have s₂ : S.Congr lam (N' ++ P' ++ N ++ P ++ N) (N' ++ P' ++ N')
      (S.quiver.whisker k (N' ++ P') (P ++ N) a * S.quiver.whisker k (N' ++ P' ++ N') [] c)
      (S.quiver.whisker k (N' ++ P' ++ N) [] c * S.quiver.whisker k (N' ++ P') [] a) := by
    simpa using slide (S := S) (lam := lam) (u := N' ++ P') (m := []) (v := []) ha h.counit_mem
  have hz : S.Congr lam (N' ++ P' ++ N) (N' ++ P' ++ N)
      (S.quiver.whisker k (N' ++ P') N u * S.quiver.whisker k (N' ++ P' ++ N) [] c) 1 := by
    simpa [whisker_whisker] using
      (h.zigzag_right (lam + S.quiver.pathWeight [])).whisker (N' ++ P') []
  have s₃ : S.Congr lam N (N' ++ P' ++ N')
      (S.quiver.whisker k [] N u' * S.quiver.whisker k (N' ++ P') [] a)
      (a * S.quiver.whisker k [] N' u') := by
    simpa using slide (S := S) (lam := lam) (u := []) (m := []) (v := []) h'.unit_mem ha
  have hu₀ : S.quiver.whisker k (N' ++ P') N u ∈
      S.quiver.diagrams k (N' ++ P' ++ N) (N' ++ P' ++ N ++ P ++ N) := by
    simpa using whisker_mem_diagrams (N' ++ P') N h.unit_mem
  have haN : S.quiver.whisker k (N' ++ P') [] a ∈
      S.quiver.diagrams k (N' ++ P' ++ N) (N' ++ P' ++ N') := by
    simpa using whisker_mem_diagrams (N' ++ P') [] ha
  have hm : S.Congr lam (N' ++ P' ++ N) (N' ++ P' ++ N')
      (S.quiver.whisker k (N' ++ P') N u * (S.quiver.whisker k (N' ++ P') (P ++ N) a *
        S.quiver.whisker k (N' ++ P' ++ N') [] c)) (S.quiver.whisker k (N' ++ P') [] a) :=
    (Congr.mul_left hu₀ s₂).trans ((Congr.of_eq (mul_assoc _ _ _).symm).trans
      ((hz.mul_right haN).trans (Congr.of_eq (one_mul _))))
  have hz' : S.Congr lam N' N'
      (S.quiver.whisker k [] N' u' * S.quiver.whisker k N' [] c') 1 :=
    h'.zigzag_right lam
  have e : mateBetween N' N u' c (S.quiver.whisker k P' [] u * S.quiver.whisker k P' P a *
      S.quiver.whisker k [] P c') = S.quiver.whisker k [] N u' *
        ((S.quiver.whisker k (N' ++ P') N u * S.quiver.whisker k (N' ++ P') (P ++ N) a) *
          (S.quiver.whisker k N' (P ++ N) c' * S.quiver.whisker k N' [] c)) := by
    simp [mateBetween, mul_assoc, whisker_whisker]
  rw [e]
  refine (Congr.mul_left hu' (Congr.mul_left hu s₁)).trans ?_
  refine (Congr.of_eq (by simp [mul_assoc])).trans
    ((Congr.mul_left hu' (hm.mul_right hc')).trans ?_)
  refine (Congr.of_eq (mul_assoc _ _ _).symm).trans ((s₃.mul_right hc').trans ?_)
  exact (Congr.of_eq (mul_assoc _ _ _)).trans
    ((Congr.mul_left ha hz').trans (Congr.of_eq (mul_one _)))

variable {W M : List L} {uW cW : S.quiver.DiagramAlgebra k}

/-- A strand added on the right moves to the left of the mate. -/
theorem mateBetween_whisker_right (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (hW : S.IsDualPair W M uW cW) (ha : a ∈ S.quiver.diagrams k P P') :
    S.Congr lam (M ++ N') (M ++ N)
      (mateBetween (M ++ N) (M ++ N') (uW * S.quiver.whisker k M W u)
        (S.quiver.whisker k P' N' cW * c') (S.quiver.whisker k [] W a))
      (S.quiver.whisker k M [] (mateBetween N N' u c' a)) := by
  set f := u * S.quiver.whisker k N [] a with hf
  have hfm : f ∈ S.quiver.diagrams k [] (N ++ P') :=
    mul_mem_diagrams h.unit_mem (by simpa using whisker_mem_diagrams N [] ha)
  have hu : S.quiver.whisker k [] (M ++ N') uW ∈
      S.quiver.diagrams k (M ++ N') (M ++ W ++ M ++ N') := by
    simpa using whisker_mem_diagrams [] (M ++ N') hW.unit_mem
  have hc : S.quiver.whisker k (M ++ N) [] c' ∈
      S.quiver.diagrams k (M ++ N ++ P' ++ N') (M ++ N) := by
    simpa using whisker_mem_diagrams (M ++ N) [] h'.counit_mem
  have hfN : S.quiver.whisker k M N' f ∈
      S.quiver.diagrams k (M ++ N') (M ++ N ++ P' ++ N') := by
    simpa using whisker_mem_diagrams M N' hfm
  have s : S.Congr lam (M ++ W ++ M ++ N') (M ++ N ++ P' ++ N')
      (S.quiver.whisker k M (W ++ M ++ N') f * S.quiver.whisker k (M ++ N ++ P') N' cW)
      (S.quiver.whisker k M N' cW * S.quiver.whisker k M N' f) := by
    simpa using slide (S := S) (lam := lam) (u := M) (m := []) (v := N') hfm hW.counit_mem
  have z : S.Congr lam (M ++ N') (M ++ N')
      (S.quiver.whisker k [] (M ++ N') uW * S.quiver.whisker k M N' cW) 1 := by
    simpa [whisker_whisker] using
      (hW.zigzag_right (lam + S.quiver.pathWeight N')).whisker [] N'
  have := (Congr.mul_left hu (s.mul_right hc)).trans
    ((Congr.of_eq (by simp [mul_assoc])).trans
      ((z.mul_right (mul_mem_diagrams hfN hc)).trans (Congr.of_eq (one_mul _))))
  simpa [mateBetween, hf, whisker_whisker, mul_assoc] using this

/-- A strand added on the left moves to the right of the mate. -/
theorem mateBetween_whisker_left (h : S.IsDualPair P N u c) (h' : S.IsDualPair P' N' u' c')
    (hW : S.IsDualPair W M uW cW) (ha : a ∈ S.quiver.diagrams k P P') :
    S.Congr lam (N' ++ M) (N ++ M)
      (mateBetween (N ++ M) (N' ++ M) (u * S.quiver.whisker k N P uW)
        (S.quiver.whisker k W M c' * cW) (S.quiver.whisker k W [] a))
      (S.quiver.whisker k [] M (mateBetween N N' u c' a)) := by
  set f := u * S.quiver.whisker k N [] a with hf
  set g := S.quiver.whisker k [] N' a * c' with hg
  have hgm : g ∈ S.quiver.diagrams k (P ++ N') [] :=
    mul_mem_diagrams (by simpa using whisker_mem_diagrams [] N' ha) h'.counit_mem
  have hu : S.quiver.whisker k [] (N' ++ M) u ∈
      S.quiver.diagrams k (N' ++ M) (N ++ P ++ N' ++ M) := by
    simpa using whisker_mem_diagrams [] (N' ++ M) h.unit_mem
  have hNg : S.quiver.whisker k N M g ∈ S.quiver.diagrams k (N ++ P ++ N' ++ M) (N ++ M) := by
    simpa using whisker_mem_diagrams N M hgm
  have hcW : S.quiver.whisker k (N ++ M) [] cW ∈
      S.quiver.diagrams k (N ++ M ++ W ++ M) (N ++ M) := by
    simpa using whisker_mem_diagrams (N ++ M) [] hW.counit_mem
  have s : S.Congr lam (N ++ P ++ N' ++ M) (N ++ M ++ W ++ M)
      (S.quiver.whisker k N (P ++ N' ++ M) uW * S.quiver.whisker k (N ++ M ++ W) M g)
      (S.quiver.whisker k N M g * S.quiver.whisker k N M uW) := by
    simpa using slide (S := S) (lam := lam) (u := N) (m := []) (v := M) hW.unit_mem hgm
  have z : S.Congr lam (N ++ M) (N ++ M)
      (S.quiver.whisker k N M uW * S.quiver.whisker k (N ++ M) [] cW) 1 := by
    simpa [whisker_whisker] using (hW.zigzag_right (lam + S.quiver.pathWeight [])).whisker N []
  have := (Congr.mul_left hu (s.mul_right hcW)).trans
    ((Congr.of_eq (by simp [mul_assoc])).trans
      (((Congr.mul_left (mul_mem_diagrams hu hNg) z)).trans (Congr.of_eq (mul_one _))))
  simpa [mateBetween, hg, whisker_whisker, mul_assoc] using this

end TwoPresentation

end Canon

end
