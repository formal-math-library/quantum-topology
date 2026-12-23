/-
The transforms of composites of the elementary kernels of tangle diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.StatementNotions.CautisKamnitzer.KernelToModules
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformComposition

/-!
# Composites of elementary kernels and of their transforms

The pieces of a tangle diagram are scanned from the top down.  The transform of the composite of
their kernels is the composite of their transforms.

## Main results

* `StatementNotions.CautisKamnitzer.length_eq_of_steps`: the number of strands at the bottom.
* `StatementNotions.CautisKamnitzer.nonempty_transform_diagonalKernel_iso`
* `StatementNotions.CautisKamnitzer.nonempty_transform_iso_of_steps`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer Diagram.Layered

open FurtherTheory EquivariantSheaf TangleKernel

noncomputable section

namespace StatementNotions.CautisKamnitzer

/-- **The number of points on the bottom line** of a diagram, if the pieces from the top down change
the number of points as they should. -/
theorem length_eq_of_steps {u v : List Bool} {ls : List TangleLayer} (h : IsTanglePath u ls v)
    {n : ℕ → ℕ} (h₀ : n 0 = v.length)
    (hcap : ∀ j p q x, ls.reverse[j]? = some (p, .inr (.inl x), q) → n (j + 1) = n j + 2)
    (hcup : ∀ j p q x, ls.reverse[j]? = some (p, .inr (.inr (.inl x)), q) → n j = n (j + 1) + 2)
    (hcross : ∀ j p q x, ls.reverse[j]? = some (p, .inr (.inr (.inr x)), q) → n (j + 1) = n j) :
    n ls.length = u.length := by
  induction ls generalizing u with
  | nil => exact h₀.trans (congrArg List.length (show u = v from h)).symm
  | cons l ls ih =>
    have hlift {j : ℕ} {l' : TangleLayer} (hj : ls.reverse[j]? = some l') :
        (l :: ls).reverse[j]? = some l' := by
      rw [List.reverse_cons, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hj).1, hj]
    have hl : (l :: ls).reverse[ls.length]? = some l := by simp
    have hn := ih h.2 (fun j p q x hj => hcap j p q x (hlift hj))
      (fun j p q x hj => hcup j p q x (hlift hj)) fun j p q x hj => hcross j p q x (hlift hj)
    rw [show u = l.dom opposite PEmpty.elim from h.1, List.length_cons]
    obtain ⟨p, f | x | x | x, q⟩ := l
    · exact f.elim
    · rw [hcap _ p q x hl, hn]
      simp [Layer.cod, Layer.dom, Piece.cod, Piece.dom]
      omega
    · have := hcup _ p q x hl
      rw [hn] at this
      simp [Layer.cod, Layer.dom, Piece.cod, Piece.dom] at this ⊢
      omega
    · rw [hcross _ p q x hl, hn]
      simp [Layer.cod, Layer.dom, Piece.cod, Piece.dom]

variable {N : ℕ} (s : ℤ) (w : Fin 2 → ℤ)

/-- **The transform of the kernel of the identity is the identity.** -/
theorem nonempty_transform_diagonalKernel_iso {n : ℕ} (hn : n ≤ N) :
    Nonempty (transform (diagonalKernel s w hn) ≅ 𝟭 _) := by
  let := wordOrder n
  let Y := chartDiagram hn (-2 * s) w
  let ι : BoundedDerived Y ⥤ (isBoundedCoherent Y).FullSubcategory :=
    (isBoundedCoherent Y).lift (toModules Y) isBoundedCoherent_toModules
  exact ⟨Functor.fullyFaithfulCancelRight (toModules Y) <|
    transformToModules _ ≪≫
      Functor.isoWhiskerLeft (toModules Y)
        ((fourierMukai Y Y).mapIso (diagonalKernelToModules s w hn)) ≪≫
      Functor.isoWhiskerLeft ι (fourierMukaiDiagonalSheafIso hn (-2 * s) w) ≪≫
      (Functor.leftUnitor _).symm⟩

variable {s w}

/-- **Convolution is associative and its transform is the composite of the transforms.** -/
theorem nonempty_convolve_assoc_and_transform_convolve {a b c d : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    {hc : c ≤ N} {hd : d ≤ N}
    (A : BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram hb (-2 * s) w)))
    (B : BoundedDerived ((chartDiagram hb (-2 * s) w).prod (chartDiagram hc (-2 * s) w)))
    (C : BoundedDerived ((chartDiagram hc (-2 * s) w).prod (chartDiagram hd (-2 * s) w))) :
    Nonempty ((convolve C).obj ((convolve B).obj A) ≅ (convolve ((convolve C).obj B)).obj A) ∧
      Nonempty (transform ((convolve B).obj A) ≅ transform A ⋙ transform B) :=
  letI := wordOrder a
  letI := wordOrder b
  letI := wordOrder c
  ⟨⟨convolveAssocIso A B C⟩, ⟨transformConvolveIso A B⟩⟩

/-- **The transform of a composite of kernels is the composite of their transforms.** -/
theorem nonempty_transform_iso_of_steps {n : ℕ → {n // n ≤ N}}
    {K : ∀ j, BoundedDerived ((chartDiagram (n j).2 (-2 * s) w).prod
      (chartDiagram (n (j + 1)).2 (-2 * s) w))}
    {C : ∀ j, BoundedDerived ((chartDiagram (n 0).2 (-2 * s) w).prod
      (chartDiagram (n j).2 (-2 * s) w))}
    {F : ∀ j, BoundedDerived (chartDiagram (n 0).2 (-2 * s) w) ⥤
      BoundedDerived (chartDiagram (n j).2 (-2 * s) w)}
    (hC₀ : Nonempty (C 0 ≅ diagonalKernel s w (n 0).2))
    (hC : ∀ j, Nonempty (C (j + 1) ≅ (convolve (K j)).obj (C j)))
    (hF₀ : Nonempty (F 0 ≅ 𝟭 _)) (hF : ∀ j, Nonempty (F (j + 1) ≅ F j ⋙ transform (K j))) (r : ℕ) :
    Nonempty (transform (C r) ≅ F r) := by
  induction r with
  | zero =>
    let := wordOrder (n 0).1
    exact ⟨transformCongr hC₀.some ≪≫ (nonempty_transform_diagonalKernel_iso s w (n 0).2).some ≪≫
      hF₀.some.symm⟩
  | succ r ih =>
    let := wordOrder (n 0).1
    let := wordOrder (n r).1
    exact ⟨transformCongr (hC r).some ≪≫ transformConvolveIso (C r) (K r) ≪≫
      Functor.isoWhiskerRight ih.some (transform (K r)) ≪≫ (hF r).some.symm⟩

end StatementNotions.CautisKamnitzer

end
