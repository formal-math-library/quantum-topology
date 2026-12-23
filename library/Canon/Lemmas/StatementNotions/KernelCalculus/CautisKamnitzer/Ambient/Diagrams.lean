/-
The kernel of a diagram does not depend on the ambient space.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Ambient.Kernels

/-!
# The kernel of a diagram in a larger ambient space

If the blocks of length `N` hold every line of a diagram, the transport from longer blocks takes
the kernel of the diagram there to its kernel in the smaller space.

## Main results

* `KernelCalculus.CautisKamnitzer.nonempty_transport_tangleKernel`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Limits Diagram Diagram.Layered

open ZeroObject

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open TangleDiagram

variable (w : Fin 2 → ℤ) {N M : ℕ} (h : N ≤ M)

/-- Families of kernels from `a` points to `b` points. -/
@[reducible] def KernelFamily (N a b : ℕ) : Type 1 := ∀ (ha : a ≤ N) (hb : b ≤ N),
  DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules

/-- The transport takes the kernel in the larger space to that in the smaller. -/
def IsAmbientPair (a b : ℕ) (x : KernelFamily w N a b) (y : KernelFamily w M a b) : Prop :=
  ∀ (ha : a ≤ N) (hb : b ≤ N), Nonempty ((ambientTransport w h ha (ha.trans h) hb (hb.trans h)).obj
    (y (ha.trans h) (hb.trans h)) ≅ x ha hb)

variable {w h}

theorem isAmbientPair_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {x : KernelFamily w N a b}
    {y : KernelFamily w M a b} (hxy : IsAmbientPair w h a b x y) :
    IsAmbientPair w h a' b' (cast (congrArg₂ (KernelFamily w N) ha hb) x)
      (cast (congrArg₂ (KernelFamily w M) ha hb) y) := by
  subst ha hb
  exact hxy

theorem isAmbientPair_comp {a b c : ℕ} (hb : b ≤ N) {x : KernelFamily w N b c}
    {y : KernelFamily w M b c} (hx : IsAmbientPair w h b c x y) {x' : KernelFamily w N a b}
    {y' : KernelFamily w M a b} (hx' : IsAmbientPair w h a b x' y') :
    IsAmbientPair w h a c
      (fun ha hc =>
        if hb : b ≤ N then
          letI := wordOrder b
          ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
            (x hb hc)).obj (x' ha hb)
        else 0)
      (fun ha hc =>
        if hb : b ≤ M then
          letI := wordOrder b
          ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
            (y hb hc)).obj (y' ha hb)
        else 0) := by
  intro ha hc
  let := wordOrder b
  simp only [dif_pos hb, dif_pos (hb.trans h)]
  obtain ⟨e⟩ := nonempty_transport_convolution w h ha (ha.trans h) hb (hb.trans h) hc (hc.trans h)
    (y (hb.trans h) (hc.trans h)) (y' (ha.trans h) (hb.trans h))
  exact ⟨e ≪≫ ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w)
      (chartDiagram hc 2 w)).mapIso (hx hb hc).some).app _ ≪≫
    ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj _).mapIso
      (hx' ha hb).some⟩

theorem isAmbientPair_layerValue : ∀ l : TangleLayer,
    IsAmbientPair w h _ _
      (layerValue (K := KernelFamily w N) (fun _ i ha hb => capKernel w ha hb i)
        (fun _ i ha hb => cupKernel w ha hb i) (fun t _ i ha _ => crossingKernel w ha t i) l)
      (layerValue (K := KernelFamily w M) (fun _ i ha hb => capKernel w ha hb i)
        (fun _ i ha hb => cupKernel w ha hb i) (fun t _ i ha _ => crossingKernel w ha t i) l)
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl x), q) => by
    rw [layerValue, layerValue]
    exact isAmbientPair_cast (TangleDiagram.length_append_nil p q).symm
      (TangleDiagram.length_append_pair p q (!x) x).symm
      fun ha hb => nonempty_transport_capKernel w h ha (ha.trans h) hb (hb.trans h) _
  | (p, .inr (.inr (.inl x)), q) => by
    rw [layerValue, layerValue]
    exact isAmbientPair_cast (TangleDiagram.length_append_pair p q x (!x)).symm
      (TangleDiagram.length_append_nil p q).symm
      fun ha hb => nonempty_transport_cupKernel w h hb (hb.trans h) ha (ha.trans h) _
  | (p, .inr (.inr (.inr (x, y, o))), q) => by
    rw [layerValue, layerValue]
    exact isAmbientPair_cast (TangleDiagram.length_append_pair p q y x).symm
      (TangleDiagram.length_append_pair p q x y).symm
      fun ha _ => nonempty_transport_crossingKernel w h ha (ha.trans h) _ _

theorem isAmbientPair_pathValue : ∀ (u : List Bool) (ls : List TangleLayer) (v : List Bool)
    (hp : IsTanglePath u ls v),
    (∀ l ∈ ls, (l.cod Bool.not PEmpty.elim).length ≤ N) →
    IsAmbientPair w h v.length u.length
      (pathValue (K := KernelFamily w N)
        (fun _ ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w))
        (fun {_ b _} Q P ha hc =>
          if hb : b ≤ N then
            letI := wordOrder b
            ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
              (Q hb hc)).obj (P ha hb)
          else 0)
        (fun _ i ha hb => capKernel w ha hb i) (fun _ i ha hb => cupKernel w ha hb i)
        (fun t _ i ha _ => crossingKernel w ha t i) u ls v hp)
      (pathValue (K := KernelFamily w M)
        (fun _ ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w))
        (fun {_ b _} Q P ha hc =>
          if hb : b ≤ M then
            letI := wordOrder b
            ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
              (Q hb hc)).obj (P ha hb)
          else 0)
        (fun _ i ha hb => capKernel w ha hb i) (fun _ i ha hb => cupKernel w ha hb i)
        (fun t _ i ha _ => crossingKernel w ha t i) u ls v hp)
  | u, [], v, hp, _ => by
    obtain rfl : u = v := hp
    simp -implicitDefEqProofs only [pathValue, cast_eq]
    intro ha hb
    obtain rfl : ha = hb := rfl
    exact nonempty_transport_diagonal w h ha (ha.trans h)
  | _, l :: ls, v, hp, hls => by
    obtain ⟨rfl, hp'⟩ := hp
    simp -implicitDefEqProofs only [pathValue, cast_eq]
    exact isAmbientPair_comp (b := (l.cod opposite PEmpty.elim).length)
      (hls l List.mem_cons_self) (isAmbientPair_layerValue l)
      (isAmbientPair_pathValue _ ls v hp' fun l' hl' => hls l' (List.mem_cons_of_mem _ hl'))

/-- **The kernel of a diagram does not depend on the ambient space.** -/
theorem nonempty_transport_tangleKernel {u v : List Bool} (D : TangleDiagram u v)
    (hD : D.width ≤ N) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty ((ambientTransport w h hv (hv.trans h) hu (hu.trans h)).obj
        (tangleKernel w D M (hv.trans h) (hu.trans h)) ≅ tangleKernel w D N hv hu) := by
  refine isAmbientPair_pathValue u D.1 v D.2 (fun l hl => le_trans ?_ hD) hv hu
  refine le_trans ?_ (le_max_right _ _)
  have key : ∀ (ns : List ℕ), ∀ k ∈ ns, k ≤ ns.foldr max 0 := by
    intro ns
    induction ns with
    | nil => intro k hk; cases hk
    | cons a ns ih =>
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact le_max_left _ _
      · exact (ih k hk).trans (le_max_right _ _)
  exact key _ _ (List.mem_map.2 ⟨l, hl, rfl⟩)

end KernelCalculus.CautisKamnitzer

end
