/-
The cohomology of closed diagrams in a larger ambient space.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Ambient.Sheaves
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Kh.Unoriented
import Canon.Lemmas.StatementNotions.KernelCalculus.KernelAmbient.Transport

/-!
# The cohomology of a closed diagram and the ambient space

Transport from longer blocks takes the elementary kernels and convolutions to those of the shorter
blocks, so it takes the kernel of a diagram to its kernel, and it keeps cohomology on the point.
The induction over a diagram is made for arbitrary families of values, so that its check unfolds
no kernel.

## Main results

* `KernelCalculus.KhovanovStudies.KernelAmbient.nonempty_bigradedCohomology_unorientedKernel_ambient`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram Diagram.Layered
  CautisKamnitzer KernelCalculus.CautisKamnitzer

open CautisKamnitzer.TangleDiagram

open ZeroObject

noncomputable section

namespace KernelCalculus.KhovanovStudies.KernelAmbient

section Induction

universe u₁ u₂

variable {K : ℕ → ℕ → Sort u₁} {K' : ℕ → ℕ → Sort u₂} (R : ∀ a b, K a b → K' a b → Prop)

/-- A relation of values is kept by renaming the numbers of ends. -/
theorem rel_cast {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {x : K a b} {y : K' a b}
    (hxy : R a b x y) :
    R a' b' (cast (congrArg₂ K ha hb) x) (cast (congrArg₂ K' ha hb) y) := by
  subst ha hb
  exact hxy

variable {one : ∀ k, K k k} {one' : ∀ k, K' k k}
  {conv : ∀ {a b c}, K b c → K a b → K a c} {conv' : ∀ {a b c}, K' b c → K' a b → K' a c}
  {cap : ∀ k, Fin (k + 1) → K k (k + 2)} {cap' : ∀ k, Fin (k + 1) → K' k (k + 2)}
  {cup : ∀ k, Fin (k + 1) → K (k + 2) k} {cup' : ∀ k, Fin (k + 1) → K' (k + 2) k}
  {cross : Fin 4 → ∀ k, Fin (k + 1) → K (k + 2) (k + 2)}
  {cross' : Fin 4 → ∀ k, Fin (k + 1) → K' (k + 2) (k + 2)}
  {good : ℕ → Prop} (hone : ∀ k, R k k (one k) (one' k))
  (hconv : ∀ {a b c}, good b → ∀ {x : K b c} {x' : K' b c} {y : K a b} {y' : K' a b},
    R b c x x' → R a b y y' → R a c (conv x y) (conv' x' y'))
  (hcap : ∀ k i, R k (k + 2) (cap k i) (cap' k i))
  (hcup : ∀ k i, R (k + 2) k (cup k i) (cup' k i))
  (hcross : ∀ l k i, R (k + 2) (k + 2) (cross l k i) (cross' l k i))

include hcap hcup hcross in
/-- The values of a layer are related. -/
theorem rel_layerValue : ∀ l : TangleLayer,
    R _ _ (layerValue cap cup cross l) (layerValue cap' cup' cross' l)
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl x), q) => by
    rw [layerValue, layerValue]
    exact rel_cast R (length_append_nil p q).symm (length_append_pair p q (!x) x).symm (hcap _ _)
  | (p, .inr (.inr (.inl x)), q) => by
    rw [layerValue, layerValue]
    exact rel_cast R (length_append_pair p q x (!x)).symm (length_append_nil p q).symm (hcup _ _)
  | (p, .inr (.inr (.inr (x, y, o))), q) => by
    rw [layerValue, layerValue]
    exact rel_cast R (length_append_pair p q y x).symm (length_append_pair p q x y).symm
      (hcross _ _ _)

include hone hconv hcap hcup hcross in
/-- The values of a path through good rows are related. -/
theorem rel_pathValue : ∀ (u : List Bool) (ls : List TangleLayer) (v : List Bool)
    (hp : IsTanglePath u ls v), (∀ l ∈ ls, good (l.cod Bool.not PEmpty.elim).length) →
    R _ _ (pathValue one @conv cap cup cross u ls v hp)
      (pathValue one' @conv' cap' cup' cross' u ls v hp)
  | u, [], _, hp, _ => by
    rw [pathValue, pathValue]
    exact rel_cast R (congrArg List.length hp) rfl (hone u.length)
  | _, l :: ls, v, hp, hls => by
    rw [pathValue, pathValue]
    exact rel_cast R rfl (congrArg List.length hp.1).symm
      (hconv (hls l List.mem_cons_self) (rel_layerValue R hcap hcup hcross l)
        (rel_pathValue _ ls v hp.2 fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')))

end Induction

/-- A family over two proofs of one proposition holds if it holds at equal proofs. -/
theorem forall_of_forall_self {α : Prop} {P : α → α → Prop} (h : ∀ a, P a a) : ∀ a b, P a b :=
  fun a _ => h a

/-- Transport of a sheaf in one degree, twisted. -/
theorem nonempty_transport_shiftedSheaf {P P' : Type} [Preorder P] [Preorder P']
    {X : GradedRingDiagram P} {X' : GradedRingDiagram P'} {φ : GradedRingDiagram.Map X' X}
    (hφ : φ.IsReindexing) {M : X.Modules} {M' : X'.Modules} (e : M' ≅ hφ.restriction.obj M)
    (m k : ℤ) : Nonempty (hφ.transport.obj (shiftedSheaf M m k) ≅ shiftedSheaf M' m k) := by
  obtain ⟨t⟩ := nonempty_transport_twist hφ k
    ((DerivedCategory.singleFunctor X.Modules m).obj M)
  exact ⟨t ≪≫ (X'.derivedTwist k).mapIso
    ((hφ.restriction.mapDerivedCategorySingleFunctor m).app M ≪≫
      (DerivedCategory.singleFunctor X'.Modules m).mapIso e.symm)⟩

variable (w : Fin 2 → ℤ) {N M : ℕ} (h : N ≤ M)

/-- The transport of kernels from the larger ambient space. -/
@[reducible] def fromLarger {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) :
    DerivedCategory ((chartDiagram (ha.trans h) 2 w).prod
        (chartDiagram (hb.trans h) 2 w)).Modules ⥤
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules :=
  (isReindexing_ambientPairMap h 2 w ha (ha.trans h) hb (hb.trans h)).transport

/-- The kernel in the larger space restricts to that in the smaller. -/
def Restricts (a b : ℕ)
    (x : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (y : ∀ (ha : a ≤ M) (hb : b ≤ M),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) : Prop :=
  ∀ (ha : a ≤ N) (hb : b ≤ N),
    Nonempty ((fromLarger w h ha hb).obj (y (ha.trans h) (hb.trans h)) ≅ x ha hb)

variable {w h}

/-- Composites of kernels that restrict restrict. -/
theorem restricts_convolution {a b c : ℕ} (hb : b ≤ N)
    {x : ∀ (hb' : b ≤ N) (hc : c ≤ N),
      DerivedCategory ((chartDiagram hb' 2 w).prod (chartDiagram hc 2 w)).Modules}
    {y : ∀ (hb' : b ≤ M) (hc : c ≤ M),
      DerivedCategory ((chartDiagram hb' 2 w).prod (chartDiagram hc 2 w)).Modules}
    (hx : Restricts w h b c x y)
    {x' : ∀ (ha : a ≤ N) (hb' : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb' 2 w)).Modules}
    {y' : ∀ (ha : a ≤ M) (hb' : b ≤ M),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb' 2 w)).Modules}
    (hx' : Restricts w h a b x' y') :
    Restricts w h a c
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
  obtain ⟨e⟩ := nonempty_transport_convolution (isReindexing_ambientMap h ha (ha.trans h) 2 w)
    (isReindexing_ambientMap h hc (hc.trans h) 2 w)
    (isReindexing_ambientMap h hb (hb.trans h) 2 w) rfl (y (hb.trans h) (hc.trans h))
    (y' (ha.trans h) (hb.trans h))
  exact ⟨e ≪≫ ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w)
      (chartDiagram hc 2 w)).mapIso (hx hb hc).some).app _ ≪≫
    ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj _).mapIso
      (hx' ha hb).some⟩

/-- The kernel of an identity restricts. -/
theorem restricts_diagonal (k : ℕ) :
    Restricts w h k k (fun ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w))
      (fun ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w)) :=
  forall_of_forall_self fun ha =>
    ⟨((isReindexing_ambientPairMap h 2 w ha (ha.trans h) ha
        (ha.trans h)).restriction.mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso
        (diagonalSheafAmbientIso h ha (ha.trans h) 2 w).symm⟩

/-- The kernel of a cap restricts. -/
theorem restricts_capKernel (a : ℕ) (i : Fin (a + 1)) :
    Restricts w h a (a + 2) (fun ha hb => capKernel w ha hb i)
      (fun ha hb => capKernel w ha hb i) := fun ha hb =>
  nonempty_transport_shiftedSheaf _
    (capSheafAmbientIso h 2 w ha (ha.trans h) hb (hb.trans h) i) _ _

/-- The kernel of a cup restricts. -/
theorem restricts_cupKernel (a : ℕ) (i : Fin (a + 1)) :
    Restricts w h (a + 2) a (fun ha hb => cupKernel w ha hb i)
      (fun ha hb => cupKernel w ha hb i) := fun ha hb =>
  nonempty_transport_shiftedSheaf _
    (cupSheafAmbientIso h 2 w hb (hb.trans h) ha (ha.trans h) i) _ _

/-- The kernel of a crossing restricts. -/
theorem restricts_crossingKernel (l : Fin 4) (a : ℕ) (i : Fin (a + 1)) :
    Restricts w h (a + 2) (a + 2) (fun ha _ => crossingKernel w ha l i)
      (fun ha _ => crossingKernel w ha l i) :=
  forall_of_forall_self fun ha => match l with
  | 0 => nonempty_transport_shiftedSheaf _ (crossingSheafAmbientIso h 2 w ha (ha.trans h) i) _ _
  | 1 => nonempty_transport_shiftedSheaf _
      (twistedCrossingSheafAmbientIso h 2 w ha (ha.trans h) i) _ _
  | 2 => nonempty_transport_shiftedSheaf _ (crossingSheafAmbientIso h 2 w ha (ha.trans h) i) _ _
  | 3 => nonempty_transport_shiftedSheaf _
      (twistedCrossingSheafAmbientIso h 2 w ha (ha.trans h) i) _ _

variable (w h)

/-- **The kernel of a diagram without ends restricts.** -/
theorem nonempty_transport_tangleKernel (D : TangleDiagram [] []) (hD : D.width ≤ N) :
    Nonempty ((fromLarger w h (Nat.zero_le N) (Nat.zero_le N)).obj
        (tangleKernel w D M (Nat.zero_le M) (Nat.zero_le M)) ≅
      tangleKernel w D N (Nat.zero_le N) (Nat.zero_le N)) := by
  refine rel_pathValue (Restricts w h) (good := (· ≤ N)) (fun k => restricts_diagonal k)
    (fun hb _ _ _ _ hx hy => restricts_convolution hb hx hy) restricts_capKernel
    restricts_cupKernel restricts_crossingKernel [] D.1 [] D.2 (fun l hl => le_trans ?_ hD)
    (Nat.zero_le N) (Nat.zero_le N)
  exact le_max_of_le_right (List.le_max_of_le (List.mem_map_of_mem hl) le_rfl)

/-- **The cohomology of the unoriented kernel of a closed diagram does not depend on the ambient
space.** -/
theorem nonempty_bigradedCohomology_unorientedKernel_ambient (D : TangleDiagram [] [])
    (h : N ≤ M) (hD : D.width ≤ N) (i j : ℤ) :
    Nonempty (bigradedCohomology w (unorientedKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i j
      ≃ₗ[ℂ]
      bigradedCohomology w (unorientedKernel w D M (Nat.zero_le M) (Nat.zero_le M)) i j) := by
  -- transport keeps the cohomology on the point
  have tangle : ∀ i' j' : ℤ, Nonempty
      (bigradedCohomology w (tangleKernel w D N (Nat.zero_le N) (Nat.zero_le N)) i' j' ≃ₗ[ℂ]
        bigradedCohomology w (tangleKernel w D M (Nat.zero_le M) (Nat.zero_le M)) i' j') := by
    intro i' j'
    obtain ⟨e⟩ := nonempty_transport_tangleKernel w h D hD
    obtain ⟨f⟩ := DerivedCategory.nonempty_homology_mapDerivedCategory_iso
      (isReindexing_ambientPairMap h 2 w (Nat.zero_le N) (Nat.zero_le M) (Nat.zero_le N)
        (Nat.zero_le M)).restriction (tangleKernel w D M (Nat.zero_le M) (Nat.zero_le M)) i'
    exact ⟨(((evaluation _ _).obj (weightSite w N j')).mapIso ((ObjectProperty.ι _).mapIso
      ((DerivedCategory.homologyFunctor _ i').mapIso e.symm ≪≫ f))).toLinearEquiv⟩
  have key : ∀ (L : ℕ), ∀ i' j' : ℤ, Nonempty
      (bigradedCohomology w (tangleKernel w D L (Nat.zero_le L) (Nat.zero_le L)) i' j' ≃ₗ[ℂ]
        bigradedCohomology w (unorientedKernel w D L (Nat.zero_le L) (Nat.zero_le L))
          (i' + ((numPositive D : ℤ) - numNegative D))
          (j' - (2 * (numNegative D : ℤ) - numPositive D))) := fun L i' j' => by
    obtain ⟨e⟩ := nonempty_tangleKernel_iso_shiftTwist w D (Nat.zero_le L) (Nat.zero_le L)
    obtain ⟨f⟩ := nonempty_bigradedCohomology_shiftTwist w
      (unorientedKernel w D L (Nat.zero_le L) (Nat.zero_le L))
      ((numPositive D : ℤ) - numNegative D) (2 * (numNegative D : ℤ) - numPositive D) i' j'
    exact ⟨(((evaluation _ _).obj (weightSite w L j')).mapIso ((ObjectProperty.ι _).mapIso
      ((DerivedCategory.homologyFunctor _ i').mapIso e))).toLinearEquiv.trans f⟩
  have := key N (i - ((numPositive D : ℤ) - numNegative D))
    (j + (2 * (numNegative D : ℤ) - numPositive D))
  have hM := key M (i - ((numPositive D : ℤ) - numNegative D))
    (j + (2 * (numNegative D : ℤ) - numPositive D))
  rw [Int.sub_add_cancel, Int.add_sub_cancel] at this hM
  obtain ⟨a⟩ := this
  obtain ⟨b⟩ := hM
  obtain ⟨c⟩ := tangle (i - ((numPositive D : ℤ) - numNegative D))
    (j + (2 * (numNegative D : ℤ) - numPositive D))
  exact ⟨a.symm.trans (c.trans b)⟩

end KernelCalculus.KhovanovStudies.KernelAmbient

end
