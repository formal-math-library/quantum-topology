/-
Invariance of the kernels of tangle diagrams.
-/
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.ElementaryRelations
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.KernelToModules
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.TangleKernelInvariance
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TransformComposition

/-!
# Invariance of the kernels of tangle diagrams

The relations between elementary tangles are known for complexes of modules and one sign of the
torus action.  The kernels for the opposite action are the transports of those for the given one,
and complexes of coherent sheaves lie fully faithfully among complexes of modules, so isotopic
diagrams have isomorphic kernels for both signs.  The kernel of a stack is the convolution of the
kernels, as convolution is associative and unital.

## Main results

* `KernelCalculus.StatementNotions.CautisKamnitzer.nonempty_tangleKernel_iso_of_isotopic`
* `KernelCalculus.StatementNotions.CautisKamnitzer.nonempty_tangleKernel_stack_iso`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer
  KernelCalculus.CautisKamnitzer Diagram.Layered

open FurtherTheory EquivariantSheaf KernelCalculus.FurtherTheory.EquivariantSheaf TangleDiagram
  StatementNotions.EquivariantSheaf

noncomputable section

namespace KernelCalculus.StatementNotions.CautisKamnitzer

open _root_.StatementNotions.CautisKamnitzer

variable {N : ℕ} {u m v : List Bool}

/-! ### The opposite action -/

section Opposite

/-- The transport of a twisted coherent sheaf in one degree to the opposite action. -/
theorem nonempty_transport_toModules_iso {P : Type} [Preorder P] {X X' : GradedRingDiagram P}
    [IsSmoothVariety X] [IsSmoothVariety X'] (e : Inversion X' X) {M : X.Modules}
    (hM : IsCoherent M) {M' : X'.Modules} (hM' : IsCoherent M') (f : M' ≅ e.restriction.obj M)
    (n : ℤ) {k k' : ℤ} (hk : -k + -k' = 0) {K : BoundedDerived X} (hK : K = ofSheaf M hM n k)
    {K' : BoundedDerived X'} (hK' : K' = ofSheaf M' hM' n k') :
    Nonempty (e.transport.obj ((toModules X).obj K) ≅ (toModules X').obj K') := by
  subst hK'
  exact (nonempty_transport_ofSheaf e hM f n hk hK rfl).map
    fun g => g ≪≫ (ofSheafToModules M' hM' n k').symm

variable {s s' : ℤ} {w w' : Fin 2 → ℤ} (hs : -2 * s + -2 * s' = 0) (hw : w + w' = 0)

/-- The kernel of a diagram for the opposite action. -/
theorem nonempty_transport_toModules_tangleKernel_iso (D : TangleDiagram u v) (hN : D.width ≤ N)
    (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty ((chartPairInversion hs hw hv hu).transport.obj
      ((toModules _).obj (TangleKernel.tangleKernel s w D hN)) ≅
        (toModules _).obj (TangleKernel.tangleKernel s' w' D hN)) := by
  obtain ⟨f⟩ := nonempty_toModules_tangleKernel_iso s w D hN
  obtain ⟨g⟩ := nonempty_toModules_tangleKernel_iso s' w' D hN
  obtain rfl : s' = -s := by omega
  obtain ⟨h⟩ := isTransport_evaluate hs hw
    (cap := capFamily s w) (cup := cupFamily s w) (cross := crossingFamily s w)
    (cap' := capFamily (-s) w') (cup' := cupFamily (-s) w') (cross' := crossingFamily (-s) w')
    (fun k i ha hb => nonempty_transport_toModules_iso (chartPairInversion hs hw ha hb) _ _
      (capSheafIso hs hw ha hb i) 0 (by ring) rfl rfl)
    (fun k i ha hb => nonempty_transport_toModules_iso (chartPairInversion hs hw ha hb) _ _
      (cupSheafIso hs hw hb ha i) 0 (by ring) rfl rfl)
    (fun l k i ha hb => by
      obtain rfl : ha = hb := rfl
      exact match l with
        | 0 => nonempty_transport_toModules_iso (chartPairInversion hs hw ha ha) _ _
          (crossingSheafIso hs hw ha i) (-1) (by ring) rfl rfl
        | 1 => nonempty_transport_toModules_iso (chartPairInversion hs hw ha ha) _ _
          (twistedCrossingSheafIso hs hw ha i) 1 (by ring) rfl rfl
        | 2 => nonempty_transport_toModules_iso (chartPairInversion hs hw ha ha) _ _
          (crossingSheafIso hs hw ha i) 1 (by ring) rfl rfl
        | 3 => nonempty_transport_toModules_iso (chartPairInversion hs hw ha ha) _ _
          (twistedCrossingSheafIso hs hw ha i) (-1) (by ring) rfl rfl) D hv hu
  exact ⟨(chartPairInversion hs hw hv hu).transport.mapIso f ≪≫ h ≪≫ g.symm⟩

end Opposite

/-! ### Isotopic diagrams -/

/-- Isotopic diagrams have isomorphic kernels if the torus has weight `2` on a step of `z`. -/
theorem nonempty_tangleKernel_neg_one_iso (w : Fin 2 → ℤ) {D D' : TangleDiagram u v}
    (h : D.Isotopic D') (hD : D.width ≤ N) (hD' : D'.width ≤ N) :
    Nonempty (TangleKernel.tangleKernel (-1) w D hD ≅ TangleKernel.tangleKernel (-1) w D' hD') := by
  have hv := (length_le_width D).2.trans hD
  have hu := (length_le_width D).1.trans hD
  have hw := neg_add_cancel w
  have key {d : ℤ} (hd : -2 * 1 + d = 0) : Nonempty ((chartPairInversion hd hw hv hu).transport.obj
      ((toModules _).obj (TangleKernel.tangleKernel 1 (-w) D hD)) ≅
        (chartPairInversion hd hw hv hu).transport.obj
          ((toModules _).obj (TangleKernel.tangleKernel 1 (-w) D' hD'))) := by
    obtain rfl : d = 2 := by omega
    obtain ⟨a⟩ := nonempty_transport_tangleKernel_iso (-w) hw D hD hv hu
    obtain ⟨b⟩ := nonempty_transport_tangleKernel_iso (-w) hw D' hD' hv hu
    obtain ⟨e⟩ := nonempty_tangleKernel_iso_of_isotopic (w := w) eventualKernelRelations h hD hD'
      hv hu
    exact ⟨a ≪≫ e ≪≫ b.symm⟩
  have hs : -2 * 1 + -2 * -1 = (0 : ℤ) := by norm_num
  obtain ⟨f⟩ := nonempty_transport_toModules_tangleKernel_iso hs hw D hD hv hu
  obtain ⟨g⟩ := nonempty_transport_toModules_tangleKernel_iso hs hw D' hD' hv hu
  obtain ⟨e⟩ := key hs
  exact ⟨(toModules _).preimageIso (f.symm ≪≫ e ≪≫ g)⟩

/-- **Isotopic diagrams have isomorphic kernels**, for both signs of the torus action. -/
theorem nonempty_tangleKernel_iso_of_isotopic {s : ℤ} (hs : s = -1 ∨ s = 1) (w : Fin 2 → ℤ)
    {D D' : TangleDiagram u v} (h : D.Isotopic D') (hD : D.width ≤ N) (hD' : D'.width ≤ N) :
    Nonempty (TangleKernel.tangleKernel s w D hD ≅ TangleKernel.tangleKernel s w D' hD') := by
  obtain rfl | rfl := hs
  · exact nonempty_tangleKernel_neg_one_iso w h hD hD'
  · have hv := (length_le_width D).2.trans hD
    have hu := (length_le_width D).1.trans hD
    have hw := neg_add_cancel w
    have hs : -2 * -1 + -2 * 1 = (0 : ℤ) := by norm_num
    obtain ⟨e⟩ := nonempty_tangleKernel_neg_one_iso (-w) h hD hD'
    obtain ⟨f⟩ := nonempty_transport_toModules_tangleKernel_iso hs hw D hD hv hu
    obtain ⟨g⟩ := nonempty_transport_toModules_tangleKernel_iso hs hw D' hD' hv hu
    exact ⟨(toModules _).preimageIso (f.symm ≪≫
      (chartPairInversion hs hw hv hu).transport.mapIso ((toModules _).mapIso e) ≪≫ g)⟩

/-! ### Stacks of diagrams -/

/-- Convolution with a composite.  The functors are variables with equations. -/
theorem nonempty_iso_convolve_convolve {ι κ P Q : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
    [LinearOrder κ] [Fintype κ] [Nonempty κ] [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
    {Y : GradedRingDiagram {s : Finset ι // s.Nonempty}}
    {Z : GradedRingDiagram {s : Finset κ // s.Nonempty}} {W : GradedRingDiagram Q}
    [IsSmoothVariety X] [IsSmoothProjective Y] [IsSmoothProjective Z] [IsSmoothVariety W]
    {J : BoundedDerived (X.prod Y)} {K : BoundedDerived (Y.prod Z)} {L : BoundedDerived (Z.prod W)}
    {A : BoundedDerived (X.prod Z)} {B : BoundedDerived (X.prod W)} {C : BoundedDerived (Y.prod W)}
    {F : BoundedDerived (X.prod Z) ⥤ BoundedDerived (X.prod W)}
    {G : BoundedDerived (Y.prod Z) ⥤ BoundedDerived (Y.prod W)}
    {H : BoundedDerived (X.prod Y) ⥤ BoundedDerived (X.prod Z)}
    {E : BoundedDerived (X.prod Y) ⥤ BoundedDerived (X.prod W)} (hB : B = F.obj A)
    (hC : C = G.obj K) (e : Nonempty (A ≅ H.obj J)) (hF : F = convolve L) (hG : G = convolve L)
    (hH : H = convolve K) (hE : E = convolve C) : Nonempty (B ≅ E.obj J) := by
  subst hF hG hH hB hC hE
  exact e.map fun e => (convolve L).mapIso e ≪≫ convolveAssocIso J K L

section Stack

variable {s : ℤ} {w : Fin 2 → ℤ}

/-- Convolution with the kernel of the identity changes nothing. -/
theorem nonempty_convolve_diagonalKernel_iso {a n : ℕ} {ha : a ≤ N} (hn : n ≤ N)
    (K : BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram hn (-2 * s) w))) :
    Nonempty ((convolve (TangleKernel.diagonalKernel s w hn)).obj K ≅ K) := by
  let := wordOrder n
  obtain ⟨e⟩ :=
    nonempty_kernelComp_diagonalSheaf_left hn (-2 * s) w _ (isBoundedCoherent_toModules K)
  exact ⟨(toModules _).preimageIso (appComp (convolveToModules _) K ≪≫
    ((convolution _ _ _).mapIso (diagonalKernelToModules s w hn)).app _ ≪≫ e)⟩

/-- The kernel of two sequences of layers, one below the other, is the convolution. -/
theorem nonempty_pathKernel_append_iso {u : List Bool} (ls : List TangleLayer)
    {ls' : List TangleLayer} (h : IsTanglePath u ls m) (h' : IsTanglePath m ls' v)
    (h'' : IsTanglePath u (ls ++ ls') v)
    (hN : ∀ l ∈ ls, (l.cod opposite PEmpty.elim).length ≤ N)
    (hN' : ∀ l ∈ ls', (l.cod opposite PEmpty.elim).length ≤ N)
    (hN'' : ∀ l ∈ ls ++ ls', (l.cod opposite PEmpty.elim).length ≤ N)
    (hv : v.length ≤ N) (hm : m.length ≤ N) (hu : u.length ≤ N) :
    Nonempty (TangleKernel.pathKernel s w (ls ++ ls') h'' hN'' hv hu ≅
      (convolve (TangleKernel.pathKernel s w ls h hN hm hu)).obj
        (TangleKernel.pathKernel s w ls' h' hN' hv hm)) := by
  induction ls generalizing u with
  | nil =>
    obtain rfl : u = m := h
    exact (nonempty_convolve_diagonalKernel_iso hm _).map Iso.symm
  | cons l ls ih =>
    obtain ⟨rfl, h⟩ := h
    let := wordOrder m.length
    let := wordOrder (l.cod opposite PEmpty.elim).length
    exact nonempty_iso_convolve_convolve rfl rfl (ih h h''.2 (fun l hl => hN l (by simp [hl]))
      (fun l hl => hN'' l (by simp [List.mem_append.1 hl])) (hN l (by simp))) rfl rfl rfl rfl

/-- **The kernel of a diagram placed below another is the convolution of the two kernels.** -/
theorem nonempty_tangleKernel_stack_iso (T : TangleDiagram u m) (T' : TangleDiagram m v)
    (hT : T.width ≤ N) (hT' : T'.width ≤ N) (h : (T.stack T').width ≤ N) :
    Nonempty (TangleKernel.tangleKernel s w (T.stack T') h ≅
      (convolve (TangleKernel.tangleKernel s w T hT)).obj
        (TangleKernel.tangleKernel s w T' hT')) :=
  nonempty_pathKernel_append_iso T.1 T.2 T'.2 _ _ _ _ _ _ _

end Stack

end KernelCalculus.StatementNotions.CautisKamnitzer

end
