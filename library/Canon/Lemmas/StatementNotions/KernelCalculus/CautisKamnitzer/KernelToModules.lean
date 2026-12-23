/-
The kernels of tangle diagrams as complexes of modules.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.TangleKernel
import Canon.Lemmas.StatementNotions.CautisKamnitzer.KernelInversion
import Canon.Lemmas.StatementNotions.EquivariantSheaf.TransformToModules
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.TwistDerivedTensor

/-!
# The kernels of tangle diagrams as complexes of modules

The kernel of a tangle diagram, an object of a bounded derived category of coherent sheaves, is as
a complex of modules the convolution of the kernels of its pieces.  For a diagram without ends this
compares its cohomology with that for the opposite action of the torus.

## Main results

* `KernelCalculus.StatementNotions.CautisKamnitzer.nonempty_toModules_tangleKernel_iso`
* `KernelCalculus.StatementNotions.CautisKamnitzer.nonempty_cohomology_tangleKernel_equiv`
-/

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram CautisKamnitzer Diagram.Layered

open FurtherTheory EquivariantSheaf TangleKernel StatementNotions.EquivariantSheaf

noncomputable section

namespace KernelCalculus.StatementNotions.CautisKamnitzer

open _root_.StatementNotions.CautisKamnitzer

/-- A component of an isomorphism of composite functors. -/
def appComp {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C] {F : A ⥤ B}
    {G : B ⥤ C} {F' : A ⥤ B'} {G' : B' ⥤ C} (α : F ⋙ G ≅ F' ⋙ G') (X : A) :
    G.obj (F.obj X) ≅ G'.obj (F'.obj X) :=
  α.app X

/-- A component of an isomorphism with the identity. -/
def appId {A : Type*} [Category* A] {F : A ⥤ A} (α : F ≅ 𝟭 A) (X : A) : F.obj X ≅ X :=
  α.app X

/-- A coherent sheaf in one degree as a complex of modules. -/
def singleToModules {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X] (n : ℤ) :
    single X n ⋙ toModules X ≅ (isCoherent X).ι ⋙ DerivedCategory.singleFunctor X.Modules n :=
  (Functor.associator (single X n) DerivedCategory.Bounded.ι _).symm ≪≫
    Functor.isoWhiskerRight (ObjectProperty.liftCompιIso _ _ _) _ ≪≫
    (isCoherent X).ι.mapDerivedCategorySingleFunctor n

/-- A coherent sheaf in one degree, twisted, as a complex of modules. -/
def ofSheafToModules {P : Type} [Preorder P] {X : GradedRingDiagram P} [IsSmoothVariety X]
    (M : X.Modules) (hM : IsCoherent M) (n k : ℤ) :
    (toModules X).obj (ofSheaf M hM n k) ≅ shiftedSheaf M n (-k) :=
  appComp (twistToModules k) _ ≪≫ (X.derivedTwist (-k)).mapIso
    (appComp (singleToModules X n) ⟨M, hM⟩ ≪≫
      (DerivedCategory.singleFunctor _ n).mapIso (Iso.refl M))

variable {N : ℕ} (s : ℤ) (w : Fin 2 → ℤ)

/-- The kernel of the identity as a complex of modules. -/
def diagonalKernelToModules {n : ℕ} (hn : n ≤ N) :
    (toModules _).obj (diagonalKernel s w hn) ≅
      (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf hn (-2 * s) w) :=
  ofSheafToModules _ (isCoherent_diagonalSheaf hn (-2 * s) w) 0 0 ≪≫
    appId (eqToIso (congrArg (derivedTwist _) neg_zero) ≪≫ derivedTwistZeroIso _) _

/-- The kernels of caps as complexes of modules. -/
@[reducible]
def capFamily (k : ℕ) (i : Fin (k + 1)) : ModuleFamily N (-2 * s) w k (k + 2) := fun ha hb =>
  (toModules _).obj (capKernel s w ha hb rfl i)

/-- The kernels of cups as complexes of modules. -/
@[reducible]
def cupFamily (k : ℕ) (i : Fin (k + 1)) : ModuleFamily N (-2 * s) w (k + 2) k := fun ha hb =>
  (toModules _).obj (cupKernel s w ha hb rfl i)

/-- The kernels of crossings as complexes of modules. -/
@[reducible] def crossingFamily (l : Fin 4) (k : ℕ) (i : Fin (k + 1)) :
    ModuleFamily N (-2 * s) w (k + 2) (k + 2) := fun ha hb =>
  (toModules _).obj (crossingKernel s w ha hb rfl rfl l i)

section Layer

variable {k a b i : ℕ} (hk : i < k + 1) (ha : a ≤ N) (hb : b ≤ N)

theorem cast_capFamily (h : b = a + 2) (hi : i < a + 1) (h₁ : k = a) (h₂ : k + 2 = b) :
    cast (congrArg₂ (ModuleFamily N (-2 * s) w) h₁ h₂) (capFamily s w k ⟨i, hk⟩) ha hb =
      (toModules _).obj (capKernel s w ha hb h ⟨i, hi⟩) := by
  subst h₁ h₂
  rw [cast_eq]

theorem cast_cupFamily (h : a = b + 2) (hi : i < b + 1) (h₁ : k + 2 = a) (h₂ : k = b) :
    cast (congrArg₂ (ModuleFamily N (-2 * s) w) h₁ h₂) (cupFamily s w k ⟨i, hk⟩) ha hb =
      (toModules _).obj (cupKernel s w ha hb h ⟨i, hi⟩) := by
  subst h₁ h₂
  rw [cast_eq]

theorem cast_crossingFamily (h : a = k + 2) (h' : b = k + 2) (l : Fin 4) (h₁ : k + 2 = a)
    (h₂ : k + 2 = b) :
    cast (congrArg₂ (ModuleFamily N (-2 * s) w) h₁ h₂) (crossingFamily s w l k ⟨i, hk⟩) ha hb =
      (toModules _).obj (crossingKernel s w ha hb h h' l ⟨i, hk⟩) := by
  subst h₁ h₂
  rw [cast_eq]

end Layer

/-- The kernel of a layer as a complex of modules. -/
theorem layerValue_eq_toModules : ∀ (l : TangleLayer)
    (hc : (l.cod opposite PEmpty.elim).length ≤ N) (hd : (l.dom opposite PEmpty.elim).length ≤ N),
    TangleDiagram.layerValue (capFamily s w) (cupFamily s w) (crossingFamily s w) l hc hd =
      (toModules _).obj (layerKernel s w l hc hd)
  | (_, .inl f, _), _, _ => f.elim
  | (p, .inr (.inl x), q), hc, hd => by
    rw [TangleDiagram.layerValue, layerKernel]
    exact cast_capFamily s w _ hc hd _ _ (TangleDiagram.length_append_nil p q).symm
      (TangleDiagram.length_append_pair p q (opposite x) x).symm
  | (p, .inr (.inr (.inl x)), q), hc, hd => by
    rw [TangleDiagram.layerValue, layerKernel]
    exact cast_cupFamily s w _ hc hd _ _ (TangleDiagram.length_append_pair p q x (opposite x)).symm
      (TangleDiagram.length_append_nil p q).symm
  | (p, .inr (.inr (.inr (x, y, o))), q), hc, hd => by
    rw [TangleDiagram.layerValue, layerKernel]
    exact cast_crossingFamily s w _ hc hd _ _ _ (TangleDiagram.length_append_pair p q y x).symm
      (TangleDiagram.length_append_pair p q x y).symm

/-- A convolution of kernels as a complex of modules. -/
theorem nonempty_toModules_iso_composeFamily {a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N)
    {L : BoundedDerived ((chartDiagram hb (-2 * s) w).prod (chartDiagram hc (-2 * s) w))}
    {K : BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram hb (-2 * s) w))}
    {M : BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram hc (-2 * s) w))}
    (hM : M = (convolve L).obj K) {P : ModuleFamily N (-2 * s) w a b}
    (hP : Nonempty ((toModules _).obj K ≅ P ha hb)) {Q : ModuleFamily N (-2 * s) w b c}
    (hQ : Q hb hc = (toModules _).obj L) {R : ModuleFamily N (-2 * s) w a c}
    (hR : R = composeFamily Q P) : Nonempty ((toModules _).obj M ≅ R ha hc) := by
  subst hM hR
  let := wordOrder b
  obtain ⟨f⟩ := hP
  rw [composeFamily, dif_pos hb, hQ]
  exact ⟨appComp (convolveToModules _) _ ≪≫ ((convolution _ _ _).obj _).mapIso f⟩

/-- The kernel of the identity as a complex of modules. -/
theorem nonempty_toModules_iso_diagonalFamily {a : ℕ} (ha : a ≤ N)
    {K : BoundedDerived ((chartDiagram ha (-2 * s) w).prod (chartDiagram ha (-2 * s) w))}
    (hK : K = diagonalKernel s w ha) {P : ModuleFamily N (-2 * s) w a a}
    (hP : P = diagonalFamily N (-2 * s) w a) : Nonempty ((toModules _).obj K ≅ P ha ha) := by
  subst hK hP
  exact ⟨diagonalKernelToModules s w ha⟩

/-- The convolution of the kernels of the layers as a complex of modules. -/
theorem nonempty_toModules_pathKernel_iso {u v : List Bool} (ls : List TangleLayer)
    (h : IsTanglePath u ls v) (hN : ∀ l ∈ ls, (l.cod opposite PEmpty.elim).length ≤ N)
    (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty ((toModules _).obj (pathKernel s w ls h hN hv hu) ≅
      TangleDiagram.pathValue (diagonalFamily N (-2 * s) w) composeFamily (capFamily s w)
        (cupFamily s w) (crossingFamily s w) u ls v h hv hu) := by
  induction ls generalizing u with
  | nil =>
    obtain rfl : u = v := h
    exact nonempty_toModules_iso_diagonalFamily s w hu rfl rfl
  | cons l ls ih =>
    obtain ⟨rfl, h₂⟩ := h
    have hl := hN l (by simp)
    exact nonempty_toModules_iso_composeFamily s w hv hl hu rfl
      (ih h₂ (fun l hl => hN l (by simp [hl])) hl) (layerValue_eq_toModules s w l hl hu) rfl

/-- **The kernel of a tangle diagram as a complex of modules** is the convolution of those of its
pieces. -/
theorem nonempty_toModules_tangleKernel_iso {u v : List Bool} (D : TangleDiagram u v)
    (hN : D.width ≤ N) :
    Nonempty ((toModules _).obj (TangleKernel.tangleKernel s w D hN) ≅
      D.evaluate (diagonalFamily N (-2 * s) w) composeFamily (capFamily s w) (cupFamily s w)
        (crossingFamily s w) ((TangleDiagram.length_le_width D).2.trans hN)
        ((TangleDiagram.length_le_width D).1.trans hN)) :=
  nonempty_toModules_pathKernel_iso s w D.1 D.2 _ _ _

/-- The transport of a coherent sheaf in one degree, twisted. -/
theorem nonempty_transport_ofSheaf {P : Type} [Preorder P] {X X' : GradedRingDiagram P}
    [IsSmoothVariety X] (e : Inversion X' X) {M : X.Modules} (hM : IsCoherent M) {M' : X'.Modules}
    (f : M' ≅ e.restriction.obj M) (n : ℤ) {k k' : ℤ} (hk : -k + k' = 0) {K : BoundedDerived X}
    (hK : K = ofSheaf M hM n k) {K' : DerivedCategory X'.Modules}
    (hK' : K' = shiftedSheaf M' n k') :
    Nonempty (e.transport.obj ((toModules X).obj K) ≅ K') := by
  subst hK hK'
  exact (nonempty_transport_shiftedSheaf e f n hk).map fun g =>
    e.transport.mapIso (ofSheafToModules M hM n k) ≪≫ g

section Opposite

variable {w' : Fin 2 → ℤ} (hw : w + w' = 0)

theorem isTransport_capFamily (k : ℕ) (i : Fin (k + 1)) :
    IsTransport (N := N) (show -2 * 1 + 2 = (0 : ℤ) by norm_num) hw k (k + 2) (capFamily 1 w k i)
      fun ha hb => CautisKamnitzer.capKernel w' ha hb i := fun ha hb =>
  nonempty_transport_ofSheaf (chartPairInversion _ hw ha hb) _ (capSheafIso _ hw ha hb i) 0
    (by simp) rfl rfl

theorem isTransport_cupFamily (k : ℕ) (i : Fin (k + 1)) :
    IsTransport (N := N) (show -2 * 1 + 2 = (0 : ℤ) by norm_num) hw (k + 2) k (cupFamily 1 w k i)
      fun ha hb => CautisKamnitzer.cupKernel w' ha hb i := fun ha hb =>
  nonempty_transport_ofSheaf (chartPairInversion _ hw ha hb) _ (cupSheafIso _ hw hb ha i) 0
    (by simp) rfl rfl

theorem isTransport_crossingFamily (l : Fin 4) (k : ℕ) (i : Fin (k + 1)) :
    IsTransport (N := N) (show -2 * 1 + 2 = (0 : ℤ) by norm_num) hw (k + 2) (k + 2)
      (crossingFamily 1 w l k i) fun ha _ => CautisKamnitzer.crossingKernel w' ha l i := by
  intro ha hb
  obtain rfl : ha = hb := rfl
  exact match l with
  | 0 => nonempty_transport_ofSheaf (chartPairInversion _ hw ha ha) _ (crossingSheafIso _ hw ha i)
    (-1) (by simp) rfl rfl
  | 1 => nonempty_transport_ofSheaf (chartPairInversion _ hw ha ha) _
    (twistedCrossingSheafIso _ hw ha i) 1 (by simp) rfl rfl
  | 2 => nonempty_transport_ofSheaf (chartPairInversion _ hw ha ha) _ (crossingSheafIso _ hw ha i)
    1 (by simp) rfl rfl
  | 3 => nonempty_transport_ofSheaf (chartPairInversion _ hw ha ha) _
    (twistedCrossingSheafIso _ hw ha i) (-1) (by simp) rfl rfl

/-- **The kernel of a tangle diagram for the opposite action.** -/
theorem nonempty_transport_tangleKernel_iso {u v : List Bool} (D : TangleDiagram u v)
    (hN : D.width ≤ N) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty ((chartPairInversion (show -2 * 1 + 2 = (0 : ℤ) by norm_num) hw hv hu).transport.obj
      ((toModules _).obj (TangleKernel.tangleKernel 1 w D hN)) ≅
        CautisKamnitzer.tangleKernel w' D N hv hu) := by
  obtain ⟨f⟩ := nonempty_toModules_tangleKernel_iso 1 w D hN
  obtain ⟨g⟩ := isTransport_evaluate _ hw (isTransport_capFamily w hw) (isTransport_cupFamily w hw)
    (isTransport_crossingFamily w hw) D hv hu
  exact ⟨(chartPairInversion _ hw hv hu).transport.mapIso f ≪≫ g⟩

include hw in
/-- **The cohomology of a diagram without ends for the opposite action** has its weights turned
round. -/
theorem nonempty_cohomology_tangleKernel_equiv (D : TangleDiagram [] []) (hN : D.width ≤ N)
    (i j : ℤ) :
    Nonempty (TangleKernel.cohomology 1 w (TangleKernel.tangleKernel 1 w D hN) i j ≃ₗ[ℂ]
      bigradedCohomology w' (CautisKamnitzer.tangleKernel w' D N (Nat.zero_le N) (Nat.zero_le N)) i
        (-j)) := by
  obtain ⟨e⟩ := nonempty_transport_tangleKernel_iso w hw D hN (Nat.zero_le N) (Nat.zero_le N)
  obtain ⟨j, rfl⟩ : ∃ k, j = -k := ⟨-j, (neg_neg j).symm⟩
  rw [neg_neg]
  let A : ((chartDiagram (Nat.zero_le N) 2 w').prod (chartDiagram (Nat.zero_le N) 2 w')).Site :=
    ⟨(⟨Finset.univ, Finset.univ_nonempty⟩, ⟨Finset.univ, Finset.univ_nonempty⟩), j⟩
  exact ⟨(((chartPairInversion _ hw _ _).homologyAtIso i _ A).symm ≪≫
    ((evaluation _ _).obj A).mapIso ((ObjectProperty.ι _).mapIso
      ((DerivedCategory.homologyFunctor _ i).mapIso e))).toLinearEquiv⟩

end Opposite

end KernelCalculus.StatementNotions.CautisKamnitzer

end
