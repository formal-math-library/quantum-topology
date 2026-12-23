import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

/-!
# The sum of stable classes along a fixed line

The abelian group structure on the stable homotopy classes `π^H(A/B; sh_T X)` is transported along
two chosen fixed lines.  We show that it does not depend on them: the sum of two classes is their
pinch sum along every fixed line orthogonal to `T`, as in Schwede, *Global homotopy theory*,
(3.1.10).  Two orthogonal lines give the same sum by the Eckmann-Hilton argument, and any two lines
have a third one orthogonal to both.

## Main results

* `CoordinateFree.GPrespectrum.lineSum_eq`: the sums along two fixed lines agree.
* `CoordinateFree.GPrespectrum.StableClasses.add_eq_lineSum`: the group structure of a general
  `A/B` is the sum along every fixed line.
* `CoordinateFree.GPrespectrum.homotopyGroup_add_eq_lineSum`: so is the sum of homotopy groups in
  the last circle coordinate.
* `CoordinateFree.GPrespectrum.StableClasses.map_lineSum`: maps of `G`-prespectra are additive.
-/

universe w u v v'

open CategoryTheory OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {A : Type v'} [TopologicalSpace A]
  {X : GPrespectrum.{w, u, v} 𝒰} {H : Subgroup G} {T T' T'' T₃ : 𝒰.indexingSet} {B : Set A}
  {a : G → A → A} {m n : ℕ}

/-- Reading the first circle coordinate on a line respects the pinch sums in the other circle
coordinates. -/
theorem StableRep.lineJoin_pinchAt (L : LineData T T') (i : Fin m) {W : 𝒰.indexingSet}
    (f g : X.CRep H T' B a (m + 1) W) :
    (pinchAt i.succ f g).lineJoin L (consSucc B a m) =
      pinchAt i (f.lineJoin L (consSucc B a m)) (g.lineJoin L (consSucc B a m)) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      have hc : c = Function.update c i (circleQuot t) := by rw [ht, Function.update_eq_self]
      rw [hc, pinchAt_update, StableRep.lineJoin_apply]
      show (pinchAt i.succ f g).toFun (_, (Fin.cons _ (Function.update c i _), y)) = _
      rw [Fin.cons_update, pinchAt_update]
      split_ifs <;>
      · rw [← Fin.cons_update]; rfl)

/-- Reading the first circle coordinate on a line is additive for the sums in the other circle
coordinates. -/
theorem StableClasses.lineJoin_addAtCls (L : LineData T T') (i : Fin m)
    (x y : X.cubeClasses H T' B a (m + 1)) :
    StableClasses.lineJoin L (consSucc B a m) (addAtCls i.succ x y) =
      addAtCls i (StableClasses.lineJoin L (consSucc B a m) x)
        (StableClasses.lineJoin L (consSucc B a m) y) := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
  have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
  have e := StableRep.lineJoin_pinchAt L i (f.stab hl) (g.stab hr)
  rw [StableRep.lineJoin_stab, StableRep.lineJoin_stab] at e
  exact congrArg StableRep.cls e

/-- The line of `M` over another indexing space orthogonal to it. -/
def LineData.over (M : LineData T T'') (h : T'.1 ⟂ M.V.1) (h₃ : T₃.1 = T'.1 ⊔ M.V.1) :
    LineData T' T₃ where
  V := M.V
  hT := h₃
  hTV := h
  e := M.e
  fix := M.fix

/-- A permutation of the circle coordinates of `(S¹)ᵐ × A`. -/
def permCube (A : Type v') [TopologicalSpace A] (τ : Equiv.Perm (Fin m)) :
    C((Fin m → OnePoint ℝ) × A, (Fin m → OnePoint ℝ) × A) :=
  ⟨fun y => (y.1 ∘ τ, y.2), (continuous_pi fun i => (continuous_apply (τ i)).comp
    continuous_fst).prodMk continuous_snd⟩

/-- A permutation of the circle coordinates preserves the collapsed subset. -/
theorem permCube_mem (τ : Equiv.Perm (Fin m)) :
    ∀ y ∈ cubeSet B m, permCube A τ y ∈ cubeSet B m :=
  fun _ h => h.imp_left fun ⟨i, hi⟩ => ⟨τ.symm i, by
    show _ = _
    simpa [permCube] using hi⟩

omit [TopologicalSpace G] in
/-- A permutation of the circle coordinates is equivariant. -/
theorem permCube_act (τ : Equiv.Perm (Fin m)) : ∀ g ∈ H, ∀ y,
    permCube A τ (cubeAct a m g y) = cubeAct a m g (permCube A τ y) :=
  fun _ _ _ => rfl

/-- Permuting the circle coordinates permutes the sums in these coordinates. -/
theorem StableClasses.comap_permCube_addAtCls (τ : Equiv.Perm (Fin m)) (i : Fin m)
    (x y : X.cubeClasses H T B a m) :
    StableClasses.comap (permCube A τ) (permCube_mem τ) (permCube_act τ) (addAtCls i x y) =
      addAtCls (τ i) (StableClasses.comap (permCube A τ) (permCube_mem τ) (permCube_act τ) x)
        (StableClasses.comap (permCube A τ) (permCube_mem τ) (permCube_act τ) y) := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  have stab : ∀ {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (f : X.CRep H T B a m V),
      (f.stab h).comap (permCube A τ) (permCube_mem τ) (permCube_act τ) =
        (f.comap (permCube A τ) (permCube_mem τ) (permCube_act τ)).stab h := fun h f =>
    StableRep.ext (ContinuousMap.ext fun ⟨p, _⟩ => by induction p using OnePoint.rec <;> rfl)
  have key : ∀ {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W),
      (pinchAt i f g).comap (permCube A τ) (permCube_mem τ) (permCube_act τ) =
        pinchAt (τ i) (f.comap (permCube A τ) (permCube_mem τ) (permCube_act τ))
          (g.comap (permCube A τ) (permCube_mem τ) (permCube_act τ)) := fun f g =>
    StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
      obtain ⟨t, ht⟩ := circleQuot_surjective (c (τ i))
      have hc : c = Function.update c (τ i) (circleQuot t) := by
        rw [ht, Function.update_eq_self]
      have hτ : ∀ s, Function.update c (τ i) s ∘ τ = Function.update (c ∘ τ) i s := fun s =>
        Function.update_comp_eq_of_injective c τ.injective i s
      rw [hc, pinchAt_update]
      show (pinchAt i f g).toFun (p, (Function.update c (τ i) _ ∘ τ, y)) = _
      rw [hτ, pinchAt_update]
      split_ifs <;>
      · rw [← hτ]; rfl)
  have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
  have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
  have e := key (f.stab hl) (g.stab hr)
  rw [stab, stab] at e
  exact congrArg StableRep.cls e

/-- The sums in any two circle coordinates agree, by the Eckmann-Hilton argument. -/
theorem addAtCls_eq (i j : Fin m) (x y : X.cubeClasses H T B a m) :
    addAtCls i x y = addAtCls j x y := by
  rcases eq_or_ne j i with rfl | hij
  · rfl
  have unital : ∀ i : Fin m, EckmannHilton.IsUnital (addAtCls (X := X) (H := H)
      (T := T) (B := B) (a := a) i) (zeroCls X H T B a m) := fun i =>
    @EckmannHilton.AddZeroClass.IsUnital _ (cubeAddGroupAt X H T B a i).toAddZeroClass
  refine congrFun (congrFun (EckmannHilton.mul (unital i) (unital j) fun x₁ x₂ x₃ x₄ => ?_) x) y
  induction x₁ using Quot.ind with | mk f₁ => ?_
  induction x₂ using Quot.ind with | mk f₂ => ?_
  induction x₃ using Quot.ind with | mk f₃ => ?_
  induction x₄ using Quot.ind with | mk f₄ => ?_
  exact addAtCls_interchange hij f₁.2 f₂.2 f₃.2 f₄.2

/-- Two orthogonal lines can be split off in either order, up to the exchange of the two circle
coordinates. -/
theorem StableClasses.lineJoin_lineJoin_comm (L : LineData T T') (M : LineData T T'')
    (h₁ : T'.1 ⟂ M.V.1) (h₁' : T₃.1 = T'.1 ⊔ M.V.1) (h₂ : T''.1 ⟂ L.V.1)
    (h₂' : T₃.1 = T''.1 ⊔ L.V.1) (x : X.cubeClasses H T₃ B a 2) :
    StableClasses.lineJoin L (consOne B a)
        (StableClasses.lineJoin (M.over h₁ h₁') (consSucc B a 1) x) =
      StableClasses.lineJoin M (consOne B a)
        (StableClasses.lineJoin (L.over h₂ h₂') (consSucc B a 1)
          (StableClasses.comap (permCube A (Equiv.swap 0 1)) (permCube_mem _)
            (permCube_act _) x)) := by
  induction x using Quot.ind with | mk g => ?_
  obtain ⟨W, g⟩ := g
  refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => ?_))
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p =>
    have hL : T'.1 ≤ W.1 := (h₁' ▸ le_sup_left : T'.1 ≤ T₃.1).trans g.le
    have hM : T''.1 ≤ W.1 := (h₂' ▸ le_sup_left : T''.1 ≤ T₃.1).trans g.le
    set x := psiSplit L.hT L.hTV hL p with hx
    set z := psiSplit (M.over h₁ h₁').hT (M.over h₁ h₁').hTV g.le x.1 with hz
    have ex : (p : U) = x.1 + x.2 := (congrArg Subtype.val (psiJoin_split L.hT L.hTV hL p)).symm
    have ez : (x.1 : U) = z.1 + z.2 := (congrArg Subtype.val
      (psiJoin_split (M.over h₁ h₁').hT (M.over h₁ h₁').hTV g.le x.1)).symm
    let q : ↥(W.1 ⊓ T''.1ᗮ) := psiJoin (L.over h₂ h₂').hT (L.over h₂ h₂').hTV g.le (z.1, x.2)
    have e₁ : psiSplit M.hT M.hTV hM p = (q, z.2) := psiSplit_eq M.hT M.hTV hM p q z.2 (by
      show (p : U) = (z.1 + x.2) + z.2
      rw [ex, ez, add_right_comm])
    have e₂ : psiSplit (L.over h₂ h₂').hT (L.over h₂ h₂').hTV g.le q = (z.1, x.2) :=
      psiSplit_eq _ _ g.le q z.1 x.2 rfl
    let F : ↥(W.1 ⊓ T₃.1ᗮ) × ↥L.V.1 → ↥M.V.1 → X.space W := fun w v =>
      g.toFun (.some w.1, ((Fin.cons (.some (L.e w.2)) fun _ => .some (M.e v)) ∘
        Equiv.swap 0 1, y))
    show g.toFun (.some z.1, (Fin.cons (.some (M.e z.2)) fun _ => .some (L.e x.2), y)) =
      F (psiSplit (L.over h₂ h₂').hT (L.over h₂ h₂').hTV g.le (psiSplit M.hT M.hTV hM p).1)
        (psiSplit M.hT M.hTV hM p).2
    rw [e₁, e₂]
    refine congrArg (fun c => g.toFun (.some z.1, (c, y))) (funext fun i => ?_)
    fin_cases i <;> rfl

/-- The pinch sum of two stable classes along a fixed line. -/
def lineSum (L : LineData T T') (x y : X.StableClasses H T B a) : X.StableClasses H T B a :=
  StableClasses.lineJoin L (consOne B a)
    (addAtCls 0 (StableClasses.lineSplit L (consOne B a) x)
      (StableClasses.lineSplit L (consOne B a) y))

/-- The sum along a line, read on the circle of that line. -/
theorem lineSum_lineJoin (L : LineData T T') (x y : X.cubeClasses H T' B a 1) :
    lineSum L (StableClasses.lineJoin L (consOne B a) x)
        (StableClasses.lineJoin L (consOne B a) y) =
      StableClasses.lineJoin L (consOne B a) (addAtCls 0 x y) := by
  have h : ∀ z : X.cubeClasses H T' B a 1,
      StableClasses.lineSplit L (consOne B a) (StableClasses.lineJoin L (consOne B a) z) = z :=
    (lineEquiv L (consOne B a)).left_inv
  rw [lineSum, h, h]

/-- The sums along two orthogonal fixed lines agree. -/
theorem lineSum_eq_of_isOrtho (L : LineData T T') (M : LineData T T'') (h : L.V.1 ⟂ M.V.1)
    (x y : X.StableClasses H T B a) : lineSum L x y = lineSum M x y := by
  let T₃ : 𝒰.indexingSet := indexSup T' M.V
  have h₁ : T'.1 ⟂ M.V.1 := by rw [L.hT]; exact Submodule.isOrtho_sup_left.2 ⟨M.hTV, h⟩
  have h₂ : T''.1 ⟂ L.V.1 := by rw [M.hT]; exact Submodule.isOrtho_sup_left.2 ⟨L.hTV, h.symm⟩
  have h₂' : T₃.1 = T''.1 ⊔ L.V.1 := by
    show T'.1 ⊔ M.V.1 = _
    rw [L.hT, M.hT, sup_right_comm]
  let N : LineData T' T₃ := M.over h₁ rfl
  obtain ⟨x', rfl⟩ := (lineEquiv L (consOne B a)).surjective x
  obtain ⟨y', rfl⟩ := (lineEquiv L (consOne B a)).surjective y
  obtain ⟨x, rfl⟩ := (lineEquiv N (consSucc B a 1)).surjective x'
  obtain ⟨y, rfl⟩ := (lineEquiv N (consSucc B a 1)).surjective y'
  show lineSum L (StableClasses.lineJoin L _ (StableClasses.lineJoin N _ x))
      (StableClasses.lineJoin L _ (StableClasses.lineJoin N _ y)) =
    lineSum M (StableClasses.lineJoin L _ (StableClasses.lineJoin N _ x))
      (StableClasses.lineJoin L _ (StableClasses.lineJoin N _ y))
  have swap := StableClasses.lineJoin_lineJoin_comm (X := X) (H := H) (B := B) (a := a) L M h₁ rfl
    h₂ h₂'
  have one : (1 : Fin 2) = Fin.succ 0 := rfl
  rw [lineSum_lineJoin, ← StableClasses.lineJoin_addAtCls, ← one, addAtCls_eq 1 0, swap,
    swap, swap, lineSum_lineJoin, ← StableClasses.lineJoin_addAtCls, ← one,
    StableClasses.comap_permCube_addAtCls, Equiv.swap_apply_left]

/-- The sums along any two fixed lines agree: both agree with the sum along a third line
orthogonal to both. -/
theorem lineSum_eq (L : LineData T T') (M : LineData T T'') (x y : X.StableClasses H T B a) :
    lineSum L x y = lineSum M x y := by
  obtain ⟨T₄, K₀⟩ := nonempty_lineData (indexSup (indexSup T L.V) M.V)
  have hT : T.1 ⟂ K₀.V.1 := K₀.hTV.mono_left (le_sup_left.trans le_sup_left)
  have hL : L.V.1 ⟂ K₀.V.1 := K₀.hTV.mono_left (le_sup_right.trans le_sup_left)
  have hM : M.V.1 ⟂ K₀.V.1 := K₀.hTV.mono_left le_sup_right
  let K : LineData T (indexSup T K₀.V) := K₀.over hT rfl
  exact (lineSum_eq_of_isOrtho L K hL x y).trans (lineSum_eq_of_isOrtho M K hM x y).symm

/-- The sum of stable classes is the pinch sum along every fixed line. -/
theorem StableClasses.add_eq_lineSum (L : LineData T T') (x y : X.StableClasses H T B a) :
    letI := StableClasses.addCommGroup X H T B a
    x + y = lineSum L x y := by
  rw [lineSum_eq L (someLine T).2]
  let E := lineEquiv (X := X) (H := H) (someLine T).2 (consOne B a)
  let F := lineEquiv (X := X) (H := H) (someLine (someLine T).1).2 (consSucc B a 1)
  obtain ⟨x', rfl⟩ := E.surjective x
  obtain ⟨y', rfl⟩ := E.surjective y
  obtain ⟨x, rfl⟩ := F.surjective x'
  obtain ⟨y, rfl⟩ := F.surjective y'
  show E (F (addAtCls 1 (F.symm (E.symm (E (F x)))) (F.symm (E.symm (E (F y)))))) =
    lineSum (someLine T).2 (StableClasses.lineJoin _ _ (F x)) (StableClasses.lineJoin _ _ (F y))
  rw [E.symm_apply_apply, E.symm_apply_apply, F.symm_apply_apply, F.symm_apply_apply,
    lineSum_lineJoin]
  exact congrArg E (StableClasses.lineJoin_addAtCls _ 0 x y)

/-- A map of `G`-prespectra is additive for the sums in each circle coordinate. -/
theorem StableClasses.map_addAtCls {Y : GPrespectrum.{w, u, v} 𝒰} (φ : X ⟶ Y) (i : Fin m)
    (x y : X.cubeClasses H T B a m) :
    StableClasses.map φ (addAtCls i x y) =
      addAtCls i (StableClasses.map φ x) (StableClasses.map φ y) := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  have key : ∀ {W : 𝒰.indexingSet} (f g : X.CRep H T B a m W),
      (pinchAt i f g).map φ = pinchAt i (f.map φ) (g.map φ) := fun f g =>
    StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
      obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
      show φ.toHom.map _ ((pinchAt i f g).toFun (p, (c, y))) = _
      rw [pinchAt_apply _ _ _ _ _ t ht, pinchAt_apply _ _ _ _ _ t ht, Path.trans_apply,
        Path.trans_apply]
      split_ifs <;> rfl)
  have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
  have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
  show StableClasses.map φ (addAtCls i f.cls g.cls) =
    addAtCls i (StableClasses.map φ f.cls) (StableClasses.map φ g.cls)
  rw [← StableRep.cls_stab hl f, ← StableRep.cls_stab hr g, addAtCls_cls]
  exact (congrArg StableRep.cls (key _ _)).trans (addAtCls_cls _ _).symm

/-- A map of `G`-prespectra is additive for the sum along a fixed line. -/
theorem StableClasses.map_lineSum {Y : GPrespectrum.{w, u, v} 𝒰} (φ : X ⟶ Y) (L : LineData T T')
    (x y : X.StableClasses H T B a) :
    StableClasses.map φ (lineSum L x y) =
      lineSum L (StableClasses.map φ x) (StableClasses.map φ y) := by
  obtain ⟨x, rfl⟩ := (lineEquiv L (consOne B a)).surjective x
  obtain ⟨y, rfl⟩ := (lineEquiv L (consOne B a)).surjective y
  have key : ∀ z : X.cubeClasses H T' B a 1,
      StableClasses.map φ (StableClasses.lineJoin L (consOne B a) z) =
        StableClasses.lineJoin L (consOne B a) (StableClasses.map φ z) := fun z => by
    induction z using Quot.ind with | mk g => ?_
    refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => ?_))
    induction p using OnePoint.rec with
    | infty => exact φ.toHom.map_base _
    | coe p => rfl
  show StableClasses.map φ (lineSum L (StableClasses.lineJoin L _ x)
    (StableClasses.lineJoin L _ y)) = lineSum L (StableClasses.map φ (StableClasses.lineJoin L _ x))
      (StableClasses.map φ (StableClasses.lineJoin L _ y))
  rw [lineSum_lineJoin, key, key, key, lineSum_lineJoin, StableClasses.map_addAtCls]

/-- Reading the first circle coordinate of `S^{n+2}` on a line is additive. -/
theorem StableClasses.lineJoin_consFin_add (L : LineData T T')
    (x y : X.homotopyGroup H T' (n + 2)) :
    StableClasses.lineJoin L (consFin (n + 1)) (x + y) =
      StableClasses.lineJoin L (consFin (n + 1)) x +
        StableClasses.lineJoin L (consFin (n + 1)) y := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  show StableClasses.lineJoin L (consFin (n + 1)) (f.cls + g.cls) =
    (f.lineJoin L (consFin (n + 1))).cls + (g.lineJoin L (consFin (n + 1))).cls
  rw [cls_add_cls, cls_add_cls]
  have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
  have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
  have e := StableRep.lineJoin_addAt L (f.stab hl) (g.stab hr)
  rw [StableRep.lineJoin_stab, StableRep.lineJoin_stab] at e
  exact congrArg StableRep.cls e

/-- The map `S¹ × (S¹)ⁿ → (S¹)^{n+1}`, the new coordinate first. -/
def consCube (n : ℕ) :
    C((Fin 1 → OnePoint ℝ) × (Fin n → OnePoint ℝ), Fin (n + 1) → OnePoint ℝ) :=
  ⟨fun y => Fin.cons (y.1 0) y.2, Continuous.finCons (A := fun _ => OnePoint ℝ)
    ((continuous_apply 0).comp continuous_fst) continuous_snd⟩

/-- `consCube` preserves the collapsed subsets. -/
theorem consCube_mem (n : ℕ) : ∀ y ∈ cubeSet {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} 1,
    consCube n y ∈ {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} := by
  rintro ⟨c, y⟩ (⟨i, hi⟩ | ⟨i, hi⟩)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨0, hi⟩
  · exact ⟨i.succ, hi⟩

/-- Moving the first circle coordinate of `S^{n+1}` into the cube is additive. -/
theorem comap_consCube_add (x y : X.homotopyGroup H T (n + 1)) :
    StableClasses.comap (a' := cubeAct (fun (_ : G) y => y) 1) (consCube n) (consCube_mem n)
        (fun _ _ _ => rfl) (x + y) =
      addAtCls 0
        (StableClasses.comap (a' := cubeAct (fun (_ : G) y => y) 1) (consCube n) (consCube_mem n)
          (fun _ _ _ => rfl) x)
        (StableClasses.comap (a' := cubeAct (fun (_ : G) y => y) 1) (consCube n) (consCube_mem n)
          (fun _ _ _ => rfl) y) := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
  have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
  let Φ : X.homotopyGroup H T (n + 1) → X.cubeClasses H T
      {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) 1 :=
    StableClasses.comap (consCube n) (consCube_mem n) fun _ _ _ => rfl
  show Φ (f.cls + g.cls) = addAtCls 0 (Φ f.cls) (Φ g.cls)
  rw [← StableRep.cls_stab hl f, ← StableRep.cls_stab hr g]
  generalize f.stab hl = f, g.stab hr = g
  have e : f.cls + g.cls =
      (fromGenLoop f.le (GenLoop.transAt 0 f.toGenLoop g.toGenLoop)).cls := by
    rw [← levelClass_mk f f.le, ← levelClass_mk g f.le, add_levelClass, ← cls_addAt]
    refine (StableRep.homot_of_homotopic ?_).cls_eq
    rw [addAt, toGenLoop_fromGenLoop, toGenLoop_fromGenLoop]
    exact Quotient.exact (HomotopyGroup.transAt_indep 0 f.toGenLoop g.toGenLoop)
  rw [e]
  refine Eq.trans ?_ (addAtCls_cls _ _).symm
  refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => ?_))
  obtain ⟨t, ht⟩ := circleQuot_surjective (c 0)
  obtain ⟨s, rfl⟩ := cubeQuot_surjective _ y
  have hc : Fin.cons (c 0) (cubeQuot n s) = cubeQuot (n + 1) (Fin.cons t s) := by
    rw [cubeQuot_cons, ht]
  have hu : ∀ r : I, consCube n (Function.update c 0 (circleQuot r), cubeQuot n s) =
      cubeQuot (n + 1) (Fin.cons r s) := fun r => by
    rw [cubeQuot_cons]
    exact congrArg (fun v : OnePoint ℝ => (Fin.cons v (cubeQuot n s) :
      Fin (n + 1) → OnePoint ℝ)) (Function.update_self 0 _ c)
  rw [pinchAt_apply _ _ _ _ _ t ht, Path.trans_apply]
  show fromGenLoopFun _ (p, Fin.cons (c 0) (cubeQuot n s)) = _
  rw [hc, fromGenLoopFun_apply, transAt_apply, Fin.cons_zero, Fin.update_cons_zero,
    Fin.update_cons_zero]
  split_ifs with h
  · show f.toFun (p, cubeQuot (n + 1) (Fin.cons _ s)) = f.toFun (p, consCube n _)
    rw [hu, Set.projIcc_of_mem]
  · show g.toFun (p, cubeQuot (n + 1) (Fin.cons _ s)) = g.toFun (p, consCube n _)
    rw [hu, Set.projIcc_of_mem]

/-- Reading the first circle coordinate of `S^{n+1}` on a line takes the sum of homotopy groups to
the sum along the line. -/
theorem StableClasses.lineJoin_consFin_add_eq_lineSum (L : LineData T T')
    (x y : X.homotopyGroup H T' (n + 1)) :
    StableClasses.lineJoin L (consFin n) (x + y) =
      lineSum L (StableClasses.lineJoin L (consFin n) x)
        (StableClasses.lineJoin L (consFin n) y) := by
  have hΦ : ∀ z : X.homotopyGroup H T' (n + 1), StableClasses.lineJoin L (consFin n) z =
      StableClasses.lineJoin L (consOne _ _) (StableClasses.comap (consCube n) (consCube_mem n)
        (fun _ _ _ => rfl) z) := fun z => by
    induction z using Quot.ind with | mk g => ?_
    refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => ?_))
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => rfl
  rw [hΦ, hΦ, hΦ, lineSum_lineJoin, comap_consCube_add]

/-- In the homotopy groups the sum in the last circle coordinate is the sum along every fixed
line. -/
theorem homotopyGroup_add_eq_lineSum (L : LineData T T') (x y : X.homotopyGroup H T (n + 1)) :
    x + y = lineSum L x y := by
  obtain ⟨x, rfl⟩ := (lineEquiv L (consFin (n + 1))).surjective x
  obtain ⟨y, rfl⟩ := (lineEquiv L (consFin (n + 1))).surjective y
  exact (StableClasses.lineJoin_consFin_add L x y).symm.trans
    (StableClasses.lineJoin_consFin_add_eq_lineSum L x y)

end CoordinateFree.GPrespectrum

end
