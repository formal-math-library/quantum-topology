/-
The union of an increasing sequence of manifolds.
-/
import Canon.Lemmas.Manifold.OpenCoverAtlas
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.FieldTheoryResults.RTDefect.SheetUnion
import Mathlib.Order.DirectedInverseSystem

/-!
# Increasing unions of manifolds

A sequence of manifolds, each mapped into the next by an injective local diffeomorphism, has a
union: a manifold in which every member is open. If the members are oriented and the maps preserve
the orientations, the union is oriented. The manifolds may have boundary.

## Main results

* `Manifold.exists_orientation_of_cover`: a manifold covered by local diffeomorphisms from oriented
  manifolds, which agree about the orientations, is oriented.
* `Manifold.exists_increasingUnion`: the union of the sequence.
-/

open Set Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

/-! ### The union as a space -/

namespace IncreasingUnion

variable {O : ℕ → Type*} (k : ∀ n, O n ↪ O (n + 1))

/-- The map from a member of the sequence to a later one. -/
def stage (i j : ℕ) (h : i ≤ j) : O i ↪ O j :=
  Nat.leRecOn h (fun {m} e => e.trans (k m)) (Embedding.refl (O i))

theorem stage_self (i : ℕ) (x : O i) : stage k i i le_rfl x = x :=
  DFunLike.congr_fun (Nat.leRecOn_self (C := fun j => O i ↪ O j) (Embedding.refl (O i))) x

theorem stage_succ {i j : ℕ} (h : i ≤ j) (x : O i) :
    stage k i (j + 1) (h.trans j.le_succ) x = k j (stage k i j h x) :=
  DFunLike.congr_fun (Nat.leRecOn_succ (C := fun j => O i ↪ O j) h (Embedding.refl (O i))) x

instance : DirectedSystem O (stage k · · ·) where
  map_self _ x := stage_self k _ x
  map_map l j i hij hjl x := by
    induction l, hjl using Nat.le_induction with
    | base => exact stage_self k _ _
    | succ l hjl ih => rw [stage_succ k hjl, ih, stage_succ k (hij.trans hjl)]

/-- The union of the sequence. -/
abbrev Space : Type _ := DirectLimit O (stage k)

/-- The members of the sequence are parts of the union. -/
def part (n : ℕ) (x : O n) : Space k := ⟦⟨n, x⟩⟧

theorem part_succ (n : ℕ) (x : O n) : part k (n + 1) (k n x) = part k n x := by
  have h := DirectLimit.mk_apply (f := stage k) n (n + 1) x n.le_succ
  rwa [stage_succ k le_rfl, stage_self] at h

theorem part_injective (n : ℕ) : Injective (part k n) :=
  DirectLimit.mk_injective (stage k) (fun _ _ _ => (stage k _ _ _).injective) n

variable {k} [∀ n, TopologicalSpace (O n)] (hk : ∀ n, Continuous (k n))
  (ho : ∀ n, IsOpenMap (k n))

include hk in
theorem continuous_stage {i j : ℕ} (h : i ≤ j) : Continuous (stage k i j h) := by
  induction j, h using Nat.le_induction with
  | base => exact continuous_id.congr fun x => (stage_self k i x).symm
  | succ j h ih => exact ((hk j).comp ih).congr fun x => (stage_succ k h x).symm

include ho in
theorem isOpenMap_stage {i j : ℕ} (h : i ≤ j) : IsOpenMap (stage k i j h) := by
  induction j, h using Nat.le_induction with
  | base => exact (funext (stage_self k i) : ⇑(stage k i i le_rfl) = id) ▸ IsOpenMap.id
  | succ j h ih =>
    exact (funext (stage_succ k h) : ⇑(stage k i (j + 1) _) = k j ∘ stage k i j h) ▸ (ho j).comp ih

include hk ho in
/-- The projection of the disjoint union of the members to the union is open. -/
theorem isOpenMap_mk : IsOpenMap (fun p : Σ n, O n => (⟦p⟧ : Space k)) := by
  intro V hV
  refine isOpen_coinduced.2 (isOpen_sigma_iff.2 fun i => ?_)
  have h : Sigma.mk i ⁻¹' ((fun p : Σ n, O n => (⟦p⟧ : Space k)) ⁻¹'
      ((fun p : Σ n, O n => (⟦p⟧ : Space k)) '' V)) =
      ⋃ (N) (hi : i ≤ N) (j) (hj : j ≤ N),
        stage k i N hi ⁻¹' (stage k j N hj '' (Sigma.mk j ⁻¹' V)) := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨⟨j, y⟩, hy, hyx⟩
      obtain ⟨N, hj, hi, h⟩ := Quotient.exact hyx
      exact ⟨N, hi, j, hj, y, hy, h⟩
    · rintro ⟨N, hi, j, hj, y, hy, h⟩
      exact ⟨⟨j, y⟩, hy, Quotient.sound ⟨N, hj, hi, h⟩⟩
  exact (congrArg IsOpen h).mpr <| isOpen_iUnion fun N => isOpen_iUnion fun hi =>
    isOpen_iUnion fun j => isOpen_iUnion fun hj =>
      (isOpenMap_stage ho hj _ (isOpen_sigma_iff.1 hV j)).preimage (continuous_stage hk hi)

include hk ho in
/-- The union is a Hausdorff space if its members are. -/
theorem t2Space [∀ n, T2Space (O n)] : T2Space (Space k) := by
  refine ⟨fun w w' => DirectLimit.induction₂ (stage k) (fun i x y hxy => ?_) w w'⟩
  obtain ⟨U, V, hU, hV, hx, hy, hUV⟩ := t2_separation fun h : x = y => hxy (congrArg (part k i) h)
  have hp : IsOpenMap (part k i) := (isOpenMap_mk hk ho).comp isOpenMap_sigmaMk
  exact ⟨_, _, hp U hU, hp V hV, mem_image_of_mem _ hx, mem_image_of_mem _ hy,
    (disjoint_image_iff (part_injective k i)).2 hUV⟩

end IncreasingUnion

/-! ### Orientations -/

section Orientation

universe u v

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M M' W : Type v} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [TopologicalSpace W] [ChartedSpace H W] [IsManifold I 1 W]

omit [IsManifold I 1 W] in
/-- If `f` preserves the orientations, then `g ∘ f` carries the orientation at `x` to `w` exactly if
`g` carries that at `f x` to `w`. -/
theorem Orientation.PreservesAt.carriesOrientation_comp_iff {o : Orientation I M}
    {o' : Orientation I M'} {f : M → M'} {g : M' → W} {x : M} (hf : o.PreservesAt o' f x)
    (hg : MDifferentiableAt I I g (f x)) (hfd : MDifferentiableAt I I f x)
    (w : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    CarriesOrientation (E := E) (E' := E) (o.toFun x) w (mfderiv I I (g ∘ f) x) ↔
      CarriesOrientation (E := E) (E' := E) (o'.toFun (f x)) w (mfderiv I I g (f x)) := by
  obtain ⟨P, hP, hPo⟩ : ∃ P : E ≃ₗ[ℝ] E, (∀ v, P v = mfderiv I I f x v) ∧
    _root_.Orientation.congr P (o.toFun x) = o'.toFun (f x) := hf
  have hd : ∀ v, mfderiv I I (g ∘ f) x v = mfderiv I I g (f x) (P v) := fun v =>
    (DFunLike.congr_fun (mfderiv_comp x hg hfd) v).trans
      (congrArg (mfderiv I I g (f x)) (hP v).symm)
  have ho : ∀ A : E ≃ₗ[ℝ] E, _root_.Orientation.congr A (o'.toFun (f x)) =
      _root_.Orientation.congr (P.trans A) (o.toFun x) := fun A =>
    (congrArg (_root_.Orientation.congr A) hPo.symm).trans
      (_root_.Orientation.congr_trans_apply P A (o.toFun x)).symm
  constructor
  · rintro ⟨A, hA, hAw⟩
    have hPA : P.trans (P.symm.trans A) = A := LinearEquiv.ext fun v => by simp
    exact ⟨P.symm.trans A, fun v => (hA _).trans ((hd _).trans
      (congrArg (mfderiv I I g (f x)) (P.apply_symm_apply v))),
      (ho _).trans (hPA.symm ▸ hAw)⟩
  · rintro ⟨A, hA, hAw⟩
    exact ⟨P.trans A, fun v => (hA _).trans (hd v).symm, (ho A).symm.trans hAw⟩

/-- **Orientations of covered manifolds.** A manifold covered by local diffeomorphisms `f i` from
oriented manifolds is oriented in such a way that they preserve the orientations, if two of them
carry the orientations at points with the same image to the same orientation. -/
theorem exists_orientation_of_cover [FiniteDimensional ℝ E] {ι : Type*} {N : ι → Type v}
    [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H (N i)] [∀ i, IsManifold I 1 (N i)]
    (o : ∀ i, Orientation I (N i)) {f : ∀ i, N i → W} {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (hf : ∀ i, IsLocalDiffeomorph I I n (f i)) (hcov : ∀ w, ∃ i x, f i x = w)
    (hinv : ∀ i x j y, f i x = f j y → ∀ w : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      CarriesOrientation (E := E) (E' := E) ((o i).toFun x) w (mfderiv I I (f i) x) →
        CarriesOrientation (E := E) (E' := E) ((o j).toFun y) w (mfderiv I I (f j) y)) :
    ∃ oW : Orientation I W, ∀ i, (o i).Preserves oW (f i) := by
  choose c p hp using hcov
  have hbij : ∀ i x, Bijective (mfderiv I I (f i) x) := fun i x =>
    (hf i x).bijective_mfderiv (zero_lt_one.trans_le hn).ne'
  let τ : ∀ w : W, _root_.Orientation ℝ (TangentSpace I w) (Fin (finrank ℝ E)) := fun w =>
    _root_.Orientation.congr
      (LinearEquiv.ofBijective (mfderiv I I (f (c w)) (p w)).toLinearMap (hbij _ _))
      ((o (c w)).toFun (p w))
  have hτ : ∀ i x, ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I (f i x),
      (∀ v, A v = mfderiv I I (f i) x v) ∧
        _root_.Orientation.congr A ((o i).toFun x) = τ (f i x) := fun i x =>
    hinv _ _ i x (hp (f i x)) _ ⟨_, fun _ => rfl, rfl⟩
  refine ⟨⟨τ, fun w => ?_⟩, hτ⟩
  obtain ⟨i, x, rfl⟩ : ∃ i x, f i x = w := ⟨_, _, hp w⟩
  exact Orientation.eventually_map_tangentCoordChange_of_congr (o i)
    (((hf i).contMDiff x).of_le hn) (fun U hU => (hf i).isOpenMap.image_mem_nhds hU) τ
    (Eventually.of_forall (hτ i))

end Orientation

/-! ### The union as a manifold -/

open IncreasingUnion FieldTheoryResults.RTDefect in
/-- **Increasing unions of manifolds.** Let every member of a sequence of oriented manifolds be
mapped into the next by an injective local diffeomorphism that preserves the orientations. Then
they are, with these maps as inclusions, the members of an increasing sequence of open parts that
cover an oriented manifold. -/
theorem exists_increasingUnion {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} (O : ℕ → Type)
    [∀ n, TopologicalSpace (O n)] [∀ n, T2Space (O n)] [∀ n, ChartedSpace H (O n)]
    [∀ n, IsManifold I ∞ (O n)] [∀ n, IsManifold I 1 (O n)] (o : ∀ n, Orientation I (O n))
    (k : ∀ n, O n → O (n + 1)) (hi : ∀ n, Injective (k n))
    (hd : ∀ n, IsLocalDiffeomorph I I ∞ (k n)) (ho : ∀ n, (o n).Preserves (o (n + 1)) (k n)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace H W)
      (_ : IsManifold I ∞ W) (_ : IsManifold I 1 W) (oW : Orientation I W) (ι : ∀ n, O n → W),
      (∀ n x, ι (n + 1) (k n x) = ι n x) ∧ (∀ n, Injective (ι n)) ∧
        (∀ n, IsLocalDiffeomorph I I ∞ (ι n)) ∧ (∀ n, (o n).Preserves oW (ι n)) ∧
          ∀ w, ∃ n, w ∈ range (ι n) := by
  rcases isEmpty_or_nonempty (Σ n, O n) with h0 | h0
  · have : ∀ n, IsEmpty (O n) := fun n => ⟨fun x => h0.false ⟨n, x⟩⟩
    exact ⟨O 0, _, inferInstance, _, inferInstance, inferInstance, o 0, fun _ => isEmptyElim,
      fun _ => isEmptyElim, fun _ => injective_of_subsingleton _, fun _ => isEmptyElim,
      fun _ => isEmptyElim, isEmptyElim⟩
  let e : ∀ n, O n ↪ O (n + 1) := fun n => ⟨k n, hi n⟩
  have hst : ∀ {i j} (h : i ≤ j), IsLocalDiffeomorph I I ∞ (stage e i j h) := fun {i j} h => by
    induction j, h using Nat.le_induction with
    | base =>
      exact (funext (stage_self e i) : ⇑(stage e i i le_rfl) = id) ▸
        (Diffeomorph.refl I (O i) ∞).isLocalDiffeomorph
    | succ j h ih =>
      exact (funext (stage_succ e h) : ⇑(stage e i (j + 1) _) = k j ∘ stage e i j h) ▸
        fun x => (ih x).comp I _ (hd j _)
  let _ : ChartedSpace H (Σ n, O n) := sigmaChartedSpace O
  have : IsManifold I ∞ (Σ n, O n) := isManifold_sigmaChartedSpace O I
  have hs : ∀ i, IsLocalDiffeomorph I I ∞ (Sigma.mk i : O i → Σ n, O n) :=
    isLocalDiffeomorph_sigmaMk O I
  have hq := isOpenMap_mk (k := e) (fun n => (hd n).contMDiff.continuous) fun n => (hd n).isOpenMap
  have A : IsOpenCoverAtlas I ∞ (fun i => range (Sigma.mk i : O i → Σ n, O n))
      fun _ p => (⟦p⟧ : Space e) :=
    { isOpen := fun i => isOpen_range_sigmaMk
      injOn := by
        rintro i _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
        exact congrArg _ (part_injective e i h)
      continuousOn := fun _ => continuous_quotient_mk'.continuousOn
      isOpenMap := fun i => hq.comp isOpen_range_sigmaMk.isOpenMap_subtype_val
      cover := fun w => w.inductionOn fun p => ⟨p.1, p, ⟨p.2, rfl⟩, rfl⟩
      compatible := by
        rintro i j _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
        obtain ⟨N, hiN, hjN, h⟩ := Quotient.exact hxy
        have a := hs i x
        have b := hst hjN y
        have h1 : a.localInverse (Sigma.mk i x) = x :=
          a.localInverse_left_inv a.localInverse_mem_target
        have h2 : ContMDiffAt I I ∞ (stage e i N hiN ∘ a.localInverse) (Sigma.mk i x) :=
          (hst hiN _).contMDiffAt.comp _ a.localInverse_contMDiffAt
        have h3 : (stage e i N hiN ∘ a.localInverse) (Sigma.mk i x) = stage e j N hjN y :=
          (congrArg _ h1).trans h
        refine ⟨fun p => Sigma.mk j (b.localInverse (stage e i N hiN (a.localInverse p))),
          (hs j _).contMDiffAt.comp _ (b.localInverse_contMDiffAt.comp_of_eq h2 h3),
          congrArg _ ((congrArg _ h3).trans
            (b.localInverse_left_inv b.localInverse_mem_target)), ?_⟩
        filter_upwards [a.localInverse_eventuallyEq_right,
          (h3 ▸ h2.continuousAt.tendsto :
            Tendsto _ _ (𝓝 (stage e j N hjN y))).eventually b.localInverse_eventuallyEq_right]
          with z hz hz'
        have h4 : part e j (b.localInverse (stage e i N hiN (a.localInverse z))) =
            part e i (a.localInverse z) := Quotient.sound ⟨N, hjN, hiN, hz'⟩
        exact ⟨mem_range_self _, h4.trans (congrArg _ hz)⟩ }
  let _ : ChartedSpace H (Space e) := A.chartedSpace
  have h1 : IsManifold I ∞ (Space e) := A.isManifold
  have h2 : IsManifold I 1 (Space e) := IsManifold.of_le (n := ∞) (by simp)
  have hp : ∀ n, IsLocalDiffeomorph I I ∞ (part e n) := fun n x =>
    (hs n x).comp I _ (A.isLocalDiffeomorphAt n ⟨x, rfl⟩)
  let P : ∀ n, O n → _root_.Orientation ℝ E (Fin (finrank ℝ E)) → Prop := fun n x w =>
    CarriesOrientation (E := E) (E' := E) ((o n).toFun x) w (mfderiv I I (part e n) x)
  have hP : ∀ {i j} (h : i ≤ j) (x : O i) w, P i x w ↔ P j (stage e i j h x) w :=
      fun {i j} h x w => by
    induction j, h using Nat.le_induction with
    | base => rw [stage_self]
    | succ j h ih =>
      rw [ih, stage_succ e h]
      have h3 := (ho j (stage e i j h x)).carriesOrientation_comp_iff
        ((hp (j + 1) _).mdifferentiableAt (by simp)) ((hd j _).mdifferentiableAt (by simp)) w
      rwa [show part e (j + 1) ∘ k j = part e j from funext (part_succ e j)] at h3
  have hcov : ∀ w : Space e, ∃ n x, part e n x = w := fun w =>
    w.inductionOn fun p => ⟨p.1, p.2, rfl⟩
  obtain ⟨oW, hoW⟩ := exists_orientation_of_cover o (by simp) hp hcov fun i x j y hxy w h => by
    obtain ⟨N, hiN, hjN, h'⟩ := Quotient.exact hxy
    exact (hP hjN y w).2 (h' ▸ (hP hiN x w).1 h)
  exact ⟨Space e, _, t2Space (fun n => (hd n).contMDiff.continuous) fun n => (hd n).isOpenMap, _,
    h1, h2, oW, part e, part_succ e, part_injective e, hp, hoW, hcov⟩

end Manifold
