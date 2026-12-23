/-
The filling equation over the Euler structures of a closed cut manifold.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.CutSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Limit
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Leaves
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.List.Signs
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamForm
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.StructureSeries
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.PushEq

/-!
# The counts of the structures of a cut manifold

Let a closed manifold be cut into pieces with matched data whose periods are those of one integral
class, let an injection `δ` send its Euler structures to a group, here first homology with its
torsion, and let the structure of every field glued from monopoles of the pieces go to the shifted
sum of their classes.  If the parity of fields glued from the turned fields is one sign, the count
of every structure is the coefficient of the series of the tuples, shifted and with that sign.
When the series of all pieces but one are killed to signs by binomials, this is the filling
equation: the binomials times the series of the structures are the shifted series of that piece.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.isMonopoleCount_eq_tuples`: the counts from lists.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.isMonopoleCount_eq_tuples`: the counts from the
  classes and the parity of glued fields.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.exists_structureSeries`: the filling equation.
-/

open scoped Manifold ContDiff
open Set Filter Function Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [∀ a, ConnectedSpace (P a).carrier] [CompactSpace M.carrier] [ConnectedSpace M.carrier]

omit [∀ a, ConnectedSpace (P a).carrier] in
/-- **The count of a structure of a cut manifold from lists on long necks**, for glued fields `v`
of the tuples whose structures `δ` sends to the shifted sums of the classes `cls`. -/
theorem Neck.isMonopoleCount_eq_tuples (N : C.Neck d) (h : C.IsMatched d r) (hM : M.numEnds = 0)
    (hseam : 0 < C.numSeams) {nM : ℕ} {bM : Basis (Fin nM) ℤ M.H} (dM : M.Data bM)
    (hx : ∀ a l, (d a).periods l =
      bM.constr ℤ dM.periods (TorusManifold.mapH (C.incl a) (b a l)))
    {G : Type*} [AddCommGroup G] (δ : SmoothEulerStructure (𝓡 3) M.carrier → G)
    (hδ : Injective δ) (cls : ∀ a, (d a).Zero → G) (sgn : ∀ a, (d a).Zero → ℤ) {φ : G →+ ℤ}
    (hfinite : ∀ a k, {z | φ (cls a z) ≤ k}.Finite) (s : G) {σ : ℤ}
    {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
    (v : (∀ a, (d a).Zero) → M.Field)
    (hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0)
    (hvU : ∀ z, ∀ x ∈ C.seamRegion d 1,
      direction N.isFrame (v z) x = direction N.isFrame N.field x)
    (hvcls : ∀ z, δ (SmoothEulerStructure.mk (v z)
      (isRelativeVectorField_of_contMDiff (hv z).1 (hv z).2)) = s + ∑ a, cls a (z a))
    (hlist : N.HasTupleLists h κ v sgn σ)
    {u : M.Field} (hu : IsEndField dM.isFrame dM.endField u) :
    IsMonopoleCount dM.isFrame u (dM.form u)
      (seriesAction (single s σ)
        (mapSeries (fun z : ∀ a, (d a).Zero => ∑ a, cls a (z a)) fun z => ∏ a, sgn a (z a))
        (δ (SmoothEulerStructure.mk u
          (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero)))) := by
  have hEF := fun (u : M.Field) hu hu0 => dM.isEndField_of_numEnds_eq_zero hM (u := u) hu hu0
  refine dM.isMonopoleCount_eq_tuples hM δ hδ cls sgn hfinite s v
    (fun z => hEF _ (hv z).1 (hv z).2) hvcls (l := (atTop : Filter ℝ))
    (e := fun a => stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
    (he := fun a => (N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
    (fun a x => ((N.isCollar h).orientation_stretchFrame (isNeckProfile_cappedProfile a) x).trans
      (N.orientation_eq x))
    (η := fun a => stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
      (frameTwoForm N.isFrame κ) κ (cappedProfile a))
    {u | (∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x) ∨
      ∃ k, IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u ≠ 0}
    (fun u hu => N.exists_isEndField_representative h dM hu) (fun u _ hu => ?_)
    (fun u huA hu => ?_) hu
  · exact (N.eventually_stretchedForm_mem h hseam bM dM.periods hx hκ hκU hu.contMDiff
      hu.ne_zero).mono fun a ha => ⟨ha.1, fun hn t ht => ha.2 hn t ht 0⟩
  · rcases huA with huU | hturn
    · exact hlist u hu.contMDiff hu.ne_zero huU
    · obtain ⟨k, hk⟩ := hturn
      exact N.eventually_exists_list_of_degree_ne_zero h bM dM.periods hx hκ hκU (fun z => (hv z).1)
        (fun z => (hv z).2)
        (fun z y hy => (congrFun (hvU z y hy) 2).trans (N.isRotatedFlatRegion.direction_two y hy))
        σ (fun z => ∏ i, sgn i (z i)) hu.contMDiff hu.ne_zero hk

namespace IsMatched

variable (h : C.IsMatched d r) {f : Fin 3 → M.Field}
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x)
  (hM : M.numEnds = 0) (hseam : 0 < C.numSeams) {nM : ℕ} {bM : Basis (Fin nM) ℤ M.H}
  (dM : M.Data bM) {β : M.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
  (hdM : dM.periods = r₀ • intClass bM β)
  (hd : ∀ a, (d a).periods = r₀ • intClass (b a) (β.comp (TorusManifold.mapH (C.incl a))))
  {m : ∀ a, (P a).H} (hm : ∀ a, (P a).IsCentre (m a)) {mM : M.H} (hmM : M.IsCentre mM) {s₀ : M.H}
  (hs : 2 • s₀ + mM = ∑ a, TorusManifold.mapH (C.incl a) (m a))
  (Q : ∀ a, (P a).OutwardField) {σ : ℤˣ}
  (hparity : ∀ (N : C.Neck d) (X : M.Field),
    (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier)) →
    (∀ x, X x ≠ 0) →
    (∀ a z, direction N.isFrame X (C.pushed d a z) =
      direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z) →
    (∀ x ∈ C.seamMiddle d, direction N.isFrame X x = direction N.isFrame N.field x) →
    M.closedParity X = σ)
  {G : Type*} [AddCommGroup G] (δ : SmoothEulerStructure (𝓡 3) M.carrier → G) (hδ : Injective δ)
  (inclG : ∀ a, (P a).H →+ G) {φ : G →+ ℤ}
  (hφ : ∀ a g, φ (inclG a g) = β (TorusManifold.mapH (C.incl a) g)) (s : G)
  (hvcls : ∀ (N : C.Neck d)
    (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (v : (∀ a, (d a).Zero) → M.Field),
    (∀ a z, Quot.mk _ (p a z) = z) →
    (∀ a z x, 1 < (d a).exhaustion x →
      direction (d a).isFrame (p a z).1.1 x = direction (d a).isFrame (d a).endField x) →
    ∀ hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0,
    (∀ z, ∀ x ∈ C.seamRegion d 1,
      direction N.isFrame (v z) x = direction N.isFrame N.field x) →
    (∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
      direction (N.isFrame_piece a) (p a (z a)).1.1 x) →
    ∀ z, δ (SmoothEulerStructure.mk (v z)
      (isRelativeVectorField_of_contMDiff (hv z).1 (hv z).2)) =
        s + ∑ a, inclG a ((d a).relClass (m a) (z a)))

include hr₀ hd in
omit [CompactSpace M.carrier] [ConnectedSpace M.carrier] [Fintype ι] in
/-- The classes of the monopoles of a piece are finitely many below each level. -/
private theorem finite_level (a : ι) (k : ℤ) :
    {z | β (TorusManifold.mapH (C.incl a) ((d a).relClass (m a) z)) ≤ k}.Finite :=
  ((d a).finite_relClass_le (m a) (r₀ * k)).subset fun z hz => by
    show _ ≤ r₀ * k
    rw [hd a, constr_smul_intClass]
    exact mul_le_mul_of_nonneg_left (Int.cast_le.2 hz) hr₀.le

include h hf hpos hM hseam hr₀ hdM hd hm hmM hs hparity hδ hφ hvcls

/-- **The count of a structure of a cut manifold** is the coefficient of the series of the
tuples, shifted by `s` and with the parity `σ` of the glued turned fields. -/
theorem isMonopoleCount_eq_tuples {u : M.Field} (hu : IsEndField dM.isFrame dM.endField u) :
    IsMonopoleCount dM.isFrame u (dM.form u)
      (seriesAction (single s (σ : ℤ))
        (mapSeries (fun z : ∀ a, (d a).Zero => ∑ a, inclG a ((d a).relClass (m a) (z a)))
          fun z => ∏ a, (d a).zeroSign (Q a) (z a))
        (δ (SmoothEulerStructure.mk u
          (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero)))) := by
  have hr : 0 < r := by
    have := (d (C.side (⟨0, hseam⟩, false)).1).strength_pos
    rwa [h.strength_eq] at this
  have hx : ∀ a l, (d a).periods l =
      bM.constr ℤ dM.periods (TorusManifold.mapH (C.incl a) (b a l)) := fun a l => by
    rw [hdM, constr_smul_intClass, hd a]
    rfl
  have hfin := finite_level (C := C) hr₀ hd (m := m)
  obtain ⟨N⟩ := h.nonempty_neck hf hpos
  obtain ⟨κ, hκ, hκU, hκp⟩ := N.exists_coclosedForm h
  choose p hp hpd hpt using fun a z => (d a).exists_representative z
  choose v hv hv0 hvU hvdir using fun z : ∀ a, (d a).Zero =>
    N.exists_gluedField h (fun a => (p a (z a)).1.1) (fun a => (p a (z a)).2.1)
      fun a x hx => hpd a (z a) x hx
  obtain ⟨X, hX, hX0, hXp, hXm⟩ := N.exists_turnedGluedField Q
  refine N.isMonopoleCount_eq_tuples h hM hseam dM hx δ hδ
    (fun a z => inclG a ((d a).relClass (m a) z)) _ (φ := φ) (fun a k => ?_) s hκ hκU v
    (fun z => ⟨hv z, hv0 z⟩) hvU
    (hvcls N p v hp hpd (fun z => ⟨hv z, hv0 z⟩) hvU hvdir) ?_ hu
  · simpa only [hφ] using hfin a k
  refine N.hasTupleLists_of_limits_of_signs h hM hseam dM hm hmM hs hfin hκ hκU hκp p hp hpd hpt
    (fun z => ⟨hv z, hv0 z⟩) hvU hvdir _ _ ?_ ?_
  · obtain ⟨θ, hθ, hθc, hθU⟩ := N.exists_seamForm h bM dM.periods hx
    exact N.hasGluedLimits h hseam hκp hp hpd (fun z => ⟨hv z, hv0 z⟩) hvU hvdir hr hκ hκU hθ hθc
      hθU
  · rw [← hparity N X hX hX0 hXp hXm]
    exact N.hasGluedSigns_zeroSign h hr p hp hpd hpt (fun z => ⟨hv z, hv0 z⟩) hvU hvdir Q hX hX0
      hXp hXm

end IsMatched

section Option

variable {κ : Type} [Fintype κ] {P : Option κ → TorusManifold} {C : TorusCut M P}
  {n : Option κ → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)}
  [∀ a, ConnectedSpace (P a).carrier]

omit [Fintype ι] in
/-- **The filling equation over the structures.**  When the series of every piece but one is
killed to a sign by a binomial `g j - 1`, there is a series of the counts of the structures, and
the binomials times it are the series of that piece, shifted by `s` and with the signs. -/
theorem IsMatched.exists_structureSeries (h : C.IsMatched d r) {f : Fin 3 → M.Field}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x)
    (hM : M.numEnds = 0) (hseam : 0 < C.numSeams) {nM : ℕ} {bM : Basis (Fin nM) ℤ M.H}
    (dM : M.Data bM) {β : M.H →+ ℤ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hdM : dM.periods = r₀ • intClass bM β)
    (hd : ∀ a, (d a).periods = r₀ • intClass (b a) (β.comp (TorusManifold.mapH (C.incl a))))
    {m : ∀ a, (P a).H} (hm : ∀ a, (P a).IsCentre (m a)) {mM : M.H} (hmM : M.IsCentre mM)
    {s₀ : M.H} (hs : 2 • s₀ + mM = ∑ a, TorusManifold.mapH (C.incl a) (m a))
    (Q : ∀ a, (P a).OutwardField) {σ : ℤˣ}
    (hparity : ∀ (N : C.Neck d) (X : M.Field),
      (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M.carrier)) →
      (∀ x, X x ≠ 0) →
      (∀ a z, direction N.isFrame X (C.pushed d a z) =
        direction (N.isFrame_piece a) ((d a).turnedField (Q a)) z) →
      (∀ x ∈ C.seamMiddle d, direction N.isFrame X x = direction N.isFrame N.field x) →
      M.closedParity X = σ)
    {G : Type*} [AddCommGroup G] (δ : SmoothEulerStructure (𝓡 3) M.carrier → G) (hδ : Injective δ)
    (inclG : ∀ a, (P a).H →+ G) {φ : G →+ ℤ}
    (hφ : ∀ a g, φ (inclG a g) = β (TorusManifold.mapH (C.incl a) g)) (s : G)
    (hvcls : ∀ (N : C.Neck d)
      (p : ∀ a, (d a).Zero → EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
      (v : (∀ a, (d a).Zero) → M.Field),
      (∀ a z, Quot.mk _ (p a z) = z) →
      (∀ a z x, 1 < (d a).exhaustion x →
        direction (d a).isFrame (p a z).1.1 x = direction (d a).isFrame (d a).endField x) →
      ∀ hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0,
      (∀ z, ∀ x ∈ C.seamRegion d 1,
        direction N.isFrame (v z) x = direction N.isFrame N.field x) →
      (∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
        direction (N.isFrame_piece a) (p a (z a)).1.1 x) →
      ∀ z, δ (SmoothEulerStructure.mk (v z)
        (isRelativeVectorField_of_contMDiff (hv z).1 (hv z).2)) =
          s + ∑ a, inclG a ((d a).relClass (m a) (z a)))
    {g : κ → G} {τ : κ → ℤˣ}
    (hτ : ∀ j, seriesAction (single (g j) 1 - 1)
      (mapSeries (fun z => inclG (some j) ((d (some j)).relClass (m (some j)) z))
        fun z => (d (some j)).zeroSign (Q (some j)) z) = ⇑(single (0 : G) (τ j : ℤ)).coeff) :
    ∃ F : G → ℤ,
      (∀ (u : M.Field) (hu : IsEndField dM.isFrame dM.endField u),
        IsMonopoleCount dM.isFrame u (dM.form u) (F (δ (SmoothEulerStructure.mk u
          (isRelativeVectorField_of_contMDiff hu.contMDiff hu.ne_zero))))) ∧
      IsFiniteBelow φ F ∧
      seriesAction (∏ j, (single (g j) 1 - 1)) F =
        seriesAction (single s ((σ * ∏ j, τ j : ℤˣ) : ℤ))
          (mapSeries (inclG none) (mapSeries ((d none).relClass (m none))
            fun z => (d none).zeroSign (Q none) z)) := by
  have hfin : ∀ a, IsFiniteBelow (fun z => φ (inclG a ((d a).relClass (m a) z)))
      (fun z => (d a).zeroSign (Q a) z) := fun a k => by
    simpa only [hφ] using (finite_level (C := C) hr₀ hd (m := m) a k).subset fun z hz => hz.2
  refine ⟨_, fun u hu => h.isMonopoleCount_eq_tuples hf hpos hM hseam dM hr₀ hdM hd hm hmM hs Q
    hparity δ hδ inclG hφ s hvcls hu, ?_⟩
  obtain ⟨h1, -, h3⟩ := seriesAction_prod_eq_of_tuples (W := fun a => (d a).Zero) (inclG none)
    ((d none).relClass (m none)) (cl := fun a z => inclG a ((d a).relClass (m a) z))
    (fun _ => rfl) (sg := fun a z => (d a).zeroSign (Q a) z) hfin (c := g) (t := fun _ => 0)
    (σ := τ) hτ s σ rfl
  exact ⟨h1, by simpa using h3⟩

end Option

end SeibergWitten.TorsionSide.TorusCut

end
