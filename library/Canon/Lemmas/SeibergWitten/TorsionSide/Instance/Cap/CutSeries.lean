/-
The series of a closed cut manifold from the monopoles of its pieces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Chamber
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.GluedField
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Representative
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Form
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Series
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Structures
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.TupleClass

/-!
# The series of a cut manifold

Let a closed manifold be cut along seams into pieces with matched data whose periods are those of
a class of the manifold, and let every tuple of monopoles of the pieces have the field glued from
its representatives.  If on long necks the monopoles of every field with the direction of the
seams are listed by the tuples in its structure, with the products of their signs, then the
series of the manifold is the shifted series of the tuples: structures which turn across a seam
have no monopoles on long necks.

## Main definitions

* `SeibergWitten.TorsionSide.TorusCut.Neck.HasTupleLists`: the lists on long necks.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.Neck.mapSeries_relClass_eq_tuples`: the series.
* `SeibergWitten.TorsionSide.TorusCut.IsMatched.mapSeries_relClass_eq_tuples`: the series, with the
  necks and the fields chosen.
-/

open scoped Manifold ContDiff
open Set Filter Module Manifold MeasureTheory GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

variable {M : TorusManifold} {ι : Type} [Fintype ι] {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}
  [∀ a, ConnectedSpace (P a).carrier] [CompactSpace M.carrier] [ConnectedSpace M.carrier]

namespace Neck

variable (N : C.Neck d)

/-- On long necks the monopoles of the stretched form of every field with the direction of the
neck on the collars of the seams are listed by the tuples with homologous fields `v`, with
injective linearisations and `σ` times the products of the signs. -/
def HasTupleLists (h : C.IsMatched d r) (κ : M.carrier → Fin 3 → ℝ)
    (v : (∀ a, (d a).Zero) → M.Field) (sgn : ∀ a, (d a).Zero → ℤ) (σ : ℤ) : Prop :=
  ∀ u : M.Field,
    (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M.carrier)) →
    (∀ x, u x ≠ 0) →
    (∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x) →
    ∀ᶠ a : ℝ in atTop,
      ∃ q : {z : ∀ a, (d a).Zero // SmoothEulerStructure.Homologous (𝓡 3) (v z) u} →
          Configuration ((N.isCollar h).isLocalFrameOn_stretchFrame
            (isNeckProfile_cappedProfile a)),
        (∀ z, IsMonopole
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
            (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
              (frameTwoForm N.isFrame κ) κ (cappedProfile a)) (q z) ∧
          Function.Injective (linearization
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
            (fun x => ((q z).1 x).1.1) (fun x => ((q z).1 x).1.2)) ∧
          monopoleSign
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
            (q z) = σ * ∏ i, sgn i (z.1 i)) ∧
        ∀ c, IsMonopole
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u
            (stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
              (frameTwoForm N.isFrame κ) κ (cappedProfile a)) c →
          ∃! z, GaugeEquivalent
            ((N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a)) u c
            (q z)

/-- **The series of a cut manifold is the shifted series of the tuples.**  `p` picks
representatives with the direction of the end fields where the exhaustions are above one, and `v`
their glued fields. -/
theorem mapSeries_relClass_eq_tuples (h : C.IsMatched d r) (hM : M.numEnds = 0)
    (hseam : 0 < C.numSeams) {nM : ℕ} {bM : Basis (Fin nM) ℤ M.H} (dM : M.Data bM)
    (hx : ∀ a l, (d a).periods l =
      bM.constr ℤ dM.periods (TorusManifold.mapH (C.incl a) (b a l)))
    {m : ∀ a, (P a).H} (hm : ∀ a, (P a).IsCentre (m a)) {mM : M.H} (hmM : M.IsCentre mM) {s : M.H}
    (hs : 2 • s + mM = ∑ a, TorusManifold.mapH (C.incl a) (m a)) {sgnM : dM.Zero → ℤ} {ε σ : ℤ}
    (hsgn : ∀ (p : EndSolution dM.isFrame dM.endField dM.form dM.reference)
      (c : Configuration dM.isFrame),
      (∀ᵐ x ∂frameVolume dM.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv dM.frame i p.1.2 x)) →
        sgnM (Quot.mk _ p) = ε * monopoleSign dM.isFrame p.1.1 c)
    (sgn : ∀ a, (d a).Zero → ℤ) {φ : M.H →+ ℤ}
    (hfinite : ∀ a k,
      {z | φ (TorusManifold.mapH (C.incl a) ((d a).relClass (m a) z)) ≤ k}.Finite)
    {κ : M.carrier → Fin 3 → ℝ} (hκ : κ ∈ coclosedForms N.isFrame)
    (hκU : ∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z)
    (p : ∀ a, (d a).Zero →
      EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
    (hp : ∀ a z, Quot.mk _ (p a z) = z) (v : (∀ a, (d a).Zero) → M.Field)
    (hv : ∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0)
    (hvU : ∀ z, ∀ x ∈ C.seamRegion d 1,
      direction N.isFrame (v z) x = direction N.isFrame N.field x)
    (hvdir : ∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
      direction (N.isFrame_piece a) (p a (z a)).1.1 x)
    (hlist : N.HasTupleLists h κ v sgn σ) :
    mapSeries (dM.relClass mM) sgnM =
      seriesAction (single s (ε * σ))
        (mapSeries
          (fun z : ∀ a, (d a).Zero =>
            ∑ a, TorusManifold.mapH (C.incl a) ((d a).relClass (m a) (z a)))
          fun z => ∏ a, sgn a (z a)) := by
  have hEF := fun (u : M.Field) hu hu0 => dM.isEndField_of_numEnds_eq_zero hM (u := u) hu hu0
  refine dM.mapSeries_relClass_eq_tuples hM mM hsgn
    (fun k => dM.finite_relClass_le_of_numEnds_eq_zero hM mM k)
    (fun a z => TorusManifold.mapH (C.incl a) ((d a).relClass (m a) z)) sgn hfinite s v
    (fun z => hEF _ (hv z).1 (hv z).2) (fun z => ?_) (l := (atTop : Filter ℝ))
    (e := fun a => stretchFrame (C.seamRegion d 1) (C.seamHeight d) (cappedProfile a) N.frame)
    (he := fun a => (N.isCollar h).isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile a))
    (fun a x => ((N.isCollar h).orientation_stretchFrame (isNeckProfile_cappedProfile a) x).trans
      (N.orientation_eq x))
    (η := fun a => stretchedForm N.isFrame (C.seamRegion d 1) (C.seamHeight d)
      (frameTwoForm N.isFrame κ) κ (cappedProfile a))
    {u | (∀ x ∈ C.seamRegion d 1, direction N.isFrame u x = direction N.isFrame N.field x) ∨
      ∃ k, IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) u ≠ 0}
    (fun u hu => ?_) (fun u _ hu => ?_) fun u huA hu => ?_
  · rw [N.fieldClass_eq_add_sum h hM dM hm hmM hs (hEF _ (hv z).1 (hv z).2)
      (fun x hx => (congrFun (hvU z x hx) 2).trans (N.isRotatedFlatRegion.direction_two x hx))
      (w := fun a => (p a (z a)).1.1) (fun a => (p a (z a)).2.1)
      (fun a x => (hvdir z a x).symm)]
    refine congrArg (s + ·) (Finset.sum_congr rfl fun a _ => ?_)
    rw [← TorusManifold.Data.relClass_mk, hp]
  · exact N.exists_isEndField_representative h dM hu
  · exact (N.eventually_stretchedForm_mem h hseam bM dM.periods hx hκ hκU hu.contMDiff
      hu.ne_zero).mono fun a ha => ⟨ha.1, fun hn t ht => ha.2 hn t ht 0⟩
  · rcases huA with huU | hturn
    · exact hlist u hu.contMDiff hu.ne_zero huU
    · obtain ⟨k, hk⟩ := hturn
      exact N.eventually_exists_list_of_degree_ne_zero h bM dM.periods hx hκ hκU (fun z => (hv z).1)
        (fun z => (hv z).2)
        (fun z y hy => (congrFun (hvU z y hy) 2).trans (N.isRotatedFlatRegion.direction_two y hy))
        σ (fun z => ∏ i, sgn i (z i)) hu.contMDiff hu.ne_zero hk

end Neck

/-- **The series of a cut manifold**, when on every neck the tuples list the monopoles. -/
theorem IsMatched.mapSeries_relClass_eq_tuples (h : C.IsMatched d r)
    {f : Fin 3 → M.Field}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hpos : ∀ x, ((hf.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = M.orientation.toFun x)
    (hM : M.numEnds = 0) (hseam : 0 < C.numSeams) {nM : ℕ} {bM : Basis (Fin nM) ℤ M.H}
    (dM : M.Data bM)
    (hx : ∀ a l, (d a).periods l =
      bM.constr ℤ dM.periods (TorusManifold.mapH (C.incl a) (b a l)))
    {m : ∀ a, (P a).H} (hm : ∀ a, (P a).IsCentre (m a)) {mM : M.H} (hmM : M.IsCentre mM) {s : M.H}
    (hs : 2 • s + mM = ∑ a, TorusManifold.mapH (C.incl a) (m a)) {sgnM : dM.Zero → ℤ} {ε σ : ℤ}
    (hsgn : ∀ (p : EndSolution dM.isFrame dM.endField dM.form dM.reference)
      (c : Configuration dM.isFrame),
      (∀ᵐ x ∂frameVolume dM.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv dM.frame i p.1.2 x)) →
        sgnM (Quot.mk _ p) = ε * monopoleSign dM.isFrame p.1.1 c)
    (sgn : ∀ a, (d a).Zero → ℤ) {φ : M.H →+ ℤ}
    (hfinite : ∀ a k,
      {z | φ (TorusManifold.mapH (C.incl a) ((d a).relClass (m a) z)) ≤ k}.Finite)
    (hlist : ∀ (N : C.Neck d) (κ : M.carrier → Fin 3 → ℝ)
      (p : ∀ a, (d a).Zero →
        EndSolution (d a).isFrame (d a).endField (d a).form (d a).reference)
      (v : (∀ a, (d a).Zero) → M.Field),
      κ ∈ coclosedForms N.isFrame →
      (∀ z ∈ C.seamRegion d 1, κ z = r • direction N.isFrame N.field z) →
      (∀ a z, κ (C.pushed d a z) = N.pieceForm a z) →
      (∀ a z, Quot.mk _ (p a z) = z) →
      (∀ a z x, 1 < (d a).exhaustion x → direction (d a).isFrame (p a z).1.1 x =
        direction (d a).isFrame (d a).endField x) →
      (∀ a z, Tendsto (fun x => (p a z).1.2 x - (d a).reference x)
        (comap (d a).exhaustion atTop) (nhds 0)) →
      (∀ z, (ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        fun x => (⟨x, v z x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧ ∀ x, v z x ≠ 0) →
      (∀ z, ∀ x ∈ C.seamRegion d 1,
        direction N.isFrame (v z) x = direction N.isFrame N.field x) →
      (∀ z a x, direction N.isFrame (v z) (C.pushed d a x) =
        direction (N.isFrame_piece a) (p a (z a)).1.1 x) →
      N.HasTupleLists h κ v sgn σ) :
    mapSeries (dM.relClass mM) sgnM =
      seriesAction (single s (ε * σ))
        (mapSeries
          (fun z : ∀ a, (d a).Zero =>
            ∑ a, TorusManifold.mapH (C.incl a) ((d a).relClass (m a) (z a)))
          fun z => ∏ a, sgn a (z a)) := by
  obtain ⟨N⟩ := h.nonempty_neck hf hpos
  obtain ⟨κ, hκ, hκU, hκp⟩ := N.exists_coclosedForm h
  choose p hp hpd hpt using fun a z => (d a).exists_representative z
  choose v hv hv0 hvU hvdir using fun z : ∀ a, (d a).Zero =>
    N.exists_gluedField h (fun a => (p a (z a)).1.1) (fun a => (p a (z a)).2.1)
      fun a x hx => hpd a (z a) x hx
  exact N.mapSeries_relClass_eq_tuples h hM hseam dM hx hm hmM hs hsgn sgn hfinite hκ hκU p hp v
    (fun z => ⟨hv z, hv0 z⟩) hvU hvdir
    (hlist N κ p v hκ hκU hκp hp hpd hpt (fun z => ⟨hv z, hv0 z⟩) hvU hvdir)

end SeibergWitten.TorsionSide.TorusCut

end
