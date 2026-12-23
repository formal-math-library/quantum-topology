/-
Tangles of a marked surface as stated tangles of an open subsurface, with all states `+`.
-/
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.BigonTriangleEndLocus
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.OpensRestrict
import Canon.Lemmas.Skein.StatedEmbedding
import Canon.Lemmas.Skein.TangleIsotopyOpens

/-!
# From the skein algebra of a marked surface to a stated skein algebra

Let `P` be a set of marked points of the surface `S` and `V` an open subset of `S` which contains
the interior of `S` and `P`, such that two points of `P` on one boundary component of `V` lie in
one component of `P`; for instance the complement of a point on each boundary interval between
two components of `P`.  A tangle of the marked surface meets the boundary only over `P`, so it
lies over `V`, and with all states `+` it is a stated tangle of `V`, its *plus lift*.  Isotopic
tangles have isotopic plus lifts, skein triples and unions with a trivial loop lift to pictures
of the same kind, and the stack lifts to the stack.  So the plus lift induces a homomorphism
from the skein algebra of `(S, P)` at `r ^ 2` to the stated skein algebra of `V`, as soon as it
kills the unions with a trivial arc.

## Main definitions and statements

* `Skein.StatedTangle.IsPlusLift V T U`: `U` is the plus lift of `T`.
* `Skein.StatedTangle.exists_isPlusLift`, `Skein.StatedTangle.IsPlusLift.unique`: there is
  exactly one plus lift.
* `Skein.StatedTangle.IsPlusLift.isotopic`: plus lifts of isotopic tangles are isotopic.
* `Skein.MullerSkein.exists_algHom_plusLift`: the homomorphism.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {V : TopologicalSpace.Opens S} {P : Set S}

variable (V) in
/-- The stated tangle `U` of the open subset `V` is the *plus lift* of the tangle `T` of the
marked surface `(S, P)`: it has the same points and all its states are `+`. -/
def StatedTangle.IsPlusLift (T : StatedTangle I P Unit) (U : StatedSurfaceTangle I V) : Prop :=
  T.1.1 = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' U.1.1 ∧
    T.1.2 () = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' U.1.2 1 ∧ U.1.2 (-1) = ∅

omit [IsManifold I ∞ S] in
/-- The inclusion of the thickening of an open subset into the thickened surface is injective. -/
theorem injective_prodMap_val :
    Function.Injective (Prod.map (Subtype.val : V → S) (id : ℝ → ℝ)) :=
  Subtype.val_injective.prodMap Function.injective_id

omit [IsManifold I ∞ S] in
/-- With the constant state `+`, the ends labelled `+` are all the ends. -/
theorem bandEnds_const_one {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M)
    (σ : Fin m → Bool → Unit) : bandEnds a (fun _ _ => (1 : ℤˣ)) 1 = bandEnds a σ () := by
  ext p
  simp [bandEnds]

omit [IsManifold I ∞ S] in
/-- With the constant state `+`, no end is labelled `-`. -/
theorem bandEnds_const_one_neg {M : Type*} {m : ℕ} (a : Fin m → ℝ × ℝ → M) :
    bandEnds a (fun _ _ => (1 : ℤˣ)) (-1) = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨j, s, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hp <;> simp at h

omit [IsManifold I ∞ S] in
/-- A system of bands over `V` which is a boundary tangle with end locus the part of `P` in `V`
is a boundary tangle of `V`, when two points of `P` on one component of the boundary of `V` lie
in one component of `P`. -/
theorem IsTangleParam.of_preimage_val (hPV : P ⊆ V) (hPb : P ⊆ I.boundary S)
    (hcomp : ∀ x y : V, (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn (I.boundary V) x = connectedComponentIn (I.boundary V) y →
        connectedComponentIn P (x : S) = connectedComponentIn P (y : S))
    {n m : ℕ} {c : Fin n → ℝ × ℝ → V × ℝ} {a : Fin m → ℝ × ℝ → V × ℝ}
    (h : IsTangleParam I (Subtype.val ⁻¹' P) c a) : IsTangleParam I (I.boundary V) c a := by
  obtain ⟨hsys, hends, hmono, hheight⟩ := h
  refine ⟨hsys, fun j t ht s hs => ⟨hPb (hends j t ht s hs).1, (hends j t ht s hs).2⟩, hmono,
    fun p hp q hq hpb hqb hpq hpq' => ?_⟩
  have hp' : (p.1 : S) ∈ P := by
    obtain ⟨j, t, ht, s, hs, rfl⟩ :=
      IsTangleParam.exists_end_of_mem_boundary ⟨hsys, hends, hmono, hheight⟩ hp hpb
    exact (hends j t ht s hs).1
  have hq' : (q.1 : S) ∈ P := by
    obtain ⟨j, t, ht, s, hs, rfl⟩ :=
      IsTangleParam.exists_end_of_mem_boundary ⟨hsys, hends, hmono, hheight⟩ hq hqb
    exact (hends j t ht s hs).1
  exact hheight p hp q hq hpb hqb
    (connectedComponentIn_preimage_val_eq hPV hp' (hcomp _ _ hp' hq' hpq)) hpq'

omit [IsManifold I ∞ S] in
/-- The bands with ends of a tangle of the marked surface lie over every open subset which
contains the interior and the marked points. -/
theorem IsTangleParam.fst_mem_of_mem_bandRect (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V)
    (hPV : P ⊆ V) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I P c a) (j : Fin m) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (a j p).1 ∈ V := by
  by_cases hb : (a j p).1 ∈ I.boundary S
  · have ht : p.1 ∈ ({0, 1} : Set ℝ) :=
      (h.1.2.2.2.2.1 j p hp).1 (TangleStack.mem_boundary_prod_real_iff.2 hb)
    exact hPV (h.2.1 j p.1 ht p.2 hp.2).1
  · refine hV _ ?_
    by_contra hi
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not] at hi
    exact hb hi

/-- A parametrised tangle of the marked surface comes from a parametrised tangle over `V`. -/
theorem IsTangleParam.exists_lift_opens (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V)
    (hPV : P ⊆ V) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (h : IsTangleParam I P c a) :
    ∃ (c' : Fin n → ℝ × ℝ → V × ℝ) (a' : Fin m → ℝ × ℝ → V × ℝ),
      IsTangleParam I (Subtype.val ⁻¹' P) c' a' ∧
      (∀ i s t, |t| ≤ 1 → (((c' i (s, t)).1 : S), (c' i (s, t)).2) = c i (s, t)) ∧
      ∀ j, ∀ p ∈ bandRect, (((a' j p).1 : S), (a' j p).2) = a j p := by
  classical
  have hint : ∀ p : S × ℝ, p ∈ (I.prod 𝓘(ℝ, ℝ)).interior (S × ℝ) → p.1 ∈ V := fun p hp =>
    hV p.1 (Height.mem_interior_prod_real_iff.1 hp)
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_mem_of_isOpen (F := fun _ => c)
    (fun i => (h.1.1.1 i).continuous.comp continuous_snd) (fun _ _ => h.1.1)
    ((I.prod 𝓘(ℝ, ℝ)).isOpen_interior (M := S × ℝ) (n := ∞) (by simp))
    fun _ _ i s t ht => h.1.1.2.2.2.2 i s t ht
  have hc : ∀ i (p : ℝ × ℝ), (c i (p.1, widthClamp δ p.2)).1 ∈ V := fun i p =>
    hint _ (hδU 0 ⟨le_rfl, zero_le_one⟩ i p.1 _ (abs_widthClamp_lt hδ p.2))
  have hid : ∀ t : ℝ, |t| ≤ 1 → widthClamp δ t = t := fun t ht =>
    widthClamp_of_abs_le hδ (by linarith)
  let d : Fin m → V := fun j => ⟨(a j (0, 0)).1, hPV (h.2.1 j 0 (Or.inl rfl) 0 ⟨by norm_num,
    zero_le_one⟩).1⟩
  let c' : Fin n → ℝ × ℝ → V × ℝ := fun i p =>
    (⟨(c i (p.1, widthClamp δ p.2)).1, hc i p⟩, (c i (p.1, widthClamp δ p.2)).2)
  let a' : Fin m → ℝ × ℝ → V × ℝ := fun j p =>
    (if hp : (a j p).1 ∈ V then ⟨(a j p).1, hp⟩ else d j, (a j p).2)
  have ha' : ∀ j, ∀ p ∈ bandRect, (((a' j p).1 : S), (a' j p).2) = a j p := fun j p hp => by
    simp only [a', dif_pos (h.fst_mem_of_mem_bandRect hV hPV j hp)]
  have hc' : ∀ i s t, |t| ≤ 1 → (((c' i (s, t)).1 : S), (c' i (s, t)).2) = c i (s, t) :=
    fun i s t ht => by simp only [c', hid t ht]
  refine ⟨c', a', IsTangleParam.of_thickened_val (IsTangleParam.congr_arcs ?_ ha'), hc', ha'⟩
  refine h.congr_closed (h.1.1.comp_widthClamp hδ) ?_
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, (hc' i s t ht).symm⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    exact ⟨i, s, t, ht, hc' i s t ht⟩

omit [IsManifold I ∞ S] in
/-- The points of bands over `V` which have the values of bands of the surface, read in the
surface. -/
theorem image_bandSystemSet_of_eqOn {n m : ℕ} {c' : Fin n → ℝ × ℝ → V × ℝ}
    {a' : Fin m → ℝ × ℝ → V × ℝ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hc : ∀ i s t, |t| ≤ 1 → (((c' i (s, t)).1 : S), (c' i (s, t)).2) = c i (s, t))
    (ha : ∀ j, ∀ p ∈ bandRect, (((a' j p).1 : S), (a' j p).2) = a j p) :
    Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' bandSystemSet c' a' = bandSystemSet c a := by
  rw [← TangleStack.bandSystemSet_comp, bandSystemSet, bandSystemSet]
  congr 1
  · ext x
    exact ⟨fun ⟨i, s, t, ht, hx⟩ => ⟨i, s, t, ht, (hc i s t ht).symm.trans hx⟩,
      fun ⟨i, s, t, ht, hx⟩ => ⟨i, s, t, ht, (hc i s t ht).trans hx⟩⟩
  · unfold arcBandSet
    exact iUnion_congr fun j => image_congr fun p hp => ha j p hp

omit [IsManifold I ∞ S] in
/-- The ends of bands over `V` which have the values of bands of the surface, read in the
surface. -/
theorem image_bandEnds_of_eqOn {L : Type*} {m : ℕ} {a' : Fin m → ℝ × ℝ → V × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ}
    (ha : ∀ j, ∀ p ∈ bandRect, (((a' j p).1 : S), (a' j p).2) = a j p) (σ : Fin m → Bool → L)
    (l : L) :
    Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' bandEnds a' σ l = bandEnds a σ l := by
  rw [← TangleStack.bandEnds_comp]
  ext x
  simp only [mem_bandEnds_iff]
  refine exists_congr fun e => and_congr_right fun _ => exists_congr fun s =>
    and_congr_right fun hs => ?_
  rw [Function.comp_apply, Prod.map, id, ha _ _ (endParam_mem_bandRect e.2 hs)]

/-- Every tangle of the marked surface has a plus lift. -/
theorem StatedTangle.exists_isPlusLift (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V)
    (hPV : P ⊆ V) (hPb : P ⊆ I.boundary S)
    (hcomp : ∀ x y : V, (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn (I.boundary V) x = connectedComponentIn (I.boundary V) y →
        connectedComponentIn P (x : S) = connectedComponentIn P (y : S))
    (T : StatedTangle I P Unit) : ∃ U, T.IsPlusLift V U := by
  obtain ⟨n, m, c, a, σ, h, hB, he⟩ := T.2
  obtain ⟨c', a', h', hc, ha⟩ := h.exists_lift_opens hV hPV
  refine ⟨⟨(bandSystemSet c' a', bandEnds a' fun _ _ => (1 : ℤˣ)), n, m, c', a',
      fun _ _ => (1 : ℤˣ),
    h'.of_preimage_val hPV hPb hcomp, rfl, rfl⟩, ?_, ?_, bandEnds_const_one_neg a'⟩
  · rw [hB]
    exact (image_bandSystemSet_of_eqOn hc ha).symm
  · show T.1.2 () = Prod.map Subtype.val id '' bandEnds a' (fun _ _ => 1) 1
    rw [bandEnds_const_one a' σ, image_bandEnds_of_eqOn ha, he]

omit [IsManifold I ∞ S] in
/-- A tangle has at most one plus lift. -/
theorem StatedTangle.IsPlusLift.unique [IsManifold I ∞ S] {T : StatedTangle I P Unit}
    {U U' : StatedSurfaceTangle I V} (h : T.IsPlusLift V U) (h' : T.IsPlusLift V U') :
    U = U' := by
  refine Subtype.ext (Prod.ext (injective_prodMap_val.image_injective (h.1.symm.trans h'.1))
    (funext fun l => ?_))
  rcases Int.units_eq_one_or l with rfl | rfl
  · exact injective_prodMap_val.image_injective (h.2.1.symm.trans h'.2.1)
  · exact h.2.2.trans h'.2.2.symm

/-- Plus lifts of isotopic tangles are isotopic. -/
theorem StatedTangle.IsPlusLift.isotopic (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V)
    (hPV : P ⊆ V) (hPb : P ⊆ I.boundary S)
    (hcomp : ∀ x y : V, (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn (I.boundary V) x = connectedComponentIn (I.boundary V) y →
        connectedComponentIn P (x : S) = connectedComponentIn P (y : S))
    {T T' : StatedTangle I P Unit} (hT : T.IsotopicB T') {U U' : StatedSurfaceTangle I V}
    (h : T.IsPlusLift V U) (h' : T'.IsPlusLift V U') : U.IsotopicB U' := by
  rcases isEmpty_or_nonempty V with hE | hE
  · have hU : U = U' := by
      refine Subtype.ext (Prod.ext ?_ (funext fun l => ?_))
      · exact (eq_empty_of_forall_notMem fun p _ => hE.false p.1).trans
          (eq_empty_of_forall_notMem fun p _ => hE.false p.1).symm
      · exact (eq_empty_of_forall_notMem fun p _ => hE.false p.1).trans
          (eq_empty_of_forall_notMem fun p _ => hE.false p.1).symm
    rw [hU]
    exact TangleStack.isotopic_refl U'
  -- the tangle of the preimage of the marked points with the points of `U`
  obtain ⟨n₀, m₀, c₀, a₀, σ₀, h₀, hB₀, he₀⟩ := T.2
  obtain ⟨c₁, a₁, h₁, hc₁, ha₁⟩ := h₀.exists_lift_opens hV hPV
  let W : StatedTangle I (Subtype.val ⁻¹' P : Set V) Unit :=
    ⟨(bandSystemSet c₁ a₁, bandEnds a₁ σ₀), n₀, m₀, c₁, a₁, σ₀, h₁, rfl, rfl⟩
  have hW : T.1.1 = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' W.1.1 := by
    rw [hB₀]
    exact (image_bandSystemSet_of_eqOn hc₁ ha₁).symm
  have hWe : ∀ l, T.1.2 l = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' W.1.2 l := by
    intro l
    rw [he₀]
    exact (image_bandEnds_of_eqOn ha₁ σ₀ l).symm
  obtain ⟨W', hW', hW'e, n, m, c, a, σ, hdef, hpar, e0, e1⟩ :=
    StatedTangle.IsotopicB.exists_lift_opens hV hPV rfl hW hWe hT
  have lift_eq : ∀ {T : StatedTangle I P Unit} {U : StatedSurfaceTangle I V}
      {W : StatedTangle I (Subtype.val ⁻¹' P : Set V) Unit} {u : ℝ},
      T.IsPlusLift V U → T.1.1 = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' W.1.1 →
      (∀ l, T.1.2 l = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' W.1.2 l) →
      W.1 = (bandSystemSet (c u) (a u), bandEnds (a u) σ) →
      U.1 = (bandSystemSet (c u) (a u), bandEnds (a u) fun _ _ => 1) := by
    intro T U W u hTU hB he hu
    refine Prod.ext ?_ (funext fun l => ?_)
    · rw [injective_prodMap_val.image_injective (hTU.1.symm.trans hB), hu]
    · rcases Int.units_eq_one_or l with rfl | rfl
      · rw [injective_prodMap_val.image_injective (hTU.2.1.symm.trans (he ())), hu]
        exact (bandEnds_const_one (a u) σ).symm
      · rw [hTU.2.2]
        exact (bandEnds_const_one_neg (a u)).symm
  exact ⟨n, m, c, a, fun _ _ => 1, hdef,
    fun u hu => (hpar u hu).of_preimage_val hPV hPb hcomp, lift_eq h hW hWe e0,
    lift_eq h' hW' hW'e e1⟩

/-- The plus lift of the empty tangle is the empty tangle. -/
theorem StatedTangle.isPlusLift_empty :
    (StatedTangle.empty I P Unit).IsPlusLift V (StatedTangle.empty I (I.boundary V) ℤˣ) :=
  ⟨(image_empty _).symm, (image_empty _).symm, rfl⟩

/-- The plus lift of a stack is the stack of the plus lifts. -/
theorem StatedTangle.IsPlusLift.stack {T₁ T₂ : StatedTangle I P Unit}
    {U₁ U₂ : StatedSurfaceTangle I V} (h₁ : T₁.IsPlusLift V U₁) (h₂ : T₂.IsPlusLift V U₂) :
    (T₁.stack T₂).IsPlusLift V (U₁.stack U₂) := by
  have key : ∀ (g : ℝ → ℝ) (A : Set (V × ℝ)),
      Prod.map (id : S → S) g '' (Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' A) =
        Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' (Prod.map (id : V → V) g '' A) := by
    intro g A
    rw [image_image, image_image]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · show _ ∪ _ = _ '' (_ ∪ _)
    rw [h₁.1, h₂.1, image_union, key, key]
  · show _ ∪ _ = _ '' (_ ∪ _)
    rw [h₁.2.1, h₂.2.1, image_union, key, key]
  · show _ ∪ _ = ∅
    rw [h₁.2.2, h₂.2.2, image_empty, image_empty, union_empty]

section Ball

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I S}

/-- An oriented coordinate ball of the thickened surface is one of the thickening of an open
subset which contains the interior. -/
theorem IsOrientedBall.exists_thickened_opens (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V)
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    ∃ φ' : EuclideanSpace ℝ (Fin 3) → V × ℝ,
      IsOrientedBall (thickenedOrientation (o.restrictOpens V)) φ' ∧
        ∀ x, Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) (φ' x) = φ x := by
  obtain ⟨hs, ho, hi⟩ := hφ
  have hmem : ∀ x, (φ x).1 ∈ V := fun x => hV _ (Height.mem_interior_prod_real_iff.1
    (isInteriorPoint_of_preserves hs ho BoundarylessManifold.isInteriorPoint))
  let φ' : EuclideanSpace ℝ (Fin 3) → V × ℝ := fun x => (⟨(φ x).1, hmem x⟩, (φ x).2)
  have hs' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ' :=
    contMDiff_thickened_of_val hs
  have hj : (thickenedOrientation (o.restrictOpens V)).Preserves (thickenedOrientation o)
      (Prod.map (Subtype.val : V → S) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves V)
      (fun x => Manifold.Orientation.preservesAt_id _ x)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) mdifferentiable_id
  exact ⟨φ', ⟨hs', fun x => Manifold.Orientation.PreservesAt.of_comp_left (hj (φ' x)) (ho x)
    (contMDiff_prodMap_subtype_val.mdifferentiableAt (by simp))
    (hs'.mdifferentiableAt (by simp)), fun x hx y hy hxy => hi hx hy
      (congrArg (Prod.map (Subtype.val : V → S) (id : ℝ → ℝ)) hxy)⟩, fun x => rfl⟩

omit [IsManifold I ∞ S] [FiniteDimensional ℝ E] in
/-- A set of the thickening of `V`, cut by the image of a coordinate ball, read in the
surface. -/
theorem eq_image_inter_iff {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    {φ' : EuclideanSpace ℝ (Fin 3) → V × ℝ}
    (hφ : ∀ x, Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) (φ' x) = φ x)
    (A : Set (EuclideanSpace ℝ (Fin 3))) :
    φ '' A = Prod.map (Subtype.val : V → S) (id : ℝ → ℝ) '' (φ' '' A) := by
  rw [image_image]
  exact (image_congr fun x _ => hφ x).symm

/-- The plus lifts of a skein triple form a skein triple. -/
theorem StatedTangle.IsSkeinTriple.plusLift (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V)
    (hPV : P ⊆ V) (hPb : P ⊆ I.boundary S)
    (hcomp : ∀ x y : V, (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn (I.boundary V) x = connectedComponentIn (I.boundary V) y →
        connectedComponentIn P (x : S) = connectedComponentIn P (y : S))
    {Tp TA TB : StatedTangle I P Unit} (hT : StatedTangle.IsSkeinTriple o Tp TA TB)
    {Up UA UB : StatedSurfaceTangle I V} (hp : Tp.IsPlusLift V Up) (hA : TA.IsPlusLift V UA)
    (hB : TB.IsPlusLift V UB) :
    StatedTangle.IsSkeinTriple (o.restrictOpens V) Up UA UB := by
  obtain ⟨φ, hφ, ⟨n, m, c, a, hpar, hset, hover, hunder⟩, i1, i2, i3, d1, d2, e1, e2⟩ := hT
  obtain ⟨φ', hφ', heq⟩ := hφ.exists_thickened_opens hV
  obtain ⟨c', a', hpar', hc, ha⟩ := hpar.exists_lift_opens hV hPV
  have hinj := injective_prodMap_val (V := V) (S := S)
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsCrossStrip c φ σ ∨ IsArcCrossStrip a φ σ →
        IsCrossStrip c' φ' σ ∨ IsArcCrossStrip a' φ' σ := by
    rintro σ (⟨i, t₀, r, e, hr, he, hs⟩ | ⟨k, t₀, r, e, hr, he, hs⟩)
    · refine Or.inl ⟨i, t₀, r, e, hr, he, fun t ht s hs' => hinj ?_⟩
      rw [heq, ← hs t ht s hs']
      exact hc i _ _ (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs')
    · refine Or.inr ⟨k, t₀, r, e, hr, he, fun t ht s hs' =>
        ⟨(hs t ht s hs').1, (hs t ht s hs').2.1, hinj ?_⟩⟩
      rw [heq, ← (hs t ht s hs').2.2]
      exact ha k _ ⟨⟨(hs t ht s hs').1, (hs t ht s hs').2.1⟩,
        abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs')⟩
  refine ⟨φ', hφ', ⟨n, m, c', a', hpar'.of_preimage_val hPV hPb hcomp, hinj.image_injective ?_,
    hstrip _ hover, hstrip _ hunder⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hp.1, hset]
    exact (image_bandSystemSet_of_eqOn hc ha).symm
  · refine hinj.image_injective ?_
    rw [image_inter hinj, ← hp.1, ← eq_image_inter_iff heq, ← eq_image_inter_iff heq]
    exact i1
  · refine hinj.image_injective ?_
    rw [image_inter hinj, ← hA.1, ← eq_image_inter_iff heq, ← eq_image_inter_iff heq]
    exact i2
  · refine hinj.image_injective ?_
    rw [image_inter hinj, ← hB.1, ← eq_image_inter_iff heq, ← eq_image_inter_iff heq]
    exact i3
  · refine hinj.image_injective ?_
    rw [image_sdiff hinj, image_sdiff hinj, ← hp.1, ← hA.1, ← eq_image_inter_iff heq]
    exact d1
  · refine hinj.image_injective ?_
    rw [image_sdiff hinj, image_sdiff hinj, ← hp.1, ← hB.1, ← eq_image_inter_iff heq]
    exact d2
  · funext l
    rcases Int.units_eq_one_or l with rfl | rfl
    · exact hinj.image_injective (by rw [← hp.2.1, ← hA.2.1, e1])
    · exact hp.2.2.trans hA.2.2.symm
  · funext l
    rcases Int.units_eq_one_or l with rfl | rfl
    · exact hinj.image_injective (by rw [← hp.2.1, ← hB.2.1, e2])
    · exact hp.2.2.trans hB.2.2.symm

/-- The plus lift of the union with a trivial loop is the union with a trivial loop. -/
theorem StatedTangle.IsTrivialLoopUnion.plusLift (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V)
    {T T' : StatedTangle I P Unit} (hT : StatedTangle.IsTrivialLoopUnion o T T')
    {U U' : StatedSurfaceTangle I V} (h : T.IsPlusLift V U) (h' : T'.IsPlusLift V U') :
    StatedTangle.IsTrivialLoopUnion (o.restrictOpens V) U U' := by
  obtain ⟨φ, hφ, hdisj, hun, he⟩ := hT
  obtain ⟨φ', hφ', heq⟩ := hφ.exists_thickened_opens hV
  have hinj := injective_prodMap_val (V := V) (S := S)
  refine ⟨φ', hφ', ?_, hinj.image_injective ?_, ?_⟩
  · rw [eq_image_inter_iff heq, h.1] at hdisj
    exact (disjoint_image_iff hinj).1 hdisj
  · rw [image_union, ← h.1, ← h'.1, ← eq_image_inter_iff heq]
    exact hun
  · funext l
    rcases Int.units_eq_one_or l with rfl | rfl
    · exact hinj.image_injective (by rw [← h'.2.1, ← h.2.1, he])
    · exact h'.2.2.trans h.2.2.symm

namespace MullerSkein

/-- **All states `+`.**  If the plus lifts of the unions with a trivial arc have class `0`, the
plus lift gives a homomorphism from the skein algebra of the marked surface `(S, P)` at `r ^ 2`
to the stated skein algebra of the open subset `V`. -/
theorem exists_algHom_plusLift (hV : ∀ x : S, I.IsInteriorPoint x → x ∈ V) (hPV : P ⊆ V)
    (hPb : P ⊆ I.boundary S)
    (hcomp : ∀ x y : V, (x : S) ∈ P → (y : S) ∈ P →
      connectedComponentIn (I.boundary V) x = connectedComponentIn (I.boundary V) y →
        connectedComponentIn P (x : S) = connectedComponentIn P (y : S))
    (R : Type*) [CommRing R] (r : Rˣ)
    (harc : ∀ (T T' : StatedTangle I P Unit) (U' : StatedSurfaceTangle I V),
      T.IsContractibleArcUnion T' → T'.IsPlusLift V U' →
        StatedSkein.mk (o.restrictOpens V) R r U' = 0) :
    ∃ F : MullerSkein o P R (r ^ 2) →ₐ[R] StatedSkein (o.restrictOpens V) R r,
      ∀ (T : StatedTangle I P Unit) (U : StatedSurfaceTangle I V), T.IsPlusLift V U →
        F (mk o P R (r ^ 2) T) = StatedSkein.mk (o.restrictOpens V) R r U := by
  choose lift hlift using StatedTangle.exists_isPlusLift hV hPV hPb hcomp
  let o' := o.restrictOpens V
  obtain ⟨F, hF⟩ := exists_lift o P R (r ^ 2) (fun T => StatedSkein.mk o' R r (lift T))
    (fun T T' hT => StatedSkein.mk_eq_of_isotopic
      ((hlift T).isotopic hV hPV hPb hcomp hT (hlift T')))
    (fun Tp TA TB hT => StatedSkein.mk_skein
      (hT.plusLift hV hPV hPb hcomp (hlift Tp) (hlift TA) (hlift TB)))
    (fun T T' hT => StatedSkein.mk_loop (hT.plusLift hV (hlift T) (hlift T')))
    (fun T T' hT => harc T T' (lift T') hT (hlift T'))
  have hone : F 1 = 1 := by
    rw [one_def, hF, (hlift _).unique StatedTangle.isPlusLift_empty, ← StatedSkein.one_def]
  have hmul : ∀ x y, F (x * y) = F x * F y := by
    intro x y
    induction x using induction_on with
    | hmk T₁ =>
      induction y using induction_on with
      | hmk T₂ =>
        rw [mk_mul_mk, hF, hF, hF, StatedSkein.mk_mul_mk,
          (hlift _).unique ((hlift T₁).stack (hlift T₂))]
      | hzero => simp
      | hadd y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
      | hsmul c y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
    | hzero => simp
    | hadd x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
    | hsmul c x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]
  exact ⟨AlgHom.ofLinearMap F hone hmul,
    fun T U hU => (hF T).trans (congrArg _ ((hlift T).unique hU))⟩

end MullerSkein

end Ball

end Skein
