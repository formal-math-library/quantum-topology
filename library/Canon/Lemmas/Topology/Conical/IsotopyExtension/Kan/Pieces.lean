/-
Families on hyperplanes from pieces of the target.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.Hyperplanes
import Canon.Lemmas.Topology.Conical.SecondCountable
import Canon.Lemmas.Topology.Conical.Splitting.Pieces
import Mathlib.Topology.Compactness.Paracompact

/-!
# Families on hyperplanes, piece by piece

A paracompact locally compact Hausdorff space falls into open and closed σ-compact pieces, and
those of a conically smooth stratified space are second countable.  Along a segment of parameters
a point stays in its piece, so families into such a space are made one piece at a time: no
countability of the source is needed.

## Main results

* `Topology.exists_isClopen_pieces`: the pieces.
* `Topology.IsotopyExtensionIn.exists_global_family_on_hyperplanes`.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace Topology

/-- A paracompact locally compact Hausdorff space is partitioned into open and closed σ-compact
pieces. -/
theorem exists_isClopen_pieces (X : Type*) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    [WeaklyLocallyCompactSpace X] :
    ∃ S : X → Set X, (∀ x, IsClopen (S x) ∧ x ∈ S x ∧ IsSigmaCompact (S x)) ∧
      ∀ x, ∀ y ∈ S x, S y = S x := by
  choose K hK hxK using fun x : X => exists_compact_mem_nhds x
  obtain ⟨v, hvo, hcov, hlf, hvK⟩ := precise_refinement (fun x => interior (K x))
    (fun x => isOpen_interior)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hxK x)⟩)
  have hvc : ∀ a, IsCompact (closure (v a)) := fun a =>
    (hK a).of_isClosed_subset isClosed_closure
      (closure_minimal ((hvK a).trans interior_subset) (hK a).isClosed)
  let r : X → X → Prop := fun a b => (v a ∩ v b).Nonempty
  have hfin : ∀ a, {b | r a b}.Finite := fun a =>
    (hlf.finite_nonempty_inter_compact (hvc a)).subset fun b ⟨w, hwa, hwb⟩ =>
      ⟨w, hwb, subset_closure hwa⟩
  have hsymm : Std.Symm r := ⟨fun a b ⟨w, hwa, hwb⟩ => ⟨w, hwb, hwa⟩⟩
  let cls : X → Set X := fun a => {b | Relation.ReflTransGen r a b}
  have hcls : ∀ a, (cls a).Countable := fun a => by
    let F : ℕ → Set X := fun n => Nat.rec {a} (fun _ s => ⋃ b ∈ s, {c | r b c}) n
    have hF : ∀ n, (F n).Finite := fun n => by
      induction n with
      | zero => exact finite_singleton a
      | succ n ih => exact ih.biUnion fun b _ => hfin b
    refine (countable_iUnion fun n => (hF n).countable).mono fun b hb => ?_
    induction hb with
    | refl => exact mem_iUnion.2 ⟨0, rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨n, hn⟩ := mem_iUnion.1 ih
      exact mem_iUnion.2 ⟨n + 1, mem_iUnion₂.2 ⟨b, hn, hbc⟩⟩
  have hc : ∀ x : X, ∃ a, x ∈ v a := fun x => mem_iUnion.1 (hcov ▸ mem_univ x)
  choose i hi using hc
  let S : X → Set X := fun x => ⋃ b ∈ cls (i x), v b
  have hmem : ∀ {x y b}, b ∈ cls (i x) → y ∈ v b → i y ∈ cls (i x) := fun {x y b} hb hy =>
    hb.tail ⟨y, hy, hi y⟩
  have hclosed : ∀ x, IsClosed (S x) := fun x => isClosed_of_closure_subset fun y hy => by
    obtain ⟨w, hwy, hw⟩ := mem_closure_iff.1 hy (v (i y)) (hvo _) (hi y)
    obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.1 hw
    exact mem_iUnion₂.2 ⟨i y, hb.tail ⟨w, hwb, hwy⟩, hi y⟩
  refine ⟨S, fun x => ⟨⟨hclosed x, isOpen_biUnion fun b _ => hvo b⟩,
    mem_iUnion₂.2 ⟨i x, Relation.ReflTransGen.refl, hi x⟩, ?_⟩, fun x y hy => ?_⟩
  · have h : S x = ⋃₀ ((fun b => closure (v b)) '' cls (i x)) := by
      refine subset_antisymm (iUnion₂_subset fun b hb =>
        subset_closure.trans (subset_sUnion_of_mem (mem_image_of_mem _ hb))) ?_
      rintro y ⟨_, ⟨b, hb, rfl⟩, hy⟩
      exact closure_minimal (subset_biUnion_of_mem (u := v) hb) (hclosed x) hy
    rw [h]
    refine isSigmaCompact_sUnion_of_isCompact ((hcls _).image _) ?_
    rintro _ ⟨b, -, rfl⟩
    exact hvc b
  · obtain ⟨b, hb, hyb⟩ := mem_iUnion₂.1 hy
    have h := hmem hb hyb
    have he : cls (i y) = cls (i x) := Set.ext fun c =>
      ⟨fun hc => h.trans hc,
        fun hc => (Std.Symm.symm (r := Relation.ReflTransGen r) _ _ h).trans hc⟩
    exact congrArg (fun s => ⋃ b ∈ s, v b) he

/-- A σ-compact part of a conically smooth stratified space is second countable. -/
theorem ConicallySmoothStratifiedSpace.secondCountableTopology_of_isSigmaCompact
    (Y : ConicallySmoothStratifiedSpace) {S : Set Y.carrier} (hS : IsSigmaCompact S) :
    SecondCountableTopology S := by
  choose U hU hyU hsc using fun y => Y.str.2.isCZeroStratified.exists_open_secondCountable y
  obtain ⟨t, ht, hcov⟩ := hS.isLindelof.elim_countable_subcover U hU
    fun y _ => mem_iUnion.2 ⟨y, hyU y⟩
  have := ht.to_subtype
  have hcov' : ⋃ y : t, (Subtype.val ⁻¹' U y.1 : Set S) = univ := eq_univ_of_forall fun z => by
    obtain ⟨y, hy, hz⟩ := mem_iUnion₂.1 (hcov z.2)
    exact mem_iUnion.2 ⟨⟨y, hy⟩, hz⟩
  have : ∀ y : t, SecondCountableTopology (Subtype.val ⁻¹' U y.1 : Set S) := fun y =>
    have := hsc y.1
    (IsEmbedding.subtypeVal.restrict (t := U y.1) (mapsTo_preimage _ _)).secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun y : t => (hU y.1).preimage continuous_subtype_val) hcov'

variable {X Y : ConicallySmoothStratifiedSpace}

/-- Compatible families on coordinate hyperplanes are the restrictions of one family, whatever
the source. -/
theorem IsotopyExtensionIn.exists_global_family_on_hyperplanes {ι : Type} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (hY : IsotopyExtensionIn Y univ)
    {D : ι → (ι → ℝ) × X.carrier → Y.carrier} (hD : ∀ i, IsOpenEmbeddingFamily (ι → ℝ) (D i))
    (hDπ : ∀ i u x, D i (hyperplaneProj i u, x) = D i (u, x))
    (hcompat : ∀ i k u x, u i = 0 → u k = 0 → D i (u, x) = D k (u, x)) :
    ∃ F, IsOpenEmbeddingFamily (ι → ℝ) F ∧ ∀ i u x, u i = 0 → F (u, x) = D i (u, x) := by
  classical
  have := Y.weaklyLocallyCompactSpace
  have := X.weaklyLocallyCompactSpace
  obtain ⟨S, hS, hSeq⟩ := exists_isClopen_pieces Y.carrier
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let d : X.carrier → Y.carrier := fun x => D i₀ (0, x)
  have hd : IsEmbedding d :=
    IsEmbedding.of_comp ((hD i₀).continuous.comp (continuous_const.prodMk continuous_id))
      (continuous_const.prodMk continuous_id : Continuous fun y : Y.carrier => ((0 : ι → ℝ), y))
      ((hD i₀).1.isEmbedding.comp (isEmbedding_prodMkRight (0 : ι → ℝ)))
  let P : range S → Set X.carrier := fun T => d ⁻¹' T.1
  have hT : ∀ T : range S, IsClopen T.1 ∧ IsSigmaCompact T.1 := by
    rintro ⟨_, y, rfl⟩
    exact ⟨(hS y).1, (hS y).2.2⟩
  have hP : ∀ T, IsOpen (P T) := fun T => (hT T).1.2.preimage hd.continuous
  have hPc : ∀ T, IsClosed (P T) := fun T => (hT T).1.1.preimage hd.continuous
  have hpara : ∀ T, ParacompactSpace (P T) := fun T =>
    (hPc T).isClosedEmbedding_subtypeVal.paracompactSpace
  have key : ∀ T : range S, ∃ G : (ι → ℝ) × (X.openSubspace (hP T)).carrier → Y.carrier,
      IsOpenEmbeddingFamily (X := X.openSubspace (hP T)) (ι → ℝ) G ∧
        ∀ i u x, u i = 0 → G (u, x) = D i (u, x.1) := by
    intro T
    have := Y.secondCountableTopology_of_isSigmaCompact (hT T).2
    have : SecondCountableTopology (P T) :=
      (hd.restrict (t := T.1) (mapsTo_preimage d T.1)).secondCountableTopology
    have : SecondCountableTopology (X.openSubspace (hP T)).carrier := this
    have := (X.openSubspace (hP T)).weaklyLocallyCompactSpace
    exact hY.exists_family_on_hyperplanes (X := X.openSubspace (hP T))
      (D := fun i z => D i (z.1, z.2.1))
      (fun i => (hD i).comp (X.isOpenEmbeddingFamily_val (hP T) (ι → ℝ)))
      (fun i u x => hDπ i u x.1) fun i k u x hi hk => hcompat i k u x.1 hi hk
  choose G hG hGD using key
  have hin : ∀ (x : X.carrier), x ∈ P ⟨S (d x), d x, rfl⟩ := fun x => (hS (d x)).2.1
  let F : (ι → ℝ) × X.carrier → Y.carrier := fun z =>
    G ⟨S (d z.2), d z.2, rfl⟩ (z.1, ⟨z.2, hin z.2⟩)
  have hF : ∀ (T : range S) u x (h : x ∈ P T), F (u, x) = G T (u, ⟨x, h⟩) := by
    intro T u x h
    obtain ⟨_, y, rfl⟩ := T
    have he : S (d x) = S y := hSeq y (d x) h
    have hsub : ∀ (T' : range S) (h' : x ∈ P T'), T'.1 = S y →
        G T' (u, ⟨x, h'⟩) = G ⟨S y, y, rfl⟩ (u, ⟨x, h⟩) := by
      intro T' h' e
      obtain rfl : T' = ⟨S y, y, rfl⟩ := Subtype.ext e
      rfl
    exact hsub _ _ he
  -- along a segment of parameters a point stays in its piece
  have hstay : ∀ (T : range S) u (x : P T), G T (u, x) ∈ T.1 := by
    intro T u x
    have hc : Continuous fun t : ℝ => G T (t • u, x) :=
      (hG T).continuous.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    have h0 : G T ((0 : ℝ) • u, x) ∈ T.1 := by
      rw [zero_smul, hGD T i₀ 0 x rfl]
      exact x.2
    have h1 : (1 : ℝ) ∈ (fun t : ℝ => G T (t • u, x)) ⁻¹' T.1 :=
      ((hT T).1.preimage hc).eq_univ ⟨0, h0⟩ ▸ mem_univ _
    simpa using h1
  have hincl : ∀ T, IsOpenEmbedding fun w : (ι → ℝ) × P T => (w.1, w.2.1) := fun T =>
    IsOpenEmbedding.id.prodMap (hP T).isOpenEmbedding_subtypeVal
  refine ⟨F, Supplements.isOpenEmbeddingFamily_iff.2
    ⟨?_, fun w w' hw => ?_, .of_local fun z _ => ?_, fun k hk => .of_local ?_⟩,
    fun i u x hu => hGD _ i u ⟨x, hin x⟩ hu⟩
  · refine .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.2 fun z => ?_)
      (fun z z' h => ?_) fun W hW => ?_
    · obtain ⟨u, x⟩ := z
      refine ((hincl ⟨S (d x), d x, rfl⟩).continuousAt_iff (x := (u, ⟨x, hin x⟩))).1 ?_
      exact (hG ⟨S (d x), d x, rfl⟩).1.continuous.continuousAt.congr
        (Eventually.of_forall fun w => Prod.ext rfl (hF _ w.1 w.2.1 w.2.2).symm)
    · obtain ⟨u, x⟩ := z
      obtain ⟨u', x'⟩ := z'
      obtain ⟨hu, hv⟩ := Prod.mk.inj h
      subst hu
      have hx : F (u, x) ∈ S (d x) := hstay _ u ⟨x, hin x⟩
      have hx' : F (u, x') ∈ S (d x') := hstay _ u ⟨x', hin x'⟩
      have hTT : S (d x') = S (d x) := by
        rw [← hSeq _ _ hx, ← hSeq _ _ hx', hv]
      have hx'P : x' ∈ P ⟨S (d x), d x, rfl⟩ := show d x' ∈ S (d x) from
        hTT ▸ (hS (d x')).2.1
      rw [hF _ u x (hin x), hF _ u x' hx'P] at hv
      exact congrArg (fun w => (u, (Prod.snd w).1))
        ((hG ⟨S (d x), d x, rfl⟩).1.injective (a₁ := (u, ⟨x, hin x⟩)) (a₂ := (u, ⟨x', hx'P⟩))
          (Prod.ext rfl hv))
    · refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨⟨u, x⟩, hz, rfl⟩
      refine mem_of_superset (((hG _).1.isOpenMap _
        (hW.preimage (hincl ⟨S (d x), d x, rfl⟩).continuous)).mem_nhds
          ⟨(u, ⟨x, hin x⟩), hz, rfl⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨(w.1, w.2.1), hw, Prod.ext rfl (hF _ w.1 w.2.1 w.2.2)⟩
  · obtain ⟨u, x⟩ := w
    let T : range S := ⟨S (d x), d x, rfl⟩
    have hr : IsClopen (range fun w : (ι → ℝ) × P T => (w.1, w.2.1)) := by
      convert IsClopen.preimage (s := P T) ⟨hPc T, hP T⟩ (continuous_snd (X := ι → ℝ))
      ext w
      exact ⟨fun ⟨v, hv⟩ => hv ▸ v.2.2, fun hw => ⟨(w.1, ⟨w.2, hw⟩), rfl⟩⟩
    obtain ⟨v, hv, rfl⟩ :=
      (hincl T).isInducing.connectedComponent_subset_image hr (u, ⟨x, hin x⟩) hw
    rw [hF T u x (hin x), hF T v.1 v.2.1 v.2.2]
    exact (Supplements.isOpenEmbeddingFamily_iff.1 (hG T)).2.1 _ v hv
  · obtain ⟨u, x⟩ := z
    let T : range S := ⟨S (d x), d x, rfl⟩
    have hi := X.isOpenEmbeddingFamily_val (hP T) (ι → ℝ)
    obtain ⟨k, hk⟩ := exists_inverse (X := X.openSubspace (hP T)) (Y := X)
      (f := fun z : (ι → ℝ) × (X.openSubspace (hP T)).carrier => z.2.1) hi.1 fun _ => ⟨x, hin x⟩
    refine ⟨range fun w : (ι → ℝ) × (X.openSubspace (hP T)).carrier => (w.1, w.2.1),
      hi.1.isOpen_range, ⟨(u, ⟨x, hin x⟩), rfl⟩, ?_⟩
    refine (((hG T).2.2.1.comp
      (ConicallySmoothStratifiedSpace.smooth_inverse_of_isOpenEmbeddingFamily hi hk)
      (continuousOn_inverse hi.1 hk) fun _ _ => mem_univ _).mono inter_subset_right).congr ?_
    rintro _ ⟨-, w, rfl⟩
    show F (w.1, w.2.1) = G T (w.1, k (w.1, w.2.1))
    rw [hk w, hF T w.1 w.2.1 w.2.2]
    rfl
  · rintro _ ⟨⟨u, x⟩, rfl⟩
    let T : range S := ⟨S (d x), d x, rfl⟩
    obtain ⟨l, hl⟩ := exists_inverse (hG T).1 fun _ => ⟨x, hin x⟩
    refine ⟨range fun z => (z.1, G T z), (hG T).1.isOpen_range, ⟨(u, ⟨x, hin x⟩), rfl⟩, ?_⟩
    refine (((X.isOpenEmbeddingFamily_val (hP T) (ι → ℝ)).2.2.1.comp ((hG T).2.2.2 l hl)
      (continuousOn_inverse (hG T).1 hl) fun _ _ => mem_univ _).mono inter_subset_right).congr ?_
    rintro _ ⟨-, w, rfl⟩
    show k (w.1, G T w) = (l (w.1, G T w)).1
    rw [hl w]
    exact (congrArg (fun y => k (w.1, y)) (hF T w.1 w.2.1 w.2.2)).symm.trans (hk (w.1, w.2.1))

end Topology
